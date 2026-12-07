#!/usr/bin/env python3
"""Nexa Style Shop — clean-stock digital goods shop bot.

Sells ONLY the owner's own products. Delivery types: admin-loaded code /
link / mail-pass pools, unique-file pool, one shared file, or manual admin
fulfilment. No checkers, no harvested or shared-account stock, no
OTP/number features.

Fleet conventions: maintenance mode with dispatcher guard, /src + /src env
export, English-only UI (v2), integer-cents money in single SQLite
transactions (see store.py).
"""
import asyncio
import html
import inspect
import json
import logging
import io
import os
import re
import time
from datetime import datetime, timezone
from types import SimpleNamespace

from telegram import (CopyTextButton, InlineKeyboardButton, InlineKeyboardMarkup,
                      KeyboardButton, LabeledPrice, ReplyKeyboardMarkup,
                      Update)
from telegram.constants import ParseMode
from telegram.error import Forbidden, RetryAfter
from telegram.ext import (Application, ApplicationHandlerStop, BaseRateLimiter,
                          CallbackQueryHandler,
                          ChatMemberHandler, CommandHandler, ContextTypes,
                          MessageHandler, PreCheckoutQueryHandler,
                          TypeHandler, filters)

import random

import accounts_wiring as wiring
import ai_clean
import binance_pay
import bulk_report
import chainwatch
import config
import fanout
import ilovepdf as ilovepdf_mod
import maintenance
import muse_accts
import payments as crypto_payments
import render as render_mod
import rich
import src_export
import tg_accounts as tg_accounts_mod
from i18n import t as _t_raw
from store import (ACCOUNT_DELIVERY_TYPES, DELIVERY_TYPES, CodeDisabled,
                   CodeUsed, InsufficientBalance,
                   InvalidCode, NotFound, OutOfStock, Store, delivery_label,
                   delivery_type_of, fmt_usd, parse_usd, usd_amount)

logging.basicConfig(level=logging.INFO,
                    format="%(asctime)s %(levelname)s %(name)s: %(message)s")
log = logging.getLogger("nexa_style_shop")

store = Store(config.DB_PATH)
_last_maint_card = {}  # user_id -> ts of last maintenance card (anti-spam)
_last_ban_card = {}    # user_id -> ts of last blocked card (anti-spam)

# --- integrated account selling (INTEGRATION.md step D) -------------------
# The factory bridge (Telegram/WhatsApp) is built LAZILY — the bot
# must start even when the factory is unavailable; handlers then
# report "bridge unavailable" instead of crashing startup.
_ACCT_BRIDGE = None
_ACCT_BRIDGE_ERROR = None
_CRYPTO_WATCHER = None        # payments.PaymentWatcher (LTC/USDT-BEP20/ETH/SOL)
_CRYPTO_WATCHER_TASK = None
_RENDER_WATCHER = None        # (VerificationWatcher, task)
_ILOVEPDF_WATCHER = None      # (VerificationWatcher, task)

# Clean shutdown (mr_ysl session-death fix): how long post_shutdown
# waits for each stop step before giving up and exiting anyway.
# A hung disconnect must never block the process exit forever —
# but the wait must be generous enough for a real Telethon
# disconnect (a few seconds) to complete.
_SHUTDOWN_WATCHER_TIMEOUT = 20.0
_SHUTDOWN_TASK_TIMEOUT = 10.0


def get_acct_bridge():
    """The TgAccountsBridge, built once; None when the factory
    cannot be reached (callers degrade gracefully)."""
    global _ACCT_BRIDGE, _ACCT_BRIDGE_ERROR
    if _ACCT_BRIDGE is None and _ACCT_BRIDGE_ERROR is None:
        try:
            _ACCT_BRIDGE = tg_accounts_mod.make_bridge()
        except Exception as exc:
            _ACCT_BRIDGE_ERROR = str(exc)
            log.warning("account bridge unavailable: %s", exc)
    return _ACCT_BRIDGE


def _first_admin_id():
    """The admin to notify about account orders (OWNER_ID, else the
    lowest ADMIN_IDS entry, else None). Never raises."""
    try:
        if config.OWNER_ID:
            return int(config.OWNER_ID)
    except Exception:
        pass
    try:
        ids = sorted(config.ADMIN_IDS or [])
        return int(ids[0]) if ids else None
    except Exception:
        return None


# --------------------------------------------------------------------------
# helpers
# --------------------------------------------------------------------------
def lang_of(user_id):
    # v2 is English-only: EN is the default and the only served language.
    return "en"


def kb(rows):
    return InlineKeyboardMarkup(rows)


def pe(slot, fallback):
    """Premium-emoji entity for text: <tg-emoji> around the plain fallback,
    using ONLY verified-bank ids from config.CUSTOM_EMOJI. A slot with no
    verified id renders as the plain emoji."""
    eid = config.emoji_icon(slot)
    if eid:
        return f'<tg-emoji emoji-id="{eid}">{fallback}</tg-emoji>'
    return fallback


def pe_id(eid, fallback):
    """Premium-emoji entity with an EXPLICIT owner-supplied id (the
    /shop card set, owner 2026-11-28) — same <tg-emoji> shape as pe(),
    for ids that live outside the verified bank slots."""
    return f'<tg-emoji emoji-id="{eid}">{fallback}</tg-emoji>'


# Owner-supplied premium ids for the /shop home card + plan cards
# (owner message 2026-11-28, verbatim — never substitute bank slots).
EMOJI_SHOP_HEADER = "5229064374403998351"
EMOJI_STAT_STOCK = "5303213613220121573"
EMOJI_STAT_PROMOS = "5321272456051174855"
EMOJI_STAT_FLASH = "6187973994273050060"
EMOJI_ROCKET = "6116410519042660244"  # owner's own premium rocket,
# supplied 2026-11-28, superseding 5372917041193828849


def fmt_usd_trim(cents):
    """Range-endpoint price format from the owner's reference card:
    trailing decimal zeros are trimmed ($2.50 -> $2.5, $24.00 -> $24)
    while single shelf prices keep fmt_usd's two decimals ($3.20)."""
    s = usd_amount(cents)
    if "." in s:
        s = s.rstrip("0").rstrip(".")
    return f"${s}"


_STYLE_OK = "style" in inspect.signature(InlineKeyboardButton.__init__).parameters

# Emoji codepoint ranges used to spot a plain-emoji label prefix/suffix.
_EMOJI_RANGES = ((0x1F000, 0x1FAFF), (0x2600, 0x27BF), (0x2B00, 0x2BFF),
                 (0x2300, 0x23FF))


def _is_emoji_char(ch):
    cp = ord(ch)
    return (cp in (0xFE0F, 0x200D, 0x20E3)
            or any(lo <= cp <= hi for lo, hi in _EMOJI_RANGES))


def strip_emoji_prefix(text):
    """Remove a leading (or trailing) plain-emoji cluster from a label.

    Fleet button law (owner correction 2026-11-28): a button carries a
    premium icon_custom_emoji_id OR one plain emoji in its label — NEVER
    both. Labels come from i18n strings that carry a plain-emoji prefix,
    so any button that gets a premium icon has the plain cluster stripped
    centrally here. A label that is ONLY an emoji is left untouched."""
    s = str(text)
    out = s
    i = 0
    while i < len(out) and (_is_emoji_char(out[i]) or out[i] == " "):
        i += 1
    if i and i < len(out):
        out = out[i:]
    j = len(out)
    while j > 0 and (_is_emoji_char(out[j - 1]) or out[j - 1] == " "):
        j -= 1
    if j and j < len(out):
        out = out[:j]
    return out if out.strip() else s


def ibtn(text, data=None, url=None, slot=None, style=None, copy_text=None):
    """Inline button with an optional verified premium icon and an optional
    Bot API colour style (primary/success/danger). Degrades gracefully when
    the installed PTB lacks the kwargs. When a premium icon is attached,
    any plain-emoji prefix in the label is stripped (never both)."""
    kwargs = {}
    eid = config.emoji_icon(slot) if slot else None
    if eid:
        kwargs["icon_custom_emoji_id"] = eid
        text = strip_emoji_prefix(text)
    if style and _STYLE_OK:
        kwargs["style"] = style
    if copy_text is not None:
        return InlineKeyboardButton(text, copy_text=CopyTextButton(
            text=copy_text), **kwargs)
    if url is not None:
        return InlineKeyboardButton(text, url=url, **kwargs)
    return InlineKeyboardButton(text, callback_data=data, **kwargs)


# Bot username: filled from getMe in post_init; config.BOT_USERNAME fallback.
BOT_USERNAME = config.BOT_USERNAME or ""


_ICON_TOKEN_RE = re.compile(r"\[icon:([a-z_]+)\]")
_ICON_FALLBACKS = {"check": "✔️", "cross": "❌", "help": "❓",
                   "policy": "🛡", "stock": "📦", "search": "🔎",
                   "wallet": "👛", "lock": "🔒", "topup": "💲",
                   "products": "🛒", "redeem": "🎟", "announce": "📣",
                   "orders": "📋", "invite": "🎁", "users": "👥",
                   "hourglass": "⏳", "money_bag": "💰", "party": "🎉",
                   "pencil": "📝"}


def t(lang, key, **kwargs):
    """i18n lookup + premium-icon token expansion (global bare-emoji
    sweep, owner 2026-11-28): bot-copy BODY strings carry [icon:slot]
    tokens, expanded here to premium tg-emoji spans from the verified
    bank, so no bot-authored body can ship a bare emoji. Button labels
    and toast answers never carry tokens (labels get their icon from
    ibtn; toasts stay plain text)."""
    text = _t_raw(lang, key, **kwargs)
    if "[icon:" in text:
        text = _ICON_TOKEN_RE.sub(
            lambda m: pe(m.group(1),
                         _ICON_FALLBACKS.get(m.group(1), "•")), text)
    return text


def bot_username():
    return BOT_USERNAME or config.BOT_USERNAME or "bot"


def parse_start_payload(arg):
    """Parse a /start deep-link payload -> (kind, value):
    'ref' -> inviter user id (legacy numeric form), 'refcode' -> referral
    code string, 'prod' -> product id, else (None, None)."""
    raw = str(arg or "").strip()
    if raw.startswith("prod_"):
        num = raw[len("prod_"):]
        return ("prod", int(num)) if num.isdigit() else (None, None)
    if raw.startswith("ref_"):
        rest = raw[len("ref_"):]
        if rest.isdigit():
            return "ref", int(rest)
        if rest:
            return "refcode", rest
    return None, None


# Reply-keyboard buttons: (i18n key, premium icon slot, Bot API style).
# Owner correction 2026-11-28: reply buttons carry premium icons + styles
# like the inline ones; their labels are the CLEAN texts (the plain-emoji
# prefix is stripped — never both). PTB 22.8 emits icon_custom_emoji_id +
# style on KeyboardButton natively (introspection-verified).
_REPLY_BUTTONS = [
    [("m_products", "products", "primary")],
    [("m_profile", "profile", None), ("m_invite", "invite", "success")],
    [("m_topup", "topup", "primary"), ("m_redeem", "redeem", "success")],
    [("m_policy", "policy", None), ("m_help", "help", None)],
]


def _reply_button(key, slot, style, premium=True):
    label = t("en", key)
    if not premium:
        return KeyboardButton(label)
    kwargs = {}
    eid = config.emoji_icon(slot)
    if eid:
        kwargs["icon_custom_emoji_id"] = eid
        label = strip_emoji_prefix(label)
    if style and _STYLE_OK:
        kwargs["style"] = style
    return KeyboardButton(label, **kwargs)


def main_reply_keyboard():
    """The persistent reply-keyboard main menu (GGSoma layout, owner
    correction 2026-11-28: Products / Profile+Invite / Top up+Redeem /
    Policy+Help — the Reseller row stays cancelled), with premium icons
    + colour styles and clean (emoji-stripped) labels."""
    rows = [[_reply_button(key, slot, style) for key, slot, style in row]
            for row in _REPLY_BUTTONS]
    return ReplyKeyboardMarkup(rows, resize_keyboard=True, is_persistent=True)


def plain_reply_keyboard():
    """Degraded reply keyboard: the original single-plain-emoji labels,
    no premium icons/styles. Used when Telegram rejects the premium
    keyboard at send time — never doubles, never a dead keyboard."""
    rows = [[KeyboardButton(t("en", key)) for key, _slot, _style in row]
            for row in _REPLY_BUTTONS]
    return ReplyKeyboardMarkup(rows, resize_keyboard=True, is_persistent=True)


async def _send_reply_keyboard(chat):
    """Send the 'Main menu' keyboard message: premium keyboard first;
    on ANY send error, degrade to the plain keyboard."""
    try:
        await chat.send_message("🏠 Main menu",
                                reply_markup=main_reply_keyboard())
        return
    except Exception:
        pass
    try:
        await chat.send_message("🏠 Main menu",
                                reply_markup=plain_reply_keyboard())
    except Exception:
        pass


# Exact reply-keyboard labels -> nav actions (labels matched exactly).
# BOTH the clean (current) labels and the older emoji-prefixed labels
# stay routable — users whose clients still show an older keyboard keep
# working.
MENU_LABELS = {}
for _key, _action in (("m_products", "shop"), ("m_profile", "profile"),
                      ("m_invite", "invite"), ("m_topup", "topup"),
                      ("m_redeem", "redeem"), ("m_policy", "policy"),
                      ("m_help", "help"), ("k_shop", "shop"),
                      ("k_wallet", "wallet"), ("k_support", "support")):
    MENU_LABELS[t("en", _key)] = _action
    MENU_LABELS[strip_emoji_prefix(t("en", _key))] = _action


def btn(text, data, style=None):
    # Button law: plain emoji in the label only; never a custom emoji id.
    kwargs = {}
    if style and _STYLE_OK:
        kwargs["style"] = style
    return InlineKeyboardButton(text, callback_data=data, **kwargs)


async def show(update, text, markup=None):
    """Edit the callback message, or send a new one for commands/messages.
    A failed edit deletes the old message and sends one new one
    (edit-in-place law) instead of stacking messages."""
    if update.callback_query:
        try:
            await update.callback_query.edit_message_text(
                text, reply_markup=markup, parse_mode=ParseMode.HTML)
            return
        except Exception:
            try:
                await update.callback_query.message.delete()
            except Exception:
                pass
    await update.effective_chat.send_message(
        text, reply_markup=markup, parse_mode=ParseMode.HTML)


async def show_card(update, rich_html, text, markup=None):
    """Render a user-facing CARD as a Telegram Rich Message: the rich
    body (real tables / blockquotes) + the REAL inline keyboard as
    reply_markup. rich.py falls back to the plain rendering (same text,
    same keyboard) on any rich-API error. Callback invocations edit the
    current message (rich edit, else delete + resend once)."""
    bot = update.get_bot()
    chat_id = update.effective_chat.id
    query = update.callback_query
    if query and query.message:
        await rich.edit_rich(bot, chat_id, query.message.message_id,
                             rich_html, text, markup)
    else:
        await rich.send_rich(bot, chat_id, rich_html, text, markup)


def product_deep_link(p):
    """The one Buy link used everywhere outside the bot (channel posts,
    broadcasts, back-in-stock DMs, feed posts): lands the user directly
    on this product's purchase card via the prod_<id> start payload."""
    return f"https://t.me/{bot_username()}?start=prod_{p['id']}"


# --------------------------------------------------------------------------
# prompt cards (owner's IMG_5462 shape): CAPS title, one prompt line, and
# ONE red full-width [❌ Cancel] button (danger).
# --------------------------------------------------------------------------
def prompt_card(title_key, line):
    return f"<b>{t('en', title_key)}</b>\n\n{line}"


def admin_prompt(title, line):
    """A CAPS prompt card for admin input states (Phase 2): bold
    ALL-CAPS title, then the instruction line — one consistent shape
    for every admin prompt."""
    return f"<b>{html.escape(title.upper())}</b>\n\n{line}"


def cancel_row():
    return [ibtn(t("en", "btn_cancel"), "nav:home", slot="cross",
                 style="danger")]


def invite_link(user_id):
    code = store.get_or_create_referral_code(user_id)
    return f"https://t.me/{bot_username()}?start=ref_{code}"


def share_link_url(user_id):
    link = invite_link(user_id)
    text = f"Join {shop_name('en')} and shop digital products with me!"
    from urllib.parse import quote
    return f"https://t.me/share/url?url={quote(link, safe='')}&text={quote(text, safe='')}"


def home_markup(lang, user_id):
    # Colour scheme (owner 2026-11-28): primary = main navigation/actions
    # (Search, Products, My Orders, Top up, Copy invite link); success =
    # earn/buy-side (Invite Center, Redeem, BUY ON WEBSITE); default =
    # Profile / Bot Policy / Help / Admin panel. Labels are emoji-stripped
    # centrally by ibtn (premium icon OR plain emoji, never both).
    rows = [
        [ibtn(t(lang, "m_search"), "nav:search", slot="search",
              style="primary")],
        [ibtn(t(lang, "m_products"), "nav:shop", slot="products",
              style="primary"),
         ibtn(t(lang, "m_orders"), "nav:orders", slot="orders",
              style="primary")],
        [ibtn(t(lang, "m_profile"), "nav:profile", slot="profile"),
         ibtn(t(lang, "m_invite"), "nav:invite", slot="invite",
              style="success")],
        [ibtn(t(lang, "m_topup"), "nav:topup", slot="topup",
              style="primary"),
         ibtn(t(lang, "m_redeem"), "nav:redeem", slot="redeem",
              style="success")],
        [ibtn(t(lang, "m_policy"), "nav:policy", slot="policy"),
         ibtn(t(lang, "m_help"), "nav:help", slot="help")],
        [ibtn(t(lang, "btn_copy_link"), slot="link", style="primary",
              copy_text=invite_link(user_id))],
    ]
    website = (store.get_setting("website_url") or "").strip()
    if website:
        rows.append([ibtn(t(lang, "btn_website"), url=website, slot="link",
                          style="success")])
    if is_admin(user_id):
        rows.append([ibtn(t(lang, "m_admin"), "adm:home", slot="settings")])
    return kb(rows)


def home_text(lang, user_id, first_name="", first_visit=False):
    """The /start profile-table card (Qamify layout): greeting, then the
    Username / User ID / Membership / Balance / Total spent table with
    every VALUE copyable in <code>, then the hint + pick-an-option lines."""
    user = store.ensure_user(user_id)
    tier = store.user_tier(user_id)
    spent = store.user_order_stats(user_id)["spent_cents"]
    if first_visit:
        head = (f"{pe('sparkles', '✨')} Welcome to {shop_name_html(lang)}, "
                f"{html.escape(first_name or 'friend')}.")
    else:
        head = (f"{pe('sparkles', '✨')} Welcome back, "
                f"{html.escape(first_name or 'friend')}.")
    uname = f"@{user['username']}" if user.get("username") else "—"
    lines = [head, "",
             f"{pe('profile', '👤')} Username — <code>{html.escape(uname)}</code>",
             f"{pe('id_key', '🆔')} User ID — <code>{user_id}</code>",
             f"{pe('medal', '🏅')} Membership — <code>{pe('medal', tier['medal'])} {tier['name']} · "
             f"{tier['discount_pct']}% off</code>",
             f"{pe('wallet', '👛')} Balance — "
             f"<code>${usd_amount(user['balance_cents'])}</code>",
             f"{pe('spent', '💵')} Total spent — <code>${usd_amount(spent)}</code>",
             "", t(lang, "tap_copy"),
             f"{pe('rocket', '🚀')} {t(lang, 'pick_option')}"]
    return "\n".join(lines)


def home_rich(lang, user_id, first_name="", first_visit=False):
    """The rich rendering of the home card: greeting + the profile data
    as a REAL <table> (label cell / copyable value cell). Buttons stay a
    real inline keyboard (home_markup) passed as reply_markup."""
    user = store.ensure_user(user_id)
    tier = store.user_tier(user_id)
    spent = store.user_order_stats(user_id)["spent_cents"]
    if first_visit:
        head = (f"{pe('sparkles', '✨')} <b>Welcome to "
                f"{shop_name_html(lang)}, "
                f"{html.escape(first_name or 'friend')}.</b>")
    else:
        head = (f"{pe('sparkles', '✨')} <b>Welcome back, "
                f"{html.escape(first_name or 'friend')}.</b>")
    uname = f"@{user['username']}" if user.get("username") else "—"
    rows = [
        [f"{pe('profile', '👤')} Username", f"<code>{html.escape(uname)}</code>"],
        [f"{pe('id_key', '🆔')} User ID", f"<code>{user_id}</code>"],
        [f"{pe('medal', '🏅')} Membership",
         f"<code>{pe('medal', tier['medal'])} {tier['name']} · {tier['discount_pct']}% off</code>"],
        [f"{pe('wallet', '👛')} Balance",
         f"<code>${usd_amount(user['balance_cents'])}</code>"],
        [f"{pe('spent', '💵')} Total spent", f"<code>${usd_amount(spent)}</code>"],
    ]
    return "\n".join([head, "", rich.table(rows), "", t(lang, "tap_copy"),
                      f"{pe('rocket', '🚀')} {t(lang, 'pick_option')}"])


async def send_home(update, user_id, keyboard=False, first_name="",
                    first_visit=False):
    lang = lang_of(user_id)
    text = home_text(lang, user_id, first_name, first_visit)
    markup = home_markup(lang, user_id)
    banner = (store.get_setting("welcome_banner") or "").strip()
    if banner:
        # Banner rides as its own photo message; the card follows it
        # (rich body + real inline keyboard).
        try:
            await update.effective_chat.send_photo(banner)
        except Exception:
            pass
    await show_card(update, home_rich(lang, user_id, first_name, first_visit),
                    text, markup)
    if keyboard:
        # The persistent reply keyboard rides its own short message (a
        # message can carry only one markup — the card keeps the inline
        # one). Premium keyboard first, plain keyboard as the fallback.
        await _send_reply_keyboard(update.effective_chat)


def back_home_row(lang):
    return [btn(t(lang, "btn_home"), "nav:home")]


# --------------------------------------------------------------------------
# DB settings (in-bot overrides for config.env values)
# --------------------------------------------------------------------------
KNOWN_COINS = ["BTC", "USDT", "LTC", "SOL", "ETH", "TON", "XRP", "DOGE"]


def pay_addresses():
    """Effective top-up addresses: DB settings override config.env.
    An override with an empty value hides the coin entirely."""
    merged = dict(config.pay_addresses())
    for coin, addr in store.pay_addr_overrides().items():
        if addr:
            merged[coin] = addr
        else:
            merged.pop(coin, None)
    return merged


def pay_coins():
    coins = list(KNOWN_COINS)
    for coin in list(config.pay_addresses()) + list(store.pay_addr_overrides()):
        if coin not in coins:
            coins.append(coin)
    return coins


def shop_name(lang):
    key = "shop_name_en" if lang == "en" else "shop_name_ar"
    return store.get_setting(key) or config.SHOP_NAME


def support_enabled():
    return store.get_setting("support_on", "1") != "0"


# --------------------------------------------------------------------------
# maintenance guard (dispatcher level, group -1)
# --------------------------------------------------------------------------
async def maint_guard(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user = update.effective_user
    if user is None:
        if maintenance.is_on():
            raise ApplicationHandlerStop
        return
    # Ban gate: a banned non-admin gets the blocked card on ANY action.
    if not is_admin(user.id) and store.is_banned(user.id):
        now = time.time()
        if now - _last_ban_card.get(user.id, 0) >= 20:
            _last_ban_card[user.id] = now
            try:
                if update.callback_query:
                    await update.callback_query.answer()
                await update.effective_chat.send_message(
                    t(lang_of(user.id), "banned_card"), parse_mode=ParseMode.HTML)
            except Exception:
                pass
        raise ApplicationHandlerStop
    if not maintenance.is_on():
        return
    # The owner's bypass tap must reach its handler.
    if (update.callback_query and update.callback_query.data == "maint_bypass"
            and is_admin(user.id)):
        return
    if is_admin(user.id) and maintenance.bypass_active():
        return
    lang = lang_of(user.id)
    now = time.time()
    if now - _last_maint_card.get(user.id, 0) >= 20:  # one card per 20 s per user
        _last_maint_card[user.id] = now
        markup = None
        if is_admin(user.id):
            label = "🔓 Bypass (owner)" if lang == "en" else "🔓 تجاوز (المالك)"
            markup = kb([[btn(label, "maint_bypass")]])
        try:
            if update.callback_query:
                await update.callback_query.answer()
            await update.effective_chat.send_message(
                maintenance.card_text(lang), reply_markup=markup,
                parse_mode=ParseMode.HTML)
        except Exception:
            pass
    raise ApplicationHandlerStop


async def maint_bypass_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    if not is_admin(update.effective_user.id):
        await query.answer("⛔", show_alert=True)
        return
    maintenance.set_bypass()
    await query.answer("🔓")
    lang = lang_of(update.effective_user.id)
    text = ("🔓 Maintenance bypass active for 30 minutes." if lang == "en"
            else "🔓 تجاوز الصيانة فعّال لمدة 30 دقيقة.")
    try:
        await query.edit_message_text(text)
    except Exception:
        pass


# --------------------------------------------------------------------------
# user side
# --------------------------------------------------------------------------
async def start_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user = update.effective_user
    existed = store.get_user(user.id) is not None
    store.ensure_user(user.id, user.full_name or "", user.username or "")
    store.clear_state(user.id)
    kind, value = parse_start_payload(context.args[0] if context.args else "")
    referral = None
    inviter = None
    if not existed and kind in ("ref", "refcode"):
        # Referrals are created ONLY for brand-new users starting via a link.
        inviter = (store.get_user(value) if kind == "ref"
                   else store.user_by_referral_code(value))
        if inviter and inviter["id"] != user.id:
            referral = store.create_referral(inviter["id"], user.id)
    if referral:
        # 24h hold is MANDATORY (owner override 2026-11-28): a referral
        # NEVER confirms at start — with or without a force channel.
        # The sweeper settles it at 24h (live membership check when a
        # channel is configured; the watcher cancels early leavers).
        await notify_referral_pending(context, referral, user)
    if not existed:
        await alert_new_user(context, user, inviter if referral else None)
    if kind == "prod":
        # Deep-link landing: straight to the product purchase card, no
        # home detour. The payload is stashed BEFORE the force-sub gate
        # so it survives the join + recheck round-trip.
        store.set_state(user.id, "pending_start", {"prod": value})
        if not await force_gate_ok(update, context):
            return
        store.clear_state(user.id)
        await send_product_landing(update, value)
        return
    if not await force_gate_ok(update, context):
        return  # join / try-again card shown instead of the home card
    if referral:
        await send_referral_welcome(context, user.id, inviter)
    await send_home(update, user.id, keyboard=True,
                    first_name=user.first_name or "", first_visit=not existed)


async def shop_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """/shop — opens the same Products catalogue screen as the Products
    button (owner 2026-11-28). The force gate applies here too
    (audit L4 — browsing is gated like everything else)."""
    user = update.effective_user
    store.ensure_user(user.id, user.full_name or "", user.username or "")
    if not await force_gate_ok(update, context):
        return
    await open_section(update, context, "shop")


async def send_product_landing(update, pid):
    """Land a prod_<id> deep link exactly on the product purchase card.
    An unknown / deleted / inactive product gets an honest 'no longer
    available' card with a Shop button — never a crash, never home."""
    user_id = update.effective_user.id
    p = store.get_product(pid)
    if p and p["active"] and not p.get("deleted"):
        await show_product_card(
            update, p, watching=store.is_watching(user_id, p["id"]))
        return
    text = (f"{pe('cross', '❌')} <b>Product unavailable</b>\n\n"
            f"This product is no longer available.")
    rows = [[ibtn(t("en", "m_products"), "nav:shop", slot="products",
                  style="primary")]]
    await show(update, text, kb(rows))


def profile_text(user_id):
    """The Profile page (Qamify layout): greeting + membership, the full
    table with copyable values, and the invite-link block."""
    lang = "en"
    user = store.ensure_user(user_id)
    tier = store.user_tier(user_id)
    ostats = store.user_order_stats(user_id)
    stats = store.referral_stats(user_id)
    uname = f"@{user['username']}" if user.get("username") else "—"
    since = (time.strftime("%Y-%m-%d", time.gmtime(user["created_ts"]))
             if user.get("created_ts") else "—")
    lines = [
        f"{pe('sparkles', '👋')} {html.escape(user['name'] or 'friend')} · "
        f"{pe('medal', tier['medal'])} {tier['name']} member",
        "",
        f"{pe('profile', '👤')} Username — <code>{html.escape(uname)}</code>",
        f"{pe('id_key', '🆔')} User ID — <code>{user_id}</code>",
        f"{pe('medal', '🏅')} Membership — <code>{pe('medal', tier['medal'])} {tier['name']} · "
        f"{tier['discount_pct']}% off</code>",
        f"{pe('wallet', '👛')} Balance — "
        f"<code>${usd_amount(user['balance_cents'])}</code>",
        f"{pe('spent', '💵')} Total spent — "
        f"<code>${usd_amount(ostats['spent_cents'])}</code>",
        f"{pe('users', '👥')} Friends invited — "
        f"<code>{stats['confirmed'] + stats['pending']}</code>",
        f"{pe('invite', '🎁')} Referral earnings — "
        f"<code>${usd_amount(stats['earned_cents'])}</code>",
        f"{pe('stats', '📊')} Member since — <code>{since}</code>",
        "",
        f"{pe('bolt', '⚡')} <b>Your invite link</b>",
        f"<code>{invite_link(user_id)}</code>",
    ]
    return "\n".join(lines)


def profile_rich(user_id):
    """The rich rendering of the Profile page: greeting + the full data
    table (REAL <table>, copyable values) + the invite-link block."""
    user = store.ensure_user(user_id)
    tier = store.user_tier(user_id)
    ostats = store.user_order_stats(user_id)
    stats = store.referral_stats(user_id)
    uname = f"@{user['username']}" if user.get("username") else "—"
    since = (time.strftime("%Y-%m-%d", time.gmtime(user["created_ts"]))
             if user.get("created_ts") else "—")
    rows = [
        [f"{pe('profile', '👤')} Username", f"<code>{html.escape(uname)}</code>"],
        [f"{pe('id_key', '🆔')} User ID", f"<code>{user_id}</code>"],
        [f"{pe('medal', '🏅')} Membership",
         f"<code>{pe('medal', tier['medal'])} {tier['name']} · {tier['discount_pct']}% off</code>"],
        [f"{pe('wallet', '👛')} Balance",
         f"<code>${usd_amount(user['balance_cents'])}</code>"],
        [f"{pe('spent', '💵')} Total spent",
         f"<code>${usd_amount(ostats['spent_cents'])}</code>"],
        [f"{pe('users', '👥')} Friends invited",
         f"<code>{stats['confirmed'] + stats['pending']}</code>"],
        [f"{pe('invite', '🎁')} Referral earnings",
         f"<code>${usd_amount(stats['earned_cents'])}</code>"],
        [f"{pe('stats', '📊')} Member since", f"<code>{since}</code>"],
    ]
    head = (f"{pe('sparkles', '✨')} <b>{html.escape(user['name'] or 'friend')}</b>"
            f" · {pe('medal', tier['medal'])} {tier['name']} member")
    return "\n".join([
        head, "", rich.table(rows), "",
        f"{pe('bolt', '⚡')} <b>Your invite link</b>",
        f"<code>{invite_link(user_id)}</code>"])


def profile_markup(user_id):
    lang = "en"
    rows = [
        [ibtn(t(lang, "btn_orders_short"), "nav:orders", slot="orders",
              style="success"),
         ibtn(t(lang, "btn_refer_earn"), "nav:invite", slot="invite",
              style="success")],
        [ibtn("Share Referral Link", url=share_link_url(user_id),
              slot="announce", style="primary"),
         ibtn(t(lang, "btn_view_tiers"), "nav:tiers", slot="stats",
              style="primary")],
        [ibtn(t(lang, "btn_copy_link"), slot="link", style="primary",
              copy_text=invite_link(user_id))],
        [ibtn(t(lang, "btn_back_danger"), "nav:home", slot="back",
              style="danger")],
    ]
    return kb(rows)


async def show_profile_card(update, user_id):
    """Profile with its banner (Settings profile banner, falling back to
    the welcome banner) as its own photo message, then the rich card."""
    text = profile_text(user_id)
    markup = profile_markup(user_id)
    banner = ((store.get_setting("profile_banner") or "").strip()
              or (store.get_setting("welcome_banner") or "").strip())
    if banner:
        try:
            await update.effective_chat.send_photo(banner)
        except Exception:
            pass
    await show_card(update, profile_rich(user_id), text, markup)


DEFAULT_WALLET_NOTE = ("Top-ups are credited after an admin approves "
                       "your payment proof.")


# --------------------------------------------------------------------------
# transaction history (ledger-backed, owner's IMG_5460 layout)
# --------------------------------------------------------------------------
LEDGER_CODES = {"topup": "TOP", "purchase": "ORD", "refund": "RFD",
                "referral": "REF", "redeem": "RDM", "admin": "ADM",
                "stars": "STR", "gift": "GFT"}
LEDGER_ICONS = {"topup": "topup", "purchase": "products", "refund": "back",
                "referral": "invite", "redeem": "redeem",
                "admin": "settings", "stars": "star", "gift": "gift"}


def fmt_history_date(ts):
    """'Nov 23, 2026, 03:35 AM' — the screenshot's exact date format."""
    return time.strftime("%b %d, %Y, %I:%M %p", time.gmtime(ts))


def history_activity(row):
    """(icon slot, activity label, reference code) for one ledger row.
    The code derives from the row's ref: TOP-/ORD-/RFD-/REF-/RDM-/ADM-."""
    reason = row["reason"]
    ref = row.get("ref") or ""
    code = f"{LEDGER_CODES.get(reason, 'ADM')}-{ref}" if ref else "—"
    icon = LEDGER_ICONS.get(reason, "settings")
    if reason == "topup":
        top = store.get_topup(int(ref)) if ref.isdigit() else None
        label = f"Top-up via {top['coin']}" if top else "Top-up"
    elif reason in ("purchase", "refund"):
        order = store.get_order(int(ref)) if ref.isdigit() else None
        if order:
            prod = store.get_product(order["product_id"]) or {}
            name = prod.get("name_en") or order.get("pname_en") or "product"
            if reason == "purchase":
                qty = int(store.db.execute(
                    "SELECT COUNT(*) FROM orders WHERE user_id=? AND "
                    "product_id=? AND created_ts=?",
                    (order["user_id"], order["product_id"],
                     order["created_ts"])).fetchone()[0])
                label = f"Order: {name} x{max(qty, 1)}"
            else:
                label = f"Refund — {name}"
        else:
            label = "Order" if reason == "purchase" else "Refund"
    elif reason == "referral":
        label = "Referral reward"
    elif reason == "redeem":
        label = "Redeem code"
    elif reason == "stars":
        label = "Stars top-up"
    elif reason == "gift":
        label = "Gift sent" if row["delta_cents"] < 0 else "Gift received"
    else:
        label = "Admin adjustment"
    return icon, label, code


def history_parts(user_id, page=0):
    """(plain text, rich html, markup) for the Transaction History page:
    title + a REAL 4-column table (# | Activity | Amount | Date),
    10 rows per page with Prev/Next, [« Back to Wallet] danger."""
    lang = "en"
    per_page = 10
    total = store.ledger_count(user_id)
    pages = max(1, (total + per_page - 1) // per_page)
    page = min(max(page, 0), pages - 1)
    rows = store.list_ledger(user_id, per_page, page * per_page)
    title = f"{pe('orders', '🧾')} <b>{t(lang, 'hist_title')}</b>"
    table_rows = [["<b>#</b>", "<b>Activity</b>", "<b>Amount</b>",
                   "<b>Date</b>"]]
    lines = [title, ""]
    if not rows:
        lines.append(t(lang, "history_empty"))
    for i, row in enumerate(rows):
        n = page * per_page + i + 1
        icon, label, code = history_activity(row)
        credit = row["delta_cents"] >= 0
        dot = pe("green_dot", "🟢") if credit else pe("maint_red_dot", "🔴")
        sign = "+" if credit else "−"
        amount = f"{sign} ${usd_amount(abs(row['delta_cents']))}"
        when = fmt_history_date(row["ts"])
        table_rows.append([
            str(n),
            f"{pe(icon, '•')} {html.escape(label)}\n<code>{code}</code>",
            f"{dot} {amount}",
            when])
        lines.append(f"{n}. {html.escape(label)} ({code}) — {amount} — "
                     f"{when}")
    rich_html = "\n".join([title, "", rich.table(table_rows)]
                          if rows else [title, "", t(lang, "history_empty")])
    nav = []
    if page > 0:
        nav.append(ibtn("⬅️ Prev", f"hist:{page - 1}", slot="back"))
    if page + 1 < pages:
        nav.append(ibtn("Next ➡️", f"hist:{page + 1}", slot="arrow"))
    markup_rows = ([nav] if nav else []) + [
        [ibtn(t(lang, "btn_back_wallet"), "nav:wallet", slot="back",
              style="danger")]]
    return "\n".join(lines), rich_html, kb(markup_rows)


async def hist_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    await query.answer()
    try:
        page = int(query.data.split(":", 1)[1])
    except (IndexError, ValueError):
        page = 0
    await open_section(update, context, "history", page=page)


def no_refund_line():
    """The short no-refunds notice (owner order 2026-11-28) carried by
    every deposit card — the screen a user sees BEFORE sending money.
    The icon is the verified premium 'warning' slot (the verified bank
    has no 🚫 slot)."""
    return (f"{pe('warning', '⚠️')} No refunds: this deposit is "
            f"final once sent.")


def no_refund_help_section():
    """The Help-view no-refunds section (owner order 2026-11-28)."""
    return (f"{pe('warning', '⚠️')} No refunds — all deposits and "
            f"purchases are final. Please double-check the coin, "
            f"network and amount before you send.")


def default_help_text():
    """The factory Help body, composed with premium icons at runtime
    (owner escalation 2026-11-28: the old static i18n default shipped
    BARE 💲/🛒/🎟/🆘 because a static string cannot call pe(), and the
    Help view was served through the plain path). The button names
    referenced match the actual premium-icon buttons."""
    return (f"How to top up: tap {pe('topup', '💲')} Top up balance, "
            f"choose a coin, enter the amount, then send exactly the "
            f"shown coin amount to the address — most coins are "
            f"credited automatically when the payment arrives; DOGE "
            f"and XRP are reviewed manually with proof.\n\n"
            f"How to buy: open {pe('products', '🛒')} Products, pick a "
            f"product, choose a quantity and confirm — delivery is "
            f"instant for automatic products.\n\n"
            f"Redeem a code: tap {pe('redeem', '🎟')} Redeem Code and "
            f"send the code.\n\n"
            f"Need help? Use the {pe('help', '🆘')} Support button "
            f"below.\n\n"
            + no_refund_help_section())


def shop_home_parts(user_id):
    """(rich_html, plain_text) for the /shop home card (owner
    2026-11-28, Qamify layout): premium-emoji header, the four-taps
    table (row 3 carries the VIEWER's live wallet balance), the live
    stats line, and the rocket footer. The middle stat counts active
    PROMOS (the shop has no bundles — owner informed). The plain
    fallback preserves the same content line-for-line; show_card's
    rich path falls back to it on any rich-API error.

    Footer (owner correction 2026-11-28, from his Qamify reference
    screenshot): the footer is a MUTED grey line on its OWN line
    below the stats. Two composition rules follow: (1) the rich
    footer is a <blockquote> — the rich layer's dimmed block type —
    whose block boundary also ends the stats paragraph (two bare
    text runs separated only by newlines collapse into ONE flowing
    paragraph in rich HTML, which is how the footer originally ran
    into the stats line on the live card); (2) the rocket inside
    the muted line is the owner's OWN premium rocket entity
    (EMOJI_ROCKET, supplied 2026-11-28 — superseding the earlier
    plain-glyph rule). The plain fallback keeps the footer as its
    own line carrying the plain glyph."""
    balance = store.get_balance(user_id)
    # Real per-category account counts, so the "X of 4 products in
    # stock" line reflects actual available accounts (Telegram/
    # WhatsApp at 0 must NOT count as in stock).
    try:
        sections = wiring.account_shop_sections(store, get_acct_bridge())
        account_counts = {
            "telegram_account": sections.get("telegram", 0),
            "whatsapp_account": sections.get("whatsapp", 0),
            "render_account": sections.get("render", 0),
            "ilovepdf_account": sections.get("ilovepdf", 0)}
    except Exception:
        account_counts = None
    stats = store.shop_stats(account_counts=account_counts)
    header = f"{pe_id(EMOJI_SHOP_HEADER, '🛍')} <b>Shop in four taps</b>"
    steps = [
        ("1 · Pick", "Choose a product from the list below"),
        ("2 · Quantity",
         "Select how many you need, bulk prices apply automatically"),
        ("3 · Pay", f"From your wallet "
                    f"(<code>${usd_amount(balance)}</code>), "
                    f"Binance Pay or USDT"),
        ("4 · Receive",
         "Delivered instantly in this chat, ready to copy"),
    ]
    stats_line = (
        f"{pe_id(EMOJI_STAT_STOCK, '📈')} "
        f"<b>{stats['in_stock']} of {stats['total']}</b> products "
        f"in stock · "
        f"{pe_id(EMOJI_STAT_PROMOS, '🎁')} <b>{stats['promos']}</b> "
        f"promos · "
        f"{pe_id(EMOJI_STAT_FLASH, '💸')} <b>{stats['flash']}</b> "
        f"flash deals")
    footer_text = "Tap a product below to see details and order"
    footer_rich = (f"<blockquote>{pe_id(EMOJI_ROCKET, '🚀')} "
                   f"{footer_text}</blockquote>")
    footer_plain = f"🚀 {footer_text}"
    rich_html = "\n".join([
        header, "",
        rich.table([[a, b] for a, b in steps]), "",
        stats_line, "", footer_rich])
    plain_lines = [header, ""]
    plain_lines += [f"{a} — {b}" for a, b in steps]
    plain_lines += ["", stats_line, "", footer_plain]
    return rich_html, "\n".join(plain_lines)


async def open_section(update, context, action, page=0):
    """Render a main-menu section. Shared by the inline home card and the
    persistent reply keyboard, so both drive exactly the same flows."""
    user_id = update.effective_user.id
    store.ensure_user(user_id, update.effective_user.full_name or "",
                      update.effective_user.username or "")
    lang = lang_of(user_id)

    if action == "home":
        store.clear_state(user_id)
        await send_home(update, user_id)

    elif action == "stars":
        rate = stars_rate_cents()
        lines = [
            f"{pe('star', '⭐')} <b>Top up with Telegram Stars</b>", "",
            f"Rate: 1 ⭐ = {fmt_usd(rate)} of shop balance.",
            "Pick a package — the credit lands instantly, no approval "
            "needed.",
        ]
        rows = []
        row = []
        for n in (50, 100, 250, 500, 1000):
            row.append(ibtn(f"{n} ⭐ → {fmt_usd(n * rate)}",
                            f"stars_buy:{n}", slot="star",
                            style="primary"))
            if len(row) == 2:
                rows.append(row)
                row = []
        if row:
            rows.append(row)
        rows.append([ibtn("Custom amount", "stars_custom", slot="star")])
        rows.append([ibtn(t(lang, "btn_back"), "nav:wallet", slot="back")])
        await show_card(update, "<br>".join(lines), "\n".join(lines),
                        kb(rows))

    elif action == "gift":
        store.set_state(user_id, "gift_recipient", {})
        lines = [
            f"{pe('gift', '🎁')} <b>Gift balance</b>", "",
            "Send the recipient as @username, a bare username, or "
            "their numeric user ID.",
        ]
        await show_card(update, "<br>".join(lines), "\n".join(lines),
                        kb([[ibtn(t(lang, "btn_cancel"), "nav:wallet",
                                  slot="cross", style="danger")]]))

    elif action == "shop":
        cats = store.list_categories()
        loose = store.list_uncategorised_products()
        rows = []
        row = []
        for cat in cats:
            row.append(category_button(cat))
            if len(row) == 2:
                rows.append(row)
                row = []
        if row:
            rows.append(row)
        for p in loose:
            rows.append([product_list_button(p)])
        rows.append(back_home_row(lang))
        # The /shop home card (owner 2026-11-28, Qamify layout): the
        # four-taps table + live stats render as the card body ABOVE
        # the same category/product buttons as before — including
        # with zero products, where the stats honestly read 0 of 0.
        rich_html, text = shop_home_parts(user_id)
        await show_card(update, rich_html, text, kb(rows))

    elif action == "orders":
        # My Orders home is a PRODUCT PICKER (Task 8): one row per
        # product with a live count, then All Orders. The empty state
        # stays the existing empty card.
        parts = orders_picker_parts(user_id, lang)
        if parts is None:
            await show(update, t(lang, "orders_empty"),
                       kb([back_home_row(lang)]))
            return
        text, markup = parts
        await show(update, text, markup)

    elif action == "wallet":
        user = store.ensure_user(user_id)
        tier = store.user_tier(user_id)
        spent = store.user_order_stats(user_id)["spent_cents"]
        first = update.effective_user.first_name or "friend"
        greet = t(lang, "wallet_greet", name=html.escape(first))
        raw_note = store.get_setting("wallet_note") or ""
        note = raw_note.strip() or DEFAULT_WALLET_NOTE
        # Premium-emoji preservation: the rich payload re-injects the
        # wallet note's captured spans (re-based past the strip); the
        # plain payload keeps the fallback chars.
        note_spans = emoji_sidecar_loads(
            store.get_setting("wallet_note_emoji"))
        if note_spans and raw_note.strip():
            lead = len(raw_note) - len(raw_note.lstrip())
            note_rich = wrap_spans_unescaped(
                note, _shift_spans(note_spans, lead, len(note)))
        else:
            note_rich = note
        table_rows = [
            [f"{pe('wallet', '👛')} Balance",
             f"<code>${usd_amount(user['balance_cents'])}</code>"],
            [f"{pe('spent', '💵')} Total spent",
             f"<code>${usd_amount(spent)}</code>"],
            [f"{pe('medal', '🏅')} Membership",
             f"{pe('medal', tier['medal'])} {tier['name']} · {tier['discount_pct']}% off"],
        ]
        rich_lines = [f"{pe('sparkles', '✨')} {greet}", "",
                      rich.table(table_rows), "", note_rich, "",
                      f"{pe('rocket', '🚀')} {t(lang, 'wallet_hint')}"]
        lines = [f"{pe('sparkles', '✨')} {greet}", "",
                 f"{pe('wallet', '👛')} Balance — "
                 f"<code>${usd_amount(user['balance_cents'])}</code>",
                 f"{pe('spent', '💵')} Total spent — "
                 f"<code>${usd_amount(spent)}</code>",
                 f"{pe('medal', '🏅')} Membership — {pe('medal', tier['medal'])} "
                 f"{tier['name']} · {tier['discount_pct']}% off",
                 "", note, "",
                 f"{pe('rocket', '🚀')} {t(lang, 'wallet_hint')}"]
        rows = []
        coins = sorted(pay_addresses())
        coin_row = []
        for coin in coins:
            coin_row.append(ibtn(coin_label(coin), f"topup_coin:{coin}",
                                 slot=coin_slot(coin), style="primary"))
            if len(coin_row) == 2:
                rows.append(coin_row)
                coin_row = []
        if coin_row:
            rows.append(coin_row)  # odd last coin rides full width
        bn_row = binance_menu_row()
        if bn_row:
            rows.append(bn_row)
        rows.append([ibtn(t(lang, "m_redeem"), "nav:redeem", slot="redeem",
                          style="success"),
                     ibtn(t(lang, "btn_history"), "nav:history",
                          slot="orders", style="primary")])
        rows.append([ibtn("Top up with Stars", "nav:stars", slot="star",
                          style="primary"),
                     ibtn("Gift balance", "nav:gift", slot="gift")])
        rows.append([ibtn(t(lang, "btn_back_danger"), "nav:home",
                          slot="back", style="danger")])
        banner = ((store.get_setting("wallet_banner") or "").strip()
                  or (store.get_setting("welcome_banner") or "").strip())
        if banner:
            try:
                await update.effective_chat.send_photo(banner)
            except Exception:
                pass
        await show_card(update, "\n".join(rich_lines), "\n".join(lines),
                        kb(rows))

    elif action == "history":
        text, rich_html, markup = history_parts(user_id, page)
        await show_card(update, rich_html, text, markup)

    elif action == "profile":
        await show_profile_card(update, user_id)

    elif action == "tiers":
        tier_list = store.tiers()
        spent = store.user_order_stats(user_id)["spent_cents"]
        current = store.tier_for_spent(spent, tier_list)
        lines = [f"{pe('trophy', '🏆')} <b>LOYALTY TIERS</b>",
                 f"{pe('money', '💰')} Your spend: "
                 f"<b>${usd_amount(spent)}</b>", ""]
        for tier in tier_list:
            line = (f"{pe('medal', tier['medal'])} <b>{tier['name']}</b> — "
                    f"From ${usd_amount(tier['from_cents'])} · "
                    f"Discount {tier['discount_pct']}%")
            if tier["priority"]:
                line += f" · {pe('bolt', '⚡')} Priority support"
            if tier["name"] == current["name"]:
                line = f"▶ {line} (you)"
            lines.append(line)
        idx = tier_list.index(current)
        if idx + 1 < len(tier_list):
            nxt = tier_list[idx + 1]
            more = int(nxt["from_cents"]) - spent
            lines += ["", f"{pe('stats', '📈')} Spend "
                          f"${usd_amount(more)} more to reach "
                          f"{pe('medal', nxt['medal'])} {nxt['name']}"]
        rows = [[ibtn(t(lang, "btn_back_danger"), "nav:profile", slot="back",
                      style="danger")]]
        tier_rows = []
        for tier in tier_list:
            name = f"{pe('medal', tier['medal'])} {tier['name']}"
            if tier["name"] == current["name"]:
                name = f"▶ {name} (you)"
            tier_rows.append([
                name, f"From ${usd_amount(tier['from_cents'])}",
                f"{tier['discount_pct']}% off",
                f"{pe('bolt', '⚡')} Priority support" if tier["priority"]
                else "—"])
        rich_lines = [f"{pe('trophy', '🏆')} <b>LOYALTY TIERS</b>",
                      f"{pe('money', '💰')} Your spend: "
                      f"<b>${usd_amount(spent)}</b>", "",
                      rich.table(tier_rows)]
        if idx + 1 < len(tier_list):
            nxt = tier_list[idx + 1]
            more = int(nxt["from_cents"]) - spent
            rich_lines += ["", f"{pe('stats', '📈')} Spend "
                               f"${usd_amount(more)} more to reach "
                               f"{pe('medal', nxt['medal'])} {nxt['name']}"]
        await show_card(update, "\n".join(rich_lines), "\n".join(lines),
                        kb(rows))

    elif action == "invite":
        stats = store.referral_stats(user_id)
        reward = referral_reward_cents()
        reward_txt = fmt_usd(reward)
        example_n = 100
        lines = [
            f"{pe('invite', '🎁')} <b>Invite Center</b>",
            "",
            "<b>How it works</b>",
            "1. Share your referral link with friends.",
            "2. Your friend starts the bot via your link.",
            f"3. After 24 hours, you earn <b>{reward_txt}</b> — the "
            f"24-hour hold always applies.",
            "",
            "<b>What you earn</b>",
            f"• {reward_txt} for every confirmed referral, paid as balance.",
            f"• Example: {example_n} confirmed friends → you earn "
            f"{fmt_usd(reward * example_n)}.",
            "• Free and refunded orders do not change referral rewards; "
            "rewards are paid as balance.",
            "",
            "<b>Eligibility</b>",
            "• New users only — they must start the bot via your link.",
            "• They must stay in the channel for 24 hours.",
            "• No cap on how many friends you can invite.",
            "",
            f"{pe('link', '🔗')} <b>Your Referral Link</b>\n<code>{invite_link(user_id)}</code>",
            f"{pe('ticket', '🎟')} <b>Your Referral Code</b>\n"
            f"<code>{store.get_or_create_referral_code(user_id)}</code>",
            "",
            "<b>Your Stats</b>",
            f"{pe('users', '👥')} Total Referrals: <b>{stats['confirmed']}</b> confirmed"
            f" · {stats['pending']} pending",
            f"{pe('money', '💰')} Total Earnings: <b>{fmt_usd(stats['earned_cents'])}</b>",
        ]
        if force_channel():
            lines.insert(4, "• They must stay in the channel for the "
                            "full 24 hours.")
        rows = [
            [ibtn(t(lang, "btn_share_link"), url=share_link_url(user_id),
                  slot="announce", style="primary")],
            [ibtn(t(lang, "btn_my_referrals"), "nav:myrefs", slot="users")],
            [ibtn(t(lang, "btn_back_danger"), "nav:home", slot="back",
                  style="danger")],
        ]
        rich_lines = lines[:-2] + [rich.table([
            [f"{pe('users', '👥')} Total Referrals",
             f"<code>{stats['confirmed']} confirmed · {stats['pending']} pending</code>"],
            [f"{pe('money', '💰')} Total Earnings",
             f"<code>{fmt_usd(stats['earned_cents'])}</code>"],
        ])]
        await show_card(update, "\n".join(rich_lines), "\n".join(lines),
                        kb(rows))

    elif action == "myrefs":
        refs = store.list_referrals(user_id, 20)
        if not refs:
            lines = [f"{pe('users', '👥')} <b>My Referrals</b>", "", "No referrals yet."]
        else:
            icons = {"confirmed": pe("check", "✅"), "pending": pe("hourglass", "⏳"), "cancelled": pe("cross", "❌")}
            lines = [f"{pe('users', '👥')} <b>My Referrals</b>", ""]
            for ref in refs:
                who = ref.get("iname") or (
                    f"@{ref['iusername']}" if ref.get("iusername")
                    else str(ref["invitee_id"]))
                when = time.strftime("%Y-%m-%d",
                                     time.gmtime(ref["created_ts"]))
                line = (f"{icons.get(ref['status'], '•')} "
                        f"{html.escape(str(who))} — {ref['status']} — {when}")
                if ref["status"] == "pending":
                    confirms = fmt_history_date(
                        int(ref["created_ts"]) + REFERRAL_WINDOW_SECONDS)
                    line += (f"\n    started "
                             f"{fmt_history_date(int(ref['created_ts']))}"
                             f" · confirms at {confirms}")
                lines.append(line)
        rows = [[ibtn(t(lang, "btn_back_danger"), "nav:invite", slot="back",
                      style="danger")]]
        await show(update, "\n".join(lines), kb(rows))

    elif action == "redeem":
        store.set_state(user_id, "redeem_code", {})
        await show(update, prompt_card("pc_redeem_t", t(lang, "pc_redeem_l")),
                   kb([cancel_row()]))

    elif action == "search":
        store.set_state(user_id, "search_query", {})
        await show(update, prompt_card("pc_search_t", t(lang, "pc_search_l")),
                   kb([cancel_row()]))

    elif action == "policy":
        text = settings_text_html("policy_text") or t(lang, "policy_default")
        body = t(lang, "policy_title") + "\n\n" + text
        await show_card(update, body, body, kb([back_home_row(lang)]))

    elif action == "help":
        # Factory default is composed with premium icons at runtime
        # (default_help_text); an admin-edited help_text stays verbatim.
        text = settings_text_html("help_text") or default_help_text()
        if "No refunds" not in text:
            # Owner order 2026-11-28: the no-refunds notice rides the
            # Help VIEW even when an admin-edited help_text (verbatim
            # by design) replaces the factory body.
            text = text + "\n\n" + no_refund_help_section()
        rows = [[ibtn(t(lang, "m_support"), "nav:support", slot="help",
                      style="primary")],
                back_home_row(lang)]
        body = t(lang, "help_title") + "\n\n" + text
        await show_card(update, body, body, kb(rows))

    elif action == "support":
        if not support_enabled():
            await show(update, t(lang, "support_off"), kb([back_home_row(lang)]))
            return
        open_t = store.get_open_ticket(user_id)
        if open_t:
            rows = [[btn(t(lang, "btn_close_ticket"), f"sup_uclose:{open_t['id']}")],
                    back_home_row(lang)]
            await show(update, t(lang, "support_open_existing", tid=open_t["id"],
                                 status=open_t["status"]), kb(rows))
        else:
            text = prompt_card("pc_support_t", t(lang, "pc_support_l"))
            if config.SUPPORT_CONTACT:
                text += f"\n\n{config.SUPPORT_CONTACT}"
            await show(update, text, kb([cancel_row()]))
        store.set_state(user_id, "support_msg", {})

    elif action == "topup":
        addrs = pay_addresses()
        rows = [[ibtn(coin_label(coin), f"topup_coin:{coin}",
                      slot=coin_slot(coin), style="primary")]
                for coin in sorted(addrs)]
        bn_row = binance_menu_row()
        if bn_row:
            rows.append(bn_row)
        if not rows:
            await show(update, t(lang, "topup_no_addr"), kb([back_home_row(lang)]))
            return
        rows.append(back_home_row(lang))
        await show(update, t(lang, "topup_choose_coin"), kb(rows))

    else:
        await send_home(update, user_id)


async def nav_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    await query.answer()
    action = query.data.split(":", 1)[1]
    await open_section(update, context, action)


async def cat_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    await query.answer()
    user_id = update.effective_user.id
    lang = lang_of(user_id)
    cat_id = int(query.data.split(":", 1)[1])
    cat = store.get_category(cat_id)
    if not cat:
        await send_home(update, user_id)
        return
    products = store.list_products(cat_id)
    if products and any(delivery_type_of(pr) in ACCOUNT_DELIVERY_TYPES
                        for pr in products):
        # Account category (Telegram / WhatsApp / Render / iLovePDF):
        # country-first browse, never the plain product list.
        await _show_account_category(update, context, cat, products)
        return
    if not products:
        await show(update, t(lang, "no_products"),
                   kb([[btn(t(lang, "btn_back"), "nav:shop")]]))
        return
    rows = [[product_list_button(p)] for p in products]
    rows.append([btn(t(lang, "btn_back"), "nav:shop")])
    await show(update, t(lang, "choose_product", cat=cat["name_en"]), kb(rows))


def pname_html(p):
    """Product name for HTML payloads: a captured premium mark is
    re-injected as <tg-emoji> before the clean stored name; otherwise
    the stored name as-is (legacy/plain-emoji names carry their own
    leading emoji inside the name). The full span sidecar (name_emoji,
    wave 2.1 L5) wraps every OTHER captured mark inside the name."""
    name = apply_emoji_spans(p["name_en"],
                             emoji_sidecar_loads(p.get("name_emoji")),
                             True)
    eid = p.get("name_emoji_id")
    if eid:
        fb = html.escape(p.get("name_emoji_fb") or "")
        return f'<tg-emoji emoji-id="{eid}">{fb}</tg-emoji> {name}'
    return name


# --------------------------------------------------------------------------
# Account shop browse (integration step D): country-first for
# Telegram/WhatsApp, Render/iLovePDF as shelf products. NEVER shows
# the real name or phone before purchase (not even masked) — the
# country list carries only opaque counts, and the country page
# shows a count + price + Buy.
# --------------------------------------------------------------------------
_ACCOUNT_CAT_KEYS = {"telegram": "telegram", "whatsapp": "whatsapp",
                    "render": "render", "ilovepdf": "ilovepdf"}


def _account_category_id(label):
    for cat in store.list_categories():
        if (cat.get("name_en") or "").strip().lower() == label:
            return cat["id"]
    return None


async def _show_account_countries(update, context, platform, page=0):
    """Country-first browse for Telegram/WhatsApp: available-only
    countries, 8/page, NO sold-out buttons."""
    user_id = update.effective_user.id
    lang = lang_of(user_id)
    bridge = get_acct_bridge()
    back = kb([[btn(t(lang, "btn_back"), "nav:shop")]])
    if bridge is None:
        await show(update, "⚠️ The account service is unavailable "
                           "right now — try again later.", back)
        return
    try:
        data = bridge.browse_countries(platform, page)
    except Exception as exc:
        log.warning("account countries failed: %s", exc)
        await show(update, "⚠️ Could not load countries right now — "
                           "try again later.", back)
        return
    rows = []
    for c in data["countries"]:
        rows.append([ibtn(f"📱 {c['label']}",
                          f"acct:country:{platform}:{c['country_code']}",
                          slot="shop")])
    nav = []
    if data.get("has_prev"):
        nav.append(ibtn("⬅️ Prev",
                        f"acct:countries:{platform}:{data['page'] - 1}",
                        slot="back"))
    if data.get("has_next"):
        nav.append(ibtn("Next ➡️",
                        f"acct:countries:{platform}:{data['page'] + 1}",
                        slot="back"))
    if nav:
        rows.append(nav)
    rows.append([ibtn("🔔 Notify me when a country is back",
                      f"acct:restock_ask:{platform}", slot="topup")])
    rows.append([btn(t(lang, "btn_back"), "nav:shop")])
    title = (f"📱 {platform.capitalize()} accounts — pick a country\n"
             f"Only countries with accounts in stock are shown. "
             f"The phone number and name stay hidden until you buy.")
    await show(update, title, kb(rows))


async def _show_account_country(update, context, platform, cc):
    """One country: count + price + Buy (the buy stashes the
    country, then runs the normal review -> purchase flow)."""
    user_id = update.effective_user.id
    lang = lang_of(user_id)
    bridge = get_acct_bridge()
    back = kb([[btn(t(lang, "btn_back"), "nav:shop")]])
    if bridge is None:
        await show(update, "⚠️ The account service is unavailable "
                           "right now — try again later.", back)
        return
    try:
        countries = {c["country_code"]: c
                     for c in bridge.list_countries(platform)}
    except Exception as exc:
        log.warning("account country failed: %s", exc)
        await show(update, "⚠️ Could not load countries right now — "
                           "try again later.", back)
        return
    entry = countries.get(str(cc))
    if entry is None:
        await _show_account_countries(update, context, platform, 0)
        return
    product = wiring.shelf_product_for(store, f"{platform}_account")
    price = int((product or {}).get("price_cents") or 25)
    text = (f"📱 {entry['country_name']} — "
            f"{entry['count']} {platform.capitalize()} account"
            f"{'s' if entry['count'] != 1 else ''} in stock.\n\n"
            f"💵 Price: {fmt_usd(price)} each.\n"
            f"🔒 The phone number and name stay hidden until you buy.")
    rows = [[ibtn(f"🛒 Buy a {platform.capitalize()} account — "
                  f"{fmt_usd(price)}",
                  f"acct:buy:{platform}:{cc}", slot="shop",
                  style="primary")],
            [ibtn("⬅️ Countries",
                  f"acct:countries:{platform}:0", slot="back")],
            [btn(t(lang, "btn_back"), "nav:shop")]]
    await show(update, text, kb(rows))


async def _show_account_category(update, context, cat, products):
    """Each category opens ONLY itself. An empty category shows its
    OWN 'no accounts' message (Back + a restock alert for
    Telegram/WhatsApp) — it NEVER redirects to another category.
    The old 'but these are in stock' branch listed the other
    categories' buttons here, so a Telegram tap landed the buyer in
    Render — the owner reported it as a bug (2026-12-06)."""
    user_id = update.effective_user.id
    lang = lang_of(user_id)
    key = _ACCOUNT_CAT_KEYS.get((cat.get("name_en") or "").strip().lower())
    sections = wiring.account_shop_sections(store, get_acct_bridge())
    back = kb([[btn(t(lang, "btn_back"), "nav:shop")]])
    if sections["is_empty"]:
        await show(update, "📱 No accounts in stock right now — "
                           "check back soon.", back)
        return
    if key is None or sections.get(key, 0) == 0:
        # Empty category: stay in THIS category. No cross-category
        # buttons — a Telegram tap must never land the buyer in Render.
        rows = []
        if key in ("telegram", "whatsapp"):
            rows.append([ibtn("🔔 Notify me when a country is back",
                              f"acct:restock_ask:{key}", slot="topup")])
        rows.append([btn(t(lang, "btn_back"), "nav:shop")])
        await show(
            update,
            f"📱 No {cat['name_en']} accounts in stock right now — "
            f"check back soon.",
            kb(rows))
        return
    if key in ("telegram", "whatsapp"):
        await _show_account_countries(update, context, key, 0)
        return
    rows = [[product_list_button(p)] for p in products]
    rows.append([btn(t(lang, "btn_back"), "nav:shop")])
    await show(update,
               f"📂 {cat['name_en']} — {sections[key]} in stock. "
               f"Pick an account:", kb(rows))


# --- automatic OTP (in-app listener) --------------------------------------
# The OTPWatcher (factory) reads login codes from the account's own
# Telegram (777000) when the bot holds a live session. These two
# callbacks are what the bridge calls: deliver() routes the code to
# its rightful recipient only (that order's buyer, else the admin);
# admin_notify() reports events that need a human (session dead,
# delivery failed, timeout). Neither ever logs a code value.

async def _auto_otp_deliver(bot, order_id, phone, code, channel,
                            reminder: bool = False) -> bool:
    """Send a captured login code to its rightful recipient only.
    Buyer = the buyer of the most recent delivered order for this
    phone; admin-owned/test accounts go to the admin. The 2FA
    password is included when the account has one stored (the buyer
    needs it right after the code, as in the delivery message).
    Returns True when the message was sent. Never logs the code."""
    digits = "".join(ch for ch in str(phone or "") if ch.isdigit())
    if not digits or not code:
        return False
    recipient = None
    try:
        found = store.get_buyer_for_phone(digits, "telegram")
    except Exception:
        found = None
    if found and found.get("user_id"):
        recipient = int(found["user_id"])
    if recipient is None:
        try:
            recipient = _first_admin_id()
        except Exception:
            recipient = None
    if recipient is None:
        log.warning("auto-otp: no recipient for +%s (order %s)",
                    digits[-4:], order_id)
        return False
    # 2FA password (stored in the factory DB) — the buyer needs it
    # right after the code when 2FA is on.
    fa_password = None
    try:
        bridge = get_acct_bridge()
        if bridge is not None:
            row = bridge.store.get_account("telegram", digits) or {}
            if row.get("has_2fa"):
                fa_password = row.get("fa_password") or None
    except Exception:
        fa_password = None
    if reminder:
        text = (f"🔔 Reminder — your login code for +{digits} is "
                f"still:\n<code>{html.escape(str(code))}</code>\n\n"
                f"Use it within a few minutes — it expires fast. "
                f"Never share it.")
    else:
        text = (f"🔑 Login code for +{digits}:\n"
                f"<code>{html.escape(str(code))}</code>\n\n"
                f"Use it within a few minutes — it expires fast. "
                f"Never share it.")
        if fa_password:
            text += (f"\n\n🔒 2FA password: "
                     f"<code>{html.escape(str(fa_password))}</code>")
    try:
        await bot.send_message(recipient, text, parse_mode=ParseMode.HTML)
        return True
    except Exception as exc:
        log.warning("auto-otp: send to %s failed: %s", recipient, exc)
        return False


async def _auto_otp_admin_notify(bot, event: dict):
    """Notify the admin about an auto-OTP event that needs a human.
    event: {event, order_id, phone (masked), channel, detail, ts} —
    never a code value. Delivery failures carry a relay
    instruction so the admin knows exactly what to do."""
    try:
        admin_id = _first_admin_id()
    except Exception:
        admin_id = None
    if admin_id is None:
        return
    kind = str((event or {}).get("event") or "auto_otp")
    order_id = (event or {}).get("order_id")
    phone = (event or {}).get("phone") or ""
    detail = (event or {}).get("detail") or ""
    titles = {
        "session_dead": "⚠️ Auto-OTP: bot session died",
        "delivery_failed": "⚠️ Auto-OTP: code delivery failed",
        "delivery_no_callback": "⚠️ Auto-OTP: code captured, no delivery",
        "watch_timeout": "⏰ Auto-OTP: watch timed out",
    }
    title = titles.get(kind, f"ℹ️ Auto-OTP: {kind}")
    lines = [title, ""]
    if order_id is not None:
        lines.append(f"Order: #{order_id}")
    if phone:
        lines.append(f"Phone: {phone}")
    if detail:
        lines.append(detail)
    if kind == "delivery_failed":
        lines += ["",
                  "Relay: open the order and tap Get OTP for a fresh "
                  "code, or message the buyer directly."]
    elif kind == "session_dead":
        lines += ["",
                  "Relay: paste a fresh login code for this account "
                  "and the bot will re-log in with the stored 2FA "
                  "password."]
    elif kind == "watch_timeout":
        lines += ["",
                  "Relay: the buyer was sent manual login "
                  "instructions; tap Get OTP on the order for a "
                  "fresh code if they ask."]
    try:
        await bot.send_message(admin_id, "\n".join(lines))
    except Exception:
        pass


async def _start_auto_otp_for_live_bg(bridge, admin_id):
    """Background startup for the auto-OTP listener: listen-only
    watches for every live ('available') account, so a code for an
    admin-owned/test account is captured and routed to the admin.
    Never raises; never blocks startup."""
    try:
        started = await bridge.start_auto_otp_for_live(admin_id=admin_id)
        log.info("auto-OTP: listening on %d live account(s)", len(started))
    except asyncio.CancelledError:
        raise
    except BaseException:
        log.exception("auto-OTP: listen-only startup failed")


async def _restore_auto_otp_bg(bridge):
    """Background startup for the auto-OTP listener: re-attach the
    watches that were active when the bot last stopped (restart
    survival). The re-started watch does a history check first,
    so a code that arrived while the bot was down is caught if
    it is still fresh. Never raises; never blocks startup."""
    try:
        restored = await bridge.restore_auto_otp_watches()
        if restored:
            log.info("auto-OTP: restored %d watch(es) after restart",
                     len(restored))
    except asyncio.CancelledError:
        raise
    except BaseException:
        log.exception("auto-OTP: watch restore failed")


async def _acct_get_otp(update, context, order_id):
    """Buyer taps Get OTP on a delivered Telegram account: request
    a fresh login code from the factory session and DM it to the
    buyer only. The code is never logged."""
    query = update.callback_query
    user_id = update.effective_user.id
    order = store.get_order(order_id)
    if not order or order["user_id"] != user_id:
        await query.answer("❌", show_alert=True)
        return
    alloc = store.get_account_allocation(order_id)
    if not alloc or not alloc.get("phone"):
        await query.answer("No phone on this order.", show_alert=True)
        return
    bridge = get_acct_bridge()
    if bridge is None:
        await query.answer("⚠️ Account service unavailable.",
                           show_alert=True)
        return
    await query.answer("🔄 Requesting a fresh code…")
    try:
        result = await bridge.get_otp(alloc["phone"], "telegram")
    except Exception as exc:
        log.warning("get OTP failed for order %s: %s", order_id, exc)
        await context.bot.send_message(
            user_id, "⚠️ Could not get a login code right now — "
                     "ask the admin for help.")
        return
    if result.get("ok"):
        await context.bot.send_message(
            user_id,
            f"🔑 Login code for +{alloc['phone']}:\n"
            f"<code>{html.escape(str(result['code']))}</code>\n\n"
            f"Use it within a few minutes — it expires fast. "
            f"Never share it.",
            parse_mode=ParseMode.HTML)
        return
    reason = result.get("reason") or "code_not_found"
    detail = result.get("detail") or ""
    if reason == "already_authorized":
        text = ("This account is already logged in — the tdata / "
                "session logs in directly, no code needed.")
    elif reason == "code_not_found":
        # Both channels were tried and no code arrived yet: the
        # in-app listener (Telegram 777000 message) AND the SMS /
        # panel fetcher. The watcher keeps listening and will
        # deliver the code automatically the moment it arrives —
        # or the buyer can read it from their Telegram app / SMS
        # and paste it here (fast path).
        text = ("🔑 No code arrived yet — I checked both ways "
                "(the Telegram app message and SMS) and the "
                "watcher is still listening. The code will be "
                "sent here automatically the moment it arrives. "
                "You can also read it from your Telegram app or "
                "SMS and paste it here.")
        await context.bot.send_message(user_id, text)
        return
    else:
        text = (f"⚠️ Could not get a login code ({reason}). {detail} "
                f"Ask the admin for help.")
    await context.bot.send_message(user_id, text)


async def acct_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Account shop callbacks: acct:countries / acct:country /
    acct:buy / acct:getotp / acct:restock_ask."""
    query = update.callback_query
    user_id = update.effective_user.id
    parts = (query.data or "").split(":")
    action = parts[1] if len(parts) > 1 else ""
    try:
        if action == "countries":
            platform = parts[2]
            page = int(parts[3]) if len(parts) > 3 else 0
            await query.answer()
            await _show_account_countries(update, context, platform,
                                          page)
        elif action == "country":
            platform, cc = parts[2], parts[3]
            await query.answer()
            await _show_account_country(update, context, platform, cc)
        elif action == "buy":
            platform, cc = parts[2], parts[3]
            product = wiring.shelf_product_for(
                store, f"{platform}_account")
            if not product:
                await query.answer("❌", show_alert=True)
                return
            context.user_data["acct_country"] = {
                "pid": product["id"], "country": cc}
            await query.answer()
            await show_review(update, context, product, 1)
        elif action == "getotp":
            await _acct_get_otp(update, context, int(parts[2]))
        elif action == "restock_ask":
            platform = parts[2] if len(parts) > 2 else "telegram"
            await query.answer()
            store.set_state(user_id, "acct_restock_sub",
                            {"platform": platform})
            await show(update,
                       "🔔 Send the country dial code you want to be "
                       "notified about (e.g. 855 for Cambodia):",
                       kb([cancel_row()]))
        else:
            await query.answer("❌", show_alert=True)
    except Exception as exc:
        log.warning("acct callback failed: %s", exc, exc_info=True)
        try:
            await query.answer("⚠️ Something went wrong — try again.",
                               show_alert=True)
        except Exception:
            pass


def pname_plain(p):
    """Product name for plain-text-only surfaces (admin list button
    labels, data exports): fallback char + clean name when a premium
    mark was captured, else the stored name as-is."""
    if p.get("name_emoji_id"):
        fb = p.get("name_emoji_fb") or ""
        return f"{fb} {p['name_en']}" if fb else p["name_en"]
    return p["name_en"]


def cname_plain(cat, ar=False):
    """Category name for plain-text-only surfaces (see pname_plain)."""
    name = cat["name_ar" if ar else "name_en"]
    eid = cat.get("name_ar_emoji_id" if ar else "name_emoji_id")
    if eid:
        fb = cat.get("name_ar_emoji_fb" if ar else "name_emoji_fb") or ""
        return f"{fb} {name}" if fb else name
    return name


def category_button(cat):
    """User catalogue category button: a captured premium mark
    becomes the button's icon_custom_emoji_id with the clean name as
    the label; otherwise the shop slot icon + 📂 label (existing
    behaviour)."""
    eid = cat.get("name_emoji_id")
    if eid:
        return InlineKeyboardButton(
            cat["name_en"], callback_data=f"cat:{cat['id']}",
            icon_custom_emoji_id=eid)
    return ibtn(f"📂 {cat['name_en']}", f"cat:{cat['id']}", slot="shop")


def product_button(p, label, data=None, url=None, style=None):
    """A product button under the ADMIN-TYPED EMOJI RULE (Phase 2):
    a product name BEGINNING with the admin's own emoji keeps that
    emoji as the ONLY icon — the label goes out byte-for-byte with no
    premium icon attached (never double). Any other name gets the
    normal premium products-slot icon. A CAPTURED premium mark
    (name_emoji_id, Task 2) becomes the button's icon_custom_emoji_id
    and the label is the clean stored name (no fallback char)."""
    eid = p.get("name_emoji_id")
    if eid:
        kwargs = {"icon_custom_emoji_id": eid}
        if style and _STYLE_OK:
            kwargs["style"] = style
        if url is not None:
            return InlineKeyboardButton(label, url=url, **kwargs)
        return InlineKeyboardButton(label, callback_data=data, **kwargs)
    if _starts_with_emoji(p["name_en"]):
        if url is not None:
            kwargs = {}
            if style and _STYLE_OK:
                kwargs["style"] = style
            return InlineKeyboardButton(label, url=url, **kwargs)
        return btn(label, data, style=style)
    return ibtn(label, data, url=url, slot="products", style=style)


def product_title_html(p, rich_mode=True):
    """The product card title: the name AS TYPED; the premium
    products icon leads ONLY when the name doesn't already begin
    with the admin's own emoji. A CAPTURED premium mark renders as
    <tg-emoji> + clean name in rich mode, and as fallback char +
    clean name in the plain payload (plain cannot show premium).
    The full span sidecar (name_emoji, wave 2.1 L5) wraps every
    other captured mark inside the name in rich mode; plain mode
    keeps those fallback chars (they are part of the stored name)."""
    name = apply_emoji_spans(p["name_en"],
                             emoji_sidecar_loads(p.get("name_emoji")),
                             rich_mode)
    eid = p.get("name_emoji_id")
    if eid:
        fb = p.get("name_emoji_fb") or ""
        if rich_mode:
            return (f'<tg-emoji emoji-id="{eid}">'
                    f'{html.escape(fb)}</tg-emoji> <b>{name}</b>')
        return f"{html.escape(fb)} <b>{name}</b>" if fb else f"<b>{name}</b>"
    if _starts_with_emoji(p["name_en"]):
        return f"<b>{name}</b>"
    return f"{pe('products', '🛍')} <b>{name}</b>"


def product_mark(p):
    """The product's OWN emoji as (custom_emoji_id, plain_char):
    the captured premium mark (name_emoji_id + its fallback char)
    wins; else a plain emoji leading the stored name (the admin
    typed it as part of the name); else (None, None) — the product
    carries no mark of its own."""
    eid = p.get("name_emoji_id")
    if eid:
        return str(eid), (p.get("name_emoji_fb") or "📦")
    emoji, _rest = _split_leading_emoji(p.get("name_en") or "")
    if emoji:
        return None, emoji
    return None, None


def plan_clean_name(plan_name):
    """A plan's name WITHOUT a leading emoji token. Plan names are
    stored verbatim as typed, so a mark the admin led with survives
    only as its plain fallback char ('📦 SPOTIFY PREMIUM 1M' — the
    premium id was never captured for plans). Buyer surfaces render
    the PRODUCT's mark separately (owner 2026-11-29: plans carry
    the emoji he put on the product), so the token comes off here
    and never doubles."""
    _emoji, rest = _split_leading_emoji(plan_name or "")
    return rest


def plan_label_html(p, plan_name, rich_mode=True):
    """'{product mark} {clean plan name}' (name HTML-escaped) for
    buyer text surfaces. Rich mode wraps a captured premium mark in
    <tg-emoji>; plain mode uses its fallback char. A product with
    NO mark of its own renders the stored plan name VERBATIM —
    byte-identical to before this inheritance existed."""
    eid, mark = product_mark(p)
    if not mark:
        return html.escape(str(plan_name or ""))
    name = plan_clean_name(plan_name)
    if name == str(plan_name or "") and " " not in name \
            and _starts_with_emoji(name):
        return html.escape(name)  # a lone-emoji name is its own mark
    if rich_mode and eid:
        return (f'<tg-emoji emoji-id="{eid}">'
                f'{html.escape(mark)}</tg-emoji> '
                f'{html.escape(name)}')
    return f"{html.escape(mark)} {html.escape(name)}"


def plan_button(p, label, data, style=None):
    """Plan button under the same law as product_button: the
    PRODUCT's captured premium mark becomes the button's
    icon_custom_emoji_id with the clean label (never both); a
    plain-emoji product mark leads the label; no product mark →
    the plain btn() exactly as before."""
    eid, mark = product_mark(p)
    if eid:
        kwargs = {"icon_custom_emoji_id": eid}
        if style and _STYLE_OK:
            kwargs["style"] = style
        return InlineKeyboardButton(label, callback_data=data, **kwargs)
    if mark:
        return btn(f"{mark} {label}", data, style=style)
    return btn(label, data, style=style)


def product_list_button(p):
    """Catalogue product button (owner 2026-11-28, Qamify layout).

    COLOUR = plan structure (owner amendment, supersedes the 09:28
    stock-state colouring): GREEN (success) for a single-plan product,
    BLUE (primary) for a multi-plan product. The one carry-over from
    the stock-state rule: an EMPTY pool is RED (danger) — the button
    stays tappable and the card offers the stock-alert toggle.
    pool_stock None means no pool (file_shared ∞ / manual) — always
    purchasable.

    LABELS (reference card): single-plan "{name} · $X · {N} left"
    (live promo-aware unit price); multi-plan "{name} ▸ {K} Plans ·
    $min–$max · {N} left" with range endpoints zero-trimmed. The
    stock segment is omitted for pool-less products (no honest N)."""
    plans = store.plans_summary(p["id"])
    if plans["count"]:
        stock = plans["stock"]
        if plans["count"] == 1:
            label = f"{p['name_en']} · {fmt_usd(plans['min_cents'])}"
        elif plans["min_cents"] == plans["max_cents"]:
            label = (f"{p['name_en']} ▸ {plans['count']} Plans · "
                     f"{fmt_usd(plans['min_cents'])}")
        else:
            label = (f"{p['name_en']} ▸ {plans['count']} Plans · "
                     f"{fmt_usd_trim(plans['min_cents'])}"
                     f"–{fmt_usd_trim(plans['max_cents'])}")
        multi = plans["count"] >= 2
    else:
        stock = store.pool_stock(p)
        label = (f"{p['name_en']} · "
                 f"{fmt_usd(Store.unit_price_for(p, 1))}")
        multi = False
    if stock is not None:
        label += f" · {stock} left"
    if stock is not None and stock <= 0:
        style = "danger"
    elif multi:
        style = "primary"
    else:
        style = "success"
    return product_button(p, label, f"prod:{p['id']}", style=style)


def admin_table(headers, rows):
    """(rich, plain) for an admin list table: a REAL rich <table>
    plus line-identical plain lines (Phase 2 admin upgrade)."""
    rich_rows = [list(headers)] + [list(r) for r in rows]
    rich_html = rich.table(rich_rows)
    plain_lines = [" | ".join(headers)]
    plain_lines += [" | ".join(str(c) for c in r) for r in rows]
    return rich_html, plain_lines


def duration_text_of(p):
    if (p.get("duration_text") or "").strip():
        return p["duration_text"].strip()
    if p.get("duration_days"):
        return f"{p['duration_days']} days"
    return ""


def eta_text_of(p):
    """The pre-order ETA exactly as the admin typed it (stripped);
    '' when the product carries none."""
    if (p.get("eta_text") or "").strip():
        return p["eta_text"].strip()
    return ""


def eta_rendered(p, rich_mode):
    """The ETA with its premium-emoji sidecar applied for the
    payload being built (tg-emoji spans rich, fallback chars plain)."""
    return apply_emoji_spans(eta_text_of(p),
                             emoji_sidecar_loads(p.get("eta_emoji")),
                             rich_mode)


def input_prompt_of(p):
    """The checkout input prompt exactly as the admin typed it
    (stripped); '' when the product carries none."""
    if (p.get("input_prompt") or "").strip():
        return p["input_prompt"].strip()
    return ""


def input_prompt_rendered(p, rich_mode):
    """The input prompt with its premium-emoji sidecar applied for
    the payload being built (tg-emoji spans rich, fallback chars
    plain)."""
    return apply_emoji_spans(input_prompt_of(p),
                             emoji_sidecar_loads(p.get("input_emoji")),
                             rich_mode)


def product_needs_input(p):
    """True when a PLAIN purchase of this product must collect the
    buyer's input first (owner 2026-11-29): only manual / pre-order
    delivery with a non-empty admin-set prompt. Plan purchases never
    prompt — the caller checks plan_id is None."""
    return (delivery_type_of(p) in ("manual", "preorder")
            and bool(input_prompt_of(p)))


def warranty_effective(p, plan=None):
    """(text, emoji_sidecar) of the warranty that applies to a
    purchase (owner 2026-11-29): the plan's OWN warranty_text when
    set, else the product's warranty. An empty text means NO
    warranty line is shown: unset, or the product's standing
    'No Warranty' default (the product card's info table renders
    that default itself; the plan / waiting / order surfaces show
    a warranty line only when a real one is set)."""
    if plan is not None:
        wt = (plan.get("warranty_text") or "").strip()
        if wt:
            return plan["warranty_text"], plan.get("warranty_emoji") or ""
    wt = (p.get("warranty") or "").strip()
    if wt and wt != "No Warranty":
        return p["warranty"], p.get("warranty_emoji") or ""
    return "", ""


def warranty_line(p, plan=None, rich_mode=True):
    """One tidy '🛡️ <warranty>' line for buyer/admin cards, the
    admin text rendered with its premium-emoji sidecar for the
    payload being built; '' when no warranty is set."""
    wt, sidecar = warranty_effective(p, plan)
    if not wt:
        return ""
    return (f"{pe('policy', '🛡️')} "
            f"{apply_emoji_spans(wt, emoji_sidecar_loads(sidecar), rich_mode)}")


def preorder_badge_line(p, rich_mode):
    """The ⏳ Pre-order badge line for the product card (owner
    2026-11-29): the badge, plus 'delivery in <ETA>' when the admin
    set an ETA — the ETA itself is admin text, rendered with its
    premium-emoji sidecar for the payload being built."""
    icon = pe("hourglass", "⏳")
    if eta_text_of(p):
        return (f"{icon} <b>Pre-order</b> — delivery in "
                f"{eta_rendered(p, rich_mode)}")
    return f"{icon} <b>Pre-order</b> — delivered when it's ready"


def max_order_qty(p):
    """Per-order quantity cap: min(pool stock, product max_qty) for pooled
    types; max_qty alone for pool-less types (file_shared, manual)."""
    cap = max(1, int(p.get("max_qty") or 100))
    stock = store.pool_stock(p)
    if stock is None:
        return cap
    return min(stock, cap)


def _is_note_title(title):
    low = title.lower()
    return "note" in low or "important" in low


def section_icon(title):
    """Section heading icon by keyword (verified premium id where one
    exists in the bank, else the plain emoji)."""
    low = title.lower()
    if "plan" in low:
        return pe("check", "☑️")  # premium check (genre's red check-circle
        # has no verified bank id; check is the verified match)
    if "receive" in low:
        return pe("target", "🎯")
    if "access" in low:
        return pe("arrow", "➡️")
    if _is_note_title(title):
        # Owner Qamify alignment 2026-11-28: the Important / note
        # section HEADING carries the RED CROSS premium slot; the
        # warning slot stays on the individual '!' note lines.
        return pe("cross", "❌")
    if "warrant" in low:
        return pe("policy", "🛡")
    return pe("tag", "📌")


# --------------------------------------------------------------------------
# premium-emoji preservation (owner law 2026-11-28, bot-wide): when the
# admin types a custom (premium) emoji, Telegram delivers message.text
# with the plain FALLBACK char and the real custom_emoji_id in
# message.entities. Storing only the text throws the premium id away.
# Every admin-authored text surface therefore captures the entities at
# save time and persists them (names: leading-mark id+fallback columns
# PLUS a JSON span sidecar for every other mark, wave 2.1 L5; prose:
# a JSON span sidecar), and renderers re-inject <tg-emoji> in rich
# payloads while plain payloads keep the fallbacks.
# --------------------------------------------------------------------------
def _entity_field(ent, key, default=None):
    if isinstance(ent, dict):
        return ent.get(key, default)
    return getattr(ent, key, default)


def _utf16_to_py_index(text, utf16_offset):
    """Bot API entity offsets/lengths are UTF-16 code units; Python
    indexes code points. Convert a UTF-16 offset into `text`."""
    if utf16_offset <= 0:
        return 0
    idx = 0
    units = 0
    while idx < len(text) and units < utf16_offset:
        units += 2 if ord(text[idx]) > 0xFFFF else 1
        idx += 1
    return idx


def capture_custom_emojis(text, entities):
    """Every custom_emoji entity of a message -> a span dict
    {start, len, id, fallback} with start/len in PYTHON indices of
    `text` (converted from the Bot API UTF-16 offsets)."""
    text = str(text or "")
    spans = []
    for ent in entities or []:
        if _entity_field(ent, "type") != "custom_emoji":
            continue
        eid = _entity_field(ent, "custom_emoji_id")
        if eid is None:
            continue
        off = int(_entity_field(ent, "offset", 0) or 0)
        start = _utf16_to_py_index(text, off)
        end = _utf16_to_py_index(
            text, off + int(_entity_field(ent, "length", 0) or 0))
        if end <= start:
            continue
        spans.append({"start": start, "len": end - start,
                      "id": str(eid), "fallback": text[start:end]})
    spans.sort(key=lambda s: s["start"])
    return spans


def split_leading_custom_emoji(text, entities):
    """(clean_text, emoji_id, fallback) when a custom_emoji entity
    sits at offset 0: the stored text drops the fallback span plus
    ONE following space; the id + fallback persist alongside.
    Otherwise (text, None, '')."""
    text = str(text or "")
    for span in capture_custom_emojis(text, entities):
        if span["start"] == 0:
            clean = text[span["len"]:]
            if clean.startswith(" "):
                clean = clean[1:]
            return clean, span["id"], span["fallback"]
    return text, None, ""


def emoji_sidecar_dumps(spans):
    return json.dumps(spans, ensure_ascii=False) if spans else ""


def emoji_sidecar_loads(raw):
    if not raw:
        return []
    try:
        data = json.loads(raw)
    except (TypeError, ValueError):
        return []
    out = []
    for s in data if isinstance(data, list) else []:
        try:
            out.append({"start": int(s["start"]), "len": int(s["len"]),
                        "id": str(s["id"]),
                        "fallback": str(s.get("fallback", ""))})
        except (KeyError, TypeError, ValueError):
            continue
    return out


def apply_emoji_spans(raw, spans, rich_mode):
    """HTML-escape `raw`, wrapping each recorded custom-emoji span in
    <tg-emoji> when rich_mode; plain mode keeps the fallback chars
    (they are part of `raw`). Span indices are PYTHON indices into
    `raw`. Sound by construction: escaping is applied per segment,
    so a span can never be broken by an escape expansion."""
    raw = str(raw or "")
    if not spans:
        return html.escape(raw)
    out = []
    pos = 0
    for span in sorted(spans, key=lambda s: s["start"]):
        start, end = span["start"], span["start"] + span["len"]
        if start < pos or end > len(raw):
            continue
        out.append(html.escape(raw[pos:start]))
        fb = raw[start:end]
        if rich_mode:
            out.append(f'<tg-emoji emoji-id="{span["id"]}">'
                       f'{html.escape(fb)}</tg-emoji>')
        else:
            out.append(html.escape(fb))
        pos = end
    out.append(html.escape(raw[pos:]))
    return "".join(out)


_EMOJI_TOKEN_FMT = "\x01{}\x02"


def tokenise_emoji_spans(raw, spans, start_index=0):
    """Replace recorded spans with control-char tokens (template
    surfaces: tokens survive html-escaping and {placeholder}
    substitution; resolve_emoji_tokens then swaps in the markup).
    start_index offsets the token numbering when several texts are
    tokenised into one rendered output."""
    raw = str(raw or "")
    if not spans:
        return raw, []
    out = []
    pos = 0
    tokens = []
    for span in sorted(spans, key=lambda s: s["start"]):
        start, end = span["start"], span["start"] + span["len"]
        if start < pos or end > len(raw):
            continue
        out.append(raw[pos:start])
        out.append(_EMOJI_TOKEN_FMT.format(start_index + len(tokens)))
        tokens.append(span)
        pos = end
    out.append(raw[pos:])
    return "".join(out), tokens


def resolve_emoji_tokens(text, tokens, rich_mode):
    """tokens must be numbered globally (see tokenise_emoji_spans'
    start_index) across every text that fed this output."""
    for i, span in enumerate(tokens):
        if rich_mode:
            repl = (f'<tg-emoji emoji-id="{span["id"]}">'
                    f'{html.escape(span["fallback"])}</tg-emoji>')
        else:
            repl = span["fallback"]
        text = text.replace(_EMOJI_TOKEN_FMT.format(i), repl)
    return text


def wrap_spans_unescaped(raw, spans):
    """Wrap recorded spans in <tg-emoji> WITHOUT escaping the rest —
    for surfaces that insert the admin's text raw today (policy /
    help / wallet note / shop name payloads). Plain rendering of
    those surfaces keeps the raw text (fallbacks already inside)."""
    raw = str(raw or "")
    if not spans:
        return raw
    out = []
    pos = 0
    for span in sorted(spans, key=lambda s: s["start"]):
        start, end = span["start"], span["start"] + span["len"]
        if start < pos or end > len(raw):
            continue
        out.append(raw[pos:start])
        out.append(f'<tg-emoji emoji-id="{span["id"]}">'
                   f'{html.escape(raw[start:end])}</tg-emoji>')
        pos = end
    out.append(raw[pos:])
    return "".join(out)


def settings_text_html(key):
    """A Settings → Texts value with its captured custom-emoji spans
    re-injected as <tg-emoji> (policy / help single-payload cards)."""
    raw = store.get_setting(key) or ""
    spans = emoji_sidecar_loads(store.get_setting(f"{key}_emoji"))
    return wrap_spans_unescaped(raw, spans) if spans else raw


def shop_name_html(lang):
    """The shop name with any captured premium spans re-injected —
    for HTML surfaces that today render html.escape(shop_name())."""
    key = "shop_name_en" if lang == "en" else "shop_name_ar"
    raw = store.get_setting(key) or config.SHOP_NAME
    spans = emoji_sidecar_loads(store.get_setting(f"{key}_emoji"))
    return apply_emoji_spans(raw, spans, True) if spans \
        else html.escape(raw)


def _starts_with_emoji(line):
    """True when the admin's own line already opens with an emoji/symbol
    character — such feature lines keep the admin's emoji and do NOT get
    the premium check badge added (no double-badging)."""
    if not line:
        return False
    ch = line[0]
    if ord(ch) > 127 and not ch.isalnum():
        return True
    # Keycap-led lines (VERIFY_WAVE21 W21-L3): a keycap sequence
    # ('1️⃣') opens with an ASCII digit, so the test above misses
    # it and the badge was prepended next to the admin's own mark.
    # _split_leading_emoji already treats keycaps as emoji tokens
    # (wave 2.1 I1) — the feature path uses the SAME recognition,
    # so both paths agree about the same token.
    head = line.split(None, 1)[0] if line.strip() else ""
    return bool(head) and _is_keycap_token(head)


_KNOWN_SECTION_TITLES = {
    "YOUR PLAN", "YOU RECEIVE", "HOW YOU RECEIVE", "ACCESS DETAILS",
    "IMPORTANT NOTES", "WHAT YOU GET", "WHAT'S INCLUDED",
    "DELIVERY DETAILS", "PRODUCT DETAILS",
}


def _bare_caps_title(line):
    """The bare ALL-CAPS heading form (the owner's Qamify shape):
    'YOUR PLAN', 'ACCESS DETAILS:' — letters/spaces only, at least one
    letter, no lowercase, no digits, no sentence punctuation. Returns
    the cleaned title or None."""
    cand = (line or "").strip()
    if cand.endswith(":"):
        cand = cand[:-1].strip()
    if len(cand) < 3:
        return None
    if any(ch.islower() for ch in cand):
        return None
    if not any(ch.isupper() for ch in cand):
        # No genuinely CASED letter at all (wave 2.1 M1): caseless
        # scripts (Arabic, Hebrew, CJK) have no lowercase for the
        # islower test above to exclude sentences with, so EVERY
        # letters-and-spaces line would self-promote to a heading —
        # an Arabic « block's first body line became a bogus section
        # of its own. Caseless lines never promote via the caps path.
        return None
    if any(ch.isalpha() and ch.upper() == ch.lower() for ch in cand):
        # ANY caseless letter disqualifies the line (VERIFY_WAVE21
        # W21-M1): the isupper test above scans the WHOLE line, so a
        # caseless-script line carrying ONE Latin caps token ('خطة
        # VIP', 'תוכנית PRO') still promoted and split its block —
        # Arabic prose routinely embeds Latin plan names. A bare-caps
        # title may contain ONLY cased-script letters: a letter whose
        # upper() == lower() is caseless (Arabic/Hebrew/CJK) and
        # rejects the line outright.
        return None
    if not any(ch.isalpha() for ch in cand):
        return None
    if any(ch.isdigit() for ch in cand):
        return None
    if not all(ch.isalpha() or ch in " &'/.-" for ch in cand):
        return None
    return cand


_SEPARATOR_CHARS = set("━─⎯╌═―-–—")


def _is_separator_line(line):
    """A line consisting SOLELY of separator characters (length >= 3)
    is structural — the admin's own divider under a heading (the
    owner's real text uses '━━━…'). It is consumed silently wherever
    it appears; the renderer emits its own single divider per
    heading, so the admin's separator never renders as content."""
    s = (line or "").strip()
    return len(s) >= 3 and all(ch in _SEPARATOR_CHARS for ch in s)


def _is_keycap_token(tok):
    """A keycap emoji sequence: base char (digit, '#' or '*') +
    optional U+FE0F + U+20E3 — e.g. '1️⃣'. The base char is
    alphanumeric, so the generic token test in _split_leading_emoji
    rejects it as a word (wave 2.1 I1)."""
    if len(tok) < 2 or not tok.endswith("\u20e3"):
        return False
    base = tok[:-1]
    if base.endswith("\ufe0f"):
        base = base[:-1]
    return len(base) == 1 and base in "0123456789#*"


def _split_leading_emoji(line):
    """Split an optional leading emoji token off a line:
    ('✅', 'YOUR PLAN') for '✅ YOUR PLAN'; (None, line) when the
    first whitespace-separated token contains any alphanumeric
    character (a word, a price, '«TITLE'). Keycap sequences ('1️⃣')
    ARE emoji tokens despite their alphanumeric base. The emoji
    token is the admin's own — when it leads a heading it is
    captured and used AS the heading icon (admin-text-verbatim law:
    his emojis are never replaced by the keyword map)."""
    s = (line or "").strip()
    parts = s.split(None, 1)
    if len(parts) == 2:
        head, rest = parts
        # A token of '#' characters is the markdown heading marker,
        # not an emoji — leave it for the '#' heading form.
        if head and (_is_keycap_token(head)
                     or not any(ch.isalnum() for ch in head)) \
                and set(head) != {"#"}:
            return head, rest.strip()
    return None, s


def _detect_heading_form(s, next_line, next_next_line=""):
    """Heading detection on a line with any leading emoji already
    split off. Returns (title, opened_quote) or None."""
    if s.startswith("#"):
        title = s.lstrip("#").strip()
        opened = False
        if title.startswith("«"):
            title = title[1:].strip()
            opened = True
        if title.endswith("«"):
            title = title[:-1].strip()
            opened = True
        return (title, opened) if title else None
    if s.startswith("«"):
        cand = _bare_caps_title(s[1:])
        if cand:
            return cand, True
        return None
    cand = _bare_caps_title(s)
    if cand:
        nxt = (next_line or "").strip()
        if nxt.startswith("«") or cand.upper() in _KNOWN_SECTION_TITLES:
            return cand, False
        # separator evidence: heading, the admin's separator line,
        # then the «-wrapped block (the owner's real shape)
        if _is_separator_line(nxt) and \
                (next_next_line or "").strip().startswith("«"):
            return cand, False
    return None


def _detect_heading(line, next_line, next_next_line=""):
    """Detect a section heading in ANY of the forms the admin actually
    writes. Returns (title, opened_quote, admin_icon) or None —
    admin_icon is the admin's own leading emoji when he supplied one
    (used AS the heading icon), else None (keyword map applies).

    Forms: '# Title' / '#Title' / '## Title'; the bare ALL-CAPS line
    when a «-wrapped body follows it (or it is one of the known section
    titles, or a separator line + « block follows); the wrap-included
    form '«TITLE'; a '# Title «' whose opening quote rides on the
    heading line (opened_quote=True — the closing » then sits on the
    body's last line). ANY of these may carry the admin's own leading
    emoji ('✅ YOUR PLAN', '✅ # Your Plan'). The old parser knew ONLY
    '# Title', so the owner's real Qamify-shaped text (bare CAPS
    headings) parsed every section body line as a FEATURE — check
    badges inside sections and « » never stripped (owner live test
    2026-11-28 04:19 IST); the emoji-led form escaped detection the
    same way (owner live test 2026-11-28 09:22 IST)."""
    s = (line or "").strip()
    if not s:
        return None
    emoji, rest = _split_leading_emoji(s)
    if emoji is not None:
        det = _detect_heading_form(rest, next_line, next_next_line)
        if det is not None:
            return det[0], det[1], emoji
        return None
    det = _detect_heading_form(s, next_line, next_next_line)
    if det is not None:
        return det[0], det[1], None
    return None


def _upper_mapped_spans(title, spans):
    """Re-map custom-emoji spans taken against `title` onto
    title.upper(): upper() can CHANGE LENGTH (ß -> SS, the ﬀ
    ligature -> FF), shifting every later index (wave 2.1 L3 —
    spans computed on the raw title wrapped the wrong characters,
    e.g. a space, in the uppercased heading). A span boundary maps
    to the uppercased length of the original prefix before it."""
    if not spans:
        return spans
    out = []
    for s in spans:
        start = len(title[:s["start"]].upper())
        end = len(title[:s["start"] + s["len"]].upper())
        out.append(dict(s, start=start, len=end - start))
    return out


def _strip_structural_quotes(items, opened=False):
    """items: list of (kind, text, spans). The rule (owner, 2026-11-28):
    when a section's body contains a contiguous block wrapped in
    « ... », strip exactly those two marks (the <blockquote> is the
    quote). The block USUALLY spans the whole body, but it need not be
    the body's final lines: a '!' note line inside a note-titled section
    is appended AFTER the wrapped block, and the old rule — which
    only looked at the body's very first and very last lines — left
    both marks in place (post-ship verification 2026-11-28). So the
    closing » is the FIRST one at/after the opening «, wherever the
    block ends. `opened` covers the heading forms that carried the
    opening « themselves (and a closing » that rode out on an
    extracted '!' note line): the body's remaining mark is stripped
    too. Every other word stays byte-for-byte. Emoji spans ride along:
    removing the leading « shifts that line's spans by one."""
    if not items:
        return items
    kinds = [k for k, _t, _s in items]
    texts = [t for _k, t, _s in items]
    spans = [s for _k, _t, s in items]
    start = next((i for i, t in enumerate(texts)
                  if t.startswith("«")), None)
    if start is not None:
        end = next((j for j in range(start, len(texts))
                    if texts[j].endswith("»")), None)
    elif opened:
        # the heading carried the opening «: the closing » is the
        # body's LAST one (an in-section '!' note may follow it)
        end = next((j for j in range(len(texts) - 1, -1, -1)
                    if texts[j].endswith("»")), None)
    else:
        end = None
    stripped = set()
    if start is not None and (end is not None or opened):
        texts[start] = texts[start][1:]
        spans[start] = [dict(s, start=s["start"] - 1)
                        for s in spans[start] if s["start"] >= 1]
        stripped.add(start)
    if end is not None and (start is not None or opened):
        texts[end] = texts[end][:-1]
        stripped.add(end)
    for idx in sorted(stripped, reverse=True):
        if not texts[idx]:  # a lone-mark line the strip emptied
            texts.pop(idx)
            kinds.pop(idx)
            spans.pop(idx)
    while texts and not texts[0]:
        texts.pop(0)
        kinds.pop(0)
        spans.pop(0)
    while texts and not texts[-1]:
        texts.pop()
        kinds.pop()
        spans.pop()
    return list(zip(kinds, texts, spans))


def _unwrap_feature_blocks(features):
    """Group the pre-section FEATURE lines into render items:
    ("line", text, spans) or ("block", [(text, spans), ...]).
    A contiguous « ... » run among the features — a block with NO
    preceding heading (wave 2.1 L1) — is unwrapped exactly like a
    section body: the two marks come off and the lines render as
    ONE blockquote group WITHOUT added badges (the admin's mental
    model: « » always come off). Lines outside any block keep the
    feature treatment; an unterminated « run stays ordinary
    feature lines."""
    items = []
    i = 0
    while i < len(features):
        text, spans = features[i]
        if text.startswith("«"):
            end = next((j for j in range(i, len(features))
                        if features[j][0].endswith("»")), None)
            if end is not None:
                stripped = _strip_structural_quotes(
                    [("line", t, s) for t, s in features[i:end + 1]])
                items.append(("block",
                              [(t, s) for _k, t, s in stripped]))
                i = end + 1
                continue
        items.append(("line", text, spans))
        i += 1
    return items


def join_lines(lines, rich_mode=False):
    """THE shared rich-lines helper (Phase 0.6): Telegram rich HTML
    collapses raw newlines inside blockquotes/details (and long code
    spans), so a rich payload joins its lines with <br> while the
    plain payload keeps real newlines. Every multi-line body —
    descriptions, owner alerts, feed cards, delivery — builds its
    lines ONCE and renders both payloads through this helper, so the
    line structure is identical by construction."""
    return ("<br>" if rich_mode else "\n").join(lines)


def quote_lines(lines, rich_mode=False):
    """A blockquote whose lines stay line-per-line in BOTH modes."""
    return "<blockquote>" + join_lines(lines, rich_mode) + "</blockquote>"


def card_from_lines(header, body_lines):
    """(rich, plain) for a header + blockquote-body card (owner alerts
    and feed posts): identical line structure in both payloads."""
    rich = header + "<br><br>" + quote_lines(body_lines, True)
    plain = header + "\n\n" + quote_lines(body_lines, False)
    return rich, plain


# --------------------------------------------------------------------------
# smart input pass (Phase 0.7 — «خلي يكون ذكي ويفهم وكلشي»): tolerant,
# deterministic, fully local parsers shared by every input surface.
# Never reject a reasonable form — normalise/resolve it; only a true
# non-match fails, with a helpful example line at the surface.
# --------------------------------------------------------------------------
def parse_quantity(text, max_qty=None):
    """Quantities (surface 4): '5' -> 5, '+5' -> 5 (increment style),
    'all' / 'max' -> max_qty when a cap is known. None when the text
    is not a quantity (or 'all' has no cap to resolve against)."""
    s = str(text or "").strip().lower()
    if s in ("all", "max"):
        return int(max_qty) if max_qty else None
    if s.startswith("+"):
        s = s[1:]
    if s.isdigit():
        return int(s)
    return None


_DURATION_UNITS = {"d": 1, "day": 1, "days": 1, "w": 7, "week": 7,
                   "weeks": 7, "mo": 30, "month": 30, "months": 30}


def parse_duration_days(text):
    """Durations (surface 5): '15' -> 15, '15d' / '15 days' -> 15,
    '2 weeks' -> 14, '1 month' -> 30, '0' -> 0. ValueError otherwise."""
    s = str(text or "").strip().lower().replace(" ", "")
    if s.isdigit():
        return int(s)
    m = re.fullmatch(r"(\d+)([a-z]+)", s)
    if m and m.group(2) in _DURATION_UNITS:
        return int(m.group(1)) * _DURATION_UNITS[m.group(2)]
    raise ValueError("not a duration")


def resolve_user_ref(text):
    """User references (surface 8): '@username', bare 'username' or a
    numeric id -> the users-table row, or None."""
    s = str(text or "").strip()
    if not s:
        return None
    if s.lstrip("-").isdigit():
        return store.get_user(int(s))
    return store.user_by_username(s)


def _shift_spans(spans, base, text_len):
    """Spans of one source line, re-based to a substring of it that
    starts at `base` and is `text_len` long (kept only when fully
    inside)."""
    out = []
    for s in spans or []:
        start = s["start"] - base
        if start >= 0 and start + s["len"] <= text_len:
            out.append(dict(s, start=start))
    return out


def render_description(desc, rich_mode=False, emoji_map=None):
    """Smart description renderer (admin mini-format) — the ONE renderer
    used everywhere a description appears (product card, channel post,
    broadcast reuse):
      plain line   -> feature line, prefixed with the premium check icon
                      (unless the line already starts with the admin's
                      own emoji — kept as-is, never double-badged)
      heading      -> section: heading icon + TITLE IN CAPS + divider +
                      the section's lines inside ONE <blockquote>.
                      Headings are recognised in every form the admin
                      writes ('# Title', '#Title', bare ALL-CAPS lines,
                      '«TITLE') — see _detect_heading. A heading may
                      open with the admin's own emoji ('✅ YOUR PLAN'):
                      that emoji is captured and used AS the heading
                      icon; the keyword icon map applies only when he
                      supplied none. Separator lines (solely ━/─/⎯…
                      characters) are structural — consumed silently,
                      never rendered; the renderer emits its own single
                      divider under each heading. Section body lines
                      NEVER get badges.
      '! line'     -> important note: collected into an IMPORTANT NOTES
                      section (warning style), unless already inside a
                      note/important section, where it stays as a line.
    A section body wrapped in « ... » loses those two structural marks
    (the blockquote is the quote). A « ... » block with NO preceding
    heading is unwrapped the same way — one blockquote group, no
    badges (wave 2.1 L1). Admin text is HTML-escaped before any
    markup is applied.

    emoji_map: the description's captured custom-emoji spans (PYTHON
    indices into `desc`, from capture_custom_emojis at save time).
    Rich mode wraps each span in <tg-emoji>; plain mode keeps the
    fallback chars. A captured emoji leading a heading serves as
    that heading's icon in rich mode.

    rich_mode: Telegram's rich HTML collapses raw newlines inside
    <blockquote>/<details> into spaces (owner live bug 2026-11-28: the
    whole About section ran together). Rich output therefore joins
    EVERY line with <br>; the plain fallback keeps real newlines — one
    source line per rendered line in BOTH modes."""
    joiner = "<br>" if rich_mode else "\n"
    # Split into stripped lines, tracking each line's custom-emoji
    # spans (emoji_map indices are PYTHON offsets into the whole
    # stored description; re-based per line here).
    lines, line_spans = [], []
    offset = 0
    for ln in str(desc or "").split("\n"):
        stripped = ln.strip()
        base = offset + (len(ln) - len(ln.lstrip()))
        lines.append(stripped)
        line_spans.append(_shift_spans(emoji_map, base, len(stripped))
                          if stripped else [])
        offset += len(ln) + 1
    features, sections, notes = [], [], []
    current = None  # [title, items, opened, icon, head_spans, title_spans]
    for i, line in enumerate(lines):
        if not line:
            # A blank line INSIDE a section body is a paragraph break
            # and survives; anywhere else it is spacing and is skipped.
            if current is not None:
                current[1].append(("line", "", []))
            continue
        if _is_separator_line(line):
            continue  # the admin's own divider: structural, never content
        lspans = line_spans[i]
        following = [x for x in lines[i + 1:] if x]
        nxt = following[0] if following else ""
        nxt2 = following[1] if len(following) > 1 else ""
        det = _detect_heading(line, nxt, nxt2)
        if det is not None:
            title, opened, icon = det
            tpos = line.find(title) if title else -1
            tspans = (_shift_spans(lspans, tpos, len(title))
                      if tpos >= 0 else [])
            current = [title, [], opened, icon, lspans, tspans]
            sections.append(current)
        elif line.startswith("! "):
            content = line[2:].strip()
            cbase = 2 + (len(line[2:]) - len(line[2:].lstrip()))
            cspans = _shift_spans(lspans, cbase, len(content))
            if current is not None and _is_note_title(current[0]):
                current[1].append(("note", content, cspans))
            else:
                if current is not None and content.endswith("»"):
                    # the section's closing quote rode out on this
                    # extracted note line — strip it here and mark the
                    # section so its opening « is stripped too
                    content = content[:-1]
                    current[2] = True
                notes.append((content, cspans))
        elif current is None:
            features.append((line, lspans))
        else:
            current[1].append(("line", line, lspans))
    sections = [(title, _strip_structural_quotes(items, opened), icon,
                 hspans, tspans)
                for title, items, opened, icon, hspans, tspans in sections]
    out = []
    for fkind, *frest in _unwrap_feature_blocks(features):
        if fkind == "block":
            block_lines = [apply_emoji_spans(t, s, rich_mode)
                           for t, s in frest[0]]
            out.append(quote_lines(block_lines or ["—"], rich_mode))
            continue
        feat, fspans = frest
        if _starts_with_emoji(feat):
            out.append(apply_emoji_spans(feat, fspans, rich_mode))
        else:
            out.append(f"{pe('check', '✔️')} "
                       f"{apply_emoji_spans(feat, fspans, rich_mode)}")
    for title, items, icon, hspans, tspans in sections:
        out.append("")
        # the admin's own heading emoji IS the icon when he supplied
        # one (never replaced); the keyword map applies only when
        # he supplied none. A CAPTURED premium emoji there renders
        # as its <tg-emoji> in rich mode.
        icon_span = next((s for s in hspans
                          if s["start"] == 0 and s["fallback"] == icon),
                         None) if icon else None
        if icon_span is not None and rich_mode:
            head_icon = (f'<tg-emoji emoji-id="{icon_span["id"]}">'
                         f'{html.escape(icon)}</tg-emoji>')
        elif icon:
            head_icon = html.escape(icon)
        else:
            head_icon = section_icon(title)
        title_html = apply_emoji_spans(
            title.upper(), _upper_mapped_spans(title, tspans), rich_mode)
        out.append(f"{head_icon} <b>{title_html}</b>")
        out.append("⎯⎯⎯⎯⎯⎯⎯⎯")
        body = []
        for kind, txt, tsp in items:
            rendered = apply_emoji_spans(txt, tsp, rich_mode)
            body.append(f"{pe('warning', '⚠️')} {rendered}"
                        if kind == "note" else rendered)
        out.append(quote_lines(body or ["—"], rich_mode))
    if notes:
        out.append("")
        out.append(f"{pe('cross', '❌')} <b>{t('en', 'important_notes')}</b>")
        out.append("⎯⎯⎯⎯⎯⎯⎯⎯")
        body = [f"{pe('warning', '⚠️')} "
                f"{apply_emoji_spans(n, nsp, rich_mode)}"
                for n, nsp in notes]
        out.append(quote_lines(body, rich_mode))
    return join_lines(out, rich_mode)


def product_page_text(p):
    """The full product card text: auto details table + duration line +
    rendered description + bulk tiers + the quantity header line."""
    lang = "en"
    stock = store.pool_stock(p)
    if stock is None:
        stock_txt = t(lang, "unlimited") if delivery_type_of(p) in (
            "file_shared", "preorder") else "—"
    else:
        stock_txt = str(stock)
    if Store.flash_active(p):
        _nf = dict(p)
        _nf["flash_pct"] = None
        price_txt = (f"Was: <s>{usd_amount(Store.unit_price_for(_nf, 1))} USD</s> "
                     f"Now: <b>{usd_amount(Store.unit_price_for(p, 1))} USD</b>")
    elif Store.promo_active(p):
        price_txt = (f"Was: <s>{usd_amount(p['price_cents'])} USD</s> "
                     f"Now: <b>{usd_amount(p['promo_price_cents'])} USD</b>")
    else:
        price_txt = f"<b>{usd_amount(p['price_cents'])} USD</b>"
    lines = [product_title_html(p, rich_mode=False), "",
             f"{pe('price', '💎')} {t(lang, 'd_price')}: {price_txt}",
             f"{pe('stock', '📦')} {t(lang, 'd_stock')}: <b>{stock_txt}</b>",
             f"{pe('policy', '🛡')} {t(lang, 'd_warranty')}: "
             f"{apply_emoji_spans(p.get('warranty') or 'No Warranty', emoji_sidecar_loads(p.get('warranty_emoji')), False)}",
             f"{pe('bookmark', '🔖')} {t(lang, 'd_type')}: "
             f"{apply_emoji_spans(p.get('ptype'), emoji_sidecar_loads(p.get('ptype_emoji')), False) if p.get('ptype') else '—'}",
             f"{pe('bolt', '⚡')} {t(lang, 'd_delivery')}: {delivery_label(p)}",
             f"{pe('sold', '📊')} {t(lang, 'd_sold')}: "
             f"<b>{store.product_sold_count(p['id'])}</b>"]
    if Store.flash_active(p):
        left = _countdown_txt(int(p["flash_ends_ts"]) - int(time.time()))
        lines.insert(3, f"{pe('bolt', '⚡')} <b>Flash Sale "
                        f"−{int(p['flash_pct'])}%</b> · "
                        f"{pe('hourglass', '⏳')} ends in {left}")
    avg, n_ratings = store.product_rating(p["id"])
    if n_ratings >= 1:
        lines.append(f"{pe('star', '⭐')} Rating: ⭐ {avg} ({n_ratings})")
    dur = duration_text_of(p)
    if dur:
        lines.append(f"{pe('hourglass', '⏳')} {t(lang, 'r_duration')}: "
                     f"{apply_emoji_spans(dur, emoji_sidecar_loads(p.get('duration_emoji')), False)}")
    if delivery_type_of(p) == "preorder":
        lines.append(preorder_badge_line(p, False))
    desc = render_description(p.get("desc_en") or "",
                              emoji_map=emoji_sidecar_loads(
                                  p.get("desc_emoji_en")))
    if desc:
        lines += ["", f"<b>{t(lang, 'about_title')}</b>", desc]
    tiers = Store.tiers_of(p)
    if tiers:
        lines += ["", f"{pe('stats', '📊')} <b>{t(lang, 'bulk_title')}</b>"]
        for tier in tiers:
            lines.append(f"• {tier['min_qty']}+ → "
                         f"{usd_amount(tier['price_cents'])} USD each")
    lines += ["", f"🚀 {t(lang, 'choose_qty')}"]
    return "\n".join(lines)


def product_rich_html(p):
    """The rich rendering of the product card (owner's IMG_5448 target):
    name line, the info TABLE (Price / In stock / Warranty / Type /
    Delivery / Sold, live values), Bulk Discounts with divider + tier
    lines, the About section COLLAPSED in <details> with its hint line,
    and the 'Choose a quantity' footer. Buttons are the REAL inline
    keyboard (product_card_markup) passed as reply_markup."""
    lang = "en"
    stock = store.pool_stock(p)
    if stock is None:
        stock_txt = (t(lang, "unlimited")
                     if delivery_type_of(p) in ("file_shared", "preorder")
                     else "—")
    else:
        stock_txt = str(stock)
    if Store.flash_active(p):
        _nf = dict(p)
        _nf["flash_pct"] = None
        price_txt = (f"Was: <s>{usd_amount(Store.unit_price_for(_nf, 1))} USD</s> "
                     f"Now: <b>{usd_amount(Store.unit_price_for(p, 1))} USD</b>")
    elif Store.promo_active(p):
        price_txt = (f"Was: <s>{usd_amount(p['price_cents'])} USD</s> "
                     f"Now: <b>{usd_amount(p['promo_price_cents'])} USD</b>")
    else:
        price_txt = f"<b>{usd_amount(p['price_cents'])} USD</b>"
    rows = [
        [f"{pe('price', '💎')} {t(lang, 'd_price')}", price_txt],
        [f"{pe('stock', '📦')} {t(lang, 'd_stock')}", f"<b>{stock_txt}</b>"],
        [f"{pe('policy', '🛡')} {t(lang, 'd_warranty')}",
         apply_emoji_spans(p.get("warranty") or "No Warranty",
                           emoji_sidecar_loads(p.get("warranty_emoji")),
                           True)],
        [f"{pe('bookmark', '🔖')} {t(lang, 'd_type')}",
         apply_emoji_spans(p.get("ptype"),
                           emoji_sidecar_loads(p.get("ptype_emoji")),
                           True) if p.get("ptype") else "—"],
        [f"{pe('bolt', '⚡')} {t(lang, 'd_delivery')}", delivery_label(p)],
        [f"{pe('sold', '📊')} {t(lang, 'd_sold')}",
         f"<b>{store.product_sold_count(p['id'])}</b>"],
    ]
    if Store.flash_active(p):
        left = _countdown_txt(int(p["flash_ends_ts"]) - int(time.time()))
        rows.insert(1, [f"{pe('bolt', '⚡')} Flash Sale",
                        f"<b>−{int(p['flash_pct'])}%</b> · "
                        f"ends in {left}"])
    dur = duration_text_of(p)
    if dur:
        rows.append([f"{pe('hourglass', '⏳')} {t(lang, 'r_duration')}",
                     apply_emoji_spans(
                         dur, emoji_sidecar_loads(p.get("duration_emoji")),
                         True)])
    avg, n_ratings = store.product_rating(p["id"])
    if n_ratings >= 1:
        rows.append([f"{pe('star', '⭐')} Rating",
                     f"⭐ {avg} ({n_ratings})"])
    parts = [product_title_html(p), "", rich.table(rows)]
    if delivery_type_of(p) == "preorder":
        parts.append(preorder_badge_line(p, True))
    tiers = Store.tiers_of(p)
    if tiers:
        parts += ["", f"{pe('stats', '📊')} <b>{t(lang, 'bulk_title')}</b>",
                  "⎯⎯⎯⎯⎯⎯⎯⎯"]
        for tier in tiers:
            parts.append(f"• {tier['min_qty']}+ → "
                         f"{usd_amount(tier['price_cents'])} USD each")
    desc = render_description(p.get("desc_en") or "", rich_mode=True,
                              emoji_map=emoji_sidecar_loads(
                                  p.get("desc_emoji_en")))
    if desc:
        parts += ["",
                  f"<details><summary>{t(lang, 'about_title')}</summary>"
                  f"{desc}</details>",
                  t(lang, "about_hint")]
    parts += ["", f"<blockquote>{pe_id(EMOJI_ROCKET, '🚀')} "
                  f"{t(lang, 'choose_qty')}</blockquote>"]
    return "\n".join(parts)


QTY_PRESETS = (1, 5, 10, 25, 50, 100, 250)


def product_card_markup(p, watching=False):
    """Card buttons, owner layout: [BUY ON WEBSITE ↗] (only when a website
    URL is set) / quantity presets (primary) / [Custom Quantity][Refresh] /
    [« Back to Shop][🏠 Home]. Out of stock (pooled, stock = 0): the grid
    is replaced by the stock-alert toggle; Refresh/Back/Home stay."""
    lang = "en"
    pid = p["id"]
    rows = []
    website = (store.get_setting("website_url") or "").strip()
    if website:
        rows.append([ibtn(t(lang, "btn_website"), url=website, slot="link",
                          style="success")])
    mx = max_order_qty(p)
    if mx <= 0:
        if store.pool_stock(p) == 0:
            if watching:
                rows.append([ibtn("🔕 Remove Stock Alert", f"watch:{pid}",
                                  slot="bolt", style="primary")])
            else:
                rows.append([ibtn("🔔 Notify me when available", f"watch:{pid}",
                                  slot="bolt")])
            rows.append([ibtn(t(lang, "btn_refresh"), f"refresh:{pid}",
                              slot="bolt")])
        else:
            rows.append([ibtn(t(lang, "out_of_stock"), "nav:shop", slot="cross")])
    else:
        # Quick-buy (owner 2026-11-28, HMK layout): one GREEN full-width
        # [Buy — $unit] above the preset grid; tapping it takes the exact
        # preset-1 path (qty:{pid}:1 -> review card for quantity 1).
        rows.append([ibtn(f"Buy — ${usd_amount(Store.unit_price_for(p, 1))}",
                          f"qty:{pid}:1", slot="products", style="success")])
        grid = [n for n in QTY_PRESETS if n < mx] + ["all"]
        row = []
        for item in grid:
            if item == "all":
                row.append(ibtn(f"All ({mx})", f"qty:{pid}:all",
                                slot="products", style="primary"))
            else:
                row.append(ibtn(str(item), f"qty:{pid}:{item}",
                                slot="products", style="primary"))
            if len(row) == 4:
                rows.append(row)
                row = []
        if row:
            rows.append(row)
        rows.append([ibtn(t(lang, "btn_custom_qty"), f"qtyc:{pid}", slot="settings"),
                     ibtn(t(lang, "btn_refresh"), f"refresh:{pid}", slot="bolt")])
    rows.append([ibtn(t(lang, "btn_back_shop"), "nav:shop", slot="back"),
                 ibtn(t(lang, "btn_home"), "nav:home", slot="home")])
    return kb(rows)


def product_card_media(p):
    """InputRichMessageMedia bindings (Bot API 10.2) attaching the
    product photo to the card's rich message: the HTML references it
    as tg://photo?id=product_photo; the binding carries the file_id."""
    photo = (p.get("photo_file_id") or "").strip()
    if not photo:
        return None
    return [{"id": "product_photo",
             "media": {"type": "photo", "media": photo}}]


def product_card_rich_html(p):
    """The product card rich body WITH the photo on top (Task 10): a
    photo block (<img> referencing the media binding) followed by the
    full rich card (title + info table + bulk + About). Without a
    photo it is exactly product_rich_html."""
    if product_card_media(p):
        return ('<img src="tg://photo?id=product_photo">'
                + product_rich_html(p))
    return product_rich_html(p)


def _pool_stock_text(p, stock):
    """Stock cell text mirroring the product card: a pool-less type
    reads Unlimited (file_shared) or — (manual); a pool reads its N."""
    if stock is None:
        return (t("en", "unlimited")
                if delivery_type_of(p) == "file_shared" else "—")
    return str(stock)


def plan_stock_text(plan):
    """One plan's Stock cell: "{N} left", "Sold out", or the
    pool-less rendering (Unlimited / —)."""
    stock = store.plan_stock(plan)
    if stock is None:
        prod = store.get_product(plan["product_id"]) or {}
        return _pool_stock_text(prod, None)
    return f"{stock} left" if stock > 0 else "Sold out"


def plans_page_text(p, plans):
    """Plain rendering of the multi-plan card: title, the stored
    description (verbatim, as the single-plan card renders it), one
    line per plan, and the rocket footer."""
    lines = [product_title_html(p, rich_mode=False), ""]
    desc = render_description(p.get("desc_en") or "",
                              emoji_map=emoji_sidecar_loads(
                                  p.get("desc_emoji_en")))
    if desc:
        lines += [f"<b>{t('en', 'about_title')}</b>", desc, ""]
    for pl in plans:
        line = (f"• {plan_label_html(p, pl['name'], rich_mode=False)} — "
                f"{fmt_usd(pl['price_cents'])} · "
                f"{plan_stock_text(pl)}")
        wline = warranty_line(p, pl, rich_mode=False)
        if wline:
            line += f" · {wline}"
        lines.append(line)
    lines += ["", "🚀 Tap a plan below to see details and order"]
    return "\n".join(lines)


def plans_rich_html(p, plans):
    """Rich rendering of the multi-plan card (owner amendment
    2026-11-28): title, the description in the same collapsed About
    block the single-plan rich card uses, a REAL table with columns
    Plan | Price | Stock (one row per plan), and the rocket footer
    as a muted <blockquote> carrying the owner's own premium
    rocket (EMOJI_ROCKET) — the same footer treatment as the /shop
    home card."""
    parts = [product_title_html(p), ""]
    desc = render_description(p.get("desc_en") or "", rich_mode=True,
                              emoji_map=emoji_sidecar_loads(
                                  p.get("desc_emoji_en")))
    if desc:
        parts += [f"<details><summary>{t('en', 'about_title')}</summary>"
                  f"{desc}</details>", t("en", "about_hint"), ""]
    rows = [["<b>Plan</b>", "<b>Price</b>", "<b>Stock</b>"]]
    for pl in plans:
        rows.append([plan_label_html(p, pl["name"], rich_mode=True),
                     fmt_usd(pl["price_cents"]),
                     plan_stock_text(pl)])
    parts += [rich.table(rows)]
    # Warranty (owner 2026-11-29): one line per plan under the
    # table, only for plans with an effective warranty (their own,
    # or inherited from the product).
    wlines = []
    for pl in plans:
        wline = warranty_line(p, pl, rich_mode=True)
        if wline:
            wlines.append(
                f"{plan_label_html(p, pl['name'], rich_mode=True)}: "
                f"{wline}")
    if wlines:
        parts += [""] + wlines
    parts += ["",
              f"<blockquote>{pe_id(EMOJI_ROCKET, '🚀')} "
              f"Tap a plan below to see details and order</blockquote>"]
    return "\n".join(parts)


def plans_card_rich_html(p, plans):
    """The plans rich body WITH the product photo bound on top —
    the same Bot API 10.2 media binding the single-plan card uses."""
    if product_card_media(p):
        return ('<img src="tg://photo?id=product_photo">'
                + plans_rich_html(p, plans))
    return plans_rich_html(p, plans)


def plans_card_markup(p, plans, watching=False):
    """Multi-plan card buttons (owner amendment): one full-width
    button per plan — GREEN while the plan has stock, RED when sold
    out (its tap answers a sold-out alert, never a purchase) — then
    a BLUE Refresh (re-renders this card via refresh:{pid}) and a
    RED « Back to Shop. When every plan is empty the stock-alert
    toggle the single-plan card offers is kept."""
    pid = p["id"]
    _eid, _mark = product_mark(p)
    rows = []
    for pl in plans:
        stock = store.plan_stock(pl)
        disp = plan_clean_name(pl["name"]) if _mark else pl["name"]
        label = f"{disp} · {fmt_usd(pl['price_cents'])}"
        if stock is not None:
            label += (f" · {stock} left" if stock > 0
                      else " · Sold out")
        style = ("danger" if stock is not None and stock <= 0
                 else "success")
        rows.append([plan_button(p, label, f"plan:{pl['id']}",
                                 style=style)])
    total = store.plans_summary(pid)["stock"]
    if total is not None and total <= 0:
        if watching:
            rows.append([ibtn("🔕 Remove Stock Alert", f"watch:{pid}",
                              slot="bolt", style="primary")])
        else:
            rows.append([ibtn("🔔 Notify me when available",
                              f"watch:{pid}", slot="bolt")])
    rows.append([ibtn(t("en", "btn_refresh"), f"refresh:{pid}",
                      slot="bolt", style="primary")])
    rows.append([ibtn(t("en", "btn_back_shop"), "nav:shop",
                      slot="back", style="danger")])
    return kb(rows)


async def show_product_card(update, p, watching=False):
    """Render the product purchase card as ONE message (Task 10):
    when the product has a photo, a single rich message carries the
    photo at the top + the full rich card body + the real keyboard
    (Bot API 10.2 media binding). Refresh / watch / quantity taps
    re-edit that same message in place (editMessageText +
    rich_message, media re-bound) so the photo survives edits. If the
    rich-with-media call is rejected, fall back to the previous
    two-message layout (photo, then card) rather than losing the
    card — and log which path was taken. No photo → the single text
    card, unchanged.

    A product with active PLANS renders the multi-plan card instead
    (plans table + per-plan buttons) through the same photo/rich
    plumbing; plan-less products take the original path untouched."""
    plans = store.list_plans(p["id"])
    if plans:
        text = plans_page_text(p, plans)
        markup = plans_card_markup(p, plans, watching=watching)
        photo = (p.get("photo_file_id") or "").strip()
        if not photo:
            await show_card(update, plans_rich_html(p, plans), text,
                            markup)
            return
        bot_obj = update.get_bot()
        chat = update.effective_chat
        query = update.callback_query
        media = product_card_media(p)
        rich_html = plans_card_rich_html(p, plans)
        try:
            if query and query.message:
                await rich.edit_rich(bot_obj, chat.id,
                                     query.message.message_id,
                                     rich_html, text, markup,
                                     media=media, strict=True)
            else:
                await rich.send_rich(bot_obj, chat.id, rich_html,
                                     text, markup, media=media,
                                     strict=True)
            log.info("product card path=rich-media plans product=%s",
                     p["id"])
            return
        except Exception:
            log.warning("product card path=two-message fallback "
                        "plans product=%s", p["id"], exc_info=True)
        try:
            await chat.send_photo(
                photo, caption=f"<b>{pname_html(p)}</b>",
                parse_mode=ParseMode.HTML)
        except Exception:
            pass
        await show_card(update, plans_rich_html(p, plans), text, markup)
        return
    text = product_page_text(p)
    markup = product_card_markup(p, watching=watching)
    photo = (p.get("photo_file_id") or "").strip()
    if not photo:
        await show_card(update, product_rich_html(p), text, markup)
        return
    bot_obj = update.get_bot()
    chat = update.effective_chat
    query = update.callback_query
    media = product_card_media(p)
    rich_html = product_card_rich_html(p)
    try:
        if query and query.message:
            await rich.edit_rich(bot_obj, chat.id,
                                 query.message.message_id, rich_html,
                                 text, markup, media=media, strict=True)
        else:
            await rich.send_rich(bot_obj, chat.id, rich_html, text,
                                 markup, media=media, strict=True)
        log.info("product card path=rich-media product=%s", p["id"])
        return
    except Exception:
        log.warning("product card path=two-message fallback product=%s",
                    p["id"], exc_info=True)
    try:
        await chat.send_photo(
            photo, caption=f"<b>{pname_html(p)}</b>",
            parse_mode=ParseMode.HTML)
    except Exception:
        pass
    await show_card(update, product_rich_html(p), text, markup)


async def prod_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    await query.answer()
    user_id = update.effective_user.id
    pid = int(query.data.split(":", 1)[1])
    p = store.get_product(pid)
    if not p or not p["active"] or p.get("deleted"):
        await send_home(update, user_id)
        return
    await show_product_card(update, p,
                            watching=store.is_watching(user_id, pid))


async def refresh_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Re-render THIS product card in place with fresh stock/sold/price."""
    query = update.callback_query
    await query.answer("🔄")
    user_id = update.effective_user.id
    pid = int(query.data.split(":", 1)[1])
    p = store.get_product(pid)
    if not p or not p["active"] or p.get("deleted"):
        await send_home(update, user_id)
        return
    await show_product_card(update, p,
                            watching=store.is_watching(user_id, pid))


async def watch_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Toggle the per-user stock alert for an out-of-stock product."""
    query = update.callback_query
    user_id = update.effective_user.id
    pid = int(query.data.split(":", 1)[1])
    p = store.get_product(pid)
    if not p or p.get("deleted"):
        await query.answer("❌", show_alert=True)
        return
    if store.is_watching(user_id, pid):
        store.remove_watch(user_id, pid)
        await query.answer("🔕 Stock alert removed")
        watching = False
    else:
        store.add_watch(user_id, pid)
        await query.answer("🔔 We'll notify you when it's back in stock!")
        watching = True
    await show_product_card(update, p, watching=watching)


async def fire_stock_watch_alerts(context, p):
    """DM every watcher of a product whose stock just crossed 0 -> positive
    (the caller invokes this ONLY on such a load, so it fires exactly once
    per crossing). Exactly-once per restock (wave 3): a watcher whose DM
    lands is REMOVED from stock_watches, so the next restock only reaches
    users who subscribed again; banned users are dropped silently; a
    Forbidden DM (bot blocked / account gone) drops the row too, while a
    transient failure keeps the watch so a later restock can still reach
    them. A failure here never breaks the stock-add that triggered it."""
    if not p:
        return
    stock = store.pool_stock(p)
    if not stock:
        return
    text = (f"{pe('fire', '🔥')} <b>BACK IN STOCK</b>\n\n"
            f"<b>{pname_html(p)}</b>\n"
            f"{pe('price', '💎')} Price: {fmt_usd(Store.unit_price_for(p, 1))}\n"
            f"{pe('stock', '📦')} In stock: {stock}")
    markup = kb([[ibtn("🛒 Buy", url=product_deep_link(p),
                       slot="products", style="primary")]])
    for uid in store.watchers_of(p["id"]):
        if store.is_banned(uid):
            store.remove_watch(uid, p["id"])
            continue
        try:
            await context.bot.send_message(uid, text,
                                           reply_markup=markup,
                                           parse_mode=ParseMode.HTML)
            store.remove_watch(uid, p["id"])
        except Forbidden:
            # FIX (wave-3 verification): the user blocked the bot (or
            # deleted their account) — the watch can NEVER land, so
            # drop the row instead of retrying it on every restock.
            store.remove_watch(uid, p["id"])
        except Exception:
            log.warning("restock DM failed for user %s (product %s)",
                        uid, p["id"])


async def maybe_fire_restock_alerts(context, pid, stock_before):
    """Fire the back-in-stock DMs when a stock-add moved a product from
    0 to positive stock. EVERY stock-add path routes through here (scan
    confirm, mailpass wizard, force re-add of sold items, file loads)
    so a restock can never silently skip its watchers. Never raises:
    a notify failure is logged and the stock-add stands."""
    try:
        if stock_before != 0:
            return
        p = store.get_product(pid)
        if p and store.pool_stock(p):
            await fire_stock_watch_alerts(context, p)
    except Exception:
        log.warning("restock alerts failed for product %s", pid,
                    exc_info=True)


# --------------------------------------------------------------------------
# review / confirm / insufficient-balance cards
# --------------------------------------------------------------------------
def review_totals(p, qty, user_id):
    """(unit, list_total, tier_discount, final_total, tier) — the unit
    price resolves promo -> bulk tier -> base via Store.unit_price_for;
    the buyer's loyalty tier % then discounts the order total."""
    unit = Store.unit_price_for(p, qty)
    list_total = unit * qty
    tier = store.user_tier(user_id)
    discount = Store.tier_discount_cents(list_total, tier["discount_pct"])
    return unit, list_total, discount, list_total - discount, tier


def review_coupon_for(user_data, p, qty, user_id):
    """(code, discount_cents) for the coupon stored against this
    exact review (pid + qty must match), validated LIVE against the
    post-tier total; (None, 0) when absent or no longer valid."""
    entry = (user_data or {}).get("review_coupon")
    if not entry or entry.get("pid") != p["id"] \
            or entry.get("qty") != qty:
        return None, 0
    _u, _lt, _disc, post_tier, _t = review_totals(p, qty, user_id)
    try:
        c = store.validate_coupon(entry["code"], user_id, p["id"],
                                  post_tier)
    except CouponError:
        return None, 0
    return c["code"], Store.coupon_discount(c, post_tier)


def review_parts(p, qty, user_id, coupon_code=None, coupon_discount=0):
    """(text, markup) for the review card. Totals come from review_totals
    — the same math Store.purchase charges; a coupon applies LAST."""
    lang = "en"
    unit, _list_total, discount, total, tier = review_totals(p, qty, user_id)
    total = max(0, total - coupon_discount)
    lines = [f"<b>{pname_html(p)}</b>",
             t(lang, "review_title"), ""]
    if p.get("_plan_name"):
        lines.append(
            f"Plan: {plan_label_html(p, p['_plan_name'], rich_mode=False)}")
    lines += [f"{t(lang, 'r_quantity')}: {qty}",
              f"{t(lang, 'r_unit')}: {usd_amount(unit)} USD"]
    dur = duration_text_of(p)
    if dur:
        lines.append(f"{pe('hourglass', '⏳')} {t(lang, 'r_duration')}: "
                     f"{html.escape(dur)}")
    lines.append(f"{t(lang, 'r_delivery')}: {delivery_label(p)}")
    if discount > 0:
        lines.append(f"{pe('medal', '🏅')} {tier['name']} discount "
                     f"({tier['discount_pct']}%): "
                     f"-{usd_amount(discount)} USD")
    if coupon_code:
        lines.append(f"{pe('redeem', '🎟')} Coupon "
                     f"<code>{html.escape(coupon_code)}</code>: "
                     f"-{usd_amount(coupon_discount)} USD")
    lines += ["", f"{pe('money_bag', '💰')} {t(lang, 'r_total')}: "
                  f"{usd_amount(total)} USD", "", t(lang, "review_note")]
    if coupon_code:
        coupon_row = [ibtn("Remove coupon", "coupon_off", slot="cross",
                           style="danger")]
    else:
        coupon_row = [ibtn("Have a coupon?", f"coupon:{p['id']}:{qty}",
                           slot="redeem")]
    rows = [
        [ibtn(t(lang, "btn_confirm_pay", total=usd_amount(total)),
              f"buyes:{p['id']}:{qty}", slot="check", style="success")],
        coupon_row,
        [ibtn(t(lang, "btn_change_qty"), f"prod:{p['id']}", slot="products"),
         ibtn(t(lang, "btn_back"), f"prod:{p['id']}", slot="back")],
        [ibtn(t(lang, "btn_cancel"), "nav:shop", slot="cross", style="danger")],
    ]
    return "\n".join(lines), kb(rows)


def review_rich(p, qty, user_id, coupon_code=None, coupon_discount=0):
    """The rich rendering of the review card: name + title + the
    Quantity / Unit price / Duration / Delivery / Total data as a REAL
    table + the deduction note. Buttons stay the real inline keyboard."""
    lang = "en"
    unit, _list_total, discount, total, tier = review_totals(p, qty, user_id)
    total = max(0, total - coupon_discount)
    rows = [[t(lang, "r_quantity"), f"<code>{qty}</code>"],
            [t(lang, "r_unit"), f"<code>{usd_amount(unit)} USD</code>"]]
    if p.get("_plan_name"):
        rows.insert(0, ["Plan",
                        plan_label_html(p, p["_plan_name"],
                                        rich_mode=True)])
    dur = duration_text_of(p)
    if dur:
        rows.append([f"{pe('hourglass', '⏳')} {t(lang, 'r_duration')}",
                     f"<code>{html.escape(dur)}</code>"])
    rows.append([t(lang, "r_delivery"), delivery_label(p)])
    if discount > 0:
        rows.append([f"{pe('medal', '🏅')} {tier['name']} discount "
                     f"({tier['discount_pct']}%)",
                     f"<code>-{usd_amount(discount)} USD</code>"])
    if coupon_code:
        rows.append([f"{pe('redeem', '🎟')} Coupon "
                     f"<code>{html.escape(coupon_code)}</code>",
                     f"<code>-{usd_amount(coupon_discount)} USD</code>"])
    rows.append([f"{pe('money_bag', '💰')} {t(lang, 'r_total')}",
                 f"<b>{usd_amount(total)} USD</b>"])
    return "\n".join([f"<b>{pname_html(p)}</b>",
                      t(lang, "review_title"), "", rich.table(rows), "",
                      t(lang, "review_note")])


def insufficient_parts(total_cents, balance_cents):
    lang = "en"
    text = t(lang, "insufficient_card", total=usd_amount(total_cents),
             balance=usd_amount(balance_cents))
    rows = [[ibtn(t(lang, "m_topup"), "nav:topup", slot="topup",
                  style="primary")],
            [ibtn(t(lang, "btn_back_products"), "nav:shop", slot="back")]]
    return text, kb(rows)


async def show_review(update, context, p, qty):
    """Open the review card — with the insufficient-balance card instead
    when the balance can't cover the final (tier + coupon discounted)
    total. Pre-check; the purchase transaction re-checks at confirm."""
    user_id = update.effective_user.id
    user_data = getattr(context, "user_data", None)
    if user_data is None:
        user_data = {}
    user_data["review_ctx"] = (p["id"], qty)
    _unit, _lt, _disc, total, _tier = review_totals(p, qty, user_id)
    code, c_disc = review_coupon_for(user_data, p, qty, user_id)
    total = max(0, total - c_disc)
    balance = store.get_balance(user_id)
    if balance < total:
        text, markup = insufficient_parts(total, balance)
        rich_html = "\n".join([
            f"{pe('cross', '❌')} <b>Insufficient balance.</b>", "",
            rich.table([["Required", f"<code>{usd_amount(total)} USD</code>"],
                        ["Your balance",
                         f"<code>{usd_amount(balance)} USD</code>"]])])
        await show_card(update, rich_html, text, markup)
        return
    text, markup = review_parts(p, qty, user_id, code, c_disc)
    await show_card(update, review_rich(p, qty, user_id, code, c_disc),
                    text, markup)


async def qty_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Quantity preset tap -> straight to the review card."""
    query = update.callback_query
    user_id = update.effective_user.id
    # A plain product quantity tap supersedes any plan selection
    # stashed earlier (the review below is product-level).
    _ud = getattr(context, "user_data", None)
    if isinstance(_ud, dict):
        _ud.pop("review_plan", None)
    parts = query.data.split(":")
    try:
        pid = int(parts[1])
    except (IndexError, ValueError):
        await query.answer("❌", show_alert=True)
        return
    p = store.get_product(pid)
    if not p or not p["active"] or p.get("deleted"):
        await query.answer("❌", show_alert=True)
        await send_home(update, user_id)
        return
    if not await force_gate_ok(update, context):
        return  # purchase attempts are force-gated too
    mx = max_order_qty(p)
    if mx <= 0:
        await query.answer("❌", show_alert=True)
        await show_product_card(update, p,
                                watching=store.is_watching(user_id, pid))
        return
    try:
        qty = mx if parts[2] == "all" else int(parts[2])
    except (IndexError, ValueError):
        await query.answer("❌", show_alert=True)
        return
    if qty < 1 or qty > mx:
        await query.answer("❌", show_alert=True)
        await show_product_card(update, p,
                                watching=store.is_watching(user_id, pid))
        return
    await query.answer()
    await show_review(update, context, p, qty)


async def qtyc_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Custom Quantity -> prompt for a number (validated in text_router)."""
    query = update.callback_query
    await query.answer()
    user_id = update.effective_user.id
    pid = int(query.data.split(":", 1)[1])
    p = store.get_product(pid)
    if not p or not p["active"] or p.get("deleted"):
        await send_home(update, user_id)
        return
    mx = max_order_qty(p)
    if mx <= 0:
        await show_product_card(update, p,
                                watching=store.is_watching(user_id, pid))
        return
    store.set_state(user_id, "buy_qty_custom", {"pid": pid, "max": mx})
    await show(update,
               prompt_card("pc_qty_t", t("en", "custom_qty_prompt", max=mx)),
               kb([cancel_row()]))


# --------------------------------------------------------------------------
# plan purchases: a plan tap lands on a quantity card shaped exactly
# like the product card's, then converges into the SAME review ->
# buyes flow (the plan rides context.user_data["review_plan"], the
# review_coupon pattern) — there is no second buy path.
# --------------------------------------------------------------------------
def plan_product_view(p, plan):
    """The buy flow's view of a plan: the product row with the plan's
    shelf price in place of every product-level price point (promo,
    bulk tiers and flash cleared), so Store.unit_price_for resolves
    exactly the plan price the card showed and purchase() charges
    the same. _plan_id / _plan_name ride along for the review card
    and the confirm handler."""
    view = dict(p)
    view["price_cents"] = int(plan["price_cents"])
    view["promo_price_cents"] = None
    view["promo_until_ts"] = 0
    view["bulk_tiers"] = ""
    view["flash_pct"] = None
    view["flash_ends_ts"] = 0
    view["_plan_id"] = plan["id"]
    view["_plan_name"] = plan["name"]
    return view


def max_plan_qty(p, plan):
    """Per-order cap for a plan: the product's max_qty, further
    clamped to the plan's own pool (pool-less plans: max_qty alone)."""
    cap = max(1, int(p.get("max_qty") or 100))
    stock = store.plan_stock(plan)
    if stock is None:
        return cap
    return min(stock, cap)


def plan_qty_parts(p, plan):
    """(rich_html, plain_text, markup) for the plan quantity card:
    product title + the plan's price/stock + the choose-quantity
    footer, with the product card's quantity UI (quick-buy, preset
    grid, custom) scoped to the plan via pqty callbacks."""
    lang = "en"
    plan_id = plan["id"]
    stock = store.plan_stock(plan)
    stock_txt = _pool_stock_text(p, stock)
    price_txt = fmt_usd(plan["price_cents"])
    head = product_title_html(p, rich_mode=False)
    plain_lines = [
        head, "",
        f"<b>{plan_label_html(p, plan['name'], rich_mode=False)}</b>",
        f"{pe('price', '💎')} {t(lang, 'd_price')}: "
        f"<b>{price_txt}</b>",
        f"{pe('stock', '📦')} {t(lang, 'd_stock')}: "
        f"<b>{stock_txt}</b>"]
    trows = [
        ["Plan", f"<b>{plan_label_html(p, plan['name'], rich_mode=True)}</b>"],
        [f"{pe('price', '💎')} {t(lang, 'd_price')}",
         f"<b>{price_txt}</b>"],
        [f"{pe('stock', '📦')} {t(lang, 'd_stock')}",
         f"<b>{stock_txt}</b>"]]
    # Warranty (owner 2026-11-29): the plan's effective warranty
    # (its own, else the product's) as a row/line when set.
    wtxt, wsidecar = warranty_effective(p, plan)
    if wtxt:
        plain_lines.append(
            f"{pe('policy', '🛡️')} {t(lang, 'd_warranty')}: "
            f"{apply_emoji_spans(wtxt, emoji_sidecar_loads(wsidecar), False)}")
        trows.append(
            [f"{pe('policy', '🛡️')} {t(lang, 'd_warranty')}",
             apply_emoji_spans(wtxt, emoji_sidecar_loads(wsidecar), True)])
    plain_lines += ["", f"{pe('rocket', '🚀')} {t(lang, 'choose_qty')}"]
    plain = "\n".join(plain_lines)
    rich_html = "\n".join([
        product_title_html(p), "",
        rich.table(trows),
        "", f"{pe('rocket', '🚀')} {t(lang, 'choose_qty')}"])
    mx = max_plan_qty(p, plan)
    rows = [[ibtn(f"Buy — ${usd_amount(plan['price_cents'])}",
                  f"pqty:{plan_id}:1", slot="products",
                  style="success")]]
    grid = [n for n in QTY_PRESETS if n < mx] + ["all"]
    row = []
    for item in grid:
        if item == "all":
            row.append(ibtn(f"All ({mx})", f"pqty:{plan_id}:all",
                            slot="products", style="primary"))
        else:
            row.append(ibtn(str(item), f"pqty:{plan_id}:{item}",
                            slot="products", style="primary"))
        if len(row) == 4:
            rows.append(row)
            row = []
    if row:
        rows.append(row)
    rows.append([ibtn(t(lang, "btn_custom_qty"), f"pqtyc:{plan_id}",
                      slot="settings"),
                 ibtn(t(lang, "btn_refresh"),
                      f"planrefresh:{plan_id}", slot="bolt")])
    rows.append([ibtn(t(lang, "btn_back"), f"prod:{p['id']}",
                      slot="back")])
    return rich_html, plain, kb(rows)


async def show_plan_qty_card(update, p, plan):
    rich_html, text, markup = plan_qty_parts(p, plan)
    await show_card(update, rich_html, text, markup)


def _resolve_plan(plan_id):
    """(plan, product) for a buyer-side plan tap, or (None, None)
    when the plan or its product is gone / inactive / deleted."""
    plan = store.get_plan(plan_id)
    if not plan or not plan["active"]:
        return None, None
    p = store.get_product(plan["product_id"])
    if not p or not p["active"] or p.get("deleted"):
        return None, None
    return plan, p


async def plan_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Plan tap on the multi-plan card: a sold-out plan answers with
    a sold-out alert and re-renders the card — it NEVER starts a
    purchase; an in-stock plan opens its quantity card."""
    query = update.callback_query
    user_id = update.effective_user.id
    try:
        plan_id = int(query.data.split(":", 1)[1])
    except (IndexError, ValueError):
        await query.answer("❌", show_alert=True)
        return
    plan, p = _resolve_plan(plan_id)
    if not plan:
        await query.answer("❌", show_alert=True)
        await send_home(update, user_id)
        return
    stock = store.plan_stock(plan)
    if stock is not None and stock <= 0:
        await query.answer(f"❌ {t('en', 'out_of_stock')}",
                           show_alert=True)
        await show_product_card(
            update, p, watching=store.is_watching(user_id, p["id"]))
        return
    await query.answer()
    await show_plan_qty_card(update, p, plan)


async def planrefresh_cb(update: Update,
                         context: ContextTypes.DEFAULT_TYPE):
    """Re-render THIS plan's quantity card with fresh stock/price;
    a plan that sold out meanwhile lands back on the product card."""
    query = update.callback_query
    await query.answer("🔄")
    user_id = update.effective_user.id
    try:
        plan_id = int(query.data.split(":", 1)[1])
    except (IndexError, ValueError):
        await send_home(update, user_id)
        return
    plan, p = _resolve_plan(plan_id)
    if not plan:
        await send_home(update, user_id)
        return
    stock = store.plan_stock(plan)
    if stock is not None and stock <= 0:
        await show_product_card(
            update, p, watching=store.is_watching(user_id, p["id"]))
        return
    await show_plan_qty_card(update, p, plan)


async def pqty_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Plan quantity preset tap -> the shared review card (the plan
    selection is stashed in user_data, mirroring review_coupon)."""
    query = update.callback_query
    user_id = update.effective_user.id
    parts = query.data.split(":")
    try:
        plan_id = int(parts[1])
    except (IndexError, ValueError):
        await query.answer("❌", show_alert=True)
        return
    plan, p = _resolve_plan(plan_id)
    if not plan:
        await query.answer("❌", show_alert=True)
        await send_home(update, user_id)
        return
    if not await force_gate_ok(update, context):
        return  # purchase attempts are force-gated too
    mx = max_plan_qty(p, plan)
    if mx <= 0:
        await query.answer("❌", show_alert=True)
        await show_product_card(
            update, p, watching=store.is_watching(user_id, p["id"]))
        return
    try:
        qty = mx if parts[2] == "all" else int(parts[2])
    except (IndexError, ValueError):
        await query.answer("❌", show_alert=True)
        return
    if qty < 1 or qty > mx:
        await query.answer("❌", show_alert=True)
        await show_plan_qty_card(update, p, plan)
        return
    await query.answer()
    context.user_data["review_plan"] = {"pid": p["id"],
                                        "plan_id": plan_id}
    await show_review(update, context, plan_product_view(p, plan), qty)


async def pqtyc_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Plan Custom Quantity -> prompt for a number (validated in
    text_router's buy_qty_custom state, which carries the plan)."""
    query = update.callback_query
    await query.answer()
    user_id = update.effective_user.id
    try:
        plan_id = int(query.data.split(":", 1)[1])
    except (IndexError, ValueError):
        await send_home(update, user_id)
        return
    plan, p = _resolve_plan(plan_id)
    if not plan:
        await send_home(update, user_id)
        return
    mx = max_plan_qty(p, plan)
    if mx <= 0:
        await show_product_card(
            update, p, watching=store.is_watching(user_id, p["id"]))
        return
    store.set_state(user_id, "buy_qty_custom",
                    {"pid": p["id"], "max": mx, "plan_id": plan_id})
    await show(update,
               prompt_card("pc_qty_t", t("en", "custom_qty_prompt",
                                         max=mx)),
               kb([cancel_row()]))


# --------------------------------------------------------------------------
# delivery rendering (per delivery type)
# --------------------------------------------------------------------------
def split_mailpass_line(text):
    """One-line mailpass split, SHARED by the delivery renderer and the
    stock scanner's type detection so they can never disagree:
    'email | password' (exactly two non-empty parts) or 'email:password'
    (the part before the first ':' contains '@', the secret after it is
    non-empty). Returns (email, password) or None."""
    s = str(text or "").strip()
    if "\n" in s:
        return None  # one-LINE form only; blocks parse via labels
    if "@" in s:
        s = _strip_list_number(s)  # "2. a@b:pw" numbered pair
    if "|" in s:
        parts = [part.strip() for part in s.split("|")]
        if len(parts) == 2 and all(parts):
            return parts[0], parts[1]
        return None
    if ":" in s:
        head, _, tail = s.partition(":")
        if "@" in head and tail.strip():
            return head.strip(), tail.strip()
    return None


def render_mailpass(line):
    """Credential line -> labelled fields when a separator is present
    ('email | password' or 'email:password'), else the raw line in a code
    block."""
    text = str(line or "")
    pair = split_mailpass_line(text)
    if pair is None:
        return f"<code>{html.escape(text)}</code>"
    email, password = pair
    return (f"Email: <code>{html.escape(email)}</code>\n"
            f"Password: <code>{html.escape(password)}</code>")


def render_mailpass_item(item, emoji_spans=None):
    """One mailpass stock item -> labelled lines (Phase 0.6-A). The
    one-line pair form goes through the shared split; a LABELLED BLOCK
    renders each labelled line on its OWN line with the value as its
    own copyable <code> span, free-text lines verbatim after — NEVER
    the whole block inside one <code> (the live monospace-wall defect:
    every newline collapsed and the buyer got one code blob).

    `emoji_spans` (batch-notes rider): custom-emoji spans recorded
    against the FULL item text (they ride codes.emoji ->
    orders.delivery_emoji); when present, the free-text tail renders
    through apply_emoji_spans so the premium entities survive into
    the buyer's delivery. Labelled blocks stay byte-for-byte."""
    pair = split_mailpass_line(item)
    if pair is not None:
        email, password = pair
        return (f"Email: <code>{html.escape(email)}</code>\n"
                f"Password: <code>{html.escape(password)}</code>")
    fields = parse_mail_fields(item)
    lines = []
    if fields["email"]:
        lines.append(f"Email: <code>{html.escape(fields['email'])}</code>")
    if fields["password"]:
        lines.append(
            f"Password: <code>{html.escape(fields['password'])}</code>")
    if fields["mail_access"]:
        lines.append(
            f"Mail Access: <code>{html.escape(fields['mail_access'])}"
            f"</code>")
    if not lines:
        # No labelled fields at all: a lone line is a credential value
        # (copyable code span); a free-text block renders verbatim.
        raw = str(item).strip()
        if "\n" not in raw:
            return f"<code>{html.escape(raw)}</code>"
        return "\n".join(html.escape(ln.strip()) if ln.strip() else ""
                         for ln in str(item).splitlines()).strip("\n")
    if emoji_spans:
        prose = _mailpass_item_parts(item)["instructions"]
        if prose and str(item).endswith(prose):
            base = len(item) - len(prose)
            shifted = _shift_spans(emoji_spans, base, len(prose))
            if shifted:
                lines.append(apply_emoji_spans(prose, shifted, True))
                return "\n".join(lines)
    # Free-text lines AFTER the labelled block, with the item's own
    # paragraph breaks preserved (blank line stays a blank line).
    extras = []
    seen_label = False
    pending_blank = False
    for ln in str(item).splitlines():
        if _MAIL_LABEL_RE.match(ln):
            seen_label = True
            continue
        if not seen_label:
            continue
        if not ln.strip():
            pending_blank = True
            continue
        if pending_blank:
            extras.append("")
            pending_blank = False
        extras.append(html.escape(ln.strip()))
    lines.extend(extras)
    return "\n".join(lines)


def render_delivery_items(p, texts, sep="\n", emoji_sidecars=None):
    """The delivered items block for a completed purchase, per type.
    `emoji_sidecars` (batch-notes rider) is an optional list parallel
    to `texts` of JSON custom-emoji sidecars (orders.delivery_emoji)
    applied to mailpass items' free-text tails."""
    dtype = delivery_type_of(p)
    out = []
    for i, item in enumerate(texts):
        if dtype == "link":
            url = html.escape(str(item), quote=True)
            out.append(f"{pe('link', '🔗')} <a href=\"{url}\">{url}</a>\n"
                       f"<code>{url}</code>")
        elif dtype == "mailpass":
            spans = None
            if emoji_sidecars and i < len(emoji_sidecars):
                spans = emoji_sidecar_loads(emoji_sidecars[i])
            out.append(render_mailpass_item(item, spans))
        elif dtype in ("file_unique", "file_shared"):
            out.append(f"{pe('orders', '📄')} {html.escape(str(item))}")
        else:  # code
            out.append(f"<code>{html.escape(str(item))}</code>")
    return sep.join(out)


# --------------------------------------------------------------------------
# delivery message templates
# --------------------------------------------------------------------------
DEFAULT_DELIVERY_TEMPLATE = (
    "✅ Your order details\n"
    "Order: {order_id}\n"
    "Product: {product}\n"
    "Quantity: {quantity}\n"
    "\n"
    "{item}\n"
    "\n"
    "{instructions}")


# Mail label lines, tolerant of casing/spacing ("email :", "MAIL
# ACCESS:") — shared by the delivery parser, the scanner's block
# grouping/detection and Smart Clean's label canonicalisation.
# Rider 2026-11-28: an optional leading LIST NUMBER is tolerated
# ("2- Email:", "3-Email:", "2. Email:", "3) Password:") — numbered
# pastes from a notes app parse as the blocks they are, and Smart
# Clean's label branch canonicalises the number away, so the item
# text itself lands in canonical form (sold-before matching works).
_MAIL_LABEL_RE = re.compile(
    r"^\s*(?:\d{1,3}\s*[-.)]\s*)?(email|password|mail\s*access)\s*:\s*",
    re.IGNORECASE)
# A leading list number on a one-line pair ("2. a@b:pw"). The strip
# fires ONLY for a genuine list marker (VERIFY M1, 2026-11-28): a
# digit right after the separator ("3.5@x.net"), or digits+separator
# glued to an email local part ("123-abc@x.net", "3-user@x.net"),
# is part of the VALUE and must survive byte-identical — the old
# strip rewrote such emails before storage AND in the delivery
# renderer, so buyers received a different email than was pasted.
_LIST_NUM_PREFIX_RE = re.compile(r"^\s*(\d{1,3})(\s*[-.)])(\s*)")


def _strip_list_number(s):
    m = _LIST_NUM_PREFIX_RE.match(s)
    if not m:
        return s
    rest = s[m.end():]
    if rest[:1].isdigit():
        return s  # "3.5@x.net" — digit after separator: value
    # Genuine markers only: whitespace after the separator
    # ("2- a@b:pw", "2. a@b:pw", "3) a@b:pw", "2 - a@b:pw") or a mail
    # label right after it ("3-Email: …"). Anything else — above
    # all a digit-leading email local part — is the value itself.
    if m.group(3) or _MAIL_LABEL_RE.match(rest):
        return rest
    return s
_MAIL_LABEL_CANON = {"email": "Email", "password": "Password",
                     "mail access": "Mail Access"}


def parse_mail_fields(item_text):
    """Parse 'Email: …' / 'Password: …' / 'Mail Access: …' lines from a
    stored mailpass item (messy casing/spacing tolerated). Missing
    fields come back empty."""
    fields = {"email": "", "password": "", "mail_access": ""}
    for line in str(item_text or "").splitlines():
        m = _MAIL_LABEL_RE.match(line)
        if not m:
            continue
        key = re.sub(r"\s+", " ", m.group(1).lower())
        value = line[m.end():].strip()
        if key == "email":
            fields["email"] = value
        elif key == "password":
            fields["password"] = value
        elif key == "mail access":
            fields["mail_access"] = value
    return fields


def active_delivery_template(p):
    """Precedence: per-product template -> global Settings template ->
    the built-in genre-shape default."""
    return active_delivery_template_parts(p)[0]


def active_delivery_template_parts(p):
    """(template_text, emoji_spans) with the same precedence — the
    spans are the captured custom-emoji sidecar of whichever template
    wins (per-product column, global kv sidecar, or none)."""
    tpl = (p.get("delivery_template") or "").strip()
    if tpl:
        return tpl, emoji_sidecar_loads(p.get("delivery_template_emoji"))
    tpl = (store.get_setting("default_delivery_template") or "").strip()
    if tpl:
        return tpl, emoji_sidecar_loads(
            store.get_setting("default_delivery_template_emoji"))
    return DEFAULT_DELIVERY_TEMPLATE, []


def render_delivery_message(p, order, rich_mode=False):
    """Render a delivery card from the active template. The template and
    the instructions are admin text: rendered verbatim, HTML-escaped —
    placeholder substitutions happen AFTER escaping, and credential
    values are inserted as copyable <code>. {item} expands to all items
    (copyable form, blank-line separated); the per-field placeholders
    ({email} etc.) come from the FIRST item.

    rich_mode renders the SAME lines joined with <br> (rich HTML
    collapses raw newlines — the live delivery arrived as one wall of
    text); the plain payload keeps real newlines. Identical line
    structure in both, via the shared Phase 0.6 lines helper."""
    texts = order.get("delivery_texts") or [order.get("delivery_text") or ""]
    sidecars = order.get("delivery_emojis")
    if sidecars is None:
        one = order.get("delivery_emoji")
        sidecars = [one] if one else None
    qty = int(order.get("quantity") or len(texts) or 1)
    unit = Store.unit_price_for(p, qty)
    fields = parse_mail_fields(texts[0] if texts else "")
    when = time.strftime("%Y-%m-%d %H:%M",
                         time.gmtime(order.get("created_ts")
                                     or int(time.time())))

    def cred(value):
        return f"<code>{html.escape(value)}</code>" if value else ""

    # Premium-emoji preservation: the template's and instructions'
    # captured spans are tokenised BEFORE escaping/substitution
    # (tokens survive both) and resolved at the very end — rich gets
    # <tg-emoji>, plain gets the fallback chars back.
    tpl_raw, tpl_spans = active_delivery_template_parts(p)
    tpl_tok, tokens = tokenise_emoji_spans(tpl_raw, tpl_spans)
    ins_tok, ins_tokens = tokenise_emoji_spans(
        p.get("delivery_instructions") or "",
        emoji_sidecar_loads(p.get("delivery_instructions_emoji")),
        start_index=len(tokens))
    tokens = tokens + ins_tokens

    values = {
        "order_id": str(order["id"]),
        "product": pname_html(p) if rich_mode
                   else html.escape(pname_plain(p)),
        "quantity": str(qty),
        "unit_price": usd_amount(unit),
        "total": usd_amount(order.get("total_cents", unit * qty)),
        "date": when,
        "item": render_delivery_items(p, texts, sep="\n\n",
                                      emoji_sidecars=sidecars),
        "email": cred(fields["email"]),
        "password": cred(fields["password"]),
        "mail_access": cred(fields["mail_access"]),
        "instructions": html.escape(ins_tok),
    }
    out = html.escape(tpl_tok)
    for key, val in values.items():
        out = out.replace("{" + key + "}", val)
    out = out.strip()
    # The built-in default template opens with a plain check — upgrade it
    # to the premium check entity (admin templates stay verbatim).
    if out.startswith("✅"):
        out = pe("check", "✅") + out[1:]
    out = resolve_emoji_tokens(out, tokens, rich_mode)
    if rich_mode:
        out = out.replace("\n", "<br>")
    return out


def render_delivery_parts(p, order):
    """(rich_html, plain_text) for a delivery — one line structure,
    two payloads (see render_delivery_message)."""
    return (render_delivery_message(p, order, rich_mode=True),
            render_delivery_message(p, order))


async def send_menu_message(update):
    """Re-show the persistent reply keyboard after a completed flow."""
    await _send_reply_keyboard(update.effective_chat)


async def maybe_stock_alerts(context, product_id):
    """Admin stock alerts after a stock change: the low-stock LEVEL
    alert (crossings to 2 / 1 / 0) AND the out-of-stock alert — each
    firing once per crossing (kv edge detectors in the store). When
    the level alert just fired for 0, the separate zero-stock card is
    suppressed: ONE card per crossing, never two."""
    level = await maybe_low_stock_alert(context, product_id)
    try:
        if store.stock_zero_crossing(product_id) and level != 0:
            p = store.get_product(product_id)
            if p:
                text = (f"{pe('stock', '📦')} <b>Out of stock</b>\n\n"
                        f"<blockquote><b>{pname_html(p)}</b> "
                        f"just hit 0 stock.</blockquote>")
                await alert_admins(context, "stock",
                                   f"zero:{product_id}", text, dedupe=False)
    except Exception:
        log.warning("zero-stock alert failed for product %s", product_id)


# --------------------------------------------------------------------------
# Phase 3 — Stars top-up / gift balance / coupons / delivery rating
# --------------------------------------------------------------------------
def stars_rate_cents():
    """USD cents credited per Telegram Star (Settings → Money)."""
    try:
        return max(1, int(store.get_setting("stars_cents_per_star", "2")
                          or 2))
    except (TypeError, ValueError):
        return 2


async def _send_stars_invoice(update, context, user_id, stars):
    rate = stars_rate_cents()
    cents = stars * rate
    await context.bot.send_invoice(
        chat_id=user_id,
        title="Nexa Shop — balance top-up",
        description=(f"{stars} Telegram Stars → {fmt_usd(cents)} of "
                     f"shop balance, credited instantly. "
                     f"No refunds — this deposit is final once sent."),
        payload=f"stars:{user_id}:{stars}",
        provider_token="",
        currency="XTR",
        prices=[LabeledPrice(f"{stars} Stars", stars)])


async def stars_buy_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    user_id = update.effective_user.id
    try:
        stars = int(query.data.split(":")[1])
    except (IndexError, ValueError):
        await query.answer("❌", show_alert=True)
        return
    if not (1 <= stars <= 100000):
        await query.answer("❌", show_alert=True)
        return
    await query.answer("⭐")
    await _send_stars_invoice(update, context, user_id, stars)


async def stars_custom_cb(update: Update,
                          context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    user_id = update.effective_user.id
    store.set_state(user_id, "stars_custom", {})
    await query.answer()
    await show(update, admin_prompt(
        "Stars top-up", "Send the number of Stars (e.g. 175):"),
        kb([[ibtn("Cancel", "nav:stars", slot="cross", style="danger")]]))


async def stars_precheckout(update: Update,
                            context: ContextTypes.DEFAULT_TYPE):
    """Approve the checkout only when the payload's user IS the
    payer — the credit always lands on the payer's account."""
    query = update.pre_checkout_query
    ok = False
    try:
        _tag, uid, _n = query.invoice_payload.split(":")
        ok = int(uid) == query.from_user.id
    except (ValueError, AttributeError):
        ok = False
    await query.answer(ok=ok,
                       error_message=None if ok else
                       "This invoice belongs to another account.")


async def stars_successful(update: Update,
                           context: ContextTypes.DEFAULT_TYPE):
    """A completed Stars payment: credit EXACTLY ONCE keyed on the
    telegram_payment_charge_id, then the arrival card + feed +
    owner alert (kind 'topups'). A replayed update moves nothing."""
    message = update.message
    payment = message.successful_payment
    user_id = update.effective_user.id
    try:
        _tag, uid, _n = payment.invoice_payload.split(":")
        if int(uid) != user_id:
            return
    except (ValueError, AttributeError):
        return
    stars = int(payment.total_amount)
    credited, cents = store.credit_stars(
        user_id, stars, stars_rate_cents(),
        payment.telegram_payment_charge_id)
    if not credited:
        return
    user = store.ensure_user(user_id)
    lines = [
        f"{pe('star', '⭐')} Stars: {stars}",
        f"{pe('money_bag', '💰')} Credited: {fmt_usd(cents)}",
        f"{pe('wallet', '👛')} Balance: "
        f"{fmt_usd(user['balance_cents'])}",
    ]
    rich_text, plain_text = card_from_lines(
        f"{pe('check', '✅')} <b>Stars top-up received</b>", lines)
    await rich.send_rich(context.bot, user_id, rich_text, plain_text)
    await post_feed_event(
        context, "topups", f"stars:{payment.telegram_payment_charge_id}",
        rich_text, plain=plain_text)
    await alert_admins(context, "topups",
                       f"stars:{payment.telegram_payment_charge_id}",
                       rich_text, plain=plain_text)


async def _finish_coupon_wizard(update, context, wiz):
    """Create the coupon from the wizard state and show the summary."""
    user_id = update.effective_user.id
    lang = lang_of(user_id)
    store.clear_state(user_id)
    try:
        cid = store.create_coupon(
            wiz["code"], wiz["kind"], wiz["value"],
            max_uses=wiz.get("max_uses", 0), per_user_once=1,
            expires_ts=wiz.get("expires_ts", 0),
            min_total_cents=wiz.get("min_total_cents", 0),
            product_id=wiz.get("product_id"))
    except Exception as exc:
        await show(update, f"❌ Could not create the coupon: {exc}",
                   kb([[btn(t(lang, "btn_back"), "adm:coupons")]]))
        return
    c = store.get_coupon(wiz["code"])
    val = (f"{c['value']}%" if c["kind"] == "pct"
           else fmt_usd(c["value"]))
    lines = [f"{pe('redeem', '🎟')} <b>Coupon created</b>", "",
             f"Code: <code>{html.escape(c['code'])}</code>",
             f"Discount: {val}",
             f"Max uses: {c['max_uses'] or 'unlimited'} · per-user once",
             f"Min order: {fmt_usd(c['min_total_cents'])}",
             f"Scope: {'all products' if c['product_id'] is None else 'product #' + str(c['product_id'])}",
             f"ID: {cid}"]
    await show(update, "\n".join(lines),
               kb([[btn("🎟 Coupons", "adm:coupons"),
                    btn(t(lang, "btn_back"), "adm:home")]]))


async def giftgo_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Confirm a gift: the pending record the gift flow STAGED
    (recipient + cents in user_data) must match the callback exactly
    and is consumed BEFORE any money moves — claim-first, like the
    rest of the bot. A replayed or forged callback finds nothing
    staged (or a mismatch) and moves nothing (post-ship verification
    2026-11-28: the old handler trusted the callback's own numbers
    and merely cleared the record, so the same confirm tap could be
    replayed to gift repeatedly). Then ONE store transaction moves
    the money."""
    query = update.callback_query
    user_id = update.effective_user.id
    parts = query.data.split(":")
    try:
        recipient_id = int(parts[1])
        cents = int(parts[2])
    except (IndexError, ValueError):
        await query.answer("❌", show_alert=True)
        return
    pending = context.user_data.pop("gift_pending", None)
    store.clear_state(user_id)
    if not pending or pending.get("recipient_id") != recipient_id \
            or pending.get("cents") != cents:
        await query.answer("This gift was already sent or has expired.",
                           show_alert=True)
        return
    try:
        gift = store.gift_balance(user_id, recipient_id, cents)
    except InsufficientBalance:
        await query.answer("Your balance no longer covers this gift.",
                           show_alert=True)
        return
    except (GiftError, NotFound) as exc:
        await query.answer(f"Gift failed: {exc}", show_alert=True)
        return
    await query.answer("🎁 Sent")
    recip = store.get_user(recipient_id) or {}
    sender = store.get_user(user_id) or {}
    lines = [
        f"{pe('users', '👥')} To: {_user_line(recip)}",
        f"{pe('money_bag', '💰')} Amount: {fmt_usd(cents)}",
        f"{pe('wallet', '👛')} Your balance: "
        f"{fmt_usd(sender.get('balance_cents', 0))}",
    ]
    rich_text, plain_text = card_from_lines(
        f"{pe('gift', '🎁')} <b>Gift sent</b>", lines)
    await show_card(update, rich_text, plain_text,
                    kb([back_home_row(lang_of(user_id))]))
    dm_lines = [
        f"{pe('profile', '👤')} From: {_user_line(sender)}",
        f"{pe('money_bag', '💰')} Amount: {fmt_usd(cents)}",
        f"{pe('wallet', '👛')} Your balance: "
        f"{fmt_usd(recip.get('balance_cents', 0))}",
    ]
    dm_rich, dm_plain = card_from_lines(
        f"{pe('gift', '🎁')} <b>You received a gift</b>", dm_lines)
    try:
        await rich.send_rich(context.bot, recipient_id, dm_rich, dm_plain)
    except Exception:
        log.warning("gift DM to %s failed", recipient_id)
    await alert_gift_sent(context, gift)


def _coupon_error_text(reason):
    return {
        "not_found": "That coupon code doesn't exist.",
        "inactive": "That coupon is not active.",
        "expired": "That coupon has expired.",
        "exhausted": "That coupon has been fully used.",
        "already_used": "You've already used that coupon.",
        "min_total": "Your order total is below this coupon's minimum.",
        "wrong_product": "That coupon doesn't apply to this product.",
    }.get(reason, "That coupon can't be applied.")


async def coupon_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """[Have a coupon?] / remove-coupon on the review card."""
    query = update.callback_query
    user_id = update.effective_user.id
    if query.data == "coupon_off":
        context.user_data.pop("review_coupon", None)
        await query.answer("Coupon removed.")
        state = context.user_data.get("review_ctx")
        if state:
            p = store.get_product(state[0])
            if p:
                await show_review(update, context, p, state[1])
        return
    parts = query.data.split(":")
    try:
        pid = int(parts[1])
        qty = int(parts[2])
    except (IndexError, ValueError):
        await query.answer("❌", show_alert=True)
        return
    store.set_state(user_id, "coupon_prompt", {"pid": pid, "qty": qty})
    await query.answer()
    await show(update, admin_prompt(
        "Coupon", "Send your coupon code:"),
        kb([[ibtn("Cancel", f"prod:{pid}", slot="cross",
                  style="danger")]]))


def rate_markup(order_id):
    return kb([[ibtn("Rate this order", f"rate:{order_id}", slot="star",
                     style="primary")]])


# --------------------------------------------------------------------------
# My Orders — grouped by product (Task 8) + persisted order codes (Task 9)
# --------------------------------------------------------------------------
ORDERS_PAGE_SIZE = 10


def order_ref(o):
    """The order's public code (orders.ref_code, Task 9). The numeric
    id is only a safety fallback for a row that somehow has no code —
    backfill guarantees one exists."""
    return (o.get("ref_code") or "").strip() or f"#{o['id']}"


def order_date(o):
    return time.strftime("%Y-%m-%d %H:%M",
                         time.gmtime(o.get("created_ts") or 0))


def orders_picker_parts(user_id, lang):
    """(text, markup) for the My Orders home: one row per product the
    user has orders for (the product's OWN emoji as the row icon via
    product_button — captured name_emoji_id wins, else the Phase-2
    leading-emoji rule), an All Orders row with the live total, Back.
    Counts are live COUNT queries. None when the user has no orders."""
    counts = store.order_product_counts(user_id)
    if not counts:
        return None
    total = sum(int(c["order_count"]) for c in counts)
    rows = [[product_button(
        c, f"{c['name_en']} ({c['order_count']})",
        f"ordp:{c['product_id']}:0")] for c in counts]
    rows.append([ibtn(f"{t(lang, 'orders_all')} ({total})", "ordall:0",
                      slot="stats", style="primary")])
    rows.append(back_home_row(lang))
    text = (f"{t(lang, 'orders_title')}\n\n{t(lang, 'orders_pick')}")
    return text, kb(rows)


def orders_list_parts(user_id, lang, product_id=None, page=0):
    """(text, markup) for a COMPACT order list (Task 9): one line per
    order — #<code> — <product> — <total> — <status> — with a View
    button per order, a .txt download row and pagination. The list
    NEVER contains delivered payload text."""
    total = store.count_orders(user_id, product_id)
    pages = max(1, (total + ORDERS_PAGE_SIZE - 1) // ORDERS_PAGE_SIZE)
    page = min(max(page, 0), pages - 1)
    orders = store.list_orders(user_id, ORDERS_PAGE_SIZE,
                               product_id=product_id,
                               offset=page * ORDERS_PAGE_SIZE)
    if product_id is not None:
        prod = store.get_product(product_id) or {}
        head = (f"{t(lang, 'orders_title')} — "
                f"{html.escape(pname_plain(prod))}" if prod else
                t(lang, "orders_title"))
        dl_data = f"orddl:p{product_id}"
        back_data = "nav:orders"
    else:
        head = f"{t(lang, 'orders_title')} — {t(lang, 'orders_all')}"
        dl_data = "orddl:all"
        back_data = "nav:orders"
    lines = [head, ""]
    rows = []
    for o in orders:
        if o["status"] == "pending" \
                and o.get("pdelivery_type") == "preorder":
            status = t(lang, "status_pending_preorder")
        else:
            status = t(lang, f"status_{o['status']}")
        lines.append(f"#{order_ref(o)} — "
                     f"<b>{html.escape(o['pname_en'])}</b> — "
                     f"{fmt_usd(o['price_cents'])} — {status}")
        rows.append([btn(f"🔎 #{order_ref(o)}", f"ordv:{o['id']}")])
    rows.append([btn(t(lang, "btn_download_txt"), dl_data)])
    nav_row = []
    base = f"ordp:{product_id}" if product_id is not None else "ordall"
    if page > 0:
        nav_row.append(btn("⬅️ Prev", f"{base}:{page - 1}"))
    if page < pages - 1:
        nav_row.append(btn("Next ➡️", f"{base}:{page + 1}"))
    if nav_row:
        rows.append(nav_row)
    rows.append([btn(t(lang, "btn_back"), back_data)])
    return "\n".join(lines), kb(rows)


def order_details_parts(o, p, lang, admin=False):
    """(rich, plain) order DETAILS card (Task 9, the reference shape):
    header, Order/Product/Quantity/Total/Status/Date lines, the
    delivered items via the shared rich-lines helper (label + per-value
    <code> — never a whole-payload monospace block), then the product's
    delivery instructions ONCE. Admin gets buyer identity on top."""
    qty = 1  # one order row == one unit (store.purchase writes per-unit rows)
    lines = []
    if admin:
        buyer = store.get_user(o["user_id"]) or {}
        lines.append(f"👤 Buyer: {_user_line(buyer)}")
    lines += [
        f"🧾 Order: <code>{html.escape(order_ref(o))}</code>",
        f"🛍 Product: {pname_html(p)}",
        f"🔢 Quantity: {qty}",
        f"💵 Total: {fmt_usd(o['price_cents'])}",
        f"📌 Status: {html.escape(o['status'])}",
        f"🗓 Date: {order_date(o)}",
    ]
    rich_lines = list(lines)
    plain_lines = [
        ln.replace(pname_html(p), html.escape(pname_plain(p)))
        for ln in lines]
    if (o.get("buyer_input") or "").strip():
        # Checkout input (owner 2026-11-29): the buyer sees their own
        # submitted value back; the admin sees it on the same card.
        label = t(lang, "order_input_label")
        rich_lines.append(
            f"⌨️ {label}: "
            f"<code>{html.escape(o['buyer_input']).replace(chr(10), '<br>')}</code>")
        plain_lines.append(
            f"⌨️ {label}: <code>{html.escape(o['buyer_input'])}</code>")
    # Warranty (owner 2026-11-29): the order's effective warranty
    # (its plan's own, else the product's) when one is set.
    wtxt, wsidecar = warranty_effective(p, store.get_plan(o.get("plan_id")))
    if wtxt:
        rich_lines.append(
            f"{pe('policy', '🛡️')} {t(lang, 'd_warranty')}: "
            f"{apply_emoji_spans(wtxt, emoji_sidecar_loads(wsidecar), True)}")
        plain_lines.append(
            f"{pe('policy', '🛡️')} {t(lang, 'd_warranty')}: "
            f"{apply_emoji_spans(wtxt, emoji_sidecar_loads(wsidecar), False)}")
    if o["status"] == "pending":
        # Manual fulfilment (owner 2026-11-28): a pending order is a
        # manual delivery in flight — say so, don't leave a bare
        # "pending" for the buyer to wonder about. A pre-order
        # (owner 2026-11-29) gets its own note + the ETA line.
        if delivery_type_of(p) == "preorder":
            note = t(lang, "order_preorder_note")
            rich_lines += ["", note]
            plain_lines += ["", note]
            if eta_text_of(p):
                rich_lines.append(t(
                    lang, "preorder_eta_line",
                    eta=eta_rendered(p, True)))
                plain_lines.append(t(
                    lang, "preorder_eta_line",
                    eta=eta_rendered(p, False)))
        else:
            note = t(lang, "order_pending_note")
            rich_lines += ["", note]
            plain_lines += ["", note]
    if o["status"] == "delivered" and (o.get("delivery_text") or ""):
        items = render_delivery_items(
            p, [o["delivery_text"]],
            emoji_sidecars=[o.get("delivery_emoji") or ""])
        rich_lines += ["", items]
        plain_lines += ["", items]
    ins = (p.get("delivery_instructions") or "").strip()
    if ins:
        ins_rich = apply_emoji_spans(
            ins, emoji_sidecar_loads(p.get("delivery_instructions_emoji")),
            True)
        ins_plain = apply_emoji_spans(
            ins, emoji_sidecar_loads(p.get("delivery_instructions_emoji")),
            False)
        rich_lines += ["", ins_rich]
        plain_lines += ["", ins_plain]
    head = f"{pe('check', '✅')} <b>Your order details</b>"
    return (head + "<br><br>" + "<br>".join(rich_lines),
            head + "\n\n" + "\n".join(plain_lines))


def order_details_markup(o, lang):
    rows = []
    btns = []
    if o["status"] == "delivered":
        btns.append(ibtn("Rate this order", f"rate:{o['id']}", slot="star",
                         style="primary"))
    if support_enabled():
        btns.append(ibtn(t(lang, "m_support"), "nav:support", slot="help"))
    if btns:
        rows.append(btns)
    rows.append([btn(t(lang, "btn_back"), "nav:orders")])
    return kb(rows)


def product_slug(name, pid):
    """Filename slug for the orders .txt: the product name stripped of
    emoji/non-alphanumerics, lowercased, dashes; product id fallback."""
    slug = re.sub(r"[^a-z0-9]+", "-", (name or "").lower()).strip("-")
    return slug or f"product-{pid}"


def orders_txt_bytes(user_id, product_id=None):
    """(filename, BytesIO) — the buyer's own orders as a .txt document
    (Task 8): one block per order — ref code, date, qty, total, status
    and the delivered items verbatim as stored. The delivery block is
    gated on status == "delivered", exactly like the details card
    (wave 2.1 M3): a refunded order's item returns to stock and can
    be resold, so it must not ride along in the refunded buyer's
    downloadable history. Generated in memory; nothing is written
    to disk."""
    orders = store.list_orders(user_id, 100000, product_id=product_id)
    if product_id is not None:
        prod = store.get_product(product_id) or {}
        fname = (f"Orders_{product_slug(prod.get('name_en'), product_id)}"
                 f".txt")
        title = prod.get("name_en") or f"Product {product_id}"
    else:
        fname = "Orders_all.txt"
        title = "All products"
    out = [f"Orders — {title}", "=" * 40, ""]
    for o in orders:
        out += [f"Order: {order_ref(o)}",
                f"Date: {order_date(o)}",
                "Quantity: 1",
                f"Total: {fmt_usd(o['price_cents'])}",
                f"Status: {o['status']}",
                f"Product: {o['pname_en']}"]
        if o["status"] == "delivered" and o.get("delivery_text"):
            out.append(o["delivery_text"])
        out.append("")
    buf = io.BytesIO("\n".join(out).encode("utf-8"))
    buf.name = fname
    return fname, buf


async def ordp_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """My Orders product row → that product's compact order list."""
    query = update.callback_query
    await query.answer()
    user_id = update.effective_user.id
    lang = lang_of(user_id)
    parts = query.data.split(":")
    pid, page = int(parts[1]), int(parts[2]) if len(parts) > 2 else 0
    text, markup = orders_list_parts(user_id, lang, product_id=pid,
                                     page=page)
    await show(update, text, markup)


async def ordall_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """My Orders → All Orders compact list."""
    query = update.callback_query
    await query.answer()
    user_id = update.effective_user.id
    lang = lang_of(user_id)
    parts = query.data.split(":")
    page = int(parts[1]) if len(parts) > 1 else 0
    text, markup = orders_list_parts(user_id, lang, page=page)
    await show(update, text, markup)


async def ordv_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Order View button → the Task 9 details card (owner-checked)."""
    query = update.callback_query
    user_id = update.effective_user.id
    lang = lang_of(user_id)
    oid = int(query.data.split(":")[1])
    o = store.get_order(oid)
    if not o or int(o["user_id"]) != user_id:
        await query.answer("This order isn't yours.", show_alert=True)
        return
    await query.answer()
    p = store.get_product(o["product_id"]) or {}
    rich_h, plain_t = order_details_parts(o, p, lang)
    await show_card(update, rich_h, plain_t, order_details_markup(o, lang))


async def orddl_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Download .txt → the orders document for this scope."""
    query = update.callback_query
    await query.answer()
    user_id = update.effective_user.id
    scope = query.data.split(":", 1)[1]
    pid = int(scope[1:]) if scope.startswith("p") else None
    fname, buf = orders_txt_bytes(user_id, product_id=pid)
    await context.bot.send_document(chat_id=update.effective_chat.id,
                                    document=buf, filename=fname)


async def rate_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """[Rate this order] → 1–5 star picker; rate_set saves (7-day
    changeable window enforced in the store)."""
    query = update.callback_query
    user_id = update.effective_user.id
    parts = query.data.split(":")
    try:
        oid = int(parts[1])
    except (IndexError, ValueError):
        await query.answer("❌", show_alert=True)
        return
    order = store.get_order(oid)
    if not order or int(order["user_id"]) != user_id:
        await query.answer("This order isn't yours.", show_alert=True)
        return
    if len(parts) >= 3 and parts[0] == "rate_set":
        try:
            stars = int(parts[2])
        except ValueError:
            await query.answer("❌", show_alert=True)
            return
        try:
            store.set_rating(user_id, oid, stars)
        except RatingError as exc:
            msgs = {
                "window_closed": "The 7-day rating window has closed.",
                "not_delivered": "Only delivered orders can be rated.",
                "stars": "Pick between 1 and 5 stars.",
            }
            await query.answer(msgs.get(exc.reason, "Can't rate now."),
                               show_alert=True)
            return
        except NotFound:
            await query.answer("This order isn't yours.",
                               show_alert=True)
            return
        await query.answer(f"Thanks — rated {'⭐' * stars}")
        current = stars
    else:
        existing = store.get_rating(oid)
        current = existing["stars"] if existing else 0
    star_row = [ibtn(f"{n}⭐", f"rate_set:{oid}:{n}", slot="star",
                     style="success" if n == current else None)
                for n in range(1, 6)]
    head = (f"{pe('star', '⭐')} <b>Rate your delivery</b>\n\n"
            f"Order #{oid}"
            + (f" — your current rating: {'⭐' * current}" if current
               else ""))
    await show_card(update, head.replace("\n", "<br>"), head,
                    kb([star_row, back_home_row(lang_of(user_id))]))


_buy_inflight = set()


async def show_buyer_input_step(update, p):
    """The checkout input step (owner 2026-11-29, the Qamify shape):
    ONE edited message — '📝 Step 1/1 — Please send your <prompt>' —
    with [❌ Cancel] [🔙 Back]. The prompt is admin text, rendered
    with its premium-emoji sidecar for the payload being built. The
    buyer's next text message completes the purchase (text_router's
    buy_input state); nothing is ordered or charged yet."""
    user_id = update.effective_user.id
    lang = lang_of(user_id)
    rich_text = t(lang, "buy_input_step",
                  prompt=input_prompt_rendered(p, True))
    plain_text = t(lang, "buy_input_step",
                   prompt=input_prompt_rendered(p, False))
    markup = kb([[ibtn(t(lang, "btn_cancel"), "buyin:cancel",
                       slot="cross", style="danger"),
                  ibtn(t(lang, "btn_back"), "buyin:back",
                       slot="back", style="danger")]])
    await show_card(update, rich_text, plain_text, markup)


async def buyin_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Checkout input step buttons. Cancel aborts the purchase
    entirely — no order, no charge — and returns to the product
    card; Back returns to the review card with the chosen quantity
    intact. Both clear the step state first, so a stray later text
    can never complete an aborted purchase."""
    query = update.callback_query
    user_id = update.effective_user.id
    action = query.data.split(":", 1)[1] if ":" in query.data else ""
    state, data = store.get_state(user_id)
    if state != "buy_input" or not data:
        await query.answer("❌", show_alert=True)
        await send_home(update, user_id)
        return
    pid = data.get("pid")
    qty = int(data.get("qty") or 1)
    store.clear_state(user_id)
    p = store.get_product(pid) if pid else None
    await query.answer()
    if action == "back" and p and not p.get("deleted") and p["active"]:
        await show_review(update, context, p, qty)
        return
    if p and not p.get("deleted"):
        await show_product_card(
            update, p, watching=store.is_watching(user_id, pid))
        return
    await send_home(update, user_id)


async def buyes_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Buy-confirm tap. Section I double-tap idempotency: with
    concurrent updates, two taps of the same Buy button (an impatient
    double-tap, or a client retry) could both reach store.purchase
    and deliver twice. The (user, product, qty) key is claimed
    SYNCHRONOUSLY — before the first await — so the second tap sees
    it and gets a toast instead of a second purchase. The claim is
    in-flight only (released in finally): a deliberate repeat buy a
    moment later is a legitimate new purchase and is never blocked.
    Money-core semantics are untouched: store.purchase still runs
    its BEGIN IMMEDIATE transaction exactly once per real buy."""
    query = update.callback_query
    user_id = update.effective_user.id
    lang = lang_of(user_id)
    parts = query.data.split(":")
    try:
        pid = int(parts[1])
        qty = int(parts[2]) if len(parts) > 2 else 1
    except (IndexError, ValueError):
        await query.answer("❌", show_alert=True)
        return
    p = store.get_product(pid)
    if not p or p.get("deleted"):
        await query.answer("❌", show_alert=True)
        await send_home(update, user_id)
        return
    # Plan selection (stashed by pqty_cb / the custom-qty router):
    # the purchase runs against the plan's view + pool. A stale or
    # cross-product entry is ignored; a plan that vanished mid-flow
    # aborts home instead of charging the product-level price.
    plan_entry = context.user_data.get("review_plan") or {}
    plan_id = (plan_entry.get("plan_id")
               if plan_entry.get("pid") == pid else None)
    plan = store.get_plan(plan_id) if plan_id else None
    if plan_id and (not plan or not plan["active"]
                    or plan["product_id"] != pid):
        context.user_data.pop("review_plan", None)
        await query.answer("❌", show_alert=True)
        await send_home(update, user_id)
        return
    if plan is not None:
        p = plan_product_view(p, plan)
    # Audit M3: a crafted callback must not exceed the per-order cap
    # the quantity picker enforces — clamp exactly as qty_cb does.
    qty = max(1, min(qty, max_order_qty(p)))
    # Checkout input prompt (owner 2026-11-29): a manual / pre-order
    # product with an admin-set prompt asks for the buyer's value AT
    # the buy moment — quantity chosen, BEFORE any order is created
    # or charged. Plain purchases only: plan buys never prompt
    # (plans are their own flow). The step is a state; the text
    # router completes the purchase when the buyer sends the value.
    if plan_id is None and product_needs_input(p):
        if not await force_gate_ok(update, context):
            return  # purchase attempts are force-gated too
        await query.answer()
        store.set_state(user_id, "buy_input", {"pid": pid, "qty": qty})
        await show_buyer_input_step(update, p)
        return
    # The plan-less key keeps its original 3-tuple shape; a plan buy
    # keys on the plan too, so two different plans never block each
    # other (and a plan buy never blocks the product-level buy).
    key = ((user_id, pid, qty) if plan_id is None
           else (user_id, pid, qty, plan_id))
    if key in _buy_inflight:
        await query.answer("⏳ This purchase is already processing…")
        return
    _buy_inflight.add(key)
    try:
        await _buyes_execute(update, context, p, pid, qty,
                             plan_id=plan_id)
    finally:
        _buy_inflight.discard(key)


async def _buyes_execute(update, context, p, pid, qty, plan_id=None,
                         buyer_input=""):
    query = update.callback_query
    user_id = update.effective_user.id

    async def _answer(*args, **kwargs):
        # The checkout-input path arrives from a plain text message
        # (no callback query to answer); every other path has one.
        if query is not None:
            await query.answer(*args, **kwargs)
    lang = lang_of(user_id)
    if not await force_gate_ok(update, context):
        return  # purchase attempts are force-gated too
    # Account products (integration step D): Muse is a stub — refuse
    # BEFORE any charge. Other account types need stock NOW: a paid
    # order with nothing to allocate would have to be refunded.
    _dtype = delivery_type_of(p)
    if _dtype in ACCOUNT_DELIVERY_TYPES:
        if _dtype == "muse_account":
            await _answer("❌", show_alert=True)
            await show(update, muse_accts.MUSE_NOT_AVAILABLE_TEXT,
                       kb([back_home_row(lang)]))
            return
        _acct = context.user_data.get("acct_country") or {}
        _country = (_acct.get("country") if _acct.get("pid") == pid
                    else None)
        if not buyer_input and _country:
            buyer_input = f"country:{_country}"
            context.user_data.pop("acct_country", None)
        _price = int(p.get("price_cents") or 25)
        if not wiring.account_stock_available(
                store, get_acct_bridge(), _dtype,
                country_code=_country, price_cents=_price):
            await _answer("❌", show_alert=True)
            await show(update, f"{pe('cross', '❌')} "
                       + t(lang, "out_of_stock"),
                       kb([back_home_row(lang)]))
            return
    name = p["name_en"]
    coupon_entry = context.user_data.get("review_coupon") or {}
    coupon_code = coupon_entry.get("code") if (
        coupon_entry.get("pid") == pid
        and coupon_entry.get("qty") == qty) else None
    try:
        order = store.purchase(user_id, pid, qty, coupon_code=coupon_code,
                               plan_id=plan_id, buyer_input=buyer_input)
    except CouponError as exc:
        context.user_data.pop("review_coupon", None)
        await _answer(_coupon_error_text(exc.reason),
                      show_alert=True)
        await show_review(update, context, p, qty)
        return
    except InsufficientBalance:
        await _answer("❌", show_alert=True)
        _u, _lt, _d, total, _tier = review_totals(p, qty, user_id)
        text, markup = insufficient_parts(total, store.get_balance(user_id))
        await show(update, text, markup)
        return
    except OutOfStock:
        await _answer("❌", show_alert=True)
        await show(update, f"{pe('cross', '❌')} " + t(lang, "out_of_stock"), kb([back_home_row(lang)]))
        return
    except NotFound:
        await _answer("❌", show_alert=True)
        await send_home(update, user_id)
        return
    await _answer("✅")
    if plan_id:
        context.user_data.pop("review_plan", None)
    if coupon_code and order.get("coupon_code"):
        context.user_data.pop("review_coupon", None)
        await alert_coupon_used(context, order, order["coupon_code"],
                                order["coupon_discount_cents"])
    if _dtype in ACCOUNT_DELIVERY_TYPES:
        # Account delivery runs as background tasks (one per unit);
        # the buyer gets a "preparing" card now, and the account
        # (or the email question for Render/iLovePDF) lands in this
        # chat next. The orders sit 'pending' until the hook
        # delivers (Telegram/WhatsApp) or the buyer confirms the
        # email change (Render/iLovePDF).
        for _o in order["orders"]:
            _spawn(wiring.deliver_account_order(
                context.bot, store, get_acct_bridge(), p, _o,
                admin_id=_first_admin_id()))
        _prep_rich = (f"{pe('hourglass', '⏳')} <b>Your account is "
                      f"being prepared</b><br><br>Payment confirmed — "
                      f"your account is on its way to this chat. "
                      f"Telegram/WhatsApp accounts arrive with their "
                      f"tdata ZIP; Render/iLovePDF accounts ask for "
                      f"your email next.")
        _prep_plain = ("⏳ Your account is being prepared\n\nPayment "
                       "confirmed — your account is on its way to "
                       "this chat. Telegram/WhatsApp accounts arrive "
                       "with their tdata ZIP; Render/iLovePDF "
                       "accounts ask for your email next.")
        await show_card(update, _prep_rich, _prep_plain,
                        kb([[ibtn(t(lang, "btn_orders"), "nav:orders",
                                  slot="orders", style="primary")],
                            back_home_row(lang)]))
        await send_menu_message(update)
        return
    if order["status"] == "delivered":
        rich_text, text = render_delivery_parts(p, order)
        if order["delivery_files"]:
            note = t(lang, "delivered_files_note")
            rich_text += f"<br><br>{note}"
            text += f"\n\n{note}"
        await show_card(update, rich_text, text,
                        kb([[ibtn("Rate this order", f"rate:{order['id']}",
                                  slot="star", style="primary")],
                            back_home_row(lang)]))
        for entry in order["delivery_files"]:
            try:
                await context.bot.send_document(user_id, entry["file_id"])
            except Exception:
                log.warning("could not send file for order %s", entry["order_id"])
        await post_feed_purchase(context, p, order, qty)
        await alert_sale(context, p, order, qty)
    else:
        # Manual delivery (owner 2026-11-28): a proper WAITING card —
        # the item is being prepared, the owner will send it right here
        # in this chat; the order sits pending in My Orders until the
        # admin fulfils it (Deliver / Mark delivered on the alert).
        # Pre-order (owner 2026-11-29) rides the same pending queue
        # with its own card: placed, not in stock yet, ETA when set.
        ref = order_ref(order)
        is_preorder = delivery_type_of(p) == "preorder"
        title = t(lang, "preorder_wait_title" if is_preorder
                  else "manual_wait_title")
        body_key = "preorder_wait_body" if is_preorder else "manual_wait_body"
        body_rich = t(lang, body_key, name=pname_html(p),
                      ref=ref)
        body_plain = t(lang, body_key, name=pname_plain(p),
                       ref=ref)
        if is_preorder and eta_text_of(p):
            body_rich += "\n" + t(
                lang, "preorder_eta_line",
                eta=eta_rendered(p, True))
            body_plain += "\n" + t(
                lang, "preorder_eta_line",
                eta=eta_rendered(p, False))
        # Plan buy (owner 2026-11-29): the waiting card names the
        # plan the buyer paid for — a pre-order plan pends exactly
        # like a plain pre-order, at the plan's own price.
        _plan = store.get_plan(order.get("plan_id"))
        if _plan:
            body_rich += (f"\nPlan: <b>"
                          f"{plan_label_html(p, _plan['name'], rich_mode=True)}"
                          f"</b>")
            body_plain += (f"\nPlan: "
                           f"{plan_label_html(p, _plan['name'], rich_mode=False)}")
        # Warranty (owner 2026-11-29): the effective warranty line
        # (the bought plan's own, else the product's) when set.
        wline_r = warranty_line(p, _plan, rich_mode=True)
        if wline_r:
            body_rich += f"\n{wline_r}"
            body_plain += (f"\n{warranty_line(p, _plan, rich_mode=False)}")
        if qty > 1:
            qline = (f"Quantity: {qty}" if lang == "en"
                     else f"الكمية: {qty}")
            body_rich += f"<br>{qline}"
            body_plain += f"\n{qline}"
        rich_text = title + "<br><br>" + body_rich.replace("\n", "<br>")
        plain_text = title + "\n\n" + body_plain
        await show_card(update, rich_text, plain_text,
                        kb([[ibtn(t(lang, "btn_orders"), "nav:orders",
                                  slot="orders", style="primary")],
                            back_home_row(lang)]))
        await alert_manual_pending(context, p, order, qty)
    await maybe_stock_alerts(context, pid)
    await send_menu_message(update)


# --------------------------------------------------------------------------
# stock alerts + low-stock admin DMs
# --------------------------------------------------------------------------
def low_stock_threshold():
    try:
        return max(0, int(store.get_setting("low_stock_threshold", "3") or 3))
    except (TypeError, ValueError):
        return 3


async def maybe_low_stock_alert(context, product_id):
    """DM the admins ONCE per low-stock LEVEL crossing (wave 3): the
    levels are 2, 1 and 0 — store.low_stock_event keeps the edge state
    (last-alerted level in kv; resets when stock rises above 2).
    Called after purchases, loads and refunds via maybe_stock_alerts.
    Toggleable as the Settings -> Alerts kind 'low_stock' (default ON);
    the legacy 'stock' toggle ALSO gates it (Phase 0.8 wired this
    alert to that toggle and its test pins the behaviour). Returns
    the level it alerted (or None) so maybe_stock_alerts can keep the
    separate zero-stock card from doubling the level-0 card."""
    if not alert_enabled("low_stock") or not alert_enabled("stock"):
        return None
    try:
        level = store.low_stock_event(product_id)
        if level is None:
            return None
        p = store.get_product(product_id)
        if not p:
            return None
        if level == 0:
            head = f"{pe('stock', '📦')} <b>Out of stock</b>"
        else:
            head = f"{pe('warning', '⚠️')} <b>Low stock</b>"
        text = (f"{head}\n\n"
                f"<b>{pname_html(p)}</b>\n"
                f"Stock left: <b>{store.pool_stock(p)}</b>")
        markup = kb([[ibtn("📦 Load stock",
                           f"adm:codes_load:{product_id}", slot="stock")]])
        for admin_id in all_admin_ids():
            try:
                await context.bot.send_message(admin_id, text,
                                               reply_markup=markup,
                                               parse_mode=ParseMode.HTML)
            except Exception:
                pass
        return level
    except Exception:
        log.warning("low-stock alert failed for product %s", product_id)
        return None


async def broadcast_card(context, admin_id, text, markup, plain_text=None):
    """Fan a card out to all non-banned users via the v1 broadcast fan-out:
    ONE progress message edited in place, counts reported at the end."""
    recipients = store.all_user_ids(non_banned_only=True)
    progress = await context.bot.send_message(
        admin_id, f"📣 Sending… 0/{len(recipients)}")

    async def send_one(uid):
        try:
            await rich.send_rich(context.bot, uid, text,
                                 plain_text or text, markup)
        except Forbidden:
            raise fanout.BlockedError

    async def on_progress(sent, failed, blocked, done, total):
        try:
            await progress.edit_text(
                f"📣 Sending… {done}/{total}\n✅ {sent} · ❌ {failed} · 🚫 {blocked}")
        except Exception:
            pass

    result = await fanout.broadcast_send(recipients, send_one,
                                         progress_every=20, on_progress=on_progress)
    final = (f"📣 <b>Done</b>\n\n✅ Sent: {result['sent']}\n"
             f"❌ Failed: {result['failed']}\n🚫 Blocked: {result['blocked']}\n"
             f"👥 Total: {result['total']}")
    try:
        await progress.edit_text(final, parse_mode=ParseMode.HTML)
    except Exception:
        await context.bot.send_message(admin_id, final, parse_mode=ParseMode.HTML)
    return result


def price_drop_parts(p, promo_cents):
    """The Price Drop broadcast card (owner's GGSoma screenshot shape):
    sale title, product line, STRUCK old price, new price, footer, and
    ONE [Buy Now] deep-link button onto the product purchase page."""
    text = (f"{pe('shop', '🛍')} <b>Price Drop!</b>\n\n"
            f"{pe('products', '🛒')} <b>{pname_html(p)}</b>\n\n"
            f"Was: <s>{usd_amount(p['price_cents'])} USD</s>\n"
            f"Now: <b>{usd_amount(promo_cents)} USD</b>\n\n"
            f"Limited time offer — buy now!")
    markup = kb([[ibtn("🛒 Buy Now", url=product_deep_link(p),
                       slot="products", style="success")]])
    return text, markup


def _countdown_txt(seconds):
    """Human countdown for cards: '2d 3h', '5h 12m', '45m', '1m'."""
    seconds = max(0, int(seconds))
    d, rem = divmod(seconds, 86400)
    h, rem = divmod(rem, 3600)
    m = rem // 60
    if d:
        return f"{d}d {h}h"
    if h:
        return f"{h}h {m}m"
    return f"{max(1, m)}m"


def flash_sale_parts(p):
    """(rich, plain, markup) for the channel Flash Sale announce —
    the price_drop_parts shape: sale title, product line, STRUCK old
    price, new price, countdown, ONE [Buy Now] deep-link button."""
    pct = int(p["flash_pct"])
    noflash = dict(p)
    noflash["flash_pct"] = None
    was = Store.unit_price_for(noflash, 1)
    now_price = Store.unit_price_for(p, 1)
    left = _countdown_txt(int(p["flash_ends_ts"]) - int(time.time()))
    text = (f"{pe('bolt', '⚡')} <b>FLASH SALE −{pct}%</b>\n\n"
            f"{pe('products', '🛒')} <b>{pname_html(p)}</b>\n\n"
            f"Was: <s>{usd_amount(was)} USD</s>\n"
            f"Now: <b>{usd_amount(now_price)} USD</b>\n\n"
            f"{pe('hourglass', '⏳')} Ends in {left} — hurry!")
    plain = (f"⚡ FLASH SALE −{pct}%\n\n"
             f"{pname_plain(p)}\n\n"
             f"Was: {usd_amount(was)} USD\n"
             f"Now: {usd_amount(now_price)} USD\n\n"
             f"⏳ Ends in {left} — hurry!")
    markup = kb([[ibtn("🛒 Buy Now", url=product_deep_link(p),
                       slot="products", style="success")]])
    return text, plain, markup


def flash_duration_parts(p, pct):
    """(text, markup) for the flash duration picker (shared by the
    preset-% path and the custom-% text state)."""
    rows = [[btn("1h", f"adm:flash_go:{p['id']}:{pct}:1"),
             btn("3h", f"adm:flash_go:{p['id']}:{pct}:3"),
             btn("6h", f"adm:flash_go:{p['id']}:{pct}:6")],
            [btn("12h", f"adm:flash_go:{p['id']}:{pct}:12"),
             btn("24h", f"adm:flash_go:{p['id']}:{pct}:24"),
             btn("✏️ Custom", f"adm:flash_hours:{p['id']}:{pct}")],
            [btn("⬅️ Back", f"adm:flash:{p['id']}")]]
    text = (f"⚡ <b>Flash Sale −{pct}%</b> on "
            f"<b>{pname_html(p)}</b>\n\nHow long should it run?")
    return text, kb(rows)


async def activate_flash_sale(context, p, pct, hours):
    """Start a flash sale NOW: write the pricing switch, announce to
    the activity channel via the stage->forward route (premium emojis
    survive) and remember the post id so expiry / early end can
    remove it. A channel failure never blocks the sale itself.
    FIX (wave-3 verification): a sale already on this product is
    ENDED first — set_flash_sale overwrites the row and NULLs
    channel_msg_id, so without this the first announce post would
    be orphaned in the channel forever (a stale duration-picker tap
    re-activating the sale is exactly how it happened)."""
    if store.get_flash_sale(p["id"]):
        await end_flash_sale(context, p["id"])
    ends_ts = int(time.time() + float(hours) * 3600)
    store.set_flash_sale(p["id"], pct, ends_ts)
    p = store.get_product(p["id"])
    channel = activity_channel_ref()
    if channel:
        text, plain, markup = flash_sale_parts(p)
        try:
            fwd = await _post_channel_rich(context, channel, text,
                                           plain, markup)
            msg_id = _sent_message_id(fwd)
            if msg_id:
                store.set_flash_channel_msg(p["id"], msg_id)
        except Exception:
            log.warning("flash sale channel post failed (product %s)",
                        p["id"], exc_info=True)
    return store.get_product(p["id"])


async def end_flash_sale(context, product_id, notify_on_fail=False):
    """End a flash sale (admin early end or the expiry sweeper):
    clearing the row reverts pricing at once; the channel announce
    post is deleted. At expiry (notify_on_fail) a failed delete
    falls back to a short 'sale ended' note in the channel.
    Returns the removed sale row, or None when none was live."""
    row = store.clear_flash_sale(product_id)
    if not row:
        return None
    msg_id = row.get("channel_msg_id")
    channel = activity_channel_ref()
    if msg_id and channel:
        try:
            await context.bot.delete_message(channel, int(msg_id))
        except Exception:
            log.warning("flash sale post delete failed (product %s)",
                        product_id, exc_info=True)
            if notify_on_fail:
                p = store.get_product(product_id)
                name = pname_html(p) if p else f"#{product_id}"
                plain_name = pname_plain(p) if p else f"#{product_id}"
                try:
                    await _post_channel_rich(
                        context, channel,
                        f"{pe('bolt', '⚡')} <b>Flash Sale ended</b>"
                        f"\n\n<b>{name}</b> is back to its regular "
                        f"price.",
                        f"⚡ Flash Sale ended\n\n{plain_name} is back "
                        f"to its regular price.", None)
                except Exception:
                    log.warning("flash sale ended note failed "
                                "(product %s)", product_id,
                                exc_info=True)
    return row


async def flash_sale_sweeper(context):
    """Every minute: retire flash sales whose window has closed
    (remove the channel announce). Pricing correctness never
    depends on this job — unit_price_for time-checks ends_ts."""
    try:
        rows = store.expired_flash_sales(int(time.time()))
    except Exception:
        log.warning("flash sweeper read failed", exc_info=True)
        return
    for row in rows:
        try:
            await end_flash_sale(context, row["product_id"],
                                 notify_on_fail=True)
        except Exception:
            log.warning("flash expiry failed for product %s",
                        row["product_id"], exc_info=True)


def _product_lead(p):
    """The product's lead icon as (rich_html, plain_char): when the
    product name begins with the admin's own emoji, THAT emoji leads
    (extracted verbatim — no premium icon is added, admin-emoji rule);
    otherwise the premium products-slot icon / its plain fallback."""
    name = p["name_en"]
    if _starts_with_emoji(name):
        i = 0
        while i < len(name) and _is_emoji_char(name[i]):
            i += 1
        cluster = name[:i]
        return html.escape(cluster), cluster
    return pe("products", "🛒"), "🛒"


def stock_alert_parts(p, added, stock):
    """The single-product New Stock card — EXACT GGSoma layout (owner
    spec 2026-11-28):
      rich:  <blockquote>{icon} <b>New stock added!</b></blockquote>
             Added: {n} / Current stock: {m}   (own lines)
             {premium ⚡} Hurry up and buy now!
             <blockquote>{icon} {product name verbatim}</blockquote>
             + ONE full-width GREEN [Buy now] deep-link button.
      plain: the same lines in order, no blockquote tags, single plain
             emojis. Returns (rich, plain, markup)."""
    icon_rich, icon_plain = _product_lead(p)
    name = p["name_en"]
    chip_rich = ("" if _starts_with_emoji(name) else icon_rich + " ")
    chip_plain = ("" if _starts_with_emoji(name) else icon_plain + " ")
    rich = (f"<blockquote>{icon_rich} <b>New stock added!</b>"
            f"</blockquote>\n"
            f"Added: {added}\n"
            f"Current stock: {stock}\n\n"
            f"{pe('bolt', '⚡')} Hurry up and buy now!\n"
            f"<blockquote>{chip_rich}{html.escape(name)}</blockquote>")
    plain = (f"{icon_plain} <b>New stock added!</b>\n"
             f"Added: {added}\n"
             f"Current stock: {stock}\n\n"
             f"⚡ Hurry up and buy now!\n"
             f"{chip_plain}{html.escape(name)}")
    markup = kb([[ibtn("Buy now", url=product_deep_link(p),
                       slot="products", style="success")]])
    return rich, plain, markup


async def broadcast_stock_alert(context, admin_id, p, added):
    rich_text, plain_text, markup = stock_alert_parts(
        p, added, store.pool_stock(p))
    return await broadcast_card(context, admin_id, rich_text, markup,
                                plain_text)


async def notify_stock_added(context, admin_id, p, added, dm=True,
                             channel=False):
    """THE shared stock-added notify (Phase 0.10 stock truth): every
    announcement path (scan-confirm alert, bcns broadcast, digest)
    funnels through here. 'Added' is a count of rows ACTUALLY
    INSERTED by store.add_codes — never a typed/parsed claim — and
    'Current stock' is re-read post-commit at send time. added < 1
    (a duplicate-only load) fires NOTHING anywhere."""
    if not p or int(added or 0) < 1:
        return False
    rich_text, plain_text, markup = stock_alert_parts(
        p, int(added), store.pool_stock(p))
    sent = False
    if channel:
        ref = post_channel_ref()
        if ref:
            try:
                # Section M: premium-bearing channel post — rides
                # the stage->forward route, never a direct send.
                await _post_channel_rich(context, ref, rich_text,
                                         plain_text, markup)
                sent = True
            except Exception:
                log.warning("stock-added channel post failed",
                            exc_info=True)
    if dm:
        await broadcast_card(context, admin_id, rich_text, markup,
                             plain_text)
        sent = True
    return sent


def _record_last_load(pid, added):
    """Record the product's most recent real load (rows ACTUALLY
    inserted) for the announcement flows — the ONE write every add
    path funnels through (confirm finish, file loads, and the
    sold-before Add-back paths). A zero-add NEVER records: it must
    not clobber a real previous load with "0" (digest rider
    2026-11-28 — a zero-add Confirm overwrote the record and the
    digest then claimed no load had ever happened, while an
    Add-all-back restock inserted rows but recorded nothing)."""
    if added and int(added) > 0:
        store.set_setting(f"last_load:{pid}", str(int(added)))


def last_load_count(pid):
    """Rows inserted by the product's most recent real load
    (recorded by _record_last_load from add paths' actual inserted
    counts). Announcement flows anchor their 'Added' to this
    (Phase 0.10)."""
    try:
        return int(store.get_setting(f"last_load:{pid}") or 0)
    except (TypeError, ValueError):
        return 0


# --------------------------------------------------------------------------
# restock digest (owner 2026-11-28, HMK "JUST RESTOCKED" layout): ONE
# message covering MANY products, each block auto-filled from live data.
# --------------------------------------------------------------------------
DIGEST_MAX_PRODUCTS = 8

_DIGEST_DESTS = (("dm", "👥 DM broadcast"), ("channel", "📣 Post channel"),
                 ("both", "👥+📣 Both"))


def digest_entries(picks):
    """Resolve the admin's picks {pid: added} to live digest entries
    (product, added, live stock, promo-aware unit price, bulk tiers),
    in pick order. Products that vanished or lost their pool drop out.

    Phase 0.10 stock truth: each entry's 'Added' is ANCHORED to the
    product's last recorded load (rows actually inserted by
    add_codes) — the pick's typed count never reaches the card — and
    a product with no recorded load drops out entirely."""
    entries = []
    for pid_raw, added in (picks or {}).items():
        try:
            pid = int(pid_raw)
        except (TypeError, ValueError):
            continue
        p = store.get_product(pid)
        if not p or p.get("deleted"):
            continue
        stock = store.pool_stock(p)
        if stock is None:
            continue
        anchored = last_load_count(pid)
        if anchored < 1:
            continue
        entries.append({
            "product": p,
            "added": anchored,
            "stock": stock,
            "unit": Store.unit_price_for(p, 1),
            "tiers": Store.tiers_of(p),
        })
    return entries


def restock_digest_parts(entries):
    """ONE digest message (<= DIGEST_MAX_PRODUCTS entries): the rich
    'JUST RESTOCKED' body (premium icons only) + ONE GREEN full-width
    deep-link button per product ('{name} — ${price}')."""
    lines = [f"{pe('plus', '✚')} <b>JUST RESTOCKED</b>", ""]
    rows = []
    for e in entries:
        p = e["product"]
        lines.append(f"<b>{pname_html(p)}</b>")
        lines.append(f"{pe('plus', '✚')} Added: {e['added']}")
        lines.append(f"{pe('stats', '📊')} Current stock: {e['stock']}")
        lines.append(f"{pe('price', '💲')} Price: ${usd_amount(e['unit'])}")
        if e["tiers"]:
            bulk = " · ".join(
                f"{tier['min_qty']}+ → "
                f"${usd_amount(Store.unit_price_for(p, tier['min_qty']))}"
                f" / each"
                for tier in e["tiers"])
            lines.append(f"{pe('plus', '✚')} Bulk: {bulk}")
        lines.append("")
        rows.append([product_button(
            p, f"{p['name_en']} — ${usd_amount(e['unit'])}",
            url=product_deep_link(p), style="success")])
    lines.append(f"{pe('tag', '🔖')} Use /shop to see all products, or tap "
                 f"a button below to buy now!")
    return "\n".join(lines), kb(rows)


def restock_digest_chunks(entries):
    """Split entries into digest messages of at most DIGEST_MAX_PRODUCTS
    (Telegram button caps); order is preserved."""
    return [entries[i:i + DIGEST_MAX_PRODUCTS]
            for i in range(0, len(entries), DIGEST_MAX_PRODUCTS)]


async def send_restock_digest(context, admin_id, entries, dest):
    """Send the digest to the chosen destination(s): the post channel
    and/or a DM broadcast to all users (the existing fanout with ONE
    edit-in-place progress message per digest message). Returns the
    number of digest messages sent."""
    chunks = restock_digest_chunks(entries)
    if dest in ("channel", "both"):
        channel = post_channel_ref()
        for chunk in chunks:
            text, markup = restock_digest_parts(chunk)
            # Section M: premium-bearing channel post — rides the
            # stage->forward route, never a direct send.
            await _post_channel_rich(context, channel, text, text,
                                     markup)
    if dest in ("dm", "both"):
        for chunk in chunks:
            text, markup = restock_digest_parts(chunk)
            await broadcast_card(context, admin_id, text, markup)
    return len(chunks)


def _digest_state_data(user_id):
    state, data = store.get_state(user_id)
    if state in ("adm_bcrd", "adm_bcrd_preview") and isinstance(data, dict):
        return state, data
    return None, {}


async def digest_picker_show(update, data):
    """The digest composer: toggle a product in/out, choose the
    destination, then Preview."""
    picks = data.get("picks") or {}
    dest = data.get("dest") or "dm"
    lines = ["📦 <b>Restock Digest</b>", "",
             "Tap products to include them. Each product's Added count "
             "defaults to its most recent stock load — you can adjust it "
             "in the preview.", ""]
    rows = []
    for p in store.list_products(active_only=False):
        if p.get("deleted") or store.pool_stock(p) is None:
            continue
        mark = "☑️" if str(p["id"]) in picks else "⬜"
        rows.append([btn(f"{mark} {pname_plain(p)} — stock "
                         f"{store.pool_stock(p)}",
                         f"adm:bcrd_tgl:{p['id']}")])
    dest_row = []
    for key, label in _DIGEST_DESTS:
        mark = "☑️ " if dest == key else ""
        dest_row.append(btn(f"{mark}{label}", f"adm:bcrd_dest:{key}"))
    rows.append(dest_row)
    rows.append([btn("👁 Preview", "adm:bcrd_preview"),
                 btn("❌ Cancel", "adm:broadcast")])
    lines.append(f"Selected: {len(picks)} product(s) · Destination: "
                 f"{dict(_DIGEST_DESTS)[dest]}")
    await show(update, "\n".join(lines), kb(rows))


async def digest_preview_show(update, data):
    """Preview the FIRST digest message (with a split note when the
    picks span several messages) + per-product Added editors + Send."""
    entries = digest_entries(data.get("picks") or {})
    chunks = restock_digest_chunks(entries)
    dest_label = dict(_DIGEST_DESTS)[data.get("dest") or "dm"]
    head = (f"👁 <b>Preview</b> — Restock Digest → {dest_label}\n"
            f"{len(entries)} product(s) · {len(chunks)} message(s)"
            + (" (split at 8 products per message)" if len(chunks) > 1
               else "")
            + "\n\n")
    text, _markup = restock_digest_parts(chunks[0])
    rows = []
    for e in entries:
        rows.append([btn(f"✏️ {e['product']['name_en']} — "
                         f"Added: {e['added']}",
                         f"adm:bcrd_edit:{e['product']['id']}")])
    rows.append([btn("✅ Send digest", "adm:bcrd_go"),
                 btn("🔙 Products", "adm:bcrd_pick")])
    rows.append([btn("❌ Cancel", "adm:broadcast")])
    await show(update, head + text, kb(rows))


def offer_parts(p):
    """The limited-time offer broadcast card (Was/Now) + [Buy now]
    deep-link button."""
    text = (f"{pe('fire', '🔥')} <b>{pname_html(p)}</b>\n\n"
            f"Was: <s>{usd_amount(p['price_cents'])} USD</s>\n"
            f"Now: <b>{usd_amount(p['promo_price_cents'])} USD</b>")
    markup = kb([[ibtn("🛒 Buy now", url=product_deep_link(p),
                       slot="products", style="primary")]])
    return text, markup


# --------------------------------------------------------------------------
# force-sub gate + referral lifecycle (24h channel watch)
# --------------------------------------------------------------------------
REFERRAL_WINDOW_SECONDS = 86400  # 24h


def force_channel():
    return (store.get_setting("force_channel") or "").strip()


def referral_reward_cents():
    try:
        return max(0, int(store.get_setting("referral_reward_cents", "1") or 1))
    except (TypeError, ValueError):
        return 1


async def is_channel_member(bot, channel, user_id):
    """True/False live membership; None on API error (callers fail closed
    or skip — never guess). member/administrator/creator pass;
    restricted/kicked/left FAIL (owner defect fix 2026-11-28). Errors
    are logged with the chat ref used."""
    try:
        member = await bot.get_chat_member(channel, user_id)
        return member.status in ("member", "administrator", "creator")
    except Exception:
        log.warning("membership check failed (chat=%s user=%s)",
                    channel, user_id, exc_info=True)
        return None


def force_channel_ref():
    """The ref membership checks run against: the numeric channel id
    stored at save time when available, else the stored value
    NORMALISED (Phase 0.10 read-time resolution: a raw t.me URL used
    to go to the API verbatim and every check failed with 'chat not
    found' — the owner's IMG_5491 gate screenshot)."""
    stored_id = (store.get_setting("force_channel_id") or "").strip()
    if stored_id:
        return stored_id
    return normalize_chat_ref(force_channel())


async def _force_ref_live(bot):
    """Resolve the force channel to its numeric id ON THE FLY when no
    id is stored, writing id/title/link back so the gate card and all
    later checks use the resolved form (self-healing; complements the
    0.6 boot migration). Falls back to the normalised ref."""
    stored_id = (store.get_setting("force_channel_id") or "").strip()
    if stored_id:
        return stored_id
    ref = normalize_chat_ref(force_channel())
    if not ref.startswith("@"):
        return ref
    try:
        chat = await bot.get_chat(ref)
    except Exception:
        return ref
    store.set_setting("force_channel_id", str(chat.id))
    if getattr(chat, "title", None):
        store.set_setting("force_channel_title", chat.title)
    username = getattr(chat, "username", None) or ref.lstrip("@")
    store.set_setting("force_channel_link", f"https://t.me/{username}")
    return str(chat.id)


def normalize_chat_ref(raw):
    """THE shared chat-reference parser (Phase 0.6-C / 0.7 surface 1):
    any form a human types -> the ref getChat understands. Accepts
    '@name', 'name', 't.me/name', 'https://t.me/name', 't.me/+invite'
    (kept as the '+…' tail), and numeric ids (returned as-is).
    '' in -> '' out. Deterministic, no I/O."""
    s = (raw or "").strip()
    if not s:
        return ""
    if "t.me/" in s:
        tail = s.split("t.me/", 1)[1].strip("/")
        tail = tail.split("/")[0].split("?")[0].strip()
        if not tail:
            return ""
        return tail if tail.startswith("+") else "@" + tail.lstrip("@")
    if s.startswith("@"):
        return s
    if s.lstrip("-").isdigit():
        return s
    return "@" + s


async def _resolve_force_channel(context, raw):
    """Resolve an admin-typed force channel AT SAVE TIME (owner defect
    fix 2026-11-28): getChat + a bot-access check (getChatMember for
    the bot itself). Returns (stored_value, chat_id, title, join_link)
    or None when the bot cannot access the channel or no join link can
    be offered — the caller then refuses to save (no silent unlinked
    state). Accepts @username, t.me links, invite links, numeric ids."""
    s = (raw or "").strip()
    if not s:
        return None
    ref = normalize_chat_ref(s)
    try:
        chat = await context.bot.get_chat(ref)
    except Exception:
        log.warning("force channel resolve failed for %r", s,
                    exc_info=True)
        return None
    try:
        me = await context.bot.get_me()
        bot_member = await context.bot.get_chat_member(chat.id, me.id)
        if bot_member.status in ("left", "kicked"):
            return None
    except Exception:
        log.warning("force channel bot-access check failed (chat=%s)",
                    chat.id, exc_info=True)
        return None
    if getattr(chat, "username", None):
        return (f"@{chat.username}", str(chat.id),
                chat.title or f"@{chat.username}",
                f"https://t.me/{chat.username}")
    if getattr(chat, "invite_link", None):
        return (str(chat.id), str(chat.id), chat.title or str(chat.id),
                chat.invite_link)
    if s.startswith(("https://t.me/+", "t.me/+")):
        return (str(chat.id), str(chat.id), chat.title or str(chat.id),
                s if s.startswith("http") else f"https://{s}")
    return None  # no join link can be offered — never save unlinked


async def resolve_channel_for_posting(context, raw):
    """Resolve + verify a channel the bot must POST to (post channel,
    activity channel — Phase 0.6-C). Returns ((stored, chat_id, title),
    None) on success or (None, reason) with reason one of
    'unresolvable' / 'bot-not-member' / 'no-post-rights'.

    Root cause this fixes (CONFIRMED live 2026-11-28): the stored
    value 'https://t.me/netflixhivea' was passed to the API AS the
    chat_id -> 400 'chat not found', while the bot was in fact an
    admin of the channel with can_post_messages=true. The stored FORM
    must never be the failure: any typed form is normalised, resolved
    via getChat to the numeric id, and the bot's post rights are
    verified BEFORE the value is saved."""
    ref = normalize_chat_ref(raw)
    if not ref:
        return None, "unresolvable"
    try:
        chat = await context.bot.get_chat(ref)
    except Exception:
        log.warning("posting-channel resolve failed for %r", raw,
                    exc_info=True)
        return None, "unresolvable"
    try:
        me = await context.bot.get_me()
        member = await context.bot.get_chat_member(chat.id, me.id)
    except Exception:
        log.warning("posting-channel member check failed (chat=%s)",
                    getattr(chat, "id", "?"), exc_info=True)
        return None, "bot-not-member"
    status = getattr(member, "status", "")
    if status in ("left", "kicked"):
        return None, "bot-not-member"
    if status == "administrator":
        can_post = getattr(member, "can_post_messages", None)
        if can_post is False:
            return None, "no-post-rights"
    stored = (f"@{chat.username}" if getattr(chat, "username", None)
              else str(chat.id))
    return (stored, str(chat.id), chat.title or stored), None


def post_channel_ref():
    """The ref product/digest posts go to: the numeric id stored at
    save/migration time when available, else the raw setting."""
    return (store.get_setting("post_channel_id")
            or store.get_setting("post_channel") or "").strip()


def activity_channel_ref():
    """The ref activity-feed posts go to (numeric id preferred)."""
    return (store.get_setting("activity_channel_id")
            or store.get_setting("activity_channel") or "").strip()


def feed_stage_dm_ref():
    """The feed stage is the OWNER's DM (design correction
    2026-11-28, live-proven): a stage CHANNEL stored 0 custom_emoji
    entities (Telegram strips bot->channel sends at rest), while a
    post sent to the owner's DM stored them and its forward into
    the activity channel carried them through. The legacy
    feed_stage_channel* settings are ignored (harmless if present)."""
    return config.OWNER_ID


_CHANNEL_KEYS = ("force_channel", "post_channel", "activity_channel")


async def migrate_channel_settings(bot):
    """Boot migration (Phase 0.6-C): stored channel values may be raw
    t.me URLs (the feed-breaking defect). Each of force/post/activity
    is resolved through the posting resolver; on success the stored
    value is rewritten to @name + the numeric *_id + *_title and the
    per-channel status kv is set to 'ok'; on failure the status kv
    records why (Settings -> Channels shows it). Idempotent: a channel
    with a stored *_id AND a recorded status is skipped. The force
    channel's join link is rebuilt from the username when missing."""
    context = SimpleNamespace(bot=bot)
    for key in _CHANNEL_KEYS:
        raw = (store.get_setting(key) or "").strip()
        if not raw:
            continue
        if store.get_setting(f"{key}_id") and \
                store.kv_get(f"chan_status:{key}"):
            continue
        resolved, reason = await resolve_channel_for_posting(context,
                                                             raw)
        if resolved:
            stored, chat_id, title = resolved
            store.set_setting(key, stored)
            store.set_setting(f"{key}_id", chat_id)
            store.set_setting(f"{key}_title", title)
            if key == "force_channel" and stored.startswith("@") and \
                    not (store.get_setting("force_channel_link")
                         or "").strip():
                store.set_setting("force_channel_link",
                                  f"https://t.me/{stored[1:]}")
            store.kv_set(f"chan_status:{key}", "ok")
        else:
            store.kv_set(f"chan_status:{key}", reason)


def channel_status(key):
    """One-line status for Settings -> Channels: the recorded status,
    or 'ok' when a resolved id exists, or 'not set'."""
    if not (store.get_setting(key) or "").strip():
        return "not set"
    return (store.kv_get(f"chan_status:{key}")
            or ("ok" if store.get_setting(f"{key}_id") else "unresolved"))


def _display(user):
    if not user:
        return "—"
    if user.get("username"):
        return f"@{user['username']}"
    return user.get("name") or str(user.get("id", "—"))


async def _dm(bot, user_id, text, markup=None):
    try:
        await bot.send_message(user_id, text, reply_markup=markup,
                               parse_mode=ParseMode.HTML)
    except Exception:
        pass


def force_gate_parts(note=None):
    """The force-sub gate card — ALWAYS rendered in full (owner defect
    fix 2026-11-28): premium heading, one URL join button labelled with
    the channel TITLE (link + title stored at save time), and the
    [I joined — Check] primary button. A verification failure only ADDS
    a small note — it never replaces the card or removes the buttons."""
    # Title/link fall back to the stored channel itself (Phase 0.10):
    # with only a raw t.me URL stored, the join button and the channel
    # name are DERIVED from it — the card never degrades to a bare
    # link in the text with no join button (owner's IMG_5491).
    ref = normalize_chat_ref(force_channel())
    username = ref.lstrip("@") if ref.startswith("@") else ""
    title = (store.get_setting("force_channel_title")
             or (f"@{username}" if username else "")
             or force_channel() or "our channel")
    link = (store.get_setting("force_channel_link") or "").strip()
    if not link and username:
        link = f"https://t.me/{username}"
    lines = [f"{pe('announce', '📣')} <b>Join our channel to use the "
             f"shop</b>",
             "",
             f"Please join <b>{html.escape(title)}</b>"
             + (f" (@{html.escape(username)})" if username
                and not title.startswith("@") else "")
             + ", then tap <b>I joined — Check</b>."]
    if note:
        lines += ["", note]
    rows = []
    if link:
        slot = None if _starts_with_emoji(title) else "announce"
        rows.append([ibtn(title, url=link, slot=slot, style="primary")])
    rows.append([ibtn("I joined — Check", "force:recheck", slot="check",
                      style="primary")])
    return "\n".join(lines), kb(rows)


async def force_gate_ok(update, context):
    """Force-sub gate for /start and purchase attempts. Returns True when
    the user may proceed; when blocked (or unverifiable), shows the FULL
    gate card — join buttons always available — and returns False.
    Admins are exempt; no channel set = no gate."""
    user_id = update.effective_user.id
    if not force_channel() or is_admin(user_id):
        return True
    ref = await _force_ref_live(context.bot)
    member = await is_channel_member(context.bot, ref, user_id)
    if member is True:
        # Record the pass (the leave watcher's other half) and clear
        # any dirty mark — the next gate contact starts clean.
        store.kv_set(f"gate_pass:{user_id}", str(int(time.time())))
        store.kv_set(f"gate_dirty:{user_id}", "")
        return True
    note = None
    if member is None:
        note = (f"{pe('warning', '⚠️')} We couldn't check your "
                f"membership just now — if you've already joined, tap "
                f"<b>I joined — Check</b>.")
    text, markup = force_gate_parts(note)
    await show(update, text, markup)
    return False


async def _after_gate_ok(update, context=None):
    """Post-gate continuation: a stashed deep-link payload (prod_<id>)
    resumes to the product card; everyone else lands on home. A user
    who arrived via a referral link gets the welcome card here too
    (exactly once — claim_event dedupes against the direct path)."""
    user_id = update.effective_user.id
    if context is not None:
        pending = store.pending_referral_for(user_id)
        if pending:
            await send_referral_welcome(
                context, user_id, store.get_user(pending["inviter_id"]))
    state, data = store.get_state(user_id)
    if state == "pending_start" and data.get("prod"):
        store.clear_state(user_id)
        await send_product_landing(update, int(data["prod"]))
        return
    await send_home(update, user_id, keyboard=True,
                    first_name=update.effective_user.first_name or "")


async def force_recheck_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    user_id = update.effective_user.id
    channel = force_channel()
    if not channel or is_admin(user_id):
        await query.answer("✅")
        await _after_gate_ok(update, context)
        return
    member = await is_channel_member(context.bot, force_channel_ref(),
                                     user_id)
    if member is True:
        await query.answer("✅ Welcome!")
        await _after_gate_ok(update, context)
    elif member is None:
        await query.answer("⚠️ Couldn't verify yet — try again in a moment.",
                           show_alert=True)
        note = (f"{pe('warning', '⚠️')} We couldn't check your "
                f"membership just now — if you've already joined, tap "
                f"<b>I joined — Check</b>.")
        text, markup = force_gate_parts(note)
        await show(update, text, markup)
    else:
        await query.answer("You haven't joined the channel yet.",
                           show_alert=True)
        text, markup = force_gate_parts()
        await show(update, text, markup)


async def send_referral_welcome(context, invitee_id, inviter):
    """Welcome card for a user who arrived via a referral link
    (owner 2026-11-28): rich, premium icons only, sent EXACTLY ONCE
    per referred user (claim_event dedupe)."""
    if not store.claim_event("referrals", f"welcome:{invitee_id}"):
        return
    name = html.escape((inviter or {}).get("name") or "A friend")
    lines = [f"{pe('party', '🎉')} <b>Welcome to "
             f"{shop_name_html('en')}!</b>", "",
             f"{pe('invite', '🎁')} You arrived through <b>{name}</b>'s "
             f"invite link.",
             f"{pe('hourglass', '⏳')} Once you've been around for "
             f"24 hours, your friend earns a small reward — thanks for "
             f"joining!"]
    if force_channel():
        lines.append(f"{pe('check', '✅')} Staying in our channel for "
                     f"those 24 hours keeps the reward on track.")
    text = "\n".join(lines)
    try:
        await rich.send_rich(
            context.bot, invitee_id, text, text,
            kb([[ibtn(t("en", "m_products"), "nav:shop", slot="products",
                      style="primary")]]))
    except Exception:
        pass


async def notify_referral_pending(context, referral, invitee_user):
    text = (f"{pe('hourglass', '⏳')} <b>New referral — pending</b>\n\n"
            f"{pe('users', '👥')} Someone joined with your link.\n"
            f"{pe('money_bag', '💰')} Your "
            f"+{fmt_usd(referral_reward_cents())} reward is pending — "
            f"it lands after 24 hours.")
    if force_channel():
        text += ("\nThey need to stay in the channel for the full "
                 "24 hours.")
    await _dm(context.bot, referral["inviter_id"], text)


async def notify_referral_cancelled(context, referral, why):
    if why == "left":
        text = (f"{pe('cross', '❌')} A referral was not counted — the user left the channel "
                "before the 24h confirmation.")
    else:
        text = (f"{pe('cross', '❌')} A referral was not counted — the user was not in the "
                "channel at the 24h check.")
    await _dm(context.bot, referral["inviter_id"], text)


async def on_referral_confirmed(context, referral, invitee_user):
    """All side effects of a referral confirmation, fired only by the call
    that won the pending->confirmed transition (exactly-once): inviter DM,
    public feed post, owner alert."""
    reward = int(referral["amount_cents"])
    stats = store.referral_stats(referral["inviter_id"])
    await _dm(context.bot, referral["inviter_id"],
              f"{pe('check', '✅')} <b>Referral confirmed: "
              f"+{fmt_usd(reward)}</b>\n\n"
              f"{pe('users', '👥')} Confirmed referrals: {stats['confirmed']}\n"
              f"{pe('money_bag', '💰')} Total earned: "
              f"{fmt_usd(stats['earned_cents'])}")
    await post_feed_referral(context, referral)
    await alert_referral_confirmed(context, referral, invitee_user)


async def referral_sweeper(context: ContextTypes.DEFAULT_TYPE):
    """Every 10 min: settle pending referrals older than 24h. With a
    force channel, membership is live-checked; an API error skips the
    referral (never cancels on a guess). Without a channel, confirm."""
    channel = force_channel()
    cutoff = int(time.time()) - REFERRAL_WINDOW_SECONDS
    for referral in store.pending_referrals_older_than(cutoff):
        # Per-item isolation (audit L1): one bad referral must never
        # block the rest of the queue.
        try:
            invitee_id = referral["invitee_id"]
            if channel:
                member = await is_channel_member(context.bot,
                                                 force_channel_ref(),
                                                 invitee_id)
                if member is None:
                    continue
                if not member:
                    cancelled = store.cancel_referral(invitee_id)
                    if cancelled:
                        await notify_referral_cancelled(context, cancelled,
                                                         "expired")
                    continue
            confirmed = store.confirm_referral(invitee_id,
                                               referral_reward_cents())
            if confirmed:
                await on_referral_confirmed(context, confirmed,
                                             store.get_user(invitee_id))
        except Exception:
            log.warning("referral sweeper: item %s failed",
                        referral.get("id"), exc_info=True)


async def on_chat_member(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Force-channel watcher (wallet-style, Phase 0.10): a JOIN
    records the user's gate pass; a LEAVE/KICK marks them gate-dirty
    (their NEXT interaction anywhere re-runs the gate — see
    gate_guard) and cancels a pending referral (inviter notified,
    exactly once)."""
    cm = update.chat_member
    if not cm or not force_channel():
        return
    channel = force_channel()
    chat = cm.chat
    known_ids = {channel, force_channel_ref(),
                 (store.get_setting("force_channel_id") or "").strip()}
    if not (str(chat.id) in known_ids or
            (channel.startswith("@") and chat.username and
             channel[1:].lower() == chat.username.lower())):
        return
    target = cm.new_chat_member.user
    status = cm.new_chat_member.status
    # 'restricted' is deliberately NOT a pass here: is_channel_member
    # (the live check the reconciler trusts) fails restricted users,
    # so recording a pass for one made gate_reconcile mark them dirty
    # and cancel their pending referral within 15 min even though
    # they never left (post-ship verification 2026-11-28).
    if status in ("member", "administrator", "creator"):
        store.kv_set(f"gate_pass:{target.id}", str(int(time.time())))
        store.kv_set(f"gate_dirty:{target.id}", "")
    elif status in ("left", "banned"):
        store.kv_set(f"gate_dirty:{target.id}", "1")
        cancelled = store.cancel_referral(target.id)
        if cancelled:
            await notify_referral_cancelled(context, cancelled, "left")


_last_gate_card = {}


async def gate_guard(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Dispatcher-level gate enforcement (Phase 0.10): a user marked
    gate-dirty by the leave watcher re-runs the gate on their NEXT
    interaction ANYWHERE (message or callback), not only /start.
    Live membership is re-checked: a rejoin clears the mark silently;
    a still-out user gets the gate card and the update stops.
    Admins exempt; no channel = no gate."""
    user = update.effective_user
    if user is None or is_admin(user.id):
        return
    if not (update.message or update.callback_query):
        return
    if not force_channel():
        return
    if not store.kv_get(f"gate_dirty:{user.id}"):
        return
    ref = await _force_ref_live(context.bot)
    member = await is_channel_member(context.bot, ref, user.id)
    if member is True:
        store.kv_set(f"gate_pass:{user.id}", str(int(time.time())))
        store.kv_set(f"gate_dirty:{user.id}", "")
        return
    now = time.time()
    if now - _last_gate_card.get(user.id, 0) >= 20:
        _last_gate_card[user.id] = now
        note = None
        if member is None:
            note = (f"{pe('warning', '⚠️')} We couldn't check your "
                    f"membership just now — if you've already joined, "
                    f"tap <b>I joined — Check</b>.")
        text, markup = force_gate_parts(note)
        try:
            if update.callback_query:
                await update.callback_query.answer()
            await update.effective_chat.send_message(
                text, reply_markup=markup, parse_mode=ParseMode.HTML)
        except Exception:
            pass
    raise ApplicationHandlerStop


async def gate_reconcile(context: ContextTypes.DEFAULT_TYPE):
    """Every 15 min (Phase 0.10): re-check every gate-passed user's
    membership — a SILENT leaver (no chat_member event caught) is
    marked gate-dirty and their pending referral is cancelled, the
    wallet's reconciliation pattern. API errors skip (never guess)."""
    if not force_channel():
        return
    ref = await _force_ref_live(context.bot)
    keys = store.kv_keys("gate_pass:")[:200]
    for key in keys:
        try:
            uid = int(key.split(":", 1)[1])
        except (IndexError, ValueError):
            continue
        if is_admin(uid):
            continue
        member = await is_channel_member(context.bot, ref, uid)
        if member is not False:
            continue
        store.kv_set(f"gate_dirty:{uid}", "1")
        cancelled = store.cancel_referral(uid)
        if cancelled:
            await notify_referral_cancelled(context, cancelled, "left")


# --------------------------------------------------------------------------
# public activity feed (channel posts, post-commit, deduped)
# --------------------------------------------------------------------------
def mask_id(uid):
    """123456789 -> '123***89'."""
    s = str(uid)
    if len(s) <= 5:
        return "***"
    return f"{s[:3]}***{s[-2:]}"


def mask_identity(user):
    """THE public-surface identity mask (owner 2026-11-28: «بكل محل
    ممنوع يبين» + «واسم كمان مخبى» — the NAME is masked too). Accepts
    a users row, a bare user id, or None. Shape, segments joined by
    ' · ': {first}***{last} of the name (names shorter than 2 chars
    pass through; an empty name omits the segment) ·
    @***{last username char} (omitted without a username) ·
    (ID: {first3}***{last3}) — short ids degrade sanely so no full id
    ever shows. Used by EVERY public feed surface; admin alerts/cards
    keep full identity and never call this."""
    if user is None:
        row = {}
    elif isinstance(user, int):
        row = store.get_user(user) or {"id": user}
    else:
        row = user
    segments = []
    name = str(row.get("name") or "").strip()
    if name:
        segments.append(name if len(name) < 2
                        else f"{name[0]}***{name[-1]}")
    username = str(row.get("username") or "").strip().lstrip("@")
    if username:
        segments.append(f"@***{username[-1]}")
    uid = str(row.get("id") or "")
    if len(uid) >= 7:
        masked_id = f"{uid[:3]}***{uid[-3:]}"
    elif len(uid) == 6:
        masked_id = f"{uid[:2]}***{uid[-2:]}"
    else:
        masked_id = "***"
    segments.append(f"(ID: {masked_id})")
    return " · ".join(segments)


def mask_identity_rich(user):
    """The rich form of mask_identity: the whole masked identity in
    ONE <tg-spoiler>. The plain twin uses the bare masked form."""
    return f"<tg-spoiler>{html.escape(mask_identity(user))}</tg-spoiler>"


def feed_enabled(kind):
    channel = (store.get_setting("activity_channel") or "").strip()
    if not channel:
        return False
    return store.get_setting(f"feed_{kind}", "1") != "0"


def feed_topup_parts(user_id, amount_cents, method_label, coin_id=None,
                     track_id=None):
    """Public deposit card (wave 2.2 redesign): identity via the ONE
    shared mask_identity helper (rich form spoiler-wrapped), the
    Method value bold, the Amount stays spoiler-hidden. When the
    settle carried a payment track ID (on-chain txid, or the
    Binance Pay order ID) it rides as the LAST line, its value
    spoiler-hidden over <code> (owner 2026-11-28: never shown in
    full on the public card — hidden until tapped, the complete
    value underneath); credits without one (admin credit, gift,
    Stars) omit the line entirely."""
    coin_mark = (f"{pe(coin_slot(coin_id), '🪙')} "
                 if coin_id else "")

    def build(rich_mode):
        ident = (mask_identity_rich(user_id) if rich_mode
                 else html.escape(mask_identity(user_id)))
        lines = [
            f"{pe('profile', '👤')} User: {ident}",
            f"{pe('spent', '💵')} Amount: "
            f"<tg-spoiler>{fmt_usd(amount_cents)}</tg-spoiler>",
            f"{pe('amount', '💳')} Method: {coin_mark}"
            f"<b>{html.escape(method_label)}</b>",
        ]
        if track_id:
            lines.append(
                f"{pe('link', '🔗')} Track ID: "
                f"<tg-spoiler><code>{html.escape(str(track_id))}"
                f"</code></tg-spoiler>")
        return lines

    header = f"{pe('money_bag', '💰')} <b>New Credits Added!</b>"
    return (header + "<br><br>" + quote_lines(build(True), True),
            header + "\n\n" + quote_lines(build(False), False))


def feed_topup_card(user_id, amount_cents, method_label, coin_id=None,
                    track_id=None):
    return feed_topup_parts(user_id, amount_cents, method_label,
                            coin_id, track_id=track_id)[0]


def feed_purchase_parts(p, order, qty):
    """Public purchase card (wave 2.2 redesign): Order No. = the
    order's ref_code in <code> (numeric fallback), Service/Plan/QTY/
    Total values bold, identity via mask_identity, feed-scoped icons
    (feed_fire title / feed_receipt order / feed_box qty)."""
    ref = order.get("ref_code") or f"#{order['id']}"

    def build(rich_mode):
        ident = (mask_identity_rich(order["user_id"]) if rich_mode
                 else html.escape(mask_identity(order["user_id"])))
        return [
            f"{pe('shop', '🛍')} Service: <b>{pname_html(p)}</b>",
            f"{pe('profile', '👤')} By: {ident}",
            f"{pe('shop', '🛍')} Plan: <b>{pname_html(p)}</b>",
            f"{pe('feed_receipt', '🧾')} Order No.: "
            f"<code>{html.escape(str(ref))}</code>",
            f"{pe('feed_box', '📦')} QTY: <b>{qty}</b>",
            f"{pe('stats', '📈')} Total purchases: "
            f"<b>{store.completed_orders_count()}</b>",
        ]

    header = f"{pe('feed_fire', '🔥')} <b>New Purchase!</b>"
    return (header + "<br><br>" + quote_lines(build(True), True),
            header + "\n\n" + quote_lines(build(False), False))


def feed_purchase_card(p, order, qty):
    return feed_purchase_parts(p, order, qty)[0]


def feed_referral_parts(referral):
    """Public referral card (wave 2.2 redesign): the Referrer is the
    masked identity (the _display name is GONE from public surfaces),
    the title icon is feed_gift, numeric values bold."""
    inviter = store.get_user(referral["inviter_id"]) or {}
    stats = store.referral_stats(referral["inviter_id"])
    earned = stats["earned_cents"]

    def build(rich_mode):
        ident = (mask_identity_rich(inviter) if rich_mode
                 else html.escape(mask_identity(inviter)))
        lines = [f"{pe('profile', '👤')} Referrer: {ident}",
                 f"{pe('link', '🔗')} Active Referrals: "
                 f"<b>{stats['confirmed']}</b>",
                 f"{pe('money_bag', '💰')} Total earned from invites: "
                 f"<b>{fmt_usd(earned)}</b>"]
        reward = referral_reward_cents()
        if reward > 0:
            next_dollar = (earned // 100 + 1) * 100
            remaining = next_dollar - earned
            k = -(-remaining // reward)  # ceil
            lines.append(f"{pe('hourglass', '⌛')} <b>{k}</b> more to "
                         f"earn <b>${next_dollar // 100}</b>")
        return lines

    header = f"{pe('feed_gift', '🎁')} <b>Active Referral!</b>"
    return (header + "<br><br>" + quote_lines(build(True), True),
            header + "\n\n" + quote_lines(build(False), False))


def feed_referral_card(referral):
    return feed_referral_parts(referral)[0]


async def _alert_feed_broken(context, kind, error):
    """DM every admin ONCE per failure kind (kv-deduped; the flag
    clears on the next successful post, so a NEW breakage re-alerts)
    that an activity-feed post failed, with the REAL Telegram error —
    never a silent warning again (Phase 0.6-C: the feed died on a raw
    t.me URL stored as the channel and nobody was told)."""
    key = f"feed_broken:{kind}"
    if store.kv_get(key):
        return
    text = (f"{pe('warning', '⚠️')} <b>Activity feed is broken</b>\n\n"
            f"Kind: {html.escape(kind)}\n"
            f"Error: {html.escape(str(error))}\n\n"
            f"Check Settings → Channels — the bot must be able to post "
            f"in the activity channel.")
    # The flag records DELIVERY, not the attempt (VERIFY_WAVE21
    # W21-L2, mirroring alert_admins' claim-after-send): it is set
    # only after at least one admin DM actually lands. Setting it
    # before the loop poisoned the spell whenever the alert itself
    # was undeliverable (owner blocked the bot) — the flag claimed
    # the spell was reported and no later breakage ever alerted.
    delivered = False
    for admin_id in all_admin_ids():
        try:
            await rich.send_rich(context.bot, admin_id, text, text)
            delivered = True
        except Exception:
            pass
    if delivered:
        store.kv_set(key, "1")


def _sent_message_id(sent):
    """message_id from a rich-API result dict or a PTB Message."""
    if sent is None:
        return None
    if isinstance(sent, dict):
        mid = sent.get("message_id")
        return int(mid) if mid is not None else None
    mid = getattr(sent, "message_id", None)
    return int(mid) if mid is not None else None


async def _post_feed_via_stage(context, target_ref, text, plain,
                               markup, media=None):
    """The FORWARD route (owner 2026-11-28; design correction
    2026-11-28 10:20 IST, live-proven with THIS bot): Telegram
    strips custom_emoji entities from BOT-POSTED channel posts — a
    stage CHANNEL stored 0 entities, rich or classic — while a
    post sent to a USER chat keeps them (owner DM stored 1) and a
    FORWARD of it into the channel keeps them too (read-back 1).
    So the stage is the OWNER's DM: send the rich post WITH its
    final reply_markup (buttons survive forwards — verified live),
    forwardMessage(owner DM -> activity channel), then delete the
    DM copy. The forwarded post's origin shows the bot, as the
    owner expects. editMessageReplyMarkup on a forwarded channel
    post always fails ("message can't be edited"), so there is
    deliberately NO markup re-apply step.

    media: optional InputRichMessageMedia bindings (Bot API 10.2)
    carried by the staged rich send — a forward carries the WHOLE
    message, so a bound photo and the full rich formatting (tables,
    <details>, tg-emoji) land in the channel exactly as staged
    (section M). Returns the forwarded message (feed callers
    ignore it; the product channel post builds its link from it)."""
    stage_ref = feed_stage_dm_ref()
    sent = await rich.send_rich(context.bot, stage_ref, text, plain,
                                markup,
                                **({"media": media} if media else {}))
    mid = _sent_message_id(sent)
    if mid is None:
        raise RuntimeError("owner-DM stage send returned no message_id")
    fwd = None
    try:
        fwd = await context.bot.forward_message(
            chat_id=target_ref, from_chat_id=stage_ref,
            message_id=mid)
    finally:
        # The stage copy is deleted on EVERY path once the stage
        # send succeeded (VERIFY_WAVE21 W21-L1): a failed FORWARD
        # used to strand the rich card in the owner's DM forever —
        # the exception still propagates to the direct fallback,
        # but the DM is never left holding the stray copy.
        try:
            await context.bot.delete_message(chat_id=stage_ref,
                                             message_id=mid)
        except Exception:
            # The stray copy sits in the owner's own DM — log only,
            # no owner note (design correction 2026-11-28).
            log.warning("feed DM stage copy delete failed",
                        exc_info=True)
    return fwd


def _channel_message_link(channel_ref, fwd):
    """Build the t.me link for a message forwarded INTO a channel:
    an @username target links by name; a numeric supergroup id
    links via the /c/ form (from the forwarded message's own chat
    when the target ref is a raw id). None when no public link can
    be built — the post still landed."""
    mid = _sent_message_id(fwd)
    if mid is None:
        return getattr(fwd, "link", None) or None
    if isinstance(channel_ref, str) and channel_ref.startswith("@"):
        return f"https://t.me/{channel_ref[1:]}/{mid}"
    chat = getattr(fwd, "chat", None)
    username = getattr(chat, "username", None)
    if username:
        return f"https://t.me/{username}/{mid}"
    chat_id = getattr(chat, "id", None)
    if chat_id is not None and str(chat_id).startswith("-100"):
        return f"https://t.me/c/{str(chat_id)[4:]}/{mid}"
    return getattr(fwd, "link", None) or None


async def _post_channel_rich(context, target_ref, rich_html, plain,
                             markup, media=None):
    """Premium-safe rich post to a CHANNEL (section M; owner law
    2026-11-28: a channel post must carry exactly what the owner
    set — premium emojis AND the full rich formatting). A direct
    bot->channel send loses the custom_emoji entities at rest, so
    the post rides the stage->forward route (see
    _post_feed_via_stage); the forward carries the staged message
    WHOLE — body, media binding, buttons. On ANY failure of that
    route, fall back to a direct rich post and log it: a plain
    post beats no post. Returns the forwarded message on the
    primary route, the direct send result on the fallback."""
    try:
        return await _post_feed_via_stage(context, target_ref,
                                          rich_html, plain, markup,
                                          media=media)
    except Exception:
        log.warning("channel stage-forward failed for %s — direct "
                    "rich fallback", target_ref, exc_info=True)
        return await rich.send_rich(context.bot, target_ref,
                                    rich_html, plain, markup,
                                    **({"media": media} if media
                                       else {}))


async def post_feed_event(context, kind, ref_id, text, markup=None,
                          plain=None):
    """Post one feed card AFTER the money transaction committed. A
    posting failure is logged WITH the Telegram error and reported to
    the owner (once per breakage spell, see _alert_feed_broken); it
    never blocks or rolls back the operation.

    Exactly-once is CLAIM-FIRST (wave 2.1 M2): the posted_events
    claim is taken atomically BEFORE posting — only the claim winner
    posts, so two concurrent fires of the same event (the 45 s
    top-up watcher settle + an admin manual confirm) cannot both
    pass a peek and double-post. On failure the winner RELEASES the
    claim, so a later retry can still deliver the post.

    Routing: whenever an activity channel is configured the post
    goes via the FORWARD route staged in the owner's DM (premium
    emojis survive; see _post_feed_via_stage); any failure in that
    route falls back to the direct rich post so the post is never
    lost, and the owner is alerted once per breakage spell. A
    successful post on EITHER route clears the feed_broken flag
    (wave 2.1 L2), so the NEXT breakage alerts again."""
    if not feed_enabled(kind):
        return False
    if not store.claim_event(kind, ref_id):
        return False
    channel = activity_channel_ref()
    try:
        await _post_feed_via_stage(context, channel, text,
                                   plain or text, markup)
    except Exception as exc:
        log.warning("feed post failed (kind=%s ref=%s): %s",
                    kind, ref_id, exc, exc_info=True)
        await _alert_feed_broken(context, kind, exc)
        # Forward route failed — direct fallback, never lose the post.
        try:
            await rich.send_rich(context.bot, channel, text,
                                 plain or text, markup)
        except Exception as exc2:
            log.warning("feed direct fallback failed (kind=%s ref=%s):"
                        " %s", kind, ref_id, exc2, exc_info=True)
            await _alert_feed_broken(context, kind, exc2)
            # Section I: BOTH routes failed — the post is parked in
            # the durable outbox BEFORE the claim is released, and
            # the drainer retries it (claim-first) until it lands.
            # The audit's lost-post hole (claim released, post gone
            # forever) is closed: failure now means "queued", never
            # "dropped".
            try:
                store.outbox_add(
                    kind, ref_id,
                    json.dumps({
                        "text": text,
                        "plain": plain or text,
                        "markup": markup.to_dict() if markup else None,
                    }),
                    f"{kind}:{ref_id}")
            except Exception:
                log.warning("feed outbox enqueue failed (kind=%s "
                            "ref=%s)", kind, ref_id, exc_info=True)
            store.release_event(kind, ref_id)
            return False
    if store.kv_get(f"feed_broken:{kind}"):
        store.kv_set(f"feed_broken:{kind}", "")
    return True


async def _drain_feed_outbox(context):
    """Feed outbox drainer (section I): retry parked feed posts at a
    paced ~25/s until they land. Delivery is CLAIM-FIRST, exactly
    like the live path: the drainer takes the posted_events claim
    before posting and releases it on failure, so a drainer retry
    and a live re-fire of the same event can never double-post. A
    row whose claim is already held is either DELIVERED (old claim:
    the live path posted it after all — the row is dropped) or
    IN-FLIGHT (fresh claim: a live attempt is posting right now —
    the row waits for the next drain). Exhausted rows are marked
    dead, never silently deleted."""
    now = int(time.time())
    try:
        rows = store.outbox_due(now, config.OUTBOX_BATCH)
    except Exception:
        log.warning("feed outbox read failed", exc_info=True)
        return
    for row in rows:
        kind, ref_id = row["kind"], row["ref_id"]
        if not feed_enabled(kind):
            store.outbox_mark_sent(row["id"])  # kind switched off
            continue
        if not store.claim_event(kind, ref_id):
            info = store.event_claim_info(kind, ref_id)
            if info and now - int(info.get("ts") or now) > 600:
                store.outbox_mark_sent(row["id"])  # delivered already
            else:
                store.outbox_mark_retry(row["id"], row["attempts"],
                                        now + 30)
            continue
        try:
            payload = json.loads(row["payload"] or "{}")
        except Exception:
            payload = {}
        text = payload.get("text") or ""
        plain = payload.get("plain") or text
        markup = None
        if payload.get("markup"):
            try:
                markup = InlineKeyboardMarkup.de_json(
                    payload["markup"], context.bot)
            except Exception:
                markup = None
        channel = activity_channel_ref()
        delivered = False
        try:
            await _post_feed_via_stage(context, channel, text, plain,
                                       markup)
            delivered = True
        except Exception:
            try:
                await rich.send_rich(context.bot, channel, text,
                                     plain, markup)
                delivered = True
            except Exception:
                delivered = False
        if delivered:
            store.outbox_mark_sent(row["id"])
            if store.kv_get(f"feed_broken:{kind}"):
                store.kv_set(f"feed_broken:{kind}", "")
        else:
            store.release_event(kind, ref_id)
            attempts = int(row["attempts"]) + 1
            dead = attempts >= config.OUTBOX_MAX_ATTEMPTS
            backoff = min(30 * (2 ** min(attempts, 5)), 900)
            store.outbox_mark_retry(row["id"], attempts,
                                    now + backoff, dead=dead)
            if dead:
                log.warning("feed outbox row dead (kind=%s ref=%s) "
                            "after %d attempts", kind, ref_id, attempts)
        await asyncio.sleep(0.04)  # ~25 posts/s pacing


async def post_feed_topup(context, user_id, amount_cents, method_label,
                          ref_id, coin_id=None, track_id=None):
    rich_text, plain_text = feed_topup_parts(
        user_id, amount_cents, method_label, coin_id,
        track_id=track_id)
    return await post_feed_event(context, "credits", ref_id, rich_text,
                                 plain=plain_text)


async def post_feed_purchase(context, p, order, qty):
    rich_text, plain_text = feed_purchase_parts(p, order, qty)
    markup = kb([[ibtn("🛒 Buy", url=product_deep_link(p), slot="products",
                       style="primary")]])
    return await post_feed_event(context, "purchases", str(order["id"]),
                                 rich_text, markup, plain=plain_text)


async def post_feed_referral(context, referral):
    rich_text, plain_text = feed_referral_parts(referral)
    return await post_feed_event(context, "referrals",
                                 str(referral["id"]), rich_text,
                                 plain=plain_text)


# --------------------------------------------------------------------------
# owner alerts (rich DMs to all admins, full details, deduped, toggleable)
# --------------------------------------------------------------------------
def alert_enabled(kind):
    return store.get_setting(f"alert_{kind}", "1") != "0"


async def alert_admins(context, kind, ref_id, text, markup=None, exclude=None,
                       dedupe=True, plain=None):
    """DM every admin (except `exclude`) one rich alert card. Toggleable
    per kind in Settings -> Alerts; deduped via posted_events under the
    'alert:' namespace unless the caller drives its own edge detector
    (stock crossings). Failures never block the operation. `text` is
    the RICH payload; `plain` its line-identical plain twin (built via
    card_from_lines) — without it the rich payload doubles as plain."""
    if not alert_enabled(kind):
        return False
    # Claim AFTER a successful send (audit M1): the old claim-first
    # order burned the event forever when the send itself failed.
    if dedupe and store.event_claimed(f"alert:{kind}", ref_id):
        return False
    sent = False
    for admin_id in all_admin_ids():
        if exclude is not None and admin_id == exclude:
            continue
        try:
            await rich.send_rich(context.bot, admin_id, text,
                                 plain or text, markup)
            sent = True
        except Exception:
            log.warning("owner alert failed (kind=%s)", kind)
    if sent and dedupe:
        store.claim_event(f"alert:{kind}", ref_id)
    return sent


def _user_line(user):
    if not user:
        return "—"
    name = html.escape(user.get("name") or "—")
    uname = f"@{html.escape(user['username'])}" if user.get("username") else "—"
    return f"{name} ({uname}) · <code>{user.get('id')}</code>"


async def alert_sale(context, p, order, qty):
    buyer = store.get_user(order["user_id"]) or {}
    stock = store.pool_stock(p)
    stock_txt = "∞" if stock is None else str(stock)
    lines = [
        f"{pe('profile', '👤')} Buyer: {_user_line(buyer)}",
        f"{pe('shop', '🛍')} Product: {pname_html(p)}",
        f"{pe('custom', '🔢')} QTY: {qty}",
        f"{pe('spent', '💵')} Unit price: "
        f"{fmt_usd(Store.unit_price_for(p, qty))}",
        f"{pe('money_bag', '💰')} Total: {fmt_usd(order['total_cents'])}",
        f"{pe('wallet', '👛')} Buyer balance after: "
        f"{fmt_usd(store.get_balance(order['user_id']))}",
        f"{pe('stock', '📦')} Stock remaining: {stock_txt}",
        f"{pe('ticket', '🎟')} Order code: {order_ref(order)}",
    ]
    rich_text, plain_text = card_from_lines(
        f"{pe('shop', '🛍')} <b>New Sale</b>", lines)
    markup = kb([[ibtn("🧾 View order", f"adm:order:{order['id']}", slot="orders"),
                  ibtn("👤 Open user", f"adm:user:{order['user_id']}",
                       slot="profile")]])
    await alert_admins(context, "purchases", str(order["id"]), rich_text,
                       markup, plain=plain_text)


async def alert_manual_pending(context, p, order, qty):
    buyer = store.get_user(order["user_id"]) or {}
    lines = [
        f"{pe('profile', '👤')} Buyer: {_user_line(buyer)}",
        f"{pe('shop', '🛍')} Product: {pname_html(p)}",
        f"{pe('custom', '🔢')} QTY: {qty}",
        f"{pe('ticket', '🎟')} Order code: {order_ref(order)}",
    ]
    # Plan buy (owner 2026-11-29): a plan order names its plan, so
    # the owner fulfils the right duration without opening the order.
    _plan = store.get_plan(order.get("plan_id"))
    if _plan:
        lines.insert(2, f"{pe('shop', '🛍')} Plan: "
                        f"<b>{html.escape(_plan['name'])}</b>")
    # Warranty (owner 2026-11-29): the effective warranty (the
    # plan's own, else the product's) rides the alert when set, so
    # the owner sees the promise attached to this order.
    wline = warranty_line(p, _plan, rich_mode=True)
    if wline:
        lines.append(wline)
    # Checkout input (owner 2026-11-29): the value the buyer sent at
    # checkout rides the pending alert in <code> (tap-to-copy) so the
    # owner fulfils against it without opening the order first.
    if (order.get("buyer_input") or "").strip():
        lines.append(
            f"{pe('pencil', '📝')} Buyer input: "
            f"<code>{html.escape(order['buyer_input'])}</code>")
    # Pre-order (owner 2026-11-29): same fulfilment queue, same
    # buttons — its own title + the ETA line when the admin set one,
    # so the owner sees at a glance which pending orders are
    # pre-orders and when they're due.
    if delivery_type_of(p) == "preorder":
        title = (f"{pe('orders', '🧾')} "
                 f"<b>Pre-order pending delivery</b>")
        if eta_text_of(p):
            lines.append(f"{pe('hourglass', '⏳')} ETA: "
                         f"{eta_rendered(p, True)}")
    else:
        title = (f"{pe('orders', '🧾')} "
                 f"<b>Manual order pending delivery</b>")
    rich_text, plain_text = card_from_lines(title, lines)
    # Fulfilment loop (owner 2026-11-28): the alert itself carries the
    # actions — Deliver starts the media-capable compose (the content
    # is forwarded to the buyer verbatim), Mark delivered closes the
    # order without bot delivery. Both are exactly-once: the handlers
    # re-check the order is still pending and a stale tap only answers
    # with an alert.
    markup = kb([
        [ibtn("📤 Deliver", f"adm:mdeliver:{order['id']}", slot="box",
              style="primary"),
         ibtn("✅ Mark delivered", f"adm:mdone:{order['id']}",
              slot="check", style="success")],
        [ibtn("🧾 Open order", f"adm:order:{order['id']}",
              slot="orders")]])
    await alert_admins(context, "purchases", f"pending:{order['id']}",
                       rich_text, markup, plain=plain_text)


async def _send_buyer_manual_note(context, order, p, key):
    """Short buyer DM for a manual-fulfilment event (content delivered
    through the bot / order marked delivered): rich note + the rate
    button, in the buyer's language. Failures are swallowed — the
    fulfilment itself has already happened by the time this runs."""
    buyer_id = order["user_id"]
    ulang = lang_of(buyer_id)
    ref = order_ref(order)
    rich_text = t(ulang, key, ref=ref,
                  name=pname_html(p) if p else "")
    plain_text = t(ulang, key, ref=ref,
                   name=pname_plain(p) if p else "")
    try:
        await rich.send_rich(context.bot, buyer_id, rich_text,
                             plain_text, rate_markup(order["id"]))
    except Exception:
        log.warning("manual fulfilment note failed for order %s",
                    order["id"])


async def _mdeliver_capture(update, context):
    """Manual-delivery compose capture (owner 2026-11-28): the admin's
    next message in state adm_deliver2 — ANY type (text / photo / file /
    video / sticker / …) — is the delivery content. It is forwarded to
    the buyer VERBATIM via copyMessage (premium entities and media
    survive, the thread machinery's pattern), the order then flips to
    delivered exactly once, and the buyer gets a short delivered note
    with the rate button.

    Order of operations: content FIRST, claim SECOND — if the send
    fails (buyer blocked the bot) the order stays pending and the
    admin is told, so a delivery can never be marked sent when nothing
    arrived. The claim is fulfill_order's guarded UPDATE: a second
    admin completing the same order meanwhile wins it, and this
    capture then reports the duplicate instead of double-marking."""
    user_id = update.effective_user.id
    lang = lang_of(user_id)
    state, data = store.get_state(user_id)
    if not is_admin(user_id):
        store.clear_state(user_id)
        return
    oid = int((data or {}).get("oid") or 0)
    order = store.get_order(oid) if oid else None
    if not order or order["status"] != "pending":
        store.clear_state(user_id)
        await show(update, "Order is no longer pending."
                   if lang == "en" else "الطلب لم يعد قيد الانتظار.")
        await show_admin_panel(update, lang)
        return
    desc = capture_broadcast_content(update.message)
    if desc is None:
        await show(update, "That message type can't be delivered — "
                           "send text, a photo or a file."
                   if lang == "en" else
                   "لا يمكن تسليم هذا النوع — أرسل نصاً أو صورة أو ملفاً.")
        return  # state kept: the admin can simply send something else
    store.clear_state(user_id)
    buyer_id = order["user_id"]
    try:
        if desc.get("from_chat_id") is not None and desc.get("message_id"):
            await context.bot.copy_message(
                chat_id=buyer_id, from_chat_id=desc["from_chat_id"],
                message_id=desc["message_id"])
        else:
            await _thread_resend(context.bot, buyer_id, desc)
    except Forbidden:
        await show(update,
                   ("❌ Couldn't deliver — the buyer blocked the bot "
                    "(or never started it). The order is still pending."
                    if lang == "en" else
                    "❌ تعذّر التسليم — المشتري حظر البوت (أو لم يبدأه "
                    "أبدًا). الطلب ما زال قيد الانتظار."),
                   kb([[btn(t(lang, "btn_back"), f"adm:order:{oid}")]]))
        return
    except Exception:
        log.warning("manual delivery send failed for order %s", oid)
        await show(update,
                   ("❌ Delivery failed — the order is still pending. "
                    "Try again." if lang == "en" else
                    "❌ فشل التسليم — الطلب ما زال قيد الانتظار. "
                    "حاول مجدداً."),
                   kb([[btn(t(lang, "btn_back"), f"adm:order:{oid}")]]))
        return
    # The order record keeps the text / caption as its delivery_text
    # (what the details card + .txt export show); pure media without a
    # caption records "" — the content itself lives in the buyer's chat.
    record = desc["text"] if desc["kind"] == "text" \
        else (desc.get("caption") or "")
    ok = store.fulfill_order(oid, record)
    if not ok:
        await show(update,
                   ("⚠️ Content sent, but another admin already "
                    "completed this order — it was not marked twice."
                    if lang == "en" else
                    "⚠️ أُرسل المحتوى، لكن مسؤولاً آخر أكمل هذا الطلب "
                    "بالفعل — لم يُعلَّم مرتين."))
        await show_admin_panel(update, lang)
        return
    order = store.get_order(oid)
    p = store.get_product(order["product_id"]) if order else None
    if order:
        await _send_buyer_manual_note(context, order, p,
                                      "manual_delivered_note")
    await show(update, f"✅ Order #{oid} delivered." if lang == "en"
               else f"✅ تم تسليم الطلب #{oid}.")
    await show_admin_panel(update, lang)
    if order and p:
        await post_feed_purchase(context, p, order, 1)


async def alert_referral_confirmed(context, referral, invitee_user):
    inviter = store.get_user(referral["inviter_id"]) or {}
    stats = store.referral_stats(referral["inviter_id"])
    lines = [
        f"{pe('profile', '👤')} Referrer: {_user_line(inviter)}",
        f"{pe('users', '👥')} Invitee: {_user_line(invitee_user or {})}",
        f"{pe('money_bag', '💰')} Reward: "
        f"+{fmt_usd(referral['amount_cents'])}",
        f"{pe('link', '🔗')} Confirmed referrals: {stats['confirmed']}",
        f"{pe('spent', '💵')} Total earned: "
        f"{fmt_usd(stats['earned_cents'])}",
    ]
    rich_text, plain_text = card_from_lines(
        f"{pe('invite', '🎁')} <b>Referral confirmed</b>", lines)
    await alert_admins(context, "referrals", str(referral["id"]),
                       rich_text, plain=plain_text)


async def alert_gift_sent(context, gift):
    """Owner alert for a balance gift (Phase 3; kind 'gifts')."""
    sender = store.get_user(gift["sender_id"]) or {}
    recip = store.get_user(gift["recipient_id"]) or {}
    lines = [
        f"{pe('profile', '👤')} From: {_user_line(sender)}",
        f"{pe('users', '👥')} To: {_user_line(recip)}",
        f"{pe('money_bag', '💰')} Amount: {fmt_usd(gift['cents'])}",
        f"{pe('wallet', '👛')} Sender balance after: "
        f"{fmt_usd(sender.get('balance_cents', 0))}",
    ]
    rich_text, plain_text = card_from_lines(
        f"{pe('gift', '🎁')} <b>Balance gift sent</b>", lines)
    await alert_admins(context, "gifts", str(gift["id"]), rich_text,
                       plain=plain_text)


async def alert_coupon_used(context, order, code, discount_cents):
    """Owner alert when a coupon is consumed by a purchase (kind
    'coupons', dedupe = the order id)."""
    buyer = store.get_user(order["user_id"]) or {}
    lines = [
        f"{pe('profile', '👤')} Buyer: {_user_line(buyer)}",
        f"{pe('redeem', '🎟')} Coupon: <code>{html.escape(code)}</code>",
        f"{pe('money_bag', '💰')} Discount: -{fmt_usd(discount_cents)}",
        f"{pe('orders', '🧾')} Order: #{order['id']}",
    ]
    rich_text, plain_text = card_from_lines(
        f"{pe('redeem', '🎟')} <b>Coupon used</b>", lines)
    await alert_admins(context, "coupons", str(order["id"]), rich_text,
                       plain=plain_text)


async def alert_admin_credit(context, actor_id, target, cents, new_bal,
                             ledger_id):
    """Admin credit adjustment alert (Phase 0.8 — the owner's live
    'credits/adj' event had NO owner alert). Fires for BOTH admin
    credit paths (quick adm_balance command + user-screen confirm),
    add AND deduct, exactly once per ledger row (the dedupe ref is
    the ledger id — the same id the feed uses as adj:<id>)."""
    verb = "added credit" if cents > 0 else "deducted credit"
    sign = "+" if cents > 0 else "−"
    lines = [
        f"{pe('settings', '🛠')} Admin: <code>{actor_id}</code>",
        f"{pe('profile', '👤')} User: "
        f"{_user_line(store.get_user(target) or {})}",
        f"{pe('spent', '💵')} Amount: {sign}{fmt_usd(abs(cents))}",
        f"{pe('wallet', '👛')} Balance after: {fmt_usd(new_bal)}",
    ]
    rich_text, plain_text = card_from_lines(
        f"{pe('money', '💰')} <b>Admin {verb}</b>", lines)
    await alert_admins(context, "credits", f"adj:{ledger_id}",
                       rich_text, plain=plain_text)


async def alert_new_user(context, user, inviter):
    user_dict = {"id": user.id,
                 "name": getattr(user, "full_name", "") or "",
                 "username": getattr(user, "username", "") or ""}
    lines = [f"{pe('profile', '👤')} User: {_user_line(user_dict)}"]
    if inviter:
        lines.append(f"{pe('invite', '🎁')} Via referral link of: "
                     f"{_user_line(inviter)}")
    rich_text, plain_text = card_from_lines(
        f"{pe('users', '👥')} <b>New user</b>", lines)
    await alert_admins(context, "newusers", str(user.id), rich_text,
                       plain=plain_text)


# Binance Pay top-ups ride the topup_requests table under this
# pseudo coin id (NOT a COIN_REGISTRY coin: no address, no chain —
# the routing key is the request's memo, matched against the note
# of an incoming Binance Pay transfer; amounts are USDT micro
# units, 6 dp, so the tolerance math is identical to on-chain).
BINANCE_COIN_ID = "BINANCE_PAY"
BINANCE_UNITS_DECIMALS = 6


# --------------------------------------------------------------------------
# coin registry + Add Funds card (owner's IMG_5463-5465 spec)
# --------------------------------------------------------------------------
# (coin_id, symbol, default network label). The network label is editable
# per coin in Admin -> Payment Addresses (setting net_<coin_id>); the
# address comes from PAY_ADDR_<coin_id> / the in-bot override. Only coins
# WITH an address appear as top-up buttons. These are the admin's SHARED
# addresses — crediting is proof + admin approval, stated on the card.
COIN_REGISTRY = [
    ("USDT_BEP20", "USDT", "BEP20"),
    ("USDT_TRC20", "USDT", "TRC20"),
    ("BNB", "BNB", "BEP20"),
    ("BTC", "BTC", "Bitcoin"),
    ("LTC", "LTC", "Litecoin"),
    ("SOL", "SOL", "Solana"),
    ("ETH", "ETH", "ERC20"),
    ("TRX", "TRX", "TRC20"),
    ("TON", "TON", "TON"),
    ("DOGE", "DOGE", "Dogecoin"),
    ("XRP", "XRP", "XRP Ledger"),
]
_REGISTRY_MAP = {cid: (sym, net) for cid, sym, net in COIN_REGISTRY}


def coin_info(coin_id):
    """(symbol, network label) — the admin-edited network label wins."""
    if coin_id == BINANCE_COIN_ID:
        return "USDT", "Binance Pay"
    symbol, default_net = _REGISTRY_MAP.get(coin_id, (coin_id, ""))
    network = (store.get_setting(f"net_{coin_id}") or "").strip() or default_net
    return symbol, network


def coin_label(coin_id):
    symbol, network = coin_info(coin_id)
    return f"{symbol} · {network}" if network else symbol


def is_evm_coin(coin_id):
    _symbol, network = coin_info(coin_id)
    return "BEP20" in network or "ERC20" in network


# --------------------------------------------------------------------------
# automatic top-up detection (owner order 2026-11-28 04:00 IST)
# --------------------------------------------------------------------------
# coin_id -> (crypt_verify section, base-unit decimals). Coins absent
# here (DOGE, XRP — not covered by the owner's verifier library) keep
# the manual proof flow.
COIN_AUTO = {
    "USDT_BEP20": ("usdtb", 6),
    "USDT_TRC20": ("usdt", 6),
    "BNB": ("bnb", 18),
    "BTC": ("btc", 8),
    "LTC": ("ltc", 8),
    "SOL": ("sol", 9),
    "ETH": ("eth", 18),
    "TRX": ("trx", 6),
    "TON": ("ton", 9),
}
# The wallet's OWN per-coin premium marks (owner order 2026-11-28 —
# Phase 0.5): every coin surface resolves through config.COIN_EMOJI,
# sourced from the Nexa Wallet bank. USDT's two networks share the
# wallet's single USDT mark, exactly as the wallet itself renders
# USDT·TRC20 / USDT·BEP20 / USDT·TON.
COIN_SLOTS = {
    "USDT_BEP20": "coin_usdt", "USDT_TRC20": "coin_usdt",
    "BNB": "coin_bnb", "BTC": "coin_btc", "LTC": "coin_ltc",
    "SOL": "coin_sol", "ETH": "coin_eth", "TRX": "coin_trx",
    "TON": "coin_ton", "DOGE": "coin_doge", "XRP": "coin_xrp",
    # Binance Pay feed/admin marks use the Nexa Big pack's Binance
    # diamond (config.BINANCE_EMOJI), not a wallet coin mark.
    "BINANCE_PAY": "bn_binance",
}
# QR centre logos: (brand colour, symbol glyph).
COIN_BRAND = {
    "USDT": ("#26A17B", "₮"), "BTC": ("#F7931A", "₿"),
    "LTC": ("#345D9D", "Ł"), "ETH": ("#627EEA", "Ξ"),
    "SOL": ("#9945FF", "◎"), "BNB": ("#F0B90B", "B"),
    "TRX": ("#FF0013", "T"), "DOGE": ("#C2A633", "Ð"),
    "XRP": ("#23292F", "X"), "TON": ("#0098EA", "TON"),
}
_COINGECKO_IDS = {"BTC": "bitcoin", "ETH": "ethereum", "BNB": "binancecoin",
                  "LTC": "litecoin", "SOL": "solana", "TRX": "tron",
                  "TON": "the-open-network"}
TOPUP_TTL_SECONDS = 1800  # 30-minute payment window


def coin_slot(coin_id):
    return COIN_SLOTS.get(coin_id, "topup")


# Coin references (Phase 0.7 surface 3): symbol, full name and network
# synonyms resolve to registry coins, case/space/punctuation-free.
_COIN_NAMES = {"BTC": ("bitcoin",), "LTC": ("litecoin",),
               "ETH": ("ethereum",), "BNB": ("binance", "binance coin"),
               "SOL": ("solana",), "TRX": ("tron",),
               "TON": ("toncoin", "the open network"),
               "DOGE": ("dogecoin",), "XRP": ("ripple",),
               "USDT": ("tether",)}
_COIN_NET_SYNONYMS = {"bep20": "BEP20", "bsc": "BEP20",
                      "binance smart chain": "BEP20",
                      "trc20": "TRC20", "tron": "TRC20",
                      "erc20": "ERC20", "ethereum": "ERC20"}


def _coin_key(text):
    s = str(text or "").lower()
    for ch in "·.-_/|":
        s = s.replace(ch, " ")
    return " ".join(s.split())


def resolve_coins(text):
    """All registry coin_ids a free-text coin reference can mean.
    'ltc' / 'Litecoin' -> ['LTC']; 'usdt' -> both USDT networks
    (genuinely ambiguous — callers offer a clarifying pick);
    'usdt bep20' / 'USDT·BEP20' / 'tether bep20' -> ['USDT_BEP20']."""
    key = _coin_key(text)
    if not key:
        return []
    out = []
    for coin_id, symbol, network in COIN_REGISTRY:
        sym = symbol.lower()
        names = (sym,) + _COIN_NAMES.get(symbol, ())
        net = network.lower()
        candidates = {sym, f"{sym} {net}", network.lower()
                      if symbol == network else None}
        for name in names:
            candidates.add(name)
            candidates.add(f"{name} {net}")
            for syn, canon in _COIN_NET_SYNONYMS.items():
                if canon == network:
                    candidates.add(f"{name} {syn}")
                    candidates.add(f"{sym} {syn}")
        candidates.discard(None)
        if key in candidates:
            out.append(coin_id)
    return out


def resolve_coin(text):
    """The ONE registry coin a reference means, or None when it is
    unknown or genuinely ambiguous (e.g. bare 'usdt')."""
    hits = resolve_coins(text)
    return hits[0] if len(hits) == 1 else None


def auto_topup_enabled():
    return store.get_setting("auto_topup", "1") != "0"


def coin_is_auto(coin_id):
    # Watcher-overlap decision (integration step D): the new
    # PaymentWatcher owns LTC / USDT-BEP20 / ETH / SOL. The old
    # crypt_verify auto-detection SKIPS those four coins, so one
    # payment can never produce two credit DMs. Double-credit is
    # impossible anyway (complete_auto_topup claims the txid exactly
    # once), but the DM must also be single.
    if wiring.is_watcher_coin(coin_id):
        return False
    return coin_id in COIN_AUTO and auto_topup_enabled()


def topup_min_cents():
    try:
        return parse_usd(store.get_setting("topup_min_usd") or "0.10")
    except Exception:
        return 10


def topup_max_cents():
    try:
        return parse_usd(store.get_setting("topup_max_usd") or "50.00")
    except Exception:
        return 5000


async def fetch_usd_price(symbol):
    """Keyless CoinGecko simple/price. USDT is 1:1 by definition.
    Returns a float USD price or None on any failure (the caller then
    falls back to the manual proof flow — never a fake quote)."""
    if symbol == "USDT":
        return 1.0
    gid = _COINGECKO_IDS.get(symbol)
    if not gid:
        return None
    try:
        import httpx
        async with httpx.AsyncClient(timeout=10) as client:
            r = await client.get(
                "https://api.coingecko.com/api/v3/simple/price",
                params={"ids": gid, "vs_currencies": "usd"})
            r.raise_for_status()
            return float(r.json()[gid]["usd"])
    except Exception:
        log.warning("price fetch failed for %s", symbol, exc_info=True)
        return None


def fmt_coin_amount(units, decimals):
    """Base units -> trimmed human coin amount ('10.0042', '0.001')."""
    units = int(units)
    if decimals == 0:
        return str(units)
    whole, frac = divmod(units, 10 ** decimals)
    if frac == 0:
        return str(whole)
    return f"{whole}.{frac:0{decimals}d}".rstrip("0")


def make_tailed_units(coin_id, base_units):
    """base + a small UNIQUE tail (the verifier matches by EXACT
    base-unit amount, so the tail is what disambiguates open requests
    sharing one address). Tail <= ~5% of the base, >= 1 unit, unique
    among OPEN requests for this coin+address."""
    used = store.used_coin_units(coin_id, pay_addresses().get(coin_id, ""))
    cap = max(1, min(999_999, int(base_units) // 20))
    for _ in range(60):
        tail = random.randint(1, cap)
        if base_units + tail not in used:
            return base_units + tail
    n = 1
    while base_units + n in used:
        n += 1
    return base_units + n


def qr_png_bytes(text):
    """A QR PNG of the address, generated locally (segno, pure python).
    Returns None when QR generation is unavailable — the card is then
    sent without the photo, never a crash."""
    try:
        import io

        import segno
        qr = segno.make(text, error="m")
        buf = io.BytesIO()
        qr.save(buf, kind="png", scale=6, border=2)
        return buf.getvalue()
    except Exception:
        log.warning("QR generation unavailable", exc_info=True)
        return None


# Candidate real TrueType fonts for the QR centre glyph, in order.
# The live defect (owner screenshot 2026-11-28): the LTC emblem came
# out as a tofu box — PIL's bundled default font has no Ł. A glyph is
# now drawn ONLY when a font verifiably covers it (mask comparison
# against the .notdef placeholder); otherwise the coin's ticker
# letters are drawn in the brand circle. A placeholder is never drawn.
_GLYPH_FONT_PATHS = (
    "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
    "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
    "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf",
    "/usr/share/fonts/truetype/liberation/LiberationSans-Regular.ttf",
    "/usr/share/fonts/truetype/noto/NotoSans-Bold.ttf",
    "/usr/share/fonts/truetype/noto/NotoSans-Regular.ttf",
)


def _font_covers(font, glyph):
    """True when `font` has a REAL glyph for the char: its ink mask
    differs from the .notdef placeholder mask and is non-empty."""
    try:
        from PIL import Image, ImageDraw

        def _mask(ch):
            im = Image.new("L", (80, 80), 0)
            d = ImageDraw.Draw(im)
            d.text((10, 10), ch, fill=255, font=font)
            return im.tobytes()

        glyph_mask = _mask(glyph)
        return any(glyph_mask) and glyph_mask != _mask("\uffff")
    except Exception:
        return False


def _emblem_font(glyph, px):
    """The first candidate font that verifiably covers `glyph`."""
    from PIL import ImageFont
    for path in _GLYPH_FONT_PATHS:
        try:
            font = ImageFont.truetype(path, px)
        except Exception:
            continue
        if _font_covers(font, glyph):
            return font
    return None


def draw_coin_emblem(img, coin_id):
    """Draw the coin's centre emblem onto a QR image (brand circle +
    white mark). Returns the path taken: 'glyph' (the coin's real
    symbol glyph, coverage-verified) or 'ticker' (the coin's ticker
    letters). NEVER returns a placeholder path — there is none."""
    from PIL import ImageDraw, ImageFont
    symbol, _net = coin_info(coin_id)
    colour, glyph = COIN_BRAND.get(symbol, ("#444444", "$"))
    w, h = img.size
    d = int(min(w, h) * 0.24)
    cx, cy = w // 2, h // 2
    draw = ImageDraw.Draw(img)
    draw.ellipse([cx - d // 2, cy - d // 2, cx + d // 2, cy + d // 2],
                 fill=colour)
    if len(glyph) == 1:
        font = _emblem_font(glyph, int(d * 0.52))
        if font is not None:
            draw.text((cx, cy), glyph, fill="white", font=font,
                      anchor="mm")
            return "glyph"
    try:
        font = ImageFont.load_default(size=int(d * 0.30))
    except Exception:
        font = ImageFont.load_default()
    draw.text((cx, cy), symbol, fill="white", font=font, anchor="mm")
    return "ticker"


def qr_logo_png_bytes(text, coin_id):
    """QR PNG with the coin's emblem drawn in the centre (brand circle
    + the coin's real glyph or its ticker letters — never a tofu
    placeholder). Degrades to the plain QR when PIL or the drawing
    fails — the card is never blocked by the emblem."""
    raw = qr_png_bytes(text)
    if raw is None:
        return None
    try:
        import io as _io

        from PIL import Image
        img = Image.open(_io.BytesIO(raw)).convert("RGB")
        draw_coin_emblem(img, coin_id)
        buf = _io.BytesIO()
        img.save(buf, format="PNG")
        return buf.getvalue()
    except Exception:
        log.warning("QR emblem draw failed", exc_info=True)
        return raw


def topup_card_parts(coin_id, amount_cents):
    """(rich caption, plain caption, markup) for the Add Funds card."""
    addr = pay_addresses().get(coin_id, "")
    symbol, network = coin_info(coin_id)
    amount_txt = f"${usd_amount(amount_cents)}" if amount_cents else "Any"
    header = (f"{pe(coin_slot(coin_id), '💳')} <b>{symbol} {network}"
              f" · ADD FUNDS</b>")
    instructions = (
        f"{no_refund_line()}\n"
        f"Send {amount_txt if amount_cents else 'any amount'} of {symbol} "
        f"on {network} to the address above.\n"
        f"<i>Only {network} — another network means the money can be "
        f"lost.</i>\n"
        f"After sending, tap I Paid and send your proof (screenshot or "
        f"tx hash). Your balance is credited after a quick review.")
    if coin_id not in COIN_AUTO:
        instructions += (
            "\nThis coin is reviewed manually — automatic detection "
            "is not available for it.")
    rich_caption = "\n".join([
        header, "",
        rich.table([
            ["Amount", amount_txt, "Net", network],
            ["Address", f"<code>{html.escape(addr)}</code>"],
        ]), "", instructions])
    plain_caption = "\n".join([
        header, "",
        f"Amount: {amount_txt} · Net: {network}",
        f"Address: <code>{html.escape(addr)}</code>",
        "", instructions])
    rows = []
    if is_evm_coin(coin_id):
        rows.append([ibtn("Trust Wallet",
                          url=f"https://link.trustwallet.com/send?address={addr}",
                          slot="wallet", style="primary")])
    copy_row = [ibtn("Copy Address", slot="link", style="primary",
                     copy_text=addr)]
    if amount_cents:
        copy_row.append(ibtn("Copy Amount", slot="amount", style="primary",
                             copy_text=usd_amount(amount_cents)))
    rows.append(copy_row)
    rows.append([ibtn("I Paid — Send Proof", f"paid:{coin_id}",
                      slot="check", style="success")])
    rows.append([ibtn(t("en", "btn_back_wallet"), "nav:wallet", slot="back",
                      style="danger")])
    return rich_caption, plain_caption, kb(rows)


async def _send_topup_card(update, context, coin_id, amount_cents,
                           delete_msg_id=None):
    """Send the Add Funds card as ONE message (QR photo + caption when QR
    works, rich card otherwise), deleting the superseded prompt message
    first (edit-in-place discipline), and arm the proof state."""
    user_id = update.effective_user.id
    chat = update.effective_chat
    if delete_msg_id:
        try:
            await context.bot.delete_message(chat.id, delete_msg_id)
        except Exception:
            pass
    rich_caption, plain_caption, markup = topup_card_parts(coin_id,
                                                           amount_cents)
    addr = pay_addresses().get(coin_id, "")
    msg_id = None
    qr = qr_logo_png_bytes(addr, coin_id) if addr else None
    if qr:
        try:
            sent = await chat.send_photo(
                _as_file("qr.png", qr), caption=plain_caption,
                reply_markup=markup, parse_mode=ParseMode.HTML)
            msg_id = getattr(sent, "message_id", None)
        except Exception:
            msg_id = None
    if msg_id is None:
        result = await rich.send_rich(context.bot, chat.id, rich_caption,
                                      plain_caption, markup)
        msg_id = (result.get("message_id") if isinstance(result, dict)
                  else getattr(result, "message_id", None))
    store.set_state(user_id, "topup_card",
                    {"coin": coin_id, "amount_cents": amount_cents,
                     "card_msg": msg_id, "chat_id": chat.id})


async def _edit_topup_card(context, data, text):
    """Edit the journey card in place (caption for photo cards, text for
    rich/plain cards). Returns True when an edit landed."""
    chat_id, msg_id = data.get("chat_id"), data.get("card_msg")
    if not chat_id or not msg_id:
        return False
    try:
        await context.bot.edit_message_caption(
            chat_id, msg_id, caption=text, parse_mode=ParseMode.HTML)
        return True
    except Exception:
        pass
    try:
        await context.bot.edit_message_text(
            chat_id, msg_id, text, parse_mode=ParseMode.HTML)
        return True
    except Exception:
        return False


def auto_topup_card_parts(req, last_check=None):
    """(rich, plain, markup) for the AUTO Add Funds card: exact tailed
    amount, 30-minute window, Check-now — and NO I Paid button."""
    coin_id = req["coin"]
    addr = req["address"]
    symbol, network = coin_info(coin_id)
    _section, decimals = COIN_AUTO[coin_id]
    coin_amt = fmt_coin_amount(req["coin_units"], decimals)
    header = (f"{pe(coin_slot(coin_id), '💳')} <b>{symbol} {network}"
              f" · ADD FUNDS</b>")
    check_line = ("Watching… last checked "
                  + time.strftime("%H:%M:%S", time.gmtime(last_check))
                  if last_check else "Watching for your payment…")
    body = "\n".join([
        f"{pe('link', '👉')} Send exactly {coin_amt} {symbol} on "
        f"{network} to the address above.",
        f"{pe('check', '✅')} Credited to your balance automatically "
        f"when it arrives — no proof needed.",
        f"{pe('warning', '⚠️')} Only {network} — another network "
        f"means the money is lost.",
        no_refund_line(),
        f"{pe('hourglass', '⏳')} {check_line}"])
    table = rich.table([
        ["Amount", f"${usd_amount(req['usd_cents'])} ≈ {coin_amt} {symbol}"],
        ["Net", network],
        ["Address", f"<code>{html.escape(addr)}</code>"],
        ["Expires", "30 min"],
    ])
    rich_caption = "\n".join([header, "", table, "", body])
    plain_caption = "\n".join([
        header, "",
        f"Amount: ${usd_amount(req['usd_cents'])} ≈ {coin_amt} {symbol}",
        f"Net: {network}",
        f"Address: <code>{html.escape(addr)}</code>",
        "Expires: 30 min", "", body])
    rows = []
    if coin_id == "USDT_BEP20":
        rows.append([ibtn(
            "Trust Wallet",
            url=("https://link.trustwallet.com/send?asset=c20000714_t"
                 "0x55d398326f99059fF775485246999027B3197955"
                 f"&address={addr}"),
            slot="wallet", style="primary")])
    elif is_evm_coin(coin_id):
        rows.append([ibtn("Trust Wallet",
                          url=f"https://link.trustwallet.com/send?address={addr}",
                          slot="wallet", style="primary")])
    rows.append([ibtn("Copy Address", slot="link", style="primary",
                      copy_text=addr),
                 ibtn("Copy Amount", slot="amount", style="success",
                      copy_text=coin_amt)])
    rows.append([ibtn("Check now", f"tup_check:{req['id']}",
                      slot="refresh", style="primary")])
    rows.append([ibtn(t("en", "btn_back_wallet"), "nav:wallet",
                      slot="back", style="danger")])
    return rich_caption, plain_caption, kb(rows)


async def _start_auto_topup(update, context, coin_id, cents,
                            delete_msg_id=None):
    """Quote -> tail -> open request -> AUTO Add Funds card. A failed
    price fetch falls back to the manual proof card with honest
    wording (no fake quote is ever shown)."""
    user_id = update.effective_user.id
    chat = update.effective_chat
    symbol, _network = coin_info(coin_id)
    price = await fetch_usd_price(symbol)
    if not price or price <= 0:
        await _send_topup_card(update, context, coin_id, cents,
                               delete_msg_id=delete_msg_id)
        try:
            await context.bot.send_message(
                chat.id,
                f"{pe('warning', '⚠️')} Automatic detection is "
                f"unavailable for this request, so it uses the manual "
                f"proof flow above.")
        except Exception:
            pass
        return
    _section, decimals = COIN_AUTO[coin_id]
    base_units = int(round(cents / 100.0 / price * (10 ** decimals)))
    units = make_tailed_units(coin_id, base_units)
    addr = pay_addresses().get(coin_id, "")
    req_id = store.create_topup_request(
        user_id, coin_id, addr, cents, units, mode="auto",
        ttl_seconds=TOPUP_TTL_SECONDS)
    req = store.get_topup_request(req_id)
    if delete_msg_id:
        try:
            await context.bot.delete_message(chat.id, delete_msg_id)
        except Exception:
            pass
    rich_caption, plain_caption, markup = auto_topup_card_parts(req)
    msg_id = None
    qr = qr_logo_png_bytes(addr, coin_id) if addr else None
    if qr:
        try:
            sent = await chat.send_photo(
                _as_file("qr.png", qr), caption=plain_caption,
                reply_markup=markup, parse_mode=ParseMode.HTML)
            msg_id = getattr(sent, "message_id", None)
        except Exception:
            msg_id = None
    if msg_id is None:
        result = await rich.send_rich(context.bot, chat.id, rich_caption,
                                      plain_caption, markup)
        msg_id = (result.get("message_id") if isinstance(result, dict)
                  else getattr(result, "message_id", None))
    store.set_request_card(req_id, chat.id, msg_id)
    store.set_state(user_id, "topup_watch",
                    {"req": req_id, "coin": coin_id, "card_msg": msg_id,
                     "chat_id": chat.id})


async def _start_crypto_topup(update, context, coin_id, cents,
                              delete_msg_id=None):
    """PaymentWatcher top-up (integration step D): LTC / USDT-BEP20 /
    ETH / SOL. Creates the request via payments.create_crypto_topup
    (live CoinGecko rate, UNIQUE payable amount), then shows the QR
    + address + exact amount + order ID + 60-min countdown + the
    "I've paid — check now" button (cryptocheck:<id>). A failed
    rate fetch or an unconfigured method falls back to the manual
    proof card with honest wording — never a fake quote. No demo
    coins: only the four real methods exist."""
    from decimal import Decimal
    user_id = update.effective_user.id
    chat = update.effective_chat
    method = wiring.PAYMENT_WATCHER_METHOD_BY_COIN.get(coin_id)
    address = crypto_payments.get_address(method) if method else None
    if method is None or not address:
        await _send_topup_card(update, context, coin_id, cents,
                               delete_msg_id=delete_msg_id)
        try:
            await context.bot.send_message(
                chat.id,
                f"{pe('warning', '⚠️')} Automatic detection is "
                f"unavailable for this coin right now, so it uses "
                f"the manual proof flow above.")
        except Exception:
            pass
        return
    try:
        order = await crypto_payments.create_crypto_topup(
            store, user_id, cents, method)
    except (ValueError, RuntimeError) as exc:
        log.warning("crypto top-up create failed for %s: %s",
                    coin_id, exc)
        await _send_topup_card(update, context, coin_id, cents,
                               delete_msg_id=delete_msg_id)
        try:
            await context.bot.send_message(
                chat.id,
                f"{pe('warning', '⚠️')} Automatic detection is "
                f"unavailable for this request ({exc}), so it uses "
                f"the manual proof flow above.")
        except Exception:
            pass
        return
    amount = Decimal(order["pay_crypto_amount"])
    text, qr_path = wiring.build_crypto_topup_card(
        order, method, address, amount)
    markup = kb([[ibtn("✅ I've paid — check now",
                       f"cryptocheck:{order['id']}", slot="check",
                       style="primary")],
                 [ibtn(t(lang_of(user_id), "btn_cancel"), "nav:wallet",
                       slot="cross", style="danger")]])
    msg_id = None
    try:
        with open(qr_path, "rb") as fh:
            sent = await chat.send_photo(
                _as_file("qr.png", fh.read()), caption=text,
                reply_markup=markup, parse_mode=ParseMode.HTML)
        msg_id = getattr(sent, "message_id", None)
    except Exception:
        msg_id = None
    try:
        os.unlink(qr_path)
    except OSError:
        pass
    if msg_id is None:
        result = await rich.send_rich(context.bot, chat.id, text, text,
                                      markup)
        msg_id = (result.get("message_id") if isinstance(result, dict)
                  else getattr(result, "message_id", None))
    store.set_request_card(order["id"], chat.id, msg_id)
    store.set_state(user_id, "topup_watch",
                    {"req": order["id"], "coin": coin_id,
                     "card_msg": msg_id, "chat_id": chat.id,
                     "crypto_watcher": True})
    if delete_msg_id:
        try:
            await context.bot.delete_message(chat.id, delete_msg_id)
        except Exception:
            pass


async def crypto_check_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """[I've paid — check now] for a PaymentWatcher top-up: an
    on-demand chain check for this one request."""
    query = update.callback_query
    user_id = update.effective_user.id
    try:
        req_id = int(query.data.split(":")[1])
    except Exception:
        await query.answer("❌", show_alert=True)
        return
    req = store.get_topup_request(req_id)
    if not req or req["user_id"] != user_id:
        await query.answer("❌", show_alert=True)
        return
    if _CRYPTO_WATCHER is None:
        await query.answer("⏳ The payment watcher is starting — "
                           "try again in a moment.")
        return
    await query.answer("🔄")
    try:
        result = await _CRYPTO_WATCHER.check_order_now(req_id)
    except Exception as exc:
        log.warning("crypto check now failed for %s: %s", req_id, exc)
        await query.answer("⚠️ Check failed — try again.",
                           show_alert=True)
        return
    state = result.get("state")
    if state == "paid":
        top = {"id": req["id"], "user_id": req["user_id"],
               "coin": req["coin"], "amount_cents": req["usd_cents"]}
        text, _mk = topup_arrival_parts(
            top, True, store.get_balance(user_id))
        await _edit_topup_card(
            context, {"chat_id": query.message.chat_id,
                      "card_msg": query.message.message_id}, text)
        await query.answer("✅ Top-up confirmed!")
    elif state == "seen":
        payment = result.get("payment") or {}
        await query.answer(
            f"👀 Payment seen ({payment.get('confirmations', 0)} "
            f"confirmations) — waiting for final confirmation…")
    elif state == "expired":
        await query.answer("⏰ This top-up expired unpaid.",
                           show_alert=True)
    else:
        await query.answer("🔍 No payment found yet — if you just "
                           "paid, give the chain a minute.")


# --------------------------------------------------------------------------
# Binance Pay top-ups (owner order 2026-11-28 — the Qamify-style
# card, "like this and better"): the user pays the owner's Binance
# Pay ID with a unique MEMO; the watcher polls the SAPI Pay history
# (binance_pay.py) and auto-credits on memo match. Amounts ride the
# topup_requests table as USDT micro units under BINANCE_COIN_ID,
# so the wave-2.2 tolerance law, the ambiguity guard, the review
# cards and the claim-first settle all apply unchanged.
# --------------------------------------------------------------------------
def binance_configured():
    return binance_pay.configured()


def binance_enabled():
    """Rail live: configured (Pay ID + API pair) AND not switched
    off in Settings (store key "binance_pay"; default follows the
    configuration)."""
    return (binance_configured()
            and store.get_setting("binance_pay", "1") != "0")


_BINANCE_MEMO_ALPHABET = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"


def _new_binance_memo():
    """A fresh 6-char uppercase-alnum routing memo, unique among
    open + just-expired Binance requests (the watch window), so a
    late payment can never land on a recycled memo."""
    taken = store.taken_topup_memos(BINANCE_COIN_ID)
    for _ in range(60):
        memo = "".join(random.choice(_BINANCE_MEMO_ALPHABET)
                       for _ in range(6))
        if memo not in taken:
            return memo
    n = 0
    while True:
        n += 1
        x, chars = n, []
        for _ in range(6):
            chars.append(
                _BINANCE_MEMO_ALPHABET[x % len(_BINANCE_MEMO_ALPHABET)])
            x //= len(_BINANCE_MEMO_ALPHABET)
        memo = "".join(reversed(chars))
        if memo not in taken:
            return memo


def binance_menu_row():
    """The Binance Pay entry for the top-up menus, or None when the
    rail is not configured / switched off."""
    if not binance_enabled():
        return None
    return [ibtn("Binance Pay", "topup_binance", slot="bn_binance",
                 style="primary")]


def binance_card_parts(req):
    """(rich, plain, markup) for the Binance Pay Add Funds card —
    the owner's approved demo shape: Binance-mark title, blockquote
    Amount/Memo/Pay ID/Expires lines (Nexa Big pack emojis), the
    Open-in-app button, copy buttons for the Pay ID and the memo,
    Change amount / Cancel."""
    pay_id = config.BINANCE_PAY_ID
    memo = req.get("memo") or ""
    lines = [
        f"{pe('bn_money', '💰')} Amount: "
        f"<b>{usd_amount(req['usd_cents'])} USDT</b>",
        f"{pe('bn_copy', '📋')} Memo: <code>{html.escape(memo)}</code>",
        f"{pe('bn_card', '💳')} Pay ID: "
        f"<code>{html.escape(pay_id)}</code>",
        f"{pe('bn_hourglass', '⏳')} Expires: <b>30 min</b>",
    ]
    if config.BINANCE_PAY_LINK:
        # The owner's own in-app receive link: the amount and memo
        # really are prefilled there, so the promise is literal.
        open_line = (
            f"{pe('bn_link', '🔗')} Tap <b>Open in Binance app "
            f"&amp; pay</b> — the amount and memo are already "
            f"filled in. Just confirm.")
    else:
        # VERIFY M2 (2026-11-28): no receive link configured — the
        # button lands on the generic Binance Pay page where NOTHING
        # is filled in. Honest wording: the Pay ID + memo above (and
        # the copy buttons carrying them) are the flow.
        open_line = (
            f"{pe('bn_link', '🔗')} Open <b>Binance Pay</b> and "
            f"send to the <b>Pay ID</b> above with the <b>Memo</b> "
            f"above — the copy buttons carry both. The memo routes "
            f"your payment: don't skip it.")
    body = "\n".join([
        open_line,
        f"{pe('bn_check', '✅')} Your wallet is credited "
        f"automatically.",
        no_refund_line(),
        "<i>Forgot the memo? Send your Binance Order ID here.</i>",
    ])
    title = f"{pe('bn_binance', '🔶')} <b>BINANCE PAY · ADD FUNDS</b>"
    rich_text = "\n".join([
        title, "",
        "<blockquote>" + "<br>".join(lines) + "</blockquote>",
        "", body])
    plain_text = "\n".join([title, "", "\n".join(lines), "", body])
    open_url = (config.BINANCE_PAY_LINK
                or "https://www.binance.com/en/binance-pay")
    markup = kb([
        [ibtn("Open in Binance app & pay", url=open_url,
              slot="bn_binance", style="success")],
        [ibtn("Copy Binance ID", slot="bn_copy", style="primary",
              copy_text=pay_id),
         ibtn("Copy memo", slot="bn_copy", copy_text=memo)],
        [ibtn("Change amount", f"bn_amount:{req['id']}", slot="pencil"),
         ibtn("Cancel", f"bn_cancel:{req['id']}", slot="cross",
              style="danger")],
    ])
    return rich_text, plain_text, markup


async def _start_binance_topup(update, context, cents,
                               delete_msg_id=None):
    """Open a Binance Pay request (unique memo, 30-min window) and
    send its card. No price fetch and no QR: Binance Pay is 1:1
    USDT and the memo is the routing key."""
    user_id = update.effective_user.id
    chat = update.effective_chat
    if not binance_enabled():
        store.clear_state(user_id)
        await show(update,
                   f"{pe('warning', '⚠️')} Binance Pay top-ups are "
                   f"unavailable right now.")
        return
    memo = _new_binance_memo()
    units = int(cents) * 10_000  # cents -> USDT micro units (6 dp)
    req_id = store.create_topup_request(
        user_id, BINANCE_COIN_ID, "", cents, units, mode="auto",
        ttl_seconds=TOPUP_TTL_SECONDS, memo=memo)
    req = store.get_topup_request(req_id)
    if delete_msg_id:
        try:
            await context.bot.delete_message(chat.id, delete_msg_id)
        except Exception:
            pass
    rich_text, plain_text, markup = binance_card_parts(req)
    result = await rich.send_rich(context.bot, chat.id, rich_text,
                                  plain_text, markup)
    msg_id = (result.get("message_id") if isinstance(result, dict)
              else getattr(result, "message_id", None))
    store.set_request_card(req_id, chat.id, msg_id)
    store.set_state(user_id, "topup_watch",
                    {"req": req_id, "coin": BINANCE_COIN_ID,
                     "card_msg": msg_id, "chat_id": chat.id})


def _binance_amount_prompt():
    text = (f"{pe('bn_binance', '🔶')} <b>BINANCE PAY · ADD "
            f"FUNDS</b>\n\n"
            f"<b>HOW MUCH WILL YOU SEND?</b>\n"
            f"Type the amount in USD (min "
            f"${usd_amount(topup_min_cents())} · max "
            f"${usd_amount(topup_max_cents())}).\n\n"
            f"{pe('bolt', '⚡')} Detected automatically — no proof "
            f"needed.")
    return text, kb([cancel_row()])


async def topup_binance_cb(update: Update,
                           context: ContextTypes.DEFAULT_TYPE):
    """[Binance Pay] in the top-up menus: arm the amount prompt."""
    query = update.callback_query
    user_id = update.effective_user.id
    if not binance_enabled():
        await query.answer("Binance Pay is unavailable right now.",
                           show_alert=True)
        return
    await query.answer()
    store.set_state(user_id, "topup_amount",
                    {"coin": BINANCE_COIN_ID,
                     "prompt_msg": query.message.message_id,
                     "chat_id": query.message.chat_id})
    text, markup = _binance_amount_prompt()
    await show(update, text, markup)


async def binance_card_cb(update: Update,
                          context: ContextTypes.DEFAULT_TYPE):
    """[Change amount] / [Cancel] on the Binance Pay card."""
    query = update.callback_query
    user_id = update.effective_user.id
    action, _, raw = query.data.partition(":")
    try:
        req_id = int(raw)
    except ValueError:
        await query.answer("❌", show_alert=True)
        return
    req = store.get_topup_request(req_id)
    if (not req or req["user_id"] != user_id
            or req["coin"] != BINANCE_COIN_ID):
        await query.answer("❌", show_alert=True)
        return
    if action == "bn_amount":
        # Replace cleanly: the old request expires — a late payment
        # to its memo still routes to the admin card, never lost.
        store.expire_topup_request(req_id)
        store.set_state(user_id, "topup_amount",
                        {"coin": BINANCE_COIN_ID,
                         "prompt_msg": query.message.message_id,
                         "chat_id": query.message.chat_id})
        await query.answer()
        text, markup = _binance_amount_prompt()
        await show(update, text, markup)
        return
    # bn_cancel
    store.expire_topup_request(req_id)
    state, data = store.get_state(user_id)
    if state == "topup_watch" and data.get("req") == req_id:
        store.clear_state(user_id)
    await query.answer("Cancelled")
    text = (f"{pe('bn_binance', '🔶')} <b>BINANCE PAY · ADD "
            f"FUNDS</b>\n\n"
            f"{pe('cross', '❌')} This top-up request was "
            f"cancelled. Start a new one any time.")
    await _edit_topup_card(
        context, {"chat_id": query.message.chat_id,
                  "card_msg": query.message.message_id}, text)


def _binance_amount_candidates(reqs, tx, include_over=False):
    """Open Binance requests a memo-less transfer plausibly belongs
    to BY AMOUNT: paid after the request was created (5-min grace)
    and within the ≤10% tolerance. Overpaid transfers are excluded
    unless include_over (the order-ID fallback, where the sender is
    actively claiming this exact payment)."""
    units = tx["amount_units"]
    out = []
    for r in reqs:
        if r["status"] != "open":
            continue
        if tx["create_time"] and \
                r["created_ts"] - tx["create_time"] > 300:
            continue
        if units > int(r["coin_units"]) and not include_over:
            continue
        if _shortfall_pct(r, units) <= TOPUP_TOLERANCE_PCT:
            out.append(r)
    return out


def _binance_tx_dict(tx):
    """The review/settle dict for a Binance tx: the transaction id
    is the primary key everywhere; the ORDER id rides along as
    alt_txid so every claim path can claim BOTH namespaces
    (dual-ID fix, 2026-11-29: Binance Pay names each payment twice,
    and a claim recorded under one id must suppress the other)."""
    d = {"txid": tx["transaction_id"], "sat": tx["amount_units"]}
    if tx["order_id"] and tx["order_id"] != tx["transaction_id"]:
        d["alt_txid"] = tx["order_id"]
    return d


def _binance_tx_claimed(tx):
    """True when this Binance payment was already claimed under
    EITHER of its two ids (transaction_id OR order_id)."""
    return bool(store.txid_claimed(tx["transaction_id"])
                or store.txid_claimed(tx["order_id"]))


async def _settle_binance_amount(context, req, tx):
    """The amount law for a Binance payment routed to ITS request:
    exact/over settles, ≤10% short settles with the tolerance note,
    beyond goes to the single admin review card. Exactly-once via
    the claim-first settle on the Binance transaction id — with the
    order id claimed alongside it (dual-ID fix)."""
    key = tx["transaction_id"]
    units = tx["amount_units"]
    also = (tx["order_id"],) if tx["order_id"] != key else ()
    if units >= int(req["coin_units"]):
        if store.complete_auto_topup(req["id"], key, also_claim=also):
            await _auto_topup_settled(context, req, key,
                                      track_id=tx["order_id"])
    elif _shortfall_pct(req, units) <= TOPUP_TOLERANCE_PCT:
        if store.complete_auto_topup(req["id"], key, also_claim=also):
            await _auto_topup_settled(
                context, req, key,
                tolerance={"received": units,
                           "expected": int(req["coin_units"]),
                           "pct": _shortfall_pct(req, units)},
                track_id=tx["order_id"])
    else:
        await _admin_topup_review(context, req,
                                  _binance_tx_dict(tx), "under")


async def _route_binance_tx(context, reqs, tx):
    """Route ONE incoming Binance Pay transfer (watcher path). A
    memo match wins outright — the memo is the payer's explicit
    routing instruction and is unique among open requests; a match
    on an expired request is a late payment (admin decides). A
    memo-less / wrong-memo transfer is matched by amount only and
    NEVER auto-settles: one plausible request -> the single review
    card; two or more -> the ambiguity card (wave 2.2-D law)."""
    if tx["currency"] != "USDT":
        return
    key = tx["transaction_id"]
    if not key or _binance_tx_claimed(tx):
        return
    units = tx["amount_units"]
    tx_dict = _binance_tx_dict(tx)
    memo = (tx["note"] or "").strip().upper()
    if memo:
        matched = [r for r in reqs
                   if (r.get("memo") or "").upper() == memo]
        open_matched = [r for r in matched if r["status"] == "open"]
        if open_matched:
            await _settle_binance_amount(context, open_matched[0], tx)
            return
        if matched:  # expired-only match: late law — a human decides
            await _admin_topup_review(context, matched[0], tx_dict,
                                      "late")
            return
    cands = _binance_amount_candidates(reqs, tx)
    if len(cands) >= 2:
        await _admin_topup_ambiguity(context, cands, tx_dict, units)
    elif len(cands) == 1:
        await _admin_topup_review(context, cands[0], tx_dict, "under")
    else:
        await _route_binance_unmatched(context, reqs, tx, tx_dict,
                                       units)


async def _route_binance_unmatched(context, reqs, tx, tx_dict, units):
    """VERIFY L4 (2026-11-28): a memo-less / wrong-memo transfer the
    strict amount law cannot place — overpaid, more than 10%
    underpaid, or matching only an expired request — still lands on
    ONE admin review card; it is never silently dropped and
    re-dropped every pass. Plausible = paid after the request was
    created (the same 5-minute grace as the strict law) with ANY
    amount relation. An OPEN plausible request wins over an expired
    one; within a class the OLDEST wins (reqs arrive in created_ts
    order) — the same single-review shape as the on-chain router's
    beyond-tolerance path. Kind: 'late' for an expired request,
    'over' for an overpayment, else 'under'. The review card's own
    dedupe (per-txid event claim) keeps this to one card per tx."""
    def plausible(r):
        return not (tx["create_time"]
                    and r["created_ts"] - tx["create_time"] > 300)

    open_p = [r for r in reqs
              if r["status"] == "open" and plausible(r)]
    if open_p:
        req = open_p[0]
        kind = ("over" if units > int(req["coin_units"])
                else "under")
        await _admin_topup_review(context, req, tx_dict, kind)
        return
    exp_p = [r for r in reqs
             if r["status"] == "expired" and plausible(r)]
    if exp_p:
        await _admin_topup_review(context, exp_p[0], tx_dict, "late")


async def _scan_binance_requests(context):
    """One Binance pass inside the 45 s top-up watcher: poll the
    Pay history ONCE for the window covering every open /
    just-expired Binance request and route each incoming transfer.
    A failed poll (None) keeps watching — never a verdict."""
    if not binance_enabled():
        return
    reqs = [r for r in store.watchable_requests()
            if r["coin"] == BINANCE_COIN_ID]
    if not reqs:
        return
    start_ms = (min(r["created_ts"] for r in reqs) - 300) * 1000
    txs = await binance_pay.fetch_pay_transactions(
        start_ms, int(time.time() * 1000))
    if txs is None:
        return
    for tx in txs:
        await _route_binance_tx(context, reqs, tx)
    now = int(time.time())
    for req in reqs:
        store.set_request_check(req["id"], now)


_BINANCE_ORDER_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9_\-]{9,63}$")
_BINANCE_ORDER_ID_PHRASE_RE = re.compile(
    r"(?i)order\s*id[:\s]*([A-Za-z0-9][A-Za-z0-9_\-]{9,63})")


def _extract_binance_order_id(text):
    """The Binance Order ID in a user message, or None: the bare id
    (a long numeric, or a prefixed form like M_P_…) or an
    'Order ID: …' phrasing. Anything else is not an id."""
    s = (text or "").strip()
    if not s:
        return None
    if _BINANCE_ORDER_ID_RE.match(s) and any(c.isdigit() for c in s):
        return s
    m = _BINANCE_ORDER_ID_PHRASE_RE.search(s)
    if m and any(c.isdigit() for c in m.group(1)):
        return m.group(1)
    return None


async def _maybe_binance_order_id(update, context, text):
    """Forgot-memo fallback (owner spec): a user with an open or
    just-expired Binance request sends their Binance Order ID; the
    payment is looked up in the Pay history and routed — settled
    when it plausibly belongs to THIS user, admin review /
    ambiguity when it could belong to someone else, an honest
    not-found reply when it has not arrived yet. Returns True when
    the message was consumed as an order-ID lookup."""
    if not binance_enabled():
        return False
    oid = _extract_binance_order_id(text)
    if not oid:
        return False
    user_id = update.effective_user.id
    if not store.user_watchable_requests(user_id, BINANCE_COIN_ID):
        return False
    all_reqs = [r for r in store.watchable_requests()
                if r["coin"] == BINANCE_COIN_ID]
    start_ms = (min(r["created_ts"] for r in all_reqs) - 300) * 1000
    txs = await binance_pay.fetch_pay_transactions(
        start_ms, int(time.time() * 1000))
    if txs is None:
        await show(update,
                   f"{pe('warning', '⚠️')} Binance couldn't be "
                   f"reached just now — send the Order ID again in "
                   f"a minute.")
        return True
    tx = next((x for x in txs
               if oid in (x["transaction_id"], x["order_id"])), None)
    if tx is None:
        await show(update,
                   f"{pe('bn_hourglass', '⏳')} <b>Not found "
                   f"yet</b>\n\nNo Binance Pay payment with Order "
                   f"ID <code>{html.escape(oid)}</code> has reached "
                   f"us yet. Payments can take a minute to appear — "
                   f"send the ID again shortly.")
        return True
    key = tx["transaction_id"]
    units = tx["amount_units"]
    tx_dict = _binance_tx_dict(tx)
    if _binance_tx_claimed(tx):
        await show(update,
                   f"{pe('bn_check', '✅')} That payment was "
                   f"already credited — check your wallet.")
        return True
    found_review = (f"{pe('bn_check', '✅')} Found it — the payment "
                    f"is with our team for a quick review.")
    # Memo match first (any owner): the memo names its request.
    memo = (tx["note"] or "").strip().upper()
    if memo:
        matched = [r for r in all_reqs
                   if (r.get("memo") or "").upper() == memo]
        open_matched = [r for r in matched if r["status"] == "open"]
        target = (open_matched[0] if open_matched
                  else (matched[0] if matched else None))
        if target is not None:
            if target["user_id"] == user_id \
                    and target["status"] == "open":
                await _settle_binance_amount(context, target, tx)
                await show(update,
                           f"{pe('bn_check', '✅')} Found it — "
                           f"that payment matches your top-up "
                           f"request.")
            else:
                kind = ("late" if target["status"] == "expired"
                        else "under")
                await _admin_topup_review(context, target, tx_dict,
                                          kind)
                await show(update, found_review)
            return True
    cands = _binance_amount_candidates(all_reqs, tx, include_over=True)
    mine = [r for r in cands if r["user_id"] == user_id]
    if len(cands) == 1 and mine:
        await _settle_binance_amount(context, cands[0], tx)
        await show(update,
                   f"{pe('bn_check', '✅')} Found it — that "
                   f"payment matches your top-up request.")
    elif len(cands) >= 2:
        await _admin_topup_ambiguity(context, cands, tx_dict, units)
        await show(update, found_review)
    elif len(cands) == 1:
        await _admin_topup_review(context, cands[0], tx_dict, "under")
        await show(update, found_review)
    else:
        # Found, but it matches no open request's amount: the
        # admins get the full details, the user an honest pointer.
        lines = [
            f"{pe('profile', '👤')} User: "
            f"{_user_line(store.get_user(user_id) or {})}",
            f"{pe('bn_binance', '🔶')} Binance Pay: "
            f"{fmt_coin_amount(units, BINANCE_UNITS_DECIMALS)} USDT",
            f"{pe('link', '🔗')} Order ID: <code>"
            f"{html.escape(key)}</code>",
        ]
        rich_text, plain_text = card_from_lines(
            f"{pe('warning', '⚠️')} <b>Unmatched Binance Pay "
            f"payment</b>", lines)
        await alert_admins(context, "topups", f"bn_unmatched:{key}",
                           rich_text, plain=plain_text)
        await show(update,
                   f"{pe('bn_check', '✅')} Found it — but it "
                   f"doesn't match your open request's amount, so "
                   f"our team has the details and will sort it out.")
    return True


# Top-up tolerance (owner 2026-11-28: «حط مسامحه لحد 10% باقي
# يدوي»): a CONFIRMED underpaid tx within this shortfall of a
# request auto-settles it; beyond it, a human decides as before.
TOPUP_TOLERANCE_PCT = 10.0


def _units_decimals(coin_id):
    """Base-unit decimals for a top-up request's coin: the on-chain
    registry for chain coins, USDT's 6 dp for Binance Pay amounts."""
    if coin_id == BINANCE_COIN_ID:
        return BINANCE_UNITS_DECIMALS
    return COIN_AUTO[coin_id][1]


def _shortfall_pct(req, units):
    """How far (in %) a received amount falls short of a request's
    expected coin_units. 0 for an exact/over payment."""
    expected = int(req["coin_units"])
    if expected <= 0:
        return 100.0
    return max(0.0, (expected - int(units)) * 100.0 / expected)


async def _auto_topup_settled(context, req, txid, tolerance=None,
                              track_id=None):
    """Post-commit side effects of an auto credit (arrival DM + feed +
    owner alert) — invoked ONLY by the winning settle call.
    `tolerance` (wave 2.2-D): {"received", "expected", "pct"} when
    the settle used the ≤10% underpayment tolerance — the settled
    and admin cards note it. `track_id` is the PUBLIC track ID for
    the feed card when it differs from the settle key (the Binance
    rail passes the payer-visible order ID; on-chain settles leave
    it None and the feed shows the txid itself)."""
    top = {"id": req["id"], "user_id": req["user_id"], "coin": req["coin"],
           "amount_cents": req["usd_cents"]}
    symbol, network = coin_info(req["coin"])
    decimals = _units_decimals(req["coin"])
    # Arrival DM + close THIS request's card in place (the manual
    # _send_topup_arrival closes cards via the topups table's setting,
    # which does not apply to auto requests).
    text, markup = topup_arrival_parts(
        top, True, store.get_balance(req["user_id"]))
    if tolerance:
        got = fmt_coin_amount(tolerance["received"], decimals)
        want = fmt_coin_amount(tolerance["expected"], decimals)
        text += (f"\n\n{pe('check', '✅')} <b>Tolerance:</b> received "
                 f"{got} of {want} {symbol} "
                 f"({tolerance['pct']:.1f}% short) — within the 10% "
                 f"tolerance, credited in full.")
    try:
        await rich.send_rich(context.bot, req["user_id"], text, text,
                             markup)
    except Exception:
        pass
    if req.get("card_chat") and req.get("card_msg"):
        await _edit_topup_card(
            context, {"chat_id": req["card_chat"],
                      "card_msg": req["card_msg"]}, text)
    symbol, network = coin_info(req["coin"])
    method_label = ("Binance Pay" if req["coin"] == BINANCE_COIN_ID
                    else f"{symbol} {network}")
    await post_feed_topup(context, req["user_id"], req["usd_cents"],
                          method_label, f"auto:{req['id']}",
                          coin_id=req["coin"],
                          track_id=track_id or txid)
    # Standard alert layout (Phase 0.8): one field per line via the
    # shared helper, txid FULL (owner 2026-11-28: the admin sees
    # everything, complete — only public surfaces mask), balance-
    # after included.
    lines = [
        f"{pe('profile', '👤')} User: "
        f"{_user_line(store.get_user(req['user_id']) or {})}",
        f"{pe(coin_slot(req['coin']), '🪙')} Coin: {symbol} {network} "
        f"(auto-detected)",
        f"{pe('spent', '💵')} Amount: {fmt_usd(req['usd_cents'])}",
        f"{pe('link', '🔗')} Tx: <code>{html.escape(txid)}</code>",
        f"{pe('wallet', '👛')} Balance after: "
        f"{fmt_usd(store.get_balance(req['user_id']))}",
    ]
    if tolerance:
        got = fmt_coin_amount(tolerance["received"], decimals)
        want = fmt_coin_amount(tolerance["expected"], decimals)
        lines.append(
            f"{pe('check', '✅')} Tolerance: received {got} of "
            f"{want} {symbol} ({tolerance['pct']:.1f}% short) — "
            f"within the 10% tolerance")
    rich_text, plain_text = card_from_lines(
        f"{pe('check', '✅')} <b>Top-up auto-credited</b>", lines)
    await alert_admins(context, "topups", f"auto:{req['id']}",
                       rich_text, plain=plain_text)


def _review_tx_list(req_id):
    """The pending review txs for one request (VERIFY L5): a small
    JSON list of {"txid", "sat", "kind"} in arrival order. The
    single kv slot 'topup_review_tx:{req_id}' can only name ONE tx
    (the one the live card's Confirm acts on); every further
    underpaid/late tx for the same request waits HERE instead of
    overwriting the slot and silently hijacking the first card."""
    try:
        rows = json.loads(
            store.kv_get(f"topup_review_txs:{req_id}") or "[]")
    except Exception:
        return []
    return [r for r in rows if isinstance(r, dict) and r.get("txid")]


def _review_tx_add(req_id, txid, sat, kind, alt=""):
    rows = _review_tx_list(req_id)
    if any(r["txid"] == txid for r in rows):
        return rows
    row = {"txid": txid, "sat": int(sat or 0),
           "kind": kind or "under"}
    if alt:
        # Dual-ID fix: the payment's other-namespace id (Binance
        # order_id) rides the queue so a deferred card still claims
        # BOTH ids when it is finally decided.
        row["alt"] = alt
    rows.append(row)
    store.kv_set(f"topup_review_txs:{req_id}",
                 json.dumps(rows[-5:]))
    return rows


def _review_tx_drop(req_id, txid):
    rows = [r for r in _review_tx_list(req_id)
            if r["txid"] != txid]
    store.kv_set(f"topup_review_txs:{req_id}", json.dumps(rows))
    return rows


async def _review_tx_release(context, req_id, decided_txid):
    """VERIFY L5 follow-through, run after a review decision: free
    the request's review slot when it still points at the decided
    tx, drop that tx from the pending list, and surface the NEXT
    pending tx — a fresh review card while the request is still
    open/expired, or a one-off admin note when the request is
    already paid (an extra payment that can no longer ride it).
    One card at a time: the surfaced tx owns the slot now."""
    slot_key = f"topup_review_tx:{req_id}"
    if (store.kv_get(slot_key) or "") == decided_txid:
        store.kv_set(slot_key, "")
        store.kv_set(f"topup_review_tx_alt:{req_id}", "")
    rows = _review_tx_drop(req_id, decided_txid)
    req = store.get_topup_request(req_id)
    if not req:
        return
    for row in rows:
        nxt = row["txid"]
        if store.txid_claimed(nxt) \
                or (row.get("alt")
                    and store.txid_claimed(row["alt"])) \
                or store.event_claimed("topup_review", nxt):
            continue
        if req["status"] == "paid":
            symbol, network = coin_info(req["coin"])
            decimals = _units_decimals(req["coin"])
            lines = [
                f"{pe('profile', '👤')} User: "
                f"{_user_line(store.get_user(req['user_id']) or {})}",
                f"{pe(coin_slot(req['coin']), '🪙')} Coin: "
                f"{symbol} {network}",
                f"{pe('spent', '💵')} Received: "
                f"{fmt_coin_amount(row.get('sat', 0), decimals)} "
                f"{symbol}",
                f"{pe('link', '🔗')} Tx: <code>"
                f"{html.escape(nxt)}</code>",
            ]
            rich_text, plain_text = card_from_lines(
                f"{pe('warning', '⚠️')} <b>Extra payment on a paid "
                f"top-up request</b>", lines)
            await alert_admins(context, "topups",
                               f"review:extra:{nxt}", rich_text,
                               plain=plain_text)
            _review_tx_drop(req_id, nxt)
            continue
        nxt_dict = {"txid": nxt, "sat": row.get("sat", 0)}
        if row.get("alt"):
            nxt_dict["alt_txid"] = row["alt"]
        await _admin_topup_review(
            context, req, nxt_dict, row.get("kind") or "under")
        break


async def _admin_topup_review(context, req, tx, kind):
    """ONE admin Confirm/Reject card for an underpaid or late deposit.

    Audit H2: the callback_data carries ONLY the request id — a real
    64-char txid pushed the old 'tuprev_ok:{id}:{txid}' payload to
    76-81 bytes, over Telegram's 64-byte limit, so the card could
    NEVER be sent for real txids. The txid lives server-side in kv
    ('topup_review_tx:{req_id}') and the handler reads it back. The
    dedupe claim is taken only after the card actually sent (M1).

    VERIFY L5: the slot names ONE tx — the live card's. When an
    earlier UNDECIDED tx already owns it, this tx joins the pending
    list (_review_tx_add) and waits: _review_tx_release re-drives
    it the moment the owner tx is decided. The slot is never stolen,
    so the first card's Confirm always credits against ITS tx."""
    txid = str(tx.get("txid") or "")
    alt = str(tx.get("alt_txid") or "")
    if not txid or store.txid_claimed(txid):
        return
    if alt and store.txid_claimed(alt):
        return  # dual-ID fix: claimed under its other name already
    if store.event_claimed("topup_review", txid):
        return
    _review_tx_add(req["id"], txid, tx.get("sat", 0), kind, alt=alt)
    slot_owner = store.kv_get(f"topup_review_tx:{req['id']}") or ""
    if slot_owner and slot_owner != txid \
            and not store.txid_claimed(slot_owner):
        return  # deferred — the slot owner's card is still live
    symbol, network = coin_info(req["coin"])
    decimals = _units_decimals(req["coin"])
    got = fmt_coin_amount(tx.get("sat", 0), decimals)
    want = fmt_coin_amount(req["coin_units"], decimals)
    title = {"late": "Late deposit on an expired request",
             "over": "Overpaid / unmatched deposit"}.get(
                 kind, "Underpaid / unmatched deposit")
    # Wave 2.2-D: the requester line rides FIRST and bold in the
    # title block (the 2026-11-28 incident: a good-faith Confirm
    # credited the wrong user — who the credit goes to must be the
    # first thing the admin sees).
    text = (f"{pe('warning', '⚠️')} <b>{title}</b>\n"
            f"{pe('profile', '👤')} <b>User: "
            f"{_user_line(store.get_user(req['user_id']) or {})}</b>\n\n"
            f"<blockquote>"
            f"Coin: {symbol} {network}\n"
            f"Expected: {want} {symbol} (${usd_amount(req['usd_cents'])})\n"
            f"Received: {got} {symbol}\n"
            f"Tx: <code>{html.escape(txid)}</code>\n"
            f"Note: crediting is manual from the top-up admin list if "
            f"you reject here.</blockquote>")
    markup = kb([[ibtn("Confirm — credit", f"tuprev_ok:{req['id']}",
                       slot="check", style="success"),
                  ibtn("Reject", f"tuprev_no:{req['id']}",
                       slot="cross", style="danger")]])
    store.kv_set(f"topup_review_tx:{req['id']}", txid)
    store.kv_set(f"topup_review_tx_alt:{req['id']}", alt)
    sent = await alert_admins(context, "topups", f"review:{txid}", text,
                              markup=markup)
    if sent:
        store.claim_event("topup_review", txid)


async def _admin_topup_ambiguity(context, candidates, tx, units):
    """Ambiguity guard (owner 2026-11-28 — the shared-address
    incident): a CONFIRMED underpaid tx within tolerance of TWO OR
    MORE open/just-expired same-coin requests is NEVER auto-settled
    and NEVER oldest-first routed. ONE card lists every candidate
    (requester, expected, received, shortfall %); each candidate
    carries its own [Confirm — credit THIS user] button (the txid
    stays server-side in kv per candidate, exactly like the single
    review card) plus one Reject. Confirm credits the CHOSEN
    request only and claims the txid once (topup_review_cb ->
    credit_request_manual); the other requests stay open."""
    txid = str(tx.get("txid") or "")
    alt = str(tx.get("alt_txid") or "")
    if not txid or store.txid_claimed(txid):
        return
    if alt and store.txid_claimed(alt):
        return  # dual-ID fix: claimed under its other name already
    if store.event_claimed("topup_review", txid):
        return
    req0 = candidates[0]
    symbol, network = coin_info(req0["coin"])
    decimals = _units_decimals(req0["coin"])
    got = fmt_coin_amount(units, decimals)
    lines = [
        f"Received: {got} {symbol} — within the 10% tolerance of "
        f"{len(candidates)} requests. Pick who to credit:",
    ]
    rows = []
    for cand in candidates:
        user = store.get_user(cand["user_id"]) or {}
        want = fmt_coin_amount(cand["coin_units"], decimals)
        pct = _shortfall_pct(cand, units)
        lines.append(f"User: {_user_line(user)}")
        lines.append(
            f"Expected: {want} {symbol} "
            f"(${usd_amount(cand['usd_cents'])}) · "
            f"Shortfall: {pct:.1f}%")
        # VERIFY L5: same slot law as the single review card — join
        # the candidate's pending list, and take its slot only when
        # free, already this tx, or owned by a decided tx.
        _review_tx_add(cand["id"], txid, units, "under", alt=alt)
        slot_key = f"topup_review_tx:{cand['id']}"
        cur = store.kv_get(slot_key) or ""
        if not cur or cur == txid or store.txid_claimed(cur):
            store.kv_set(slot_key, txid)
            store.kv_set(f"topup_review_tx_alt:{cand['id']}", alt)
        label = (user.get("name") or str(cand["user_id"]))[:16]
        rows.append([ibtn(f"Confirm — credit {label}",
                          f"tuprev_ok:{cand['id']}",
                          slot="check", style="success")])
    lines.append(f"Tx: <code>{html.escape(txid)}</code>")
    rows.append([ibtn("Reject", f"tuprev_no:{candidates[0]['id']}",
                      slot="cross", style="danger")])
    text = (f"{pe('warning', '⚠️')} <b>Ambiguous deposit — choose "
            f"the requester</b>\n\n<blockquote>"
            + "\n".join(lines) + "</blockquote>")
    sent = await alert_admins(context, "topups", f"review:{txid}",
                              text, markup=kb(rows))
    if sent:
        store.claim_event("topup_review", txid)


async def _route_confirmed_under(context, group, txid, units, tx):
    """Route a CONFIRMED underpaid tx (wave 2.2-D). Candidates are
    the group's open/just-expired requests the tx underpays:
    exactly ONE within the ≤10% tolerance -> auto-settle it (with
    the tolerance noted on the settled/admin cards); TWO OR MORE
    within tolerance -> the ambiguity card (never auto-settle,
    never oldest-first); NONE within tolerance -> today's single
    review path, unchanged (oldest open underpaid request)."""
    cands = [r for r in group if r["status"] in ("open", "expired")
             and units < int(r["coin_units"])]
    within = [r for r in cands
              if _shortfall_pct(r, units) <= TOPUP_TOLERANCE_PCT]
    if len(within) == 1:
        req = within[0]
        if store.complete_auto_topup(req["id"], txid):
            await _auto_topup_settled(
                context, req, txid,
                tolerance={"received": units,
                           "expected": int(req["coin_units"]),
                           "pct": _shortfall_pct(req, units)})
    elif len(within) >= 2:
        await _admin_topup_ambiguity(context, within, tx, units)
    else:
        under = next((r for r in group if r["status"] == "open"
                      and units < int(r["coin_units"])), None)
        if under is not None:
            await _admin_topup_review(context, under, tx, "under")


async def _tx_confirmation(coin_id, txid, address, units):
    """Confirmation state of a candidate payment (audit H1) via the
    verifier library's OWN verify_tx — the scanner FINDS, the
    verifier CONFIRMS (>=1 conf for BTC/LTC/DOGE; block-included for
    EVM/TRX; confirmed commitment for SOL; masterchain-confirmed for
    TON). Returns 'confirmed' | 'unconfirmed' | 'gone'. Any doubt
    (explorer error, no verdict) stays 'unconfirmed': the watcher
    never settles and never forgets on a guess."""
    section, _dec = COIN_AUTO[coin_id]
    verify = chainwatch.verify_fn(section)
    if verify is None:
        return "unconfirmed"
    try:
        verdict = await verify(txid, address, int(units))
    except Exception:
        return "unconfirmed"
    if verdict and verdict.get("ok"):
        return "confirmed"
    if verdict and verdict.get("reason") == "not_found":
        return "gone"
    return "unconfirmed"


def _remember_unconfirmed(req_id, txid, units, kind):
    """Park an unconfirmed match (kv unconf:<req_id>) so every later
    watcher pass re-checks it even if the scanner stops listing it —
    it settles/routes when it confirms, and is forgotten silently
    when the tx vanishes from the mempool (audit H1)."""
    store.kv_set(f"unconf:{req_id}", json.dumps(
        {"txid": txid, "units": int(units), "kind": kind}))


async def _act_on_match(context, req, txid, units, kind):
    if kind == "exact":
        if store.complete_auto_topup(req["id"], txid):
            await _auto_topup_settled(context, req, txid)
    else:  # 'under' | 'late' — a human decides, never auto-credit
        await _admin_topup_review(context, req,
                                  {"txid": txid, "sat": units}, kind)


async def _recheck_remembered(context, requests):
    """Re-verify parked unconfirmed matches for this pass's requests.
    Section I: the per-request re-checks run concurrently (each is
    one explorer read) instead of serialising the whole pass."""
    async def _one(req):
        raw = store.kv_get(f"unconf:{req['id']}")
        if not raw:
            return
        try:
            mem = json.loads(raw)
        except Exception:
            store.kv_set(f"unconf:{req['id']}", "")
            return
        if req["status"] not in ("open", "expired"):
            store.kv_set(f"unconf:{req['id']}", "")
            return
        state = await _tx_confirmation(req["coin"], mem["txid"],
                                       req["address"], mem["units"])
        if state == "gone":
            store.kv_set(f"unconf:{req['id']}", "")  # vanished: forget
            return
        if state != "confirmed":
            return  # still unconfirmed: keep watching it
        store.kv_set(f"unconf:{req['id']}", "")
        kind = mem["kind"]
        if kind == "exact" and req["status"] == "expired":
            kind = "late"  # expired meanwhile: a human decides
        if kind == "under2":
            # Wave 2.2-D routing is a GROUP decision (tolerance /
            # ambiguity across every candidate), so re-collect the
            # coin+address group before routing the confirmed tx.
            group = [r for r in store.watchable_requests()
                     if r["coin"] == req["coin"]
                     and r["address"] == req["address"]]
            if not group:
                group = [req]
            await _route_confirmed_under(
                context, group, mem["txid"], mem["units"],
                {"txid": mem["txid"], "sat": mem["units"]})
            return
        await _act_on_match(context, req, mem["txid"], mem["units"],
                            kind)

    await asyncio.gather(*[_one(r) for r in requests],
                         return_exceptions=True)


# --------------------------------------------------------------------------
# watcher scale state (section I): per-coin explorer backoff, the
# unmatched-deposit park, and the non-overlap scan lock.
# --------------------------------------------------------------------------
_coin_backoff = {}
_scan_lock = asyncio.Lock()

_SEEN_TX_TTL_S = 48 * 3600
_SEEN_TX_CAP = 300


def _coin_backed_off(coin_id, scanner):
    state = _coin_backoff.get((coin_id, scanner))
    return bool(state and int(time.time()) < state[1])


def _note_coin_failure(coin_id, scanner):
    """Explorer failure: back this coin off exponentially (45 s
    doubling to a 15 min cap) instead of re-hammering a struggling
    or rate-limiting explorer every 45 s pass. A manual Check-now
    scan bypasses the backoff. Keyed by (coin, scanner callable):
    the failure domain is THIS explorer binding — a different
    scanner for the same coin starts with a clean slate."""
    key = (coin_id, scanner)
    fails, _next = _coin_backoff.get(key, (0, 0))
    fails += 1
    delay = min(config.WATCH_BACKOFF_BASE_S * (2 ** (fails - 1)),
                config.WATCH_BACKOFF_MAX_S)
    _coin_backoff[key] = (fails, int(time.time()) + delay)


def _note_coin_success(coin_id, scanner):
    _coin_backoff.pop((coin_id, scanner), None)


def _parked_txs(coin_id, address):
    raw = store.kv_get(f"seentx:{coin_id}:{address}")
    if not raw:
        return []
    try:
        rows = json.loads(raw)
    except Exception:
        return []
    cutoff = int(time.time()) - _SEEN_TX_TTL_S
    return [r for r in rows if isinstance(r, dict) and r.get("txid")
            and int(r.get("ts") or 0) >= cutoff]


def _save_parked_txs(coin_id, address, rows):
    rows = rows[-_SEEN_TX_CAP:]
    store.kv_set(f"seentx:{coin_id}:{address}",
                 json.dumps(rows) if rows else "")


async def _scan_group(context, coin_id, address, reqs, manual=False,
                      deadline=None):
    """One coin+address group scan. Section I: groups run
    concurrently under the pass semaphore; the scanner is asked for
    a WIDE window (WATCH_SCAN_LIMIT, was the sections' newest-20
    default); deposits that match NOTHING are parked (kv seentx:*,
    48 h / 300 cap) and re-fed as EXACT-match candidates on later
    passes, so a deposit that scrolled past the window before its
    request existed is never silently dropped."""
    now = int(time.time())
    if deadline is not None and time.monotonic() > deadline:
        return  # soft pass budget spent: remaining groups next pass
    section, _dec = COIN_AUTO[coin_id]
    scanner = chainwatch.scan_fn(section)
    if scanner is None:
        return
    if not manual and _coin_backed_off(coin_id, scanner):
        return
    min_ts = min(r["created_ts"] for r in reqs)
    try:
        res = await scanner(address, min_ts,
                            limit=config.WATCH_SCAN_LIMIT)
    except Exception:
        log.warning("topup scan failed for %s", coin_id, exc_info=True)
        _note_coin_failure(coin_id, scanner)
        return
    if not res or not res.get("ok"):
        _note_coin_failure(coin_id, scanner)
        return  # explorer error: keep watching, never a verdict
    _note_coin_success(coin_id, scanner)
    # Re-feed parked deposits FIRST (they are the oldest money):
    # EXACT matches only — a parked tx never enters the underpaid
    # routing, whose group context may have changed since.
    parked_live = {e["txid"]: e for e in _parked_txs(coin_id, address)}
    park_dirty = False
    for txid, entry in list(parked_live.items()):
        units = int(entry.get("sat") or 0)
        if store.txid_claimed(txid):
            parked_live.pop(txid, None)
            park_dirty = True
            continue
        exact = next((r for r in reqs
                      if int(r["coin_units"]) == units), None)
        if exact is None:
            continue
        kind = ("exact" if exact["status"] == "open" else "late")
        state = await _tx_confirmation(coin_id, txid, address, units)
        if state == "confirmed":
            await _act_on_match(context, exact, txid, units, kind)
            parked_live.pop(txid, None)
            park_dirty = True
        elif state == "unconfirmed":
            _remember_unconfirmed(exact["id"], txid, units, kind)
            parked_live.pop(txid, None)
            park_dirty = True
        # unknown/gone read: keep it parked for a later pass
    open_reqs = [r for r in reqs if r["status"] == "open"]
    for tx in res.get("txs") or []:
        txid = str(tx.get("txid") or "")
        units = int(tx.get("sat") or 0)
        if not txid or units <= 0 or store.txid_claimed(txid):
            continue
        exact = next((r for r in reqs
                      if int(r["coin_units"]) == units), None)
        if exact is not None:
            kind = ("exact" if exact["status"] == "open"
                    else "late")
            state = await _tx_confirmation(coin_id, txid, address,
                                           units)
            if state == "confirmed":
                await _act_on_match(context, exact, txid, units,
                                    kind)
                if parked_live.pop(txid, None) is not None:
                    park_dirty = True
            elif state == "unconfirmed":
                _remember_unconfirmed(exact["id"], txid, units,
                                      kind)
                if parked_live.pop(txid, None) is not None:
                    park_dirty = True
            continue
        # Underpaid (wave 2.2-D): candidates are ALL open /
        # just-expired requests in this group the tx underpays —
        # the routing (tolerance auto-settle / ambiguity guard /
        # single review) is decided on the CONFIRMED tx by
        # _route_confirmed_under, never oldest-first up front.
        cands = [r for r in reqs
                 if r["status"] in ("open", "expired")
                 and units < int(r["coin_units"])]
        if cands:
            state = await _tx_confirmation(coin_id, txid, address,
                                           units)
            if state == "confirmed":
                await _route_confirmed_under(context, reqs, txid,
                                             units, tx)
                if parked_live.pop(txid, None) is not None:
                    park_dirty = True
            elif state == "unconfirmed":
                _remember_unconfirmed(cands[0]["id"], txid, units,
                                      "under2")
                if parked_live.pop(txid, None) is not None:
                    park_dirty = True
        else:
            # Matched NOTHING: park it (item 7) — a later request
            # (or a later pass after this one expires) may claim it.
            if txid not in parked_live:
                parked_live[txid] = {"txid": txid, "sat": units,
                                     "ts": now}
                park_dirty = True
    if park_dirty:
        _save_parked_txs(coin_id, address, list(parked_live.values()))
    for req in reqs:
        store.set_request_check(req["id"], now)


async def _scan_requests(context, requests, manual=False):
    """One watcher pass over the given requests: group by coin+address
    (one scan per group), settle CONFIRMED exact matches, route
    confirmed underpayments and late payments to ONE admin card each,
    expire stale opens. Unconfirmed matches are remembered and
    re-checked every pass (audit H1) — never settled at 0-conf.
    Section I: groups scan CONCURRENTLY (semaphore-bounded) under a
    soft pass budget; manual=True (Check now) bypasses per-coin
    backoff.

    Watcher-overlap decision (integration step D): requests for the
    four PaymentWatcher coins (LTC / USDT-BEP20 / ETH / SOL) are
    dropped from this pass entirely — the PaymentWatcher owns
    their matching, crediting, expiry, and DMs. Dropping them here
    also drops their remembered-tx re-checks and their expiry DMs,
    so one payment produces exactly one credit DM."""
    now = int(time.time())
    requests = [r for r in requests
                if not wiring.is_watcher_coin(r.get("coin"))]
    await _recheck_remembered(context, requests)
    groups = {}
    for req in requests:
        if req["coin"] not in COIN_AUTO:
            continue
        groups.setdefault((req["coin"], req["address"]), []).append(req)
    if groups:
        sem = asyncio.Semaphore(max(1, config.WATCH_GROUP_CONCURRENCY))
        deadline = time.monotonic() + config.WATCH_PASS_BUDGET_S

        async def _guarded(coin_id, address, reqs):
            async with sem:
                await _scan_group(context, coin_id, address, reqs,
                                  manual=manual, deadline=deadline)

        await asyncio.gather(
            *[_guarded(c, a, r) for (c, a), r in groups.items()],
            return_exceptions=True)
    for req in requests:
        if (req["status"] == "open" and req["expires_ts"] <= now
                and store.expire_topup_request(req["id"])):
            try:
                await context.bot.send_message(
                    req["user_id"],
                    f"{pe('hourglass', '⏳')} <b>Top-up request "
                    f"expired</b>\n\nYour {coin_label(req['coin'])} "
                    f"request for {fmt_usd(req['usd_cents'])} was not "
                    f"paid within 30 minutes and is closed. Start a "
                    f"new top-up any time.",
                    parse_mode=ParseMode.HTML)
            except Exception:
                pass
            # Owner alert (Phase 0.8 — expiry was user-only before).
            symbol, network = coin_info(req["coin"])
            lines = [
                f"{pe('profile', '👤')} User: "
                f"{_user_line(store.get_user(req['user_id']) or {})}",
                f"{pe(coin_slot(req['coin']), '🪙')} Coin: "
                f"{symbol} {network}",
                f"{pe('spent', '💵')} Amount: "
                f"{fmt_usd(req['usd_cents'])}",
            ]
            rich_text, plain_text = card_from_lines(
                f"{pe('hourglass', '⏳')} <b>Top-up request "
                f"expired</b>", lines)
            await alert_admins(context, "topups",
                               f"expired:{req['id']}", rich_text,
                               plain=plain_text)


def topup_reminder_parts(req):
    """(text, markup) for the abandoned top-up reminder: the amount
    and where to pay (deposit address for chain coins; Pay ID +
    memo for Binance Pay), plus [💳 Continue] re-opening THAT
    request's card."""
    markup = kb([[ibtn("💳 Continue", f"tu_open:{req['id']}",
                       slot="topup", style="primary")]])
    if req["coin"] == BINANCE_COIN_ID:
        text = (f"{pe('bn_binance', '🔶')} <b>Your Binance Pay "
                f"top-up is still waiting</b>\n\n"
                f"{pe('spent', '💵')} Amount: "
                f"<b>{fmt_usd(req['usd_cents'])}</b>\n"
                f"{pe('bn_card', '💳')} Pay ID: "
                f"<code>{html.escape(str(config.BINANCE_PAY_ID or ''))}</code>\n"
                f"{pe('bn_copy', '📋')} Memo: "
                f"<code>{html.escape(req['memo'] or '')}</code>\n\n"
                f"Pay with this exact memo and your balance is "
                f"credited automatically — or tap Continue to open "
                f"the top-up card again.")
        return text, markup
    symbol, network = coin_info(req["coin"])
    text = (f"{pe('hourglass', '⏳')} <b>Your top-up is still "
            f"waiting</b>\n\n"
            f"{pe('spent', '💵')} Amount: "
            f"<b>{fmt_usd(req['usd_cents'])}</b> in "
            f"<b>{html.escape(symbol)} {html.escape(network)}</b>\n"
            f"{pe('wallet', '👛')} Address:\n"
            f"<code>{html.escape(req['address'] or '')}</code>\n\n"
            f"If you already paid, we're still watching for it. "
            f"Otherwise tap Continue to pick it back up — the card "
            f"shows the exact amount to send.")
    return text, markup


async def topup_reminder_sweeper(context):
    """~5 min job: ONE reminder DM for a top-up the user started but
    never completed (created 30–90 min ago, never settled — see
    Store.stale_topup_requests for why open and just-expired count
    as one pending class, Binance Pay included: same table, same
    30-min TTL, same status machine, same late-payment routing).
    The kv flag topup_reminded:<id> is claimed BEFORE the send and
    released on failure: never more than one reminder per request,
    ever, and a transient failure can still retry inside the
    window. The request is re-read at send time — settled meanwhile
    means no reminder."""
    now = int(time.time())
    try:
        reqs = store.stale_topup_requests(now)
    except Exception:
        log.warning("topup reminder read failed", exc_info=True)
        return
    for req in reqs:
        if wiring.is_watcher_coin(req["coin"]):
            # PaymentWatcher-owned request: its 60-min expiry + DM
            # belong to the PaymentWatcher, never to this sweeper.
            continue
        flag = f"topup_reminded:{req['id']}"
        if store.kv_get(flag):
            continue
        fresh = store.get_topup_request(req["id"])
        if not fresh or fresh["status"] == "paid":
            continue
        if store.is_banned(fresh["user_id"]):
            continue
        store.kv_set(flag, str(now))
        text, markup = topup_reminder_parts(fresh)
        try:
            await context.bot.send_message(
                fresh["user_id"], text, reply_markup=markup,
                parse_mode=ParseMode.HTML)
        except Exception:
            store.kv_set(flag, "")
            log.warning("topup reminder failed for request %s",
                        req["id"])


async def tu_open_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """[💳 Continue] on an abandoned top-up reminder: re-open THAT
    request's card as a fresh message (the original card may be far
    up the chat). Ownership-checked; a request settled meanwhile
    gets an honest 'already credited' answer, never a stale card."""
    query = update.callback_query
    user_id = update.effective_user.id
    try:
        req_id = int(query.data.split(":", 1)[1])
    except (IndexError, ValueError):
        await query.answer("❌", show_alert=True)
        return
    req = store.get_topup_request(req_id)
    if not req or req["user_id"] != user_id:
        await query.answer("❌", show_alert=True)
        return
    if req["status"] == "paid":
        await query.answer("✅ This top-up was already credited.",
                           show_alert=True)
        return
    if (req["status"] == "expired"
            and req["expires_ts"] < int(time.time()) - 86400):
        # FIX (wave-3 verification): the late-payment routing window
        # closed a full day ago — re-rendering the live payment card
        # would invite a payment nobody is watching for anymore.
        await query.answer("⌛ This top-up has fully expired — "
                           "start a new top-up.", show_alert=True)
        return
    await query.answer()
    if req["coin"] == BINANCE_COIN_ID:
        text, plain, markup = binance_card_parts(req)
    else:
        text, plain, markup = auto_topup_card_parts(req)
    await rich.send_rich(context.bot, user_id, text, plain, markup)


async def topup_watcher(context):
    """45-second job: scans ONLY coins with open (or just-expired)
    requests. Section I: passes NEVER overlap — a pass still running
    (a slow explorer) makes this tick a no-op instead of stacking a
    second concurrent pass over the same requests; the manual
    Check-now scan shares the same lock."""
    if _scan_lock.locked():
        return
    async with _scan_lock:
        await _scan_requests(context, store.watchable_requests())
        await _scan_binance_requests(context)


async def topup_check_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """[Check now]: immediate scan for this one request + the card's
    status line edits in place."""
    query = update.callback_query
    user_id = update.effective_user.id
    try:
        req_id = int(query.data.split(":")[1])
    except Exception:
        await query.answer("❌", show_alert=True)
        return
    req = store.get_topup_request(req_id)
    if not req or req["user_id"] != user_id:
        await query.answer("❌", show_alert=True)
        return
    # Section I: a per-user cooldown + the shared scan lock — a
    # user hammering [Check now] (or tapping during a watcher pass)
    # must not stack explorer scans.
    cd_key = f"tupcheck_cd:{user_id}"
    if int(time.time()) - int(store.kv_get(cd_key) or 0) \
            < config.CHECKNOW_COOLDOWN_S:
        await query.answer("⏳ Checked just now — give it a few "
                           "seconds.", show_alert=True)
        return
    if _scan_lock.locked():
        await query.answer("⏳ A check is already running…")
        return
    store.kv_set(cd_key, str(int(time.time())))
    await query.answer("🔄")
    async with _scan_lock:
        await _scan_requests(context, [req], manual=True)
    req = store.get_topup_request(req_id) or req
    if req["status"] == "paid":
        top = {"id": req["id"], "user_id": req["user_id"],
               "coin": req["coin"], "amount_cents": req["usd_cents"]}
        text, _mk = topup_arrival_parts(
            top, True, store.get_balance(user_id))
        await _edit_topup_card(
            context, {"chat_id": query.message.chat_id,
                      "card_msg": query.message.message_id}, text)
        return
    rich_caption, plain_caption, markup = auto_topup_card_parts(
        req, last_check=req["last_check_ts"] or int(time.time()))
    await _edit_topup_card(
        context, {"chat_id": query.message.chat_id,
                  "card_msg": query.message.message_id},
        plain_caption)
    try:
        await query.message.edit_reply_markup(markup)
    except Exception:
        pass


async def _resolve_binance_sibling(req, txid):
    """Best-effort: the OTHER Binance id (order_id vs transaction_id)
    for a payment an admin is deciding on, looked up in the Pay
    history over the request's window. '' on ANY failure (rail
    unreachable, payment aged out, unexpected shape) — a failed
    lookup must never block or fail the admin's decision; the id
    already in hand is still claimed on its own, and the watcher's
    dual-id check covers the sibling if it is ever seen again."""
    try:
        if not binance_enabled():
            return ""
        start_ms = (int(req["created_ts"]) - 300) * 1000
        txs = await binance_pay.fetch_pay_transactions(
            start_ms, int(time.time() * 1000))
        if not txs:
            return ""
        for x in txs:
            if txid in (x["transaction_id"], x["order_id"]):
                other = (x["order_id"]
                         if x["transaction_id"] == txid
                         else x["transaction_id"])
                return other if other != txid else ""
    except Exception:
        pass
    return ""


async def topup_review_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Admin Confirm/Reject on an underpaid / late deposit card."""
    query = update.callback_query
    admin_id = update.effective_user.id
    if not is_admin(admin_id):
        await query.answer(t(lang_of(admin_id), "not_admin"),
                           show_alert=True)
        return
    parts = query.data.split(":")
    action = parts[0]
    try:
        req_id = int(parts[1])
    except (IndexError, ValueError):
        await query.answer("❌", show_alert=True)
        return
    # The txid never travels in callback_data (64-byte limit, H2) —
    # it was stored server-side when the card was built.
    txid = store.kv_get(f"topup_review_tx:{req_id}") or ""
    req = store.get_topup_request(req_id)
    if not req or not txid:
        await query.answer("❌", show_alert=True)
        return
    # Dual-ID fix (2026-11-29): a Binance decision claims BOTH of
    # the payment's ids. The sibling rides the card's alt slot; a
    # card built before it existed (or by a path that dropped it)
    # gets one best-effort lookup — failure changes nothing.
    alt = store.kv_get(f"topup_review_tx_alt:{req_id}") or ""
    if req["coin"] == BINANCE_COIN_ID and not alt:
        alt = await _resolve_binance_sibling(req, txid)
    also = (alt,) if alt else ()
    if action == "tuprev_ok":
        if not store.credit_request_manual(req_id, txid,
                                            also_claim=also):
            await query.answer("Already processed.", show_alert=True)
            # VERIFY L5: decided elsewhere — still free the slot
            # and surface any tx waiting behind this one.
            await _review_tx_release(context, req_id, txid)
            return
        await query.answer("✅")
        await _auto_topup_settled(context, req, txid)
    else:
        store.claim_txid_note(txid, req_id, also_claim=also)
        await query.answer("❌")
    try:
        await query.edit_message_text(
            (query.message.text or "") +
            f"\n\n{'✅ Credited' if action == 'tuprev_ok' else '❌ Rejected'}"
            f" by admin {admin_id}.")
    except Exception:
        pass
    # VERIFY L5: the decision frees the review slot; the next
    # pending tx for this request surfaces now (card or, when the
    # request is already paid, an extra-payment admin note).
    await _review_tx_release(context, req_id, txid)


async def topup_coin_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    await query.answer()
    user_id = update.effective_user.id
    lang = lang_of(user_id)
    coin = query.data.split(":", 1)[1]
    addr = pay_addresses().get(coin)
    if not addr:
        await show(update, t(lang, "topup_no_addr"), kb([back_home_row(lang)]))
        return
    symbol, network = coin_info(coin)
    store.set_state(user_id, "topup_amount",
                    {"coin": coin, "prompt_msg": query.message.message_id,
                     "chat_id": query.message.chat_id})
    # PaymentWatcher coins detect automatically too (coin_is_auto
    # is False for them only so the OLD watcher skips them — the
    # new PaymentWatcher still credits without proof).
    _auto = coin_is_auto(coin) or wiring.is_watcher_coin(coin)
    if _auto:
        mode_line = (f"{pe('bolt', '⚡')} Detected automatically — "
                     f"no proof needed.")
    else:
        mode_line = (f"{pe('pencil', '📝')} This coin is reviewed "
                     f"manually — you will send proof after paying.")
    text = (f"{pe(coin_slot(coin), '💳')} <b>{symbol} {network}"
            f" · ADD FUNDS</b>\n\n"
            f"<b>HOW MUCH WILL YOU SEND?</b>\n"
            f"Type the amount in USD (min ${usd_amount(topup_min_cents())}"
            f" · max ${usd_amount(topup_max_cents())}).\n\n{mode_line}")
    rows = []
    if not _auto:
        rows.append([ibtn("Any amount", f"topup_any:{coin}", slot="topup",
                          style="primary")])
    rows.append(cancel_row())
    await show(update, text, kb(rows))


async def topup_any_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    await query.answer()
    user_id = update.effective_user.id
    coin = query.data.split(":", 1)[1]
    if not pay_addresses().get(coin):
        await query.answer("❌", show_alert=True)
        return
    await _send_topup_card(update, context, coin, None,
                           delete_msg_id=query.message.message_id)


async def paid_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """[I Paid — Send Proof]: the journey card flips to its waiting-for-
    proof state (edited in place) and the proof state arms."""
    query = update.callback_query
    await query.answer()
    user_id = update.effective_user.id
    state, data = store.get_state(user_id)
    if state not in ("topup_card", "topup_proof"):
        return
    data = dict(data)
    data.setdefault("card_msg", query.message.message_id)
    data.setdefault("chat_id", query.message.chat_id)
    store.set_state(user_id, "topup_proof", data)
    symbol, network = coin_info(data["coin"])
    text = (f"{pe('amount', '💳')} <b>{symbol} {network} · ADD FUNDS</b>\n\n"
            f"{pe('hourglass', '⏳')} Now send your proof here — a "
            f"screenshot or the transaction hash.")
    await _edit_topup_card(context, data, text)


# --------------------------------------------------------------------------
# top-up admin decisions
# --------------------------------------------------------------------------
def topup_arrival_parts(top, approved, balance_cents=None, reason=""):
    """The user's arrival card for a top-up decision (rich DM, premium
    icons, blockquote body, [Open Wallet] button)."""
    symbol, network = coin_info(top["coin"])
    if approved:
        body = (f"+{fmt_usd(top['amount_cents'])} added\n"
                f"Method: {symbol} {network}\n"
                f"New balance: {fmt_usd(balance_cents or 0)}")
        text = (f"{pe('check', '✅')} <b>Top-up approved</b>\n\n"
                f"<blockquote>{body}</blockquote>")
    else:
        lines = [f"Amount: {fmt_usd(top['amount_cents'])}",
                 f"Method: {symbol} {network}"]
        if reason:
            lines.append(f"Reason: {html.escape(reason)}")
        text = (f"{pe('cross', '❌')} <b>Top-up rejected</b>\n\n"
                f"<blockquote>{chr(10).join(lines)}</blockquote>")
    markup = kb([[ibtn("Open Wallet", "nav:wallet", slot="wallet",
                       style="primary")]])
    return text, markup


async def _send_topup_arrival(context, top, approved, reason=""):
    """Send the arrival DM (exactly-once: callers invoke this only on the
    winning approve/reject transition) and close the journey card in
    place with the same result."""
    balance = store.get_balance(top["user_id"]) if approved else None
    text, markup = topup_arrival_parts(top, approved, balance, reason)
    try:
        await rich.send_rich(context.bot, top["user_id"], text, text, markup)
    except Exception:
        pass
    raw = store.get_setting(f"topup_card:{top['id']}") or ""
    chat_id, _, msg_id = raw.partition(":")
    if chat_id and msg_id:
        await _edit_topup_card(
            context, {"chat_id": int(chat_id), "card_msg": int(msg_id)},
            text)


async def _finalize_topup_reject(context, top, admin_id, reason):
    """The reject transition + all its side effects. Returns False when
    the top-up was already processed (exactly-once guard)."""
    if not store.reject_topup(top["id"]):
        return False
    await _send_topup_arrival(context, top, False, reason)
    body = (f"{pe('profile', '👤')} User: {_user_line(store.get_user(top['user_id']) or {})}\n"
            f"{pe('spent', '💵')} Amount: {fmt_usd(top['amount_cents'])}\n"
            f"{pe('money', '🪙')} Coin: {top['coin']}\n"
            f"{pe('settings', '🛠')} Decided by: admin {admin_id}")
    if reason:
        body += f"\n{pe('pencil', '📝')} Reason: {html.escape(reason)}"
    await alert_admins(
        context, "topups", f"no:{top['id']}",
        f"{pe('cross', '❌')} <b>Top-up rejected</b>\n\n"
        f"<blockquote>{body}</blockquote>", exclude=admin_id)
    return True


async def topup_decision_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    admin_id = update.effective_user.id
    if not is_admin(admin_id):
        await query.answer(t(lang_of(admin_id), "not_admin"), show_alert=True)
        return
    action, _, raw_id = query.data.partition(":")
    try:
        topup_id = int(raw_id)
    except ValueError:
        await query.answer("❌", show_alert=True)
        return
    top = store.get_topup(topup_id)
    if not top:
        await query.answer("❌", show_alert=True)
        return
    user_id = top["user_id"]
    ulang = lang_of(user_id)
    if action == "tup_ok":
        credited = store.approve_topup(topup_id)
        if not credited:
            await query.answer("Already processed.", show_alert=True)
            return
        await query.answer("✅")
        try:
            await query.edit_message_text(
                query.message.text + f"\n\n✅ Approved by admin {admin_id}.")
        except Exception:
            pass
        await _send_topup_arrival(context, top, True)
        # Public feed + owner alert (non-acting admins only), post-commit.
        await post_feed_topup(context, user_id, top["amount_cents"],
                              f"{top['coin']} Deposit", str(topup_id),
                              coin_id=top["coin"])
        lines = [
            f"{pe('profile', '👤')} User: "
            f"{_user_line(store.get_user(user_id) or {})}",
            f"{pe('spent', '💵')} Amount: {fmt_usd(top['amount_cents'])}",
            f"{pe(coin_slot(top['coin']), '🪙')} Coin: {top['coin']}",
            f"{pe('wallet', '👛')} Balance after: "
            f"{fmt_usd(store.get_balance(user_id))}",
            f"{pe('settings', '🛠')} Decided by: admin {admin_id}",
        ]
        rich_text, plain_text = card_from_lines(
            f"{pe('check', '✅')} <b>Top-up approved</b>", lines)
        await alert_admins(
            context, "topups", f"ok:{topup_id}", rich_text,
            exclude=admin_id, plain=plain_text)
    elif action == "tup_no":
        if top["status"] != "pending":
            await query.answer("Already processed.", show_alert=True)
            return
        # Ask for an optional reason first (it rides the user's card).
        store.set_state(admin_id, "adm_topup_reason", {"tid": topup_id})
        rows = [[btn("⏭ Reject without a reason", f"tup_no2:{topup_id}")]]
        try:
            await query.edit_message_text(
                query.message.text +
                "\n\n📝 Send a rejection reason (it will be shown to the "
                "user), or skip:",
                reply_markup=kb(rows))
        except Exception:
            pass
        await query.answer("📝")
    else:  # tup_no2 — reject without a reason
        done = await _finalize_topup_reject(context, top, admin_id, "")
        if not done:
            await query.answer("Already processed.", show_alert=True)
            return
        await query.answer("❌")
        try:
            await query.edit_message_text(
                query.message.text + f"\n\n❌ Rejected by admin {admin_id}.")
        except Exception:
            pass


async def notify_admins_topup(context, user, top, proof_photo_id=None):
    """Send the proof + an Approve/Reject control message to every admin.
    This card IS the owner alert for a top-up request (Settings -> Alerts
    toggle applies)."""
    if not alert_enabled("topups"):
        return
    lines = ["💰 <b>New top-up request</b>",
             f"User: {html.escape(user.full_name or '')} "
             f"(<code>{top['user_id']}</code>)",
             f"{pe(coin_slot(top['coin']), '🪙')} Coin: {top['coin']}",
             f"Amount: <b>{fmt_usd(top['amount_cents'])}</b>",
             f"Top-up ID: {top['id']}"]
    if not proof_photo_id and top["proof"]:
        lines.append(f"Proof: {html.escape(top['proof'])}")
    markup = kb([[btn("✅ Approve", f"tup_ok:{top['id']}"),
                  btn("❌ Reject", f"tup_no:{top['id']}")]])
    for admin_id in all_admin_ids():
        try:
            if proof_photo_id:
                await context.bot.send_photo(admin_id, proof_photo_id,
                                             caption="\n".join(lines),
                                             parse_mode=ParseMode.HTML)
                await context.bot.send_message(
                    admin_id, "👆 Review the proof above, then decide:",
                    reply_markup=markup)
            else:
                await context.bot.send_message(admin_id, "\n".join(lines),
                                               reply_markup=markup,
                                               parse_mode=ParseMode.HTML)
        except Exception:
            log.warning("could not notify admin %s about top-up %s", admin_id, top["id"])


# --------------------------------------------------------------------------
# support tickets (user <-> admin relay)
# --------------------------------------------------------------------------
async def forward_ticket_to_admins(context, user, ticket, text, photo_id, created):
    # This relay card IS the owner alert for ticket activity (toggleable).
    if not alert_enabled("tickets"):
        return
    tag = "🆕 NEW" if created else "💬"
    priority = store.user_tier(ticket["user_id"])["priority"]
    # Audit M4: the user's name and message are USER-CONTROLLED and
    # this card is parsed as HTML — both are escaped so a ticket
    # containing '<b>' or a bare '<' reaches admins as literal text,
    # never as markup (or a failed send).
    lines = [f"{tag} <b>Support ticket #{ticket['id']}</b>"
             + (" ⚡ PRIORITY" if priority else ""),
             f"User: {html.escape(user.full_name or '')} "
             f"(<code>{ticket['user_id']}</code>)",
             f"Status: {ticket['status']}"]
    if text:
        lines.append("")
        lines.append(html.escape(text))
    markup = kb([[btn("✏️ Reply", f"adm:ticket_reply:{ticket['id']}"),
                  btn("🔒 Close", f"adm:ticket_close:{ticket['id']}")]])
    for admin_id in all_admin_ids():
        try:
            if photo_id:
                await context.bot.send_photo(admin_id, photo_id,
                                             caption="\n".join(lines),
                                             parse_mode=ParseMode.HTML)
                await context.bot.send_message(
                    admin_id, "👆 Ticket above — reply or close:",
                    reply_markup=markup)
            else:
                await context.bot.send_message(admin_id, "\n".join(lines),
                                               reply_markup=markup,
                                               parse_mode=ParseMode.HTML)
        except Exception:
            log.warning("could not forward ticket %s to admin %s", ticket["id"], admin_id)


async def handle_support_message(update, context, text, photo_id=None):
    user = update.effective_user
    user_id = user.id
    lang = lang_of(user_id)
    if not support_enabled():
        await show(update, t(lang, "support_off"), kb([back_home_row(lang)]))
        store.clear_state(user_id)
        return
    ticket, created = store.user_ticket_message(user_id, text or "",
                                                photo_id or "")
    await show(update, t(lang, "support_sent", tid=ticket["id"]),
               kb([back_home_row(lang)]))
    await forward_ticket_to_admins(context, user, ticket, text, photo_id, created)


async def sup_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """User-side ticket callbacks (currently: close own ticket)."""
    query = update.callback_query
    user_id = update.effective_user.id
    lang = lang_of(user_id)
    action, _, raw = query.data.partition(":")
    if action == "sup_uclose":
        try:
            ticket = store.get_ticket(int(raw))
        except ValueError:
            ticket = None
        if not ticket or ticket["user_id"] != user_id:
            await query.answer("❌", show_alert=True)
            return
        if store.close_ticket(ticket["id"]):
            await query.answer("🔒")
            store.clear_state(user_id)
            await show(update, t(lang, "support_you_closed", tid=ticket["id"]),
                       kb([back_home_row(lang)]))
            for admin_id in all_admin_ids():
                try:
                    await context.bot.send_message(
                        admin_id, f"🔒 Ticket #{ticket['id']} closed by the user.")
                except Exception:
                    pass
        else:
            await query.answer("Already closed.", show_alert=True)


# --------------------------------------------------------------------------
# broadcast (admin messaging)
# --------------------------------------------------------------------------
_BC_KIND_LABELS = {
    "text": "Text", "photo": "Photo", "video": "Video",
    "animation": "GIF / animation", "sticker": "Sticker",
    "voice": "Voice message", "audio": "Audio", "document": "File",
    "video_note": "Video note",
}


def _entity_user_dict(user):
    """JSON-safe snapshot of a text_mention entity's user — the fields
    the Bot API needs to rebuild the mention on re-send (id identifies
    the user; first_name is what clients render). Accepts a PTB User,
    a plain dict (PTB to_dict output) or any attribute carrier."""
    if user is None:
        return None
    if isinstance(user, dict):
        uid = user.get("id")
        first = user.get("first_name") or ""
        is_bot = bool(user.get("is_bot", False))
        username = user.get("username")
        last = user.get("last_name")
    else:
        uid = getattr(user, "id", None)
        first = getattr(user, "first_name", "") or ""
        is_bot = bool(getattr(user, "is_bot", False))
        username = getattr(user, "username", None)
        last = getattr(user, "last_name", None)
    if uid is None:
        return None
    out = {"id": int(uid), "first_name": str(first), "is_bot": is_bot}
    if username:
        out["username"] = str(username)
    if last:
        out["last_name"] = str(last)
    return out


def _entities_to_dicts(entities):
    """Serialise PTB MessageEntity objects to plain dicts (JSON-safe for
    the states table). type/offset/length/custom_emoji_id are preserved
    EXACTLY, so a text carrying premium custom-emoji entities round-trips
    byte+entity identical (fleet verbatim law). A text_mention entity's
    user rides along too (FIX, wave-3 verification): without it the
    mention cannot be rebuilt on re-send and silently degrades to
    plain text."""
    out = []
    for e in entities or []:
        if hasattr(e, "to_dict"):
            d = dict(e.to_dict())
        elif isinstance(e, dict):
            d = dict(e)
        else:
            d = {"type": str(getattr(e, "type", "")),
                 "offset": int(getattr(e, "offset", 0) or 0),
                 "length": int(getattr(e, "length", 0) or 0)}
            for key in ("custom_emoji_id", "url", "language"):
                val = getattr(e, key, None)
                if val:
                    d[key] = val
        user = _entity_user_dict(
            d.get("user") or getattr(e, "user", None))
        if user:
            d["user"] = user
        else:
            d.pop("user", None)
        out.append(d)
    return out


def _entities_from_dicts(dicts):
    """Rebuild PTB MessageEntity objects from stored dicts."""
    from telegram import MessageEntity, User
    out = []
    for d in dicts or []:
        kw = {}
        for key in ("url", "language", "custom_emoji_id"):
            if d.get(key):
                kw[key] = d[key]
        user = _entity_user_dict(d.get("user"))
        if user:
            kw["user"] = User(id=user["id"],
                              first_name=user["first_name"],
                              is_bot=user["is_bot"],
                              username=user.get("username"),
                              last_name=user.get("last_name"))
        out.append(MessageEntity(type=d.get("type", "bold"),
                                 offset=int(d.get("offset", 0)),
                                 length=int(d.get("length", 0)), **kw))
    return out


def capture_broadcast_content(message):
    """Build the stored broadcast descriptor from ANY admin message —
    text (entities preserved), photo, video, animation/GIF, sticker,
    voice, audio, document/file or video note; None for anything else.
    The source chat/message ids ride along so delivery can use
    copyMessage — the most faithful channel (premium entities and media
    arrive exactly as sent); file_id + caption + entities are stored as
    the per-type re-send fallback."""
    desc = {"kind": None,
            "from_chat_id": getattr(message, "chat_id", None),
            "message_id": getattr(message, "message_id", None),
            "file_id": None, "text": "", "entities": [],
            "caption": "", "caption_entities": []}
    caption = getattr(message, "caption", None) or ""
    cap_entities = _entities_to_dicts(
        getattr(message, "caption_entities", None))

    def _media(kind, holder):
        if holder is None:
            return False
        desc["kind"] = kind
        desc["file_id"] = getattr(holder, "file_id", None)
        desc["caption"] = caption
        desc["caption_entities"] = cap_entities
        return True

    if getattr(message, "text", None):
        desc["kind"] = "text"
        desc["text"] = message.text
        desc["entities"] = _entities_to_dicts(
            getattr(message, "entities", None))
    elif getattr(message, "photo", None):
        _media("photo", message.photo[-1])
    elif getattr(message, "video", None):
        _media("video", message.video)
    elif getattr(message, "animation", None):
        _media("animation", message.animation)
    elif getattr(message, "sticker", None):
        _media("sticker", message.sticker)
    elif getattr(message, "voice", None):
        _media("voice", message.voice)
    elif getattr(message, "audio", None):
        _media("audio", message.audio)
    elif getattr(message, "document", None):
        _media("document", message.document)
    elif getattr(message, "video_note", None):
        _media("video_note", message.video_note)
    else:
        return None
    return desc


async def _bc_resend(bot, uid, desc):
    """Per-type re-send fallback: stored file_id + caption + entities.
    Forbidden is converted to fanout.BlockedError for the accounting."""
    kind = desc.get("kind")
    fid = desc.get("file_id")
    cap = desc.get("caption") or None
    cap_ent = _entities_from_dicts(desc.get("caption_entities")) or None
    try:
        if kind == "text":
            await bot.send_message(
                uid, desc.get("text") or "",
                entities=_entities_from_dicts(desc.get("entities")) or None)
        elif kind == "photo":
            await bot.send_photo(uid, fid, caption=cap,
                                 caption_entities=cap_ent)
        elif kind == "video":
            await bot.send_video(uid, fid, caption=cap,
                                 caption_entities=cap_ent)
        elif kind == "animation":
            await bot.send_animation(uid, fid, caption=cap,
                                     caption_entities=cap_ent)
        elif kind == "document":
            await bot.send_document(uid, fid, caption=cap,
                                    caption_entities=cap_ent)
        elif kind == "audio":
            await bot.send_audio(uid, fid, caption=cap,
                                 caption_entities=cap_ent)
        elif kind == "voice":
            await bot.send_voice(uid, fid)
        elif kind == "sticker":
            await bot.send_sticker(uid, fid)
        elif kind == "video_note":
            await bot.send_video_note(uid, fid)
        else:
            raise ValueError(f"unknown broadcast kind {kind!r}")
    except Forbidden:
        raise fanout.BlockedError


def broadcast_content_sender(bot, desc):
    """fanout send_one for a captured descriptor: copyMessage first
    (premium entities + media preserved exactly as the admin sent them);
    a non-Forbidden copy failure falls back to the per-type re-send."""
    async def send_one(uid):
        try:
            if desc.get("from_chat_id") is not None and desc.get("message_id"):
                await bot.copy_message(chat_id=uid,
                                       from_chat_id=desc["from_chat_id"],
                                       message_id=desc["message_id"])
                return
            raise RuntimeError("no source message to copy")
        except Forbidden:
            raise fanout.BlockedError
        except fanout.BlockedError:
            raise
        except Exception:
            await _bc_resend(bot, uid, desc)
    return send_one


async def _bc_show_preview(update, context, desc):
    """Preview = the admin sees EXACTLY what recipients will get: the
    content itself copied into his chat, then a control card with the
    recipient count + Confirm/Cancel."""
    admin_id = update.effective_user.id
    store.set_state(admin_id, "adm_bc_preview", {"content": desc})
    recipients = store.all_user_ids(non_banned_only=True)
    try:
        await context.bot.copy_message(chat_id=admin_id,
                                       from_chat_id=desc["from_chat_id"],
                                       message_id=desc["message_id"])
    except Exception:
        try:
            await _bc_resend(context.bot, admin_id, desc)
        except Exception:
            pass
    kind = _BC_KIND_LABELS.get(desc.get("kind"), "Content")
    rows = [[btn("✅ Send to all", "adm:bc_confirm"),
             btn("❌ Cancel", "adm:bc_cancel")],
            [btn("🕒 Schedule", "adm:bcs_fresh"),
             btn("🗂 Save as template", "adm:bct_save")]]
    await context.bot.send_message(
        admin_id,
        f"📣 <b>Preview</b> — the message above is exactly what "
        f"<b>{len(recipients)}</b> users will receive.\nType: {kind}",
        reply_markup=kb(rows), parse_mode=ParseMode.HTML)


async def _bc_capture(update, context):
    """adm_bc_content state: capture ANY message type as the broadcast."""
    desc = capture_broadcast_content(update.message)
    if desc is None:
        await show(update, "That message type can't be broadcast — send "
                           "text, a photo, video, GIF, sticker, voice, "
                           "audio, a file or a video note.")
        return
    await _bc_show_preview(update, context, desc)


async def run_broadcast(update, context, content):
    """Fan out to all non-banned users; ONE progress message edited in
    place. `content` is a captured descriptor (capture_broadcast_content);
    a legacy (text, photo_id) pair is still accepted."""
    admin_id = update.effective_user.id
    lang = lang_of(admin_id)
    en = lang == "en"
    if isinstance(content, tuple):
        text, photo_id = content
        if photo_id:
            content = {"kind": "photo", "file_id": photo_id,
                       "from_chat_id": None, "message_id": None,
                       "caption": text or "", "caption_entities": []}
        else:
            content = {"kind": "text", "text": text or "", "entities": [],
                       "from_chat_id": None, "message_id": None}
    recipients = store.all_user_ids(non_banned_only=True)
    progress = await context.bot.send_message(
        admin_id, f"📣 Broadcasting… 0/{len(recipients)}")
    send_one = broadcast_content_sender(context.bot, content)

    async def on_progress(sent, failed, blocked, done, total):
        try:
            await progress.edit_text(
                f"📣 Broadcasting… {done}/{total}\n"
                f"✅ {sent} · ❌ {failed} · 🚫 {blocked}")
        except Exception:
            pass

    result = await fanout.broadcast_send(recipients, send_one,
                                         progress_every=20, on_progress=on_progress)
    final = (f"📣 <b>Broadcast done</b>\n\n✅ Sent: {result['sent']}\n"
             f"❌ Failed: {result['failed']}\n🚫 Blocked: {result['blocked']}\n"
             f"👥 Total: {result['total']}" if en else
             f"📣 <b>انتهى الإرسال الجماعي</b>\n\n✅ أُرسل: {result['sent']}\n"
             f"❌ فشل: {result['failed']}\n🚫 محظور: {result['blocked']}\n"
             f"👥 المجموع: {result['total']}")
    try:
        await progress.edit_text(final, parse_mode=ParseMode.HTML)
    except Exception:
        await context.bot.send_message(admin_id, final, parse_mode=ParseMode.HTML)


# --------------------------------------------------------------------------
# scheduled broadcasts + saved templates (wave 3, board item 9)
# --------------------------------------------------------------------------
def _bc_payload_from_desc(desc):
    """(body_text, entities_json, photo_file_id) for storage from a
    captured broadcast descriptor — TEXT and PHOTO only: those are
    the kinds a stored payload can replay verbatim at any later time
    (text + entities re-attach exactly; a photo re-sends by file_id
    with its caption + caption entities). Other media kinds stay
    immediate-broadcast-only. None when unsupported."""
    if not desc:
        return None
    kind = desc.get("kind")
    if kind == "text":
        return (desc.get("text") or "",
                json.dumps(desc.get("entities") or []), "")
    if kind == "photo":
        return (desc.get("caption") or "",
                json.dumps(desc.get("caption_entities") or []),
                desc.get("file_id") or "")
    return None


def _bc_desc_from_payload(body_text, entities_json, photo_file_id):
    """Rebuild a broadcast descriptor from a stored template/job
    payload. The entities JSON is parsed back into the exact entity
    dicts captured at authoring time (verbatim law)."""
    try:
        entities = json.loads(entities_json or "[]")
    except Exception:
        entities = []
    if not isinstance(entities, list):
        entities = []
    if photo_file_id:
        return {"kind": "photo", "file_id": photo_file_id,
                "from_chat_id": None, "message_id": None,
                "caption": body_text or "",
                "caption_entities": entities,
                "text": "", "entities": []}
    return {"kind": "text", "text": body_text or "",
            "entities": entities, "from_chat_id": None,
            "message_id": None, "file_id": None, "caption": "",
            "caption_entities": []}


def _parse_schedule_when(text, now=None):
    """Parse a schedule time: a bare number = hours from now
    ('5', '0.5'); 'YYYY-MM-DD HH:MM' = an absolute UTC time.
    Returns a unix ts, or None when unparseable."""
    now = int(now if now is not None else time.time())
    s = (text or "").strip()
    if not s:
        return None
    try:
        return now + int(float(s) * 3600)
    except ValueError:
        pass
    try:
        dt = datetime.strptime(s, "%Y-%m-%d %H:%M")
    except ValueError:
        return None
    return int(dt.replace(tzinfo=timezone.utc).timestamp())


def _bc_schedule_parts(label):
    """(text, markup) for the schedule-time picker; the payload /
    template choice rides in the admin's adm_bcs state."""
    rows = [[btn("In 1h", "adm:bcs_in:1"),
             btn("In 3h", "adm:bcs_in:3"),
             btn("In 6h", "adm:bcs_in:6")],
            [btn("In 12h", "adm:bcs_in:12"),
             btn("In 24h", "adm:bcs_in:24"),
             btn("✏️ Custom", "adm:bcs_custom")],
            [btn("⬅️ Back", "adm:broadcast")]]
    return (f"🕒 <b>Schedule broadcast</b>\n\n{label}\n\n"
            f"When should it go out?", kb(rows))


async def _bc_create_job_from_state(update, context, sdata, send_ts):
    """Create the scheduled job from the adm_bcs state (template id
    or staged payload snapshot) and confirm to the admin."""
    admin_id = update.effective_user.id
    tid = sdata.get("template_id")
    if tid:
        tpl = store.get_broadcast_template(tid)
        if not tpl:
            await show(update, "That template is gone.",
                       kb([[btn("⬅️ Back", "adm:broadcast")]]))
            return
        body = tpl["body_text"]
        entities_json = tpl["entities_json"]
        photo = tpl["photo_file_id"] or ""
    else:
        body, entities_json, photo = sdata.get("payload") or ("", "[]", "")
    job_id = store.create_broadcast_job(tid, body, entities_json,
                                        photo, send_ts, admin_id)
    store.clear_state(admin_id)
    when = time.strftime("%Y-%m-%d %H:%M UTC", time.gmtime(send_ts))
    await show(update,
               f"🕒 <b>Broadcast scheduled</b> (#{job_id})\n"
               f"It goes out at <b>{when}</b>.",
               kb([[btn("🕒 Scheduled", "adm:bcj_list")],
                   [btn("⬅️ Back", "adm:broadcast")]]))


# Job ids whose fanout is running in THIS process right now. The
# recovery pass below treats any OTHER 'sending' row as stranded:
# its claimant died (restart / crash) before finishing. Single-bot
# topology + APScheduler max_instances=1 make this exact — a live
# fanout is always registered here before it starts sending.
_BC_ACTIVE_JOBS = set()


async def _bc_recover_stranded(context):
    """Requeue broadcast jobs stranded in 'sending' (FIX, wave-3
    verification: claim moved pending -> sending and nothing ever
    looked at 'sending' again, so one crash stranded a job forever).
    TRADE-OFF, made visible to the creating admin on every resume:
    there is no per-user delivery record, so a resumed job re-sends
    to EVERYONE — users the dead fanout already reached may receive
    a duplicate. The alternative (silently dropping the job) loses
    the broadcast entirely; the admin note keeps the cost honest."""
    try:
        stuck = store.sending_broadcast_jobs()
    except Exception:
        log.warning("broadcast recovery read failed", exc_info=True)
        return
    for job in stuck:
        if job["id"] in _BC_ACTIVE_JOBS:
            continue
        if not store.requeue_broadcast_job(job["id"]):
            continue
        log.warning("broadcast job %s was stranded in 'sending'; "
                    "requeued", job["id"])
        admin_id = job["created_by"]
        if admin_id:
            try:
                await context.bot.send_message(
                    admin_id,
                    f"⚠️ <b>Scheduled broadcast resumed</b> "
                    f"(#{job['id']})\n\n"
                    f"It was interrupted mid-send and has been "
                    f"re-queued — it will go out again in full. "
                    f"Users who already received it may get a "
                    f"duplicate.",
                    parse_mode=ParseMode.HTML)
            except Exception:
                pass


async def broadcast_scheduler(context):
    """~30 s job: fan out every due broadcast job. Each job is
    CLAIMED first (pending -> sending, atomic in the store), so it
    is sent exactly once even across restarts and overlapping ticks.
    Delivery replays the stored payload through the same sender the
    immediate broadcast uses (entities byte-for-byte; the app's
    pacing rate limiter governs the API rate). Counts are recorded
    on the job and the creating admin gets a completion card.
    A recovery pass first requeues any job stranded in 'sending'
    by a dead claimant (see _bc_recover_stranded)."""
    await _bc_recover_stranded(context)
    try:
        due = store.due_broadcast_jobs(int(time.time()))
    except Exception:
        log.warning("broadcast scheduler read failed", exc_info=True)
        return
    for job in due:
        if not store.claim_broadcast_job(job["id"]):
            continue
        _BC_ACTIVE_JOBS.add(job["id"])
        try:
            desc = _bc_desc_from_payload(job["body_text"],
                                         job["entities_json"],
                                         job["photo_file_id"])
            recipients = store.all_user_ids(non_banned_only=True)
            send_one = broadcast_content_sender(context.bot, desc)
            try:
                result = await fanout.broadcast_send(
                    recipients, send_one, progress_every=50)
            except Exception:
                log.warning("scheduled broadcast %s fanout failed",
                            job["id"], exc_info=True)
                result = {"sent": 0, "failed": len(recipients),
                          "blocked": 0, "total": len(recipients)}
            delivered = int(result["sent"])
            failed = int(result["failed"]) + int(result["blocked"])
            finished = store.finish_broadcast_job(job["id"],
                                                  delivered, failed)
        finally:
            _BC_ACTIVE_JOBS.discard(job["id"])
        if not finished:
            # Cancelled mid-fanout by an admin: the terminal state
            # stands and no completion card is sent.
            log.warning("broadcast job %s was cancelled mid-fanout; "
                        "completion not recorded", job["id"])
            continue
        admin_id = job["created_by"]
        if admin_id:
            try:
                await context.bot.send_message(
                    admin_id,
                    f"📣 <b>Scheduled broadcast sent</b> "
                    f"(#{job['id']})\n\n"
                    f"✅ Delivered: {delivered}\n"
                    f"❌ Failed: {failed}\n"
                    f"👥 Total: {result['total']}",
                    parse_mode=ParseMode.HTML)
            except Exception:
                pass


async def _bct_capture(update, context):
    """adm_bct_content state: capture a text/photo message as a
    template body. The text and its premium-emoji entities are
    stored EXACTLY as authored (verbatim law); other media kinds
    get an honest refusal."""
    admin_id = update.effective_user.id
    state, data = store.get_state(admin_id)
    desc = capture_broadcast_content(update.message)
    payload = _bc_payload_from_desc(desc) if desc else None
    if payload is None:
        await show(update, "Templates hold text or a photo with a "
                           "caption — send one of those.")
        return
    body, entities_json, photo = payload
    store.create_broadcast_template(data.get("name") or "Template",
                                    body, entities_json, photo,
                                    admin_id)
    store.clear_state(admin_id)
    await show(update, "🗂 <b>Template saved.</b>",
               kb([[btn("🗂 Templates", "adm:bct_list")],
                   [btn("⬅️ Back", "adm:broadcast")]]))


# --------------------------------------------------------------------------
# smart bulk stock scan (parse -> preview -> confirm; nothing written early)
# --------------------------------------------------------------------------
def _is_mail_field_line(line):
    return bool(_MAIL_LABEL_RE.match(line or ""))


def _split_candidates(text):
    """Split raw stock text into (start_line, item_text) candidates.
    Input WITH blank lines is block mode (blank-separated blocks are the
    items); input WITHOUT blank lines is line mode (one item per line) —
    except that consecutive mail-field lines always group into ONE
    mailpass item, with or without separators."""
    lines = str(text or "").splitlines()
    has_blanks = any(not line.strip() for line in lines)
    candidates = []
    if has_blanks:
        block, start = [], 0
        for idx, raw in enumerate(lines, 1):
            if not raw.strip():
                if block:
                    candidates.append((start, "\n".join(block)))
                    block = []
                continue
            if not block:
                start = idx
            block.append(raw.rstrip())
        if block:
            candidates.append((start, "\n".join(block)))
        return candidates
    idx = 0
    while idx < len(lines):
        raw = lines[idx]
        if not raw.strip():
            idx += 1
            continue
        if _is_mail_field_line(raw):
            buf = []
            j = idx
            while (j < len(lines) and lines[j].strip()
                   and _is_mail_field_line(lines[j])):
                buf.append(lines[j].rstrip())
                j += 1
            candidates.append((idx + 1, "\n".join(buf)))
            idx = j
        else:
            candidates.append((idx + 1, raw.strip()))
            idx += 1
    return candidates


def _detect_item_type(item_text):
    """Scanner type detection (owner live bug 2026-11-28: a one-line
    'email:password' item was misdetected as code). Order is load-bearing:
      1. link — http/https URL FIRST, so an email-shaped URL never flips;
      2. mailpass — a one-line 'email<:|>secret' (split_mailpass_line,
         the delivery renderer's own split, plus an '@' requirement), or
         a labelled Email:/Password: block;
      3. code — everything else (a ':' with NO '@' stays code)."""
    lines = [line for line in item_text.splitlines() if line.strip()]
    if len(lines) == 1:
        s = lines[0].strip()
        if s.startswith(("http://", "https://")):
            return "link"
        pair = split_mailpass_line(s)
        if pair and "@" in pair[0]:
            return "mailpass"
    if any(_is_mail_field_line(line) for line in lines):
        return "mailpass"
    return "code"


# One email:pass pair inside a larger line (Smart Clean glued split).
_PAIR_RE = re.compile(r"([A-Za-z0-9._%+\-]+@[A-Za-z0-9.\-]+\.[A-Za-z]{2,})"
                      r"\s*[:|]\s*(\S+)")
# Mailpass separator spacing: 'email : secret' / 'email | secret'.
_SEP_FIX_RE = re.compile(r"^(\S+@\S+?)\s*[:|]\s*(.+)$")


def clean_stock_text(text):
    """Smart Clean (owner 2026-11-28): a RULES-BASED pre-scan
    normalisation of the admin's pasted stock — pure local string rules,
    the text NEVER leaves the bot. Returns (cleaned_text, report) with
    report = {"counts": {split, separators, unwrapped, labels},
    "changes": [(before, after), ...]}. Per line: CRLF/CR -> LF; trim;
    strip a wrapping pair of quotes/backticks; canonicalise messy mail
    labels ('email :', 'MAIL ACCESS:'); split a glued line holding two
    email:pass pairs into two items; canonicalise mailpass separator
    spacing to 'email:secret'. Blank lines (block separators) survive."""
    counts = {"split": 0, "separators": 0, "unwrapped": 0, "labels": 0}
    changes = []
    raw = str(text or "").replace("\r\n", "\n").replace("\r", "\n")
    out_lines = []
    for raw_line in raw.split("\n"):
        line = raw_line.strip()
        if not line:
            out_lines.append("")
            continue
        original = line
        # Wrapping quotes/backticks (only a matching outer pair, and
        # only when the quote char does not recur inside the token).
        if (len(line) >= 2 and line[0] == line[-1]
                and line[0] in ('"', '`') and line[0] not in line[1:-1]):
            line = line[1:-1].strip()
            counts["unwrapped"] += 1
        # Messy mail labels -> canonical 'Email:' / 'Password:' / …
        m = _MAIL_LABEL_RE.match(line)
        if m:
            key = re.sub(r"\s+", " ", m.group(1).lower())
            fixed = (f"{_MAIL_LABEL_CANON[key]}: "
                     f"{line[m.end():].strip()}")
            if fixed != line:
                counts["labels"] += 1
                changes.append((original, fixed))
            elif line != original:
                changes.append((original, fixed))
            out_lines.append(fixed)
            continue
        # A leading list number on a one-line pair ("2. a@b:pw") —
        # strip it so the pair parses (and is stored) canonically.
        if "@" in line:
            stripped = _strip_list_number(line)
            if stripped != line:
                counts["labels"] += 1
                changes.append((original, stripped))
                line = stripped
        # Glued line: two (or more) email:pass pairs covering the line.
        matches = list(_PAIR_RE.finditer(line))
        if (len(matches) >= 2
                and not _PAIR_RE.sub("", line).strip(" \t,;")):
            items = [f"{mm.group(1)}:{mm.group(2)}" for mm in matches]
            counts["split"] += 1
            changes.append((original, " + ".join(items)))
            out_lines.extend(items)
            continue
        # Mailpass separator spacing -> canonical 'email:secret'.
        m = _SEP_FIX_RE.match(line)
        if m and "://" not in line:
            fixed = f"{m.group(1)}:{m.group(2).strip()}"
            if fixed != line:
                counts["separators"] += 1
                changes.append((original, fixed))
            elif line != original:
                changes.append((original, fixed))
            out_lines.append(fixed)
            continue
        if line != original:
            changes.append((original, line))
        out_lines.append(line)
    return "\n".join(out_lines), {"counts": counts, "changes": changes}


def detect_batch_kind(text):
    """The delivery kind a pasted batch LOOKS like (Phase 0.7 surface
    6): the majority per-item detection; mailpass wins ties (a
    labelled block in the paste is the strongest signal), then link."""
    counts = {}
    for _start, item in _split_candidates(text):
        if item.strip():
            kind = _detect_item_type(item)
            counts[kind] = counts.get(kind, 0) + 1
    if not counts:
        return "code"
    return max(counts,
               key=lambda k: (counts[k], k == "mailpass", k == "link"))


def _merge_prose_candidates(candidates, dtype):
    """Bulk parity (owner 2026-11-28): free-text instruction lines
    following a labelled mailpass block are that item's instructions
    — never separate code items or skipped lines. A candidate counts
    as prose when it carries no mail labels and does not itself
    detect as a link / one-line mailpass. Non-mailpass kinds pass
    through untouched."""
    if dtype != "mailpass":
        return candidates
    merged = []
    for start, item in candidates:
        if (merged
                and any(_is_mail_field_line(l)
                        for l in merged[-1][1].splitlines())
                and not any(_is_mail_field_line(l)
                            for l in item.splitlines())
                and _detect_item_type(item) == "code"):
            prev_start, prev = merged[-1]
            merged[-1] = (prev_start, prev + "\n\n" + item.strip())
        else:
            merged.append((start, item))
    return merged


def _mailpass_cred_key(item):
    """The credential identity of a mailpass item — (email.lower(),
    password) — parsed from ANY accepted form (one-line pair or
    labelled block, with or without Mail Access / instructions).
    None when the item does not parse to a full pair. This is the
    bridge between the admin's pasted form and the canonical stored
    form (see scan_stock_text's matcher note)."""
    try:
        parts = _mailpass_item_parts(item)
    except Exception:
        return None
    email = (parts.get("email") or "").strip().lower()
    password = parts.get("password") or ""
    if not email or not password:
        return None
    return (email, password)


def scan_stock_text(text, product, existing_texts=(), kind_override=None,
                    used_texts=()):
    """Parse pasted/uploaded stock WITHOUT writing anything. Dedupes
    within the batch and against the product's unsold stock (exact
    match); type mismatches against the product's fixed delivery_type
    are SKIPPED and reported (never silently retyped); malformed
    mailpass blocks (missing Email or Password) are skipped with their
    line numbers. Returns {items, scanned, duplicates, skipped,
    history_duplicates, history_items}.

    used_texts (rider 2026-11-28): the product's SOLD items. A
    candidate matching one is a history duplicate — its own tally and
    item list (the preview shows the sale story + [Add anyway] per
    item) — never lumped into `duplicates` and never left to vanish
    silently at insert time. An item that is BOTH sold before and
    currently unsold counts as a plain duplicate (it is in live stock
    right now). For mailpass, matching is ALSO by credential key
    (email+password), because the stored form is the canonical
    composed block while a re-paste may use the admin's original
    one-line / access-less form — see the matcher note in the body.

    kind_override (Phase 0.7): the admin accepted the auto-detected
    kind in the preview — the batch is then parsed AS that kind (the
    confirm also moves the product to it; see scan_confirm)."""
    dtype = kind_override or delivery_type_of(product)
    seen = set(existing_texts or [])
    used_seen = set(used_texts or []) - seen
    # Mailpass matcher agreement (rider 2026-11-28, owner live
    # finding): the STORED form of a mailpass item is the canonical
    # composed block — the batch flow / wizard recompose the item at
    # load time (_compose_mailpass_item: batch Mail Access line,
    # canonical labels) — while a re-paste may arrive in the admin's
    # ORIGINAL form (one-line email:pass, or a block without the
    # Mail Access line added at load). Exact-text matching then
    # misses at scan time what insert-time dedupe catches after
    # recomposition: history_count=0 at the finish, skipped_existing
    # >0, and a zero-add card with no remedy. So for mailpass, ALSO
    # index both pools by credential key: creds already in live
    # stock (any form) = plain duplicate; creds of a SOLD item =
    # history, and the history entry carries the STORED text (the
    # item actually being brought back — sale-story lookups and the
    # force re-add key on it, not on the raw pasted form).
    seen_keys = set()
    used_by_key = {}
    if dtype == "mailpass":
        for pool_text in seen:
            key = _mailpass_cred_key(pool_text)
            if key:
                seen_keys.add(key)
        for pool_text in used_seen:
            key = _mailpass_cred_key(pool_text)
            if key:
                used_by_key.setdefault(key, pool_text)
    history_keys = set()
    batch_seen = set()
    items, skipped = [], []
    duplicates = 0
    history_duplicates = 0
    history_items = []
    candidates = _merge_prose_candidates(_split_candidates(text), dtype)
    for start, item in candidates:
        item = item.strip()
        if not item:
            continue
        detected = _detect_item_type(item)
        if detected == "mailpass":
            fields = parse_mail_fields(item)
            if not fields["email"] or not fields["password"]:
                pair = split_mailpass_line(item)
                if pair:  # one-line email:pass / email|pass form
                    fields = {"email": pair[0], "password": pair[1],
                              "mail_access": ""}
            if not fields["email"] or not fields["password"]:
                missing = "Email" if not fields["email"] else "Password"
                skipped.append({"line": start,
                                "reason": f"mailpass block missing {missing}"})
                continue
        if detected != dtype:
            skipped.append({
                "line": start,
                "reason": f"type mismatch (detected {detected}, "
                          f"product is {dtype})"})
            continue
        if item in batch_seen:
            duplicates += 1
            continue
        if item in seen:
            duplicates += 1
            batch_seen.add(item)
            continue
        if item in used_seen:
            history_duplicates += 1
            history_items.append(item)
            batch_seen.add(item)
            continue
        if dtype == "mailpass":
            key = _mailpass_cred_key(item)
            if key and key in seen_keys:
                # Same account already in LIVE stock, pasted in a
                # different form than the stored one — a plain
                # duplicate (the both-sold-and-unsold rule above,
                # extended across forms).
                duplicates += 1
                batch_seen.add(item)
                continue
            if key and key in used_by_key:
                if key in history_keys:
                    # The same sold account twice in one paste, in
                    # two forms: history once, duplicate the repeat.
                    duplicates += 1
                else:
                    history_keys.add(key)
                    history_duplicates += 1
                    history_items.append(used_by_key[key])
                batch_seen.add(item)
                continue
        batch_seen.add(item)
        items.append(item)
    return {"items": items, "scanned": len(candidates),
            "duplicates": duplicates, "skipped": skipped,
            "history_duplicates": history_duplicates,
            "history_items": history_items}


def scan_preview_parts(product, scan, alert_on, clean=None,
                       detected=None, kind_override=None):
    """The pre-write preview card for a stock scan (text, markup).
    When Smart Clean ran, its per-type counts + the first 3
    before→after changes ride under the Scanned line. The DETECTED
    kind is always shown (what the bot understood — Phase 0.7); when
    it differs from the effective kind, one tap re-parses the batch
    as the detected kind."""
    lines = [f"🔎 <b>Scanned: {scan['scanned']} items</b>"]
    ptype = delivery_type_of(product)
    effective = kind_override or ptype
    if detected:
        if kind_override:
            lines.append(f"🧭 Kind: <b>{effective}</b> (your pick — "
                         f"product is {ptype}; confirming also moves "
                         f"the product to {effective})")
        elif detected != ptype:
            lines.append(f"🧭 Detected kind: <b>{detected}</b> — the "
                         f"product is {ptype}, so mismatched items "
                         f"are skipped unless you switch.")
        else:
            lines.append(f"🧭 Kind: <b>{detected}</b>")
    if clean is not None:
        counts = clean["counts"]
        if sum(counts.values()):
            bits = []
            if counts["split"]:
                bits.append(f"{counts['split']} glued line(s) split")
            if counts["separators"]:
                bits.append(f"{counts['separators']} separator(s) fixed")
            if counts["unwrapped"]:
                bits.append(f"{counts['unwrapped']} quote wrap(s) removed")
            if counts["labels"]:
                bits.append(f"{counts['labels']} label(s) tidied")
            lines.append(f"🧹 Cleaned: {' · '.join(bits)}")
            for before, after in clean["changes"][:3]:
                lines.append(f"• <code>{html.escape(before)}</code> → "
                             f"<code>{html.escape(after)}</code>")
        else:
            lines.append("🧹 Cleaned: 0")
    ai = scan.get("ai")
    if ai is not None:
        # Preview honesty (owner 2026-11-28): when the local-AI pass
        # ran, the card SAYS so — AI output is never presented as
        # rules output. Absent entirely when the pass did not run or
        # failed (the rules result then stands unlabelled).
        recovered = int(ai.get("recovered") or 0)
        matched = int(ai.get("matched") or 0)
        if recovered:
            lines.append(f"🤖 Local AI helped parse this paste "
                         f"({recovered} items recovered)")
        elif matched:
            # Rider 2026-11-28: the AI DID recognise items — they
            # just match stock that was already sold / duplicated.
            # "Found nothing extra" is reserved for a true
            # zero-recovery.
            lines.append(f"🤖 Local AI recognised {matched} item(s) — "
                         f"they match already-sold / duplicate stock, "
                         f"so there is nothing new to add from them")
        else:
            lines.append("🤖 Local AI found nothing extra")
    lines += [f"✅ Addable: {len(scan['items'])}",
              f"♻️ Duplicates: {scan['duplicates']}",
              f"⚠️ Skipped: {len(scan['skipped'])}"]
    if scan.get("history_duplicates"):
        lines.append(f"♻️ Sold before: {scan['history_duplicates']} "
                     f"already sold from this product before — skipped "
                     f"(details below)")
    if scan["skipped"]:
        lines.append("")
        for entry in scan["skipped"][:8]:
            lines.append(f"• line {entry['line']}: "
                         f"{html.escape(entry['reason'])}")
        if len(scan["skipped"]) > 8:
            lines.append(f"• … and {len(scan['skipped']) - 8} more")
    lines.append("\nNothing is saved until you confirm.")
    toggle = "🔔 Stock alert: ON" if alert_on else "🔕 Stock alert: OFF"
    rows = [
        [ibtn("✅ Confirm add", "adm:scan_confirm", slot="check",
              style="success"),
         ibtn("❌ Cancel", "adm:scan_cancel", slot="cross", style="danger")],
        [ibtn(toggle, "adm:scan_toggle", slot="bolt")],
    ]
    if scan.get("history_duplicates"):
        # One-tap remedy beside the details view (rider 2026-11-28):
        # force-add every sold-before item back as fresh stock.
        rows.append([ibtn(f"♻️ Sold-before details "
                          f"({scan['history_duplicates']})",
                          "adm:scan_history", slot="custom"),
                     ibtn(f"♻️ Add all back "
                          f"({scan['history_duplicates']})",
                          "adm:hist_add_all", slot="check",
                          style="success")])
    if detected and detected != effective:
        rows.append([ibtn(f"Use as {detected}",
                          f"adm:scan_kind:{detected}", slot="custom",
                          style="primary")])
    return "\n".join(lines), kb(rows)


def scan_history_parts(product, scan):
    """Follow-up view for the preview's sold-before (history) items
    (rider 2026-11-28, owner amendment): each item gets its FULL sale
    story — buyer (full admin identity line; this is an admin surface,
    no masking), price paid, sale date, order ref_code, product name —
    sourced from the consuming order via store.code_sale_history
    (falling back to the code row's used_by/used_ts when no order
    matches), plus a per-item [➕ Add anyway] that force-adds THAT
    item as a fresh unsold code while its sold row stays as history.
    Items the admin does not force-add stay skipped."""
    items = list(scan.get("history_items") or [])
    lines = ["♻️ <b>Sold before — skipped</b>",
             f"Product: <b>{pname_html(product)}</b>", ""]
    rows = []
    shown = items[:8]
    for i, item in enumerate(shown):
        first = (item.splitlines() or [""])[0][:48]
        lines.append(f"• <code>{html.escape(first)}</code>")
        hist = store.code_sale_history(product["id"], item)
        if hist:
            buyer = store.get_user(hist["buyer_id"]) or {}
            lines.append("  🛍 You sold this before")
            lines.append(f"  👤 Buyer: {_user_line(buyer)}")
            order = hist.get("order")
            if order:
                lines.append(f"  💵 Price: "
                             f"{fmt_usd(order['price_cents'])}")
                lines.append(f"  🗓 Date: "
                             f"{fmt_history_date(order['created_ts'])}")
                ref = order.get("ref_code") or "—"
                lines.append(f"  🔖 Order: <code>{html.escape(ref)}</code>")
            else:
                lines.append(f"  🗓 Date: "
                             f"{fmt_history_date(hist['used_ts'] or 0)}")
        rows.append([ibtn(f"➕ Add anyway #{i + 1}", f"adm:hist_add:{i}",
                          slot="check", style="success")])
    if len(items) > len(shown):
        lines.append(f"… and {len(items) - len(shown)} more (re-paste "
                     f"to review the rest)")
    lines.append("")
    lines.append("Adding anyway stocks a FRESH copy — the sold row "
                 "stays as history, untouched.")
    rows.append([btn("⬅️ Back", "adm:scan_back")])
    return "\n".join(lines), kb(rows)


# --------------------------------------------------------------------------
# admin panel
# --------------------------------------------------------------------------
def is_admin(user_id):
    """Admin = config ADMIN_IDS ∪ DB-added admins (Admin Panel v2,
    owner 2026-11-28). DB admins get the full panel except admin
    management and banning admins — those stay owner-only."""
    return config.is_admin(user_id) or store.is_extra_admin(user_id)


def is_owner(user_id):
    """The platform owner (config OWNER_ID) — the only identity that
    manages admins; unbannable and unremovable."""
    return bool(config.OWNER_ID) and user_id == config.OWNER_ID


def all_admin_ids():
    """Every admin id (config ∪ DB) — alert/relay fan-out target."""
    return set(config.ADMIN_IDS) | store.extra_admin_ids()


def require_admin(update):
    return is_admin(update.effective_user.id)


async def admin_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user_id = update.effective_user.id
    lang = lang_of(user_id)
    if not require_admin(update):
        await show(update, f"{pe('lock', '🔒')} " + t(lang, "not_admin"))
        return
    await show_admin_panel(update, lang)


# --------------------------------------------------------------------------
# Account admin commands (integration step D)
# --------------------------------------------------------------------------
async def setrenderprice_cmd(update: Update,
                             context: ContextTypes.DEFAULT_TYPE):
    """Admin: /setrenderprice <id> <price> — set a custom price on a
    Render account. Pricing a held account lists it (a 'verifying'
    account becomes 'available'). Mirrors tg-selling-bot /setprice."""
    user_id = update.effective_user.id
    if not is_admin(user_id):
        await update.message.reply_text("⛔ Admin only.")
        return
    await update.message.reply_text(
        wiring.do_set_render_price(store, list(context.args or [])))


async def setilovepdfprice_cmd(update: Update,
                               context: ContextTypes.DEFAULT_TYPE):
    """Admin: /setilovepdfprice <id> <price> — same as
    /setrenderprice, for iLovePDF accounts."""
    user_id = update.effective_user.id
    if not is_admin(user_id):
        await update.message.reply_text("⛔ Admin only.")
        return
    await update.message.reply_text(
        wiring.do_set_ilovepdf_price(store, list(context.args or [])))


async def set2fa_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Admin: /set2fa <phone> <password> — store the 2FA password
    for a Telegram account (store-first: written before any login
    attempt) and finish the account so a waiting 'needs_2fa' row
    becomes sellable. The password is never echoed back."""
    user_id = update.effective_user.id
    if not is_admin(user_id):
        await update.message.reply_text("⛔ Admin only.")
        return
    args = list(context.args or [])
    if len(args) != 2:
        await update.message.reply_text(
            "Usage: /set2fa <phone> <password>\n"
            "Example: /set2fa 85511377895 hunter2")
        return
    bridge = get_acct_bridge()
    if bridge is None:
        await update.message.reply_text(
            "⚠️ The account service is unavailable right now.")
        return
    phone = "".join(ch for ch in args[0] if ch.isdigit())
    try:
        result = await bridge.set_2fa(phone, args[1])
    except Exception as exc:
        log.warning("set2fa failed: %s", exc)
        await update.message.reply_text(
            "⚠️ Could not store the 2FA password right now.")
        return
    if result.get("ok"):
        status = result.get("status") or ""
        extra = ""
        if result.get("needs_price"):
            extra = (" It is valuable — it needs a custom price "
                     "before it sells.")
        await update.message.reply_text(
            f"✅ 2FA password saved for +{phone}"
            + (f" (status: {status})" if status else "")
            + "." + extra)
        await _fire_restock_alerts(context.bot, bridge)
        # Auto-OTP: the account is live now — start a listen-only
        # watch so a code for it is captured and routed to the
        # admin. Never fails the add flow.
        try:
            if bridge is not None:
                bridge.run_background(
                    bridge.start_otp_watch(None, phone, None,
                                           request_code=False,
                                           admin_id=user_id),
                    name=f"auto-otp:{phone}")
        except Exception:
            log.warning("auto-OTP watch start failed for +%s", phone,
                        exc_info=True)
        return
    await update.message.reply_text(
        "✅ 2FA password saved for "
        f"+{phone}. "
        f"{result.get('message') or 'The account still needs a login before it can be sold.'}")


async def otpaudit_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Admin: /otpaudit <order_id|phone> — per-order auto-OTP audit
    view: code requested at, captured at, channel, delivered at,
    retries. Never shows a code value (the audit never stores
    one). Usage: /otpaudit 4  or  /otpaudit 491791582035"""
    user_id = update.effective_user.id
    if not is_admin(user_id):
        await update.message.reply_text("⛔ Admin only.")
        return
    args = list(context.args or [])
    if len(args) != 1:
        await update.message.reply_text(
            "Usage: /otpaudit <order_id|phone>\n"
            "Example: /otpaudit 4  or  /otpaudit 491791582035")
        return
    bridge = get_acct_bridge()
    if bridge is None:
        await update.message.reply_text(
            "⚠️ The account service is unavailable right now.")
        return
    arg = args[0].strip()
    order_id = None
    phone = None
    if arg.isdigit() and len(arg) <= 6:
        order_id = int(arg)
    else:
        phone = "".join(ch for ch in arg if ch.isdigit())
    try:
        entries = bridge.get_otp_audit(order_id=order_id, phone=phone)
    except Exception:
        entries = []
    if not entries:
        await update.message.reply_text(
            "No auto-OTP events for "
            + (f"order #{order_id}" if order_id else f"+{phone}")
            + " (yet).")
        return
    import datetime as _dt
    lines = ["📋 Auto-OTP audit for "
             + (f"order #{order_id}" if order_id else f"+{phone}") + ":"]
    for e in entries[:20]:
        ts = e.get("ts") or ""
        # Audit ts is an ISO string ("2026-12-06T23:45:00Z").
        when = str(ts)[11:19] if len(str(ts)) >= 19 else "?"
        lines.append(
            f"• {when} {e.get('event')}"
            + (f" [{e.get('channel')}]" if e.get("channel") else "")
            + (f" — {e.get('detail')}" if e.get("detail") else ""))
    await update.message.reply_text("\n".join(lines))


async def recheck_render_cmd(update: Update,
                             context: ContextTypes.DEFAULT_TYPE):
    """Admin: /recheck_render <id> — re-verify a Render account in
    stock (background check; the report lands in this chat)."""
    user_id = update.effective_user.id
    if not is_admin(user_id):
        await update.message.reply_text("⛔ Admin only.")
        return
    args = list(context.args or [])
    if len(args) != 1 or not args[0].isdigit():
        await update.message.reply_text(
            "Usage: /recheck_render <id>\nExample: /recheck_render 37")
        return
    account = store.get_render_account(int(args[0]))
    if account is None:
        await update.message.reply_text(
            f"No Render account with id {args[0]}.")
        return
    await update.message.reply_text(
        f"🔄 Re-checking Render account #{account['id']}…")
    await render_mod.recheck_render_and_report(
        context.bot, store, user_id, account)


async def recheckall_render_cmd(update: Update,
                                context: ContextTypes.DEFAULT_TYPE):
    """Admin: /recheckall_render — re-verify EVERY Render account
    currently in stock in one go (background; a per-account report
    plus a final summary lands in this chat)."""
    user_id = update.effective_user.id
    if not is_admin(user_id):
        await update.message.reply_text("⛔ Admin only.")
        return
    await update.message.reply_text(
        "🔄 Re-checking ALL Render accounts in stock…")
    await render_mod.handle_render_bulk_recheck(
        context.bot, store, user_id)


async def recheck_ilovepdf_cmd(update: Update,
                               context: ContextTypes.DEFAULT_TYPE):
    """Admin: /recheck_ilovepdf <id> — same as /recheck_render, for
    iLovePDF accounts."""
    user_id = update.effective_user.id
    if not is_admin(user_id):
        await update.message.reply_text("⛔ Admin only.")
        return
    args = list(context.args or [])
    if len(args) != 1 or not args[0].isdigit():
        await update.message.reply_text(
            "Usage: /recheck_ilovepdf <id>\nExample: /recheck_ilovepdf 3")
        return
    account = store.get_ilovepdf_account(int(args[0]))
    if account is None:
        await update.message.reply_text(
            f"No iLovePDF account with id {args[0]}.")
        return
    await update.message.reply_text(
        f"🔄 Re-checking iLovePDF account #{account['id']}…")
    await ilovepdf_mod.recheck_ilovepdf_and_report(
        context.bot, store, user_id, account)


async def addlink_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Admin: /addlink <url> — bulk-add tdata from a download link
    (up to 1 GB, bypassing the 20 MB Telegram upload limit).
    Every tdata is checked first; only live ones are added; the
    All In One report lands in this chat."""
    user_id = update.effective_user.id
    if not is_admin(user_id):
        await update.message.reply_text("⛔ Admin only.")
        return
    args = list(context.args or [])
    if len(args) != 1 or not args[0].startswith(("http://", "https://")):
        await update.message.reply_text(
            "Usage: /addlink <url>\n"
            "Example: /addlink https://example.com/tdata-pack.zip")
        return
    bridge = get_acct_bridge()
    if bridge is None:
        await update.message.reply_text(
            "⚠️ The account service is unavailable right now.")
        return
    url = args[0]
    await update.message.reply_text(
        "⬇️ Downloading the archive — this can take a while for big "
        "files. I will check every tdata and report when done.")
    started = time.time()
    try:
        downloaded = await asyncio.to_thread(
            tg_accounts_mod.download_link, url)
    except Exception as exc:
        log.warning("addlink download failed: %s", exc)
        await update.message.reply_text(f"❌ Download failed ({exc}).")
        return
    if not downloaded.get("ok"):
        await update.message.reply_text(
            f"❌ Download failed ({downloaded.get('reason') or 'unknown'}"
            f"{': ' + str(downloaded.get('detail')) if downloaded.get('detail') else ''}).")
        return
    result = await bridge.bulk_add_from_archive(downloaded["path"])
    if not result.get("ok"):
        await update.message.reply_text(
            f"❌ Could not read the archive "
            f"({result.get('reason') or 'unknown'}).")
        return
    await _send_bulk_report(
        context.bot, user_id, result,
        {"url": url, "size_bytes": downloaded.get("bytes")},
        time.time() - started, bridge)
    await _fire_restock_alerts(context.bot, bridge)


async def maintenance_cmd(update: Update,
                          context: ContextTypes.DEFAULT_TYPE):
    """Owner/admin: /maintenance [on|off|status] [reason] [minutes].
    Same control as the maint.py CLI; the dispatcher guard
    (group -1, earliest) stays in force and the owner bypass
    survives. Maintenance is OFF unless explicitly turned on."""
    user_id = update.effective_user.id
    if not is_admin(user_id):
        await update.message.reply_text("⛔ Admin only.")
        return
    args = list(context.args or [])
    action = (args[0].lower() if args else "status")
    if action == "on":
        reason = " ".join(args[1:]) or ""
        minutes = 0
        try:
            if args and args[-1].isdigit() and len(args) > 1:
                minutes = int(args[-1])
                reason = " ".join(args[1:-1])
        except Exception:
            minutes = 0
        maintenance.set_on(reason, minutes)
        await update.message.reply_text(
            "🛠 Maintenance mode ON."
            + (f" Reason: {reason}" if reason else "")
            + (f" Window: {minutes} min." if minutes else ""))
        return
    if action == "off":
        maintenance.set_off()
        await update.message.reply_text("🛠 Maintenance mode OFF.")
        return
    state = maintenance.load_state()
    await update.message.reply_text(
        "🛠 Maintenance is "
        + ("ON" if state.get("on") else "OFF")
        + (f" — {state.get('reason')}" if state.get("reason") else "")
        + ".\nUsage: /maintenance on [reason] [minutes] | "
          "/maintenance off | /maintenance status")


def admin_stats_table(lang):
    """(rich, plain) stats TABLE for the admin dashboard + Stats
    screen (Phase 2): Users / Orders today / Orders total / Revenue /
    Stock / Pending top-ups / Open tickets — live from store.stats()."""
    s = store.stats()
    en = lang == "en"
    rows = [
        [f"{pe('users', '👥')} {'Users' if en else 'المستخدمون'}",
         f"<b>{s['users']}</b>"],
        [f"{pe('orders', '🧾')} {'Orders today' if en else 'طلبات اليوم'}",
         f"<b>{s['orders_today']}</b>"],
        [f"{pe('orders', '🧾')} {'Orders total' if en else 'كل الطلبات'}",
         f"<b>{s['orders']}</b>"],
        [f"{pe('money', '💵')} {'Revenue' if en else 'الإيرادات'}",
         f"<b>{fmt_usd(s['revenue_cents'])}</b>"],
        [f"{pe('stock', '📦')} {'Stock' if en else 'المخزون'}",
         f"<b>{s['codes_in_stock']}</b>"],
        [f"{pe('topup', '💲')} {'Pending top-ups' if en else 'شحنات معلّقة'}",
         f"<b>{s['pending_topups']}</b>"],
        [f"{pe('help', '💬')} {'Open tickets' if en else 'تذاكر مفتوحة'}",
         f"<b>{s['open_tickets']}</b>"],
        [f"{pe('users', '👥')} {'New users' if en else 'مستخدمون جدد'}",
         f"<b>{s['users_new_today']}</b> · 7d <b>{s['users_new_7d']}</b>"
         f" · 30d <b>{s['users_new_30d']}</b>"],
        [f"{pe('money', '💵')} {'Revenue today' if en else 'إيرادات اليوم'}",
         f"<b>{fmt_usd(s['revenue_today_cents'])}</b>"],
        [f"{pe('money', '💵')} {'Revenue 7d' if en else 'إيرادات ٧ أيام'}",
         f"<b>{fmt_usd(s['revenue_7d_cents'])}</b>"],
        [f"{pe('products', '🛍')} {'Products' if en else 'المنتجات'}",
         f"<b>{s['products']}</b>"],
        [f"{pe('wallet', '👛')} "
         f"{'Outstanding balances' if en else 'الأرصدة القائمة'}",
         f"<b>{fmt_usd(s['outstanding_cents'])}</b>"],
        [f"{pe('redeem', '🎟')} {'Active coupons' if en else 'كوبونات فعّالة'}",
         f"<b>{s['active_coupons']}</b>"],
        [f"{pe('invite', '🎁')} "
         f"{'Confirmed referrals' if en else 'إحالات مؤكدة'}",
         f"<b>{s['referrals_confirmed']}</b>"],
    ]
    rich_html = rich.table(rows)
    plain = "\n".join(f"{re.sub('<[^>]+>', '', r[0])}: "
                      f"{re.sub('<[^>]+>', '', r[1])}" for r in rows)
    return rich_html, plain


def admin_panel_parts(lang):
    """The v2.1.5 admin dashboard (rich, plain, markup): stats table
    on top, premium-icon buttons in the established scheme below."""
    en = lang == "en"
    table_rich, table_plain = admin_stats_table(lang)
    head_rich = f"{pe('settings', '🛠')} <b>{t(lang, 'admin_panel')}</b>"
    rich_text = head_rich + "\n\n" + table_rich
    plain_text = f"🛠 {t(lang, 'admin_panel')}\n\n" + table_plain
    # Pending manual orders badge the Orders button (owner 2026-11-28):
    # a manual order waiting on the owner is visible from the panel.
    pending_n = store.count_pending_orders()
    orders_label = "Orders" if en else "الطلبات"
    if pending_n:
        orders_label += (f" · {pending_n} pending" if en
                         else f" · {pending_n} معلّق")
    rows = [
        [ibtn("Products & Categories" if en else "المنتجات والأقسام",
              "adm:shopsec", slot="products", style="primary"),
         ibtn("Stock" if en else "المخزون", "adm:codes", slot="stock")],
        [ibtn(orders_label, "adm:orders", slot="orders"),
         ibtn("Users" if en else "المستخدمون", "adm:users", slot="users")],
        [ibtn("Admins" if en else "المسؤولون", "adm:admins", slot="crown"),
         ibtn("Threads" if en else "المحادثات", "adm:threads", slot="help")],
        [ibtn("Pending top-ups" if en else "شحنات معلّقة", "adm:topups",
              slot="topup", style="primary"),
         ibtn("Support tickets" if en else "تذاكر الدعم", "adm:tickets",
              slot="help")],
        [ibtn("Broadcast" if en else "إرسال جماعي", "adm:broadcast",
              slot="announce"),
         ibtn("Payment addresses" if en else "عناوين الدفع", "adm:pay",
              slot="wallet")],
        [ibtn("Settings" if en else "الإعدادات", "adm:settings",
              slot="settings"),
         ibtn("Redeem codes" if en else "أكواد الشحن", "adm:redeem",
              slot="redeem")],
        [ibtn("Coupons" if en else "الكوبونات", "adm:coupons",
              slot="redeem"),
         ibtn("📱 Accounts" if en else "📱 الحسابات",
              "acctadm:home", slot="products", style="primary")],
        [ibtn(t(lang, "adm_btn_stats"), "adm:stats", slot="stats")],
        back_home_row(lang),
    ]
    return rich_text, plain_text, kb(rows)


async def show_admin_panel(update, lang):
    rich_text, plain_text, markup = admin_panel_parts(lang)
    await show_card(update, rich_text, plain_text, markup)


# ---------------------------------------------------------------------------
# Admin Accounts section (integration step D): Telegram / WhatsApp /
# Render / iLovePDF / Muse (stub). Admin add flows are states in
# text_router / document_router; this panel only arms them.
# NO PLAN PROMPT anywhere — the bot reads the real plan itself.
# ---------------------------------------------------------------------------
async def _fire_restock_alerts(bot, bridge):
    """After a Telegram/WhatsApp add: tell one-shot restock
    subscribers whose country is back in stock (once, then the
    alert is deleted)."""
    if bridge is None:
        return

    async def _notify(user_id, country_code):
        try:
            await bot.send_message(
                user_id,
                f"🔔 Good news — +{country_code} accounts are back in "
                f"stock! Open the shop to browse them.")
        except Exception:
            pass

    try:
        await bridge.check_restock_alerts(_notify)
    except Exception as exc:
        log.warning("restock alerts failed: %s", exc)


async def _send_bulk_report(bot, admin_id, result, source, elapsed,
                            bridge):
    """Send the All In One bulk-add report chunks to the admin."""
    try:
        chunks = wiring.format_bulk_report(
            result, source=source, elapsed_seconds=elapsed,
            bridge=bridge)
    except Exception as exc:
        log.warning("bulk report format failed: %s", exc)
        chunks = [f"📦 Bulk add done: "
                  f"{(result or {}).get('added_count', '?')} added, "
                  f"{(result or {}).get('rejected_count', '?')} rejected."]
    for chunk in chunks:
        try:
            await bot.send_message(admin_id, chunk)
        except Exception as exc:
            log.warning("bulk report chunk failed: %s", exc)


async def _delete_message_quietly(update):
    """Best-effort delete of a message carrying a secret (OTP / 2FA
    password). Failure is fine — the message is never echoed."""
    try:
        await update.message.delete()
    except Exception:
        pass


def _acctadm_home_parts():
    """(text, markup) for the Accounts admin home."""
    sections = wiring.account_shop_sections(store, get_acct_bridge())
    lines = ["📱 <b>Accounts</b>", "",
             f"Telegram: <b>{sections['telegram']}</b> in stock",
             f"WhatsApp: <b>{sections['whatsapp']}</b> in stock",
             f"Render: <b>{sections['render']}</b> in stock",
             f"iLovePDF: <b>{sections['ilovepdf']}</b> in stock",
             "",
             "Muse: <b>STUB</b> — not available yet (creation flow "
             "unproven)."]
    rows = [
        [btn("➕ Telegram number", "acctadm:add_tg"),
         btn("➕ WhatsApp number", "acctadm:add_wa")],
        [btn("📁 Telegram tdata", "acctadm:add_tg_tdata"),
         btn("📁 WhatsApp creds", "acctadm:add_wa_tdata")],
        [btn("🔗 Bulk add via link", "acctadm:addlink")],
        [btn("🎨 Add Render", "acctadm:add_render"),
         btn("📕 Add iLovePDF", "acctadm:add_ilovepdf")],
        [btn("🎨 Bulk Render", "acctadm:bulk_render"),
         btn("📕 Bulk iLovePDF", "acctadm:bulk_ilovepdf")],
        [btn("🧩 Muse (stub)", "acctadm:muse")],
        [btn("⬅️ Admin panel", "adm:home")],
    ]
    return "\n".join(lines), kb(rows)


async def acctadm_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Admin Accounts panel callbacks (acctadm:*)."""
    query = update.callback_query
    user_id = update.effective_user.id
    lang = lang_of(user_id)
    if not require_admin(update):
        await query.answer(t(lang, "not_admin"), show_alert=True)
        return
    try:
        await query.answer()
    except Exception:
        pass
    action = (query.data or "").split(":")[1] \
        if ":" in (query.data or "") else ""
    back = kb([[btn(t(lang, "btn_back"), "acctadm:home")]])
    if action == "home":
        text, markup = _acctadm_home_parts()
        await show(update, text, markup)
        return
    if action == "muse":
        await show(update,
                   f"🧩 <b>Muse — STUB</b>\n\n"
                   f"{muse_accts.MUSE_STUB_ADMIN_NOTE}\n\n"
                   f"The category + product scaffolding exists in "
                   f"muse_accts.py (inactive, unlisted). Nothing to "
                   f"add here until the flow is proven.",
                   back)
        return
    prompts = {
        "add_tg": ("acct_add_tg",
                   "📱 Send the Telegram phone number to add "
                   "(e.g. +85511377895).\n\nI will send the login "
                   "code to it — then send the code here. If the "
                   "account has 2FA, I will ask for the password "
                   "next (it is stored before login, never lost)."),
        "add_wa": ("acct_add_wa",
                   "📱 Send the WhatsApp number to add "
                   "(e.g. +67077379923).\n\nI will give you a "
                   "pairing code to enter in WhatsApp."),
        "add_tg_tdata": ("acct_add_tdata",
                         "📁 Send the Telegram tdata file / ZIP / "
                         "archive (≤ 20 MB) — or paste a download "
                         "link here (up to 1 GB).\n\nEvery tdata is "
                         "checked FIRST; only live ones are added."),
        "add_wa_tdata": ("acct_add_tdata",
                         "📁 Send the WhatsApp Baileys creds folder / "
                         "ZIP (≤ 20 MB) — or paste a download link "
                         "here (up to 1 GB).\n\nEvery creds folder "
                         "is checked FIRST; only live ones are added."),
        "addlink": (None,
                    "🔗 Send /addlink <url>\n\nThe bot downloads the "
                    "archive over HTTP (up to 1 GB, bypassing the "
                    "20 MB Telegram upload limit), checks every "
                    "tdata first, and adds only the live ones."),
        "add_render": ("acct_add_render",
                       "🎨 Send the Render account as "
                       "email:password in ONE message.\n\n"
                       + render_mod.RENDER_ADD_FORMATS),
        "add_ilovepdf": ("acct_add_ilovepdf",
                         "📕 Send the iLovePDF account as "
                         "email:password in ONE message.\n\n"
                         + ilovepdf_mod.ILOVEPDF_ADD_FORMATS),
        "bulk_render": ("acct_bulk_render",
                        "🎨 Send email:password lines, one per line "
                        "(max 100 per batch) — or upload a .txt file."),
        "bulk_ilovepdf": ("acct_bulk_ilovepdf",
                          "📕 Send email:password lines, one per line "
                          "(max 100 per batch) — or upload a .txt file."),
    }
    prompt = prompts.get(action)
    if prompt is None:
        await show(update, "❌ Unknown action.", back)
        return
    state, text = prompt
    if state is not None:
        data = {}
        if state == "acct_add_tdata":
            data = {"platform": "whatsapp"
                    if action == "add_wa_tdata" else "telegram"}
        store.set_state(user_id, state, data)
    await show(update, text, back)


# ---------------------------------------------------------------------------
# Admin Panel v2 (owner 2026-11-28): All Users list, ban protections,
# DB admins, two-way DM threads.
# ---------------------------------------------------------------------------
USERS_PAGE_SIZE = 8


def _user_chips(u):
    chips = ""
    if u.get("banned"):
        chips += " 🚫"
    if is_admin(u["id"]):
        chips += " 👑"
    return chips


async def _show_users_list(update, lang, page=0):
    """All Users: total-count header + paginated rows (name /
    username / id, balance, orders, joined, banned/admin chips);
    each row opens the user card."""
    en = lang == "en"
    total = store.count_users()
    pages = max(1, -(-total // USERS_PAGE_SIZE))
    page = min(max(page, 0), pages - 1)
    users = store.list_users(USERS_PAGE_SIZE, page * USERS_PAGE_SIZE)
    head = (f"{pe('users', '👥')} <b>All Users</b> — {total}"
            if en else
            f"{pe('users', '👥')} <b>كل المستخدمين</b> — {total}")
    rows = []
    for u in users:
        name = (u.get("name") or "—")[:18]
        uname = f"@{u['username']}" if u.get("username") else "—"
        label = (f"{name} ({uname}) · {fmt_usd(u['balance_cents'])}"
                 f" · {u.get('orders_count', 0)}"
                 f"{' orders' if en else ' طلب'}"
                 f"{_user_chips(u)}")
        rows.append([btn(label, f"adm:user:{u['id']}")])
    nav = []
    if page > 0:
        nav.append(btn("⬅️", f"adm:users:{page - 1}"))
    if page < pages - 1:
        nav.append(btn("➡️", f"adm:users:{page + 1}"))
    if nav:
        rows.append(nav)
    rows += [
        [btn("🔎 Search" if en else "🔎 بحث", "adm:users_search"),
         btn("✉️ Message by ID" if en else "✉️ مراسلة بالمعرّف",
             "adm:users_msgid")],
        [btn("🚫 Ban by ID" if en else "🚫 حظر بالمعرّف",
             "adm:users_banid"),
         btn("👑 Admins" if en else "👑 المسؤولون", "adm:admins")],
        [btn("📤 Export users CSV", "adm:users_export")],
        [btn(t(lang, "btn_back"), "adm:home")],
    ]
    await show(update, head, kb(rows))


async def _show_user_card(update, lang, target):
    """The user card: full details + actions (credit/debit, thread
    message, ban/unban with protections)."""
    query = update.callback_query
    u = store.get_user(target)
    if not u:
        if query:
            await query.answer("User not found.", show_alert=True)
        return
    en = lang == "en"
    orders = store.list_orders(target, 5)
    joined = time.strftime("%Y-%m-%d",
                           time.gmtime(u.get("created_ts") or 0))
    status = ("🚫 BANNED" if u["banned"] else "✅ Active") if en else \
        ("🚫 محظور" if u["banned"] else "✅ فعّال")
    lines = [(f"👤 <b>{html.escape(u['name'] or '—')}</b> "
              f"(@{html.escape(u['username'] or '—')})\n"
              f"🆔 <code>{target}</code>\n"
              f"💰 Balance: <b>{fmt_usd(u['balance_cents'])}</b>\n"
              f"📅 Joined: {joined}\n"
              f"{status} · orders: {len(store.list_orders(target, 100))}")
             if en else
             (f"👤 <b>{html.escape(u['name'] or '—')}</b> "
              f"(@{html.escape(u['username'] or '—')})\n"
              f"🆔 <code>{target}</code>\n"
              f"💰 الرصيد: <b>{fmt_usd(u['balance_cents'])}</b>\n"
              f"📅 انضم: {joined}\n"
              f"{status} · الطلبات: {len(store.list_orders(target, 100))}")]
    if is_admin(target):
        lines[0] += "\n👑 Admin" if en else "\n👑 مسؤول"
    for o in orders:
        lines.append(f"#{o['id']} — {html.escape(o['pname_en'] or '')} — "
                     f"{fmt_usd(o['price_cents'])} — {o['status']}")
    ban_label = "✅ Unban" if u["banned"] else "🚫 Ban"
    if not en:
        ban_label = "✅ رفع الحظر" if u["banned"] else "🚫 حظر"
    rows = [
        [ibtn("Credit / Debit" if en else "إضافة / خصم",
              f"adm:user_bal:{target}", slot="wallet"),
         ibtn("Message" if en else "مراسلة", f"adm:user_dm:{target}",
              slot="help")],
    ]
    if not is_owner(target) and not is_admin(target):
        rows.append([ibtn(ban_label, f"adm:user_ban:{target}",
                          slot="cross" if not u["banned"] else "check",
                          style=None if u["banned"] else "danger")])
    rows.append([btn(t(lang, "btn_back"), "adm:users")])
    await show(update, "\n".join(lines), kb(rows))


async def _show_admins(update, lang):
    """Admins screen (owner-only at the action): config admins are
    listed read-only; DB-added admins carry a Remove button."""
    en = lang == "en"
    lines = [f"{pe('crown', '👑')} <b>Admins</b>" if en
             else f"{pe('crown', '👑')} <b>المسؤولون</b>", ""]
    rows = []
    for uid in sorted(config.ADMIN_IDS):
        u = store.get_user(uid) or {}
        tag = "owner · config" if is_owner(uid) else "config"
        lines.append(f"👤 {_user_line(u) if u else uid} — {tag}")
    for row in store.list_extra_admins():
        uid = row["user_id"]
        u = store.get_user(uid) or {}
        lines.append(f"👤 {_user_line(u) if u else uid} — added")
        rows.append([btn(f"🗑 Remove {uid}" if en else f"🗑 إزالة {uid}",
                         f"adm:admin_rm:{uid}")])
    rows.append([ibtn("Add admin" if en else "إضافة مسؤول",
                      "adm:admin_add", slot="plus", style="primary")])
    rows.append([btn(t(lang, "btn_back"), "adm:users")])
    await show(update, "\n".join(lines), kb(rows))


async def _show_threads(update, lang):
    """Threads list (newest first): each row opens a compose prompt
    or the user card."""
    en = lang == "en"
    threads = store.list_threads(20)
    lines = [f"{pe('help', '💬')} <b>DM Threads</b>" if en
             else f"{pe('help', '💬')} <b>المحادثات</b>", ""]
    if not threads:
        lines.append("No threads yet." if en else "لا محادثات بعد.")
    rows = []
    for th in threads:
        name = th.get("uname") or "—"
        uname = f"@{th['uusername']}" if th.get("uusername") else "—"
        when = time.strftime("%m-%d %H:%M",
                             time.gmtime(th.get("updated_ts") or 0))
        arrow = "↩️" if th.get("last_dir") == "in" else "➡️"
        lines.append(f"{arrow} {html.escape(str(name))} ({uname}) · "
                     f"<code>{th['user_id']}</code> · {when}")
        rows.append([
            btn(f"💬 {str(name)[:16]}", f"adm:user_dm:{th['user_id']}"),
            btn("👤 Card" if en else "👤 البطاقة",
                f"adm:user:{th['user_id']}"),
        ])
    rows.append([btn(t(lang, "btn_back"), "adm:home")])
    await show(update, "\n".join(lines), kb(rows))


async def _thread_compose_prompt(update, lang, target):
    """Arm the thread-compose state for an admin -> user message."""
    store.set_state(update.effective_user.id, "adm_thread_send",
                    {"target": target})
    u = store.get_user(target) or {}
    await show(update,
               (f"✉️ <b>Message to {_user_line(u)}</b>\n\n"
                "Send anything — text, photo, video, file… It is "
                "delivered exactly as sent, with a Reply button.")
               if lang == "en" else
               (f"✉️ <b>مراسلة {_user_line(u)}</b>\n\n"
                "أرسل أي شيء — نص أو صورة أو فيديو أو ملف… "
                "سيصل تمامًا كما أرسلته، مع زر رد."),
               kb([[btn(t(lang, "btn_back"), f"adm:user:{target}")]]))


def _thread_reply_markup(lang):
    return kb([[ibtn(t(lang, "btn_reply"), "thr:reply", slot="arrow")]])


async def _thread_resend(bot, chat_id, desc, markup=None):
    """Descriptor re-send fallback for thread delivery (mirrors the
    broadcast _bc_resend, with an optional reply markup)."""
    kind = desc["kind"]
    kw = {"reply_markup": markup} if markup is not None else {}
    if kind == "text":
        await bot.send_message(chat_id, desc["text"],
                               entities=_entities_from_dicts(
                                   desc.get("entities")), **kw)
    elif kind == "photo":
        await bot.send_photo(chat_id, desc["file_id"],
                             caption=desc.get("caption"),
                             caption_entities=_entities_from_dicts(
                                 desc.get("caption_entities")), **kw)
    elif kind == "video":
        await bot.send_video(chat_id, desc["file_id"],
                             caption=desc.get("caption"),
                             caption_entities=_entities_from_dicts(
                                 desc.get("caption_entities")), **kw)
    elif kind == "animation":
        await bot.send_animation(chat_id, desc["file_id"],
                                 caption=desc.get("caption"),
                                 caption_entities=_entities_from_dicts(
                                     desc.get("caption_entities")), **kw)
    elif kind == "document":
        await bot.send_document(chat_id, desc["file_id"],
                                caption=desc.get("caption"),
                                caption_entities=_entities_from_dicts(
                                    desc.get("caption_entities")), **kw)
    elif kind == "audio":
        await bot.send_audio(chat_id, desc["file_id"],
                             caption=desc.get("caption"),
                             caption_entities=_entities_from_dicts(
                                 desc.get("caption_entities")), **kw)
    elif kind == "voice":
        await bot.send_voice(chat_id, desc["file_id"],
                             caption=desc.get("caption"),
                             caption_entities=_entities_from_dicts(
                                 desc.get("caption_entities")), **kw)
    elif kind == "sticker":
        await bot.send_sticker(chat_id, desc["file_id"], **kw)
    elif kind == "video_note":
        await bot.send_video_note(chat_id, desc["file_id"], **kw)
    else:
        raise RuntimeError(f"unsupported thread kind {kind!r}")


async def _thread_deliver_to_user(context, target, desc):
    """Admin -> user thread delivery: copyMessage of the admin's own
    message (media + premium entities survive) with the Reply button
    attached; descriptor re-send as fallback. Raises
    fanout.BlockedError when the user blocked the bot / never started
    it, so the admin gets a clear note."""
    markup = _thread_reply_markup(lang_of(target))
    if desc.get("from_chat_id") is not None and desc.get("message_id"):
        try:
            await context.bot.copy_message(
                chat_id=target, from_chat_id=desc["from_chat_id"],
                message_id=desc["message_id"], reply_markup=markup)
            return
        except Forbidden:
            raise fanout.BlockedError("user blocked the bot")
        except Exception:
            pass  # fall through to the descriptor re-send
    try:
        await _thread_resend(context.bot, target, desc, markup)
    except Forbidden:
        raise fanout.BlockedError("user blocked the bot")


async def _thread_deliver_to_admin(context, from_user_id, admin_id, desc):
    """User -> admin thread delivery: the user's message copied to
    the admin, then a thread card (who + Reply / User card / Ban)."""
    if desc.get("from_chat_id") is not None and desc.get("message_id"):
        try:
            await context.bot.copy_message(
                chat_id=admin_id, from_chat_id=desc["from_chat_id"],
                message_id=desc["message_id"])
        except Exception:
            await _thread_resend(context.bot, admin_id, desc)
    else:
        await _thread_resend(context.bot, admin_id, desc)
    u = store.get_user(from_user_id) or {}
    alang = lang_of(admin_id)
    card = (f"{pe('help', '💬')} <b>Message from {_user_line(u)}</b>"
            if alang == "en" else
            f"{pe('help', '💬')} <b>رسالة من {_user_line(u)}</b>")
    rows = [
        [ibtn("Reply" if alang == "en" else "رد",
              f"adm:thread_reply:{from_user_id}", slot="arrow"),
         ibtn("User card" if alang == "en" else "بطاقة المستخدم",
              f"adm:user:{from_user_id}", slot="profile")],
    ]
    if not is_owner(from_user_id) and not is_admin(from_user_id):
        rows.append([ibtn("Ban" if alang == "en" else "حظر",
                          f"adm:user_ban:{from_user_id}", slot="cross",
                          style="danger")])
    await rich.send_rich(context.bot, admin_id, card, card, kb(rows))


async def _thread_capture(update, context):
    """Shared capture for thread states (adm_thread_send /
    usr_thread_reply) across the text/photo/file/media routers:
    the message is captured with the broadcast machinery, so media
    and premium entities survive end to end."""
    user_id = update.effective_user.id
    lang = lang_of(user_id)
    state, data = store.get_state(user_id)
    desc = capture_broadcast_content(update.message)
    if desc is None:
        await show(update, "That message type can't be sent here."
                   if lang == "en" else
                   "لا يمكن إرسال هذا النوع من الرسائل هنا.")
        return
    if state == "adm_thread_send":
        if not is_admin(user_id):
            store.clear_state(user_id)
            return
        target = int((data or {}).get("target") or 0)
        store.clear_state(user_id)
        if not target:
            return
        try:
            await _thread_deliver_to_user(context, target, desc)
        except fanout.BlockedError:
            await show(update,
                       ("❌ Couldn't deliver — the user blocked the "
                        "bot (or never started it).") if lang == "en"
                       else ("❌ تعذّر التسليم — المستخدم حظر البوت "
                             "(أو لم يبدأه أبدًا)."),
                       kb([[btn(t(lang, "btn_back"),
                                f"adm:user:{target}")]]))
            return
        store.thread_touch(target, user_id, "out")
        await show(update,
                   "✅ Message sent." if lang == "en" else "✅ تم الإرسال.",
                   kb([[btn(t(lang, "btn_back"), f"adm:user:{target}")]]))
    elif state == "usr_thread_reply":
        store.clear_state(user_id)
        if store.is_banned(user_id):
            await show(update, t(lang, "thread_refused"))
            return
        thread = store.thread_get(user_id)
        admin_id = int((data or {}).get("admin_id")
                       or (thread or {}).get("admin_id") or 0)
        if not admin_id:
            await show(update, t(lang, "thread_closed"))
            return
        try:
            await _thread_deliver_to_admin(context, user_id, admin_id,
                                           desc)
        except Exception:
            log.warning("thread delivery to admin failed")
            await show(update, t(lang, "thread_closed"))
            return
        store.thread_touch(user_id, admin_id, "in")
        await show(update, t(lang, "thread_sent"))


async def thr_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """User-side thread callbacks (thr:*): the Reply button under an
    admin's DM. Users can only reply into an EXISTING thread."""
    query = update.callback_query
    user_id = update.effective_user.id
    lang = lang_of(user_id)
    if query.data == "thr:cancel":
        store.clear_state(user_id)
        await query.answer()
        try:
            await query.message.delete()
        except Exception:
            pass
        return
    # thr:reply
    if store.is_banned(user_id):
        await query.answer(t(lang, "thread_refused"), show_alert=True)
        return
    thread = store.thread_get(user_id)
    if not thread:
        await query.answer(t(lang, "thread_closed"), show_alert=True)
        return
    store.set_state(user_id, "usr_thread_reply",
                    {"admin_id": thread["admin_id"]})
    await query.answer()
    await show(update, t(lang, "thread_reply_prompt"),
               kb([[btn(t(lang, "btn_cancel"), "thr:cancel")]]))


# ---------------------------------------------------------------------------
# Non-mutating callback re-dispatch (frozen-query fix, 2026-11-28).
#
# Real python-telegram-bot objects are IMMUTABLE: assigning to
# ``query.data`` raises "AttributeError: Attribute `data` of
# class `CallbackQuery` can't be set!". The admin handlers used to
# re-render a screen after an action by mutating ``query.data`` and
# recursively calling adm_cb/adm2_cb — in production the action
# itself succeeded (e.g. a stock item WAS deleted) but the refresh
# crashed, leaving the admin staring at a dead card. The harness
# never saw it because the test FakeQuery stubs allow attribute
# assignment — a production-shape gap.
#
# _redispatch() rebuilds the call with shadow proxies instead: the
# wrapped update delegates everything to the real update except
# ``callback_query``, and the wrapped query delegates everything to
# the real query except ``data``. No telegram object is ever mutated,
# and nested re-dispatches wrap shadows of shadows safely.
class _ShadowQuery:
    """CallbackQuery proxy: the real query, with a shadow ``data``."""

    __slots__ = ("_real", "_data")

    def __init__(self, real, data):
        object.__setattr__(self, "_real", real)
        object.__setattr__(self, "_data", data)

    @property
    def data(self):
        return self._data

    def __getattr__(self, name):
        return getattr(self._real, name)


class _ShadowUpdate:
    """Update proxy: the real update, with a shadow callback_query."""

    __slots__ = ("_real", "_query")

    def __init__(self, real, query):
        object.__setattr__(self, "_real", real)
        object.__setattr__(self, "_query", query)

    @property
    def callback_query(self):
        return self._query

    def __getattr__(self, name):
        return getattr(self._real, name)


async def _redispatch(update, context, data, handler):
    """Re-run ``handler`` as if the user had tapped the button whose
    callback data is ``data`` — without mutating the (immutable)
    telegram objects. Toasts/answers the caller already sent stay
    sent; the handler head's guarded ``query.answer()`` absorbs the
    duplicate-answer error exactly as the old recursive calls did."""
    shadow = _ShadowQuery(update.callback_query, data)
    await handler(_ShadowUpdate(update, shadow), context)


async def adm_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    user_id = update.effective_user.id
    lang = lang_of(user_id)
    if not require_admin(update):
        await query.answer(t(lang, "not_admin"), show_alert=True)
        return
    try:
        await query.answer()
    except Exception:
        pass  # recursive re-renders (toggle/ban/close) answer the query twice
    data = query.data
    parts = data.split(":")
    action = parts[1] if len(parts) > 1 else "home"

    if action == "home":
        store.clear_state(user_id)
        await show_admin_panel(update, lang)

    elif action == "shopsec":
        rows = [
            [btn(t(lang, "adm_btn_cats"), "adm:cats"),
             btn(t(lang, "adm_btn_products"), "adm:prods")],
            [btn(t(lang, "btn_back"), "adm:home")],
        ]
        await show(update, "📦 <b>Products & Categories</b>" if lang == "en"
                   else "📦 <b>المنتجات والأقسام</b>", kb(rows))

    elif action == "stats":
        table_rich, table_plain = admin_stats_table(lang)
        head = "📊 <b>Stats</b>" if lang == "en" else "📊 <b>الإحصائيات</b>"
        await show_card(update, head + "\n\n" + table_rich,
                        head + "\n\n" + table_plain,
                        kb([[ibtn("Refresh" if lang == "en" else "تحديث",
                                  "adm:stats", slot="refresh")],
                            [btn(t(lang, "btn_back"), "adm:home")]]))

    elif action == "topups":
        # Phase 2 / audit H2 follow-through: the Pending top-ups
        # surface lists AUTO requests too — decision-ready ones
        # (a detected tx is stored) carry working Confirm/Reject
        # buttons (tuprev_*, req_id only); manual proof top-ups
        # carry tup_ok/tup_no; still-waiting requests are listed
        # for visibility.
        en = lang == "en"
        lines = [f"{pe('topup', '💲')} <b>Pending top-ups</b>" if en
                 else f"{pe('topup', '💲')} <b>شحنات معلّقة</b>", ""]
        rows = []
        decided = 0
        for req in store.watchable_requests():
            txid = store.kv_get(f"topup_review_tx:{req['id']}")
            sym, net = coin_info(req["coin"])
            if txid:
                decided += 1
                lines.append(
                    f"#{req['id']} — user <code>{req['user_id']}</code> — "
                    f"{sym} · {fmt_usd(req['usd_cents'])} — "
                    f"tx <code>{html.escape(txid)}</code> — "
                    f"needs a decision")
                rows.append([
                    ibtn(f"Confirm #{req['id']}", f"tuprev_ok:{req['id']}",
                         slot="check", style="success"),
                    ibtn(f"Reject #{req['id']}", f"tuprev_no:{req['id']}",
                         slot="cross", style="danger")])
            else:
                lines.append(
                    f"#{req['id']} — user <code>{req['user_id']}</code> — "
                    f"{sym} · {fmt_usd(req['usd_cents'])} — "
                    f"{req['status']} (waiting for payment)")
        for top in store.list_pending_topups():
            lines.append(
                f"Manual #{top['id']} — user <code>{top['user_id']}</code>"
                f" — {top['coin']} · {fmt_usd(top['amount_cents'])} — "
                f"proof sent, needs a decision")
            rows.append([
                ibtn(f"Approve manual #{top['id']}", f"tup_ok:{top['id']}",
                     slot="check", style="success"),
                ibtn(f"Reject manual #{top['id']}", f"tup_no:{top['id']}",
                     slot="cross", style="danger")])
        if len(lines) <= 2:
            lines.append("Nothing pending." if en else "لا شيء معلّق.")
        rows.append([btn(t(lang, "btn_back"), "adm:home")])
        await show(update, "\n".join(lines), kb(rows))

    elif action == "cats":
        rows = []
        for cat in store.list_categories():
            rows.append([btn(f"📂 {cname_plain(cat)} / {cname_plain(cat, ar=True)}", f"adm:cat:{cat['id']}")])
        rows.append([btn("➕ Add category" if lang == "en" else "➕ إضافة قسم", "adm:cat_add")])
        rows.append([btn(t(lang, "btn_back"), "adm:home")])
        await show(update, t(lang, "adm_btn_cats"), kb(rows))

    elif action == "cat_add":
        store.set_state(user_id, "adm_cat_add", {})
        await show(update, "Send the category name as:\nEN name | AR name"
                   if lang == "en" else "أرسل اسم القسم بالشكل:\nالاسم بالإنجليزية | الاسم بالعربية")

    elif action == "cat":
        cat_id = int(parts[2])
        cat = store.get_category(cat_id)
        if not cat:
            await adm_cb_relist_cats(update, lang)
            return
        rows = [
            [btn("✏️ Rename" if lang == "en" else "✏️ إعادة تسمية", f"adm:cat_rename:{cat_id}")],
            [btn("🗑 Delete" if lang == "en" else "🗑 حذف", f"adm:cat_del:{cat_id}")],
            [btn(t(lang, "btn_back"), "adm:cats")],
        ]
        await show(update, f"📂 <b>{html.escape(cname_plain(cat))} / {html.escape(cname_plain(cat, ar=True))}</b>", kb(rows))

    elif action == "cat_rename":
        cat_id = int(parts[2])
        store.set_state(user_id, "adm_cat_rename", {"cat_id": cat_id})
        await show(update, "Send the new name as:\nEN name | AR name"
                   if lang == "en" else "أرسل الاسم الجديد بالشكل:\nالاسم بالإنجليزية | الاسم بالعربية")

    elif action == "cat_del":
        cat_id = int(parts[2])
        store.delete_category(cat_id)
        await query.answer("🗑")
        rows = []
        for cat in store.list_categories():
            rows.append([btn(f"📂 {cname_plain(cat)} / {cname_plain(cat, ar=True)}", f"adm:cat:{cat['id']}")])
        rows.append([btn("➕ Add category" if lang == "en" else "➕ إضافة قسم", "adm:cat_add")])
        rows.append([btn(t(lang, "btn_back"), "adm:home")])
        await show(update, t(lang, "adm_btn_cats"), kb(rows))

    elif action == "prods":
        rows = []
        for cat in store.list_categories():
            rows.append([btn(f"📂 {cname_plain(cat)} / {cname_plain(cat, ar=True)}", f"adm:prods_cat:{cat['id']}")])
        loose = [p for p in store.list_products(active_only=False)
                 if p["category_id"] is None]
        for p in loose:
            flag = "" if p["active"] else " (off)"
            rows.append([btn(f"🧾 {pname_plain(p)} — {fmt_usd(p['price_cents'])}{flag}",
                             f"adm:prod:{p['id']}")])
        rows.append([btn("➕ Add product (no category)", "adm:prod_add:0")])
        rows.append([btn(t(lang, "btn_back"), "adm:home")])
        if loose:
            trows = []
            for p in loose:
                st = store.pool_stock(p)
                trows.append([html.escape(p["name_en"]),
                              fmt_usd(p["price_cents"]),
                              "∞" if st is None else str(st),
                              str(store.product_sold_count(p["id"]))])
            tr, tp = admin_table(["Product", "Price", "Stock", "Sold"],
                                 trows)
            head = f"{pe('products', '🛍')} <b>{t(lang, 'adm_btn_products')}</b>"
            await show_card(update, head + "\n\n" + tr,
                            head + "\n\n" + "\n".join(tp), kb(rows))
        else:
            await show(update, t(lang, "adm_btn_products"), kb(rows))

    elif action == "prods_cat":
        cat_id = int(parts[2])
        rows = []
        for p in store.list_products(cat_id, active_only=False):
            flag = "" if p["active"] else " (off)"
            rows.append([btn(f"🧾 {pname_plain(p)} — {fmt_usd(p['price_cents'])}{flag}",
                             f"adm:prod:{p['id']}")])
        rows.append([btn("➕ Add product" if lang == "en" else "➕ إضافة منتج",
                         f"adm:prod_add:{cat_id}")])
        rows.append([btn(t(lang, "btn_back"), "adm:prods")])
        await show(update, t(lang, "adm_btn_products"), kb(rows))

    elif action == "prod_add":
        cat_id = int(parts[2])
        store.set_state(user_id, "adm_prod_name",
                        {"cat_id": cat_id if cat_id > 0 else None})
        await show(update, "Send the product name as:\nEN name | AR name"
                   if lang == "en" else "أرسل اسم المنتج بالشكل:\nالاسم بالإنجليزية | الاسم بالعربية")

    elif action == "prod":
        pid = int(parts[2])
        p = store.get_product(pid)
        if not p:
            await show_admin_panel(update, lang)
            return
        dtype = delivery_type_of(p)
        stock = store.pool_stock(p)
        stock_txt = "∞" if stock is None else str(stock)
        promo_txt = ""
        if Store.promo_active(p):
            promo_txt = (f"\n🏷 Promo: {fmt_usd(p['promo_price_cents'])} "
                         f"until {time.strftime('%Y-%m-%d %H:%M', time.gmtime(p['promo_until_ts']))}")
        elif p.get("promo_price_cents") is not None:
            promo_txt = f"\n🏷 Promo set (expired): {fmt_usd(p['promo_price_cents'])}"
        flash_txt = ""
        if Store.flash_active(p):
            flash_txt = (f"\n⚡ Flash Sale: −{int(p['flash_pct'])}% "
                         f"until {time.strftime('%Y-%m-%d %H:%M', time.gmtime(p['flash_ends_ts']))}")
        cat = store.get_category(p["category_id"]) if p["category_id"] else None
        avg, n_ratings = store.product_rating(pid)
        rating_txt = (f"\n⭐ Rating: {avg} ({n_ratings})" if n_ratings
                      else "")
        input_txt = ""
        if input_prompt_of(p):
            input_txt = (f"\n⌨️ Checkout input: "
                         f"{html.escape(input_prompt_of(p))}")
        info = (f"🧾 <b>{pname_html(p)}</b>\n"
                f"💵 {fmt_usd(p['price_cents'])} · 🚚 {delivery_label(p)} · "
                f"📦 stock: {stock_txt}\n"
                f"📂 {cat['name_en'] if cat else 'No category'} · "
                f"🔢 max qty: {p.get('max_qty') or 100} · "
                f"active: {p['active']}{promo_txt}{flash_txt}{rating_txt}"
                f"{input_txt}")
        rows = [
            [btn("💵 Price", f"adm:prod_price:{pid}"),
             btn("✏️ Name", f"adm:prod_name:{pid}")],
            [btn("📝 Description", f"adm:prod_desc:{pid}"),
             btn("🖼 Photo", f"adm:prod_photo:{pid}")],
            [btn("🏷 Promo", f"adm:prod_promo:{pid}"),
             btn("📊 Bulk tiers", f"adm:prod_tiers:{pid}")],
            [btn("⚡ Flash Sale", f"adm:flash:{pid}")],
            [btn("🛡 Warranty", f"adm:prod_warranty:{pid}"),
             btn("🔖 Type", f"adm:prod_type:{pid}")],
            [btn("⏳ Duration text", f"adm:prod_duration_text:{pid}"),
             btn("🔢 Max qty", f"adm:prod_maxqty:{pid}")],
            [btn("🚚 Delivery type", f"adm:prod_dtype:{pid}"),
             btn("📂 Category", f"adm:prod_cat:{pid}")],
            [btn("✉️ Template", f"adm:prod_template:{pid}"),
             btn("📋 Instructions", f"adm:prod_instructions:{pid}")],
            [btn("📦 Stock manager", f"adm:stock:{pid}:0"),
             btn("🎟 Load stock", f"adm:codes_load:{pid}")],
            [btn("🧩 Plans", f"adm:plans:{pid}")],
            [btn("📣 Post to channel", f"adm:prod_post:{pid}"),
             btn("🔥 Announce offer", f"adm:prod_offer:{pid}")],
            [btn("⭐ Ratings", f"adm:ratings:{pid}")],
            [btn("⏸ Toggle", f"adm:prod_toggle:{pid}"),
             btn("🗑 Delete", f"adm:prod_del:{pid}")],
            [btn(t(lang, "btn_back"),
                 f"adm:prods_cat:{p['category_id']}" if p["category_id"]
                 else "adm:prods")],
        ]
        if dtype == "preorder":
            # Pre-order ETA editor (owner 2026-11-29): the estimate
            # buyers see on the card + waiting card; sits with the
            # other free-text fields (after the Duration text row).
            rows.insert(6, [btn("⏳ Pre-order ETA",
                                f"adm:prod_eta:{pid}")])
        if dtype in ("manual", "preorder"):
            # Checkout input prompt editor (owner 2026-11-29): what
            # the buyer must send at the buy moment. Manual/pre-order
            # only — sits right with the ETA editor.
            rows.insert(7 if dtype == "preorder" else 6,
                        [btn("⌨️ Input prompt",
                             f"adm:prod_input:{pid}")])
        await show(update, info, kb(rows))

    elif action == "flash":
        pid = int(parts[2])
        p = store.get_product(pid)
        if not p:
            await show_admin_panel(update, lang)
            return
        if Store.flash_active(p):
            ends = time.strftime("%Y-%m-%d %H:%M UTC",
                                 time.gmtime(p["flash_ends_ts"]))
            text = (f"⚡ <b>Flash Sale — ACTIVE</b>\n\n"
                    f"<b>{pname_html(p)}</b>\n"
                    f"Discount: <b>−{int(p['flash_pct'])}%</b> · "
                    f"ends {ends} "
                    f"({_countdown_txt(int(p['flash_ends_ts']) - int(time.time()))} left)\n"
                    f"Sale price now: "
                    f"<b>{fmt_usd(Store.unit_price_for(p, 1))}</b>")
            rows = [[btn("🛑 End sale now", f"adm:flash_end:{pid}")],
                    [btn(t(lang, "btn_back"), f"adm:prod:{pid}")]]
        else:
            text = (f"⚡ <b>Flash Sale</b>\n\n"
                    f"<b>{pname_html(p)}</b>\n"
                    f"Pick the discount — the sale starts as soon as "
                    f"you pick a duration next.")
            rows = [[btn("−10%", f"adm:flash_pct:{pid}:10"),
                     btn("−20%", f"adm:flash_pct:{pid}:20"),
                     btn("−30%", f"adm:flash_pct:{pid}:30")],
                    [btn("✏️ Custom %", f"adm:flash_custom:{pid}")],
                    [btn(t(lang, "btn_back"), f"adm:prod:{pid}")]]
        await show(update, text, kb(rows))

    elif action == "flash_custom":
        pid = int(parts[2])
        store.set_state(user_id, "adm_flash_pct", {"pid": pid})
        await show(update, "Send the flash discount percent "
                           "(1–99, e.g. 25):")

    elif action == "flash_pct":
        pid, pct = int(parts[2]), int(parts[3])
        p = store.get_product(pid)
        if not p:
            await show_admin_panel(update, lang)
            return
        text, markup = flash_duration_parts(p, pct)
        await show(update, text, markup)

    elif action == "flash_hours":
        pid, pct = int(parts[2]), int(parts[3])
        store.set_state(user_id, "adm_flash_hours",
                        {"pid": pid, "pct": pct})
        await show(update, "Send the duration in hours (e.g. 2 or 0.5):")

    elif action == "flash_go":
        pid, pct = int(parts[2]), int(parts[3])
        hours = float(parts[4])
        p = store.get_product(pid)
        if not p:
            await show_admin_panel(update, lang)
            return
        await activate_flash_sale(context, p, pct, hours)
        await query.answer("⚡ Flash Sale live!")
        await _redispatch(update, context, f"adm:prod:{pid}", adm_cb)

    elif action == "flash_end":
        pid = int(parts[2])
        await end_flash_sale(context, pid)
        await query.answer("🛑 Sale ended")
        await _redispatch(update, context, f"adm:prod:{pid}", adm_cb)

    elif action == "prod_price":
        pid = int(parts[2])
        store.set_state(user_id, "adm_prod_edit_price", {"pid": pid})
        await show(update, "Send the new price in USD (e.g. 12.50):"
                   if lang == "en" else "أرسل السعر الجديد بالدولار (مثال: 12.50):")

    elif action == "prod_name":
        pid = int(parts[2])
        store.set_state(user_id, "adm_prod_edit_name", {"pid": pid})
        await show(update, "Send the new name as:\nEN name | AR name"
                   if lang == "en" else "أرسل الاسم الجديد بالشكل:\nالاسم بالإنجليزية | الاسم بالعربية")

    elif action == "prod_desc":
        pid = int(parts[2])
        store.set_state(user_id, "adm_prod_edit_desc", {"pid": pid})
        await show(update, "Send the new description as:\nEN desc | AR desc\n\n"
                   + DESC_HELP
                   if lang == "en" else "أرسل الوصف الجديد بالشكل:\nالوصف بالإنجليزية | الوصف بالعربية")

    elif action == "prod_toggle":
        pid = int(parts[2])
        p = store.get_product(pid)
        if p:
            store.update_product(pid, active=0 if p["active"] else 1)
        await _redispatch(update, context, f"adm:prod:{pid}", adm_cb)

    elif action == "prod_del":
        pid = int(parts[2])
        p = store.get_product(pid)
        if not p:
            await show_admin_panel(update, lang)
            return
        orders = store.db.execute(
            "SELECT COUNT(*) FROM orders WHERE product_id=?", (pid,)).fetchone()[0]
        counts = store.stock_item_counts(pid)
        avail = counts["available"] if counts else 0
        stock_note = (f"Remaining stock: {avail} items — "
                      f"they are deleted too." if int(orders) == 0 else
                      f"Remaining stock: {avail} "
                      f"items — kept in the DB but unreachable.")
        if int(orders) > 0:
            text = (f"🗑 <b>Hide product?</b>\n\n<b>{pname_html(p)}</b> "
                    f"has {orders} order(s), so it will be SOFT-deleted: hidden "
                    f"from the shop, order history stays readable.\n{stock_note}")
        else:
            text = (f"🗑 <b>Delete product?</b>\n\n<b>{pname_html(p)}</b> "
                    f"has no orders, so it will be permanently deleted.\n"
                    f"{stock_note}")
        rows = [[btn("🗑 Confirm delete", f"adm:prod_del_yes:{pid}"),
                 btn(t(lang, "btn_cancel"), f"adm:prod:{pid}")]]
        await show(update, text, kb(rows))

    elif action == "prod_delivery":
        dtype = parts[2]
        state, sdata = store.get_state(user_id)
        if state != "adm_prod_delivery":
            return
        if dtype not in DELIVERY_TYPES:
            return
        sdata["delivery_type"] = dtype
        if dtype == "preorder":
            # Pre-order (owner 2026-11-29): one extra wizard step —
            # the optional ETA, free text in the admin's own words.
            store.set_state(user_id, "adm_prod_eta", sdata)
            await show(update,
                       "Pre-order ETA — the delivery estimate buyers "
                       "see (e.g. 2–3 days), or - to skip:"
                       if lang == "en" else
                       "موعد التسليم المتوقع للطلب المسبق — ما يراه "
                       "المشتري (مثال: ٢–٣ أيام)، أو - للتخطي:")
            return
        store.set_state(user_id, "adm_prod_duration", sdata)
        await show(update, "Duration in days (0 = no duration):"
                   if lang == "en" else "المدة بالأيام (0 = بلا مدة):")

    elif action == "codes":
        rows = []
        trows = []
        for p in store.list_products(active_only=False):
            dtype = delivery_type_of(p)
            if dtype in ("manual", "preorder"):
                continue
            stock = store.pool_stock(p)
            stock_txt = "∞" if stock is None else str(stock)
            trows.append([html.escape(p["name_en"]), delivery_label(p),
                          stock_txt])
            rows.append([btn(f"🔑 {pname_plain(p)} — {delivery_label(p)} — stock {stock_txt}",
                             f"adm:codes_load:{p['id']}")])
        if not rows:
            rows.append([btn("—", "adm:home")])
        rows.append([btn(t(lang, "btn_back"), "adm:home")])
        if trows:
            tr, tp = admin_table(["Product", "Type", "Stock"], trows)
            head = f"{pe('stock', '📦')} <b>{t(lang, 'adm_btn_codes')}</b>"
            await show_card(update, head + "\n\n" + tr,
                            head + "\n\n" + "\n".join(tp), kb(rows))
        else:
            await show(update, t(lang, "adm_btn_codes"), kb(rows))

    elif action == "codes_load":
        pid = int(parts[2])
        p = store.get_product(pid)
        if not p:
            await show_admin_panel(update, lang)
            return
        dtype = delivery_type_of(p)
        if dtype in ("code", "link", "mailpass"):
            store.set_state(user_id, "adm_codes",
                            {"pid": pid, "stock_before": store.pool_stock(p)})
            await show(update,
                       f"Send the stock for <b>{pname_html(p)}</b> "
                       f"({delivery_label(p)}) — paste the items or upload a "
                       f".txt file.\nThey are SCANNED first (duplicates and "
                       f"mismatches reported); nothing is saved until you "
                       f"confirm.\nCurrent stock: {store.pool_stock(p)}")
        elif dtype == "file_unique":
            store.set_state(user_id, "adm_files",
                            {"pid": pid, "count": 0,
                             "stock_before": store.pool_stock(p)})
            rows = [[btn("✅ Done", "adm:files_done")]]
            await show(update,
                       f"Send the files for <b>{pname_html(p)}</b> "
                       f"one message at a time — each file becomes ONE stock "
                       f"item.\nCurrent stock: {store.pool_stock(p)}",
                       kb(rows))
        elif dtype == "file_shared":
            store.set_state(user_id, "adm_shared_file", {"pid": pid})
            await show(update,
                       f"Send the ONE shared file for "
                       f"<b>{pname_html(p)}</b> — every buyer "
                       f"receives this same file.")
        else:
            await show(update, "Manual products have no stock to load.",
                       kb([[btn(t(lang, "btn_back"), f"adm:prod:{pid}")]]))

    elif action == "plans":
        pid = int(parts[2])
        p = store.get_product(pid)
        if not p:
            await show_admin_panel(update, lang)
            return
        lines = [f"🧩 <b>Plans — {pname_html(p)}</b>", ""]
        rows = []
        plans = store.list_plans(pid, active_only=False)
        if not plans:
            lines.append("No plans yet. A product with no plans sells "
                         "at its own price from its own stock pool.")
        for pl in plans:
            stock = store.plan_stock(pl)
            stock_txt = ("∞" if stock is None else str(stock))
            state_txt = "" if pl["active"] else " · OFF"
            wtxt = (pl.get("warranty_text") or "").strip()
            if wtxt:
                state_txt += f" · 🛡️ {html.escape(wtxt)}"
            lines.append(f"• <b>{html.escape(pl['name'])}</b> — "
                         f"{fmt_usd(pl['price_cents'])} — "
                         f"stock {stock_txt}{state_txt}")
            rows.append([btn(f"🎟 Load — {pl['name']}",
                             f"adm:plan_load:{pl['id']}"),
                         btn("🛡️ Warranty",
                             f"adm:plan_warranty:{pl['id']}"),
                         btn("🗑", f"adm:plan_del:{pl['id']}")])
        lines.append("")
        lines.append("Each plan has its OWN stock pool. Buyers see "
                     "the plans table on the product card; with 2+ "
                     "active plans the catalogue button turns blue.")
        rows.append([btn("➕ Add plan", f"adm:plan_add:{pid}")])
        rows.append([btn(t(lang, "btn_back"), f"adm:prod:{pid}")])
        await show(update, "\n".join(lines), kb(rows))

    elif action == "plan_add":
        pid = int(parts[2])
        p = store.get_product(pid)
        if not p:
            await show_admin_panel(update, lang)
            return
        store.set_state(user_id, "adm_plan_name", {"pid": pid})
        await show(update,
                   f"Send the plan name for <b>{pname_html(p)}</b> "
                   f"(e.g. <code>1 Month</code>):",
                   kb([[btn(t(lang, "btn_cancel"), f"adm:plans:{pid}")]]))

    elif action == "plan_del":
        plan_id = int(parts[2])
        plan = store.get_plan(plan_id)
        if not plan:
            await show_admin_panel(update, lang)
            return
        stock = store.plan_stock(plan)
        await show(update,
                   f"Delete plan <b>{html.escape(plan['name'])}</b> "
                   f"({fmt_usd(plan['price_cents'])})?\n"
                   f"Its unsold stock ({stock if stock is not None else '∞'}) "
                   f"is removed with it. Plans with sold stock or "
                   f"orders cannot be deleted.",
                   kb([[btn("🗑 Delete plan",
                             f"adm:plan_del_yes:{plan_id}",
                             style="danger")],
                       [btn(t(lang, "btn_back"),
                            f"adm:plans:{plan['product_id']}")]]))

    elif action == "plan_del_yes":
        plan_id = int(parts[2])
        plan = store.get_plan(plan_id)
        if not plan:
            await show_admin_panel(update, lang)
            return
        pid = plan["product_id"]
        if not store.delete_plan(plan_id):
            # Refused: sold stock or orders reference this plan —
            # its history must stay attached to a live plan row.
            try:
                await query.answer(
                    "This plan has sold stock or orders and cannot "
                    "be deleted.", show_alert=True)
            except Exception:
                pass
            return
        await _redispatch(update, context, f"adm:plans:{pid}", adm_cb)

    elif action == "plan_warranty":
        plan_id = int(parts[2])
        plan = store.get_plan(plan_id)
        if not plan:
            await show_admin_panel(update, lang)
            return
        pid = plan["product_id"]
        store.set_state(user_id, "adm_plan_edit_warranty",
                        {"plan_id": plan_id, "pid": pid})
        cur = (plan.get("warranty_text") or "").strip()
        await show(update,
                   f"Send the warranty text for plan "
                   f"<b>{html.escape(plan['name'])}</b> "
                   f"(e.g. <code>7 days</code>) — it overrides the "
                   f"product warranty for this plan; with none set "
                   f"the plan inherits the product's.\n"
                   f"Send <b>-</b> to clear it."
                   + (f"\nCurrent: {html.escape(cur)}" if cur else ""),
                   kb([[btn(t(lang, "btn_cancel"),
                            f"adm:plans:{pid}")]]))

    elif action == "plan_load":
        plan_id = int(parts[2])
        plan = store.get_plan(plan_id)
        if not plan:
            await show_admin_panel(update, lang)
            return
        pid = plan["product_id"]
        p = store.get_product(pid)
        dtype = delivery_type_of(p)
        if dtype in ("code", "link", "mailpass"):
            store.set_state(user_id, "adm_codes",
                            {"pid": pid, "plan_id": plan_id,
                             "stock_before": store.plan_stock(plan)})
            await show(update,
                       f"Send the stock for plan "
                       f"<b>{html.escape(plan['name'])}</b> of "
                       f"<b>{pname_html(p)}</b> ({delivery_label(p)}) "
                       f"— paste the items or upload a .txt file.\n"
                       f"They are SCANNED first (duplicates and "
                       f"mismatches reported); nothing is saved until "
                       f"you confirm.\nPlan stock now: "
                       f"{store.plan_stock(plan)}")
        elif dtype == "file_unique":
            store.set_state(user_id, "adm_files",
                            {"pid": pid, "plan_id": plan_id, "count": 0,
                             "stock_before": store.plan_stock(plan)})
            rows = [[btn("✅ Done", "adm:files_done")]]
            await show(update,
                       f"Send the files for plan "
                       f"<b>{html.escape(plan['name'])}</b> of "
                       f"<b>{pname_html(p)}</b> one message at a time "
                       f"— each file becomes ONE stock item in this "
                       f"plan's pool.\nPlan stock now: "
                       f"{store.plan_stock(plan)}",
                       kb(rows))
        else:
            await show(update,
                       "This delivery type keeps no per-plan stock "
                       "pool (shared file / manual fulfilment).",
                       kb([[btn(t(lang, "btn_back"),
                                f"adm:plans:{pid}")]]))

    elif action == "ratings":
        pid = int(parts[2])
        p = store.get_product(pid)
        if not p:
            await show_admin_panel(update, lang)
            return
        avg, n_ratings = store.product_rating(pid)
        lines = [f"⭐ <b>Ratings — {pname_html(p)}</b>",
                 f"Average: {avg} · {n_ratings} rating(s)", ""]
        for r in store.list_product_ratings(pid):
            when = time.strftime("%Y-%m-%d",
                                 time.gmtime(r["updated_ts"]))
            lines.append(f"Order #{r['order_id']} — user "
                         f"<code>{r['user_id']}</code> — "
                         f"{'⭐' * r['stars']} ({when})")
        if not n_ratings:
            lines.append("No ratings yet.")
        await show(update, "\n".join(lines),
                   kb([[btn(t(lang, "btn_back"), f"adm:prod:{pid}")]]))

    elif action == "coupons":
        lines = [f"{pe('redeem', '🎟')} <b>Coupons</b>", ""]
        rows = []
        for c in store.list_coupons():
            val = (f"{c['value']}%" if c["kind"] == "pct"
                   else fmt_usd(c["value"]))
            scope = ("all products" if c["product_id"] is None
                     else f"product #{c['product_id']}")
            state_txt = "on" if c["active"] else "OFF"
            lines.append(f"<code>{html.escape(c['code'])}</code> — {val} "
                         f"— used {c['used_count']}/"
                         f"{c['max_uses'] or '∞'} — {scope} — {state_txt}")
            rows.append([
                ibtn(("Disable " if c["active"] else "Enable ")
                     + c["code"], f"adm:coupon_tgl:{c['id']}",
                     slot="redeem"),
                ibtn("Delete", f"adm:coupon_del:{c['id']}", slot="cross",
                     style="danger")])
        if not store.list_coupons():
            lines.append("No coupons yet.")
        rows.append([ibtn("Create coupon", "adm:coupon_new",
                          slot="plus", style="primary")])
        rows.append([btn(t(lang, "btn_back"), "adm:home")])
        await show(update, "\n".join(lines), kb(rows))

    elif action == "coupon_tgl":
        cid = int(parts[2])
        c = next((x for x in store.list_coupons() if x["id"] == cid),
                 None)
        if c:
            store.set_coupon_active(cid, not c["active"])
        await _redispatch(update, context, "adm:coupons", adm_cb)

    elif action == "coupon_del":
        store.delete_coupon(int(parts[2]))
        await _redispatch(update, context, "adm:coupons", adm_cb)

    elif action == "coupon_new":
        store.set_state(user_id, "adm_coupon_wiz", {"step": "code"})
        await show(update, admin_prompt(
            "New coupon", "Send the coupon CODE (letters/digits):"),
            kb([[btn(t(lang, "btn_cancel"), "adm:coupons")]]))

    elif action == "ckind":
        state, wiz = store.get_state(user_id)
        if state != "adm_coupon_wiz":
            return
        wiz["kind"] = parts[2]
        wiz["step"] = "value"
        store.set_state(user_id, "adm_coupon_wiz", wiz)
        hint = ("Send the percent off (1–100):" if parts[2] == "pct"
                else "Send the fixed discount in USD (e.g. 2.50):")
        await show(update, admin_prompt("New coupon", hint),
                   kb([[btn(t(lang, "btn_cancel"), "adm:coupons")]]))

    elif action == "cscope":
        state, wiz = store.get_state(user_id)
        if state != "adm_coupon_wiz":
            return
        if parts[2] == "pick":
            wiz["step"] = "scopeprod"
            store.set_state(user_id, "adm_coupon_wiz", wiz)
            rows = [[btn(f"🧾 {pname_plain(p)}",
                         f"adm:cscopep:{p['id']}")]
                    for p in store.list_products(active_only=False)[:20]]
            rows.append([btn(t(lang, "btn_cancel"), "adm:coupons")])
            await show(update, admin_prompt(
                "New coupon", "Pick the product this coupon applies to:"),
                kb(rows))
            return
        wiz["product_id"] = None
        await _finish_coupon_wizard(update, context, wiz)

    elif action == "cscopep":
        state, wiz = store.get_state(user_id)
        if state != "adm_coupon_wiz":
            return
        wiz["product_id"] = int(parts[2])
        await _finish_coupon_wizard(update, context, wiz)

    elif action == "orders":
        status_filter = parts[2] if len(parts) > 2 and parts[2] != "all" else None
        orders = store.list_orders_filtered(status_filter, 20)
        en = lang == "en"
        # Manual-fulfilment visibility (owner 2026-11-28): the pending
        # count rides the filter chip AND a header line, so a manual
        # order waiting on the owner can never get lost in the list.
        pending_n = store.count_pending_orders()
        pend_chip = (f"⏳ Pending ({pending_n})" if en
                     else f"⏳ معلّقة ({pending_n})") if pending_n \
            else ("⏳ Pending" if en else "⏳ معلّقة")
        pend_line = ""
        if pending_n:
            pend_line = (f"\n⏳ <b>{pending_n}</b> order(s) pending "
                         f"manual delivery" if en else
                         f"\n⏳ <b>{pending_n}</b> طلب بانتظار التسليم "
                         f"اليدوي")
        filter_row = [btn("All" if en else "الكل", "adm:orders:all"),
                      btn(pend_chip, "adm:orders:pending"),
                      btn("✅ Delivered" if en else "✅ مسلّمة", "adm:orders:delivered"),
                      btn("↩️ Refunded" if en else "↩️ مردودة", "adm:orders:refunded")]
        if not orders:
            await show(update, ("No orders." if en else "لا طلبات.")
                       + pend_line,
                       kb([filter_row, [btn(t(lang, "btn_back"), "adm:home")]]))
            return
        head = ("🧾 <b>Orders</b>" if en else "🧾 <b>الطلبات</b>") \
            + pend_line
        rows = [filter_row]
        trows = []
        for o in orders:
            o_rating = store.get_rating(o["id"])
            status_txt = o["status"] + (
                f" ⭐{o_rating['stars']}" if o_rating else "")
            trows.append([f"#{order_ref(o)}", f"{o['user_id']}",
                          html.escape(o["pname_en"]),
                          fmt_usd(o["price_cents"]), status_txt])
            btns = [btn(f"🔎 #{order_ref(o)}", f"adm:order:{o['id']}")]
            if o["status"] == "pending":
                btns.append(btn(f"🚚 Deliver #{o['id']}" if en else f"🚚 تسليم #{o['id']}",
                                f"adm:mdeliver:{o['id']}"))
            if o["status"] in ("pending", "delivered"):
                btns.append(btn(f"↩️ Refund #{o['id']}" if en else f"↩️ رد #{o['id']}",
                                f"adm:refund:{o['id']}"))
            if btns:
                rows.append(btns)
        rows.append([btn("🔎 Search by code" if en else "🔎 بحث بالكود",
                         "adm:ordsearch")])
        rows.append([btn("📤 Export CSV",
                         f"adm:orders_export:{status_filter or 'all'}"),
                     btn(t(lang, "btn_back"), "adm:home")])
        tr, tp = admin_table(["Order", "User", "Product", "Total",
                              "Status"], trows)
        await show_card(update, head + "\n\n" + tr,
                        head + "\n\n" + "\n".join(tp), kb(rows))

    elif action == "ordsearch":
        store.set_state(user_id, "adm_order_search", {})
        await show(update, "🔎 Send the order code (full or part of it):"
                   if lang == "en" else "🔎 أرسل كود الطلب (كاملاً أو جزءاً منه):")

    elif action == "order":
        oid = int(parts[2])
        o = store.get_order(oid)
        if not o:
            await query.answer("Order not found.", show_alert=True)
            return
        p = store.get_product(o["product_id"]) or {}
        rich_h, plain_t = order_details_parts(o, p, lang, admin=True)
        rows = []
        btns = []
        if o["status"] == "pending":
            btns.append(btn(f"🚚 Deliver #{order_ref(o)}",
                            f"adm:mdeliver:{o['id']}"))
            btns.append(ibtn("✅ Mark delivered" if lang == "en"
                             else "✅ تعليم كمُسلَّم",
                             f"adm:mdone:{o['id']}", slot="check",
                             style="success"))
        if o["status"] in ("pending", "delivered"):
            btns.append(btn(f"↩️ Refund #{order_ref(o)}",
                            f"adm:refund:{o['id']}"))
        if btns:
            rows.append(btns)
        rows.append([btn(t(lang, "btn_back"), "adm:orders")])
        await show_card(update, rich_h, plain_t, kb(rows))

    elif action == "refund":
        oid = int(parts[2])
        order = store.get_order(oid)
        if not order or order["status"] not in ("pending", "delivered"):
            await query.answer("Not refundable.", show_alert=True)
            return
        rows = [[ibtn("Confirm refund" if lang == "en" else "تأكيد الرد",
                      f"adm:refund_yes:{oid}", slot="back", style="danger"),
                 btn(t(lang, "btn_cancel"), "adm:orders")]]
        await show(update,
                   (f"Refund order #{oid}?\n{fmt_usd(order['price_cents'])} goes back to "
                    f"user <code>{order['user_id']}</code>. A delivered code returns to stock."
                    if lang == "en" else
                    f"رد الطلب #{oid}؟\nيعود {fmt_usd(order['price_cents'])} إلى "
                    f"المستخدم <code>{order['user_id']}</code>. الكود المسلّم يعود للمخزون."),
                   kb(rows))

    elif action == "refund_yes":
        oid = int(parts[2])
        # FIX (wave-3 verification): this branch runs standalone — the
        # sibling "refund" branch's `order` binding does NOT exist
        # here, so fetch the order (and the pre-refund pool level)
        # locally. The pre-refund level feeds the restock watcher
        # alerts below: a refund that returns a code to an EMPTY pool
        # is a 0 -> positive restock like any other.
        order = store.get_order(oid)
        refund_pid = order["product_id"] if order else None
        stock_before = None
        if refund_pid:
            _p_before = store.get_product(refund_pid)
            if _p_before:
                stock_before = store.pool_stock(_p_before)
        result = store.refund_order(oid)
        if not result:
            await query.answer("Already refunded / not refundable.", show_alert=True)
            return
        await query.answer("↩️")
        restock_note = " Code restocked." if result["restocked"] else ""
        await show(update,
                   (f"↩️ Order #{oid} refunded: {fmt_usd(result['credited_cents'])} "
                    f"returned to user {result['user_id']}.{restock_note}"
                    if lang == "en" else
                    f"↩️ تم رد الطلب #{oid}: أُعيد {fmt_usd(result['credited_cents'])} "
                    f"إلى المستخدم {result['user_id']}." + (" عاد الكود للمخزون." if result["restocked"] else "")),
                   kb([[btn(t(lang, "btn_back"), "adm:orders")]]))
        ulang = lang_of(result["user_id"])
        try:
            await context.bot.send_message(
                result["user_id"],
                t(ulang, "order_refunded_user", oid=oid,
                  amount=fmt_usd(result["credited_cents"])),
                parse_mode=ParseMode.HTML)
        except Exception:
            pass
        lines = [
            f"{pe('ticket', '🎟')} Order: {oid}",
            f"{pe('profile', '👤')} User: "
            f"{_user_line(store.get_user(result['user_id']) or {})}",
            f"{pe('spent', '💵')} Amount returned: "
            f"{fmt_usd(result['credited_cents'])}",
            f"{pe('wallet', '👛')} User balance after: "
            f"{fmt_usd(store.get_balance(result['user_id']))}",
            f"{pe('stock', '📦')} Restocked: "
            f"{'yes' if result['restocked'] else 'no'}",
        ]
        rich_text, plain_text = card_from_lines(
            f"{pe('arrow', '↩️')} <b>Refund issued</b>", lines)
        await alert_admins(
            context, "refunds", str(oid), rich_text, plain=plain_text)
        if refund_pid:
            # A restock-by-refund crosses 0 -> positive exactly like a
            # load does: watchers hear about it (and their rows are
            # consumed) via the ONE shared restock path.
            if result["restocked"] and stock_before is not None:
                await maybe_fire_restock_alerts(context, refund_pid,
                                                stock_before)
            await maybe_stock_alerts(context, refund_pid)

    elif action == "deliver":
        oid = int(parts[2])
        store.set_state(user_id, "adm_deliver", {"oid": oid})
        await show(update, f"Send the delivery text for order #{oid} (code / details):"
                   if lang == "en" else f"أرسل نص التسليم للطلب #{oid} (كود / تفاصيل):")

    elif action == "mdeliver":
        # Manual-delivery compose (owner 2026-11-28): media-capable —
        # whatever the admin sends next (text / photo / file / …) is
        # forwarded to the buyer VERBATIM via copyMessage, then the
        # order flips to delivered exactly once (see _mdeliver_capture).
        # The legacy adm_deliver text flow above stays for stale cards.
        oid = int(parts[2])
        o = store.get_order(oid)
        if not o or o["status"] != "pending":
            await query.answer("Order is no longer pending."
                               if lang == "en" else
                               "الطلب لم يعد قيد الانتظار.",
                               show_alert=True)
            return
        store.set_state(user_id, "adm_deliver2", {"oid": oid})
        await show(update,
                   (f"📤 Send the delivery for order #{oid} — text, a "
                    f"photo or a file. It reaches the buyer exactly as "
                    f"you send it." if lang == "en" else
                    f"📤 أرسل تسليم الطلب #{oid} — نص أو صورة أو ملف. "
                    f"سيصل إلى المشتري كما ترسله تماماً."),
                   kb([[btn(t(lang, "btn_cancel"), "adm:orders")]]))

    elif action == "mdone":
        # Mark delivered (owner 2026-11-28): closes the order WITHOUT
        # bot delivery (handed over outside the bot). Confirm step —
        # the shop's pattern for irreversible actions (same as refund).
        oid = int(parts[2])
        o = store.get_order(oid)
        if not o or o["status"] != "pending":
            await query.answer("Order is no longer pending."
                               if lang == "en" else
                               "الطلب لم يعد قيد الانتظار.",
                               show_alert=True)
            return
        p = store.get_product(o["product_id"]) or {}
        rows = [[ibtn("✅ Confirm — mark delivered" if lang == "en"
                      else "✅ تأكيد — تعليم كمُسلَّم",
                      f"adm:mdone_yes:{oid}", slot="check",
                      style="success"),
                 btn(t(lang, "btn_cancel"), f"adm:order:{oid}")]]
        await show(update,
                   (f"Mark order #{oid} ({pname_html(p)}) as delivered "
                    f"WITHOUT sending anything through the bot? The "
                    f"buyer gets a short delivered notice."
                    if lang == "en" else
                    f"تعليم الطلب #{oid} ({pname_html(p)}) كمُسلَّم "
                    f"دون إرسال أي شيء عبر البوت؟ سيصل المشتري إشعار "
                    f"تسليم قصير."),
                   kb(rows))

    elif action == "mdone_yes":
        oid = int(parts[2])
        # Exactly-once: fulfill_order's guarded UPDATE is the claim —
        # a stale confirm tap lands here, gets False, changes nothing.
        ok = store.fulfill_order(oid, "")
        if not ok:
            await query.answer("Order is no longer pending."
                               if lang == "en" else
                               "الطلب لم يعد قيد الانتظار.",
                               show_alert=True)
            return
        await query.answer("✅")
        o = store.get_order(oid)
        p = store.get_product(o["product_id"]) if o else None
        if o:
            await _send_buyer_manual_note(context, o, p,
                                          "manual_marked_note")
        await show(update,
                   (f"✅ Order #{oid} marked delivered."
                    if lang == "en" else
                    f"✅ تم تعليم الطلب #{oid} كمُسلَّم."),
                   kb([[btn(t(lang, "btn_back"), "adm:orders")]]))
        if o and p:
            await post_feed_purchase(context, p, o, 1)

    elif action == "users":
        # Admin Panel v2: the All Users screen (count header,
        # paginated rich list, search / by-ID entries below).
        page = int(parts[2]) if len(parts) > 2 and parts[2].isdigit() else 0
        await _show_users_list(update, lang, page)

    elif action == "users_search":
        store.set_state(user_id, "adm_user_search", {})
        await show(update, "🔎 Send a user ID or part of a name / @username:",
                   kb([[btn("📤 Export users CSV", "adm:users_export")],
                       [btn(t(lang, "btn_back"), "adm:users")]]))

    elif action == "users_msgid":
        store.set_state(user_id, "adm_thread_id", {})
        await show(update,
                   "✉️ Send the user ID (or @username) to message:"
                   if lang == "en" else
                   "✉️ أرسل معرّف المستخدم (أو @اسم المستخدم) لمراسلته:",
                   kb([[btn(t(lang, "btn_back"), "adm:users")]]))

    elif action == "users_banid":
        store.set_state(user_id, "adm_ban_id", {})
        await show(update,
                   "🚫 Send the user ID (or @username) to ban:"
                   if lang == "en" else
                   "🚫 أرسل معرّف المستخدم (أو @اسم المستخدم) لحظره:",
                   kb([[btn(t(lang, "btn_back"), "adm:users")]]))

    elif action == "admins":
        if not is_owner(user_id):
            await query.answer(
                "Admin management is owner-only." if lang == "en"
                else "إدارة المسؤولين للمالك فقط.", show_alert=True)
            return
        await _show_admins(update, lang)

    elif action == "admin_add":
        if not is_owner(user_id):
            await query.answer("Owner only.", show_alert=True)
            return
        store.set_state(user_id, "adm_admin_add", {})
        await show(update,
                   "👑 Send the user ID to make an admin "
                   "(they must have started the bot):"
                   if lang == "en" else
                   "👑 أرسل معرّف المستخدم لجعله مسؤولًا "
                   "(يجب أن يكون قد بدأ البوت):",
                   kb([[btn(t(lang, "btn_back"), "adm:admins")]]))

    elif action == "admin_rm":
        if not is_owner(user_id):
            await query.answer("Owner only.", show_alert=True)
            return
        target = int(parts[2])
        store.remove_extra_admin(target)
        await _show_admins(update, lang)

    elif action == "threads":
        await _show_threads(update, lang)

    elif action == "thread_reply":
        target = int(parts[2])
        await _thread_compose_prompt(update, lang, target)

    elif action == "user":
        target = int(parts[2])
        await _show_user_card(update, lang, target)

    elif action == "user_bal":
        target = int(parts[2])
        store.set_state(user_id, "adm_user_amount", {"target": target})
        await show(update, f"Send a signed amount for user {target} (e.g. +10 or -5):"
                   if lang == "en" else f"أرسل مبلغاً بإشارة للمستخدم {target} (مثال: +10 أو -5):")

    elif action == "bal_confirm":
        state, sdata = store.get_state(user_id)
        if state != "adm_bal_confirm":
            return
        target, cents = sdata["target"], sdata["cents"]
        if store.get_balance(target) + cents < 0:
            await query.answer("Would make the balance negative — refused.", show_alert=True)
            store.clear_state(user_id)
            return
        new_bal = store.adjust_balance(target, cents)
        store.clear_state(user_id)
        await show(update, (f"✅ User {target} balance: {fmt_usd(new_bal)}"
                            if lang == "en" else f"✅ رصيد المستخدم {target}: {fmt_usd(new_bal)}"),
                   kb([[btn(t(lang, "btn_back"), f"adm:user:{target}")]]))
        latest = store.list_ledger(target, 1)
        ledger_id = latest[0]["id"] if latest else target
        if cents > 0:
            await post_feed_topup(context, target, cents, "Admin credit",
                                  f"adj:{ledger_id}")
        await alert_admin_credit(context, user_id, target, cents,
                                 new_bal, ledger_id)

    elif action == "bal_cancel":
        state, sdata = store.get_state(user_id)
        store.clear_state(user_id)
        target = (sdata or {}).get("target")
        if target:
            await _redispatch(update, context, f"adm:user:{target}",
                              adm_cb)
        else:
            await show_admin_panel(update, lang)

    elif action == "user_dm":
        # Two-way DM thread compose (Admin Panel v2): ANY content,
        # captured like a broadcast so media + premium entities
        # survive; delivered with a Reply button.
        target = int(parts[2])
        await _thread_compose_prompt(update, lang, target)

    elif action == "user_ban":
        target = int(parts[2])
        u = store.get_user(target)
        if u:
            if not u["banned"]:
                # Ban protections (owner 2026-11-28): the owner is
                # unbannable; admins can't ban the owner or admins.
                if is_owner(target):
                    await query.answer(
                        "The owner can't be banned." if lang == "en"
                        else "لا يمكن حظر المالك.", show_alert=True)
                    return
                if is_admin(target):
                    await query.answer(
                        "Admins can't be banned — remove the admin "
                        "first." if lang == "en" else
                        "لا يمكن حظر مسؤول — أزل الإدارة أولًا.",
                        show_alert=True)
                    return
            store.set_banned(target, not u["banned"])
        await _redispatch(update, context, f"adm:user:{target}", adm_cb)

    elif action == "tickets":
        tickets = store.list_open_tickets(50)
        en = lang == "en"
        if not tickets:
            await show(update, "No open tickets." if en else "لا تذاكر مفتوحة.",
                       kb([[btn(t(lang, "btn_back"), "adm:home")]]))
            return
        # Priority-support users (Gold+ tiers) sort first, badged ⚡.
        tickets.sort(key=lambda tk: 0 if store.user_tier(
            tk["user_id"])["priority"] else 1)
        rows = []
        for tk in tickets[:20]:
            u = store.get_user(tk["user_id"]) or {}
            badge = "⚡ " if store.user_tier(tk["user_id"])["priority"] else ""
            label = f"{badge}💬 #{tk['id']} — {u.get('name') or tk['user_id']} — {tk['status']}"
            rows.append([btn(label, f"adm:ticket:{tk['id']}")])
        rows.append([btn(t(lang, "btn_back"), "adm:home")])
        await show(update, "💬 <b>Open tickets</b>" if en else "💬 <b>التذاكر المفتوحة</b>", kb(rows))

    elif action == "ticket":
        tid = int(parts[2])
        tk = store.get_ticket(tid)
        if not tk:
            await query.answer("Ticket not found.", show_alert=True)
            return
        en = lang == "en"
        lines = [(f"💬 <b>Ticket #{tid}</b> — user <code>{tk['user_id']}</code> — {tk['status']}")
                 if en else
                 (f"💬 <b>تذكرة #{tid}</b> — مستخدم <code>{tk['user_id']}</code> — {tk['status']}"), ""]
        for m in store.ticket_messages(tid, 8):
            who = "👤" if m["sender"] == "user" else "🛠"
            body = m["text"] or ("🖼 photo" if m["photo_id"] else "")
            lines.append(f"{who} {body}")
        rows = [
            [btn("✏️ Reply" if en else "✏️ رد", f"adm:ticket_reply:{tid}"),
             btn("🔒 Close" if en else "🔒 إغلاق", f"adm:ticket_close:{tid}")],
            [btn(t(lang, "btn_back"), "adm:tickets")],
        ]
        await show(update, "\n".join(lines), kb(rows))

    elif action == "ticket_reply":
        tid = int(parts[2])
        store.set_state(user_id, "adm_ticket_reply", {"tid": tid})
        await show(update, f"Send your reply for ticket #{tid} (text or photo):"
                   if lang == "en" else f"أرسل ردك على التذكرة #{tid} (نص أو صورة):")

    elif action == "ticket_close":
        tid = int(parts[2])
        tk = store.get_ticket(tid)
        if tk and store.close_ticket(tid):
            await query.answer("🔒")
            ulang = lang_of(tk["user_id"])
            try:
                await context.bot.send_message(
                    tk["user_id"], t(ulang, "support_closed_user", tid=tid),
                    parse_mode=ParseMode.HTML)
            except Exception:
                pass
        await _redispatch(update, context, "adm:tickets", adm_cb)

    elif action == "broadcast":
        rows = [
            [btn("📝 Plain message", "adm:bc_plain")],
            [btn("🗂 Templates", "adm:bct_list"),
             btn("🕒 Scheduled", "adm:bcj_list")],
            [btn("🔥 Price Drop (promo announce)", "adm:bcast_pd")],
            [btn("📦 New Stock announce", "adm:bcast_ns")],
            [btn("📦 Restock Digest (multi-product)", "adm:bcast_rd")],
            [btn(t(lang, "btn_back"), "adm:home")],
        ]
        await show(update,
                   "📣 <b>Broadcast</b>\n\nPick a template. A plain "
                   "broadcast accepts anything you send next — text "
                   "(premium emoji preserved exactly), photo, video, GIF, "
                   "sticker, voice, audio, file or video note.", kb(rows))

    elif action == "bc_confirm":
        state, sdata = store.get_state(user_id)
        if state != "adm_bc_preview":
            return
        store.clear_state(user_id)
        content = sdata.get("content")
        if not content:
            # legacy preview shape (text/photo_id) — still honoured
            content = (sdata.get("text", ""), sdata.get("photo_id"))
        # Section I: the fanout (one copyMessage per user) runs as a
        # background task — the Confirm tap returns immediately
        # instead of holding the handler for the whole send. The
        # progress card still edits in place from inside the task.
        _spawn(run_broadcast(update, context, content))

    elif action == "bc_cancel":
        store.clear_state(user_id)
        await show(update, t(lang, "cancelled"), kb([[btn(t(lang, "btn_back"), "adm:home")]]))

    # ---------- broadcast templates + scheduling (wave 3) ----------
    elif action == "bct_list":
        rows = [[btn(f"🗂 {tpl['name']}", f"adm:bct_view:{tpl['id']}")]
                for tpl in store.list_broadcast_templates()]
        rows.append([btn("➕ New template", "adm:bct_new")])
        rows.append([btn(t(lang, "btn_back"), "adm:broadcast")])
        await show(update, "🗂 <b>Broadcast templates</b>\n\nPick a "
                           "template to preview, schedule or delete.",
                   kb(rows))

    elif action == "bct_new":
        store.set_state(user_id, "adm_bct_name", {"want_content": True})
        await show(update, "🗂 Send a name for the new template:")

    elif action == "bct_view":
        tid = int(parts[2])
        tpl = store.get_broadcast_template(tid)
        if not tpl:
            await _redispatch(update, context, "adm:bct_list", adm_cb)
            return
        desc = _bc_desc_from_payload(tpl["body_text"],
                                     tpl["entities_json"],
                                     tpl["photo_file_id"])
        try:
            await _bc_resend(context.bot, user_id, desc)
        except Exception:
            pass
        rows = [[btn("🕒 Schedule", f"adm:bcs_tpl:{tid}"),
                 btn("🗑 Delete", f"adm:bct_del:{tid}")],
                [btn(t(lang, "btn_back"), "adm:bct_list")]]
        await show(update, f"🗂 <b>{html.escape(tpl['name'])}</b> — "
                           f"the message above is exactly what "
                           f"recipients will get.", kb(rows))

    elif action == "bct_del":
        tid = int(parts[2])
        store.delete_broadcast_template(tid)
        await query.answer("🗑 Deleted")
        await _redispatch(update, context, "adm:bct_list", adm_cb)

    elif action == "bct_save":
        state, sdata = store.get_state(user_id)
        if state != "adm_bc_preview":
            return
        payload = _bc_payload_from_desc(sdata.get("content"))
        if payload is None:
            await query.answer("Templates hold text or photo "
                               "content only.", show_alert=True)
            return
        store.set_state(user_id, "adm_bct_name",
                        {"payload": list(payload)})
        await show(update, "🗂 Send a name for this template:")

    elif action == "bcs_tpl":
        tid = int(parts[2])
        tpl = store.get_broadcast_template(tid)
        if not tpl:
            await query.answer("Template is gone.", show_alert=True)
            return
        store.set_state(user_id, "adm_bcs",
                        {"template_id": tid, "payload": None})
        text, markup = _bc_schedule_parts(
            f"Template: <b>{html.escape(tpl['name'])}</b>")
        await show(update, text, markup)

    elif action == "bcs_fresh":
        state, sdata = store.get_state(user_id)
        if state != "adm_bc_preview":
            return
        payload = _bc_payload_from_desc(sdata.get("content"))
        if payload is None:
            await query.answer("Scheduled broadcasts hold text or "
                               "photo content only.", show_alert=True)
            return
        store.set_state(user_id, "adm_bcs",
                        {"template_id": None, "payload": list(payload)})
        text, markup = _bc_schedule_parts("Your staged message")
        await show(update, text, markup)

    elif action == "bcs_in":
        hours = int(parts[2])
        state, sdata = store.get_state(user_id)
        if state != "adm_bcs":
            return
        await _bc_create_job_from_state(
            update, context, sdata, int(time.time()) + hours * 3600)

    elif action == "bcs_custom":
        state, sdata = store.get_state(user_id)
        if state != "adm_bcs":
            return
        store.set_state(user_id, "adm_bcs_when", sdata)
        await show(update, "Send when it should go out:\n"
                           "• a number = hours from now (e.g. 5 or 0.5)\n"
                           "• or an absolute UTC time: YYYY-MM-DD HH:MM")

    elif action == "bcj_list":
        lines = ["🕒 <b>Scheduled broadcasts</b>", ""]
        rows = []
        pending = (store.list_broadcast_jobs(status="pending")
                   + store.list_broadcast_jobs(status="sending"))
        names = {tpl["id"]: tpl["name"]
                 for tpl in store.list_broadcast_templates()}
        if pending:
            for j in pending:
                when = time.strftime("%m-%d %H:%M UTC",
                                     time.gmtime(j["send_ts"]))
                src_name = (names.get(j["template_id"])
                            if j["template_id"] else None) or "One-off"
                lines.append(f"#{j['id']} · {when} · "
                             f"{html.escape(src_name)} · {j['status']}")
                if j["status"] in ("pending", "sending"):
                    rows.append([btn(f"❌ Cancel #{j['id']}",
                                     f"adm:bcj_cancel:{j['id']}")])
        else:
            lines.append("Nothing scheduled.")
        sent = store.list_broadcast_jobs(status="sent", limit=5)
        if sent:
            lines += ["", "<b>Recently sent</b>"]
            for j in sent:
                lines.append(f"#{j['id']} · ✅ {j['delivered_count']}"
                             f" · ❌ {j['failed_count']}")
        rows.append([btn(t(lang, "btn_back"), "adm:broadcast")])
        await show(update, "\n".join(lines), kb(rows))

    elif action == "bcj_cancel":
        jid = int(parts[2])
        if store.cancel_broadcast_job(jid):
            await query.answer("🗑 Cancelled")
        else:
            await query.answer("Already sent or gone.",
                               show_alert=True)
        await _redispatch(update, context, "adm:bcj_list", adm_cb)

    elif action == "pay":
        effective = pay_addresses()
        overrides = store.pay_addr_overrides()
        lines = ["💳 <b>Payment addresses</b>",
                 "Coins with an address appear as top-up buttons. "
                 "Network labels are editable per coin.", ""]
        rows = []
        seen = set()
        for coin_id, _sym, _net in COIN_REGISTRY:
            seen.add(coin_id)
            addr = effective.get(coin_id)
            src = "DB" if coin_id in overrides else ("config" if addr else "—")
            short = (addr[:14] + "…") if addr and len(addr) > 16 else (addr or "not set")
            lines.append(f"{pe(coin_slot(coin_id), '🪙')} "
                         f"<b>{coin_label(coin_id)}</b> [{src}]: "
                         f"<code>{short}</code>")
            rows.append([ibtn(f"Address {coin_id}",
                              f"adm:pay_set:{coin_id}",
                              slot=coin_slot(coin_id)),
                         ibtn("Network", f"adm:pay_net:{coin_id}",
                              slot="link")])
        for coin in pay_coins():
            if coin in seen:
                continue
            addr = effective.get(coin)
            short = (addr[:14] + "…") if addr and len(addr) > 16 else (addr or "not set")
            lines.append(f"{pe(coin_slot(coin), '🪙')} <b>{coin}</b>: "
                         f"<code>{short}</code>")
            rows.append([ibtn(coin, f"adm:pay_set:{coin}",
                              slot=coin_slot(coin))])
        rows.append([btn(t(lang, "btn_back"), "adm:home")])
        await show(update, "\n".join(lines), kb(rows))

    elif action == "pay_set":
        coin = parts[2]
        store.set_state(user_id, "adm_pay_set", {"coin": coin})
        await show(update,
                   (f"Send the new {coin} address.\nSend <b>-</b> to hide the coin, "
                    f"or <b>default</b> to drop the in-bot override and use config.env."
                    if lang == "en" else
                    f"أرسل عنوان {coin} الجديد.\nأرسل <b>-</b> لإخفاء العملة، "
                    f"أو <b>default</b> لحذف التجاوز والعودة إلى config.env."))

    elif action == "settings":
        rows = [
            [btn("🏪 Shop", "adm:setgroup:shop"),
             btn("💰 Money", "adm:setgroup:money")],
            [btn("📡 Channels", "adm:setgroup:channels"),
             btn("📝 Texts", "adm:setgroup:texts")],
            [btn("🖥 System", "adm:setgroup:system"),
             btn("🔔 Alerts", "adm:setgroup:alerts")],
            [btn(t(lang, "btn_back"), "adm:home")],
        ]
        text = (f"⚙️ <b>Settings</b>\n\nShop: {html.escape(shop_name('en'))}\n"
                f"Support: {'ON' if support_enabled() else 'OFF'} · "
                f"Referral reward: {fmt_usd(referral_reward_cents())} · "
                f"Low-stock threshold: {low_stock_threshold()}")
        await show(update, text, kb(rows))

    elif action == "set_name_en":
        store.set_state(user_id, "adm_set_name", {"which": "shop_name_en"})
        await show(update, "Send the shop name in English:" if lang == "en"
                   else "أرسل اسم المتجر بالإنجليزية:")

    elif action == "set_name_ar":
        store.set_state(user_id, "adm_set_name", {"which": "shop_name_ar"})
        await show(update, "Send the shop name in Arabic:" if lang == "en"
                   else "أرسل اسم المتجر بالعربية:")

    elif action == "set_support":
        store.set_setting("support_on", "0" if support_enabled() else "1")
        await _redispatch(update, context, "adm:settings", adm_cb)

    elif action == "balance":
        store.set_state(user_id, "adm_balance", {})
        await show(update, "Send: USER_ID AMOUNT  (e.g. 123456 +10  or  123456 -5)"
                   if lang == "en" else "أرسل: رقم المستخدم المبلغ  (مثال: 123456 +10  أو  123456 -5)")


async def adm_cb_relist_cats(update, lang):
    rows = []
    for cat in store.list_categories():
        rows.append([btn(f"📂 {cname_plain(cat)} / {cname_plain(cat, ar=True)}", f"adm:cat:{cat['id']}")])
    rows.append([btn(t(lang, "btn_back"), "adm:home")])
    await show(update, t(lang, "adm_btn_cats"), kb(rows))


# --------------------------------------------------------------------------
# admin v2 handler: product editor fields, stock manager, exports,
# redeem codes, settings groups, channel posts, template preview
# --------------------------------------------------------------------------
async def post_product_to_channel(bot, channel, p):
    """Post the product card to the configured channel with ONE [Buy]
    deep-link button (lands on the product purchase page). Returns
    the posted message link when one can be built.

    FIDELITY (section M; owner 2026-11-28 12:51 IST): the channel
    post must be EXACTLY the card the owner set — his photo bound
    INTO the rich message, his premium emojis, AND the full rich
    formatting (info table, bold values, the collapsed <details>
    About + hint, bulk-tier dividers, title line) as rendered
    in-bot by show_product_card. The old direct post failed all
    three: the photo went as a SEPARATE send_photo with only the
    name as caption, and a bot-posted channel message loses its
    custom_emoji entities (and degrades the rich body) at rest.
    So the post rides the proven feed route: ONE rich message is
    staged in the owner's DM carrying product_card_rich_html(p)
    byte-identically + the product_card_media(p) binding + the
    Buy markup, then forwarded into the channel (a forward carries
    the staged message WHOLE), then the stage copy is deleted.
    If the forward route raises, fall back to the previous direct
    behaviour (separate photo + direct rich) and log the fallback
    — a plain post beats no post."""
    text = product_page_text(p)
    markup = kb([[ibtn("🛒 Buy", url=product_deep_link(p), slot="products",
                       style="primary")]])
    try:
        fwd = await _post_feed_via_stage(
            SimpleNamespace(bot=bot), channel,
            product_card_rich_html(p), text, markup,
            media=product_card_media(p))
        return _channel_message_link(channel, fwd)
    except Exception:
        log.warning("product channel post: stage-forward failed for "
                    "product %s — direct fallback", p.get("id"),
                    exc_info=True)
    photo = (p.get("photo_file_id") or "").strip()
    if photo:
        await bot.send_photo(channel, photo,
                             caption=f"<b>{pname_html(p)}</b>",
                             parse_mode=ParseMode.HTML)
    result = await rich.send_rich(bot, channel, product_rich_html(p), text,
                                  markup)
    if isinstance(result, dict):
        mid = result.get("message_id")
        if mid and isinstance(channel, str) and channel.startswith("@"):
            return f"https://t.me/{channel[1:]}/{mid}"
        return None
    return getattr(result, "link", None)


def dummy_order_for(p):
    """A dummy order for template previews — dummy data ONLY."""
    dtype = delivery_type_of(p)
    if dtype == "mailpass":
        items = ["Email: demo@example.com\nPassword: demo-password\n"
                 "Mail Access: https://mail.example.com"]
    elif dtype == "link":
        items = ["https://example.com/demo-link"]
    elif dtype in ("file_unique", "file_shared"):
        items = ["demo-file.pdf"]
    else:
        items = ["DEMO-CODE-0001"]
    return {"id": 12345, "quantity": 1, "delivery_texts": items,
            "total_cents": Store.unit_price_for(p, 1),
            "created_ts": int(time.time())}


def preview_delivery_text(p, template=None, instructions=None,
                          template_emoji=None, instructions_emoji=None):
    clone = dict(p)
    if template is not None:
        clone["delivery_template"] = template
    if instructions is not None:
        clone["delivery_instructions"] = instructions
    if template_emoji is not None:
        clone["delivery_template_emoji"] = template_emoji
    if instructions_emoji is not None:
        clone["delivery_instructions_emoji"] = instructions_emoji
    return render_delivery_message(clone, dummy_order_for(clone))


def orders_csv(status=None):
    import csv
    import io
    buf = io.StringIO()
    writer = csv.writer(buf)
    writer.writerow(["id", "ref_code", "user_id", "product", "price_cents",
                     "status", "created_ts"])
    for o in store.list_orders_filtered(status, 5000):
        writer.writerow([o["id"], o.get("ref_code") or "", o["user_id"],
                         o["pname_en"], o["price_cents"], o["status"],
                         o["created_ts"]])
    return buf.getvalue()


def users_csv():
    import csv
    import io
    buf = io.StringIO()
    writer = csv.writer(buf)
    writer.writerow(["id", "username", "name", "balance_cents",
                     "spent_cents", "tier", "joined"])
    tiers = store.tiers()
    for uid in store.all_user_ids(non_banned_only=False):
        u = store.get_user(uid) or {}
        spent = store.user_order_stats(uid)["spent_cents"]
        tier = store.tier_for_spent(spent, tiers)
        joined = (time.strftime("%Y-%m-%d", time.gmtime(u["created_ts"]))
                  if u.get("created_ts") else "")
        writer.writerow([uid, u.get("username") or "", u.get("name") or "",
                         u.get("balance_cents", 0), spent, tier["name"],
                         joined])
    return buf.getvalue()


def stock_alert_default(stock_before):
    raw = store.get_setting("stock_alert_default")
    if raw in ("0", "1"):
        return raw == "1"
    return stock_before == 0


ALERT_KINDS = ("purchases", "topups", "referrals", "tickets", "newusers",
               "refunds", "redeems", "stock", "low_stock", "credits",
               "gifts", "coupons")
FEED_KINDS = ("credits", "purchases", "referrals")


def _mailpass_item_parts(item):
    """Split a stored/pasted mailpass item into its parts: labelled
    fields (or the one-line split) + the free-text instruction lines
    (any non-label lines — the admin's words, kept verbatim)."""
    fields = parse_mail_fields(item)
    if not fields["email"]:
        pair = split_mailpass_line(item)
        if pair:
            fields["email"], fields["password"] = pair
    prose = []
    if "\n" in str(item or ""):
        for line in str(item).splitlines():
            if not line.strip() or _MAIL_LABEL_RE.match(line):
                continue
            prose.append(line)
    return {"email": fields["email"], "password": fields["password"],
            "mail_access": fields["mail_access"],
            "instructions": "\n".join(prose)}


def _compose_mailpass_item(email, password, mail_access, instructions):
    """The canonical stored shape of a mailpass item (owner 2026-11-28):
    Email: / Password: / Mail Access: (only when given), a blank line,
    then the instructions (only when given) — the admin's exact words."""
    lines = [f"Email: {email}", f"Password: {password}"]
    if mail_access:
        lines.append(f"Mail Access: {mail_access}")
    if instructions:
        lines.append("")
        lines.append(instructions)
    return "\n".join(lines)


def _stage_history_scan(user_id, pid, history_items, duplicates_count,
                        alert_on, stock_before, plan_id=None):
    """Stage an adm_scan_preview state holding ONLY sold-before
    leftovers, so a result card's [♻️ Add them back] / [View details]
    buttons (adm:hist_add_all / adm:scan_history) stay live after a
    finish that committed the addable items — the same staging the
    scan_confirm partial branch performs inline (rider 2026-11-28).
    `plan_id` rides along so an [Add them back] on a plan load files
    the revived items into the plan's pool, not the product pool."""
    store.set_state(user_id, "adm_scan_preview", {
        "pid": pid,
        "scan": {"items": [],
                 "scanned": len(history_items) + int(duplicates_count
                                                     or 0),
                 "duplicates": int(duplicates_count or 0),
                 "skipped": [],
                 "history_duplicates": len(history_items),
                 "history_items": list(history_items)},
        "alert": alert_on, "clean": None,
        "stock_before": stock_before, "raw": "",
        "detected": None, "kind_override": None,
        "plan_id": plan_id})


async def _finish_stock_add(update, context, pid, items, alert_on,
                            stock_before, item_emojis=None,
                            history_count=0, duplicates_count=0,
                            plan_id=None):
    """Write confirmed stock items + the shared post-add effects
    (last-load record, stock-watch alerts, optional stock broadcast,
    low-stock admin DMs). Used by the scan confirm AND the single-item
    mailpass wizard. `item_emojis` (batch-notes rider) is an optional
    list parallel to `items` of JSON custom-emoji sidecars stored on
    each code row. `plan_id` files the items into that plan's pool
    (None = the product-level pool, as before)."""
    user_id = update.effective_user.id
    lang = lang_of(user_id)
    p = store.get_product(pid)
    added, skipped_unsold, skipped_sold = \
        store.add_codes_report_detailed(pid, items, item_emojis,
                                        plan_id=plan_id)
    skipped_existing = len(skipped_unsold) + len(skipped_sold)
    _record_last_load(pid, added)
    stock_now = store.pool_stock(p)
    # Finish honesty (rider 2026-11-28): never a bare count — when
    # fewer items landed than were staged, the message says how many
    # were skipped as already-existing (in stock or sold before).
    if skipped_existing and added == 0:
        result_text = (
            f"⚠️ Added 0 items — all {skipped_existing} already "
            f"existed in this product (in stock or sold before). "
            f"Stock now: {stock_now}")
    elif duplicates_count and added == 0:
        # VERIFY L1 (2026-11-28): a duplicate-only paste explains
        # itself too — the scan filtered the duplicates out before
        # this function ran, so without the threaded count the
        # result was a bare "✅ Added 0 items" with no reason.
        result_text = (
            f"⚠️ Added 0 items — the {duplicates_count} pasted "
            f"item(s) were already in this product's stock "
            f"(duplicates). Stock now: {stock_now}")
    elif skipped_existing:
        result_text = (
            f"✅ Added {added} items. Stock now: {stock_now}\n"
            f"♻️ {skipped_existing} already existed — skipped.")
    else:
        result_text = f"✅ Added {added} items. Stock now: {stock_now}"
    if duplicates_count and added > 0:
        result_text += (
            f"\n♻️ {duplicates_count} pasted item(s) were already "
            f"in stock — duplicates, skipped.")
    rows = [[btn(t(lang, "btn_back"), f"adm:prod:{pid}")]]
    if history_count:
        # Sold-before leftovers (rider 2026-11-28): the result names
        # them and carries the remedy buttons; scan_confirm kept the
        # staged scan (history only) alive so both buttons work.
        result_text += (f"\n♻️ {history_count} pasted item(s) were "
                        f"already sold from this product before — "
                        f"not added.")
        rows = [[ibtn(f"♻️ Add them back ({history_count})",
                      "adm:hist_add_all", slot="check",
                      style="success"),
                 ibtn("View details", "adm:scan_history",
                      slot="custom")],
                [btn(t(lang, "btn_back"), f"adm:prod:{pid}")]]
    elif skipped_sold:
        # SAFETY NET (rider 2026-11-28, owner live finding): the
        # scan classified NONE of these as history, yet insert-time
        # dedupe just skipped them against SOLD rows — the two
        # matchers disagreed (the mailpass canonical-form gap was
        # the proven case; this net holds for ANY residual one).
        # Stage exactly those skipped sold-matching texts as a
        # history scan so this card carries the SAME remedy as the
        # classified path — [Add them back] force re-adds them via
        # the existing adm:hist_add_all handler (which also fires
        # the restock alerts); UNSOLD duplicates never earn it.
        n = len(skipped_sold)
        result_text += (f"\n♻️ {n} pasted item(s) were already "
                        f"sold from this product before — not added.")
        _stage_history_scan(user_id, pid, skipped_sold,
                            len(skipped_unsold), alert_on, stock_before,
                            plan_id=plan_id)
        rows = [[ibtn(f"♻️ Add them back ({n})",
                      "adm:hist_add_all", slot="check",
                      style="success"),
                 ibtn("View details", "adm:scan_history",
                      slot="custom")],
                [btn(t(lang, "btn_back"), f"adm:prod:{pid}")]]
    await show(update, result_text, kb(rows))
    await maybe_fire_restock_alerts(context, pid, stock_before)
    # DEFECT FIX (owner 2026-11-28): the automatic New Stock alert fires
    # ONLY for a committed load — added is add_codes' actual inserted
    # count and the card re-reads the post-commit stock. A fully
    # skipped/deduped load (added == 0) fires NO alert; the admin keeps
    # the scan summary showing the skips. (Phase 0.10: routed through
    # the ONE shared notify_stock_added.)
    if alert_on and added >= 1:
        await notify_stock_added(context, user_id,
                                 store.get_product(pid), added)
    await maybe_stock_alerts(context, pid)


async def _mp_wizard_next(update, context):
    """Single-item mailpass wizard (owner 2026-11-28): after a single
    mailpass item is confirmed, ask — only for the parts still missing —
    'Add a Mail Access link?' then 'Add instructions / notes?', then
    compose the ONE stored item and write it."""
    user_id = update.effective_user.id
    state, data = store.get_state(user_id)
    if state not in ("adm_mp_wizard", "adm_mp_link", "adm_mp_notes"):
        return
    if not data.get("mail_access") and not data.get("link_done"):
        await show(update,
                   f"{pe('link', '🔗')} <b>MAIL ACCESS</b>\n\n"
                   f"Add a Mail Access link for this item?",
                   kb([[ibtn("Yes — add link", "adm:mp_link_yes",
                             slot="check", style="success"),
                        ibtn("Skip", "adm:mp_link_skip", slot="arrow")]]))
        return
    if not data.get("instructions") and not data.get("notes_done"):
        await show(update,
                   f"{pe('pencil', '📝')} <b>INSTRUCTIONS</b>\n\n"
                   f"Add instructions / notes for this item?",
                   kb([[ibtn("Yes — add notes", "adm:mp_notes_yes",
                             slot="check", style="success"),
                        ibtn("Skip", "adm:mp_notes_skip", slot="arrow")]]))
        return
    parts = _mailpass_item_parts(data["item"])
    composed = _compose_mailpass_item(
        parts["email"], parts["password"],
        data.get("mail_access") or parts["mail_access"],
        data.get("instructions") or parts["instructions"])
    pid = data["pid"]
    alert_on = data.get("alert")
    stock_before = data.get("stock_before")
    history_items = list(data.get("history_items") or [])
    duplicates_count = int(data.get("duplicates_count") or 0)
    store.clear_state(user_id)
    if history_items:
        # Threaded scan leftovers (rider 2026-11-28): keep them
        # actionable on the wizard's result card.
        _stage_history_scan(user_id, pid, history_items,
                            duplicates_count, alert_on, stock_before,
                            plan_id=data.get("plan_id"))
    await _finish_stock_add(update, context, pid, [composed], alert_on,
                            stock_before,
                            history_count=len(history_items),
                            duplicates_count=duplicates_count,
                            plan_id=data.get("plan_id"))


async def _mp_batch_prompt(update, pid, need_count, total):
    """Bulk mailpass load (wave 2.1 rider): some items in the staged
    batch carry no Mail Access link of their own (the one-line
    email:pass form parses to mail_access="") — ask ONCE for the
    batch link before anything is written. The product's remembered
    link (kv last_mail_access:<pid>) is shown with a Use-last quick
    button when one exists."""
    last = (store.get_setting(f"last_mail_access:{pid}") or "").strip()
    lines = [f"{pe('link', '🔗')} <b>MAIL ACCESS</b>",
             "",
             f"{need_count} of {total} items have no Mail Access link "
             f"of their own. Send the Mail Access link for this "
             f"batch, or - for none."]
    if last:
        lines.append(f"Last used for this product: "
                     f"<code>{html.escape(last)}</code>")
    rows = []
    if last:
        rows.append([ibtn("Use last link", "adm:mp_batch_last",
                          slot="check", style="success")])
    rows.append([ibtn(t(lang_of(update.effective_user.id), "btn_cancel"),
                      "adm:scan_cancel", slot="cross", style="danger")])
    await show(update, "\n".join(lines), kb(rows))


async def _mp_batch_notes_prompt(update, data):
    """Batch-notes step (wave 2.2 rider): AFTER the Mail Access
    answer, ask ONCE for the batch's delivery instructions. The card
    shows the product's current instructions with a 'Use product's
    notes' quick button; the admin may send NEW notes (premium
    entities captured like the product instructions save path),
    applied to THIS batch's composed items only — the product row is
    never mutated — or '-' for none. Cancelling here discards the
    whole batch (nothing was written yet)."""
    pid = data["pid"]
    p = store.get_product(pid) or {}
    current = (p.get("delivery_instructions") or "").strip()
    lines = [f"{pe('pencil', '📝')} <b>BATCH NOTES</b>",
             "",
             f"Notes (delivery instructions) for this batch? They "
             f"apply to the {len(data['need'])} composed items of "
             f"this batch only. Send new notes, or - for none.",
             "",
             "Product's current instructions:",
             html.escape(current) if current else "—"]
    rows = []
    if current:
        rows.append([ibtn("Use product's notes",
                          "adm:mp_batch_notes_prod",
                          slot="check", style="success")])
    rows.append([ibtn(t(lang_of(update.effective_user.id), "btn_cancel"),
                      "adm:scan_cancel", slot="cross", style="danger")])
    await show(update, "\n".join(lines), kb(rows))


async def _mp_batch_to_notes(update, access):
    """Transition the staged batch from the Mail Access step to the
    notes step (the access answer rides in the state data)."""
    user_id = update.effective_user.id
    state, data = store.get_state(user_id)
    if state != "adm_mp_batch_link":
        return
    data["access"] = access
    store.set_state(user_id, "adm_mp_batch_notes", data)
    await _mp_batch_notes_prompt(update, data)


async def _mp_batch_finish(update, context, access, notes=None,
                           notes_spans=None):
    """Commit a staged bulk mailpass batch with the batch Mail
    Access link: the items that had no access of their own are
    composed canonically WITH the chosen access; items that arrived
    WITH their own Mail Access stay byte-for-byte untouched. A newly
    given link replaces the product's remembered one.

    Batch notes (wave 2.2 rider): a non-empty `notes` REPLACES the
    composed items' instructions for THIS batch only (the product
    row is never mutated); its premium-emoji spans ride each code
    row's emoji sidecar into the order's delivery rendering.
    notes=None/'' keeps each item's own prose."""
    user_id = update.effective_user.id
    state, data = store.get_state(user_id)
    if state not in ("adm_mp_batch_link", "adm_mp_batch_notes"):
        return
    pid = data["pid"]
    items = list(data["items"])
    item_emojis = [""] * len(items)
    for idx in data["need"]:
        parts = _mailpass_item_parts(items[idx])
        instructions = notes if notes else parts["instructions"]
        composed = _compose_mailpass_item(
            parts["email"], parts["password"], access, instructions)
        items[idx] = composed
        if notes and notes_spans:
            base = len(composed) - len(notes)
            if base >= 0 and composed.endswith(notes):
                item_emojis[idx] = emoji_sidecar_dumps(
                    [dict(s, start=s["start"] + base)
                     for s in notes_spans])
    if access:
        store.set_setting(f"last_mail_access:{pid}", access)
    alert_on = data.get("alert")
    stock_before = data.get("stock_before")
    history_items = list(data.get("history_items") or [])
    duplicates_count = int(data.get("duplicates_count") or 0)
    store.clear_state(user_id)
    if history_items:
        # Threaded scan leftovers (rider 2026-11-28): keep them
        # actionable on the batch result card.
        _stage_history_scan(user_id, pid, history_items,
                            duplicates_count, alert_on, stock_before,
                            plan_id=data.get("plan_id"))
    await _finish_stock_add(update, context, pid, items, alert_on,
                            stock_before, item_emojis,
                            history_count=len(history_items),
                            duplicates_count=duplicates_count,
                            plan_id=data.get("plan_id"))


async def _scan_expired(query):
    """VERIFY L2 (2026-11-28): a stale-state tap on the scan-history
    family (details / back / add-anyway / add-all-back after the
    staged scan was replaced or cleared) gets a VISIBLE answer —
    never a silent return that reads as a dead button."""
    try:
        await query.answer("This scan has expired — paste the "
                           "stock again", show_alert=True)
    except Exception:
        pass


async def adm2_cb(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    user_id = update.effective_user.id
    lang = lang_of(user_id)
    if not require_admin(update):
        await query.answer(t(lang, "not_admin"), show_alert=True)
        return
    try:
        await query.answer()
    except Exception:
        pass
    parts = query.data.split(":")
    action = parts[1] if len(parts) > 1 else ""

    def back_to_prod(pid):
        return kb([[btn(t(lang, "btn_back"), f"adm:prod:{pid}")]])

    # ---------- product delete (confirmed) ----------
    if action == "prod_del_yes":
        pid = int(parts[2])
        # FIX (wave-3 verification): end a live flash sale FIRST —
        # delete_product_smart clears the sale row, and without this
        # its channel announce post would be orphaned (and a soft
        # delete would even leave the sale pricing a hidden product).
        await end_flash_sale(context, pid)
        result = store.delete_product_smart(pid)
        await query.answer("🗑")
        note = {"soft": "Product hidden (soft-deleted; order history kept).",
                "hard": "Product deleted.",
                None: "Product not found."}[result]
        await show(update, f"🗑 {note}", kb([[btn(t(lang, "btn_back"), "adm:prods")]]))

    # ---------- product editor: simple field states ----------
    elif action in ("prod_promo", "prod_warranty", "prod_type",
                    "prod_duration_text", "prod_eta", "prod_input",
                    "prod_maxqty", "prod_tiers",
                    "prod_photo", "prod_template", "prod_instructions"):
        pid = int(parts[2])
        p = store.get_product(pid)
        if not p:
            await show_admin_panel(update, lang)
            return
        prompts = {
            "prod_promo": ("adm_prod_edit_promo",
                           "Send the promo as: PRICE HOURS (e.g. 2.25 48).\n"
                           "Send <b>-</b> to clear the promo."),
            "prod_warranty": ("adm_prod_edit_warranty",
                              "Send the warranty text (e.g. '7 days replacement').\n"
                              "Send <b>-</b> to clear it."),
            "prod_type": ("adm_prod_edit_type",
                          "Send the Type text (e.g. 'Digital Code'). "
                          "Send <b>-</b> to clear."),
            "prod_duration_text": ("adm_prod_edit_duration_text",
                                   "Send the Duration text (e.g. '15 days'). "
                                   "Send <b>-</b> to clear."),
            "prod_eta": ("adm_prod_edit_eta",
                         "Send the pre-order ETA text (e.g. '2–3 days') — "
                         "the delivery estimate buyers see. "
                         "Send <b>-</b> to clear."),
            "prod_input": ("adm_prod_edit_input",
                           "Send the input prompt buyers will see at "
                           "checkout (e.g. 'Your Muse Invite / Redeem "
                           "Code (6-char)') — right after they pick a "
                           "quantity, they are asked to send it, and "
                           "only then is the order placed. It lands on "
                           "the pending-order card for you. "
                           "Send <b>-</b> to clear."),
            "prod_maxqty": ("adm_prod_edit_maxqty",
                            "Send the max quantity per order (whole number ≥ 1):"),
            "prod_tiers": ("adm_prod_edit_tiers",
                           "Send bulk tiers, one per line: MIN_QTY PRICE\n"
                           "e.g.\n10 0.90\n100 0.75\n"
                           "Send <b>off</b> to clear all tiers."),
            "prod_photo": ("adm_prod_photo",
                           "Send the product photo. Send <b>-</b> as text to "
                           "remove the current photo."),
            "prod_template": ("adm_prod_edit_template",
                              "Send the delivery template for this product.\n"
                              "Placeholders: {order_id} {product} {quantity} "
                              "{unit_price} {total} {date} {item} {email} "
                              "{password} {mail_access} {instructions}\n"
                              "Send <b>-</b> to clear (global default applies). "
                              "You'll get a PREVIEW before saving."),
            "prod_instructions": ("adm_prod_edit_instructions",
                                  "Send the delivery instructions (appended "
                                  "via {instructions}). Send <b>-</b> to clear. "
                                  "You'll get a PREVIEW before saving."),
        }
        state, prompt = prompts[action]
        store.set_state(user_id, state, {"pid": pid})
        await show(update, admin_prompt("Product editor", prompt),
                   back_to_prod(pid))

    # ---------- product editor: delivery type picker ----------
    elif action == "prod_dtype":
        pid = int(parts[2])
        rows = [[btn(f"🚚 {dtype}", f"adm:prod_dtype_set:{pid}:{dtype}")]
                for dtype in DELIVERY_TYPES]
        rows.append([btn(t(lang, "btn_back"), f"adm:prod:{pid}")])
        await show(update, "Pick the delivery type:", kb(rows))

    elif action == "prod_dtype_set":
        pid, dtype = int(parts[2]), parts[3]
        if dtype in DELIVERY_TYPES:
            store.update_product(pid, delivery_type=dtype)
        await _redispatch(update, context, f"adm:prod:{pid}", adm_cb)

    # ---------- product editor: category picker ----------
    elif action == "prod_cat":
        pid = int(parts[2])
        rows = [[btn("➖ No category", f"adm:prod_cat_set:{pid}:0")]]
        for cat in store.list_categories():
            rows.append([btn(f"📂 {cat['name_en']}",
                             f"adm:prod_cat_set:{pid}:{cat['id']}")])
        rows.append([btn(t(lang, "btn_back"), f"adm:prod:{pid}")])
        await show(update, "Pick a category:", kb(rows))

    elif action == "prod_cat_set":
        pid, cat_id = int(parts[2]), int(parts[3])
        store.update_product(pid, category_id=cat_id if cat_id > 0 else None)
        await _redispatch(update, context, f"adm:prod:{pid}", adm_cb)

    # ---------- template preview save / discard ----------
    elif action == "tpl_save":
        state, sdata = store.get_state(user_id)
        if state != "adm_tpl_preview":
            return
        pid = sdata["pid"]
        fields = {}
        if "template" in sdata:
            fields["delivery_template"] = sdata["template"]
            fields["delivery_template_emoji"] = \
                sdata.get("template_emoji") or ""
        if "instructions" in sdata:
            fields["delivery_instructions"] = sdata["instructions"]
            fields["delivery_instructions_emoji"] = \
                sdata.get("instructions_emoji") or ""
        if fields:
            store.update_product(pid, **fields)
        store.clear_state(user_id)
        await show(update, "✅ Saved.", back_to_prod(pid))

    elif action == "tpl_discard":
        state, sdata = store.get_state(user_id)
        store.clear_state(user_id)
        pid = (sdata or {}).get("pid")
        await show(update, "❌ Discarded — nothing saved.",
                   back_to_prod(pid) if pid else kb([back_home_row(lang)]))

    # ---------- channel post + offer announce ----------
    elif action == "prod_post":
        pid = int(parts[2])
        p = store.get_product(pid)
        channel = post_channel_ref()
        if not p:
            await show_admin_panel(update, lang)
            return
        if not channel:
            await query.answer("Set the Post channel in Settings → Channels "
                               "first.", show_alert=True)
            return
        try:
            link = await post_product_to_channel(context.bot, channel, p)
        except Exception:
            await query.answer("Posting failed — is the bot an admin in "
                               "that channel?", show_alert=True)
            return
        note = f"📣 Posted to {channel}." + (f"\n{link}" if link else "")
        await show(update, note, back_to_prod(pid))

    elif action == "prod_offer":
        pid = int(parts[2])
        p = store.get_product(pid)
        if not p or not Store.promo_active(p):
            await query.answer("No active promo on this product.",
                               show_alert=True)
            return
        text, markup = offer_parts(p)
        await broadcast_card(context, user_id, text, markup)

    # ---------- stock manager ----------
    elif action == "stock":
        pid, page = int(parts[2]), int(parts[3])
        p = store.get_product(pid)
        if not p:
            await show_admin_panel(update, lang)
            return
        counts = store.stock_item_counts(pid)
        if counts is None:
            await show(update, "This product has no stock pool.",
                       back_to_prod(pid))
            return
        items = store.list_stock_items(pid, offset=page * 10, limit=10)
        lines = [f"📦 <b>Stock — {pname_html(p)}</b>",
                 f"Available: <b>{counts['available']}</b> · "
                 f"Sold: {counts['sold']} · Total: {counts['total']}", ""]
        rows = []
        for item in items:
            state_txt = (f"used by {item['used_by']}" if item["used_by"]
                         else "available")
            lines.append(f"#{item['id']} — {html.escape(str(item['label']))}"
                         f" — {state_txt}")
            if not item["used_by"]:
                rows.append([btn(f"🗑 Delete #{item['id']}",
                                 f"adm:stock_del:{item['kind']}:{item['id']}:{pid}:{page}")])
        nav = []
        if page > 0:
            nav.append(btn("⬅️ Prev", f"adm:stock:{pid}:{page - 1}"))
        if counts["total"] > (page + 1) * 10:
            nav.append(btn("Next ➡️", f"adm:stock:{pid}:{page + 1}"))
        if nav:
            rows.append(nav)
        rows.append([btn("🎟 Load stock", f"adm:codes_load:{pid}"),
                     btn("📤 Export unsold", f"adm:stock_export:{pid}")])
        rows.append([btn(t(lang, "btn_back"), f"adm:prod:{pid}")])
        await show(update, "\n".join(lines), kb(rows))

    elif action == "stock_del":
        kind, item_id, pid, page = parts[2], int(parts[3]), int(parts[4]), int(parts[5])
        rows = [[btn("🗑 Confirm delete",
                     f"adm:stock_del_yes:{kind}:{item_id}:{pid}:{page}"),
                 btn(t(lang, "btn_cancel"), f"adm:stock:{pid}:{page}")]]
        await show(update, f"Delete stock item #{item_id}? "
                           f"(only unused items can be deleted)", kb(rows))

    elif action == "stock_del_yes":
        kind, item_id, pid, page = parts[2], int(parts[3]), int(parts[4]), int(parts[5])
        if store.delete_stock_item(kind, item_id):
            await query.answer("🗑 Deleted")
            await maybe_stock_alerts(context, pid)
        else:
            await query.answer("Item is used or gone.", show_alert=True)
        await _redispatch(update, context, f"adm:stock:{pid}:{page}",
                          adm2_cb)

    elif action == "stock_export":
        pid = int(parts[2])
        p = store.get_product(pid)
        items = store.export_stock_items(pid)
        if not p or not items:
            await query.answer("No unsold items to export.", show_alert=True)
            return
        data = ("\n".join(items) + "\n").encode("utf-8")
        await update.effective_chat.send_document(
            document=_as_file(f"stock_product_{pid}.txt", data),
            filename=f"stock_product_{pid}.txt",
            caption=(f"📤 Unsold stock for {pname_plain(p)}: {len(items)} "
                     f"items (of {store.stock_item_counts(pid)['total']} total)"))

    # ---------- stock scan confirm / toggle / cancel ----------
    elif action == "scan_toggle":
        state, sdata = store.get_state(user_id)
        if state != "adm_scan_preview":
            return
        sdata["alert"] = not sdata.get("alert")
        store.set_state(user_id, "adm_scan_preview", sdata)
        p = store.get_product(sdata["pid"])
        text, markup = scan_preview_parts(
            p, sdata["scan"], sdata["alert"], sdata.get("clean"),
            detected=sdata.get("detected"),
            kind_override=sdata.get("kind_override"))
        await show(update, text, markup)

    elif action == "scan_kind":
        # Phase 0.7: the admin accepts the auto-detected kind — the
        # batch is re-parsed AS that kind and the preview re-renders
        # (nothing is written until Confirm).
        state, sdata = store.get_state(user_id)
        if state != "adm_scan_preview":
            return
        kind = parts[2] if len(parts) > 2 else ""
        if kind not in ("code", "link", "mailpass"):
            return
        pid = sdata["pid"]
        p = store.get_product(pid)
        if not p:
            return
        cleaned, _cr = clean_stock_text(sdata.get("raw") or "")
        sdata["scan"] = scan_stock_text(
            cleaned, p, store.export_stock_items(pid),
            kind_override=kind,
            used_texts=store.used_stock_items(pid))
        sdata["kind_override"] = kind
        store.set_state(user_id, "adm_scan_preview", sdata)
        text, markup = scan_preview_parts(
            p, sdata["scan"], sdata["alert"], sdata.get("clean"),
            detected=sdata.get("detected"), kind_override=kind)
        await show(update, text, markup)

    elif action == "scan_cancel":
        store.clear_state(user_id)
        await show(update, "❌ Cancelled — nothing was added.",
                   kb([[btn(t(lang, "btn_back"), "adm:codes")]]))

    elif action == "scan_history":
        # Rider 2026-11-28: the sold-before details view (full sale
        # story + per-item [Add anyway]) for the staged preview.
        state, sdata = store.get_state(user_id)
        if state != "adm_scan_preview":
            await _scan_expired(query)
            return
        p = store.get_product(sdata["pid"])
        if not p:
            await _scan_expired(query)
            return
        text, markup = scan_history_parts(p, sdata["scan"])
        await show(update, text, markup)

    elif action == "scan_back":
        state, sdata = store.get_state(user_id)
        if state != "adm_scan_preview":
            await _scan_expired(query)
            return
        p = store.get_product(sdata["pid"])
        if not p:
            await _scan_expired(query)
            return
        text, markup = scan_preview_parts(
            p, sdata["scan"], sdata["alert"], sdata.get("clean"),
            detected=sdata.get("detected"),
            kind_override=sdata.get("kind_override"))
        await show(update, text, markup)

    elif action == "hist_add":
        # [➕ Add anyway] on ONE sold-before item (rider 2026-11-28):
        # force-add it as a FRESH unsold code — the sold row stays
        # untouched as history — and re-render in place.
        state, sdata = store.get_state(user_id)
        if state != "adm_scan_preview":
            await _scan_expired(query)
            return
        try:
            idx = int(parts[2])
        except (IndexError, ValueError):
            await _scan_expired(query)
            return
        scan = sdata["scan"]
        history_items = scan.get("history_items") or []
        if not (0 <= idx < len(history_items)):
            await query.answer("That item is gone from the list.",
                               show_alert=True)
            return
        pid = sdata["pid"]
        item = history_items[idx]
        stock_before = store.pool_stock(store.get_product(pid))
        added, _skipped = store.add_codes_report(
            pid, [item], force=True, plan_id=sdata.get("plan_id"))
        history_items.pop(idx)
        scan["history_items"] = history_items
        scan["history_duplicates"] = max(
            0, int(scan.get("history_duplicates") or 0) - 1)
        if added:
            _record_last_load(pid, added)
            await query.answer("➕ Added back to stock")
            await maybe_fire_restock_alerts(context, pid, stock_before)
            await maybe_stock_alerts(context, pid)
        else:
            # An unsold twin landed meanwhile — a plain duplicate
            # now, not history.
            scan["duplicates"] = int(scan.get("duplicates") or 0) + 1
            await query.answer("Already in stock now.", show_alert=True)
        store.set_state(user_id, "adm_scan_preview", sdata)
        p = store.get_product(pid)
        if not p:
            return
        if history_items:
            text, markup = scan_history_parts(p, scan)
        else:
            text, markup = scan_preview_parts(
                p, scan, sdata["alert"], sdata.get("clean"),
                detected=sdata.get("detected"),
                kind_override=sdata.get("kind_override"))
        await show(update, text, markup)

    elif action == "hist_add_all":
        # [♻️ Add all back (N)] on the preview / zero-add result
        # (rider 2026-11-28): force-add EVERY sold-before item as
        # fresh unsold stock in one tap — same force path as the
        # per-item [Add anyway]; the sold rows stay untouched as
        # history — then re-render the preview with updated counts.
        state, sdata = store.get_state(user_id)
        if state != "adm_scan_preview":
            await _scan_expired(query)
            return
        scan = sdata["scan"]
        history_items = list(scan.get("history_items") or [])
        if not history_items:
            await query.answer("Nothing to add back.", show_alert=True)
            return
        pid = sdata["pid"]
        stock_before = store.pool_stock(store.get_product(pid))
        added, skipped_existing = store.add_codes_report(
            pid, history_items, force=True,
            plan_id=sdata.get("plan_id"))
        _record_last_load(pid, added)
        scan["history_items"] = []
        scan["history_duplicates"] = 0
        if skipped_existing:
            # Unsold twins already sit in live stock for these —
            # plain duplicates now, not history.
            scan["duplicates"] = int(scan.get("duplicates") or 0) \
                + skipped_existing
        store.set_state(user_id, "adm_scan_preview", sdata)
        if added:
            await query.answer(f"♻️ Added {added} back to stock")
            await maybe_fire_restock_alerts(context, pid, stock_before)
            await maybe_stock_alerts(context, pid)
        else:
            await query.answer("Already in stock now.", show_alert=True)
        p = store.get_product(pid)
        if not p:
            return
        text, markup = scan_preview_parts(
            p, scan, sdata["alert"], sdata.get("clean"),
            detected=sdata.get("detected"),
            kind_override=sdata.get("kind_override"))
        await show(update, text, markup)

    elif action == "scan_confirm":
        state, sdata = store.get_state(user_id)
        if state != "adm_scan_preview":
            return
        pid = sdata["pid"]
        p = store.get_product(pid)
        # Phase 0.7: an accepted kind override moves the product to
        # the batch's kind, so the stored items deliver as parsed.
        eff_kind = sdata.get("kind_override")
        if eff_kind and p and delivery_type_of(p) != eff_kind:
            store.update_product(pid, delivery_type=eff_kind)
            p = store.get_product(pid)
        items = sdata["scan"]["items"]
        # History threading (rider 2026-11-28): read the scan's
        # sold-before leftovers BEFORE the wizard/batch branches —
        # both used to return early and silently DROP them (their
        # finish calls passed history_count=0). They now ride the
        # branch state and are threaded into _finish_stock_add.
        history_items = sdata["scan"].get("history_items") or []
        scan_duplicates = int(sdata["scan"].get("duplicates") or 0)
        if (p and delivery_type_of(p) == "mailpass" and len(items) == 1):
            # Single-item mailpass add -> the wizard (owner 2026-11-28):
            # ask for the missing Mail Access / instructions parts
            # BEFORE anything is written.
            parts = _mailpass_item_parts(items[0])
            if not parts["mail_access"] or not parts["instructions"]:
                store.set_state(user_id, "adm_mp_wizard", {
                    "pid": pid, "item": items[0],
                    "alert": sdata.get("alert"),
                    "stock_before": sdata.get("stock_before"),
                    "mail_access": parts["mail_access"],
                    "instructions": parts["instructions"],
                    "link_done": False, "notes_done": False,
                    "history_items": history_items,
                    "duplicates_count": scan_duplicates,
                    "plan_id": sdata.get("plan_id")})
                await _mp_wizard_next(update, context)
                return
        if (p and delivery_type_of(p) == "mailpass" and len(items) >= 2):
            # Bulk mailpass (wave 2.1 rider, owner 2026-11-28): an
            # item with no Mail Access of its own — the one-line
            # email:pass form parses to mail_access="" — would be
            # stored WITHOUT an access line, silently; the bulk flow
            # never asked. Stage the batch and ask ONCE for the
            # batch link; nothing is written until the admin answers.
            # Batches where every item carries its own access (or
            # with nothing addable) commit directly, no prompt.
            need = [i for i, it in enumerate(items)
                    if not _mailpass_item_parts(it)["mail_access"]]
            if need:
                store.set_state(user_id, "adm_mp_batch_link", {
                    "pid": pid, "items": items, "need": need,
                    "alert": sdata.get("alert"),
                    "stock_before": sdata.get("stock_before"),
                    "history_items": history_items,
                    "duplicates_count": scan_duplicates,
                    "plan_id": sdata.get("plan_id")})
                await _mp_batch_prompt(update, pid, len(need),
                                       len(items))
                return
        if not items and history_items:
            # Zero-add confirm BECAUSE everything pasted was already
            # sold from this product (rider 2026-11-28, owner live
            # finding): say so plainly, and KEEP the staged scan
            # alive so this card's remedy buttons still work — the
            # old flow cleared the state and left a bare dead end.
            n = len(history_items)
            stock_now = store.pool_stock(p) if p else 0
            await show(update, (
                f"⚠️ Added 0 items — the {n} pasted item(s) were "
                f"already sold from this product before. "
                f"Stock now: {stock_now}\n\n"
                f"Add them back as fresh stock, or view the sale "
                f"details first."),
                kb([[ibtn(f"♻️ Add them back ({n})",
                          "adm:hist_add_all", slot="check",
                          style="success"),
                     ibtn("View details", "adm:scan_history",
                          slot="custom")],
                    [btn(t(lang, "btn_back"), f"adm:prod:{pid}")]]))
            return
        if history_items:
            # Partial add with sold-before items left over: the
            # addable items commit below, and the staged scan keeps
            # ONLY its history so the result card's [Add them back] /
            # [View details] buttons stay live.
            sdata["scan"] = {**sdata["scan"], "items": []}
            store.set_state(user_id, "adm_scan_preview", sdata)
        else:
            store.clear_state(user_id)
        await _finish_stock_add(update, context, pid, items,
                                sdata.get("alert"),
                                sdata.get("stock_before"),
                                history_count=len(history_items),
                                duplicates_count=int(
                                    sdata["scan"].get("duplicates")
                                    or 0),
                                plan_id=sdata.get("plan_id"))

    # ---------- single-item mailpass wizard ----------
    elif action == "mp_link_yes":
        state, data = store.get_state(user_id)
        if state != "adm_mp_wizard":
            return
        store.set_state(user_id, "adm_mp_link", data)
        await show(update,
                   f"{pe('link', '🔗')} <b>SEND THE MAIL ACCESS LINK</b>\n\n"
                   f"Send the link as one message — it is stored exactly "
                   f"as typed (never opened or read).",
                   kb([[ibtn(t(lang, "btn_cancel"), "adm:scan_cancel",
                             slot="cross", style="danger")]]))

    elif action == "mp_link_skip":
        state, data = store.get_state(user_id)
        if state != "adm_mp_wizard":
            return
        data["link_done"] = True
        store.set_state(user_id, "adm_mp_wizard", data)
        await _mp_wizard_next(update, context)

    elif action == "mp_notes_yes":
        state, data = store.get_state(user_id)
        if state != "adm_mp_wizard":
            return
        store.set_state(user_id, "adm_mp_notes", data)
        await show(update,
                   f"{pe('pencil', '📝')} <b>SEND THE INSTRUCTIONS</b>\n\n"
                   f"Send the instructions / notes as one message "
                   f"(multi-line is fine) — stored and delivered exactly "
                   f"as typed.",
                   kb([[ibtn(t(lang, "btn_cancel"), "adm:scan_cancel",
                             slot="cross", style="danger")]]))

    elif action == "mp_notes_skip":
        state, data = store.get_state(user_id)
        if state != "adm_mp_wizard":
            return
        data["notes_done"] = True
        store.set_state(user_id, "adm_mp_wizard", data)
        await _mp_wizard_next(update, context)

    elif action == "mp_batch_last":
        # Bulk mailpass batch link: apply the product's remembered
        # link (wave 2.1 rider), then the notes step (wave 2.2).
        state, data = store.get_state(user_id)
        if state != "adm_mp_batch_link":
            return
        last = (store.get_setting(
            f"last_mail_access:{data['pid']}") or "").strip()
        await _mp_batch_to_notes(update, last)

    elif action == "mp_batch_notes_prod":
        # Batch notes: use the product's CURRENT instructions (text
        # + premium sidecar) for this batch only — the product row
        # itself is not mutated (wave 2.2 rider).
        state, data = store.get_state(user_id)
        if state != "adm_mp_batch_notes":
            return
        p = store.get_product(data["pid"]) or {}
        notes = (p.get("delivery_instructions") or "").strip()
        spans = emoji_sidecar_loads(
            p.get("delivery_instructions_emoji"))
        await _mp_batch_finish(update, context,
                               (data or {}).get("access") or "",
                               notes=notes, notes_spans=spans)

    elif action == "files_done":
        state, sdata = store.get_state(user_id)
        if state != "adm_files":
            return
        store.clear_state(user_id)
        pid = sdata["pid"]
        p = store.get_product(pid)
        added = int(sdata.get("count") or 0)
        _record_last_load(pid, added)
        stock_now = store.pool_stock(p)
        await show(update,
                   f"✅ Added {added} file(s). Stock now: {stock_now}",
                   kb([[btn(t(lang, "btn_back"), f"adm:prod:{pid}")]]))
        if sdata.get("stock_before") == 0 and stock_now and stock_now > 0:
            await maybe_fire_restock_alerts(context, pid,
                                            sdata.get("stock_before"))
            if added >= 1:  # committed rows only — never announce 0
                text, plain, markup = stock_alert_parts(
                    store.get_product(pid), added, stock_now)
                await broadcast_card(context, user_id, text, markup, plain)
        await maybe_stock_alerts(context, pid)

    # ---------- exports ----------
    elif action == "orders_export":
        status = parts[2] if len(parts) > 2 and parts[2] != "all" else None
        data = orders_csv(status).encode("utf-8")
        await update.effective_chat.send_document(
            document=_as_file("orders.csv", data), filename="orders.csv",
            caption=f"🧾 Orders export ({status or 'all'})")

    elif action == "users_export":
        data = users_csv().encode("utf-8")
        await update.effective_chat.send_document(
            document=_as_file("users.csv", data), filename="users.csv",
            caption="👥 Users export")

    # ---------- redeem codes admin ----------
    elif action == "redeem":
        codes = store.list_redeem_codes(15)
        lines = ["🎟 <b>Redeem codes</b> (latest 15)", ""]
        rows = [[btn("➕ Generate codes", "adm:redeem_gen")]]
        for c in codes:
            if c["used_by"]:
                state_txt = f"used by {c['used_by']}"
            elif c["disabled"]:
                state_txt = "disabled"
            else:
                state_txt = "unused"
            lines.append(f"<code>{c['code']}</code> — "
                         f"{fmt_usd(c['amount_cents'])} — {state_txt}")
            if not c["used_by"] and not c["disabled"]:
                rows.append([btn(f"🚫 Disable {c['code'][-5:]}",
                                 f"adm:redeem_dis:{c['id']}")])
        rows.append([btn(t(lang, "btn_back"), "adm:home")])
        await show(update, "\n".join(lines), kb(rows))

    elif action == "redeem_gen":
        store.set_state(user_id, "adm_redeem_amount", {})
        await show(update, "Send the code amount in USD (e.g. 5 or 2.50):")

    elif action == "redeem_dis":
        store.set_redeem_disabled(int(parts[2]), True)
        await _redispatch(update, context, "adm:redeem", adm2_cb)

    # ---------- payment network labels ----------
    elif action == "pay_net":
        coin = parts[2]
        store.set_state(user_id, "adm_pay_net", {"coin": coin})
        symbol, network = coin_info(coin)
        await show(update,
                   f"🌐 Network label for <b>{symbol}</b> (currently "
                   f"<b>{html.escape(network)}</b>).\nSend the new label "
                   f"(e.g. BEP20), or <b>-</b> to reset to the default.",
                   kb([[btn(t(lang, "btn_back"), "adm:pay")]]))

    # ---------- broadcast templates (plain / price drop / new stock) ----
    elif action == "bc_plain":
        store.set_state(user_id, "adm_bc_content", {})
        await show(update, "📣 Send the broadcast content — <b>anything</b> "
                           "works: text (your premium emoji are kept "
                           "exactly), a photo, video, GIF, sticker, voice "
                           "message, audio, file or video note. You'll see "
                           "an exact preview before anything is sent.")

    elif action == "bcast_pd":
        rows = [[btn(f"🛒 {pname_plain(p)}", f"adm:bcpd:{p['id']}")]
                for p in store.list_products(active_only=False)
                if not p.get("deleted")]
        rows.append([btn(t(lang, "btn_back"), "adm:broadcast")])
        await show(update, "🔥 <b>Price Drop</b> — pick a product:", kb(rows))

    elif action == "bcpd":
        pid = int(parts[2])
        p = store.get_product(pid)
        if not p:
            await show_admin_panel(update, lang)
            return
        if Store.promo_active(p):
            until = time.strftime("%Y-%m-%d %H:%M",
                                  time.gmtime(p["promo_until_ts"]))
            rows = [[btn("📣 Announce the running promo",
                         f"adm:bcpd_use:{pid}")],
                    [btn("🆕 Set a new promo", f"adm:bcpd_new:{pid}")],
                    [btn(t(lang, "btn_back"), "adm:bcast_pd")]]
            await show(update,
                       f"🔥 <b>{pname_html(p)}</b> already has "
                       f"a live promo: {fmt_usd(p['promo_price_cents'])} "
                       f"until {until} UTC.\nAnnounce it, or set a new one?",
                       kb(rows))
        else:
            store.set_state(user_id, "adm_bcpd_price", {"pid": pid})
            await show(update,
                       f"🔥 Price Drop for <b>{pname_html(p)}</b> "
                       f"(base {fmt_usd(p['price_cents'])}).\n"
                       f"Send the promo price in USD:")

    elif action == "bcpd_new":
        pid = int(parts[2])
        p = store.get_product(pid)
        if not p:
            await show_admin_panel(update, lang)
            return
        store.set_state(user_id, "adm_bcpd_price", {"pid": pid})
        await show(update,
                   f"🔥 New promo for <b>{pname_html(p)}</b> "
                   f"(base {fmt_usd(p['price_cents'])}).\n"
                   f"Send the promo price in USD:")

    elif action == "bcpd_use":
        pid = int(parts[2])
        p = store.get_product(pid)
        if not p or not Store.promo_active(p):
            await query.answer("No active promo on this product.",
                               show_alert=True)
            return
        store.set_state(user_id, "adm_bcpd_preview",
                        {"pid": pid, "price": p["promo_price_cents"],
                         "days": None})
        text, _markup = price_drop_parts(p, p["promo_price_cents"])
        rows = [[btn("✅ Send broadcast", "adm:bcpd_go"),
                 btn("❌ Cancel", "adm:broadcast")]]
        await show(update, "👁 <b>Preview:</b>\n\n" + text, kb(rows))

    elif action == "bcpd_go":
        state, sdata = store.get_state(user_id)
        if state != "adm_bcpd_preview":
            return
        store.clear_state(user_id)
        pid = sdata["pid"]
        if sdata.get("days"):
            # Sending APPLIES the promo through the same fields the
            # product editor writes (one source of truth); the price
            # auto-reverts at expiry via Store.promo_active.
            store.update_product(
                pid, promo_price_cents=sdata["price"],
                promo_until_ts=int(time.time() + float(sdata["days"]) * 86400))
        p = store.get_product(pid)
        text, markup = price_drop_parts(p, sdata["price"])
        await broadcast_card(context, user_id, text, markup)

    elif action == "bcast_ns":
        rows = []
        for p in store.list_products(active_only=False):
            if p.get("deleted") or store.pool_stock(p) is None:
                continue
            rows.append([btn(f"📦 {pname_plain(p)} — stock {store.pool_stock(p)}",
                             f"adm:bcns:{p['id']}")])
        rows.append([btn(t(lang, "btn_back"), "adm:broadcast")])
        await show(update, "📦 <b>New Stock</b> — pick a product:", kb(rows))

    elif action == "bcns":
        pid = int(parts[2])
        p = store.get_product(pid)
        if not p:
            await show_admin_panel(update, lang)
            return
        default = store.get_setting(f"last_load:{pid}") or ""
        store.set_state(user_id, "adm_bcns_n",
                        {"pid": pid, "default": default})
        await show(update,
                   f"📦 New Stock for <b>{pname_html(p)}</b> "
                   f"(current stock {store.pool_stock(p)}).\n"
                   f"The announcement always uses your last recorded "
                   f"load — Added: {default or '—'} (rows actually "
                   f"inserted). Send a number or - to preview it.")

    elif action == "bcns_go":
        state, sdata = store.get_state(user_id)
        if state != "adm_bcns_preview":
            return
        store.clear_state(user_id)
        p = store.get_product(sdata["pid"])
        # Phase 0.10: the announcement goes through the shared notify
        # (Added = the recorded inserted count, stock re-read now).
        await notify_stock_added(context, user_id, p, sdata["n"])

    # ---------- restock digest (multi-product, owner 2026-11-28) -------
    elif action == "bcast_rd":
        data = {"picks": {}, "dest": "dm"}
        store.set_state(user_id, "adm_bcrd", data)
        await digest_picker_show(update, data)

    elif action == "bcrd_tgl":
        state, data = _digest_state_data(user_id)
        if state is None:
            await show_admin_panel(update, lang)
            return
        pid = int(parts[2])
        picks = dict(data.get("picks") or {})
        if str(pid) in picks:
            del picks[str(pid)]
        else:
            # Default Added = the product's most recent stock load.
            picks[str(pid)] = int(store.get_setting(f"last_load:{pid}")
                                 or 0)
        data["picks"] = picks
        store.set_state(user_id, "adm_bcrd", data)
        await digest_picker_show(update, data)

    elif action == "bcrd_dest":
        state, data = _digest_state_data(user_id)
        if state is None:
            await show_admin_panel(update, lang)
            return
        if parts[2] in ("dm", "channel", "both"):
            data["dest"] = parts[2]
        store.set_state(user_id, "adm_bcrd", data)
        await digest_picker_show(update, data)

    elif action == "bcrd_pick":
        state, data = _digest_state_data(user_id)
        if state is None:
            await show_admin_panel(update, lang)
            return
        store.set_state(user_id, "adm_bcrd", data)
        await digest_picker_show(update, data)

    elif action == "bcrd_preview":
        state, data = _digest_state_data(user_id)
        if state is None:
            await show_admin_panel(update, lang)
            return
        if not digest_entries(data.get("picks") or {}):
            await query.answer("Pick at least one product first.",
                               show_alert=True)
            return
        if (data.get("dest") in ("channel", "both")
                and not (store.get_setting("post_channel") or "").strip()):
            await query.answer("Set the Post channel in Settings → "
                               "Channels first.", show_alert=True)
            return
        store.set_state(user_id, "adm_bcrd_preview", data)
        await digest_preview_show(update, data)

    elif action == "bcrd_edit":
        state, data = _digest_state_data(user_id)
        if state is None:
            await show_admin_panel(update, lang)
            return
        pid = int(parts[2])
        p = store.get_product(pid)
        if not p:
            await digest_preview_show(update, data)
            return
        store.set_state(user_id, "adm_bcrd_n",
                        {"pid": pid, "picks": data.get("picks") or {},
                         "dest": data.get("dest") or "dm"})
        current = (data.get("picks") or {}).get(str(pid), 0)
        await show(update,
                   f"📦 <b>{pname_html(p)}</b>\n"
                   f"How many were added? Current value: {current} "
                   f"(last load: "
                   f"{store.get_setting(f'last_load:{pid}') or '—'}). "
                   f"Send a number:")

    elif action == "bcrd_go":
        state, sdata = store.get_state(user_id)
        if state != "adm_bcrd_preview":
            return  # exactly-once: a double-tap finds the state consumed
        dest = sdata.get("dest") or "dm"
        if (dest in ("channel", "both")
                and not (store.get_setting("post_channel") or "").strip()):
            await query.answer("Set the Post channel in Settings → "
                               "Channels first.", show_alert=True)
            return
        entries = digest_entries(sdata.get("picks") or {})
        store.clear_state(user_id)
        if not entries:
            await show_admin_panel(update, lang)
            return
        n = await send_restock_digest(context, user_id, entries, dest)
        if dest in ("channel", "both"):
            await show(update,
                       f"📣 Digest posted to "
                       f"{store.get_setting('post_channel')} "
                       f"({n} message(s)).",
                       kb([[btn(t(lang, "btn_back"), "adm:broadcast")]]))

    # ---------- settings groups ----------
    elif action == "setgroup":
        group = parts[2]
        on = lambda v: "ON" if v else "OFF"  # noqa: E731
        if group == "shop":
            text = (f"🏪 <b>Shop settings</b>\n\nName: {html.escape(shop_name('en'))}\n"
                    f"Website URL: {store.get_setting('website_url') or '—'}\n"
                    f"Welcome banner: {'set' if store.get_setting('welcome_banner') else '—'}\n"
                    f"Profile banner: {'set' if store.get_setting('profile_banner') else '—'}")
            rows = [
                [btn("Shop name", "adm:set_name_en"),
                 btn("🌐 Website URL", "adm:set_website")],
                [btn("🖼 Welcome banner", "adm:set_banner_welcome"),
                 btn("🖼 Profile banner", "adm:set_banner_profile")],
                [btn("🖼 Wallet banner", "adm:set_banner_wallet")],
            ]
        elif group == "money":
            tiers = store.tiers()
            tier_txt = " · ".join(
                f"{pe('medal', x['medal'])} {x['name']} ${usd_amount(x['from_cents'])}/"
                f"{x['discount_pct']}%" for x in tiers)
            coin_states = " · ".join(
                f"{cid}: {'Auto' if coin_is_auto(cid) else 'Manual'}"
                for cid, _s, _n in COIN_REGISTRY)
            text = (f"💰 <b>Money settings</b>\n\nReferral reward: "
                    f"{fmt_usd(referral_reward_cents())} per confirmed referral\n"
                    f"Low-stock threshold: {low_stock_threshold()}\n"
                    f"Auto-detect top-ups: {on(auto_topup_enabled())}\n"
                    f"Binance Pay top-ups: {on(binance_enabled())}"
                    f"{'' if binance_configured() else ' (not configured)'}\n"
                    f"Top-up range: ${usd_amount(topup_min_cents())} – "
                    f"${usd_amount(topup_max_cents())}\n"
                    f"Coins: {coin_states}\n"
                    f"Tiers: {tier_txt}")
            rows = [
                [btn("🎁 Referral reward", "adm:set_referral"),
                 btn("📦 Low-stock threshold", "adm:set_lowstock")],
                [btn(f"⚡ Auto-detect top-ups: {on(auto_topup_enabled())}",
                     "adm:set_autotopup")],
                [btn(f"🟡 Binance Pay top-ups: "
                     f"{on(binance_enabled()) if binance_configured() else 'not configured'}",
                     "adm:set_binance")],
                [btn("⬇ Top-up min (USD)", "adm:set_topmin"),
                 btn("⬆ Top-up max (USD)", "adm:set_topmax")],
                [btn("🏆 Tier table (JSON)", "adm:set_tiers"),
                 btn(f"⭐ Stars rate: {stars_rate_cents()}¢/star",
                     "adm:set_starsrate")],
            ]
        elif group == "channels":
            text = (f"📡 <b>Channels</b>\n\nForce-sub: "
                    f"{store.get_setting('force_channel') or '—'}"
                    f" · status: {channel_status('force_channel')}\n"
                    f"Post channel: "
                    f"{store.get_setting('post_channel') or '—'}"
                    f" · status: {channel_status('post_channel')}\n"
                    f"Activity channel: "
                    f"{store.get_setting('activity_channel') or '—'}"
                    f" · status: {channel_status('activity_channel')}\n"
                    f"Feed route: forward via owner DM (a channel "
                    f"stage strips premium emojis; the DM forward "
                    f"keeps them)")
            rows = [
                [btn("📣 Force-sub channel", "adm:set_force"),
                 btn("📮 Post channel", "adm:set_postch")],
                [btn("📺 Activity channel", "adm:set_activity")],
            ]
        elif group == "texts":
            text = "📝 <b>Texts</b>\n\nBot Policy, Help and the global delivery template."
            rows = [
                [btn("🛡️ Bot Policy", "adm:set_policy"),
                 btn("❓ Help", "adm:set_help")],
                [btn("✉️ Default delivery template", "adm:set_gtemplate"),
                 btn("💬 Wallet note", "adm:set_walletnote")],
            ]
        elif group == "system":
            sup = support_enabled()
            feed_rows = []
            for kind in FEED_KINDS:
                state_txt = on(store.get_setting(f"feed_{kind}", "1") != "0")
                feed_rows.append([btn(f"📺 Feed {kind}: {state_txt}",
                                      f"adm:set_feed:{kind}")])
            text = (f"🖥 <b>System</b>\n\nSupport: {on(sup)} · "
                    f"Stock alert default: "
                    f"{on(store.get_setting('stock_alert_default', '1') != '0')}\n"
                    f"🤖 Local AI assist (stock scans): "
                    f"{on(ai_clean_enabled())}")
            rows = [[btn(f"🆘 Support: {on(sup)}", "adm:set_support"),
                     btn("🔔 Stock alert default",
                         "adm:set_alert_default")],
                    [btn(f"🤖 Local AI assist: {on(ai_clean_enabled())}",
                         "adm:set_ai_clean")]] + feed_rows
        elif group == "alerts":
            text = ("🔔 <b>Owner alerts</b>\n\nRich DMs to all admins per "
                    "event type:")
            rows = []
            for kind in ALERT_KINDS:
                state_txt = on(alert_enabled(kind))
                rows.append([btn(f"{kind}: {state_txt}",
                                 f"adm:alert_toggle:{kind}")])
        else:
            rows, text = [], "⚙️ Settings"
        rows.append([btn(t(lang, "btn_back"), "adm:settings")])
        await show(update, text, kb(rows))

    elif action == "set_feed":
        kind = parts[2]
        if kind in FEED_KINDS:
            key = f"feed_{kind}"
            store.set_setting(key, "0" if store.get_setting(key, "1") != "0"
                              else "1")
        await _redispatch(update, context, "adm:setgroup:system", adm2_cb)

    elif action == "set_alert_default":
        key = "stock_alert_default"
        store.set_setting(key, "0" if store.get_setting(key, "1") != "0"
                          else "1")
        await _redispatch(update, context, "adm:setgroup:system", adm2_cb)

    elif action == "set_ai_clean":
        store.set_setting("ai_clean_enabled",
                          "0" if ai_clean_enabled() else "1")
        await _redispatch(update, context, "adm:setgroup:system", adm2_cb)

    elif action == "alert_toggle":
        kind = parts[2]
        if kind in ALERT_KINDS:
            key = f"alert_{kind}"
            store.set_setting(key, "0" if alert_enabled(kind) else "1")
        await _redispatch(update, context, "adm:setgroup:alerts", adm2_cb)

    # ---------- settings: value states ----------
    elif action == "set_autotopup":
        store.set_setting("auto_topup",
                          "0" if auto_topup_enabled() else "1")
        await _redispatch(update, context, "adm:setgroup:money", adm2_cb)

    elif action == "set_binance":
        if not binance_configured():
            # VERIFY L3 (2026-11-28): while the rail is unconfigured
            # the toggle must say so honestly — flipping a hidden
            # preference back and forth with no visible change reads
            # as a dead button.
            await query.answer(
                "Binance Pay is not configured — set BINANCE_PAY_ID "
                "and the API key pair in config.env first.",
                show_alert=True)
            return
        store.set_setting("binance_pay",
                          "0" if binance_enabled() else "1")
        await _redispatch(update, context, "adm:setgroup:money", adm2_cb)

    elif action in ("set_website", "set_referral", "set_tiers", "set_lowstock",
                    "set_topmin", "set_topmax", "set_starsrate",
                    "set_force", "set_postch", "set_activity",
                    "set_policy",
                    "set_help", "set_gtemplate", "set_walletnote",
                    "set_banner_welcome",
                    "set_banner_profile", "set_banner_wallet"):
        prompts = {
            "set_website": ("adm_set_website",
                            "Send the Website URL (https://…). Send <b>-</b> to clear."),
            "set_referral": ("adm_set_referral",
                             "Send the referral reward in USD (e.g. 0.01):"),
            "set_topmin": ("adm_set_topmin",
                           "Send the MINIMUM top-up amount in USD (e.g. 0.10):"),
            "set_topmax": ("adm_set_topmax",
                           "Send the MAXIMUM top-up amount in USD (e.g. 50):"),
            "set_starsrate": ("adm_set_starsrate",
                              "Send the USD CENTS credited per Telegram "
                              "Star (whole number, default 2):"),
            "set_tiers": ("adm_set_tiers",
                          "Send the tier table as JSON: a list of "
                          '{"name","medal","from_cents","discount_pct","priority"}.'),
            "set_lowstock": ("adm_set_lowstock",
                             "Send the low-stock threshold (whole number):"),
            "set_force": ("adm_set_force",
                          "Send the force-sub channel (@username or -100… id). "
                          "The bot must be an admin there. Send <b>-</b> to disable the gate."),
            "set_postch": ("adm_set_postch",
                           "Send the post channel (@username or id) for product posts. Send <b>-</b> to clear."),
            "set_activity": ("adm_set_activity",
                               "Send the activity-feed channel (@username or id). Send <b>-</b> to clear."),
            "set_policy": ("adm_set_policy",
                           "Send the Bot Policy text. Write plain words — "
                           "your text is shown verbatim inside the standard "
                           "card frame; the bot adds the styling."),
            "set_help": ("adm_set_help",
                         "Send the Help text. Write plain words — your "
                         "text is shown verbatim inside the standard card "
                         "frame; the bot adds the styling."),
            "set_gtemplate": ("adm_set_gtemplate",
                              "Send the GLOBAL default delivery template "
                              "(placeholders as in the product editor). "
                              "Send <b>-</b> to clear."),
            "set_walletnote": ("adm_set_walletnote",
                               "Send the note line shown on the Wallet page "
                               "(plain text, shown verbatim). Send <b>-</b> "
                               "to restore the default."),
            "set_banner_welcome": ("adm_set_banner",
                                   "Send the welcome banner photo. "
                                   "Send <b>-</b> as text to remove it."),
            "set_banner_profile": ("adm_set_banner",
                                   "Send the profile banner photo. "
                                   "Send <b>-</b> as text to remove it."),
            "set_banner_wallet": ("adm_set_banner",
                                  "Send the wallet banner photo. "
                                  "Send <b>-</b> as text to remove it."),
        }
        state, prompt = prompts[action]
        data = {"which": "welcome_banner" if action == "set_banner_welcome"
                else "profile_banner" if action == "set_banner_profile"
                else "wallet_banner" if action == "set_banner_wallet"
                else None}
        store.set_state(user_id, state, data)
        await show(update, admin_prompt("Settings", prompt),
                   kb([[btn(t(lang, "btn_back"), "adm:settings")]]))


ADM2_PATTERN = (r"^adm:(prod_del_yes|prod_promo|prod_warranty|prod_type|"
                r"prod_duration_text|prod_eta|prod_input|prod_maxqty|prod_tiers|prod_photo|"
                r"prod_dtype|prod_dtype_set|prod_cat|prod_cat_set|"
                r"prod_template|prod_instructions|tpl_save|tpl_discard|"
                r"prod_post|prod_offer|stock|stock_del|stock_del_yes|"
                r"stock_export|scan_confirm|scan_toggle|scan_cancel|"
                r"scan_kind|scan_history|scan_back|hist_add_all|hist_add|"
                r"mp_link_yes|mp_link_skip|mp_notes_yes|mp_notes_skip|"
                r"mp_batch_last|mp_batch_notes_prod|"
                r"files_done|orders_export|users_export|redeem|redeem_gen|"
                r"redeem_dis|setgroup|set_referral|set_tiers|set_lowstock|"
                r"set_autotopup|set_binance|set_topmin|set_topmax|set_starsrate|"
                r"set_force|set_postch|set_activity|set_website|set_policy|"
                r"set_help|set_gtemplate|set_walletnote|set_banner_welcome|"
                r"set_banner_profile|set_banner_wallet|set_feed|"
                r"set_alert_default|"
                r"alert_toggle|bc_plain|bcast_pd|bcast_ns|bcpd|bcpd_new|"
                r"bcpd_use|bcpd_go|bcns|bcns_go|bcast_rd|bcrd_tgl|"
                r"bcrd_dest|bcrd_edit|bcrd_pick|bcrd_preview|bcrd_go|"
                r"pay_net)(:|$)")
SRC_MAX_ATTEMPTS = 3
SRC_LOCKOUT_SECONDS = 3600


async def src_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user_id = update.effective_user.id
    lang = lang_of(user_id)
    if not is_admin(user_id):
        await show(update, f"{pe('lock', '🔒')} " + t(lang, "not_admin"))
        return
    args = context.args or []
    include_env = bool(args and args[0].lower() == "env")
    if not include_env:
        name, data = src_export.build_source_zip(include_env=False)
        await update.effective_chat.send_document(document=_as_file(name, data),
                                                  filename=name)
        return
    # /src env — password gate
    lock_until = int(store.kv_get("src_lock_until", "0") or 0)
    if lock_until > int(time.time()):
        mins = (lock_until - int(time.time()) + 59) // 60
        await show(update, t(lang, "src_locked", mins=mins))
        return
    if not store.kv_get("src_pw_hash"):
        store.set_state(user_id, "src_set_pw", {})
        await show(update, t(lang, "src_set_pw"))
    else:
        store.set_state(user_id, "src_pw", {})
        await show(update, t(lang, "src_ask_pw"))


def _as_file(name, data):
    import io
    bio = io.BytesIO(data)
    bio.name = name
    return bio


async def _src_password_input(update, context, text, state):
    user_id = update.effective_user.id
    lang = lang_of(user_id)
    if state == "src_set_pw":
        store.kv_set("src_pw_hash", src_export.hash_password(text))
        store.clear_state(user_id)
        await show(update, t(lang, "src_pw_set"))
        return
    # state == src_pw
    stored = store.kv_get("src_pw_hash")
    if src_export.check_password(text, stored):
        store.kv_set("src_attempts", "0")
        store.clear_state(user_id)
        name, data = src_export.build_source_zip(include_env=True)
        await update.effective_chat.send_document(document=_as_file(name, data),
                                                  filename=name)
        return
    attempts = int(store.kv_get("src_attempts", "0") or 0) + 1
    store.kv_set("src_attempts", str(attempts))
    if attempts >= SRC_MAX_ATTEMPTS:
        store.kv_set("src_lock_until", str(int(time.time()) + SRC_LOCKOUT_SECONDS))
        store.kv_set("src_attempts", "0")
        store.clear_state(user_id)
        await show(update, t(lang, "src_locked", mins=SRC_LOCKOUT_SECONDS // 60))
    else:
        await show(update, t(lang, "src_wrong_pw", left=SRC_MAX_ATTEMPTS - attempts))


# --------------------------------------------------------------------------
# free-text / photo routing (wizards, top-up proof, /src password)
# --------------------------------------------------------------------------
def _split_pair(text):
    if "|" in text:
        en, _, ar = text.partition("|")
        return en.strip(), ar.strip()
    return text.strip(), text.strip()


def _msg_entities(update):
    msg = getattr(update, "message", None)
    return getattr(msg, "entities", None) if msg is not None else None


def _msg_raw_text(update):
    msg = getattr(update, "message", None)
    return (getattr(msg, "text", None) or "") if msg is not None else ""


def _spans_for_stored(raw, stored, entities):
    """Custom-emoji spans of an editor message, re-based onto the
    STORED text (the router stores raw.strip()): captured against the
    raw message text, shifted by the leading-strip amount and clipped
    to the stored length."""
    spans = capture_custom_emojis(raw, entities)
    if raw == stored:
        return spans
    lead = len(raw) - len(raw.lstrip())
    out = []
    for s in spans:
        start = s["start"] - lead
        if start >= 0 and start + s["len"] <= len(stored):
            out.append(dict(s, start=start))
    return out


def _pair_spans(text, entities, raw):
    """(en_spans, ar_spans) for an 'EN | AR' admin input — span
    indices relative to each STORED (stripped) part, matching
    _split_pair's split of the same text."""
    spans = _spans_for_stored(raw, text, entities)
    if "|" not in text:
        return spans, list(spans)
    en_raw, _, ar_raw = text.partition("|")

    def _part(part_raw, seg_start):
        lead = len(part_raw) - len(part_raw.lstrip())
        limit = len(part_raw.strip())
        out = []
        for s in spans:
            start = s["start"] - seg_start - lead
            if start >= 0 and start + s["len"] <= limit:
                out.append(dict(s, start=start))
        return out

    return _part(en_raw, 0), _part(ar_raw, len(en_raw) + 1)


def _name_part_capture(part, spans):
    """One stored name part -> (clean, lead_id, lead_fb, sidecar).

    A LEADING captured custom emoji keeps the Task-2 treatment: its
    fallback (+ one following space) leaves the stored text, and the
    id/fallback ride the legacy columns — the leading mark drives
    the button icon and the clean label. EVERY captured span is
    preserved: the non-leading ones form a span sidecar re-based
    onto the cleaned part (wave 2.1 L5 — names previously captured
    only the first leading mark, so a second stacked mark or a
    mid-name mark decayed to its plain fallback char forever)."""
    lead_id, lead_fb, removed = None, "", 0
    rest = []
    for s in spans:
        if s["start"] == 0 and lead_id is None:
            lead_id, lead_fb = s["id"], s["fallback"]
            removed = s["len"]
            if part[removed:removed + 1] == " ":
                removed += 1
            continue
        rest.append(s)
    clean = part[removed:]
    sidecar = [dict(s, start=s["start"] - removed) for s in rest
               if s["start"] >= removed]
    return clean, lead_id, lead_fb, sidecar


def _pair_name_capture(text, entities, raw):
    """Full name-pair capture for product/category saves:
    (en, ar, en_id, en_fb, ar_id, ar_fb, en_sidecar, ar_sidecar) —
    each name cleaned of a leading custom-emoji fallback span with
    its id/fallback alongside, plus a JSON span sidecar carrying
    every OTHER captured mark. A re-save returns the fresh sidecar,
    so a rename REPLACES it wholesale (never merged stale)."""
    en, ar = _split_pair(text)
    en_spans, ar_spans = _pair_spans(text, entities, raw)
    en, en_id, en_fb, en_side = _name_part_capture(en, en_spans)
    ar, ar_id, ar_fb, ar_side = _name_part_capture(ar, ar_spans)
    return (en, ar, en_id, en_fb, ar_id, ar_fb,
            emoji_sidecar_dumps(en_side), emoji_sidecar_dumps(ar_side))


def ai_clean_enabled():
    """Local-AI stock assist on/off: the admin's Settings toggle
    (store key "ai_clean_enabled") wins; the config.env
    AI_CLEAN_ENABLED is the default it starts from."""
    raw = store.get_setting("ai_clean_enabled")
    if raw in ("0", "1"):
        return raw == "1"
    return bool(config.AI_CLEAN_ENABLED)


def _ai_scan_weak(scan, dtype):
    """When a rules scan is weak enough to earn the local AI a second
    pass (owner 2026-11-28): nothing addable at all, or more skipped
    than accepted. Only the pool kinds the AI schema covers."""
    if dtype not in ("mailpass", "code", "link"):
        return False
    items = len(scan.get("items") or [])
    skipped = len(scan.get("skipped") or [])
    return items == 0 or skipped > items


def _merge_ai_scan(scan, ai_scan):
    """Fold an AI-recovered scan into the rules scan: new addable
    items append (cross-batch duplicates dropped), sold-before items
    join the history tally, and scan["ai"] records how many items
    the AI actually recovered. The rules scan's own tallies (scanned,
    duplicates, skipped) stay the rules' — the preview labels the AI
    line separately, never as rules output."""
    have = set(scan["items"])
    recovered = 0
    for item in ai_scan["items"]:
        if item not in have:
            scan["items"].append(item)
            have.add(item)
            recovered += 1
    hist = list(scan.get("history_items") or [])
    hist_have = set(hist) | have
    matched = int(ai_scan.get("duplicates") or 0)
    for item in ai_scan.get("history_items") or []:
        if item not in hist_have:
            hist.append(item)
            hist_have.add(item)
            matched += 1
    scan["history_items"] = hist
    scan["history_duplicates"] = len(hist)
    # "matched" rides ONLY when > 0 (rider 2026-11-28): the AI
    # recognised items that turned out to be already-sold / duplicate
    # stock — the preview must say that, not "found nothing extra".
    ai = {"recovered": recovered}
    if matched:
        ai["matched"] = matched
    scan["ai"] = ai
    return scan


_EMAIL_SEARCH_RE = re.compile(
    r"[A-Za-z0-9._%+\-]+@[A-Za-z0-9.\-]+\.[A-Za-z]{2,}")


def _prune_ai_covered_skips(scan, cleaned, ai_scan, dtype):
    """Preview honesty (rider 2026-11-28): an item the AI recognised
    must not ALSO sit in the rules scan's skipped list with its raw
    parser reason ("mailpass block missing Email") — the ♻️ history
    line (or the addable count) carries it. A skipped candidate whose
    text — or, for mailpass, whose account email — matches an
    AI-recovered item (addable or history) is recognised, not
    unrecognised: drop its skip entry. Genuinely unrecognised lines
    stay listed."""
    skipped = scan.get("skipped") or []
    if not skipped:
        return
    keys = set()
    for item in (ai_scan.get("items") or []) + \
            (ai_scan.get("history_items") or []):
        keys.add(item.strip())
        if dtype == "mailpass":
            email = _mailpass_item_parts(item)["email"].strip().lower()
            if email:
                keys.add(email)
    if not keys:
        return
    by_line = {start: item for start, item in
               _merge_prose_candidates(_split_candidates(cleaned), dtype)}
    kept = []
    for entry in skipped:
        cand = by_line.get(entry.get("line"))
        if cand is not None:
            cand_keys = {cand.strip()}
            cand_keys.update(m.group(0).lower()
                             for m in _EMAIL_SEARCH_RE.finditer(cand))
            if cand_keys & keys:
                continue
        kept.append(entry)
    scan["skipped"] = kept


async def _ai_rescan(cleaned, p, scan, existing, used):
    """Second pass over a weak rules scan with the on-box AI. The
    model's structured output is composed canonically and re-scanned
    through the SAME scan_stock_text classification (dedupe +
    sold-before history + type checks) — AI output never bypasses
    validation. Any failure (busy, service down, garbage) returns
    the rules scan untouched and unlabelled."""
    dtype = delivery_type_of(p)
    ran, extracted = await ai_clean.ai_extract_stock_exclusive(
        cleaned, dtype)
    if not ran or extracted is None:
        return scan
    if dtype == "mailpass":
        texts = [_compose_mailpass_item(
            d["email"], d["password"], d["mail_access"],
            d["instructions"]) for d in extracted]
    else:
        texts = [d["text"] for d in extracted if d["text"]]
    if not texts:
        scan["ai"] = {"recovered": 0}
        return scan
    ai_scan = scan_stock_text("\n\n".join(texts), p, existing,
                              used_texts=used)
    merged = _merge_ai_scan(scan, ai_scan)
    _prune_ai_covered_skips(merged, cleaned, ai_scan, dtype)
    return merged


async def _start_stock_scan(update, context, raw_text, data):
    """Scan pasted/uploaded stock and show the preview card. NOTHING is
    written until the admin taps Confirm on the preview."""
    user_id = update.effective_user.id
    lang = lang_of(user_id)
    pid = data["pid"]
    p = store.get_product(pid)
    if not p:
        store.clear_state(user_id)
        await show_admin_panel(update, lang)
        return
    existing = store.export_stock_items(pid)
    used = store.used_stock_items(pid)
    cleaned, clean_report = clean_stock_text(raw_text)
    detected = detect_batch_kind(cleaned)
    scan = scan_stock_text(cleaned, p, existing, used_texts=used)
    status_msg = None
    if ai_clean_enabled() and _ai_scan_weak(scan, delivery_type_of(p)):
        # The local AI can take seconds (a cold model load is ~10 s):
        # ONE transient status message, edited in place into the
        # preview (edit-in-place law) — never a second stacked
        # message. Any AI failure leaves the rules scan standing.
        try:
            status_msg = await update.effective_chat.send_message(
                "🤖 Tidying with local AI…")
        except Exception:
            status_msg = None
        scan = await _ai_rescan(cleaned, p, scan, existing, used)
    alert_on = stock_alert_default(data.get("stock_before") or 0)
    store.set_state(user_id, "adm_scan_preview",
                    {"pid": pid, "scan": scan, "alert": alert_on,
                     "clean": clean_report,
                     "stock_before": data.get("stock_before"),
                     "raw": raw_text, "detected": detected,
                     "kind_override": None,
                     "plan_id": data.get("plan_id")})
    text_out, markup = scan_preview_parts(p, scan, alert_on, clean_report,
                                          detected=detected)
    if status_msg is not None:
        try:
            await context.bot.edit_message_text(
                chat_id=update.effective_chat.id,
                message_id=status_msg.message_id,
                text=text_out, reply_markup=markup,
                parse_mode=ParseMode.HTML)
            return
        except Exception:
            pass
    await show(update, text_out, markup)


DESC_HELP = (
    "✍️ You write PLAIN text — the bot styles it automatically.\n"
    "You never write tables or emoji codes: the info table (price, stock, "
    "warranty, type, delivery, sold) is built from the product fields, "
    "and premium emojis are added by the bot.\n"
    "Photo: send a photo in the editor — it appears as the banner "
    "above the card (optional).\n\n"
    "Description mini-format:\n"
    "• a plain line → feature line with a premium check badge\n"
    "• a line starting with your own emoji → kept as-is (no double badge)\n"
    "• '# Title' → a section: TITLE IN CAPS + an auto icon by keyword "
    "(plan → check, receive → target, access → return arrow, "
    "note/important → red cross, warranty → shield, other → bookmark) "
    "+ a divider + the section lines inside one quote block\n"
    "• a heading may start with your own emoji (e.g. '✅ YOUR PLAN') "
    "→ it is kept as the heading icon, never replaced\n"
    "• '! line' → an important note: collected into an IMPORTANT NOTES "
    "section (red-cross heading, warning icon on each note line, "
    "inside a quote block)\n\n"
    "Example — you write:\n"
    "Instant delivery\n"
    "# Your Plan\n"
    "Premium account, 12 months\n"
    "! Renew before it expires\n\n"
    "It becomes: a ✔️ feature line, a YOUR PLAN section with its lines "
    "in a quote block, and an IMPORTANT NOTES quote block.")


async def _route_account_buyer_message(update, context, text):
    """A buyer message that IS a Render/iLovePDF email or
    confirmation link (their paid order is waiting for it).
    Returns True when the message was consumed. The buyer does NOT
    click the link — the bot opens it authenticated."""
    user_id = update.effective_user.id
    bot = context.bot
    for kind in ("render", "ilovepdf"):
        if kind == "render":
            find_email = render_mod.find_render_order_awaiting_email
            find_link = render_mod.find_render_order_awaiting_link
            handle_email = render_mod.handle_render_buyer_email
            handle_link = render_mod.handle_render_buyer_link
            get_account = store.get_render_account
        else:
            find_email = ilovepdf_mod.find_ilovepdf_order_awaiting_email
            find_link = ilovepdf_mod.find_ilovepdf_order_awaiting_link
            handle_email = ilovepdf_mod.handle_ilovepdf_buyer_email
            handle_link = ilovepdf_mod.handle_ilovepdf_buyer_link
            get_account = store.get_ilovepdf_account
        order = find_email(store, user_id)
        if order is not None:
            alloc = store.get_account_allocation(order["id"])
            if not alloc or not alloc.get("account_id"):
                await show(update, "⏳ Your account is still being "
                                   "reserved — please send your email "
                                   "again in a few seconds.")
                return True
            account = get_account(alloc["account_id"])
            if account is None:
                await show(update, "⚠️ The reserved account is gone — "
                                   "the admin has been told. Your "
                                   "payment will be refunded.")
                return True
            result = await handle_email(bot, store, order, account,
                                        text)
            if result.get("status") == "invalid_email":
                await show(update, result.get("message") or "")
            return True
        order, transfer = find_link(store, user_id)
        if order is not None:
            alloc = store.get_account_allocation(order["id"])
            if not alloc or not alloc.get("account_id"):
                await show(update, "⏳ Your account is still being "
                                   "reserved — please send the link "
                                   "again in a few seconds.")
                return True
            account = get_account(alloc["account_id"])
            if account is None:
                await show(update, "⚠️ The reserved account is gone — "
                                   "the admin has been told.")
                return True
            result = await handle_link(bot, store, order, account,
                                       transfer, text)
            if result.get("status") == "no_link":
                await show(update, result.get("message") or "")
            return True
    return False


# --- Add-stock AUTO: background code-fetch -------------------------------
# The admin only sends the number; the bot requests the code AND tries
# to fetch it automatically in a background task. The task runs
# CodeFetcher.fetch (blocking, up to ~2 min — the Firebase provider
# polls slowly) in a thread so the admin is NEVER blocked waiting:
# they can paste the code the moment they have it, and the paste
# cancels the background task. If the background fetch finds the
# code first, the login completes on its own and the admin is told.
# When no SMS source is connected (ivasms keys rejected 401,
# Firebase panels dead), the fetch returns 'unavailable' and the
# paste is the live path — the bot says so explicitly instead of
# leaving the admin guessing.
_AUTO_FETCH_TASKS = {}


def _cancel_auto_fetch(user_id):
    """Cancel a pending background auto-fetch for this admin."""
    task = _AUTO_FETCH_TASKS.pop(user_id, None)
    if task is not None and not task.done():
        task.cancel()


async def _auto_fetch_login(bot, user_id, phone):
    """Background auto-fetch for one add-number: fetch the login
    code via the panel providers; on success complete the login
    (add_number_finish) and tell the admin. Never raises; never
    touches the state unless the admin is still waiting for this
    exact phone's code."""
    bridge = get_acct_bridge()
    if bridge is None:
        return
    try:
        fetcher = bridge.factory.code_fetcher
    except Exception:
        return
    try:
        code, source = await asyncio.to_thread(fetcher.fetch, phone)
    except asyncio.CancelledError:
        raise
    except Exception as exc:
        log.warning("auto-fetch for +%s failed: %s", phone, exc)
        return
    if not code:
        # No code (unavailable / timeout) — the admin already has
        # the paste prompt; nothing more to do.
        log.info("auto-fetch for +%s: no code (%s)", phone, source)
        return
    # A code arrived — only complete it if the admin is still
    # waiting for THIS phone's code (they may have pasted already).
    try:
        state, data = store.get_state(user_id)
    except Exception:
        return
    if state != "acct_add_tg_code" or (data or {}).get("phone") != phone:
        return
    try:
        result = await bridge.add_number_finish(phone, code)
    except asyncio.CancelledError:
        raise
    except Exception as exc:
        log.warning("auto-fetch finish for +%s failed: %s", phone, exc)
        return
    if not result.get("ok"):
        if result.get("reason") == "needs_2fa":
            store.set_state(user_id, "acct_add_tg_2fa",
                            {"phone": phone})
            hint = result.get("hint")
            try:
                await bot.send_message(
                    user_id,
                    "🔒 Auto-fetched code accepted — this account has "
                    "2FA on"
                    + (f" (hint: {hint})" if hint else "")
                    + ". Send the 2FA password now — it is stored "
                      "before login, never lost.")
            except Exception:
                pass
        return
    store.clear_state(user_id)
    lines = [f"✅ Telegram account +{phone} added and live! "
             f"(code fetched automatically)"]
    try:
        row = bridge.store.get_account("telegram", phone) or {}
        if row.get("username"):
            lines.append(f"👤 @{row['username']}")
        if row.get("display_name"):
            lines.append(f"📛 {row['display_name']}")
    except Exception:
        pass
    if result.get("needs_price"):
        reasons = result.get("valuable_reasons") or []
        lines.append("💎 VALUABLE — held for a custom price, NOT "
                     "listed at the $0.25 base"
                     + (f" ({', '.join(reasons)})" if reasons else "")
                     + ". Price it in the factory DB to list it.")
    elif result.get("status") == "available":
        lines.append("🟢 In stock at the base price ($0.25).")
    try:
        await bot.send_message(user_id, "\n".join(lines))
    except Exception:
        pass
    zip_path = result.get("tdata_zip")
    if zip_path and os.path.isfile(zip_path):
        try:
            with open(zip_path, "rb") as fh:
                await bot.send_document(
                    user_id, fh, caption=f"tdata-{phone}.zip")
        except Exception:
            pass
    # Admin capture (owner 2026-12-06): the add flow never sent the
    # three capture images — the buyer delivery did, the admin got
    # only the text + ZIP. Send them now (missing file = skipped).
    capture = result.get("capture") or {}
    for key, caption in (("card", "📇 Profile card"),
                         ("chats", "💬 Chats"),
                         ("info", "ℹ️ Account info")):
        try:
            await wiring._send_file(bot, user_id, capture.get(key),
                                    caption)
        except Exception:
            pass


async def _send_acct_add_success(update, context, bridge, phone,
                                 result):
    """Admin confirmation after a Telegram number / tdata add:
    the account line + the tdata ZIP + restock alerts."""
    user_id = update.effective_user.id
    lines = [f"✅ Telegram account +{phone} added and live!"]
    try:
        row = bridge.store.get_account("telegram", phone) or {}
        if row.get("username"):
            lines.append(f"👤 @{row['username']}")
        if row.get("display_name"):
            lines.append(f"📛 {row['display_name']}")
    except Exception:
        pass
    if result.get("needs_price"):
        reasons = result.get("valuable_reasons") or []
        lines.append("💎 VALUABLE — held for a custom price, NOT "
                     "listed at the $0.25 base"
                     + (f" ({', '.join(reasons)})" if reasons else "")
                     + ". Price it in the factory DB to list it.")
    elif result.get("status") == "available":
        lines.append("🟢 In stock at the base price ($0.25).")
    await show(update, "\n".join(lines))
    zip_path = result.get("tdata_zip")
    if zip_path and os.path.isfile(zip_path):
        try:
            with open(zip_path, "rb") as fh:
                await update.effective_chat.send_document(
                    fh, caption=f"tdata-{phone}.zip")
        except Exception:
            pass
    # Admin capture (owner 2026-12-06): the add flow never sent the
    # three capture images — the buyer delivery did, the admin got
    # only the text + ZIP. Send them now (missing file = skipped).
    capture = result.get("capture") or {}
    for key, caption in (("card", "📇 Profile card"),
                         ("chats", "💬 Chats"),
                         ("info", "ℹ️ Account info")):
        try:
            await wiring._send_file(context.bot, user_id,
                                    capture.get(key), caption)
        except Exception:
            pass
    await _fire_restock_alerts(context.bot, bridge)
    # Auto-OTP: the account is live now — start a listen-only watch
    # so a code for it is captured and routed to the admin. Never
    # fails the add flow.
    try:
        if bridge is not None:
            bridge.run_background(
                bridge.start_otp_watch(None, phone, None,
                                       request_code=False,
                                       admin_id=user_id),
                name=f"auto-otp:{phone}")
    except Exception:
        log.warning("auto-OTP watch start failed for +%s", phone,
                    exc_info=True)


async def text_router(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user = update.effective_user
    user_id = user.id
    store.ensure_user(user_id, user.full_name or "", user.username or "")
    lang = lang_of(user_id)
    text = (update.message.text or "").strip()
    state, data = store.get_state(user_id)

    # Reply-keyboard main menu: an exact label tap always wins over any
    # pending input state and drives the same flow as its inline twin.
    if state not in ("src_set_pw", "src_pw") and text in MENU_LABELS:
        store.clear_state(user_id)
        await open_section(update, context, MENU_LABELS[text])
        return

    # Binance Pay forgot-memo fallback: with no input state (or the
    # top-up watch state), an Order-ID-shaped message from a user
    # with an open / just-expired Binance request is a payment
    # lookup, never stray text.
    if state in (None, "topup_watch"):
        if await _maybe_binance_order_id(update, context, text):
            return

    # Account buyers (Render/iLovePDF): a paid order awaiting an
    # email or a confirmation link — the message IS the email/link.
    if state in (None, "topup_watch"):
        if await _route_account_buyer_message(update, context, text):
            return

    # Buyer-pasted code fast path (auto-OTP): a bare 5-digit code
    # from a buyer with a delivered Telegram order is a login code
    # for that order — use it immediately to complete the login
    # (Flow 1) instead of making them tap Get OTP first. Works
    # even with no pending state. The stored 2FA password is used
    # automatically when the account needs it. Never stores the
    # code. On success the buyer gets a fresh tdata ZIP.
    if state in (None, "topup_watch") and re.fullmatch(r"\d{5}", text):
        try:
            row = store.get_delivered_telegram_order_by_buyer(user_id)
        except Exception:
            row = None
        if row:
            bridge = _bridge(context)
            phone = row.get("phone")
            result = await bridge.login_with_code(phone, text)
            if result.get("ok"):
                zip_path = result.get("tdata_zip")
                await show(
                    update,
                    "✅ Code accepted — the bot is logged in to "
                    f"+{phone} again. "
                    "Here is a fresh tdata ZIP for the account:")
                if zip_path and os.path.isfile(zip_path):
                    try:
                        with open(zip_path, "rb") as fh:
                            await update.effective_chat.send_document(
                                fh, caption=f"tdata-{phone}.zip")
                    except Exception:
                        pass
            elif result.get("reason") == "needs_2fa":
                await show(
                    update,
                    "🔐 This account needs its 2FA password. "
                    "Send it now (it is stored securely and never "
                    "shown again).")
                store.set_state(
                    user_id, "acct_code_2fa",
                    {"order_id": row.get("order_id"),
                     "phone": phone})
            elif result.get("reason") == "bad_code":
                await show(
                    update,
                    "❌ That code was not accepted (expired or "
                    "wrong). Tap Get OTP for a fresh one.")
            elif result.get("reason") == "flood":
                await show(
                    update,
                    "⚠️ Telegram is rate-limiting logins for this "
                    "account right now. Wait a few minutes, then "
                    "tap Get OTP.")
            else:
                await show(
                    update,
                    "⚠️ Could not use that code: "
                    f"{result.get('detail') or result.get('reason') or 'unknown error'}. "
                    "Tap Get OTP for a fresh one.")
            return

    if not state:
        return  # nothing pending — ignore stray text

    # --- Phase 3 states: stars custom / gift / coupon prompt ---
    if state == "stars_custom":
        store.clear_state(user_id)
        try:
            n = int(text.replace(",", "").replace("⭐", "").strip())
        except ValueError:
            n = 0
        if not (1 <= n <= 100000):
            await show(update, "Send a whole number of Stars between "
                               "1 and 100,000.")
            return
        await _send_stars_invoice(update, context, user_id, n)
        return

    if state == "gift_recipient":
        target = resolve_user_ref(text)
        if target is None:
            await show(update, "No user matches that. Send an "
                               "@username, a bare username, or a "
                               "numeric user ID:")
            return
        if target["id"] == user_id:
            await show(update, "You can't gift yourself. Send another "
                               "recipient:")
            return
        if target["banned"]:
            await show(update, "That user is banned and can't receive "
                               "gifts. Send another recipient:")
            return
        store.set_state(user_id, "gift_amount",
                        {"recipient_id": target["id"]})
        await show(update, admin_prompt(
            "Gift balance",
            f"Recipient: {_user_line(target)}\n"
            "Send the amount in USD (min $0.10):"))
        return

    if state == "gift_amount":
        recipient_id = data.get("recipient_id")
        try:
            cents = parse_usd(text)
        except ValueError:
            cents = 0
        if cents < 10:
            await show(update, "The minimum gift is $0.10. Send the "
                               "amount in USD:")
            return
        balance = store.get_balance(user_id)
        if cents > balance:
            await show(update, f"Your balance is {fmt_usd(balance)} — "
                               "send a smaller amount:")
            return
        recip = store.get_user(recipient_id) or {}
        store.clear_state(user_id)
        context.user_data["gift_pending"] = {"recipient_id": recipient_id,
                                             "cents": cents}
        lines = [
            f"{pe('users', '👥')} To: {_user_line(recip)}",
            f"{pe('money_bag', '💰')} Amount: {fmt_usd(cents)}",
            f"{pe('wallet', '👛')} Your balance after: "
            f"{fmt_usd(balance - cents)}",
        ]
        rich_text, plain_text = card_from_lines(
            f"{pe('gift', '🎁')} <b>Confirm gift</b>", lines)
        await show_card(update, rich_text, plain_text, kb([
            [ibtn("Confirm gift", f"giftgo:{recipient_id}:{cents}",
                  slot="gift", style="success")],
            [ibtn("Cancel", "nav:wallet", slot="cross", style="danger")]]))
        return

    if state == "coupon_prompt":
        pid, qty = data.get("pid"), data.get("qty")
        store.clear_state(user_id)
        p = store.get_product(pid) if pid else None
        if not p:
            return
        _u, _lt, _d, post_tier, _t = review_totals(p, qty, user_id)
        try:
            c = store.validate_coupon(text, user_id, pid, post_tier)
        except CouponError as exc:
            await show(update, f"🎟 {_coupon_error_text(exc.reason)}")
            await show_review(update, context, p, qty)
            return
        context.user_data["review_coupon"] = {
            "pid": pid, "qty": qty, "code": c["code"]}
        await show_review(update, context, p, qty)
        return

    if state == "adm_coupon_wiz":
        if not is_admin(user_id):
            store.clear_state(user_id)
            return
        wiz = dict(data or {})
        step = wiz.get("step")
        back = kb([[btn(t(lang, "btn_cancel"), "adm:coupons")]])
        if step == "code":
            code = text.strip().upper()
            if not code or len(code) > 32 or \
                    not all(ch.isalnum() or ch in "-_" for ch in code):
                await show(update, "Send a valid CODE (letters, digits, "
                                   "- or _):", back)
                return
            if store.get_coupon(code):
                await show(update, "That code already exists — send a "
                                   "different CODE:", back)
                return
            wiz.update(code=code, step="kind")
            store.set_state(user_id, "adm_coupon_wiz", wiz)
            await show(update, admin_prompt(
                "New coupon", "Choose the discount kind:"), kb([
                    [ibtn("Percent off", "adm:ckind:pct", slot="redeem",
                          style="primary"),
                     ibtn("Fixed $ off", "adm:ckind:fixed", slot="money")],
                    [btn(t(lang, "btn_cancel"), "adm:coupons")]]))
            return
        if step == "value":
            if wiz.get("kind") == "pct":
                try:
                    value = int(text)
                except ValueError:
                    value = 0
                if not (1 <= value <= 100):
                    await show(update, "Send a percent between 1 and "
                                       "100:", back)
                    return
            else:
                try:
                    value = parse_usd(text)
                except ValueError:
                    value = 0
                if value < 1:
                    await show(update, "Send the fixed discount in USD "
                                       "(e.g. 2.50):", back)
                    return
            wiz.update(value=value, step="max")
            store.set_state(user_id, "adm_coupon_wiz", wiz)
            await show(update, admin_prompt(
                "New coupon",
                "Max total uses? Send a number, or 0 for unlimited:"),
                back)
            return
        if step == "max":
            try:
                wiz["max_uses"] = max(0, int(text))
            except ValueError:
                await show(update, "Send a whole number (0 = "
                                   "unlimited):", back)
                return
            wiz["step"] = "min"
            store.set_state(user_id, "adm_coupon_wiz", wiz)
            await show(update, admin_prompt(
                "New coupon",
                "Minimum order total in USD (0 = no minimum):"), back)
            return
        if step == "min":
            try:
                wiz["min_total_cents"] = parse_usd(text)
            except ValueError:
                await show(update, "Send an amount in USD (e.g. 5 or "
                                   "0):", back)
                return
            wiz["step"] = "days"
            store.set_state(user_id, "adm_coupon_wiz", wiz)
            await show(update, admin_prompt(
                "New coupon",
                "Expiry in days? Send a number, or 0 for never:"), back)
            return
        if step == "days":
            try:
                days = max(0, int(text))
            except ValueError:
                await show(update, "Send a whole number of days (0 = "
                                   "never):", back)
                return
            wiz["expires_ts"] = (int(time.time()) + days * 86400
                                 if days else 0)
            wiz["step"] = "scope"
            store.set_state(user_id, "adm_coupon_wiz", wiz)
            await show(update, admin_prompt(
                "New coupon", "Which products does it apply to?"), kb([
                    [ibtn("All products", "adm:cscope:all", slot="products",
                          style="primary"),
                     ibtn("One product", "adm:cscope:pick",
                          slot="search")],
                    [btn(t(lang, "btn_cancel"), "adm:coupons")]]))
            return
        store.clear_state(user_id)
        return

    # --- /src password states (admin only) ---
    if state in ("src_set_pw", "src_pw"):
        if not is_admin(user_id):
            store.clear_state(user_id)
            return
        await _src_password_input(update, context, text, state)
        return

    # --- top-up flow ---
    if state == "topup_amount":
        try:
            cents = parse_usd(text)
            if cents <= 0:
                raise ValueError
        except ValueError:
            await show(update, t(lang, "topup_bad_amount"))
            return
        lo, hi = topup_min_cents(), topup_max_cents()
        if cents < lo or cents > hi:
            await show(update,
                       f"{pe('warning', '⚠️')} <b>Amount out of range</b>"
                       f"\n\nTop-ups run from ${usd_amount(lo)} to "
                       f"${usd_amount(hi)}. Type another amount:")
            return
        if data.get("coin") == BINANCE_COIN_ID:
            await _start_binance_topup(
                update, context, cents,
                delete_msg_id=data.get("prompt_msg"))
        elif wiring.is_watcher_coin(data["coin"]):
            # PaymentWatcher coins: QR + unique amount + "check now"
            # (the old auto-detection never sees these requests).
            await _start_crypto_topup(update, context, data["coin"],
                                      cents,
                                      delete_msg_id=data.get("prompt_msg"))
        elif coin_is_auto(data["coin"]):
            await _start_auto_topup(update, context, data["coin"], cents,
                                    delete_msg_id=data.get("prompt_msg"))
        else:
            await _send_topup_card(update, context, data["coin"], cents,
                                   delete_msg_id=data.get("prompt_msg"))
        return

    # --- integrated account selling: admin add flows ---
    if state == "acct_add_tg":
        if not is_admin(user_id):
            store.clear_state(user_id)
            return
        bridge = get_acct_bridge()
        if bridge is None:
            store.clear_state(user_id)
            await show(update, "⚠️ The account service is unavailable "
                               "right now.")
            return
        result = await bridge.add_number_start(text.strip())
        if not result.get("ok"):
            reason = result.get("reason") or "unknown"
            if result.get("detail") == "already_authorized":
                await show(update, "ℹ️ That number is already logged "
                                   "in on this bot — add it via tdata "
                                   "instead.")
            else:
                await show(update, f"❌ Could not send a login code "
                                   f"({reason}). Send another number:")
            return
        store.set_state(user_id, "acct_add_tg_code",
                        {"phone": result.get("phone") or text.strip()})
        phone = result.get("phone") or text.strip()
        # AUTO: try to fetch the code in the background — the admin
        # never waits for it. Be explicit about the blocker: no SMS
        # source is connected right now (ivasms keys rejected,
        # Firebase panels have no numbers), so auto-fetch will
        # likely fail and pasting the code is the live path.
        _cancel_auto_fetch(user_id)
        try:
            task = asyncio.create_task(
                _auto_fetch_login(context.bot, user_id, phone))
            _AUTO_FETCH_TASKS[user_id] = task
            task.add_done_callback(
                lambda t, uid=user_id: _AUTO_FETCH_TASKS.pop(uid, None))
        except Exception:
            pass
        await show(update, "📩 Login code sent. I'm fetching it "
                           "automatically in the background — if it "
                           "arrives, the account is added on its own.\n\n"
                           "⚠️ Auto-fetch is likely to fail right now: "
                           "no SMS source is connected (ivasms keys "
                           "rejected, Firebase panels have no numbers). "
                           "Send the code here (numbers only) when you "
                           "have it — that's the live path until an SMS "
                           "source works.")
        return

    if state == "acct_add_tg_code":
        if not is_admin(user_id):
            store.clear_state(user_id)
            return
        bridge = get_acct_bridge()
        if bridge is None:
            store.clear_state(user_id)
            await show(update, "⚠️ The account service is unavailable "
                               "right now.")
            return
        phone = (data or {}).get("phone") or ""
        code = "".join(ch for ch in text if ch.isdigit())
        await _delete_message_quietly(update)
        # The admin pasted the code — the background auto-fetch is
        # no longer needed (and must not complete after this).
        _cancel_auto_fetch(user_id)
        result = await bridge.add_number_finish(phone, code)
        if not result.get("ok"):
            if result.get("reason") == "needs_2fa":
                store.set_state(user_id, "acct_add_tg_2fa",
                                {"phone": phone})
                hint = result.get("hint")
                await show(update, "🔒 This account has 2FA on"
                           + (f" (hint: {hint})" if hint else "")
                           + ". Send the 2FA password now — it is "
                             "stored before login, never lost.")
                return
            await show(update, f"❌ Login failed "
                               f"({result.get('reason') or 'unknown'}). "
                               f"Send the code again:")
            return
        store.clear_state(user_id)
        await _send_acct_add_success(update, context, bridge, phone,
                                     result)
        return

    if state == "acct_add_tg_2fa":
        if not is_admin(user_id):
            store.clear_state(user_id)
            return
        bridge = get_acct_bridge()
        if bridge is None:
            store.clear_state(user_id)
            await show(update, "⚠️ The account service is unavailable "
                               "right now.")
            return
        phone = (data or {}).get("phone") or ""
        await _delete_message_quietly(update)
        result = await bridge.complete_2fa(phone, text)
        if not result.get("ok"):
            await show(update, f"❌ 2FA login failed "
                               f"({result.get('reason') or 'unknown'}). "
                               f"The password was saved — send the "
                               f"correct password again:")
            return
        store.clear_state(user_id)
        await _send_acct_add_success(update, context, bridge, phone,
                                     result)
        return

    # Buyer-pasted code fast path, step 2: the code was accepted
    # but the account needs its 2FA password. The buyer sends it
    # here; it is stored (never lost) and the login completes.
    if state == "acct_code_2fa":
        bridge = _bridge(context)
        phone = (data or {}).get("phone") or ""
        await _delete_message_quietly(update)
        result = await bridge.complete_2fa(phone, text)
        if not result.get("ok"):
            await show(update, "❌ 2FA login failed "
                               f"({result.get('reason') or 'unknown'}). "
                               "The password was saved — send the "
                               "correct password again:")
            return
        store.clear_state(user_id)
        zip_path = result.get("tdata_zip")
        await show(update, "✅ Code accepted — the bot is logged in "
                           f"to +{phone} again. Here is a fresh "
                           "tdata ZIP for the account:")
        if zip_path and os.path.isfile(zip_path):
            try:
                with open(zip_path, "rb") as fh:
                    await update.effective_chat.send_document(
                        fh, caption=f"tdata-{phone}.zip")
            except Exception:
                pass
        return

    if state == "acct_add_wa":
        if not is_admin(user_id):
            store.clear_state(user_id)
            return
        bridge = get_acct_bridge()
        if bridge is None:
            store.clear_state(user_id)
            await show(update, "⚠️ The account service is unavailable "
                               "right now.")
            return
        result = await bridge.add_number_start(text.strip(), "whatsapp")
        store.clear_state(user_id)
        if not result.get("ok") or not result.get("pairing_code"):
            await show(update, f"❌ Could not start WhatsApp pairing "
                               f"({result.get('reason') or 'unknown'}). "
                               f"Send another number:")
            return
        await show(update, "📱 WhatsApp pairing code:\n"
                           f"<code>{html.escape(str(result['pairing_code']))}</code>\n\n"
                           f"Enter it in WhatsApp (Linked Devices → "
                           f"Link with phone number) within a few "
                           f"minutes. The account appears in stock "
                           f"once it is linked.",
                   )
        return

    if state == "acct_add_render":
        if not is_admin(user_id):
            store.clear_state(user_id)
            return
        result = await render_mod.handle_render_add(
            context.bot, store, user_id, text)
        if result.get("status") == "invalid":
            await show(update, result["message"])
            return
        if result.get("status") == "need_password":
            store.set_state(user_id, "acct_add_render_pw",
                            {"email": result["email"]})
            await show(update, result["message"])
            return
        store.clear_state(user_id)  # accepted: ack already sent
        return

    if state == "acct_add_render_pw":
        if not is_admin(user_id):
            store.clear_state(user_id)
            return
        email = (data or {}).get("email") or ""
        await _delete_message_quietly(update)
        await render_mod.handle_render_add_password(
            context.bot, store, user_id, email, text)
        store.clear_state(user_id)
        return

    if state == "acct_add_ilovepdf":
        if not is_admin(user_id):
            store.clear_state(user_id)
            return
        result = await ilovepdf_mod.handle_ilovepdf_add(
            context.bot, store, user_id, text)
        if result.get("status") == "invalid":
            await show(update, result["message"])
            return
        if result.get("status") == "need_password":
            store.set_state(user_id, "acct_add_ilovepdf_pw",
                            {"email": result["email"]})
            await show(update, result["message"])
            return
        store.clear_state(user_id)  # accepted: ack already sent
        return

    if state == "acct_add_ilovepdf_pw":
        if not is_admin(user_id):
            store.clear_state(user_id)
            return
        email = (data or {}).get("email") or ""
        await _delete_message_quietly(update)
        await ilovepdf_mod.handle_ilovepdf_add_password(
            context.bot, store, user_id, email, text)
        store.clear_state(user_id)
        return

    if state == "acct_bulk_render":
        if not is_admin(user_id):
            store.clear_state(user_id)
            return
        result = await render_mod.handle_render_bulk_add(
            context.bot, store, user_id, text)
        if result.get("status") == "invalid":
            await show(update, result["message"])
            return
        store.clear_state(user_id)  # accepted: ack already sent
        return

    if state == "acct_bulk_ilovepdf":
        if not is_admin(user_id):
            store.clear_state(user_id)
            return
        result = await ilovepdf_mod.handle_ilovepdf_bulk_add(
            context.bot, store, user_id, text)
        if result.get("status") == "invalid":
            await show(update, result["message"])
            return
        store.clear_state(user_id)  # accepted: ack already sent
        return

    if state == "acct_add_tdata":
        if not is_admin(user_id):
            store.clear_state(user_id)
            return
        if text.startswith(("http://", "https://")):
            bridge = get_acct_bridge()
            if bridge is None:
                store.clear_state(user_id)
                await show(update, "⚠️ The account service is "
                                   "unavailable right now.")
                return
            await show(update, "⬇️ Downloading the archive — this can "
                               "take a while for big files. I will "
                               "check every tdata and report when done.")
            started = time.time()
            result = await bridge.bulk_add_from_link(text)
            store.clear_state(user_id)
            if not result.get("ok"):
                await show(update, f"❌ Download failed "
                                   f"({result.get('reason') or 'unknown'}"
                                   f"{': ' + str(result.get('detail')) if result.get('detail') else ''}).")
                return
            await _send_bulk_report(context.bot, user_id, result,
                                    {"url": text},
                                    time.time() - started, bridge)
            await _fire_restock_alerts(context.bot, bridge)
            return
        await show(update, "Send a download link (http/https) — or "
                           "send the file itself as a document.")
        return

    if state == "acct_restock_sub":
        bridge = get_acct_bridge()
        code = "".join(ch for ch in text if ch.isdigit())
        store.clear_state(user_id)
        if bridge is None or not code:
            await show(update, "⚠️ Could not subscribe — send a dial "
                               "code like 855.")
            return
        ok = bridge.subscribe_restock(user_id, code)
        await show(update,
                   f"🔔 Done — I will DM you once when +{code} "
                   f"accounts are back in stock."
                   if ok else
                   f"🔔 You are already subscribed for +{code}.")
        return

    if state in ("topup_proof", "topup_card"):
        await _finish_topup(update, context, proof=text, photo_id=None)
        return

    if state == "topup_any_amount":
        try:
            cents = parse_usd(text)
            # Audit L3: the any-amount path takes the SAME min/max
            # bounds as the fixed-amount path.
            if cents < topup_min_cents() or cents > topup_max_cents():
                raise ValueError
        except ValueError:
            await show(update, t(lang, "topup_bad_amount"))
            return
        await _complete_topup(update, context, data, cents,
                              data.get("proof") or text,
                              data.get("photo_id"))
        return

    # --- support ticket message (user side) ---
    if state == "support_msg":
        await handle_support_message(update, context, text, photo_id=None)
        return

    # --- product search (user side) ---
    if state == "search_query":
        results = store.search_products(text)
        # Smart input (surface 3): a coin reference also matches the
        # coin's symbol in product names ('litecoin' finds LTC goods).
        seen_ids = {p["id"] for p in results}
        for coin_id in resolve_coins(text):
            symbol, _net = coin_info(coin_id)
            for p in store.search_products(symbol):
                if p["id"] not in seen_ids:
                    results.append(p)
                    seen_ids.add(p["id"])
        store.clear_state(user_id)
        if not results:
            await show(update, t(lang, "search_none", q=html.escape(text)),
                       kb([back_home_row(lang)]))
            return
        rows = [[product_list_button(p)] for p in results]
        rows.append(back_home_row(lang))
        await show(update, t(lang, "search_results", q=html.escape(text)),
                   kb(rows))
        return

    # --- redeem code (user side) ---
    if state == "redeem_code":
        try:
            amount = store.redeem_apply(user_id, text)
        except InvalidCode:
            await show(update, t(lang, "redeem_invalid"),
                       kb([back_home_row(lang)]))
            return
        except CodeUsed:
            await show(update, t(lang, "redeem_used"),
                       kb([back_home_row(lang)]))
            return
        except CodeDisabled:
            await show(update, t(lang, "redeem_disabled"),
                       kb([back_home_row(lang)]))
            return
        store.clear_state(user_id)
        await show(update,
                   t(lang, "redeem_ok", amount=usd_amount(amount),
                     balance=usd_amount(store.get_balance(user_id))),
                   kb([back_home_row(lang)]))
        lines = [
            f"{pe('profile', '👤')} User: "
            f"{_user_line(store.get_user(user_id) or {})}",
            f"{pe('ticket', '🎟')} Code: "
            f"<code>{html.escape(text.strip().upper())}</code>",
            f"{pe('spent', '💵')} Amount credited: {fmt_usd(amount)}",
            f"{pe('wallet', '👛')} Balance after: "
            f"{fmt_usd(store.get_balance(user_id))}",
        ]
        rich_text, plain_text = card_from_lines(
            f"{pe('redeem', '🎟')} <b>Redeem code used</b>", lines)
        await alert_admins(context, "redeems",
                           f"{user_id}:{text.strip().upper()}",
                           rich_text, plain=plain_text)
        await send_menu_message(update)
        return

    # --- custom quantity (user side) ---
    if state == "buy_qty_custom":
        # Smart input: digits, '+5', or 'all'/'max' (= the cap).
        qty = parse_quantity(text, int(data.get("max") or 0)) or 0
        if qty < 1 or qty > int(data.get("max") or 0):
            await show(update, t(lang, "custom_qty_bad", max=data.get("max")))
            return
        pid = data["pid"]
        store.clear_state(user_id)
        p = store.get_product(pid)
        if not p or p.get("deleted"):
            await send_home(update, user_id)
            return
        if not await force_gate_ok(update, context):
            return
        plan_id = data.get("plan_id")
        if plan_id:
            # Custom quantity for a PLAN (pqtyc): the review runs on
            # the plan view and the plan is stashed for buyes.
            plan = store.get_plan(plan_id)
            if not plan or not plan["active"] \
                    or plan["product_id"] != pid:
                await send_home(update, user_id)
                return
            context.user_data["review_plan"] = {"pid": pid,
                                                "plan_id": plan_id}
            await show_review(update, context,
                              plan_product_view(p, plan), qty)
            return
        await show_review(update, context, p, qty)
        return

    # --- checkout buyer input (owner 2026-11-29): the value the
    # buyer sends for a manual / pre-order product's input prompt.
    # User side, above the admin wall. The router's text is already
    # trimmed at the edges; interior lines are stored verbatim.
    if state == "buy_input":
        if text.strip().lower() in ("/cancel", "cancel"):
            store.clear_state(user_id)
            await send_home(update, user_id)
            return
        value = text.strip()
        if not value:
            await show(update, t(lang, "buy_input_empty"))
            return
        if len(value) > 500:
            await show(update, t(lang, "buy_input_too_long"))
            return
        pid = data.get("pid")
        qty = int(data.get("qty") or 1)
        p = store.get_product(pid) if pid else None
        if not p or p.get("deleted"):
            store.clear_state(user_id)
            await send_home(update, user_id)
            return
        # Claim + clear BEFORE the first await (same discipline as
        # buyes_cb): a duplicate send of the value can never create
        # a second order.
        key = (user_id, pid, qty)
        if key in _buy_inflight:
            store.clear_state(user_id)
            return
        _buy_inflight.add(key)
        store.clear_state(user_id)
        try:
            await _buyes_execute(update, context, p, pid, qty,
                                 buyer_input=value)
        finally:
            _buy_inflight.discard(key)
        return

    # --- DM threads (Admin Panel v2): the admin compose state AND
    # the user reply state both live ABOVE the admin wall — the user
    # side is not admin-only (the capture re-checks roles itself).
    if state in ("adm_thread_send", "usr_thread_reply"):
        await _thread_capture(update, context)
        return

    # --- Manual-delivery compose (owner 2026-11-28): also above the
    # admin wall — the capture re-checks admin itself, like threads.
    if state == "adm_deliver2":
        await _mdeliver_capture(update, context)
        return

    # --- everything below is admin-only ---
    if not is_admin(user_id):
        store.clear_state(user_id)
        return

    if state == "adm_cat_add":
        (en, ar, en_id, en_fb, ar_id, ar_fb,
         en_side, ar_side) = _pair_name_capture(
            text, _msg_entities(update), _msg_raw_text(update))
        store.add_category(en, ar, name_emoji_id=en_id,
                           name_emoji_fb=en_fb, name_ar_emoji_id=ar_id,
                           name_ar_emoji_fb=ar_fb, name_emoji=en_side,
                           name_ar_emoji=ar_side)
        store.clear_state(user_id)
        await show(update, "✅ Category added." if lang == "en" else "✅ تمت إضافة القسم.")
        await show_admin_panel(update, lang)
        return

    if state == "adm_cat_rename":
        (en, ar, en_id, en_fb, ar_id, ar_fb,
         en_side, ar_side) = _pair_name_capture(
            text, _msg_entities(update), _msg_raw_text(update))
        store.rename_category(data["cat_id"], en, ar,
                              name_emoji_id=en_id, name_emoji_fb=en_fb,
                              name_ar_emoji_id=ar_id,
                              name_ar_emoji_fb=ar_fb,
                              name_emoji=en_side, name_ar_emoji=ar_side)
        store.clear_state(user_id)
        await show(update, "✅ Renamed." if lang == "en" else "✅ تمت إعادة التسمية.")
        await show_admin_panel(update, lang)
        return

    if state == "adm_prod_name":
        (en, ar, en_id, en_fb, ar_id, ar_fb,
         en_side, ar_side) = _pair_name_capture(
            text, _msg_entities(update), _msg_raw_text(update))
        data.update({"name_en": en, "name_ar": ar,
                     "name_emoji_id": en_id, "name_emoji_fb": en_fb,
                     "name_ar_emoji_id": ar_id, "name_ar_emoji_fb": ar_fb,
                     "name_emoji": en_side, "name_ar_emoji": ar_side})
        store.set_state(user_id, "adm_prod_desc", data)
        await show(update, "Description as:\nEN desc | AR desc  (send - for none)\n\n"
                   + DESC_HELP
                   if lang == "en" else "الوصف بالشكل:\nالوصف بالإنجليزية | الوصف بالعربية  (أرسل - لتركه فارغاً)")
        return

    if state == "adm_prod_desc":
        if text == "-":
            en, ar, en_spans, ar_spans = "", "", [], []
        else:
            en, ar = _split_pair(text)
            en_spans, ar_spans = _pair_spans(
                text, _msg_entities(update), _msg_raw_text(update))
        data.update({"desc_en": en, "desc_ar": ar,
                     "desc_emoji_en": emoji_sidecar_dumps(en_spans),
                     "desc_emoji_ar": emoji_sidecar_dumps(ar_spans)})
        store.set_state(user_id, "adm_prod_price", data)
        await show(update, "Price in USD (e.g. 12.50):" if lang == "en"
                   else "السعر بالدولار (مثال: 12.50):")
        return

    if state == "adm_plan_name":
        name = text.strip()
        if not name or len(name) > 60:
            await show(update, "Send a plan name (1–60 characters):")
            return
        store.set_state(user_id, "adm_plan_price",
                        {"pid": data["pid"], "name": name})
        await show(update,
                   f"Plan <b>{html.escape(name)}</b> — now send its "
                   f"price in USD (e.g. 2.50):",
                   kb([cancel_row()]))
        return

    if state == "adm_plan_price":
        try:
            cents = parse_usd(text)
            if cents < 0:
                raise ValueError
        except ValueError:
            await show(update, t(lang, "topup_bad_amount"))
            return
        store.clear_state(user_id)
        plan = store.create_plan(data["pid"], data["name"], cents)
        p = store.get_product(data["pid"])
        await show(update,
                   f"✅ Plan <b>{html.escape(plan['name'])}</b> "
                   f"({fmt_usd(plan['price_cents'])}) added to "
                   f"<b>{pname_html(p)}</b>.\nLoad its stock from "
                   f"Plans → 🎟 Load.",
                   kb([[btn("🧩 Plans", f"adm:plans:{data['pid']}")],
                       [btn(t(lang, "btn_back"),
                            f"adm:prod:{data['pid']}")]]))
        return

    if state == "adm_plan_edit_warranty":
        # Plan warranty (owner 2026-11-29): the admin's own words,
        # stored verbatim with the premium-emoji sidecar; '-' clears
        # the plan-level warranty (the plan inherits the product's
        # again). Display-only — no fulfilment logic reads it.
        plan_id = data["plan_id"]
        if text == "-":
            store.set_plan_warranty(plan_id, "", "")
        else:
            store.set_plan_warranty(
                plan_id, text,
                emoji_sidecar_dumps(_spans_for_stored(
                    _msg_raw_text(update), text, _msg_entities(update))))
        store.clear_state(user_id)
        plan = store.get_plan(plan_id)
        await show(update,
                   f"✅ Warranty updated for plan "
                   f"<b>{html.escape(plan['name'])}</b>.",
                   kb([[btn("🧩 Plans", f"adm:plans:{data['pid']}")],
                       [btn(t(lang, "btn_back"),
                            f"adm:prod:{data['pid']}")]]))
        return

    if state == "adm_prod_price":
        try:
            cents = parse_usd(text)
            if cents < 0:
                raise ValueError
        except ValueError:
            await show(update, t(lang, "topup_bad_amount"))
            return
        data["price_cents"] = cents
        store.set_state(user_id, "adm_prod_type", data)
        await show(update,
                   admin_prompt(
                       "Product type",
                       "Send the type in your own words (e.g. Stable, "
                       "Shared, Private), or - to skip."
                       if lang == "en" else
                       "أرسل النوع بكلماتك (مثال: Stable، Shared، "
                       "Private)، أو - للتخطي."),
                   kb([cancel_row()]))
        return

    if state == "adm_prod_type":
        # The TYPE is the owner's choice (2026-11-28): free text,
        # stored verbatim; '-' skips (card keeps the — fallback).
        if text == "-":
            data["ptype"] = ""
            data["ptype_emoji"] = ""
        else:
            data["ptype"] = text
            data["ptype_emoji"] = emoji_sidecar_dumps(_spans_for_stored(
                _msg_raw_text(update), text, _msg_entities(update)))
        store.set_state(user_id, "adm_prod_delivery", data)
        rows = [[btn("🔑 Code", "adm:prod_delivery:code"),
                 btn("🔗 Link", "adm:prod_delivery:link")],
                [btn("📧 Mail + Password", "adm:prod_delivery:mailpass"),
                 btn("📄 File (unique)", "adm:prod_delivery:file_unique")],
                [btn("🗂 File (shared)", "adm:prod_delivery:file_shared"),
                 btn("🚚 Manual", "adm:prod_delivery:manual")],
                [btn("⏳ Pre-order", "adm:prod_delivery:preorder")]]
        await show(update, "Delivery type:" if lang == "en" else "نوع التسليم:", kb(rows))
        return

    if state == "adm_prod_eta":
        # Pre-order ETA (owner 2026-11-29): the admin's own words,
        # stored verbatim with its premium-emoji sidecar (same
        # capture as the product Type); '-' skips (no ETA shown).
        if text == "-":
            data["eta_text"] = ""
            data["eta_emoji"] = ""
        else:
            data["eta_text"] = text
            data["eta_emoji"] = emoji_sidecar_dumps(_spans_for_stored(
                _msg_raw_text(update), text, _msg_entities(update)))
        store.set_state(user_id, "adm_prod_duration", data)
        await show(update, "Duration in days (0 = no duration):"
                   if lang == "en" else "المدة بالأيام (0 = بلا مدة):")
        return

    if state == "adm_prod_duration":
        try:
            # Smart input: '15', '15d', '15 days', '2 weeks', '1 month'.
            days = parse_duration_days(text)
            if days < 0:
                raise ValueError
        except ValueError:
            await show(update, "Send a duration: 15, 15 days, 2 weeks "
                               "(0 = none)."
                       if lang == "en" else "أرسل عدد أيام صحيحاً (0 = بلا مدة).")
            return
        pid = store.add_product(data["cat_id"], data["name_en"], data["name_ar"],
                                data["desc_en"], data["desc_ar"], data["price_cents"],
                                duration_days=days,
                                delivery_type=data.get("delivery_type") or "manual",
                                ptype=data.get("ptype") or "",
                                name_emoji_id=data.get("name_emoji_id"),
                                name_emoji_fb=data.get("name_emoji_fb") or "",
                                name_ar_emoji_id=data.get("name_ar_emoji_id"),
                                name_ar_emoji_fb=data.get("name_ar_emoji_fb") or "",
                                name_emoji=data.get("name_emoji") or "",
                                name_ar_emoji=data.get("name_ar_emoji") or "",
                                desc_emoji_en=data.get("desc_emoji_en") or "",
                                desc_emoji_ar=data.get("desc_emoji_ar") or "",
                                ptype_emoji=data.get("ptype_emoji") or "",
                                eta_text=data.get("eta_text") or "",
                                eta_emoji=data.get("eta_emoji") or "")
        store.clear_state(user_id)
        await show(update, f"✅ Product #{pid} created." if lang == "en"
                   else f"✅ تم إنشاء المنتج #{pid}.")
        await show_admin_panel(update, lang)
        return

    if state == "adm_prod_edit_price":
        try:
            cents = parse_usd(text)
            if cents < 0:
                raise ValueError
        except ValueError:
            await show(update, t(lang, "topup_bad_amount"))
            return
        store.update_product(data["pid"], price_cents=cents)
        store.clear_state(user_id)
        await show(update, "✅ Price updated." if lang == "en" else "✅ تم تحديث السعر.")
        await show_admin_panel(update, lang)
        return

    if state == "adm_prod_edit_name":
        (en, ar, en_id, en_fb, ar_id, ar_fb,
         en_side, ar_side) = _pair_name_capture(
            text, _msg_entities(update), _msg_raw_text(update))
        store.update_product(data["pid"], name_en=en, name_ar=ar,
                             name_emoji_id=en_id, name_emoji_fb=en_fb,
                             name_ar_emoji_id=ar_id,
                             name_ar_emoji_fb=ar_fb,
                             name_emoji=en_side, name_ar_emoji=ar_side)
        store.clear_state(user_id)
        await show(update, "✅ Name updated." if lang == "en" else "✅ تم تحديث الاسم.")
        await show_admin_panel(update, lang)
        return

    if state == "adm_prod_edit_desc":
        # In-place edit on the SAME product id (owner 2026-11-28):
        # update_product only — an edit never creates a row. The new
        # text's sidecar REPLACES the old one (never merged stale).
        if text == "-":
            en, ar, en_spans, ar_spans = "", "", [], []
        else:
            en, ar = _split_pair(text)
            en_spans, ar_spans = _pair_spans(
                text, _msg_entities(update), _msg_raw_text(update))
        store.update_product(data["pid"], desc_en=en, desc_ar=ar,
                             desc_emoji_en=emoji_sidecar_dumps(en_spans),
                             desc_emoji_ar=emoji_sidecar_dumps(ar_spans))
        store.clear_state(user_id)
        await show(update, "✅ Description updated." if lang == "en" else "✅ تم تحديث الوصف.")
        await show_admin_panel(update, lang)
        return

    if state == "adm_mp_link":
        if not text.strip():
            await show(update, "Send the Mail Access link "
                               "(one line, non-empty):")
            return
        data["mail_access"] = text.strip()
        data["link_done"] = True
        store.set_state(user_id, "adm_mp_wizard", data)
        await _mp_wizard_next(update, context)
        return

    if state == "adm_mp_batch_link":
        # Bulk mailpass batch link (wave 2.1 rider): "-" = no Mail
        # Access line for this batch; anything else is the batch
        # link, stored exactly as typed (and remembered per product
        # inside _mp_batch_finish). The answer moves the batch to the
        # notes step (wave 2.2 rider) — nothing is written yet.
        if not text.strip():
            await _mp_batch_prompt(update, data["pid"],
                                   len(data["need"]),
                                   len(data["items"]))
            return
        access = "" if text.strip() == "-" else text.strip()
        await _mp_batch_to_notes(update, access)
        return

    if state == "adm_mp_batch_notes":
        # Batch notes (wave 2.2 rider): "-" = no batch notes; any
        # other text is THIS batch's instructions, captured with its
        # premium entities exactly like the product instructions
        # save path (spans re-based onto the stored text).
        access = (data or {}).get("access") or ""
        if text.strip() == "-":
            await _mp_batch_finish(update, context, access, notes="")
            return
        spans = _spans_for_stored(_msg_raw_text(update), text,
                                  _msg_entities(update))
        await _mp_batch_finish(update, context, access, notes=text,
                               notes_spans=spans)
        return

    if state == "adm_mp_notes":
        # Instructions are the admin's words — stored verbatim.
        data["instructions"] = text
        data["notes_done"] = True
        store.set_state(user_id, "adm_mp_wizard", data)
        await _mp_wizard_next(update, context)
        return

    if state == "adm_codes":
        await _start_stock_scan(update, context, text, data)
        return

    if state == "adm_pay_net":
        coin = data["coin"]
        store.clear_state(user_id)
        if text == "-":
            store.delete_setting(f"net_{coin}")
            note = f"↩️ {coin} network label reset to the default."
        else:
            store.set_setting(f"net_{coin}", text)
            note = f"✅ {coin} network label set to {html.escape(text)}."
        await show(update, note)
        await show_admin_panel(update, lang)
        return

    # --- top-up rejection reason (admin) ---
    if state == "adm_topup_reason":
        top = store.get_topup(data["tid"])
        store.clear_state(user_id)
        if top:
            done = await _finalize_topup_reject(context, top, user_id, text)
            await show(update, "❌ Top-up rejected." if done
                       else "Already processed.")
        await show_admin_panel(update, lang)
        return

    # --- broadcast templates (admin): price drop + new stock ---
    if state == "adm_bcpd_price":
        try:
            cents = parse_usd(text)
            if cents <= 0:
                raise ValueError
        except ValueError:
            await show(update, "Send a price, e.g. 2.25.")
            return
        data["price"] = cents
        store.set_state(user_id, "adm_bcpd_days", data)
        await show(update, "For how many days should the promo run? "
                           "(e.g. 3 — fractions allowed)")
        return

    if state == "adm_bcpd_days":
        try:
            days = float(text)
            if days <= 0:
                raise ValueError
        except ValueError:
            await show(update, "Send a number of days, e.g. 3.")
            return
        pid = data["pid"]
        store.set_state(user_id, "adm_bcpd_preview",
                        {"pid": pid, "price": data["price"], "days": days})
        p = store.get_product(pid)
        text_out, _markup = price_drop_parts(p, data["price"])
        rows = [[btn("✅ Send broadcast", "adm:bcpd_go"),
                 btn("❌ Cancel", "adm:broadcast")]]
        await show(update,
                   "👁 <b>Preview:</b>\n\n" + text_out + "\n\n"
                   "Nothing is sent (and no promo applied) until you "
                   "confirm.", kb(rows))
        return

    if state == "adm_bcns_n":
        pid = data["pid"]
        # Phase 0.10 stock truth: the announced 'Added' is ALWAYS the
        # recorded inserted count of the product's last real load —
        # never the typed number (the live defect: 'Added: 1 / Current
        # stock: 0' for a product whose only code was already used).
        # Any positive input (or '-') proceeds to the anchored preview.
        n_typed = parse_quantity(text) or 0
        if text != "-" and n_typed < 1:
            await show(update, "Send a number (or -) to preview the "
                               "announcement.")
            return
        if store.get_setting(f"last_load:{pid}") is None:
            # Digest rider (2026-11-28): "No stock load recorded"
            # may fire ONLY when no record exists at all — a record
            # that exists (even a legacy clobbered "0") is a
            # different, honest message below.
            store.clear_state(user_id)
            await show(update, "No stock load recorded for this "
                               "product yet — add stock first; "
                               "announcements always use the real "
                               "inserted count.")
            return
        n = last_load_count(pid)
        if n < 1:
            store.clear_state(user_id)
            await show(update, "The recorded load for this product "
                               "is 0 — add stock first; announcements "
                               "always use the real inserted count.")
            return
        store.set_state(user_id, "adm_bcns_preview", {"pid": pid, "n": n})
        p = store.get_product(pid)
        text_out, _plain, _markup = stock_alert_parts(
            p, n, store.pool_stock(p))
        rows = [[btn("✅ Send broadcast", "adm:bcns_go"),
                 btn("❌ Cancel", "adm:broadcast")]]
        await show(update, "👁 <b>Preview:</b>\n\n" + text_out, kb(rows))
        return

    if state == "adm_bcrd_n":
        pid = data["pid"]
        try:
            n = int(text)
            if n < 1:
                raise ValueError
        except ValueError:
            await show(update, "Send the added count (whole number ≥ 1).")
            return
        picks = dict(data.get("picks") or {})
        picks[str(pid)] = n
        new_data = {"picks": picks, "dest": data.get("dest") or "dm"}
        store.set_state(user_id, "adm_bcrd_preview", new_data)
        await digest_preview_show(update, new_data)
        return

    # --- product editor fields (v2) ---
    if state == "adm_bct_name":
        name = text.strip()[:80]
        if not name:
            await show(update, "Send a template name.")
            return
        if data.get("payload"):
            body, entities_json, photo = data["payload"]
            store.create_broadcast_template(name, body, entities_json,
                                            photo, user_id)
            store.clear_state(user_id)
            await show(update, f"🗂 Template <b>{html.escape(name)}</b> "
                               f"saved.",
                       kb([[btn("🗂 Templates", "adm:bct_list")],
                           [btn("⬅️ Back", "adm:broadcast")]]))
        else:
            store.set_state(user_id, "adm_bct_content",
                            {"name": name})
            await show(update, f"🗂 <b>{html.escape(name)}</b> — now "
                               f"send the template content (text, or "
                               f"a photo with a caption). Your premium "
                               f"emoji are kept exactly.")
        return

    if state == "adm_bcs_when":
        send_ts = _parse_schedule_when(text)
        if send_ts is None or send_ts <= int(time.time()):
            await show(update, "Send a FUTURE time: hours from now "
                               "(e.g. 5) or YYYY-MM-DD HH:MM (UTC).")
            return
        await _bc_create_job_from_state(update, context, data, send_ts)
        return

    if state == "adm_flash_pct":
        pid = data["pid"]
        try:
            pct = int(text)
            if not 1 <= pct <= 99:
                raise ValueError
        except ValueError:
            await show(update, "Send a whole percent between 1 and 99.")
            return
        store.clear_state(user_id)
        p = store.get_product(pid)
        if not p:
            return
        text_out, markup = flash_duration_parts(p, pct)
        await show(update, text_out, markup)
        return

    if state == "adm_flash_hours":
        pid, pct = data["pid"], data["pct"]
        try:
            hours = float(text)
            if hours <= 0 or hours > 24 * 30:
                raise ValueError
        except ValueError:
            await show(update, "Send the duration in hours "
                               "(e.g. 2 or 0.5).")
            return
        store.clear_state(user_id)
        p = store.get_product(pid)
        if p:
            await activate_flash_sale(context, p, pct, hours)
            await show(update, "⚡ Flash Sale is live!")
            await show_admin_panel(update, lang)
        return

    if state == "adm_prod_edit_promo":
        pid = data["pid"]
        if text == "-":
            store.update_product(pid, promo_price_cents=None, promo_until_ts=0)
        else:
            parts = text.split()
            try:
                price = parse_usd(parts[0])
                hours = float(parts[1])
                if price < 0 or hours <= 0:
                    raise ValueError
            except Exception:
                await show(update, "Format: PRICE HOURS (e.g. 2.25 48), or - to clear.")
                return
            store.update_product(
                pid, promo_price_cents=price,
                promo_until_ts=int(time.time() + hours * 3600))
        store.clear_state(user_id)
        await show(update, "✅ Promo updated.")
        await show_admin_panel(update, lang)
        return

    if state == "adm_prod_edit_warranty":
        # '-' clears back to the standing default (owner
        # 2026-11-29: the warranty buttons set AND clear).
        if text == "-":
            store.update_product(data["pid"], warranty="No Warranty",
                                 warranty_emoji="")
        else:
            store.update_product(
                data["pid"], warranty=text,
                warranty_emoji=emoji_sidecar_dumps(_spans_for_stored(
                    _msg_raw_text(update), text, _msg_entities(update))))
        store.clear_state(user_id)
        await show(update, "✅ Warranty updated.")
        await show_admin_panel(update, lang)
        return

    if state == "adm_prod_edit_type":
        value = "" if text == "-" else text
        store.update_product(
            data["pid"], ptype=value,
            ptype_emoji=emoji_sidecar_dumps(_spans_for_stored(
                _msg_raw_text(update), value, _msg_entities(update)))
            if value else "")
        store.clear_state(user_id)
        await show(update, "✅ Type updated.")
        await show_admin_panel(update, lang)
        return

    if state == "adm_prod_edit_duration_text":
        value = "" if text == "-" else text
        store.update_product(
            data["pid"], duration_text=value,
            duration_emoji=emoji_sidecar_dumps(_spans_for_stored(
                _msg_raw_text(update), value, _msg_entities(update)))
            if value else "")
        store.clear_state(user_id)
        await show(update, "✅ Duration text updated.")
        await show_admin_panel(update, lang)
        return

    if state == "adm_prod_edit_eta":
        value = "" if text == "-" else text
        store.update_product(
            data["pid"], eta_text=value,
            eta_emoji=emoji_sidecar_dumps(_spans_for_stored(
                _msg_raw_text(update), value, _msg_entities(update)))
            if value else "")
        store.clear_state(user_id)
        await show(update, "✅ Pre-order ETA updated.")
        await show_admin_panel(update, lang)
        return

    if state == "adm_prod_edit_input":
        value = "" if text == "-" else text
        store.set_input_prompt(
            data["pid"], value,
            emoji_sidecar_dumps(_spans_for_stored(
                _msg_raw_text(update), value, _msg_entities(update)))
            if value else "")
        store.clear_state(user_id)
        await show(update, "✅ Checkout input prompt updated.")
        await show_admin_panel(update, lang)
        return

    if state == "adm_prod_edit_maxqty":
        try:
            qty = int(text)
            if qty < 1:
                raise ValueError
        except ValueError:
            await show(update, "Send a whole number ≥ 1.")
            return
        store.update_product(data["pid"], max_qty=qty)
        store.clear_state(user_id)
        await show(update, "✅ Max qty updated.")
        await show_admin_panel(update, lang)
        return

    if state == "adm_prod_edit_tiers":
        pid = data["pid"]
        if text.lower() in ("off", "-"):
            store.set_bulk_tiers(pid, [])
        else:
            tiers = []
            try:
                for line in text.splitlines():
                    if not line.strip():
                        continue
                    min_s, price_s = line.split()
                    tiers.append({"min_qty": int(min_s),
                                  "price_cents": parse_usd(price_s)})
                if not tiers:
                    raise ValueError
                store.set_bulk_tiers(pid, tiers)
            except Exception:
                await show(update, "Format: one tier per line as MIN_QTY PRICE "
                                   "(e.g. '10 0.90'), or 'off' to clear.")
                return
        store.clear_state(user_id)
        await show(update, "✅ Bulk tiers updated.")
        await show_admin_panel(update, lang)
        return

    if state == "adm_prod_photo":
        if text == "-":
            store.update_product(data["pid"], photo_file_id="")
            store.clear_state(user_id)
            await show(update, "✅ Photo removed.")
            await show_admin_panel(update, lang)
        else:
            await show(update, "Send a photo, or - to remove the current one.")
        return

    if state in ("adm_prod_edit_template", "adm_prod_edit_instructions"):
        pid = data["pid"]
        p = store.get_product(pid)
        value = "" if text == "-" else text
        sidecar = emoji_sidecar_dumps(_spans_for_stored(
            _msg_raw_text(update), value, _msg_entities(update)))
        sdata = {"pid": pid}
        if state == "adm_prod_edit_template":
            sdata["template"] = value
            sdata["template_emoji"] = sidecar
        else:
            sdata["instructions"] = value
            sdata["instructions_emoji"] = sidecar
        store.set_state(user_id, "adm_tpl_preview", sdata)
        preview = preview_delivery_text(
            p, template=sdata.get("template"),
            instructions=sdata.get("instructions"),
            template_emoji=sdata.get("template_emoji"),
            instructions_emoji=sdata.get("instructions_emoji"))
        rows = [[btn("💾 Save", "adm:tpl_save"),
                 btn("❌ Discard", "adm:tpl_discard")]]
        await show(update,
                   "👁 <b>Preview — exactly what the buyer receives:</b>\n\n"
                   + preview, kb(rows))
        return

    # --- redeem code generation (admin) ---
    if state == "adm_redeem_amount":
        try:
            cents = parse_usd(text)
            if cents <= 0:
                raise ValueError
        except ValueError:
            await show(update, t(lang, "topup_bad_amount"))
            return
        store.set_state(user_id, "adm_redeem_qty", {"amount_cents": cents})
        await show(update, "How many codes? (1–100)")
        return

    if state == "adm_redeem_qty":
        try:
            qty = int(text)
            if qty < 1 or qty > 100:
                raise ValueError
        except ValueError:
            await show(update, "Send a whole number between 1 and 100.")
            return
        codes = store.generate_redeem_codes(data["amount_cents"], qty)
        store.clear_state(user_id)
        lines = [f"🎟 <b>{qty} code(s) of {fmt_usd(data['amount_cents'])}:</b>",
                 ""]
        lines += [f"<code>{c}</code>" for c in codes]
        await show(update, "\n".join(lines))
        await show_admin_panel(update, lang)
        return

    # --- settings values (admin) ---
    if state == "adm_set_website":
        store.set_setting("website_url", "" if text == "-" else text)
        store.clear_state(user_id)
        await show(update, "✅ Website URL saved.")
        await show_admin_panel(update, lang)
        return

    if state == "adm_set_starsrate":
        try:
            rate = int(text)
            if not (1 <= rate <= 1000):
                raise ValueError
        except ValueError:
            await show(update, "Send a whole number of cents per Star "
                               "(1–1000).")
            return
        store.set_setting("stars_cents_per_star", str(rate))
        store.clear_state(user_id)
        await show(update, "✅ Stars rate saved.")
        await show_admin_panel(update, lang)
        return

    if state in ("adm_set_topmin", "adm_set_topmax"):
        try:
            cents = parse_usd(text)
            if cents <= 0:
                raise ValueError
        except ValueError:
            await show(update, "Send an amount, e.g. 0.10.")
            return
        key = ("topup_min_usd" if state == "adm_set_topmin"
               else "topup_max_usd")
        store.set_setting(key, usd_amount(cents))
        store.clear_state(user_id)
        await show(update, "✅ Top-up limit saved.")
        await show_admin_panel(update, lang)
        return

    if state == "adm_set_referral":
        try:
            cents = parse_usd(text)
            if cents < 0:
                raise ValueError
        except ValueError:
            await show(update, "Send an amount, e.g. 0.01.")
            return
        store.set_setting("referral_reward_cents", str(cents))
        store.clear_state(user_id)
        await show(update, "✅ Referral reward saved.")
        await show_admin_panel(update, lang)
        return

    if state == "adm_set_tiers":
        try:
            parsed = Store.parse_tiers(text)
        except Exception:
            await show(update, "Invalid JSON tier table. Expected a list of "
                               '{"name","medal","from_cents","discount_pct",'
                               '"priority"} objects.')
            return
        store.set_setting("tiers_json", json.dumps(parsed))
        store.clear_state(user_id)
        await show(update, "✅ Tier table saved.")
        await show_admin_panel(update, lang)
        return

    if state == "adm_set_lowstock":
        try:
            n = int(text)
            if n < 0:
                raise ValueError
        except ValueError:
            await show(update, "Send a whole number ≥ 0.")
            return
        store.set_setting("low_stock_threshold", str(n))
        store.clear_state(user_id)
        await show(update, "✅ Low-stock threshold saved.")
        await show_admin_panel(update, lang)
        return

    if state == "adm_set_force":
        # Save-time linking (owner defect fix 2026-11-28): resolve +
        # verify bot access NOW; an unreachable channel is refused with
        # an admin-facing error and is NOT saved as active.
        if text == "-":
            for key in ("force_channel", "force_channel_id",
                        "force_channel_title", "force_channel_link"):
                store.delete_setting(key)
            store.clear_state(user_id)
            await show(update, "✅ Force channel removed.")
            await show_admin_panel(update, lang)
            return
        resolved = await _resolve_force_channel(context, text)
        if resolved is None:
            await show(
                update,
                f"{pe('warning', '⚠️')} <b>I can't access this "
                f"channel.</b>\n\nAdd the bot as an admin there first, "
                f"then save again. (Nothing was changed.)",
                kb([[btn(t(lang, "btn_back"), "adm:setgroup:channels")]]))
            return
        stored, chat_id, title, link = resolved
        store.set_setting("force_channel", stored)
        store.set_setting("force_channel_id", chat_id)
        store.set_setting("force_channel_title", title)
        store.set_setting("force_channel_link", link)
        store.clear_state(user_id)
        await show(update,
                   f"✅ <b>Force channel linked:</b> "
                   f"{html.escape(title)} (<code>{html.escape(stored)}"
                   f"</code>)")
        await show_admin_panel(update, lang)
        return

    if state in ("adm_set_postch", "adm_set_activity"):
        # Phase 0.6-C: post/activity channels go through the SAME
        # save-time resolver as the force gate, PLUS a post-rights
        # check. A channel the bot cannot post to is REFUSED with the
        # reason — never saved broken (the raw t.me URL defect).
        key = {"adm_set_postch": "post_channel",
               "adm_set_activity": "activity_channel"}[state]
        if text == "-":
            for k in (key, f"{key}_id", f"{key}_title"):
                store.delete_setting(k)
            store.kv_set(f"chan_status:{key}", "")
            store.clear_state(user_id)
            await show(update, "✅ Channel removed.")
            await show_admin_panel(update, lang)
            return
        resolved, reason = await resolve_channel_for_posting(context,
                                                             text)
        if resolved is None:
            why = {"unresolvable": "I can't find that channel.",
                   "bot-not-member": "The bot is not a member/admin "
                                     "of that channel.",
                   "no-post-rights": "The bot is an admin there but "
                                     "without post rights."}.get(
                                         reason, reason or "")
            await show(
                update,
                f"{pe('warning', '⚠️')} <b>Channel not saved.</b>\n\n"
                f"{why} (Nothing was changed.)",
                kb([[btn(t(lang, "btn_back"), "adm:setgroup:channels")]]))
            return
        stored, chat_id, title = resolved
        store.set_setting(key, stored)
        store.set_setting(f"{key}_id", chat_id)
        store.set_setting(f"{key}_title", title)
        store.kv_set(f"chan_status:{key}", "ok")
        store.clear_state(user_id)
        await show(update,
                   f"✅ <b>Channel linked:</b> {html.escape(title)} "
                   f"(<code>{html.escape(stored)}</code>) — post "
                   f"rights verified.")
        await show_admin_panel(update, lang)
        return

    if state in ("adm_set_policy", "adm_set_help", "adm_set_gtemplate",
                 "adm_set_walletnote"):
        keys = {"adm_set_policy": "policy_text",
                "adm_set_help": "help_text",
                "adm_set_gtemplate": "default_delivery_template",
                "adm_set_walletnote": "wallet_note"}
        key = keys[state]
        value = "" if text == "-" else text
        store.set_setting(key, value)
        # Premium-emoji preservation: the text's captured span sidecar
        # is stored alongside (replaced wholesale, never merged).
        store.set_setting(
            f"{key}_emoji",
            emoji_sidecar_dumps(_spans_for_stored(
                _msg_raw_text(update), value, _msg_entities(update)))
            if value else "")
        store.clear_state(user_id)
        await show(update, "✅ Saved.")
        await show_admin_panel(update, lang)
        return

    if state == "adm_set_banner":
        if text == "-":
            store.set_setting(data.get("which") or "welcome_banner", "")
            store.clear_state(user_id)
            await show(update, "✅ Banner removed.")
            await show_admin_panel(update, lang)
        else:
            await show(update, "Send a photo for the banner, or - to remove it.")
        return

    if state == "adm_balance":
        parts = text.split()
        try:
            # Smart input (surface 8): the target may be an id OR an
            # @username; the amount any money form (surface 2).
            target_user = resolve_user_ref(parts[0])
            if target_user is None:
                raise ValueError
            target = target_user["id"]
            cents = parse_usd(parts[1])
            if cents == 0:
                raise ValueError
        except Exception:
            await show(update, "Format: USER_ID AMOUNT (e.g. 123456 +10)"
                       if lang == "en" else "الشكل: رقم المستخدم المبلغ (مثال: 123456 +10)")
            return
        if store.get_balance(target) + cents < 0:
            await show(update, "That would make the balance negative — refused."
                       if lang == "en" else "هذا سيجعل الرصيد سالباً — مرفوض.")
            return
        new_bal = store.adjust_balance(target, cents)
        store.clear_state(user_id)
        await show(update, (f"✅ User {target} balance: {fmt_usd(new_bal)}"
                            if lang == "en" else
                            f"✅ رصيد المستخدم {target}: {fmt_usd(new_bal)}"))
        latest = store.list_ledger(target, 1)
        ledger_id = latest[0]["id"] if latest else target
        if cents > 0:
            await post_feed_topup(context, target, cents, "Admin credit",
                                  f"adj:{ledger_id}")
        await alert_admin_credit(context, user_id, target, cents,
                                 new_bal, ledger_id)
        await show_admin_panel(update, lang)
        return

    if state == "adm_deliver":
        oid = data["oid"]
        ok = store.fulfill_order(oid, text)
        store.clear_state(user_id)
        if ok:
            order = store.get_order(oid)
            await show(update, f"✅ Order #{oid} delivered." if lang == "en"
                       else f"✅ تم تسليم الطلب #{oid}.")
            if order:
                prod = store.get_product(order["product_id"])
                msg_rich = msg_text = None
                if prod:
                    synth = {"id": oid, "quantity": 1,
                             "delivery_texts": [text],
                             "total_cents": order["price_cents"],
                             "created_ts": order["created_ts"]}
                    try:
                        msg_rich, msg_text = render_delivery_parts(
                            prod, synth)
                    except Exception:
                        msg_rich = msg_text = None
                if not msg_text:
                    msg_text = (f"{pe('check', '✅')} Your order #{oid} was delivered:\n"
                                f"<code>{html.escape(text)}</code>")
                    msg_rich = msg_text.replace("\n", "<br>")
                try:
                    await rich.send_rich(context.bot, order["user_id"],
                                         msg_rich, msg_text,
                                         reply_markup=rate_markup(oid))
                except Exception:
                    pass
                if prod:
                    await post_feed_purchase(context, prod, order, 1)
        else:
            await show(update, "Order is no longer pending." if lang == "en"
                       else "الطلب لم يعد قيد الانتظار.")
        await show_admin_panel(update, lang)
        return

    if state == "adm_order_search":
        # Admin order search by public code (Task 9): case-insensitive,
        # partial matches OK — finds the order by its ref_code.
        results = store.search_orders_by_ref(text)
        store.clear_state(user_id)
        if not results:
            await show(update, "No orders match that code."
                       if lang == "en" else "لا طلبات تطابق هذا الكود.",
                       kb([[btn(t(lang, "btn_back"), "adm:orders")]]))
            return
        rows = [[btn(f"🔎 #{order_ref(o)} — {o['pname_en']} — "
                     f"{fmt_usd(o['price_cents'])} — {o['status']}",
                     f"adm:order:{o['id']}")] for o in results]
        rows.append([btn(t(lang, "btn_back"), "adm:orders")])
        await show(update, "🧾 <b>Orders</b>" if lang == "en"
                   else "🧾 <b>الطلبات</b>", kb(rows))
        return

    if state == "adm_user_search":
        # Smart input (surface 8): an exact @username / id resolves
        # directly; anything else falls back to the contains search.
        exact = resolve_user_ref(text)
        results = [exact] if exact else store.search_users(text)
        store.clear_state(user_id)
        if not results:
            await show(update, "No users found." if lang == "en" else "لا نتائج.",
                       kb([[btn(t(lang, "btn_back"), "adm:home")]]))
            return
        rows = []
        for u in results:
            label = f"👤 {u['name'] or '—'} (@{u['username'] or '—'}) · {u['id']}"
            if u["banned"]:
                label += " 🚫"
            rows.append([btn(label, f"adm:user:{u['id']}")])
        rows.append([btn(t(lang, "btn_back"), "adm:home")])
        await show(update, "👥 <b>Users</b>" if lang == "en" else "👥 <b>المستخدمون</b>", kb(rows))
        return

    if state == "adm_admin_add":
        store.clear_state(user_id)
        if not is_owner(user_id):
            return
        row = resolve_user_ref(text)
        if not row:
            await show(update,
                       "User not found — they must have started the bot "
                       "first." if lang == "en" else
                       "المستخدم غير موجود — يجب أن يبدأ البوت أولًا.",
                       kb([[btn(t(lang, "btn_back"), "adm:admins")]]))
            return
        target = row["id"]
        if is_admin(target):
            await show(update,
                       "That user is already an admin." if lang == "en"
                       else "هذا المستخدم مسؤول بالفعل.",
                       kb([[btn(t(lang, "btn_back"), "adm:admins")]]))
            return
        store.add_extra_admin(target, user_id)
        await show(update,
                   f"✅ {_user_line(row)} is now an admin."
                   if lang == "en" else
                   f"✅ أصبح {_user_line(row)} مسؤولًا الآن.",
                   kb([[btn(t(lang, "btn_back"), "adm:admins")]]))
        return

    if state == "adm_ban_id":
        store.clear_state(user_id)
        if not is_admin(user_id):
            return
        row = resolve_user_ref(text)
        if not row:
            await show(update, "User not found." if lang == "en"
                       else "المستخدم غير موجود.",
                       kb([[btn(t(lang, "btn_back"), "adm:users")]]))
            return
        target = row["id"]
        if is_owner(target):
            await show(update, "The owner can't be banned."
                       if lang == "en" else "لا يمكن حظر المالك.",
                       kb([[btn(t(lang, "btn_back"), "adm:users")]]))
            return
        if is_admin(target):
            await show(update,
                       "Admins can't be banned — remove the admin first."
                       if lang == "en" else
                       "لا يمكن حظر مسؤول — أزل الإدارة أولًا.",
                       kb([[btn(t(lang, "btn_back"), "adm:users")]]))
            return
        store.set_banned(target, True)
        await show(update,
                   f"🚫 {_user_line(row)} banned." if lang == "en"
                   else f"🚫 تم حظر {_user_line(row)}.",
                   kb([[btn(t(lang, "btn_back"), f"adm:user:{target}")]]))
        return

    if state == "adm_thread_id":
        if not is_admin(user_id):
            store.clear_state(user_id)
            return
        row = resolve_user_ref(text)
        if not row:
            store.clear_state(user_id)
            await show(update, "User not found." if lang == "en"
                       else "المستخدم غير موجود.",
                       kb([[btn(t(lang, "btn_back"), "adm:users")]]))
            return
        await _thread_compose_prompt(update, lang, row["id"])
        return

    if state == "adm_user_amount":
        target = data["target"]
        try:
            cents = parse_usd(text)
            if cents == 0:
                raise ValueError
        except ValueError:
            await show(update, "Send a signed amount, e.g. +10 or -5."
                       if lang == "en" else "أرسل مبلغاً بإشارة، مثال: +10 أو -5.")
            return
        if store.get_balance(target) + cents < 0:
            await show(update, "That would make the balance negative — refused."
                       if lang == "en" else "هذا سيجعل الرصيد سالباً — مرفوض.")
            return
        store.set_state(user_id, "adm_bal_confirm", {"target": target, "cents": cents})
        verb = "Credit" if cents > 0 else "Debit"
        if lang != "en":
            verb = "إضافة" if cents > 0 else "خصم"
        rows = [[ibtn("Confirm" if lang == "en" else "تأكيد",
                      "adm:bal_confirm", slot="check", style="success"),
                 ibtn(t(lang, "btn_cancel"), "adm:bal_cancel", slot="cross",
                      style="danger")]]
        await show(update,
                   (f"{verb} <b>{fmt_usd(abs(cents))}</b> "
                    f"{'to' if cents > 0 else 'from'} user <code>{target}</code>?\n"
                    f"Balance after: <b>{fmt_usd(store.get_balance(target) + cents)}</b>"
                    if lang == "en" else
                    f"{verb} <b>{fmt_usd(abs(cents))}</b> "
                    f"{'إلى' if cents > 0 else 'من'} المستخدم <code>{target}</code>؟\n"
                    f"الرصيد بعدها: <b>{fmt_usd(store.get_balance(target) + cents)}</b>"),
                   kb(rows))
        return

    if state == "adm_dm":
        target = data["target"]
        store.clear_state(user_id)
        ulang = lang_of(target)
        header = ("📩 <b>Message from the shop admin:</b>\n\n" if ulang == "en"
                  else "📩 <b>رسالة من إدارة المتجر:</b>\n\n")
        try:
            await context.bot.send_message(target, header + text, parse_mode=ParseMode.HTML)
            await show(update, "✅ Message sent." if lang == "en" else "✅ تم إرسال الرسالة.")
        except Exception:
            await show(update, "❌ Could not send (user may have blocked the bot)."
                       if lang == "en" else "❌ تعذّر الإرسال (ربما حظر المستخدم البوت).")
        await show_admin_panel(update, lang)
        return

    if state == "adm_ticket_reply":
        tid = data["tid"]
        store.clear_state(user_id)
        ticket = store.admin_ticket_reply(tid, text)
        if not ticket:
            await show(update, "Ticket is closed." if lang == "en" else "التذكرة مغلقة.")
            await show_admin_panel(update, lang)
            return
        ulang = lang_of(ticket["user_id"])
        try:
            await context.bot.send_message(
                ticket["user_id"],
                t(ulang, "support_reply_admin", tid=tid,
                  text=html.escape(text)),
                parse_mode=ParseMode.HTML)
        except Exception:
            pass
        await show(update, f"✅ Reply sent on ticket #{tid}." if lang == "en"
                   else f"✅ تم إرسال الرد على التذكرة #{tid}.")
        await show_admin_panel(update, lang)
        return

    if state == "adm_bc_content":
        await _bc_capture(update, context)
        return

    if state == "adm_bct_content":
        await _bct_capture(update, context)
        return

    if state == "adm_pay_set":
        coin = data["coin"]
        store.clear_state(user_id)
        if text == "-":
            store.set_pay_addr(coin, "")
            note = f"🙈 {coin} hidden (in-bot override)."
        elif text.lower() == "default":
            store.delete_setting(f"pay_addr_{coin}")
            note = f"↩️ {coin} override cleared — config.env value applies."
        else:
            store.set_pay_addr(coin, text)
            note = f"✅ {coin} address set (in-bot override)."
        if lang != "en":
            note = f"✅ تم حفظ إعداد {coin}."
        await show(update, note)
        await show_admin_panel(update, lang)
        return

    if state == "adm_set_name":
        store.set_setting(data["which"], text)
        store.set_setting(
            f"{data['which']}_emoji",
            emoji_sidecar_dumps(_spans_for_stored(
                _msg_raw_text(update), text, _msg_entities(update))))
        store.clear_state(user_id)
        await show(update, "✅ Shop name saved." if lang == "en" else "✅ تم حفظ اسم المتجر.")
        await show_admin_panel(update, lang)
        return


async def _finish_topup(update, context, proof, photo_id):
    user = update.effective_user
    user_id = user.id
    state, data = store.get_state(user_id)
    if state not in ("topup_proof", "topup_card"):
        return
    if data.get("amount_cents") is None:
        # "Any amount" journey: the amount is only known from the proof
        # step — ask for it now, keeping the proof on file.
        data = dict(data)
        data["proof"] = proof
        data["photo_id"] = photo_id
        store.set_state(user_id, "topup_any_amount", data)
        text = (f"{pe('amount', '💳')} <b>How much did you send (USD)?</b>")
        if not await _edit_topup_card(context, data, text):
            await show(update, text, kb([cancel_row()]))
        return
    await _complete_topup(update, context, data, data["amount_cents"],
                          proof, photo_id)


async def _complete_topup(update, context, data, amount_cents, proof,
                          photo_id):
    user = update.effective_user
    user_id = user.id
    lang = lang_of(user_id)
    topup_id = store.create_topup(user_id, data["coin"], amount_cents,
                                  proof if not photo_id else f"photo:{photo_id}")
    store.clear_state(user_id)
    if data.get("card_msg"):
        # Remember the journey card so the decision can close it in place.
        store.set_setting(f"topup_card:{topup_id}",
                          f"{data.get('chat_id')}:{data['card_msg']}")
    top = store.get_topup(topup_id)
    symbol, network = coin_info(data["coin"])
    received = (f"{pe('orders', '🧾')} <b>Proof received</b>\n\n"
                f"{symbol} {network} · {fmt_usd(amount_cents)} "
                f"— pending review. We'll message you when it's decided.")
    if not await _edit_topup_card(context, data, received):
        await show(update, t(lang, "topup_received"), kb([back_home_row(lang)]))
    await notify_admins_topup(context, user, top, proof_photo_id=photo_id)


async def photo_router(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user = update.effective_user
    user_id = user.id
    store.ensure_user(user_id, user.full_name or "", user.username or "")
    lang = lang_of(user_id)
    state, data = store.get_state(user_id)
    photo_id = update.message.photo[-1].file_id
    caption = (update.message.caption or "").strip()

    if state in ("topup_proof", "topup_card"):
        await _finish_topup(update, context, proof=caption or "photo proof",
                            photo_id=photo_id)
        return

    if state == "support_msg":
        await handle_support_message(update, context, caption, photo_id=photo_id)
        return

    if state in ("adm_thread_send", "usr_thread_reply"):
        await _thread_capture(update, context)
        return

    if state == "adm_deliver2":
        await _mdeliver_capture(update, context)
        return

    if not is_admin(user_id):
        return

    if state == "adm_bc_content":
        await _bc_capture(update, context)
        return

    if state == "adm_bct_content":
        await _bct_capture(update, context)
        return

    if state == "adm_ticket_reply":
        tid = data["tid"]
        store.clear_state(user_id)
        ticket = store.admin_ticket_reply(tid, caption, photo_id)
        if not ticket:
            await show(update, "Ticket is closed." if lang == "en" else "التذكرة مغلقة.")
            await show_admin_panel(update, lang)
            return
        try:
            await context.bot.send_photo(
                ticket["user_id"], photo_id,
                caption=(f"🆘 Support reply (ticket #{tid})" if caption == "" else
                         f"🆘 Support reply (ticket #{tid}):\n{caption}"))
        except Exception:
            pass
        await show(update, f"✅ Reply sent on ticket #{tid}." if lang == "en"
                   else f"✅ تم إرسال الرد على التذكرة #{tid}.")
        await show_admin_panel(update, lang)
        return

    if state == "adm_prod_photo":
        store.update_product(data["pid"], photo_file_id=photo_id)
        store.clear_state(user_id)
        await show(update, "✅ Product photo set.")
        await show_admin_panel(update, lang)
        return

    if state == "adm_set_banner":
        store.set_setting(data.get("which") or "welcome_banner", photo_id)
        store.clear_state(user_id)
        await show(update, "✅ Banner set.")
        await show_admin_panel(update, lang)
        return

    if state == "adm_files":
        added = store.add_stock_files(
            data["pid"], [{"file_id": photo_id, "file_name": "photo.jpg"}],
            plan_id=data.get("plan_id"))
        data["count"] = int(data.get("count") or 0) + added
        store.set_state(user_id, "adm_files", data)
        rows = [[btn("✅ Done", "adm:files_done")]]
        await show(update,
                   f"📄 File added ({data['count']} this session). "
                   f"Stock now: {store.pool_stock(store.get_product(data['pid']))}. "
                   f"Send more or tap Done.", kb(rows))
        return

    if state == "adm_shared_file":
        store.update_product(data["pid"], shared_file_id=photo_id,
                             shared_file_name="photo.jpg")
        store.clear_state(user_id)
        await show(update, "✅ Shared file set.")
        await show_admin_panel(update, lang)
        return


async def _file_message(update, context, file_id, file_name):
    """Document/video routing: .txt stock uploads for the scanner, and
    file stock (file_unique loader / file_shared setter)."""
    user = update.effective_user
    user_id = user.id
    store.ensure_user(user_id, user.full_name or "", user.username or "")
    lang = lang_of(user_id)
    state, data = store.get_state(user_id)

    if state == "adm_bc_content" and is_admin(user_id):
        await _bc_capture(update, context)
        return

    if state == "adm_bct_content" and is_admin(user_id):
        await _bct_capture(update, context)
        return

    if state in ("adm_thread_send", "usr_thread_reply"):
        await _thread_capture(update, context)
        return

    if state == "adm_deliver2":
        await _mdeliver_capture(update, context)
        return

    if state == "adm_codes" and update.message.document:
        doc = update.message.document
        name = (doc.file_name or "").lower()
        mime = doc.mime_type or ""
        if name.endswith(".txt") or mime.startswith("text"):
            try:
                tg_file = await context.bot.get_file(file_id)
                raw = await tg_file.download_as_bytearray()
                await _start_stock_scan(
                    update, context,
                    bytes(raw).decode("utf-8", errors="replace"), data)
            except Exception:
                await show(update, "❌ Could not read that file — paste the "
                                   "items as text instead.")
            return

    if not is_admin(user_id):
        return

    if state == "adm_files":
        added = store.add_stock_files(
            data["pid"], [{"file_id": file_id, "file_name": file_name}],
            plan_id=data.get("plan_id"))
        data["count"] = int(data.get("count") or 0) + added
        store.set_state(user_id, "adm_files", data)
        rows = [[btn("✅ Done", "adm:files_done")]]
        await show(update,
                   f"📄 File added ({data['count']} this session). "
                   f"Stock now: {store.pool_stock(store.get_product(data['pid']))}. "
                   f"Send more or tap Done.", kb(rows))
        return

    if state == "adm_shared_file":
        store.update_product(data["pid"], shared_file_id=file_id,
                             shared_file_name=file_name)
        store.clear_state(user_id)
        await show(update, "✅ Shared file set.")
        await show_admin_panel(update, lang)
        return


async def _handle_acct_document(update, context, doc, state, data):
    """Admin document in an account-add state: a tdata archive
    (acct_add_tdata) or a .txt of email:password lines (bulk
    Render/iLovePDF). Files over the 20 MB Telegram limit are
    refused with the link instruction, never silently dropped."""
    user_id = update.effective_user.id
    file_name = doc.file_name or "file"
    if state in ("acct_bulk_render", "acct_bulk_ilovepdf"):
        if not file_name.lower().endswith((".txt", ".csv")):
            await show(update, "Send a .txt file with one "
                               "email:password per line.")
            return
        tg_file = await doc.get_file()
        path = (tg_accounts_mod.BULK_WORK_DIR
                / f"bulk-{user_id}-{int(time.time())}.txt")
        path.parent.mkdir(parents=True, exist_ok=True)
        await tg_file.download_to_drive(str(path))
        text = path.read_text(encoding="utf-8", errors="replace")
        try:
            path.unlink()
        except OSError:
            pass
        handler = (render_mod.handle_render_bulk_add
                   if state == "acct_bulk_render"
                   else ilovepdf_mod.handle_ilovepdf_bulk_add)
        result = await handler(context.bot, store, user_id, text)
        if result.get("status") == "invalid":
            await show(update, result["message"])
            return
        store.clear_state(user_id)
        return
    # acct_add_tdata: archive upload (ZIP/RAR/7z/tar by magic bytes).
    bridge = get_acct_bridge()
    if bridge is None:
        store.clear_state(user_id)
        await show(update, "⚠️ The account service is unavailable "
                           "right now.")
        return
    size_check = bridge.check_direct_upload_size(doc.file_size or 0)
    if not size_check.get("ok"):
        await show(update, size_check.get(
            "message",
            "File too large — send a download link with /addlink "
            "instead."))
        return
    platform = (data or {}).get("platform") or "telegram"
    tg_file = await doc.get_file()
    dest = (tg_accounts_mod.BULK_WORK_DIR
            / f"upload-{user_id}-{int(time.time())}-{file_name}")
    dest.parent.mkdir(parents=True, exist_ok=True)
    await tg_file.download_to_drive(str(dest))
    await show(update, "📦 Got it — checking every tdata in the "
                       "archive now. I will report when done.")
    started = time.time()
    try:
        result = await bridge.bulk_add_from_archive(str(dest), platform)
    finally:
        try:
            dest.unlink()
        except OSError:
            pass
    store.clear_state(user_id)
    if not result.get("ok"):
        await show(update, f"❌ Could not read the archive "
                           f"({result.get('reason') or 'unknown'}).")
        return
    await _send_bulk_report(context.bot, user_id, result,
                            {"file": file_name,
                             "size_bytes": doc.file_size},
                            time.time() - started, bridge)
    await _fire_restock_alerts(context.bot, bridge)


async def document_router(update: Update, context: ContextTypes.DEFAULT_TYPE):
    doc = update.message.document
    if not doc:
        return
    # Audit L5: a proof sent as a DOCUMENT in the top-up proof /
    # support states is accepted exactly like a photo — it used to
    # fall into the admin stock-file path and vanish for users.
    user_id = update.effective_user.id
    state, _data = store.get_state(user_id)
    caption = (update.message.caption or "").strip()
    if state in ("topup_proof", "topup_card"):
        await _finish_topup(update, context,
                            proof=caption or "document proof",
                            photo_id=doc.file_id)
        return
    if state == "support_msg":
        await handle_support_message(update, context, caption,
                                     photo_id=doc.file_id)
        return
    if state in ("acct_add_tdata", "acct_bulk_render",
                 "acct_bulk_ilovepdf"):
        if not is_admin(user_id):
            store.clear_state(user_id)
            return
        await _handle_acct_document(update, context, doc, state, _data)
        return
    await _file_message(update, context, doc.file_id,
                        doc.file_name or "file")


async def video_router(update: Update, context: ContextTypes.DEFAULT_TYPE):
    vid = update.message.video
    if vid:
        await _file_message(update, context, vid.file_id,
                            getattr(vid, "file_name", None) or "video.mp4")


async def media_router(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Animation / sticker / voice / audio / video-note messages. The one
    state that consumes them is the broadcast composer (adm_bc_content) —
    the owner's 'whatever I send must work' rule; anything else is
    ignored (no handler existed for these types before)."""
    if not update.message or not update.effective_user:
        return
    user_id = update.effective_user.id
    state, _data = store.get_state(user_id)
    if state in ("adm_thread_send", "usr_thread_reply"):
        await _thread_capture(update, context)
        return
    if state == "adm_deliver2":
        await _mdeliver_capture(update, context)
        return
    if state == "adm_bc_content" and is_admin(user_id):
        await _bc_capture(update, context)
    if state == "adm_bct_content" and is_admin(user_id):
        await _bct_capture(update, context)


# --------------------------------------------------------------------------
# main
# --------------------------------------------------------------------------
_BACKGROUND_TASKS = set()


def _spawn(coro):
    """Fire-and-forget a coroutine as a background task (section I):
    long work (the broadcast fanout) must not sit on the handler
    path now that updates process concurrently — the tap returns at
    once and the work proceeds on its own task. The task set holds
    a strong reference (a bare create_task can be GC'd mid-flight)
    and failures are logged, never swallowed silently."""
    task = asyncio.ensure_future(coro)
    _BACKGROUND_TASKS.add(task)

    def _done(t):
        _BACKGROUND_TASKS.discard(t)
        if not t.cancelled() and t.exception() is not None:
            log.warning("background task failed: %s", t.exception(),
                        exc_info=t.exception())

    task.add_done_callback(_done)
    return task


class _PacingRateLimiter(BaseRateLimiter):
    """Self-contained PTB rate limiter (section I). PTB's own
    AIORateLimiter cannot be used here: it raises RuntimeError at
    construction unless PTB was installed with the [rate-limiter]
    extra (aiolimiter), which this environment does not have —
    verified first-hand. This limiter provides the two behaviours
    the shop actually needs: (1) global pacing at ~25 requests/s so
    broadcast fanouts stop tripping Telegram's flood limits, and
    (2) RetryAfter honouring with bounded retries (max_retries=3 —
    NOT 0: with 0 retries a single flood response fails the call,
    the exact trap the scale research flagged)."""

    def __init__(self, overall_per_sec=25.0, max_retries=3):
        self._interval = 1.0 / float(overall_per_sec)
        self._max_retries = int(max_retries)
        self._lock = None
        self._next_ok = 0.0

    async def initialize(self) -> None:
        self._lock = asyncio.Lock()

    async def shutdown(self) -> None:
        pass

    async def _pace(self):
        if self._lock is None:
            self._lock = asyncio.Lock()
        async with self._lock:
            now = time.monotonic()
            start = max(now, self._next_ok)
            self._next_ok = start + self._interval
        delay = start - now
        if delay > 0:
            await asyncio.sleep(delay)

    async def process_request(self, callback, args, kwargs, endpoint,
                              data, rate_limit_args):
        retries = 0
        while True:
            await self._pace()
            try:
                return await callback(*args, **kwargs)
            except RetryAfter as exc:
                retries += 1
                if retries > self._max_retries:
                    raise
                await asyncio.sleep(float(exc.retry_after) + 0.1)


def _build_app():
    """Assemble the Application (section I): concurrent updates ON
    (the one-update-at-a-time default was the audit's top ceiling —
    a 45 s watcher pass or a broadcast fanout froze every other
    tap) behind the pacing rate limiter. Extracted from main() so
    the wiring is testable without run_polling."""
    builder = (Application.builder().token(config.BOT_TOKEN)
               .concurrent_updates(True)
               .rate_limiter(_PacingRateLimiter())
               .post_init(_post_init)
               .post_shutdown(_post_shutdown))
    if config.BOT_PROXY:
        builder = (builder.proxy(config.BOT_PROXY)
                   .get_updates_proxy(config.BOT_PROXY))
    return builder.build()


async def _post_init(app):
    global BOT_USERNAME
    try:
        me = await app.bot.get_me()
        if me and me.username:
            BOT_USERNAME = me.username
    except Exception:
        pass
    try:
        await migrate_channel_settings(app.bot)
    except Exception:
        log.warning("channel settings migration failed", exc_info=True)
    if app.job_queue is not None:
        app.job_queue.run_repeating(referral_sweeper, interval=600, first=60)
        app.job_queue.run_repeating(topup_watcher, interval=45, first=30)
        app.job_queue.run_repeating(gate_reconcile, interval=900,
                                    first=120)
        app.job_queue.run_repeating(
            _drain_feed_outbox,
            interval=config.OUTBOX_DRAIN_INTERVAL_S, first=20)
        app.job_queue.run_repeating(flash_sale_sweeper, interval=60,
                                    first=45)
        app.job_queue.run_repeating(broadcast_scheduler, interval=30,
                                    first=25)
        app.job_queue.run_repeating(topup_reminder_sweeper,
                                    interval=300, first=90)

    # Integrated account selling (step D): catalogue + watchers.
    # The catalogue (Telegram / WhatsApp / Render / iLovePDF shelf
    # products) is created idempotently; Muse stays unlisted (stub).
    global _CRYPTO_WATCHER, _CRYPTO_WATCHER_TASK
    global _RENDER_WATCHER, _ILOVEPDF_WATCHER
    try:
        wiring.ensure_account_catalog(store)
    except Exception:
        log.warning("account catalogue ensure failed", exc_info=True)

    async def _crypto_on_paid(order, payment):
        await wiring.payment_on_paid(app.bot, store, order, payment)

    async def _crypto_on_expired(order):
        await wiring.payment_on_expired(app.bot, order)

    try:
        _CRYPTO_WATCHER, _CRYPTO_WATCHER_TASK = (
            crypto_payments.start_payment_watcher(
                store, on_paid=_crypto_on_paid,
                on_expired=_crypto_on_expired, poll_interval=90))
        log.info("crypto PaymentWatcher started (LTC/USDT-BEP20/ETH/SOL)")
    except Exception:
        log.warning("payment watcher failed to start", exc_info=True)
    try:
        _started = wiring.start_account_watchers(app.bot, store)
        _RENDER_WATCHER = _started["render"]
        _ILOVEPDF_WATCHER = _started["ilovepdf"]
        log.info("Render/iLovePDF verification watchers started "
                 "(60s poll / 900s window)")
    except Exception:
        log.warning("account verification watchers failed to start",
                    exc_info=True)

    # Automatic OTP (in-app listener): captured login codes are
    # routed to the rightful buyer/admin with no button tap. The
    # supervisor proves the listener is alive (handler + real
    # round-trip) and restarts a stuck watch. Listen-only watches
    # start for every live account (admin-owned); order watches
    # start on delivery (proactive code request). Never blocks or
    # breaks startup.
    try:
        _bridge = get_acct_bridge()
        if _bridge is not None:
            _bridge.set_otp_callbacks(
                deliver=lambda oid, ph, code, ch, reminder=False: (
                    _auto_otp_deliver(app.bot, oid, ph, code, ch,
                                      reminder=reminder)),
                admin_notify=lambda ev: _auto_otp_admin_notify(
                    app.bot, ev))
            _bridge.start_otp_supervisor()
            asyncio.create_task(_restore_auto_otp_bg(_bridge))
            asyncio.create_task(_start_auto_otp_for_live_bg(
                _bridge, _first_admin_id()))
            log.info("auto-OTP watcher started (supervisor + live "
                     "accounts)")
    except Exception:
        log.warning("auto-OTP startup failed", exc_info=True)


async def _post_shutdown(app):
    """Clean shutdown (the mr_ysl promise): disconnect every live
    Telethon client BEFORE the process exits, so a restart never
    SIGKILLs a session file mid-write and corrupts it. PTB runs
    this in run_polling's finally block on SIGTERM / SIGINT — the
    process then exits on its own, no SIGKILL needed. (That is why
    restarts must be given time to finish instead of SIGKILLing
    after ~10 s: the SIGKILL is what corrupts the session.)

    Order matters: the OTP watcher first (its Telethon clients hold
    the session files), then the polling watchers. Every step is
    bounded by a timeout — a hung disconnect can delay exit by at
    most the timeout, never block it forever. Never raises."""
    log.info("shutdown: disconnecting Telethon sessions…")
    try:
        bridge = get_acct_bridge()
    except Exception:
        bridge = None
    if bridge is not None:
        try:
            await asyncio.wait_for(bridge.stop_otp_watcher(),
                                   timeout=_SHUTDOWN_WATCHER_TIMEOUT)
            log.info("shutdown: auto-OTP watcher stopped "
                     "(sessions disconnected cleanly)")
        except asyncio.TimeoutError:
            log.warning("shutdown: OTP watcher stop timed out after "
                        f"{_SHUTDOWN_WATCHER_TIMEOUT:.0f}s — exiting anyway")
        except BaseException:
            log.warning("shutdown: OTP watcher stop failed",
                        exc_info=True)
    await _shutdown_cancel_task("crypto watcher", _CRYPTO_WATCHER_TASK,
                                stopper=_CRYPTO_WATCHER)
    for name, pair in (("render watcher", _RENDER_WATCHER),
                       ("ilovepdf watcher", _ILOVEPDF_WATCHER)):
        task = pair[1] if isinstance(pair, tuple) and len(pair) > 1 else None
        await _shutdown_cancel_task(name, task)
    log.info("shutdown: clean disconnect complete")


async def _shutdown_cancel_task(name, task, stopper=None):
    """Cancel one background task during shutdown, bounded by a
    timeout. `stopper` (a watcher object with .stop()/.aclose())
    is asked to stop first so its loop exits on its own. Never
    raises."""
    if stopper is not None:
        try:
            stop = getattr(stopper, "stop", None)
            if callable(stop):
                stop()
        except BaseException:
            pass
    if task is None:
        if stopper is not None:
            try:
                aclose = getattr(stopper, "aclose", None)
                if callable(aclose):
                    await asyncio.wait_for(
                        aclose(), timeout=_SHUTDOWN_TASK_TIMEOUT)
            except BaseException:
                pass
        return
    try:
        task.cancel()
        await asyncio.wait_for(asyncio.shield(task),
                               timeout=_SHUTDOWN_TASK_TIMEOUT)
    except (asyncio.TimeoutError, asyncio.CancelledError):
        pass
    except BaseException:
        pass
    finally:
        if stopper is not None:
            try:
                aclose = getattr(stopper, "aclose", None)
                if callable(aclose):
                    await asyncio.wait_for(
                        aclose(), timeout=_SHUTDOWN_TASK_TIMEOUT)
            except BaseException:
                pass
    log.info("shutdown: %s stopped", name)


async def _global_error_handler(update, context):
    """Audit L2: a handler exception must never leave a tap unanswered
    in silence — log it, and answer the callback honestly."""
    log.error("handler error: %s", context.error, exc_info=context.error)
    try:
        if update is not None and update.callback_query is not None:
            await update.callback_query.answer(
                "⚠️ Something went wrong — please try again.",
                show_alert=True)
    except Exception:
        pass


def main():
    if not config.BOT_TOKEN:
        raise SystemExit("BOT_TOKEN is empty in config.env — set it before running.")
    app = _build_app()
    app.add_error_handler(_global_error_handler)

    # Maintenance guard first (dispatcher level).
    app.add_handler(TypeHandler(Update, maint_guard), group=-1)
    # Gate-dirty enforcement (leave watcher) rides the same level.
    app.add_handler(TypeHandler(Update, gate_guard), group=-1)
    app.add_handler(CallbackQueryHandler(maint_bypass_cb, pattern=r"^maint_bypass$"))

    app.add_handler(CommandHandler("start", start_cmd))
    app.add_handler(CommandHandler("shop", shop_cmd))
    app.add_handler(CommandHandler("admin", admin_cmd))
    app.add_handler(CommandHandler("src", src_cmd))
    # Account selling (integration step D).
    app.add_handler(CommandHandler("setrenderprice", setrenderprice_cmd))
    app.add_handler(CommandHandler("setilovepdfprice",
                                   setilovepdfprice_cmd))
    app.add_handler(CommandHandler("set2fa", set2fa_cmd))
    app.add_handler(CommandHandler("otpaudit", otpaudit_cmd))
    app.add_handler(CommandHandler("recheck_render", recheck_render_cmd))
    app.add_handler(CommandHandler("recheckall_render",
                                   recheckall_render_cmd))
    app.add_handler(CommandHandler("recheck_ilovepdf",
                                   recheck_ilovepdf_cmd))
    app.add_handler(CommandHandler("addlink", addlink_cmd))
    app.add_handler(CommandHandler("maintenance", maintenance_cmd))

    app.add_handler(CallbackQueryHandler(nav_cb, pattern=r"^nav:"))
    app.add_handler(CallbackQueryHandler(hist_cb, pattern=r"^hist:"))
    app.add_handler(CallbackQueryHandler(cat_cb, pattern=r"^cat:"))
    app.add_handler(CallbackQueryHandler(prod_cb, pattern=r"^prod:"))
    app.add_handler(CallbackQueryHandler(refresh_cb, pattern=r"^refresh:"))
    app.add_handler(CallbackQueryHandler(watch_cb, pattern=r"^watch:"))
    app.add_handler(CallbackQueryHandler(qty_cb, pattern=r"^qty:"))
    app.add_handler(CallbackQueryHandler(qtyc_cb, pattern=r"^qtyc:"))
    app.add_handler(CallbackQueryHandler(plan_cb, pattern=r"^plan:"))
    app.add_handler(CallbackQueryHandler(planrefresh_cb,
                                         pattern=r"^planrefresh:"))
    app.add_handler(CallbackQueryHandler(pqty_cb, pattern=r"^pqty:"))
    app.add_handler(CallbackQueryHandler(pqtyc_cb, pattern=r"^pqtyc:"))
    app.add_handler(CallbackQueryHandler(buyes_cb, pattern=r"^buyes:"))
    app.add_handler(CallbackQueryHandler(buyin_cb, pattern=r"^buyin:"))
    app.add_handler(CallbackQueryHandler(force_recheck_cb, pattern=r"^force:"))
    app.add_handler(CallbackQueryHandler(topup_coin_cb, pattern=r"^topup_coin:"))
    app.add_handler(CallbackQueryHandler(topup_binance_cb, pattern=r"^topup_binance$"))
    app.add_handler(CallbackQueryHandler(binance_card_cb, pattern=r"^bn_(amount|cancel):"))
    app.add_handler(CallbackQueryHandler(topup_any_cb, pattern=r"^topup_any:"))
    app.add_handler(CallbackQueryHandler(paid_cb, pattern=r"^paid:"))
    app.add_handler(CallbackQueryHandler(topup_decision_cb, pattern=r"^tup_(ok|no2|no):"))
    app.add_handler(CallbackQueryHandler(topup_check_cb, pattern=r"^tup_check:"))
    app.add_handler(CallbackQueryHandler(tu_open_cb, pattern=r"^tu_open:"))
    app.add_handler(CallbackQueryHandler(topup_review_cb, pattern=r"^tuprev_(ok|no):"))
    # Account shop + admin accounts + crypto "check now".
    # (acctadm: registered first: ^acct: would also match it.)
    app.add_handler(CallbackQueryHandler(acctadm_cb,
                                         pattern=r"^acctadm:"))
    app.add_handler(CallbackQueryHandler(
        acct_cb, pattern=r"^acct:(countries|country|buy|getotp|restock_ask):"))
    app.add_handler(CallbackQueryHandler(crypto_check_cb,
                                         pattern=r"^cryptocheck:"))
    app.add_handler(CallbackQueryHandler(sup_cb, pattern=r"^sup_"))
    app.add_handler(CallbackQueryHandler(stars_buy_cb,
                                         pattern=r"^stars_buy:"))
    app.add_handler(CallbackQueryHandler(stars_custom_cb,
                                         pattern=r"^stars_custom$"))
    app.add_handler(CallbackQueryHandler(giftgo_cb, pattern=r"^giftgo:"))
    app.add_handler(CallbackQueryHandler(coupon_cb,
                                         pattern=r"^coupon"))
    app.add_handler(CallbackQueryHandler(rate_cb, pattern=r"^rate"))
    app.add_handler(CallbackQueryHandler(ordp_cb, pattern=r"^ordp:"))
    app.add_handler(CallbackQueryHandler(ordall_cb, pattern=r"^ordall:"))
    app.add_handler(CallbackQueryHandler(ordv_cb, pattern=r"^ordv:"))
    app.add_handler(CallbackQueryHandler(orddl_cb, pattern=r"^orddl:"))
    app.add_handler(PreCheckoutQueryHandler(stars_precheckout))
    app.add_handler(MessageHandler(filters.SUCCESSFUL_PAYMENT,
                                   stars_successful))
    app.add_handler(CallbackQueryHandler(adm2_cb, pattern=ADM2_PATTERN))
    app.add_handler(CallbackQueryHandler(adm_cb, pattern=r"^adm:"))
    app.add_handler(CallbackQueryHandler(thr_cb, pattern=r"^thr:"))
    app.add_handler(ChatMemberHandler(on_chat_member))

    app.add_handler(MessageHandler(filters.PHOTO, photo_router))
    app.add_handler(MessageHandler(filters.Document.ALL, document_router))
    app.add_handler(MessageHandler(filters.VIDEO, video_router))
    app.add_handler(MessageHandler(filters.ANIMATION, media_router))
    app.add_handler(MessageHandler(filters.Sticker.ALL, media_router))
    app.add_handler(MessageHandler(filters.VOICE, media_router))
    app.add_handler(MessageHandler(filters.AUDIO, media_router))
    app.add_handler(MessageHandler(filters.VIDEO_NOTE, media_router))
    app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND, text_router))

    log.info("Nexa Style Shop starting (admins: %d, pay coins: %s)",
             len(config.ADMIN_IDS), ",".join(sorted(pay_addresses())) or "none")
    # drop_pending_updates (section I): updates queued while the bot
    # was down are stale taps (yesterday's Buy buttons) — replaying
    # them on boot caused duplicate actions; they are dropped.
    app.run_polling(allowed_updates=Update.ALL_TYPES,
                    drop_pending_updates=True)


if __name__ == "__main__":
    main()
