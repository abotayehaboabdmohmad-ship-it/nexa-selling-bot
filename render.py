"""Render accounts for sale — stock, verification, and transfer.

A Render account is sold like a Telegram account, but the delivery
is a TRANSFER: after the buyer pays (crypto, via payments.py) and
sends their email, the bot logs into render.com with the account's
stored credentials (browser automation) and changes the account
email to the buyer's email. Render sends a verification email to
the buyer; the BUYER PASTES THE CONFIRMATION LINK back into the
bot chat — they do NOT click it. The BOT opens the link in an
authenticated session (logged in with the stored credentials) and
confirms it, then LOGS IN and reads the account's LIVE current
email to verify the change really took effect. Only then is the
transfer complete and the buyer shown the password + the full
verification record.

A confirmation link opened while NOT logged in just redirects to
the Render login page and does NOT complete the change — that is
why the buyer must paste it, never click it.

EMAIL ALREADY A RENDER ACCOUNT: if the buyer's email already
belongs to another Render account, Render rejects the change
("This email is associated with a different Render account.") and
it can NEVER complete. The transfer detects this (requests path
and browser path), does NOT retry it, does NOT fall back to the
browser for it, and the buyer is told (in Arabic) to send a
DIFFERENT email.

GENERAL FAILURE FALLBACK (the user's rule: never leave a paid
buyer with nothing): if the transfer fails for ANY reason — the
buyer never sends the link, the link is invalid/expired, the
email is already a Render account and no other email comes, a
Render error — the bot sends the buyer the ORIGINAL working
credentials (old email + password) so they can log in right away,
records the failure + fallback in render_transfers, and notifies
the admin with the exact reason. The 15-minute watcher is the
same fallback on a timer: a transfer still waiting for its link
after 15 minutes gets the old credentials too.

Render has no public API for changing an account email, so the
transfer (and the pre-sale verification) runs in a real browser
(Playwright). The browser is launched lazily, only when a verify
or transfer runs. If no browser is available the step fails with a
clear "browser_unavailable" reason — the account is never listed
unchecked and the buyer is never told a transfer happened.

The TRANSFER itself tries the dashboard's GraphQL API first
(transfer_render_account_requests: signIn -> canChangeEmail ->
email-change mutation over plain HTTPS, through the proxy) and
only falls back to the browser when the requests path fails after
3 attempts (the user's retry policy: "if it fails, retry twice,
and if it fails, use the browser"). The VERIFICATION is requests
first too (verify_render_account_requests: signIn -> whoami, which
reads the real identity/tier/workspace/2FA state — probed live
2026-12-06) and the browser is only a last-resort fallback for
the fields GraphQL does not expose (plan name, credits, services,
billing). The 15-minute watcher still uses the browser. See
CHANGE_EMAIL_MUTATION for the one unconfirmed part of the
requests path (the mutation's field name).

If requests verification fails AND no browser is available, the
result is "verification_unavailable" — the ENVIRONMENT failed,
not the login — and the account must NOT be rejected as bad
credentials (that was the #36 bug: the account was rejected for a
missing browser). In this VM the browser cannot reach the
internet at all (sandboxed Chromium: direct disconnected, proxy
connection failed), so requests is the only working path here.

DEPLOYMENT NOTE: the machine the bot runs on needs a Chromium the
bot can launch: `python -m playwright install chromium` (or set
RENDER_CHROME_PATH to a Chrome/Chromium binary). The sandbox VM
where this was built has no downloadable browser (the Playwright
and Google CDNs are blocked by the egress proxy, the apt chromium
is a snap stub, and the bundled meta-chromium is policy-locked), so
the live verify/transfer could not be run here — the code is
complete and tested against a fake driver, and the first live run
will confirm the dashboard selectors.

The account's password is stored (render_accounts.password) ONLY
so the transfer can log in. It is never logged, never echoed in any
message, and never sent anywhere except the Render login form.

NEXA PORT (2026-12-06): adapted to the Nexa Style Shop base —
config comes from nexa `config.py` (RENDER_CAPTURE_DIR, OWNER_ID /
ADMIN_IDS); the admin add / bulk-add / buyer transfer-link flows
live here as importable helpers (handle_render_add,
verify_render_and_report, run_render_bulk, start_render_transfer,
handle_render_buyer_email, handle_render_buyer_link,
deliver_render_fallback) for the wiring step to call from the bot
handlers. DB access is duck-typed (see DB CONTRACT in the flow
section); the DDL lives in accounts_schema.sql.

NO PLAN PROMPT (hard rule, user's words): after the admin sends
email:password the bot confirms receipt and starts background
verification IMMEDIATELY. The bot reads the REAL plan itself
during verification. NEVER ask the admin which plan the account
is on, never offer a choice of plans — no plan step anywhere.

CAPTURE FIX (Render #36, 2026-12-06): the requests verification
used to put the workspace id (a "tea-…" OWNER id) into org_id and
left owner_id empty, dropped whoami.expiresAt (token expiry), and
never asked GraphQL for the org or the services — so the capture
showed "—" for almost everything. Fixed: owner_id =
workspaces[0].id (the tea-… id), org_id comes from the
`organizations { id name }` query (validated live against
api.render.com/graphql: 401 = field exists, 422 = it does not),
token_expiry = whoami.expiresAt, services from
`servicesForOwner(ownerId:) { id name type state … }` (state is the
live/suspended signal), and the unbilled invoice's status from
`unbilledInvoiceForOwner(ownerId:) { status }`. Plan name, payment
method (card brand + last 4), billing country, balance, bandwidth /
runtime usage, domain counts, HIPAA and credits are NOT exposed by
any GraphQL field the endpoint validates — they are still filled
by the browser fallback (dashboard pages) when a browser exists;
on the requests path they stay "—" by design, never guessed.
"""
import asyncio
import json
import logging
import os
import re
import time

log = logging.getLogger("render")

RENDER_LOGIN_URL = "https://dashboard.render.com/login"
RENDER_ACCOUNT_URL = "https://dashboard.render.com/account"
RENDER_BILLING_URL = "https://dashboard.render.com/billing"
RENDER_DASHBOARD_URL = "https://dashboard.render.com/"


def _order_buyer_id(order):
    """The buyer (Telegram user id) for an order dict. The nexa
    store's orders table uses `user_id`; the old selling-bot schema
    (which this module was ported from) used `buyer_id`. Using
    order["buyer_id"] directly raised KeyError and killed the whole
    Render transfer at the ack (2026-12-06, order #1 stuck at
    pending). Accept either key."""
    if not order:
        return None
    return order.get("buyer_id") or order.get("user_id")


def _nexa_config():
    """The nexa `config` module, or None when this file is used
    standalone (tests import render.py without the bot's config).
    Never raises."""
    try:
        import config as nexa_config
        return nexa_config
    except Exception:
        return None


def render_capture_base_dir() -> str:
    """The base dir for Render verification captures: nexa
    config.RENDER_CAPTURE_DIR, else $RENDER_CAPTURE_DIR, else
    <this dir>/render_captures."""
    cfg = _nexa_config()
    if cfg is not None and getattr(cfg, "RENDER_CAPTURE_DIR", None):
        return str(cfg.RENDER_CAPTURE_DIR)
    env = (os.environ.get("RENDER_CAPTURE_DIR") or "").strip()
    if env:
        return env
    return os.path.join(os.path.dirname(os.path.abspath(__file__)),
                        "render_captures")


def render_capture_dir(account_id) -> str:
    """The per-account capture dir (one subdir per account id)."""
    return os.path.join(render_capture_base_dir(), str(account_id))


def render_capture_paths(account_id) -> tuple:
    """(dashboard screenshot path, all-fields details image path)
    for an account id."""
    cap_dir = render_capture_dir(account_id)
    return (os.path.join(cap_dir, "capture.png"),
            os.path.join(cap_dir, "details.png"))


def _nexa_admin_id():
    """The admin to notify (nexa config.OWNER_ID, else the lowest
    ADMIN_IDS entry, else None). Never raises."""
    cfg = _nexa_config()
    if cfg is None:
        return None
    try:
        owner = getattr(cfg, "OWNER_ID", None)
        if owner:
            return int(owner)
    except Exception:
        pass
    try:
        ids = getattr(cfg, "ADMIN_IDS", None) or set()
        if ids:
            return int(min(ids))
    except Exception:
        pass
    return None

# Failure keywords seen on the Render login / account pages. Checked
# against the page text after each step (case-insensitive).
_FAILURE_KEYWORDS = {
    "wrong_password": ("incorrect password", "invalid email or password",
                       "wrong password", "password is incorrect",
                       "credentials are invalid"),
    "two_factor": ("two-factor", "two factor", "2fa", "verification code",
                   "authenticator"),
    "captcha": ("captcha", "verify you are human", "i'm not a robot"),
    "suspended": ("suspended", "banned", "account has been disabled",
                  "account is disabled"),
    "unverified_email": ("verify your email", "email not verified",
                         "confirm your email"),
    "email_in_use": ("email already in use", "already registered",
                     "already exists", "account already exists",
                     # The EXACT wording Render showed live 2026-12-06
                     # when an email change was submitted to an address
                     # that already belongs to another Render account:
                     # "This email is associated with a different
                     # Render account." A change to such an address can
                     # NEVER complete — the buyer must send a different
                     # email, and the transfer must NOT be retried.
                     "associated with a different render account",
                     "different render account",
                     "already has a render account"),
}


class BrowserUnavailableError(RuntimeError):
    """No browser can be launched for the Render automation."""


# Chromium network errors that mean "the browser cannot reach the
# internet at all here" (not a Render/login problem). Matched by
# message text so no Playwright import is needed to classify them.
_BROWSER_NET_ERRORS = (
    "ERR_PROXY_CONNECTION_FAILED",
    "ERR_INTERNET_DISCONNECTED",
    "ERR_NAME_NOT_RESOLVED",
    "ERR_CONNECTION_REFUSED",
    "ERR_CONNECTION_TIMED_OUT",
    "ERR_CONNECTION_RESET",
    "ERR_CONNECTION_CLOSED",
    "ERR_NETWORK_CHANGED",
    "ERR_PROXY_AUTH_UNSUPPORTED",
    "ERR_TUNNEL_CONNECTION_FAILED",
    "ERR_NO_SUPPORTED_PROXIES",
    "ERR_PROXY_CONNECTION_FAILED",
)


def _browser_net_error(exc: BaseException) -> str | None:
    """A clear detail when the exception is a Chromium network /
    proxy failure (the browser cannot reach the network), else None.

    ROOT CAUSE (verified live 2026-12-06): the sandboxed Chromium
    (/opt/hatch/bin/hatch-chromium-sandbox) launches fine but CANNOT
    reach the internet in this VM. The egress proxy itself works
    (curl/httpx through it return 200), but Chromium cannot connect
    to it — ERR_PROXY_CONNECTION_FAILED both by hostname
    (hatch-egress-proxy:3128) and by IP, so it is NOT a DNS or
    proxy-config problem: the sandbox's network namespace blocks the
    browser's outbound TCP. Direct connections fail too
    (ERR_INTERNET_DISCONNECTED). So in this environment the browser
    fallback can never work and the REQUESTS path (GraphQL) is the
    only working route for Render verify/transfer/confirm. This
    helper makes that failure report as "browser_unavailable" (a
    clear, environment-level reason) instead of "unknown", and the
    dispatchers below then report the real REQUESTS failure rather
    than letting the browser error mask it."""
    text = str(exc) or ""
    if any(token in text for token in _BROWSER_NET_ERRORS):
        return ("the browser cannot reach the internet in this "
                "environment: the sandboxed Chromium cannot connect "
                "to the egress proxy (ERR_PROXY_CONNECTION_FAILED, "
                "even by IP) — use the requests path, which works")
    return None


def render_proxy() -> dict | None:
    """The sandbox egress proxy as a Playwright proxy dict, or None.

    Same proxy the Telegram factory uses (config.telegram_proxy()
    parses the same env vars): direct connections to render.com get
    reset/blocked, so EVERY Render browser call goes through it.
    The dict carries the credentials Playwright needs — never log
    it, never put it in a message; only pass it to launch()."""
    import urllib.parse

    url = (os.environ.get("https_proxy") or os.environ.get("HTTPS_PROXY")
           or os.environ.get("http_proxy") or os.environ.get("HTTP_PROXY")
           or os.environ.get("all_proxy") or os.environ.get("ALL_PROXY")
           or "").strip()
    if not url:
        return None
    try:
        parsed = urllib.parse.urlparse(url)
    except ValueError:
        return None
    host = (parsed.hostname or "").strip()
    port = parsed.port
    if not host or not port:
        return None
    server = f"{parsed.scheme or 'http'}://{host}:{port}"
    proxy = {"server": server}
    username = urllib.parse.unquote(parsed.username or "")
    password = urllib.parse.unquote(parsed.password or "")
    if username:
        proxy["username"] = username
    if password:
        proxy["password"] = password
    return proxy


def _utcnow() -> str:
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())


def _detect_failure(page_text: str, kinds=None) -> str | None:
    """A failure reason from the visible page text, or None.

    `kinds` limits which reasons apply: the LOGIN page uses all of
    them (a "two-factor" prompt there IS a failure — the bot cannot
    pass it), but the ACCOUNT page must only use hard blocks — an
    account page that says "Two-factor authentication: enabled"
    is a HEALTHY account with 2FA on, not a failed login."""
    text = (page_text or "").lower()
    for reason, keywords in _FAILURE_KEYWORDS.items():
        if kinds is not None and reason not in kinds:
            continue
        if any(k in text for k in keywords):
            return reason
    return None


# Hard blocks only — used on pages AFTER a successful login, where
# a "2FA enabled" or "verify your email" notice is status info,
# not a failure.
_HARD_FAILURES = ("wrong_password", "captcha", "suspended")


# --- Browser driver (protocol + Playwright implementation) -----------------
class BrowserDriver:
    """The browser surface render.py needs. PlaywrightDriver
    implements it with a real browser; tests use a fake. Only
    high-level ops (label/button/text) so the flow does not depend
    on brittle CSS selectors."""

    async def goto(self, url: str) -> None:
        raise NotImplementedError

    async def fill_label(self, label: str, value: str) -> None:
        raise NotImplementedError

    async def click_button(self, name: str) -> None:
        raise NotImplementedError

    async def click_selector(self, selector: str) -> None:
        """Click the first element matching a CSS selector."""
        raise NotImplementedError

    async def click_recaptcha(self) -> None:
        """Click the Google reCAPTCHA v2 checkbox (inside its
        iframe). Raises when no checkbox is found."""
        raise NotImplementedError

    async def wait_for_text(self, text: str, timeout: float = 20.0) -> bool:
        raise NotImplementedError

    async def page_text(self) -> str:
        raise NotImplementedError

    async def read_text(self, selector: str) -> str | None:
        raise NotImplementedError

    async def read_input_value(self, label: str) -> str | None:
        """The current value of the input field with this label
        (e.g. the Email field on Account Settings). Used to read the
        account's CURRENT email for the verification watcher."""
        raise NotImplementedError

    async def screenshot(self, path: str) -> str | None:
        """Save a screenshot of the current page to `path`.
        Returns the path on success, None when the driver cannot
        take one. Used for the verification capture (the admin must
        SEE the logged-in dashboard before an account goes live)."""
        raise NotImplementedError

    async def close(self) -> None:
        raise NotImplementedError


# The sandboxed Chromium this runtime provides. Plain Playwright
# launch has NO browser here (`playwright install chromium` is
# policy-blocked) and there is no system Chrome — so the browser
# path (last-resort fallback only) must point at this binary.
# NOTE (verified live 2026-12-06): the sandboxed Chromium launches
# fine, but it CANNOT reach the internet in this VM — direct
# connections fail (ERR_INTERNET_DISCONNECTED) and the egress proxy
# fails too (ERR_PROXY_CONNECTION_FAILED, even by IP). So in this
# environment the browser fallback will fail cleanly and verification
# / transfer MUST go through requests. The path is still wired here
# so the fallback works on a machine where the browser CAN reach
# the network.
SANDBOX_CHROMIUM = "/opt/hatch/bin/hatch-chromium-sandbox"


class PlaywrightDriver(BrowserDriver):
    """A real browser via Playwright. Launches lazily on first use
    (so importing render.py never needs a browser)."""

    def __init__(self, chrome_path: str | None = None,
                 proxy: dict | None = None):
        # RENDER_CHROME_PATH wins; else the sandboxed Chromium this
        # runtime provides (plain Playwright launch has no browser
        # here). Never log this path's use — it is just a binary.
        self.chrome_path = (
            chrome_path or os.environ.get("RENDER_CHROME_PATH")
            or (SANDBOX_CHROMIUM if os.path.exists(SANDBOX_CHROMIUM)
                else None))
        # The sandbox proxy, unless the caller passes an explicit
        # one (tests) — None means "no proxy configured". NEVER log
        # this dict: it carries the proxy password.
        self.proxy = proxy if proxy is not None else render_proxy()
        self._playwright = None
        self._browser = None
        self._page = None

    def _launch_kwargs(self) -> dict:
        """The kwargs passed to chromium.launch — kept separate so
        tests can assert the proxy is wired without launching a
        browser."""
        kwargs = {"headless": True,
                  "args": ["--no-sandbox", "--disable-gpu",
                           "--disable-dev-shm-usage"]}
        if self.chrome_path:
            kwargs["executable_path"] = self.chrome_path
        if self.proxy:
            kwargs["proxy"] = dict(self.proxy)
        return kwargs

    async def _ensure_page(self):
        if self._page is not None:
            return self._page
        try:
            from playwright.async_api import async_playwright
        except ImportError as exc:
            raise BrowserUnavailableError(
                "Playwright is not installed (pip install playwright)")
        try:
            self._playwright = await async_playwright().start()
            self._browser = await self._playwright.chromium.launch(
                **self._launch_kwargs())
            self._page = await self._browser.new_page()
        except Exception as exc:
            raise BrowserUnavailableError(
                f"could not launch a browser: {exc}. Install one with "
                "'python -m playwright install chromium' or set "
                "RENDER_CHROME_PATH to a Chrome/Chromium binary.")
        return self._page

    async def goto(self, url: str) -> None:
        page = await self._ensure_page()
        await page.goto(url, wait_until="domcontentloaded", timeout=60000)

    async def fill_label(self, label: str, value: str) -> None:
        page = await self._ensure_page()
        await page.get_by_label(label, exact=False).first.fill(
            value, timeout=15000)

    async def click_button(self, name: str) -> None:
        page = await self._ensure_page()
        await page.get_by_role("button", name=name, exact=False).first.click(
            timeout=15000)

    async def click_selector(self, selector: str) -> None:
        """Click the first element matching a CSS selector (for
        controls with no usable button name — e.g. iLovePDF's
        email-change "Change" button, which shares its text with
        the account "Change" button)."""
        page = await self._ensure_page()
        await page.locator(selector).first.click(timeout=15000)

    async def click_recaptcha(self) -> None:
        """Click the Google reCAPTCHA v2 checkbox. The checkbox
        lives inside an iframe (the g-recaptcha widget), so a plain
        button click cannot reach it — this locates the iframe and
        clicks the anchor. Raises when no checkbox is found (the
        caller reports it as a captcha failure, not a success)."""
        page = await self._ensure_page()
        frame = page.frame_locator(
            "iframe[src*='recaptcha/api2/anchor']")
        await frame.locator("#recaptcha-anchor").click(timeout=15000)
        await page.wait_for_timeout(1500)

    async def wait_for_text(self, text: str, timeout: float = 20.0) -> bool:
        page = await self._ensure_page()
        try:
            await page.get_by_text(text, exact=False).first.wait_for(
                state="visible", timeout=int(timeout * 1000))
            return True
        except Exception:
            return False

    async def page_text(self) -> str:
        page = await self._ensure_page()
        try:
            return await page.locator("body").inner_text(timeout=10000)
        except Exception:
            return ""

    async def read_text(self, selector: str) -> str | None:
        page = await self._ensure_page()
        try:
            text = await page.locator(selector).first.inner_text(timeout=5000)
            return (text or "").strip() or None
        except Exception:
            return None

    async def read_input_value(self, label: str) -> str | None:
        page = await self._ensure_page()
        try:
            value = await page.get_by_label(
                label, exact=False).first.input_value(timeout=5000)
            return (value or "").strip() or None
        except Exception:
            return None

    async def screenshot(self, path: str) -> str | None:
        """Full-page screenshot of the logged-in dashboard."""
        page = await self._ensure_page()
        try:
            os.makedirs(os.path.dirname(os.path.abspath(path)) or ".",
                        exist_ok=True)
            await page.screenshot(path=path, full_page=True, timeout=30000)
            return path if os.path.exists(path) else None
        except Exception as exc:
            log.warning("Render screenshot failed: %s", exc)
            return None

    async def close(self) -> None:
        try:
            if self._browser is not None:
                await self._browser.close()
        except Exception:
            pass
        try:
            if self._playwright is not None:
                await self._playwright.stop()
        except Exception:
            pass
        self._browser = None
        self._page = None


def make_driver() -> BrowserDriver:
    """The default driver for a live verify/transfer."""
    return PlaywrightDriver()


# --- Verification (the Render equivalent of the Telegram capture) -----------
async def _login_render(driver, email: str, password: str) -> dict:
    """The shared login step (verify / transfer / email check all
    use it): go to the login page, fill the credentials, submit,
    and confirm the dashboard was reached. Returns {"ok": True} or
    {"ok": False, "reason", "detail"}. The password is only typed
    into the form — never logged, never returned."""
    await driver.goto(RENDER_LOGIN_URL)
    await driver.fill_label("Email", email)
    await driver.fill_label("Password", password)
    await driver.click_button("Log In")
    # The dashboard (or an error page) decides what happened.
    await asyncio.sleep(2)
    text = await driver.page_text()
    failure = _detect_failure(text)
    if failure:
        return {"ok": False, "reason": failure,
                "detail": f"login failed: {failure}"}
    logged_in = await driver.wait_for_text("Dashboard", timeout=15)
    if not logged_in:
        # Maybe the button label differs ("Sign In") — try it.
        try:
            await driver.click_button("Sign In")
            await asyncio.sleep(2)
            text = await driver.page_text()
            failure = _detect_failure(text)
            if failure:
                return {"ok": False, "reason": failure,
                        "detail": f"login failed: {failure}"}
            logged_in = await driver.wait_for_text("Dashboard",
                                                   timeout=15)
        except Exception:
            pass
    if not logged_in:
        return {"ok": False, "reason": "unknown",
                "detail": "login did not reach the dashboard and no "
                          "known error text was shown"}
    return {"ok": True}


async def _verify_render_account_browser(
        email: str, password: str,
        driver: BrowserDriver | None = None,
        on_progress=None,
        capture_path: str | None = None,
        details_path: str | None = None) -> dict:
    """The BROWSER verification (last-resort fallback only): log into
    render.com and read the REAL account state from the dashboard
    pages (plan, credits, services, billing — the fields the
    GraphQL API does not expose). See verify_render_account for the
    requests-first dispatcher that calls this.

    `capture_path`: when given, a screenshot of the logged-in
    dashboard is saved there (the admin's visual proof).
    `details_path`: when given, a details image rendering EVERY
    verification field is generated there (the Render equivalent of
    the Telegram info.png — the dashboard screenshot alone does not
    show IDs, tier, usage or token dates). Both paths are recorded
    in the returned record. A failed screenshot never fails the
    verification itself."""
    own_driver = driver is None
    driver = driver or make_driver()
    try:
        if on_progress is not None:
            await on_progress("logging in to render.com…")
        login = await _login_render(driver, email, password)
        if not login.get("ok"):
            return login
        if on_progress is not None:
            await on_progress("logged in — reading the account…")
        # Account page: plan + email-verified state. Only hard
        # blocks fail here — "Two-factor authentication: enabled"
        # is a healthy account, not a failed login.
        await driver.goto(RENDER_ACCOUNT_URL)
        await asyncio.sleep(1)
        account_text = await driver.page_text()
        failure = _detect_failure(account_text, kinds=_HARD_FAILURES)
        if failure:
            return {"ok": False, "reason": failure,
                    "detail": f"account page shows: {failure}"}
        # Billing page: credits / balance / payment method / usage.
        billing_text = ""
        try:
            await driver.goto(RENDER_BILLING_URL)
            await asyncio.sleep(1)
            billing_text = await driver.page_text() or ""
        except Exception:
            billing_text = ""
        # Dashboard: the services running (names + types + status).
        dash_text = ""
        try:
            await driver.goto(RENDER_DASHBOARD_URL)
            await asyncio.sleep(1)
            dash_text = await driver.page_text() or ""
        except Exception:
            dash_text = ""
        # The full record: every field in the spec, parsed from the
        # three pages; unfetchable fields stay None ("—").
        record = parse_render_account_text(account_text, billing_text,
                                           dash_text)
        warnings = []
        low_account = (account_text or "").lower()
        if "verify your email" in low_account \
                or "email not verified" in low_account \
                or "confirm your email" in low_account:
            warnings.append("email not verified")
        record["warnings"] = warnings
        record["checked_at"] = _utcnow()
        # Capture: the dashboard screenshot + the all-fields details
        # image. Either may fail — the verification still stands.
        if capture_path:
            try:
                await driver.goto(RENDER_DASHBOARD_URL)
                await asyncio.sleep(1)
                shot = await driver.screenshot(capture_path)
                if shot:
                    record["capture_path"] = shot
            except Exception as exc:
                log.warning("Render capture failed: %s", exc)
        if details_path:
            image = render_verification_image(record, details_path)
            if image:
                record["details_path"] = image
        return {"ok": True,
                "record": record,
                "plan": record.get("plan") or "unknown",
                "credits": record.get("credits"),
                "services": record.get("services") or [],
                "warnings": warnings,
                "checked_at": record["checked_at"],
                "capture_path": record.get("capture_path"),
                "details_path": record.get("details_path")}
    except BrowserUnavailableError as exc:
        return {"ok": False, "reason": "browser_unavailable",
                "detail": str(exc)}
    except Exception as exc:
        return {"ok": False, "reason": "unknown", "detail": str(exc)}
    finally:
        if own_driver:
            await driver.close()


# --- Verification via requests (GraphQL, no browser) -----------------------
# The user: "we said REQUESTS". Verification MUST NOT need a browser:
# this environment has no Chromium to launch (Playwright install is
# policy-blocked, no system Chrome) and the sandboxed Chromium that
# DOES exist cannot reach the internet here (direct: disconnected;
# proxy: connection failed). The GraphQL API exposes enough to
# REALLY verify an account — login works, the identity matches, the
# tier/workspace/role/2FA status — and it was probed live 2026-12-06
# (401 = field exists, 422 = it does not):
#   whoami { user { id email name createdAt otpEnabled }
#            workspaces { id name tier role email } }
# The requests path ALSO runs three best-effort supplemental
# queries (each isolated — a failure is ignored, the field stays
# "—"; see _fetch_render_supplement). Every field below was
# VALIDATED live 2026-12-06 against api.render.com/graphql with
# unauthenticated probes (HTTP 200 + a 401 Unauthorized error =
# the document is valid, auth fails first; HTTP 422 = the field
# does not exist — the oracle the original reverse-engineering
# used):
#   organizations { id name } — the org id (org-…). The workspace
#     id (tea-…) is the OWNER id, not the org id (that mix-up was
#     the #36 capture bug).
#   servicesForOwner(ownerId:) { id name type state … } — the
#     running services (state is the live/suspended signal).
#   unbilledInvoiceForOwner(ownerId:) { status } — the current
#     unbilled invoice's status (its amount fields do not validate
#     under any of the probed names, so count/amount stay "—").
# NOT exposed via GraphQL (stay "—" on the requests path; the
# browser fallback fills them when a browser exists): plan name,
# credits/balance, billing/payment method (card brand + last 4),
# billing country, bandwidth/runtime usage, domain counts, HIPAA.
# No field name the endpoint validates was found for any of them
# (~100 candidates probed); they are filled by the browser path
# (dashboard pages), never guessed.
_VERIFY_WHOAMI_Q = """query whoami {
  whoami {
    idToken expiresAt
    user { id email name createdAt otpEnabled }
    workspaces { id name tier role email }
  }
}"""

# Supplemental requests-path queries (best-effort; see above).
# $ownerId is the workspace id (the tea-… owner id).
# Capture queries — LIVE-VERIFIED by the 9c576ed7 fix (30/30 fields,
# 2026-12-06). GraphQL DOES expose the full capture; the earlier
# nexa claim that plan/payment/billing/balance/usage/domains/HIPAA/
# credits/unbilled-amount have "NO GraphQL field" was WRONG.
# ownerId here is the workspace id from whoami (the OWNER id — a
# "tea-…" id). Every query below takes it.
#
# _TIER_PLAN is the LEGACY tier->plan fallback only. The real
# plan NAME comes from _render_plan_name (tier +
# pricingSetting) — see below. (The old comment here said TIER3
# -> Enterprise; the dashboard actually shows TIER3 as
# "Organization" on legacy pricing and "Scale" on FY2027.)
_TIER_PLAN = {"TIER1": "Hobby", "TIER2": "Professional",
              "TIER3": "Enterprise"}

# The dashboard's REAL plan-name mapping (owner-*.js, function m):
# there is NO GraphQL field that returns a plan NAME (12+
# candidates probed live on 2026-12-07 — owner.plan, planName,
# currentPlan, billingPlan, subscription, customerInfo.plan,
# user.plan, team(id:) — ALL return 422 "Cannot query field").
# The dashboard computes the name client-side from
# (tier, pricingSetting.pricingFY2027Enabled). Legacy pricing:
# TIER1 Hobby, TIER2 Professional ($19/mo per user), TIER3
# Organization ($29/mo per user). FY2027 pricing: TIER1 Hobby,
# TIER2 Pro ($25/mo workspace), TIER3 Scale ($499/mo workspace).
# So a TIER2 account is "Professional" on legacy pricing and "Pro"
# on FY2027 — and "Organization" is the LEGACY TIER3 name. An
# explicit plan name read from the dashboard itself (browser path)
# always wins over this derivation (see _apply_render_plan_name).
_RENDER_PLAN_NAME_LEGACY = {"TIER1": "Hobby",
                            "TIER2": "Professional",
                            "TIER3": "Organization"}
_RENDER_PLAN_NAME_FY2027 = {"TIER1": "Hobby", "TIER2": "Pro",
                            "TIER3": "Scale"}


def _render_plan_name(tier, fy2027_enabled=None) -> str | None:
    """The plan NAME the dashboard shows for a tier (see above).
    None when the tier is unknown — the caller falls back to the
    _TIER_PLAN mapping."""
    if not tier:
        return None
    table = (_RENDER_PLAN_NAME_FY2027 if fy2027_enabled
             else _RENDER_PLAN_NAME_LEGACY)
    return table.get(str(tier).upper())


def _apply_render_plan_name(record: dict, tier,
                            fy2027_enabled=None) -> str | None:
    """Set record["plan"] to the real plan NAME. An explicit name
    already in the record (plan_source == "dashboard" — read from
    the dashboard's own "Current Plan" card by the browser path,
    e.g. "Organization" on a TIER2 account) is NEVER overwritten
    by a tier derivation: the dashboard's own word wins. Otherwise
    the dashboard's mapping from (tier, pricingSetting) is used;
    when pricingSetting is unavailable, the legacy _TIER_PLAN
    mapping is the fallback. Returns the plan name set (or kept)."""
    record = record or {}
    if record.get("plan_source") == "dashboard" and record.get("plan"):
        return record["plan"]
    name = _render_plan_name(tier, fy2027_enabled)
    if not name:
        name = _TIER_PLAN.get(tier) if tier else None
    if name:
        record["plan"] = name
        record["plan_source"] = ("dashboard-mapping"
                                 if fy2027_enabled is not None
                                 else "tier")
    return record.get("plan")

_VERIFY_OWNER_BILLING_Q = """query ownerBilling($ownerId: String!) {
  owner(ownerId: $ownerId) {
    id billingStatus email tier createdAt
    hipaa { status }
    cardBrand cardLast4 hasActivePaymentMethod
    pricingSetting { pricingFY2027Enabled }
    billingProfile { country }
  }
}"""

_VERIFY_CUSTOMER_INFO_Q = """query customerInfo($ownerId: String!) {
  customerInfo(ownerId: $ownerId) {
    id balance cardBrand cardLast4 country
    promotions {
      id name details status valueRemaining expirationDate
    }
  }
}"""

# The dashboard's own unbilled-totals query: unbilledInvoiceForOwner
# with NO period argument (the current invoice). Charges carry cost
# in CENTS; promotionRedemptions reduce the total the same way the
# dashboard's billing page does. `status` is also fetched so the
# record's unbilled_invoice_status stays filled.
_VERIFY_UNBILLED_Q = """query unbilledTotalsForOwner($ownerId: String!) {
  unbilledInvoiceForOwner(ownerId: $ownerId) {
    status
    charges { cost }
    promotionRedemptions { AmountRedeemed }
  }
}"""

_VERIFY_USAGE_Q = """query includedUsageOwner($ownerId: String!) {
  owner(ownerId: $ownerId) {
    id
    usage {
      bandwidthBySource { totalBandwidthMB limitBandwidthMB }
      runtimeMinutes { used limit }
      customDomains { used limit }
      services { used limit }
    }
  }
}"""

_VERIFY_SERVICES_Q = """query servicesForOwnerOverview($ownerId: String!) {
  serviceCountsForOwner(ownerId: $ownerId) {
    totalCount activeCount suspendedCount
  }
  servicesForOwner(ownerId: $ownerId) {
    id __typename name userFacingType suspenders lastDeployedAt
    region { id }
    environment { id name }
  }
}"""

# The rest of the owner's resources (databases, Redis, workflow
# services) — the dashboard's own minimalResourcesForOwner query
# fetches these together with servicesForOwner. The cleanup needs
# their IDs to delete them; the verification record keeps them so
# the admin sees what the account had.
_VERIFY_RESOURCES_Q = """query resourcesForOwnerCleanup($ownerId: String!) {
  databasesForOwner(ownerId: $ownerId) {
    id name
  }
  redisesForOwner(ownerId: $ownerId) {
    id name
  }
  workflowServicesForOwner(input: { ownerId: $ownerId }) {
    id name
  }
}"""

# The owner's API keys (tokens). The dashboard's own apiTokens
# query (user.apiTokens) — confirmed live 2026-12-06. The query
# returns metadata only (id/label/createdAt/lastUsedAt/expiresAt/
# type) — NEVER a token value, so it is safe to store in the record.
_VERIFY_APITOKENS_Q = """query apiTokens {
  user {
    id
    apiTokens {
      id createdAt label lastUsedAt expiresAt type
    }
  }
}"""

# Delete mutations — every one confirmed live 2026-12-06 against
# api.render.com/graphql with a FAKE id (a nonexistent id returns
# "not found", which proves the field exists; nothing real was
# deleted). All take a String id and return a Boolean scalar
# (deleteServer is lenient: it returns True even for an id that
# does not exist, so the pre-listing gate's fresh re-read — not the
# mutation's return value — is what proves a resource is gone).
# Field names come from the dashboard's own JS bundles
# (deleteWorkflowService from the workflow settings page;
# deleteServer/deleteCronJob/deleteDatabase/deleteRedis probed live;
# revokeAPIToken from the apiTokens page).
_DELETE_SERVER_MUT = """mutation deleteRenderServer($id: String!) {
  deleteServer(id: $id)
}"""
_DELETE_CRONJOB_MUT = """mutation deleteRenderCronJob($id: String!) {
  deleteCronJob(id: $id)
}"""
_DELETE_WORKFLOW_MUT = """mutation deleteRenderWorkflow($id: String!) {
  deleteWorkflowService(workflowServiceId: $id)
}"""
_DELETE_DATABASE_MUT = """mutation deleteRenderDatabase($id: String!) {
  deleteDatabase(id: $id)
}"""
_DELETE_REDIS_MUT = """mutation deleteRenderRedis($id: String!) {
  deleteRedis(id: $id)
}"""
_REVOKE_APITOKEN_MUT = """mutation revokeRenderAPIToken($id: String!) {
  revokeAPIToken(id: $id)
}"""

_VERIFY_DOMAINS_Q = """query customDomainsForOwner(
    $ownerId: String!, $includeRedirects: Boolean!) {
  customDomainsForOwner(
      ownerId: $ownerId, includeRedirects: $includeRedirects) {
    id name verified
  }
}"""

_VERIFY_SUSPENSION_Q = """query ownerSuspensionInfo($ownerId: String!) {
  owner(ownerId: $ownerId) {
    id
    suspensionInfo { id state suspenders }
  }
}"""

_VERIFY_ORGS_Q = """query organizationsForUser($currentMember: Boolean) {
  organizations {
    id name
    members { id }
    workspaces(currentMember: $currentMember) { id name email }
  }
}"""

# The supplement as ONE GraphQL document (rate-limit bypass: batch).
# Every section of _fetch_render_supplement in a single round-trip
# instead of ~10 separate ones. The three `owner` root fields are
# aliased (billingOwner / usageOwner / suspOwner) and the `user`
# root is aliased (apiTokensUser), because one document cannot
# repeat a root field with different sub-selections. Every field
# and sub-selection below is copied verbatim from the individual
# queries above (all proven live) — the batch is an optimisation,
# not new API surface: if the document is rejected or a section
# is missing, the supplement falls back to the individual queries
# for that section (see _supplement_section).
_VERIFY_SUPPLEMENT_BATCH_Q = """query renderSupplementBatch(
    $ownerId: String!) {
  billingOwner: owner(ownerId: $ownerId) {
    id billingStatus email tier createdAt
    hipaa { status }
    cardBrand cardLast4 hasActivePaymentMethod
    pricingSetting { pricingFY2027Enabled }
    billingProfile { country }
  }
  customerInfo(ownerId: $ownerId) {
    id balance cardBrand cardLast4 country
    promotions {
      id name details status valueRemaining expirationDate
    }
  }
  unbilledInvoiceForOwner(ownerId: $ownerId) {
    status
    charges { cost }
    promotionRedemptions { AmountRedeemed }
  }
  usageOwner: owner(ownerId: $ownerId) {
    id
    usage {
      bandwidthBySource { totalBandwidthMB limitBandwidthMB }
      runtimeMinutes { used limit }
      customDomains { used limit }
      services { used limit }
    }
  }
  serviceCountsForOwner(ownerId: $ownerId) {
    totalCount activeCount suspendedCount
  }
  servicesForOwner(ownerId: $ownerId) {
    id __typename name userFacingType suspenders lastDeployedAt
    region { id }
    environment { id name }
  }
  databasesForOwner(ownerId: $ownerId) { id name }
  redisesForOwner(ownerId: $ownerId) { id name }
  workflowServicesForOwner(input: { ownerId: $ownerId }) { id name }
  apiTokensUser: user {
    id
    apiTokens {
      id createdAt label lastUsedAt expiresAt type
    }
  }
  customDomainsForOwner(ownerId: $ownerId, includeRedirects: false) {
    id name verified
  }
  suspOwner: owner(ownerId: $ownerId) {
    id
    suspensionInfo { id state suspenders }
  }
  organizations {
    id name
    members { id }
    workspaces(currentMember: true) { id name email }
  }
}"""

# Credential / account-state failures: the browser would fail
# identically, so the dispatcher does NOT waste a browser attempt
# on them. Anything else (network_error, unauthorized, unknown) may
# be the environment, not the login — those get the browser fallback.
_VERIFY_TERMINAL_REASONS = ("wrong_password", "two_factor", "captcha",
                            "suspended", "account_mismatch",
                            "unverified_email")

# Reasons a transfer must NEVER be retried or sent to the browser
# fallback: the target email itself is the problem, and every
# attempt will fail identically ("This email is associated with a
# different Render account."). The buyer must send a DIFFERENT
# email instead.
_NO_RETRY_REASONS = ("email_in_use",)


async def _gql_best_effort(client, query: str, variables: dict,
                           id_token: str | None) -> dict | None:
    """One extra GraphQL read that must NEVER fail the verification:
    returns the data dict, or None on any transport/GraphQL error.
    A missing field stays "—" in the record; the login itself was
    already proven by signIn + whoami."""
    try:
        payload = await _gql_post(client, query, variables, id_token)
    except Exception as exc:
        log.debug("render verify: extra query failed (transport): %s",
                  exc)
        return None
    reason, _detail = _gql_error_reason(payload)
    if reason:
        log.debug("render verify: extra query failed (%s)", reason)
        return None
    return payload.get("data") or {}


def _money(value) -> str | None:
    """A money value as "$12.00" (the record's string form, same as
    the browser parser's). None when there is no value."""
    if value is None:
        return None
    try:
        amount = float(value)
    except (TypeError, ValueError):
        return None
    return f"${amount:,.2f}"


def _money_cents(cents) -> str | None:
    """A billing money field (charge cost, balance, promotion
    valueRemaining) as "$12.00" — the API reports these in CENTS,
    so divide by 100 first. None when there is no value."""
    if cents is None:
        return None
    try:
        return _money(float(cents) / 100.0)
    except (TypeError, ValueError):
        return None


def _usage_limit(value):
    """A usage limit: None or the int64-max sentinel
    9223372036854775807 (what the API actually returns for
    "unlimited", e.g. services on an Enterprise owner) means
    "unlimited"; anything else is the numeric limit."""
    if value is None:
        return "unlimited"
    try:
        if float(value) >= 9223372036854775807:
            return "unlimited"
    except (TypeError, ValueError):
        return value
    return value


async def _fetch_supplement_batch_data(client, id_token: str,
                                       owner_id: str):
    """One POST for the whole supplement (see
    _VERIFY_SUPPLEMENT_BATCH_Q). Returns the data dict (possibly
    PARTIAL — a field that errored is null/missing, and the caller
    falls back to the individual query for that section) or None
    when the whole document failed (transport / validation).
    Never raises. _gql_post already throttles + retries a rate
    limit, so a rate-limited batch is retried, not lost."""
    try:
        payload = await _gql_post(
            client, _VERIFY_SUPPLEMENT_BATCH_Q, {"ownerId": owner_id},
            id_token)
    except Exception as exc:
        log.debug("render supplement batch failed (transport): %s",
                  exc)
        return None
    data = (payload or {}).get("data")
    if not isinstance(data, dict) or not data:
        return None
    return data


def _batch_section_data(batch, section):
    """The data dict one supplement section expects, read from the
    combined batch response — or None when the batch did not
    return that section (the caller then runs the individual
    query for it). The aliased batch fields are reshaped to the
    shape the section's extraction code expects (e.g. the
    billing section reads data["owner"], which the batch carries
    as billingOwner)."""
    if not isinstance(batch, dict):
        return None
    if section in ("billing", "usage", "suspension"):
        key = {"billing": "billingOwner", "usage": "usageOwner",
               "suspension": "suspOwner"}[section]
        owner = batch.get(key)
        return {"owner": owner} if owner is not None else None
    if section == "tokens":
        user = batch.get("apiTokensUser")
        return {"user": user} if user is not None else None
    keys = {
        "customerInfo": ("customerInfo",),
        "unbilled": ("unbilledInvoiceForOwner",),
        "services": ("serviceCountsForOwner", "servicesForOwner"),
        "resources": ("databasesForOwner", "redisesForOwner",
                      "workflowServicesForOwner"),
        "domains": ("customDomainsForOwner",),
        "orgs": ("organizations",),
    }.get(section)
    if keys is None:
        return None
    if any(batch.get(k) is None for k in keys):
        return None
    return batch


async def _supplement_section(batch, section, client, query,
                              variables, id_token):
    """The data dict for one supplement section: from the batch
    when the batch returned it, else the individual query
    (best-effort). Returns None when neither has it."""
    data = _batch_section_data(batch, section)
    if data is not None:
        return data
    return await _gql_best_effort(client, query, variables, id_token)


async def _fetch_render_supplement(client, id_token: str,
                                   owner_id: str | None,
                                   record: dict) -> list:
    """Best-effort full capture for the requests verification —
    fills the fields whoami does not expose. Each query is
    isolated (via _gql_best_effort): a transport error, a GraphQL
    error, or an unexpected shape leaves the field None ("—") and
    NEVER fails the verification. Returns the warnings list
    (suspension only — a warning is added ONLY when the account is
    really suspended: state SUSPENDED or a non-empty suspenders
    list; suspensionInfo.state "active" is healthy).

    Fills (when the endpoint answers) — LIVE-VERIFIED 30/30 by the
    9c576ed7 fix:
      billing_status / tier / plan / hipaa / payment_method /
        billing_country — from ownerBilling. plan is the
        dashboard's REAL plan NAME from (tier, pricingSetting)
        (see _render_plan_name); pay_method is
        hasActivePaymentMethod (True/False — the card that pays
        the Pro upgrade); pricing_fy2027 records which pricing
        the account is on (not a display field).
      balance / credits — from customerInfo (balance + promotion
        valueRemaining, both in CENTS, /100).
      unbilled_charges_count / unbilled_charges_amount /
        unbilled_invoice_status — from unbilledTotalsForOwner
        (charges cost in cents, minus promotionRedemptions).
      bandwidth_used_mb / bandwidth_total_mb / runtime_used /
        runtime_total / services_used / services_limit /
        domains_used / domains_total — from includedUsageOwner
        (int64-max sentinel = "unlimited").
      svc_total / svc_active / svc_suspended / svc_names /
        services — from servicesForOwnerOverview.
      databases / redises / workflow_services (names) +
        api_keys_count — from resourcesForOwnerCleanup /
        apiTokens (the IDs stay in database_ids / redis_ids /
        workflow_ids / api_tokens for the cleanup).
      custom_domains — from customDomainsForOwner.
      org_id / team_members — from organizationsForUser, matched
        by the workspace (owner) id. The workspace id is the OWNER
        id (tea-…) — NEVER the org id (that was the #36 bug)."""
    warnings: list = []
    if not owner_id:
        return warnings
    # Rate-limit bypass (batch): one POST for the whole capture
    # instead of ~10 separate ones. Each section below reads from
    # the batch when it has it and falls back to its individual
    # query when it does not (see _supplement_section).
    batch = await _fetch_supplement_batch_data(
        client, id_token, owner_id)
    # --- billing: status / tier / HIPAA / card / country.
    data = await _supplement_section(
        batch, "billing", client, _VERIFY_OWNER_BILLING_Q,
        {"ownerId": owner_id}, id_token)
    owner = (data or {}).get("owner") or {}
    if owner:
        record["billing_status"] = owner.get("billingStatus")
        if owner.get("tier"):
            record["tier"] = owner.get("tier")
            # The plan NAME is the dashboard's own mapping from
            # (tier, pricingSetting) — see _render_plan_name. An
            # explicit name already in the record (browser path)
            # is never overwritten by this derivation.
            _fy2027 = ((owner.get("pricingSetting") or {})
                       .get("pricingFY2027Enabled"))
            record["pricing_fy2027"] = _fy2027
            _apply_render_plan_name(record, owner.get("tier"),
                                    _fy2027)
        hipaa = owner.get("hipaa") or {}
        if hipaa.get("status"):
            record["hipaa"] = hipaa.get("status")
        if owner.get("createdAt") and not record.get("account_created"):
            record["account_created"] = owner.get("createdAt")
        brand = owner.get("cardBrand")
        last4 = owner.get("cardLast4")
        if brand or last4:
            record["payment_method"] = (
                f"{brand or 'Card'} •••• {last4}" if last4
                else f"{brand or 'Card'}")
        # pay_method: whether Render has an ACTIVE payment method
        # on file (hasActivePaymentMethod). A boolean — True/False
        # when the field answers, None ("—") when it does not.
        # This is the card that pays the $19/month Pro upgrade.
        if owner.get("hasActivePaymentMethod") is not None:
            record["pay_method"] = bool(
                owner.get("hasActivePaymentMethod"))
        profile = owner.get("billingProfile") or {}
        if profile.get("country"):
            record["billing_country"] = profile.get("country")
    # --- customer info: balance / card (fallback) / credits.
    data = await _supplement_section(
        batch, "customerInfo", client, _VERIFY_CUSTOMER_INFO_Q,
        {"ownerId": owner_id}, id_token)
    info = (data or {}).get("customerInfo") or {}
    if info:
        if info.get("balance") is not None:
            # balance is in cents (same units as charge costs).
            record["balance"] = _money_cents(info.get("balance"))
        if not record.get("payment_method"):
            brand = info.get("cardBrand")
            last4 = info.get("cardLast4")
            if brand or last4:
                record["payment_method"] = (
                    f"{brand or 'Card'} •••• {last4}" if last4
                    else f"{brand or 'Card'}")
        if not record.get("billing_country") and info.get("country"):
            record["billing_country"] = info.get("country")
        promos = info.get("promotions") or []
        total_credit = 0.0
        for promo in promos:
            try:
                total_credit += float(
                    (promo or {}).get("valueRemaining") or 0)
            except (TypeError, ValueError):
                continue
        if total_credit > 0:
            # valueRemaining is in cents, like every other
            # billing money field.
            record["credits"] = _money_cents(total_credit)
    # --- unbilled charges: count + total cost (CENTS -> $).
    data = await _supplement_section(
        batch, "unbilled", client, _VERIFY_UNBILLED_Q,
        {"ownerId": owner_id}, id_token)
    invoice = (data or {}).get("unbilledInvoiceForOwner") or {}
    if isinstance(invoice, dict):
        if invoice.get("status"):
            record["unbilled_invoice_status"] = invoice.get("status")
        charges = invoice.get("charges")
        if isinstance(charges, list):
            total_cents = 0.0
            for charge in charges:
                try:
                    total_cents += float((charge or {}).get("cost") or 0)
                except (TypeError, ValueError):
                    continue
            # promotion redemptions reduce the total exactly as
            # the dashboard's billing page computes it.
            for red in (invoice.get("promotionRedemptions") or []):
                try:
                    total_cents -= float(
                        (red or {}).get("AmountRedeemed") or 0)
                except (TypeError, ValueError):
                    continue
            record["unbilled_charges_count"] = len(charges)
            record["unbilled_charges_amount"] = _money_cents(total_cents)
    # --- usage: bandwidth / runtime / services / domains.
    data = await _supplement_section(
        batch, "usage", client, _VERIFY_USAGE_Q,
        {"ownerId": owner_id}, id_token)
    usage = ((data or {}).get("owner") or {}).get("usage") or {}
    if usage:
        bw = usage.get("bandwidthBySource") or {}
        if bw.get("totalBandwidthMB") is not None:
            record["bandwidth_used_mb"] = bw.get("totalBandwidthMB")
        if bw.get("limitBandwidthMB") is not None:
            record["bandwidth_total_mb"] = _usage_limit(
                bw.get("limitBandwidthMB"))
        rt = usage.get("runtimeMinutes") or {}
        if rt.get("used") is not None:
            record["runtime_used"] = rt.get("used")
        if rt.get("limit") is not None:
            record["runtime_total"] = _usage_limit(rt.get("limit"))
        sv = usage.get("services") or {}
        if sv.get("used") is not None:
            record["services_used"] = sv.get("used")
        if "limit" in sv:
            # limit None or the int64-max sentinel means
            # unlimited (the API returns the sentinel for it,
            # not null) — store the word, not "—" or the number.
            record["services_limit"] = _usage_limit(sv.get("limit"))
        dm = usage.get("customDomains") or {}
        if dm.get("used") is not None:
            record["domains_used"] = dm.get("used")
        if dm.get("limit") is not None:
            record["domains_total"] = _usage_limit(dm.get("limit"))
    # --- services: counts + names + detail.
    data = await _supplement_section(
        batch, "services", client, _VERIFY_SERVICES_Q,
        {"ownerId": owner_id}, id_token)
    if data:
        counts = data.get("serviceCountsForOwner") or {}
        if counts.get("totalCount") is not None:
            record["svc_total"] = counts.get("totalCount")
        if counts.get("activeCount") is not None:
            record["svc_active"] = counts.get("activeCount")
        if counts.get("suspendedCount") is not None:
            record["svc_suspended"] = counts.get("suspendedCount")
        services = data.get("servicesForOwner") or []
        if isinstance(services, list):
            record["svc_names"] = [
                (s or {}).get("name") for s in services
                if (s or {}).get("name")] or None
            # Resource IDs for the delete-on-add cleanup (owner
            # 2026-12-06): the cleanup deletes every service by id.
            # __typename decides which delete mutation to use
            # (Server / CronJob / WorkflowService); a missing type
            # defaults to Server (web/background/static/private).
            record["service_ids"] = [
                {"id": (s or {}).get("id"),
                 "name": (s or {}).get("name"),
                 "type": (s or {}).get("__typename") or "Server"}
                for s in services if (s or {}).get("id")] or []
            record["services"] = [
                " — ".join(p for p in (
                    (s or {}).get("name"),
                    (s or {}).get("userFacingType"),
                    ((s or {}).get("region") or {}).get("id"),
                    ("suspended" if (s or {}).get("suspenders")
                     else "live")) if p)
                for s in services] or []
    # --- other resources: databases / Redis / workflows.
    # Same cleanup purpose: their IDs are needed to delete them.
    data = await _supplement_section(
        batch, "resources", client, _VERIFY_RESOURCES_Q,
        {"ownerId": owner_id}, id_token)
    if isinstance(data, dict):
        for key, field, display_key in (
                ("database_ids", "databasesForOwner", "databases"),
                ("redis_ids", "redisesForOwner", "redises"),
                ("workflow_ids", "workflowServicesForOwner",
                 "workflow_services")):
            items = data.get(field) or []
            if isinstance(items, list):
                record[key] = [
                    {"id": (it or {}).get("id"),
                     "name": (it or {}).get("name")}
                    for it in items if (it or {}).get("id")] or []
                # Display: the NAMES (the IDs stay in <key> for
                # the cleanup). A clean account shows "—" here.
                names = [(it or {}).get("name") for it in items
                         if (it or {}).get("name")]
                record[display_key] = ", ".join(names) if names \
                    else None
    # --- API keys (tokens): metadata only, never a token value.
    data = await _supplement_section(
        batch, "tokens", client, _VERIFY_APITOKENS_Q, {}, id_token)
    tokens = ((data or {}).get("user") or {}).get("apiTokens")
    if isinstance(tokens, list):
        record["api_tokens"] = [
            {"id": (t or {}).get("id"), "label": (t or {}).get("label")}
            for t in tokens if (t or {}).get("id")] or []
        # Display: the COUNT only (the IDs/labels stay in
        # api_tokens for the cleanup). A clean account has 0.
        record["api_keys_count"] = len(record["api_tokens"])
    # The cleanup flag: False until the delete-on-add cleanup runs
    # for this account. Records that never went through a cleanup
    # (added before the feature, or verified via the browser path)
    # simply lack it — the recheck treats that as "never cleaned"
    # and does NOT enforce the no-services/no-keys check on them.
    record.setdefault("cleanup_done", False)
    # --- custom domains.
    data = await _supplement_section(
        batch, "domains", client, _VERIFY_DOMAINS_Q,
        {"ownerId": owner_id, "includeRedirects": False},
        id_token)
    domains = (data or {}).get("customDomainsForOwner")
    if isinstance(domains, list):
        names = [(d or {}).get("name") for d in domains
                 if (d or {}).get("name")]
        record["custom_domains"] = ", ".join(names) if names \
            else None
    # --- suspension / warnings.
    data = await _supplement_section(
        batch, "suspension", client, _VERIFY_SUSPENSION_Q,
        {"ownerId": owner_id}, id_token)
    susp = ((data or {}).get("owner") or {}).get("suspensionInfo")
    if isinstance(susp, dict):
        # suspensionInfo exists for every owner and its state is
        # "active" when the account is NOT suspended (verified
        # live: state "active" + suspenders [] on a healthy
        # ACTIVE-billing account). Only a real suspension warns:
        # state SUSPENDED, or a non-empty suspenders list.
        state = str(susp.get("state") or "").upper()
        suspenders = susp.get("suspenders") or []
        if state == "SUSPENDED" or suspenders:
            warnings.append(
                f"account suspension: {susp.get('state')}")
    # --- organizations: the REAL org id + team members.
    data = await _supplement_section(
        batch, "orgs", client, _VERIFY_ORGS_Q,
        {"currentMember": True}, id_token)
    orgs = (data or {}).get("organizations") or []
    for org in orgs:
        ws_ids = [((w or {}).get("id"))
                  for w in ((org or {}).get("workspaces") or [])]
        if owner_id in ws_ids:
            record["org_id"] = (org or {}).get("id")
            members = (org or {}).get("members") or []
            record["team_members"] = len(members)
            break
    return warnings


async def _verify_requests_attempt(client, email: str, password: str,
                                   on_progress=None) -> dict:
    """One requests verification attempt: signIn -> whoami (+ the
    best-effort supplemental queries). Returns the verify result
    dict (same shape as the browser verify, plus "path":
    "requests"). Raises on transport-level failures (the caller
    retries those)."""
    payload = await _gql_post(client, _SIGNIN_MUT, {
        "email": email, "password": password})
    reason, detail = _gql_error_reason(payload)
    if reason:
        return {"ok": False, "reason": reason, "detail": detail}
    signin = (payload.get("data") or {}).get("signIn") or {}
    id_token = signin.get("idToken")
    if not id_token:
        return {"ok": False, "reason": "unauthorized",
                "detail": "sign-in returned no session token"}
    if on_progress is not None:
        await on_progress("verifying via the Render API — signed in…")
    payload = await _gql_post(client, _VERIFY_WHOAMI_Q, {}, id_token)
    reason, detail = _gql_error_reason(payload)
    if reason:
        return {"ok": False, "reason": reason, "detail": detail}
    me = (payload.get("data") or {}).get("whoami") or {}
    user = me.get("user") or {}
    current = (user.get("email") or "").strip().lower()
    if current and current != str(email).strip().lower():
        return {"ok": False, "reason": "account_mismatch",
                "detail": "the stored credentials log into a "
                          "different Render account"}
    record = empty_verification_record()
    record["user_id"] = user.get("id")
    record["name"] = user.get("name")
    record["account_created"] = user.get("createdAt")
    # Token expiry comes straight from whoami (the #36 capture
    # showed "—" for it because it was never read).
    record["token_expiry"] = me.get("expiresAt")
    otp = user.get("otpEnabled")
    record["otp_status"] = ("enabled" if otp else "disabled") \
        if otp is not None else None
    workspaces = me.get("workspaces") or []
    owner_id = None
    if workspaces:
        ws = workspaces[0]
        record["workspace_name"] = ws.get("name")
        record["workspace_email"] = ws.get("email")
        record["tier"] = ws.get("tier")
        record["role"] = ws.get("role")
        # CAPTURE FIX (#36): the workspace id is the OWNER id
        # (format tea-…). It is NOT the org id — the old code put
        # it in org_id and left owner_id empty. The org id
        # (org-…) comes from the organizationsForUser query in
        # the full capture below.
        owner_id = ws.get("id")
        record["owner_id"] = owner_id
    tier = record.get("tier")
    record["plan"] = _TIER_PLAN.get(tier) if tier else None
    # The plan is a tier DERIVATION here (plan_source "tier") —
    # the supplement overwrites it with the dashboard's real plan
    # NAME from (tier, pricingSetting) when ownerBilling answers.
    record["plan_source"] = "tier" if tier else None
    record["warnings"] = []
    record["checked_at"] = _utcnow()
    # Full capture (billing / customerInfo / unbilled / usage /
    # services / domains / suspension / organizations) — best
    # effort, never fatal. Without them the fields stay None
    # ("—"), exactly like the browser path's unfetchable fields.
    record["services"] = []
    warnings = await _fetch_render_supplement(
        client, id_token, owner_id, record)
    record["warnings"] = warnings
    services = record.get("services") or []
    return {"ok": True,
            "record": record,
            "plan": record.get("plan") or "unknown",
            "credits": record.get("credits"),
            "services": services,
            "warnings": warnings,
            "checked_at": record["checked_at"],
            "path": "requests"}


# Transient / environment failure signals. A verification that
# fails for one of these is NOT the account's fault — Render
# rate-limited the sign-in, the network/proxy failed, or Render
# returned a 5xx. Such a failure must NEVER pull an account from
# stock or block a paid transfer: it is reported as
# verification_unavailable (the environment failed, retry later).
# (Order #11, 2026-12-07: a "rate limited" re-test marked a good
# account dead and cost a paid order — the fix.)
_RENDER_TRANSIENT_REASONS = ("network_error", "verification_unavailable")
_RENDER_TRANSIENT_DETAIL_KEYWORDS = (
    "rate limit", "rate_limited", "rate-limited", "rate limited",
    "429", "too many requests", "timeout", "timed out", "proxy",
    "connection refused", "connection reset", "connection aborted",
    "connection failed", "connection error", "502", "503", "504",
    "bad gateway", "service unavailable", "gateway timeout",
    "temporarily", "try again", "unreachable", "econnrefused",
    "econnreset", "name resolution", "dns",
)


def _is_render_transient_failure(result: dict) -> bool:
    """True when a Render verification failure is transient /
    environmental (rate limit, network, proxy, 429, 5xx, timeout)
    rather than a credential/account failure. The detail keeps
    the original wording ("rate limited") so the admin sees
    exactly what happened."""
    if not isinstance(result, dict):
        return False
    if result.get("reason") in _RENDER_TRANSIENT_REASONS:
        return True
    detail = str(result.get("detail") or "").lower()
    return any(k in detail for k in _RENDER_TRANSIENT_DETAIL_KEYWORDS)


def _parse_render_checked_at(value) -> float | None:
    """Parse a checked_at ISO UTC string ("2026-12-07T00:00:00Z")
    to epoch seconds, or None when it is missing/unparseable."""
    if not value:
        return None
    try:
        import datetime
        dt = datetime.datetime.strptime(
            str(value).strip(), "%Y-%m-%dT%H:%M:%SZ")
        return dt.replace(tzinfo=datetime.timezone.utc).timestamp()
    except Exception:
        return None


def _render_fresh_stored_verification(db, account_id: int,
                                      ttl_seconds=None):
    """The stored verification record for an account, when it was
    verified within the last ttl_seconds (default
    RENDER_VERIFY_CACHE_TTL_SECONDS = 10 minutes) — else None.
    Re-using a fresh record avoids a full re-verification (the
    ~12 calls that cause the rate limit). Returns the record
    dict or None. Never raises."""
    ttl = (RENDER_VERIFY_CACHE_TTL_SECONDS if ttl_seconds is None
           else ttl_seconds)
    try:
        getter = getattr(db, "get_render_account", None)
        if getter is None:
            return None
        row = getter(int(account_id)) or {}
        raw = row.get("verification")
        if not raw:
            return None
        record = json.loads(raw) if isinstance(raw, str) else raw
        if not isinstance(record, dict):
            return None
        checked = _parse_render_checked_at(record.get("checked_at"))
        if checked is None:
            return None
        if time.time() - checked > ttl:
            return None
        return record
    except Exception:
        return None


async def _render_liveness_check_requests(email: str,
                                          password: str) -> dict:
    """Light liveness check: sign in + read ownerBilling (plan /
    card / billing). 2 GraphQL calls instead of the full ~12-call
    verification. Used by the pre-transfer re-test when a fresh
    verification record already exists (the cache) — it proves
    the account is still alive and still has its plan/card,
    without re-running the full capture. Returns {"ok": True,
    "plan": ..., "tier": ..., "payment_method": ...,
    "billing_status": ...} or {"ok": False, "reason", "detail"}.
    A rate limit / network failure is reported as
    verification_unavailable (the environment failed, not the
    account). Never logs a password/token."""
    client, token, owner_id, err = await _render_cleanup_session(
        email, password)
    if err:
        # _render_cleanup_session's error is "reason: detail".
        reason = (err or "").split(":", 1)[0].strip() or "unknown"
        if _is_render_transient_failure({"detail": err}):
            reason = "verification_unavailable"
        elif reason not in _VERIFY_TERMINAL_REASONS:
            reason = "unknown"
        return {"ok": False, "reason": reason, "detail": err}
    try:
        billing = await _gql_best_effort(
            client, _VERIFY_OWNER_BILLING_Q, {"ownerId": owner_id},
            token)
        if not isinstance(billing, dict) or not billing.get("owner"):
            return {"ok": False,
                    "reason": "verification_unavailable",
                    "detail": "liveness check could not read billing"}
        owner = billing["owner"]
        tier = owner.get("tier")
        fy2027 = ((owner.get("pricingSetting") or {})
                  .get("pricingFY2027Enabled"))
        plan = _render_plan_name(tier, fy2027)
        if not plan:
            plan = _TIER_PLAN.get(tier) if tier else None
        brand = owner.get("cardBrand")
        last4 = owner.get("cardLast4")
        pm = None
        if brand or last4:
            pm = (f"{brand or 'Card'} •••• {last4}" if last4
                  else f"{brand or 'Card'}")
        return {"ok": True, "plan": plan, "tier": tier,
                "payment_method": pm,
                "billing_status": owner.get("billingStatus"),
                "pay_method": owner.get("hasActivePaymentMethod")}
    finally:
        try:
            await client.aclose()
        except Exception:
            pass


async def verify_render_account_requests(
        email: str, password: str, http_client=None,
        on_progress=None, max_attempts: int = 3,
        backoff_seconds=(2.0, 4.0)) -> dict:
    """Verify a Render account via the dashboard's GraphQL API (no
    browser): signIn -> whoami, through the proxy. Same retry policy
    as the transfer (3 attempts total, small backoff). `http_client`
    is injectable for tests; otherwise one is built with the proxy.
    Returns the verify result with "path": "requests" — the caller
    (verify_render_account) falls back to the browser only when
    this fails for a non-credential reason. The stored password is
    only ever sent to Render's GraphQL endpoint — never logged,
    never returned.

    A transient/environment failure (rate limit, network, proxy,
    429, 5xx, timeout) is reported as reason
    "verification_unavailable" (the original reason is kept in
    transient_reason and the detail keeps the original wording,
    e.g. "rate limited") — it is NOT the account's fault, and
    every guard (add / recheck / bulk / pre-transfer) must treat
    it as "retry later", never as a bad account."""
    own_client = http_client is None
    client = http_client
    attempts = 0
    last = {"ok": False, "reason": "unknown",
            "detail": "no attempt ran"}
    try:
        if client is None:
            import httpx
            client = httpx.AsyncClient(
                proxy=_render_httpx_proxy(), timeout=30.0)
        for attempt in range(1, max_attempts + 1):
            attempts = attempt
            try:
                result = await _verify_requests_attempt(
                    client, email, password, on_progress)
            except Exception as exc:
                result = {"ok": False, "reason": "network_error",
                          "detail": f"{type(exc).__name__}: "
                                    f"{str(exc)[:200]}"}
            if result.get("ok"):
                result["path"] = "requests"
                result["attempts"] = attempts
                log.info("render verify (requests): succeeded on "
                         "attempt %d/%d", attempts, max_attempts)
                return result
            last = result
            log.warning("render verify (requests): attempt %d/%d "
                        "failed: %s — %s", attempt, max_attempts,
                        result.get("reason"),
                        (result.get("detail") or "")[:120])
            if attempt < max_attempts:
                delay = 0
                if _is_render_transient_failure(last):
                    # Rate limit / network: use the LONG backoff
                    # (5s, 15s, 45s) — retrying after 2s only makes
                    # the limit worse. (_gql_post already retried
                    # the individual call; this waits out the
                    # limit window before the next full attempt.)
                    _rl = RENDER_RATE_LIMIT_BACKOFF_SECONDS
                    delay = (_rl[min(attempt - 1, len(_rl) - 1)]
                             if _rl else 0)
                elif backoff_seconds:
                    delay = backoff_seconds[min(
                        attempt - 1, len(backoff_seconds) - 1)]
                if delay:
                    await asyncio.sleep(delay)
        last = dict(last)
        # A transient/environment failure (rate limit, network,
        # proxy, 429, 5xx, timeout) is NOT the account's fault:
        # report it as verification_unavailable so every guard
        # (add / recheck / bulk / pre-transfer) treats it as
        # "retry later" instead of pulling the account from stock.
        # The original reason is kept in transient_reason and the
        # detail keeps the original wording ("rate limited").
        if _is_render_transient_failure(last):
            last["transient_reason"] = last.get("reason")
            last["reason"] = "verification_unavailable"
        last["path"] = "requests"
        last["attempts"] = attempts
        return last
    finally:
        if own_client and client is not None:
            try:
                await client.aclose()
            except Exception:
                pass


async def verify_render_account(email: str, password: str,
                                driver: BrowserDriver | None = None,
                                on_progress=None,
                                capture_path: str | None = None,
                                details_path: str | None = None,
                                http_client=None,
                                max_attempts: int = 3,
                                backoff_seconds=(2.0, 4.0)) -> dict:
    """Verify a Render account — REQUESTS FIRST (the user: "we said
    REQUESTS"). The dashboard GraphQL API (signIn -> whoami) proves
    the login works and reads the real identity/tier/workspace/2FA
    state, with NO browser. Returns {"ok": True, "record": <full
    verification record — every field in RENDER_VERIFICATION_FIELDS,
    "—" when unfetchable>, "plan", "credits", "services": [...],
    "warnings": [...], "checked_at": ..., "path": "requests"} on
    success, or {"ok": False, "reason": ..., "detail": ...}.

    BROWSER is ONLY the last-resort fallback: if requests fails for
    a NON-credential reason (network / Render unreachable) AND a
    browser can be launched, the dashboard is read in the browser
    (which also fills plan/credits/services and takes the dashboard
    screenshot). If requests fails AND no browser is available, the
    result is {"ok": False, "reason": "verification_unavailable"}
    — the environment failed, NOT the login — and the caller must
    NOT reject the account as bad credentials. A credential failure
    (wrong_password / two_factor / captcha / suspended /
    account_mismatch) returns immediately with no browser attempt:
    the browser would fail identically.

    Pass driver=<BrowserDriver> to skip requests and use the browser
    directly (the old behaviour; tests do this). `http_client` is
    injectable for tests; production callers pass neither. The
    password is only ever sent to Render — never logged, never
    returned. On the requests path there is no dashboard screenshot
    (capture_path stays None); the all-fields details image IS
    generated (PIL, no browser needed)."""
    if driver is not None:
        # Explicit browser driver: the old browser-only path.
        result = await _verify_render_account_browser(
            email, password, driver, on_progress,
            capture_path, details_path)
        result["path"] = "browser"
        return result
    if on_progress is not None:
        await on_progress("verifying via the Render API…")
    req = await verify_render_account_requests(
        email, password, http_client=http_client,
        on_progress=on_progress, max_attempts=max_attempts,
        backoff_seconds=backoff_seconds)
    if req.get("ok"):
        # The details image (every field) needs no browser — the
        # admin still gets a visual proof even on the requests path.
        if details_path:
            image = render_verification_image(req["record"],
                                              details_path)
            if image:
                req["record"]["details_path"] = image
                req["details_path"] = image
        return req
    reason = req.get("reason")
    if reason in _VERIFY_TERMINAL_REASONS:
        # The credentials themselves are bad — the browser would
        # fail the same way. Do not waste a browser attempt.
        return req
    log.warning("render verify: requests path failed after %d "
                "attempts (%s) — trying the browser fallback",
                req.get("attempts"), reason)
    if on_progress is not None:
        try:
            await on_progress("the quick check failed — retrying in "
                              "the browser…")
        except Exception:
            pass
    try:
        browser_result = await _verify_render_account_browser(
            email, password, None, on_progress,
            capture_path, details_path)
    except BrowserUnavailableError as exc:
        browser_result = {"ok": False, "reason": "browser_unavailable",
                          "detail": str(exc)}
    except Exception as exc:
        browser_result = {"ok": False, "reason": "unknown",
                          "detail": str(exc)}
    if not browser_result.get("ok"):
        if browser_result.get("reason") in _VERIFY_TERMINAL_REASONS:
            # The browser PROVED a credential failure (the login
            # page itself rejected the credentials) — report it as
            # an account failure, not an environment failure.
            browser_result["path"] = "browser"
            browser_result["requests_attempts"] = req.get("attempts")
            browser_result["requests_error"] = reason
            return browser_result
        # Both paths failed WITHOUT proving a credential failure:
        # the environment failed (Render unreachable / rate
        # limited / proxy down / no browser). The login was NOT
        # blamed — the caller must NOT reject the account as bad
        # credentials. (Order #11: the browser fallback failed
        # with a proxy error and the "unknown" reason was treated
        # as an account failure — that is the bug this fixes.)
        _browser_detail = (browser_result.get("detail") or "").strip()
        _browser_part = browser_result.get("reason") or "unknown"
        if _browser_detail:
            _browser_part += f": {_browser_detail[:200]}"
        return {"ok": False, "reason": "verification_unavailable",
                "detail": f"could not reach Render to verify this "
                          f"account (requests failed: {reason}; "
                          f"browser failed: {_browser_part}). "
                          f"Retry later — the login was NOT blamed.",
                "path": "requests+browser",
                "requests_attempts": req.get("attempts"),
                "requests_error": reason}
    browser_result["path"] = "browser"
    browser_result["requests_attempts"] = req.get("attempts")
    browser_result["requests_error"] = reason
    return browser_result


def parse_single_credential(text: str):
    """Parse ONE credential from a single admin message for the
    add-account flow: `email:password` (split on the FIRST colon —
    the password may itself contain colons), `email password`
    (space-separated), or a bare email (the password comes next).
    Returns (email, password) with password None for a bare email,
    or (None, None) when the text is not a usable credential (the
    caller rejects it and names the accepted formats). The admin's
    standard paste is `email:password` in one message — the flow
    must accept it, not reject it as "not an email"."""
    parsed = parse_render_accounts(text or "")
    if len(parsed["accounts"]) == 1:
        return parsed["accounts"][0]
    email = (text or "").strip()
    # A bare email has NO colon in it at all ("user@x.com:" is a
    # credential with an empty password, not an email).
    if re.match(r"^[^@\s:]+@[^@\s:]+\.[^@\s:]+$", email):
        return email, None
    return None, None


def parse_render_accounts(text: str) -> dict:
    """Parse bulk-add input: one `email:password` per line (or
    `email password` separated by whitespace). Returns
    {"accounts": [(email, password), ...], "skipped": [line_no, ...]}.

    Lines starting with '#' and blank lines are ignored. The split
    is on the FIRST ':' (or the first whitespace run) so a password
    may itself contain ':'. Bad lines are reported by NUMBER only —
    their content (which may contain a password) is never echoed."""
    accounts = []
    skipped = []
    for line_no, raw in enumerate((text or "").splitlines(), start=1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        email = password = None
        if ":" in line:
            email, password = line.split(":", 1)
        else:
            parts = line.split(None, 1)
            if len(parts) == 2:
                email, password = parts
        email = (email or "").strip()
        password = (password or "").strip()
        if not email or not password or "@" not in email \
                or any(c.isspace() for c in email):
            skipped.append(line_no)
            continue
        accounts.append((email, password))
    return {"accounts": accounts, "skipped": skipped}


# --- Verification record: the full field spec -------------------------------
# Every field a Render account dump can carry. The record ALWAYS has
# all of these keys (missing/unfetchable -> None, rendered as "—"),
# so a new field shows up in the capture, the admin message and the
# buyer proof automatically. Keys are the record's field names; the
# label is what the admin/buyer sees.
RENDER_VERIFICATION_FIELDS = [
    ("billing_status", "Billing status"),
    ("plan", "Plan"),
    ("tier", "Tier"),
    ("payment_method", "Payment method"),
    ("pay_method", "Payment method on file"),
    ("unbilled_charges_count", "Unbilled charges (count)"),
    ("unbilled_charges_amount", "Unbilled charges (amount)"),
    ("unbilled_invoice_status", "Unbilled invoice status"),
    ("user_id", "User ID"),
    ("name", "Name"),
    ("workspace_name", "Workspace name"),
    ("workspace_email", "Workspace email"),
    ("role", "Role"),
    ("org_id", "Org ID"),
    ("owner_id", "Owner ID"),
    ("billing_country", "Billing country"),
    ("balance", "Balance"),
    ("bandwidth_used_mb", "Bandwidth used (MB)"),
    ("bandwidth_total_mb", "Bandwidth total (MB)"),
    ("runtime_used", "Runtime used"),
    ("runtime_total", "Runtime total"),
    ("services_used", "Services used"),
    ("services_limit", "Services limit"),
    ("domains_used", "Domains used"),
    ("domains_total", "Domains total"),
    ("svc_total", "Services total"),
    ("svc_active", "Services active"),
    ("svc_suspended", "Services suspended"),
    ("svc_names", "Service names"),
    ("databases", "Databases"),
    ("redises", "Redis instances"),
    ("workflow_services", "Workflow services"),
    ("api_keys_count", "API keys"),
    ("hipaa", "HIPAA"),
    ("otp_status", "OTP / 2FA"),
    ("account_created", "Account created"),
    ("token_expiry", "Token expiry"),
    ("credits", "Credits"),
    ("services", "Services (detail)"),
    ("deploy_count", "Deploy count"),
    ("env_vars_count", "Env vars count"),
    ("custom_domains", "Custom domains"),
    ("team_members", "Team members"),
    ("warnings", "Warnings"),
]

# Raw IDs that must never be shown pre-purchase: the buyer proof
# masks them (and hides the workspace email entirely) until the
# account is paid for and transferred.
_SENSITIVE_ID_FIELDS = ("user_id", "org_id", "owner_id")


def empty_verification_record() -> dict:
    """A verification record with every field present, all None."""
    record = {key: None for key, _label in RENDER_VERIFICATION_FIELDS}
    record["checked_at"] = None
    record["capture_path"] = None
    record["details_path"] = None
    return record


def _search(patterns, text: str):
    """First regex match's group(1) over the given patterns, or None."""
    for pattern in patterns:
        match = re.search(pattern, text or "", re.IGNORECASE)
        if match:
            value = (match.group(1) or "").strip()
            if value:
                return value
    return None


def parse_render_account_text(account_text: str, billing_text: str,
                              dash_text: str) -> dict:
    """Extract every fetchable verification field from the visible
    dashboard text (account page + billing page + dashboard home).
    Anything the pages do not show stays None — rendered as "—",
    never silently omitted. Only the card brand + last 4 are ever
    kept from a payment method (never a full card number)."""
    record = empty_verification_record()
    combined = "\n".join(t for t in (account_text, billing_text,
                                     dash_text) if t)
    account = account_text or ""
    billing = billing_text or ""

    record["billing_status"] = _search(
        [r"billing status[:\s]+([A-Za-z]+)",
         r"account status[:\s]+([A-Za-z]+)"], combined)
    # The plan NAME as the dashboard itself shows it on the
    # billing page ("Current Plan" card) — Professional, Pro,
    # Organization, Scale, Hobby, Enterprise, Free. "Professional"
    # is listed before "Pro" so the longer name wins. This is an
    # EXPLICIT dashboard name (plan_source "dashboard"): the
    # requests supplement never overwrites it with a tier
    # derivation, even when it disagrees with the tier.
    record["plan"] = _search(
        [r"\b(Enterprise|Professional|Organization|Hobby|Free|"
         r"Pro|Scale)\s+plan\b",
         r"plan[:\s]+(Enterprise|Professional|Organization|Hobby|"
         r"Free|Pro|Scale)\b",
         r"current plan[:\s\n]+(Enterprise|Professional|"
         r"Organization|Hobby|Free|Pro|Scale)\b"], combined)
    if record["plan"]:
        record["plan_source"] = "dashboard"
    record["tier"] = _search(
        [r"\b(TIER\d+)\b", r"tier[:\s]+([A-Za-z0-9_-]+)"], combined)
    # Payment method: brand + masked last 4 only.
    brand = _search(
        [r"\b(Visa|Mastercard|MasterCard|Amex|American Express|Discover)\b"],
        billing)
    last4 = _search(
        [r"ending in[:\s]*(\d{4})",
         r"\b(?:Visa|Mastercard|MasterCard|Amex|American Express|Discover)"
         r"[^\d]{0,20}(\d{4})\b"], billing)
    if brand or last4:
        record["payment_method"] = (
            f"{brand or 'Card'} •••• {last4}" if last4
            else f"{brand or 'Card'}")
        # A card on the billing page means Render has an active
        # payment method on file.
        record["pay_method"] = True
    elif re.search(r"no payment method|add a payment method|"
                   r"no card on file", billing, re.IGNORECASE):
        # _search cannot be used here: it reads match.group(1)
        # and these patterns have no capture group (IndexError).
        record["pay_method"] = False
    unbilled = _search(
        [r"unbilled charges?[:\s]+(\$[\d,]+\.\d{2})",
         r"unbilled[:\s]+(\$[\d,]+\.\d{2})"], billing)
    if unbilled:
        record["unbilled_charges_amount"] = unbilled
    count = _search(
        [r"unbilled charges?[^(\n]*\(\s*(\d+)"], billing)
    if count:
        record["unbilled_charges_count"] = int(count)
    record["user_id"] = _search(
        [r"user[ _-]?id[:\s]+([A-Za-z0-9_-]+)"], combined)
    record["name"] = _search(
        [r"(?:account\s+)?name[:\s]+([^\n]{1,60})"], account)
    record["workspace_name"] = _search(
        [r"workspace(?:\s+name)?[:\s]+([^\n]{1,60})"], combined)
    record["workspace_email"] = _search(
        [r"workspace[ _-]?email[:\s]+([^\s\n]+@[^\s\n]+)"], combined)
    record["role"] = _search(
        [r"\brole[:\s]+([A-Za-z]+)", r"\b(ADMIN|MEMBER|OWNER)\b"], combined)
    record["org_id"] = _search(
        [r"(?:org|organization)[ _-]?id[:\s]+([A-Za-z0-9_-]+)"], combined)
    record["owner_id"] = _search(
        [r"owner[ _-]?id[:\s]+([A-Za-z0-9_-]+)"], combined)
    record["billing_country"] = _search(
        [r"billing country[:\s]+([^\n]{1,60})",
         r"country[:\s]+([^\n]{1,60})"], billing)
    record["balance"] = _search(
        [r"balance[:\s]+(-?\$[\d,]+\.\d{2})"], billing)
    bw = re.search(
        r"bandwidth[^\d]*([\d,]+(?:\.\d+)?)\s*MB[^\d]*([\d,]+(?:\.\d+)?)\s*MB",
        combined, re.IGNORECASE)
    if bw:
        record["bandwidth_used_mb"] = bw.group(1).replace(",", "")
        record["bandwidth_total_mb"] = bw.group(2).replace(",", "")
    rt = re.search(
        r"runtime[^\d]*([\d,]+(?:\.\d+)?)\s*(?:h|hours?)[^\d]*"
        r"([\d,]+(?:\.\d+)?)\s*(?:h|hours?)",
        combined, re.IGNORECASE)
    if rt:
        record["runtime_used"] = rt.group(1).replace(",", "")
        record["runtime_total"] = rt.group(2).replace(",", "")
    sv = re.search(
        r"services[^\d]*(\d+)\s*/\s*(\d+)", combined, re.IGNORECASE)
    if sv:
        record["services_used"] = int(sv.group(1))
        record["services_limit"] = int(sv.group(2))
    dm = re.search(
        r"domains[^\d]*(\d+)\s*/\s*(\d+)", combined, re.IGNORECASE)
    if dm:
        record["domains_used"] = int(dm.group(1))
        record["domains_total"] = int(dm.group(2))
    services = _parse_services(dash_text or "")
    record["services"] = services
    record["svc_names"] = [s.split("—")[0].strip().split(" - ")[0].strip()
                           for s in services] or None
    record["svc_total"] = len(services) or None
    record["svc_active"] = sum(
        1 for s in services if "live" in s.lower()) or None
    record["svc_suspended"] = sum(
        1 for s in services if "suspended" in s.lower()) or None
    record["credits"] = _search(
        [r"credits? remaining[:\s]+(\$[\d,]+\.\d{2})",
         r"(\$[\d,]+\.\d{2})\s+credits?"], billing)
    record["hipaa"] = _search(
        [r"hipaa[:\s]+([A-Za-z]+)", r"\b(hipaa (?:enabled|disabled))\b"],
        combined)
    record["otp_status"] = _search(
        [r"two-factor authentication[:\s]+(enabled|disabled)",
         r"(?:two-factor|2fa|otp)[:\s]+([A-Za-z]+)"],
        combined)
    record["account_created"] = _search(
        [r"account created[:\s]+([^\n]{1,40})",
         r"created[:\s]+(\d{4}-\d{2}-\d{2}[^\n]{0,20})"], combined)
    record["token_expiry"] = _search(
        [r"token expir\w*[:\s]+([^\n]{1,40})",
         r"expires[:\s]+(\d{4}-\d{2}-\d{2}[^\n]{0,20})"], combined)
    deploys = _search([r"(\d+)\s+deploys?\b"], dash_text or "")
    if deploys:
        record["deploy_count"] = int(deploys)
    env_vars = _search([r"(\d+)\s+env(?:ironment)? vars?\b"], combined)
    if env_vars:
        record["env_vars_count"] = int(env_vars)
    domains = _search([r"custom domains?[:\s]+([^\n]{1,120})"], combined)
    if domains:
        record["custom_domains"] = domains
    members = _search(
        [r"team members?[:\s]+(\d+)", r"(\d+)\s+members?\b"], combined)
    if members:
        record["team_members"] = int(members)
    return record


def _format_record_value(key: str, value, masked: bool = False) -> str:
    """One field's display value. None/empty -> "—" (checked, not
    missing). Masked mode hides the workspace email entirely and
    shortens raw IDs."""
    if value is None or value == "" or value == []:
        return "—"
    if isinstance(value, bool):
        # pay_method (hasActivePaymentMethod) renders as Yes/No.
        return "Yes" if value else "No"
    if masked and key == "workspace_email":
        return "hidden until purchase"
    if masked and key in _SENSITIVE_ID_FIELDS:
        text = str(value)
        if len(text) > 7:
            return f"{text[:3]}••••{text[-4:]}"
        return "••••"
    if isinstance(value, list):
        return "; ".join(str(v) for v in value) if value else "—"
    return str(value)


def render_verification_text(record: dict, masked: bool = False) -> str:
    """The full verification record as text — every field, in spec
    order, "—" when unfetchable. `masked=True` is the pre-purchase
    buyer proof (workspace email hidden, raw IDs shortened)."""
    record = record or {}
    lines = []
    for key, label in RENDER_VERIFICATION_FIELDS:
        lines.append(f"{label}: "
                     f"{_format_record_value(key, record.get(key), masked)}")
    return "\n".join(lines)


def render_verification_image(record: dict, path: str) -> str | None:
    """A details image for the verification record (the Render
    equivalent of the Telegram info.png): every field as a row, so
    the capture SHOWS all of it even when the dashboard screenshot
    does not. Returns the path on success, None on failure."""
    try:
        from PIL import Image, ImageDraw, ImageFont
    except ImportError:
        return None
    try:
        rows = [(label, _format_record_value(key, (record or {}).get(key)))
                for key, label in RENDER_VERIFICATION_FIELDS]
        try:
            font = ImageFont.truetype(
                "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf", 20)
            font_b = ImageFont.truetype(
                "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf", 20)
            font_h = ImageFont.truetype(
                "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf", 26)
        except Exception:
            font = ImageFont.load_default()
            font_b = font
            font_h = font
        width = 900
        row_h = 34
        height = 90 + row_h * len(rows) + 20
        img = Image.new("RGB", (width, height), (24, 24, 28))
        draw = ImageDraw.Draw(img)
        draw.text((24, 24), "Render account — verification",
                  fill=(255, 255, 255), font=font_h)
        checked = (record or {}).get("checked_at") or "—"
        draw.text((24, 58), f"Checked: {checked}",
                  fill=(150, 150, 160), font=font)
        y = 96
        for label, value in rows:
            draw.text((24, y), label, fill=(140, 180, 255), font=font_b)
            draw.text((330, y), str(value)[:60],
                      fill=(235, 235, 235), font=font)
            y += row_h
        os.makedirs(os.path.dirname(os.path.abspath(path)) or ".",
                    exist_ok=True)
        img.save(path, "PNG")
        return path if os.path.exists(path) else None
    except Exception as exc:
        log.warning("Render verification image failed: %s", exc)
        return None


def _parse_services(dash_text: str) -> list:
    """Service names + types from the dashboard text. Best-effort:
    each non-empty line that looks like a service entry (a name
    followed by a known type/status word) is kept. A dashboard with
    no services yields []."""
    services = []
    if not dash_text:
        return services
    type_words = ("web service", "static site", "background worker",
                  "cron job", "private service", "postgres", "redis",
                  "key value")
    status_words = ("live", "suspended", "deploys", "deploy failed",
                    "build failed")
    for line in dash_text.splitlines():
        line = line.strip()
        if len(line) < 3 or len(line) > 80:
            continue
        low = line.lower()
        # Count summaries ("12 deploys", "5 env vars") are not
        # services: a line starting with a number only counts when
        # it also names a service type.
        if re.match(r"^\d+\s", line) and not any(
                t in low for t in type_words):
            continue
        if any(t in low for t in type_words) or \
                any(s in low for s in status_words):
            services.append(line)
    return services[:20]


# --- Transfer ----------------------------------------------------------------
# --- Render transfer via requests (GraphQL, no browser) -------------------
# Reverse-engineered from the dashboard JS (UserSettings + auth
# chunks) and verified LIVE against the endpoint 2026-12-06 with
# unauthenticated probes: signIn answers with a credential error
# for bad creds (the document parses, the field exists), whoami and
# canChangeEmail answer 401 Unauthorized (same), updateUserProfile
# validates the same way. The dashboard calls the email-change
# mutation with variables {newEmail: "<new address>"} (UserSettings
# Profile component); after submit Render sends the confirmation
# email to the NEW address and the buyer confirms it (verifyEmail)
# — exactly like the browser flow.
RENDER_GQL_URL = "https://api.render.com/graphql"

_SIGNIN_MUT = """mutation signIn($email: String!, $password: String!) {
  signIn(email: $email, password: $password) {
    idToken expiresAt user { id email } workspaces { id }
  }
}"""
_WHOAMI_Q = """query whoami {
  whoami { idToken expiresAt user { id email } workspaces { id } }
}"""
_CAN_CHANGE_EMAIL_Q = """query canChangeEmail { canChangeEmail }"""

# The email-change mutation — CONFIRMED from the dashboard's own
# JS bundles (2026-12-06, user-*.js): the Account Settings page
# calls requestEmailReset(newEmail) to send the confirmation email
# to the NEW address. It returns a scalar (Boolean), NOT a user
# object — the old best-guess `changeEmail { id email }` was wrong
# on both the field name and the selection set (a scalar takes no
# sub-selections, so it failed validation every time). Takes
# variables {newEmail}. (Live-verified by the 9c576ed7 fix, 30/30.)
CHANGE_EMAIL_MUTATION = """mutation RequestEmailReset($newEmail: String!) {
  requestEmailReset(newEmail: $newEmail)
}"""


def _render_httpx_proxy() -> str | None:
    """The sandbox egress proxy as an httpx proxy URL (or None).
    Same env vars as render_proxy() — direct connections to
    render.com get reset/blocked, so the requests path goes through
    it too. NEVER log the returned URL: it carries the proxy
    password."""
    import urllib.parse

    proxy = render_proxy()
    if not proxy:
        return None
    server = proxy["server"]
    if proxy.get("username"):
        user = urllib.parse.quote(proxy["username"], safe="")
        pw = urllib.parse.quote(proxy.get("password") or "", safe="")
        scheme, rest = server.split("://", 1)
        return f"{scheme}://{user}:{pw}@{rest}"
    return server


def _gql_headers(id_token: str | None = None) -> dict:
    headers = {"Content-Type": "application/json",
               "Accept": "application/json",
               "User-Agent": ("Mozilla/5.0 (X11; Linux x86_64) "
                              "AppleWebKit/537.36 (KHTML, like Gecko) "
                              "Chrome/120.0 Safari/537.36"),
               "Origin": "https://dashboard.render.com",
               "Referer": "https://dashboard.render.com/account"}
    if id_token:
        headers["Authorization"] = "Bearer " + id_token
    return headers


def _gql_error_reason(payload) -> tuple:
    """(reason, detail) from a GraphQL error payload, or (None, "")
    when the payload has usable data. Never includes credentials."""
    errors = (payload or {}).get("errors") or []
    if not errors:
        return None, ""
    message = str((errors[0] or {}).get("message") or "")
    detail = message[:300]
    # The sign-in error message is itself a JSON string:
    # '{"password":"Your password is incorrect or this account
    # doesn’t exist."}'.
    try:
        inner = json.loads(message)
        if isinstance(inner, dict):
            # Check the message text for a specific failure FIRST:
            # the email-change mutation answers with e.g.
            # '{"email":"This email is associated with a different
            # Render account."}' — that is email_in_use (the buyer
            # must send a different email), NOT a wrong password.
            # Misclassifying it as wrong_password used to retry the
            # same doomed email 3x and fall back to the browser
            # (2026-12-07, orders 15/16). Only when no specific
            # failure is detected does an email/password field mean
            # wrong_password.
            for key in ("email", "password"):
                if key in inner:
                    detected = _detect_failure(str(inner[key]))
                    if detected:
                        return detected, str(inner[key])[:200]
                    return "wrong_password", str(inner[key])[:200]
    except Exception:
        pass
    reason = _detect_failure(message)
    if reason:
        return reason, detail
    if "unauthorized" in message.lower():
        return "unauthorized", detail
    if "validation failed" in message.lower():
        return "unknown_mutation", (
            "the email-change mutation did not validate against "
            "Render's GraphQL schema — its field name is unconfirmed "
            "(see CHANGE_EMAIL_MUTATION); the browser fallback runs")
    return "unknown", detail


# --- Rate-limit bypass (owner 2026-12-07: "bypass the rate limit
# 100%") ---------------------------------------------------------------
# Render rate-limits GraphQL calls / sign-ins from one IP when they
# burst, so this module (a) SPACES calls out, (b) RETRIES a rate
# limit with exponential backoff instead of failing fast, (c)
# REUSES a fresh verification instead of re-verifying (cache), and
# (d) BATCHES the supplement into fewer round-trips (see
# _VERIFY_SUPPLEMENT_BATCH_Q). All four are configurable via the
# module constants below; tests set the interval/backoff to 0.
RENDER_GQL_MIN_INTERVAL_SECONDS = 1.5
# Rate-limit handling: a rate-limited call is retried with
# exponential backoff up to 3 times (4 attempts, ~65s worst case)
# before giving up — the caller then marks the account "could not
# verify, retry later" and MOVES ON instead of hanging. A longer
# budget (5 retries / 180s backoff) made a bulk recheck hang for
# 30+ minutes on a heavily rate-limited Render (2026-12-07 01:48)
# — the recheck must complete and report, not stall on one call.
RENDER_RATE_LIMIT_BACKOFF_SECONDS = (5.0, 15.0, 45.0)
RENDER_RATE_LIMIT_MAX_RETRIES = 3
RENDER_VERIFY_CACHE_TTL_SECONDS = 600  # 10 minutes

_RENDER_GQL_LAST_CALL_AT = 0.0
_RENDER_GQL_THROTTLE_LOCK = None


def _render_throttle_lock():
    global _RENDER_GQL_THROTTLE_LOCK
    if _RENDER_GQL_THROTTLE_LOCK is None:
        _RENDER_GQL_THROTTLE_LOCK = asyncio.Lock()
    return _RENDER_GQL_THROTTLE_LOCK


async def _render_throttle():
    """Space GraphQL calls out: at least
    RENDER_GQL_MIN_INTERVAL_SECONDS between calls from this
    process, so a verify/cleanup/gate sequence never bursts.
    Tests set the interval to 0 (no delay)."""
    global _RENDER_GQL_LAST_CALL_AT
    interval = RENDER_GQL_MIN_INTERVAL_SECONDS
    if not interval or interval <= 0:
        return
    lock = _render_throttle_lock()
    async with lock:
        now = time.monotonic()
        wait = _RENDER_GQL_LAST_CALL_AT + interval - now
        if wait > 0:
            await asyncio.sleep(wait)
        _RENDER_GQL_LAST_CALL_AT = time.monotonic()


def _is_rate_limit_payload(payload) -> bool:
    """True when a GraphQL payload is a rate-limit rejection
    (errorCode rate_limited, or a "rate limited" / 429 message).
    Such a rejection means the request was refused BEFORE
    executing — retrying it is safe (nothing ran)."""
    errors = (payload or {}).get("errors") or []
    for err in errors:
        if not isinstance(err, dict):
            continue
        code = str(((err.get("extensions") or {}).get("code"))
                   or "").lower()
        msg = str(err.get("message") or "").lower()
        if "rate_limit" in code:
            return True
        if "rate limited" in msg or "rate_limited" in msg:
            return True
        if "too many requests" in msg or "429" in msg:
            return True
    return False


async def _gql_post(client, query: str, variables: dict,
                    id_token: str | None = None) -> dict:
    """POST one GraphQL document; returns the parsed JSON payload.
    Raises on transport errors, non-2xx, or a non-JSON response —
    the caller retries those. Rate-limit bypass: a rate-limited
    call (HTTP 429/5xx, or a GraphQL errorCode rate_limited /
    "rate limited" payload) is retried with exponential backoff
    (RENDER_RATE_LIMIT_BACKOFF_SECONDS, up to
    RENDER_RATE_LIMIT_MAX_RETRIES retries) BEFORE giving up — it
    never fails fast on the first rate limit. Every call is also
    spaced by the throttle (RENDER_GQL_MIN_INTERVAL_SECONDS)."""
    backoff = RENDER_RATE_LIMIT_BACKOFF_SECONDS
    max_retries = RENDER_RATE_LIMIT_MAX_RETRIES
    attempt = 0
    while True:
        await _render_throttle()
        resp = await client.post(
            RENDER_GQL_URL,
            json={"query": query, "variables": variables},
            headers=_gql_headers(id_token))
        if resp.status_code in (429, 502, 503, 504):
            if attempt < max_retries:
                delay = (backoff[min(attempt, len(backoff) - 1)]
                         if backoff else 0)
                log.warning("render GraphQL rate limited (HTTP %d) "
                            "— backing off %.0fs (attempt %d/%d)",
                            resp.status_code, delay, attempt + 1,
                            max_retries + 1)
                if delay:
                    await asyncio.sleep(delay)
                attempt += 1
                continue
            raise RuntimeError(f"GraphQL HTTP {resp.status_code}")
        if resp.status_code != 200:
            raise RuntimeError(f"GraphQL HTTP {resp.status_code}")
        payload = resp.json()
        if not isinstance(payload, dict):
            raise ValueError("GraphQL response is not a JSON object")
        if _is_rate_limit_payload(payload) and attempt < max_retries:
            delay = (backoff[min(attempt, len(backoff) - 1)]
                     if backoff else 0)
            log.warning("render GraphQL rate limited (payload) — "
                        "backing off %.0fs (attempt %d/%d)",
                        delay, attempt + 1, max_retries + 1)
            if delay:
                await asyncio.sleep(delay)
            attempt += 1
            continue
        return payload


async def _transfer_requests_attempt(client, account: dict,
                                     buyer_email: str,
                                     mutation_doc: str,
                                     on_progress=None) -> dict:
    """One requests attempt: signIn -> whoami -> canChangeEmail ->
    email-change mutation. Returns the result dict (ok or not).
    Raises on transport-level failures (the caller retries those
    too, as network_error)."""
    # 1. Sign in — a fresh idToken is also the re-auth for sudo
    # mode (the dashboard's needsReAuth / "Protected action" gate:
    # a fresh sign-in refreshes it).
    payload = await _gql_post(client, _SIGNIN_MUT, {
        "email": account["email"], "password": account["password"]})
    reason, detail = _gql_error_reason(payload)
    if reason:
        return {"ok": False, "reason": reason, "detail": detail}
    signin = (payload.get("data") or {}).get("signIn") or {}
    id_token = signin.get("idToken")
    if not id_token:
        return {"ok": False, "reason": "unauthorized",
                "detail": "sign-in returned no session token"}
    if on_progress is not None:
        await on_progress("transfer (requests) — signed in to Render…")
    # 2. whoami — confirm the login really is THIS account, not
    # some other account the stored credentials happen to open.
    payload = await _gql_post(client, _WHOAMI_Q, {}, id_token)
    reason, detail = _gql_error_reason(payload)
    if reason:
        return {"ok": False, "reason": reason, "detail": detail}
    me = (payload.get("data") or {}).get("whoami") or {}
    current = ((me.get("user") or {}).get("email") or "").strip().lower()
    if current and current != str(account["email"]).strip().lower():
        return {"ok": False, "reason": "account_mismatch",
                "detail": "the stored credentials log into a "
                          "different Render account"}
    if on_progress is not None:
        await on_progress("transfer (requests) — checking the email "
                          "can be changed…")
    # 3. canChangeEmail gate (same check the dashboard runs).
    payload = await _gql_post(client, _CAN_CHANGE_EMAIL_Q, {}, id_token)
    reason, detail = _gql_error_reason(payload)
    if reason:
        return {"ok": False, "reason": reason, "detail": detail}
    if (payload.get("data") or {}).get("canChangeEmail") is not True:
        return {"ok": False, "reason": "cannot_change_email",
                "detail": "Render says this account's email cannot "
                          "be changed right now"}
    # 4. The email-change mutation — Render sends the confirmation
    # email to the NEW address.
    payload = await _gql_post(client, mutation_doc,
                              {"newEmail": buyer_email}, id_token)
    reason, detail = _gql_error_reason(payload)
    if reason:
        return {"ok": False, "reason": reason, "detail": detail}
    if on_progress is not None:
        await on_progress("verification email sent to the buyer…")
    return {"ok": True, "status": "email_sent",
            "detail": "verification email sent to the buyer's inbox "
                      "(requests path)"}


async def transfer_render_account_requests(
        account: dict, buyer_email: str, http_client=None,
        on_progress=None, max_attempts: int = 3,
        backoff_seconds=(2.0, 4.0), mutation_doc: str | None = None
) -> dict:
    """Transfer a Render account via the dashboard's GraphQL API
    (no browser): signIn -> whoami -> canChangeEmail -> the
    email-change mutation, through the proxy.

    RETRY POLICY (the user's words: "if it fails, retry twice, and
    if it fails, use the browser"): on ANY failure of an attempt
    (network error, non-2xx, auth failure, unexpected response)
    the whole attempt is retried up to 2 more times (3 attempts
    total, small backoff between tries). Each attempt is logged
    (reason only, never credentials). `http_client` is injectable
    for tests (an httpx.AsyncClient); otherwise one is built with
    the proxy. `mutation_doc` overrides CHANGE_EMAIL_MUTATION.

    Returns {"ok": True, "status": "email_sent", "path":
    "requests", "attempts": n} or {"ok": False, "reason": ...,
    "detail": ..., "path": "requests", "attempts": n} — the caller
    (transfer_render_account) falls back to the browser on failure.
    The stored password is only ever sent to Render's GraphQL
    endpoint — never logged, never returned."""
    doc = mutation_doc or CHANGE_EMAIL_MUTATION
    own_client = http_client is None
    client = http_client
    attempts = 0
    last = {"ok": False, "reason": "unknown",
            "detail": "no attempt ran"}
    try:
        if client is None:
            import httpx
            client = httpx.AsyncClient(
                proxy=_render_httpx_proxy(), timeout=30.0)
        for attempt in range(1, max_attempts + 1):
            attempts = attempt
            try:
                result = await _transfer_requests_attempt(
                    client, account, buyer_email, doc, on_progress)
            except Exception as exc:
                result = {"ok": False, "reason": "network_error",
                          "detail": f"{type(exc).__name__}: "
                                    f"{str(exc)[:200]}"}
            if result.get("ok"):
                result["path"] = "requests"
                result["attempts"] = attempts
                log.info("render transfer (requests): succeeded on "
                         "attempt %d/%d", attempts, max_attempts)
                return result
            last = result
            log.warning("render transfer (requests): attempt %d/%d "
                        "failed: %s — %s", attempt, max_attempts,
                        result.get("reason"),
                        (result.get("detail") or "")[:120])
            if result.get("reason") in _NO_RETRY_REASONS:
                # NEVER retry this: the buyer's email already belongs
                # to another Render account ("This email is
                # associated with a different Render account.") and
                # the change can never complete to it. Retrying the
                # same email 3x and then falling back to the browser
                # would only waste time and send a confirmation email
                # whose link errors. Stop at attempt 1.
                log.warning("render transfer (requests): %s — not "
                            "retrying, the buyer must send a different "
                            "email", result.get("reason"))
                break
            if attempt < max_attempts:
                delay = 0
                if backoff_seconds:
                    delay = backoff_seconds[min(
                        attempt - 1, len(backoff_seconds) - 1)]
                if delay:
                    await asyncio.sleep(delay)
        last = dict(last)
        last["path"] = "requests"
        last["attempts"] = attempts
        return last
    finally:
        if own_client and client is not None:
            try:
                await client.aclose()
            except Exception:
                pass


async def _transfer_render_account_browser(
        account: dict, buyer_email: str,
        driver: BrowserDriver | None = None,
        on_progress=None) -> dict:
    """The browser transfer (the original path): log in with the
    account's stored credentials, open Account Settings, change the
    email to the buyer's email, confirm with the password again, and
    wait for Render to say the verification email was sent. The
    buyer then confirms via the email they receive and the account
    is theirs.

    Returns {"ok": True, "status": "email_sent"} or {"ok": False,
    "reason": ..., "detail": ...}. The stored password is only ever
    typed into Render's forms — never logged, never returned."""
    own_driver = driver is None
    driver = driver or make_driver()
    try:
        if on_progress is not None:
            await on_progress("transfer started — logging in to Render…")
        login = await _login_render(driver, account["email"],
                                    account["password"])
        if not login.get("ok"):
            return login
        if on_progress is not None:
            await on_progress("logged in — opening Account Settings…")
        await driver.goto(RENDER_ACCOUNT_URL)
        await asyncio.sleep(1)
        # Change the email to the buyer's email.
        await driver.fill_label("Email", buyer_email)
        try:
            await driver.click_button("Save")
        except Exception:
            await driver.click_button("Update")
        await asyncio.sleep(2)
        text = await driver.page_text()
        failure = _detect_failure(
            text, kinds=("email_in_use",) + _HARD_FAILURES)
        if failure == "email_in_use":
            return {"ok": False, "reason": "email_in_use",
                    "detail": "the buyer's email already has a Render "
                              "account (or is otherwise rejected)"}
        if failure:
            return {"ok": False, "reason": failure,
                    "detail": f"email change failed: {failure}"}
        # Render asks for the password again to confirm the change.
        if on_progress is not None:
            await on_progress("confirming the change with the password…")
        try:
            await driver.fill_label("Password", account["password"])
            try:
                await driver.click_button("Confirm")
            except Exception:
                await driver.click_button("Save")
        except Exception:
            pass  # no password prompt shown — the change may be done
        await asyncio.sleep(2)
        text = await driver.page_text()
        failure = _detect_failure(
            text, kinds=("email_in_use",) + _HARD_FAILURES)
        if failure:
            return {"ok": False, "reason": failure,
                    "detail": f"email change failed: {failure}"}
        sent = await driver.wait_for_text("verification", timeout=15)
        if not sent:
            # No explicit confirmation text — the change may still
            # have gone through; report it as uncertain, not failed.
            return {"ok": False, "reason": "unknown",
                    "detail": "the email was submitted but Render did "
                              "not confirm a verification email was sent"}
        if on_progress is not None:
            await on_progress("verification email sent to the buyer…")
        return {"ok": True, "status": "email_sent",
                "detail": "verification email sent to the buyer's inbox"}
    except BrowserUnavailableError as exc:
        return {"ok": False, "reason": "browser_unavailable",
                "detail": str(exc)}
    except Exception as exc:
        net = _browser_net_error(exc)
        if net:
            return {"ok": False, "reason": "browser_unavailable",
                    "detail": net}
        return {"ok": False, "reason": "unknown", "detail": str(exc)}
    finally:
        if own_driver:
            await driver.close()


async def transfer_render_account(
        account: dict, buyer_email: str,
        driver: BrowserDriver | None = None,
        on_progress=None, http_client=None, max_attempts: int = 3,
        backoff_seconds=(2.0, 4.0), mutation_doc: str | None = None
) -> dict:
    """Transfer a Render account to the buyer's email.

    REQUESTS FIRST (the user's retry policy: "if it fails, retry
    twice, and if it fails, use the browser"): the dashboard
    GraphQL API (transfer_render_account_requests), up to 3
    attempts with a small backoff. If all requests attempts fail,
    fall back to the EXISTING browser automation (proxy) — never
    give up, never error out to the buyer until the browser path
    also fails. EXCEPTION: email_in_use (the buyer's email already
    belongs to another Render account) is NEVER retried and NEVER
    sent to the browser — the change can never complete to it, and
    the buyer must send a DIFFERENT email. The result carries
    "path": "requests" or "browser" (plus "requests_attempts" /
    "requests_error" when the browser ran after requests failed),
    so the log shows which path ultimately succeeded.

    The transfer only SUBMITS the email change — Render sends the
    confirmation email to the buyer, the buyer PASTES the link back
    into the chat (never clicks it), and confirm_render_email_change
    opens it authenticated and verifies by login. See
    verify_render_transfer.

    Pass driver=<BrowserDriver> (and no http_client) to skip
    requests and use the browser directly — the old behaviour
    (tests do this). `http_client` / `mutation_doc` are injectable
    for tests; production callers pass neither."""
    if http_client is None and driver is not None:
        # Explicit browser driver, no requests client: the old
        # browser-only path. No requests attempt is made.
        result = await _transfer_render_account_browser(
            account, buyer_email, driver, on_progress)
        result["path"] = "browser"
        return result
    req = await transfer_render_account_requests(
        account, buyer_email, http_client=http_client,
        on_progress=on_progress, max_attempts=max_attempts,
        backoff_seconds=backoff_seconds, mutation_doc=mutation_doc)
    if req.get("ok"):
        return req
    if req.get("reason") in _NO_RETRY_REASONS:
        # The buyer's email already belongs to another Render
        # account — the change can NEVER complete to it, in either
        # path. Do NOT fall back to the browser: it would fail the
        # same way (or worse, accept the submit and send a
        # confirmation email whose link errors). Return the failure
        # so the bot tells the buyer to send a DIFFERENT email.
        log.warning("render transfer: %s — no browser fallback, the "
                    "buyer must send a different email",
                    req.get("reason"))
        return req
    log.warning("render transfer: requests path failed after %d "
                "attempts (%s) — falling back to the browser",
                req.get("attempts"), req.get("reason"))
    if on_progress is not None:
        try:
            await on_progress("the quick transfer failed — retrying "
                              "in the browser…")
        except Exception:
            pass
    result = await _transfer_render_account_browser(
        account, buyer_email, driver, on_progress)
    if result.get("reason") == "browser_unavailable":
        # The browser never ran at all (it cannot reach the network
        # in this environment) — it is not the cause of the failure.
        # Report the REQUESTS failure (the real, fixable cause) and
        # note that the browser fallback was unavailable.
        merged = dict(req)
        merged["path"] = "requests"
        merged["browser_unavailable"] = (
            result.get("detail") or "")[:200]
        log.warning("render transfer: browser fallback unavailable "
                    "(%s) — reporting the requests failure (%s)",
                    (result.get("detail") or "")[:80],
                    req.get("reason"))
        return merged
    result["path"] = "browser"
    result["requests_error"] = req.get("reason")
    result["requests_attempts"] = req.get("attempts")
    return result


# --- Confirmation link: the buyer pastes it, the BOT clicks it ------------
# The corrected flow (user, 2026-12-06 ~18:00 IST): the buyer does NOT
# click the confirmation link. They PASTE it into the bot chat, and
# the bot opens it in an AUTHENTICATED session (logged in with the
# stored credentials) — a link opened while NOT logged in just
# redirects to the Render login page and does NOT complete the change.
# After opening it, the bot LOGS IN and reads the account's LIVE
# current email (verify_render_transfer) — never trusting that the
# link was clicked.
_RENDER_LINK_RE = re.compile(r"https?://[^\s\"'<>]+", re.IGNORECASE)


def extract_render_confirmation_link(text: str) -> str | None:
    """The first URL in the buyer's message that looks like a Render
    confirmation link: a render.com / dashboard.render.com URL
    carrying a token (or a verify/confirm path). Returns the URL, or
    None when the message holds no such link. The buyer pastes it —
    they must NOT click it; the bot opens it authenticated."""
    import urllib.parse

    for url in _RENDER_LINK_RE.findall(text or ""):
        url = url.rstrip(").,")
        try:
            parsed = urllib.parse.urlparse(url)
        except ValueError:
            continue
        host = (parsed.hostname or "").lower()
        if host != "render.com" and host != "dashboard.render.com" \
                and not host.endswith(".render.com"):
            continue
        haystack = (parsed.path + "?" + parsed.query).lower()
        if "token" in haystack or "verify" in haystack \
                or "confirm" in haystack:
            return url
    return None


def _link_token(link: str) -> str | None:
    """The confirmation token carried by a Render confirmation link
    (?token=...), or None."""
    import urllib.parse

    try:
        query = urllib.parse.parse_qs(
            urllib.parse.urlparse(link or "").query)
    except ValueError:
        return None
    values = query.get("token") or []
    return (values[0] or "").strip() or None


# The confirmation mutation — CONFIRMED from the dashboard's
# router code (2026-12-06): the /email-reset/confirm page calls
# resetEmail({token}) and reads data.resetEmail.email ("Email
# updated to …"). resetEmail returns a USER ({ id email }), NOT a
# session — the old selection set (idToken/expiresAt/workspaces,
# copied from verifyEmail) failed GraphQL validation with HTTP
# 422 on the live confirm (2026-12-06 18:30, transfer #2).
# (Live-verified by the 9c576ed7 fix, 30/30.)
_VERIFY_EMAIL_MUT = """mutation resetEmail($token: String!) {
  resetEmail(token: $token) {
    id email
  }
}"""

# The link itself is the problem (invalid/expired token) — retrying
# it or sending it to the browser changes nothing. The buyer gets
# the fallback credentials instead (see the bot's general failure
# fallback); the admin can send a fresh link if the buyer asks.
_CONFIRM_TERMINAL_REASONS = ("invalid_link", "link_expired")


def _confirm_link_error_reason(message: str) -> str:
    """The failure reason for a bad confirmation link, from
    Render's error text."""
    text = (message or "").lower()
    if "expir" in text:
        return "link_expired"
    if "invalid" in text or "not found" in text or "no longer valid" in text:
        return "invalid_link"
    if "already" in text:
        return "already_verified"
    return "unknown"


async def _confirm_requests_attempt(client, account: dict,
                                    buyer_email: str, link: str,
                                    on_progress=None) -> dict:
    """One requests confirmation attempt: signIn -> resetEmail
    (token from the pasted link) -> whoami (read the LIVE current
    email). Returns the result dict. Raises on transport failures
    (the caller retries those)."""
    token = _link_token(link)
    if not token:
        return {"ok": False, "reason": "invalid_link",
                "detail": "the pasted link carries no confirmation "
                          "token"}
    payload = await _gql_post(client, _SIGNIN_MUT, {
        "email": account["email"], "password": account["password"]})
    reason, detail = _gql_error_reason(payload)
    if reason:
        return {"ok": False, "reason": reason, "detail": detail}
    signin = (payload.get("data") or {}).get("signIn") or {}
    id_token = signin.get("idToken")
    if not id_token:
        return {"ok": False, "reason": "unauthorized",
                "detail": "sign-in returned no session token"}
    if on_progress is not None:
        await on_progress("confirming the link with Render…")
    payload = await _gql_post(client, _VERIFY_EMAIL_MUT,
                              {"token": token}, id_token)
    reason, detail = _gql_error_reason(payload)
    reset_reason = None
    reset_detail = ""
    if reason:
        # The reset failed — but the link may already have been
        # used (the buyer clicked it, or a previous confirm already
        # completed it and the token is spent). Do NOT fail yet:
        # the whoami check below reads the LIVE email and decides.
        # Keep the reason to report if the email is still the old
        # one. (Idempotent confirm: a second confirm of the same
        # link must verify, not fail, when the change already took
        # effect.)
        reset_reason = _confirm_link_error_reason(detail)
        reset_detail = detail
    elif (payload.get("data") or {}).get("resetEmail") is None \
            and (payload.get("errors") or []):
        reset_reason = "unknown"
        reset_detail = "resetEmail returned no user"
    # The login verification (step 6): read the LIVE current email.
    # whoami is the source of truth — it decides, not resetEmail.
    payload = await _gql_post(client, _WHOAMI_Q, {}, id_token)
    reason, detail = _gql_error_reason(payload)
    if reason:
        return {"ok": False, "reason": reason, "detail": detail}
    me = (payload.get("data") or {}).get("whoami") or {}
    current = ((me.get("user") or {}).get("email") or "").strip().lower()
    if current == (buyer_email or "").strip().lower():
        return {"ok": True, "status": "verified",
                "current_email": current, "path": "requests",
                "detail": "confirmation link opened authenticated; "
                          "the live account email is now the buyer's"}
    if reset_reason and reset_reason != "already_verified":
        return {"ok": False, "reason": reset_reason,
                "detail": reset_detail, "current_email": current or None}
    return {"ok": False, "reason": "not_verified",
            "detail": "the link was opened but the account email is "
                      "still the old one",
            "current_email": current or None}


async def confirm_render_email_change_requests(
        account: dict, buyer_email: str, link: str,
        http_client=None, on_progress=None, max_attempts: int = 3,
        backoff_seconds=(2.0, 4.0)) -> dict:
    """Confirm a Render email change via the dashboard's GraphQL API
    (no browser): signIn -> resetEmail(token) -> whoami. Same retry
    policy as the transfer (3 attempts), except a bad link
    (invalid/expired token) is never retried. Returns the result
    with "path": "requests"."""
    own_client = http_client is None
    client = http_client
    attempts = 0
    last = {"ok": False, "reason": "unknown",
            "detail": "no attempt ran"}
    try:
        if client is None:
            import httpx
            client = httpx.AsyncClient(
                proxy=_render_httpx_proxy(), timeout=30.0)
        for attempt in range(1, max_attempts + 1):
            attempts = attempt
            try:
                result = await _confirm_requests_attempt(
                    client, account, buyer_email, link, on_progress)
            except Exception as exc:
                result = {"ok": False, "reason": "network_error",
                          "detail": f"{type(exc).__name__}: "
                                    f"{str(exc)[:200]}"}
            if result.get("ok"):
                result["path"] = "requests"
                result["attempts"] = attempts
                log.info("render confirm (requests): succeeded on "
                         "attempt %d/%d", attempts, max_attempts)
                return result
            last = result
            log.warning("render confirm (requests): attempt %d/%d "
                        "failed: %s — %s", attempt, max_attempts,
                        result.get("reason"),
                        (result.get("detail") or "")[:120])
            if result.get("reason") in _CONFIRM_TERMINAL_REASONS:
                break  # a bad token never becomes good by retrying
            if attempt < max_attempts:
                delay = 0
                if backoff_seconds:
                    delay = backoff_seconds[min(
                        attempt - 1, len(backoff_seconds) - 1)]
                if delay:
                    await asyncio.sleep(delay)
        last = dict(last)
        last["path"] = "requests"
        last["attempts"] = attempts
        return last
    finally:
        if own_client and client is not None:
            try:
                await client.aclose()
            except Exception:
                pass


async def _confirm_render_browser(account: dict, buyer_email: str,
                                  link: str,
                                  driver: BrowserDriver | None = None,
                                  on_progress=None) -> dict:
    """The browser confirmation: log in with the account's stored
    credentials (the OLD email — still the login while the change is
    pending), open the pasted confirmation link in that
    AUTHENTICATED session, then read the account's LIVE current
    email from Account Settings. Returns {"ok": True, "status":
    "verified", "current_email": ...} or {"ok": False, "reason":
    <invalid_link|link_expired|not_verified|...>, "detail": ...}."""
    own_driver = driver is None
    driver = driver or make_driver()
    try:
        if on_progress is not None:
            await on_progress("confirming the link in the browser…")
        login = await _login_render(driver, account["email"],
                                    account["password"])
        if not login.get("ok"):
            return login
        await driver.goto(link)
        await asyncio.sleep(2)
        text = await driver.page_text() or ""
        low = text.lower()
        if "expir" in low:
            return {"ok": False, "reason": "link_expired",
                    "detail": "Render says the confirmation link "
                              "has expired"}
        if "invalid" in low or "not found" in low \
                or "error updating your email" in low:
            # The link is bad — but check the live email anyway:
            # the change may already have gone through (the buyer
            # may have clicked it themselves).
            pass
        # Step 6: read the LIVE current email (logged in).
        check = await check_render_email(account["email"],
                                         account["password"],
                                         driver=driver)
        if not check.get("ok"):
            # The old email no longer logs in — the change DID take
            # effect. Re-check with the BUYER's email.
            check = await check_render_email(buyer_email,
                                             account["password"],
                                             driver=driver)
        if not check.get("ok"):
            return {"ok": False, "reason": check.get("reason") or "unknown",
                    "detail": check.get("detail") or ""}
        current = (check.get("current_email") or "").strip().lower()
        if current == (buyer_email or "").strip().lower():
            return {"ok": True, "status": "verified",
                    "current_email": current, "path": "browser",
                    "detail": "confirmation link opened authenticated; "
                              "the live account email is now the buyer's"}
        if "invalid" in low or "not found" in low \
                or "error updating your email" in low:
            return {"ok": False, "reason": "invalid_link",
                    "detail": "Render rejected the confirmation link "
                              "and the account email is still the old one",
                    "current_email": current or None}
        return {"ok": False, "reason": "not_verified",
                "detail": "the link was opened but the account email "
                          "is still the old one",
                "current_email": current or None}
    except BrowserUnavailableError as exc:
        return {"ok": False, "reason": "browser_unavailable",
                "detail": str(exc)}
    except Exception as exc:
        net = _browser_net_error(exc)
        if net:
            return {"ok": False, "reason": "browser_unavailable",
                    "detail": net}
        return {"ok": False, "reason": "unknown", "detail": str(exc)}
    finally:
        if own_driver:
            await driver.close()


async def confirm_render_email_change(
        account: dict, buyer_email: str, link: str,
        driver: BrowserDriver | None = None,
        on_progress=None, http_client=None, max_attempts: int = 3,
        backoff_seconds=(2.0, 4.0)) -> dict:
    """Confirm a Render email change from the buyer's pasted link.

    REQUESTS FIRST: signIn -> resetEmail(token) -> whoami (the
    live-email read), up to 3 attempts. If requests fails for a
    non-link reason, fall back to the browser (login -> open the
    link authenticated -> read the live email). A bad link
    (invalid/expired token) is NEVER retried and NEVER sent to the
    browser — the token will not become valid. The result carries
    "path": "requests" or "browser" (plus "requests_attempts" /
    "requests_error" when the browser ran after requests failed).
    Pass driver=<BrowserDriver> (and no http_client) to use the
    browser directly."""
    if http_client is None and driver is not None:
        result = await _confirm_render_browser(
            account, buyer_email, link, driver, on_progress)
        result["path"] = "browser"
        return result
    req = await confirm_render_email_change_requests(
        account, buyer_email, link, http_client=http_client,
        on_progress=on_progress, max_attempts=max_attempts,
        backoff_seconds=backoff_seconds)
    if req.get("ok"):
        return req
    if req.get("reason") in _CONFIRM_TERMINAL_REASONS:
        log.warning("render confirm: %s — no browser fallback, the "
                    "link itself is bad", req.get("reason"))
        return req
    log.warning("render confirm: requests path failed after %d "
                "attempts (%s) — falling back to the browser",
                req.get("attempts"), req.get("reason"))
    if on_progress is not None:
        try:
            await on_progress("the quick confirmation failed — "
                              "retrying in the browser…")
        except Exception:
            pass
    result = await _confirm_render_browser(
        account, buyer_email, link, driver, on_progress)
    if result.get("reason") == "browser_unavailable":
        # The browser never ran at all (it cannot reach the network
        # in this environment) — it is not the cause of the failure.
        # Report the REQUESTS failure (the real, fixable cause) and
        # note that the browser fallback was unavailable.
        merged = dict(req)
        merged["path"] = "requests"
        merged["browser_unavailable"] = (
            result.get("detail") or "")[:200]
        log.warning("render confirm: browser fallback unavailable "
                    "(%s) — reporting the requests failure (%s)",
                    (result.get("detail") or "")[:80],
                    req.get("reason"))
        return merged
    result["path"] = "browser"
    result["requests_error"] = req.get("reason")
    result["requests_attempts"] = req.get("attempts")
    return result


async def verify_render_transfer(account: dict, buyer_email: str,
                                 driver: BrowserDriver | None = None,
                                 check_fn=None) -> dict:
    """Step 6 of the transfer, standalone: LOG IN and READ the
    account's LIVE current email — never trust that a confirmation
    link was clicked. The login email depends on whether the change
    took effect: once confirmed, the account's login IS the buyer's
    email (the old email stops working), so try the BUYER's email
    first; if that login fails (the change has not taken effect
    yet — the buyer email is not an account yet) log in with the
    OLD email and read what it shows.

    Returns {"verified": True, "current_email": ...} or
    {"verified": False, "current_email": ...} (the change has not
    taken effect — the live email is still the old one) or
    {"verified": False, "reason": ..., "detail": ...} when NEITHER
    login works (the OLD login's failure decides: a definitive
    failure means the account cannot be checked; a transient one
    means retry later — the new-email login failing is EXPECTED
    while the change is pending). `check_fn(email, password)` is
    the login+read primitive (default check_render_email, browser);
    injectable for tests. Used by the confirmation step and by the
    15-minute watcher."""
    if check_fn is None:
        async def check_fn(email, password):
            return await check_render_email(email, password,
                                            driver=driver)
    password = account["password"]
    old_email = account["email"]
    buyer = (buyer_email or "").strip()
    # 1. The BUYER's email first — this is the login once confirmed.
    try:
        new_result = await check_fn(buyer, password)
    except Exception as exc:
        new_result = {"ok": False, "reason": "unknown",
                      "detail": str(exc)[:200]}
    if new_result.get("ok"):
        current = (new_result.get("current_email") or "").strip().lower()
        if current == buyer.lower():
            return {"verified": True, "current_email": current}
        return {"verified": False, "current_email": current}
    # 2. The OLD email — the login while the change is pending.
    try:
        old_result = await check_fn(old_email, password)
    except Exception as exc:
        old_result = {"ok": False, "reason": "unknown",
                      "detail": str(exc)[:200]}
    if old_result.get("ok"):
        current = (old_result.get("current_email") or "").strip().lower()
        if current == buyer.lower():
            return {"verified": True, "current_email": current}
        return {"verified": False, "current_email": current}
    # Both logins failed: the OLD login's failure decides (the
    # new-email login failing is expected while pending).
    return {"verified": False,
            "reason": old_result.get("reason")
            or new_result.get("reason") or "unknown",
            "detail": old_result.get("detail")
            or new_result.get("detail") or ""}


# --- Email check + 15-minute verification watcher -------------------------
async def check_render_email(email: str, password: str,
                             driver: BrowserDriver | None = None) -> dict:
    """Read the account's CURRENT email from Account Settings
    (logged in through the proxy with the ORIGINAL credentials).

    Returns {"ok": True, "current_email": <the email shown>} or
    {"ok": False, "reason", "detail"}. The watcher compares this
    with the buyer's email: a match means the buyer clicked the
    Render confirmation link; the old address still showing means
    they did not. The password is only typed into the login form —

    never logged, never returned."""
    own_driver = driver is None
    driver = driver or make_driver()
    try:
        login = await _login_render(driver, email, password)
        if not login.get("ok"):
            return login
        await driver.goto(RENDER_ACCOUNT_URL)
        await asyncio.sleep(1)
        current = await driver.read_input_value("Email")
        if not current:
            text = await driver.page_text() or ""
            found = re.findall(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}",
                               text)
            # The account's own email is usually first on the page.
            current = found[0] if found else None
        if not current:
            return {"ok": False, "reason": "email_not_found",
                    "detail": "logged in but the current email could "
                              "not be read from Account Settings"}
        return {"ok": True, "current_email": current.strip()}
    except BrowserUnavailableError as exc:
        return {"ok": False, "reason": "browser_unavailable",
                "detail": str(exc)}
    except Exception as exc:
        return {"ok": False, "reason": "unknown", "detail": str(exc)}
    finally:
        if own_driver:
            await driver.close()


def _parse_ts(value) -> int | None:
    """ISO UTC ("2026-12-06T12:00:00Z") or unix int -> unix seconds."""
    if value is None:
        return None
    if isinstance(value, (int, float)):
        return int(value)
    try:
        import datetime
        return int(datetime.datetime.strptime(
            str(value), "%Y-%m-%dT%H:%M:%SZ").replace(
            tzinfo=datetime.timezone.utc).timestamp())
    except Exception:
        return None


# Definitive login failures: the check cannot succeed later either
# (wrong password, suspended, 2FA/captcha challenge) — the watcher
# treats these as "cannot verify" and delivers the fallback instead
# of retrying forever.
_DEFINITIVE_CHECK_FAILURES = ("wrong_password", "suspended", "two_factor",
                              "captcha")


class VerificationWatcher:
    """The 15-minute verification watcher (same pattern as the
    crypto PaymentWatcher: a background asyncio task polling the
    DB, never blocking the bot's handlers).

    After a transfer is initiated (verification email sent), the
    buyer has 15 minutes to PASTE the confirmation link into the
    bot chat (they do NOT click it — the bot opens it
    authenticated). Every poll, transfers sitting in status
    "email_sent" for longer than the window get checked with
    verify_render_transfer: log in with the BUYER's email first
    (the login once the change took effect), then the OLD email,
    and read the account's LIVE current email.
      - email now the BUYER's -> status "verified", buyer notified
        "transfer done, your new email is active".
      - email still the OLD one -> status "fallback_delivered": the
        buyer gets the OLD email + password (the original working
        credentials) so they can log in right away and change the
        email themselves later.
      - the check itself fails transiently (no browser, unknown) ->
        left for the next poll. A DEFINITIVE login failure
        (password changed / suspended / 2FA / captcha) -> the
        fallback path too, plus an admin notification.
      - a transient failure that keeps failing for longer than
        transient_escalation_seconds (2h) -> the fallback path too:
        without this cap a stuck transfer retried forever (transfer
        #4: 989 failed checks over ~19h, two browser logins per
        poll, adding Render rate-limit pressure).
    The outcome is recorded on the transfer row (verified /
    fallback_delivered). `check_fn(email, password)` is the
    login+read primitive, injectable for tests; the default is
    check_render_email (see verify_render_transfer)."""

    def __init__(self, db, bot, check_fn=None,
                 poll_interval: int = 60,
                 window_seconds: int = 15 * 60,
                 transient_escalation_seconds: int = 2 * 3600):
        self.db = db
        self.bot = bot
        self.check_fn = check_fn or check_render_email
        self.poll_interval = poll_interval
        self.window_seconds = window_seconds
        self.transient_escalation_seconds = transient_escalation_seconds
        self._running = False

    async def poll_once(self) -> dict:
        """One poll cycle. Returns {"verified": [...transfer ids...],
        "fallback": [...], "pending": n}."""
        import time as _time

        verified = []
        fallback = []
        now = int(_time.time())
        pending = self.db.list_render_transfers(status="email_sent")
        for transfer in pending:
            updated = _parse_ts(transfer.get("updated_at"))
            if updated is not None and now - updated < self.window_seconds:
                continue  # still inside the 15-minute window
            account = self.db.get_render_account(
                transfer["render_account_id"])
            order = self.db.get_order(transfer["order_id"])
            if account is None or order is None:
                continue
            buyer_id = _order_buyer_id(order)
            buyer_email = transfer["buyer_email"]
            try:
                verify = await verify_render_transfer(
                    account, buyer_email, check_fn=self.check_fn)
            except Exception as exc:
                log.warning("render email check failed for transfer %s: %s",
                            transfer["id"], exc)
                continue
            if verify.get("verified"):
                self.db.set_render_transfer_status(
                    transfer["id"], "verified",
                    "buyer sent the confirmation link; the bot "
                    "confirmed it and the live email is now the "
                    "buyer's",
                    verified=True)
                verified.append(transfer["id"])
                try:
                    await self.bot.send_message(
                        buyer_id,
                        "✅ Transfer done — your new email is now "
                        f"active on the Render account!\n\n"
                        f"Log into render.com with {buyer_email} "
                        "and your password. Enjoy!")
                except Exception as exc:
                    log.warning("could not notify buyer %s: %s",
                                buyer_id, exc)
                continue
            if verify.get("current_email") is not None:
                # The live email is still the OLD one — the buyer
                # never sent the confirmation link (or the link did
                # not take effect).
                await self._deliver_fallback(
                    transfer, account, order,
                    "the 15 minutes passed without the buyer sending "
                    "the confirmation link")
                fallback.append(transfer["id"])
                continue
            # The check itself failed (neither login worked).
            reason = verify.get("reason") or "unknown"
            if reason in _DEFINITIVE_CHECK_FAILURES:
                # The account can no longer be checked (password
                # changed / suspended / 2FA / captcha) — the buyer
                # still gets the original credentials, and the
                # admin is told exactly why.
                await self._deliver_fallback(
                    transfer, account, order,
                    f"the account could not be re-checked ({reason})")
                fallback.append(transfer["id"])
                try:
                    await self.bot.send_message(
                        self._admin_id(),
                        f"⚠️ Render transfer #{transfer['id']} could "
                        f"not be re-checked ({reason}: "
                        f"{verify.get('detail') or ''}) — the buyer "
                        "was given the original credentials as a "
                        "fallback. Check the account manually.")
                except Exception:
                    pass
            else:
                # Transient failure — but not forever. A check that
                # keeps failing for >2h means the account can no
                # longer be re-checked (transfer #4: 989 failed
                # checks over ~19h). Escalate to the fallback: the
                # buyer gets the original credentials and the admin
                # is told exactly why.
                age = (now - updated) \
                    if updated is not None else None
                if age is not None and \
                        age > self.transient_escalation_seconds:
                    hours = int(age // 3600)
                    await self._deliver_fallback(
                        transfer, account, order,
                        f"the account could not be re-checked for "
                        f"{hours}h ({reason})")
                    fallback.append(transfer["id"])
                    try:
                        await self.bot.send_message(
                            self._admin_id(),
                            f"⚠️ Render transfer #{transfer['id']} "
                            f"could not be re-checked for {hours}h "
                            f"({reason}: "
                            f"{verify.get('detail') or ''}) — the "
                            "buyer was given the original "
                            "credentials as a fallback. Check the "
                            "account manually.")
                    except Exception:
                        pass
                else:
                    log.warning(
                        "render email check for transfer %s failed "
                        "transiently (%s: %s) — retrying next poll",
                        transfer["id"], reason,
                        (verify.get("detail") or "")[:200])
        return {"verified": verified, "fallback": fallback,
                "pending": len(pending)}

    async def _deliver_fallback(self, transfer, account, order,
                                why: str) -> None:
        """15 minutes passed (or the account can no longer be
        checked): send the buyer the ORIGINAL working credentials
        so they can log in right away."""
        buyer_id = _order_buyer_id(order)
        self.db.set_render_transfer_status(
            transfer["id"], "fallback_delivered",
            f"not verified in time — original credentials sent ({why})",
            verified=False, fallback_delivered=True)
        try:
            await self.bot.send_message(
                buyer_id,
                "⏰ You didn't confirm in time — the 15 minutes "
                "passed without you sending the Render confirmation "
                "link, so the email change did not go through.\n\n"
                "Here are the ORIGINAL working credentials — log in "
                "with these right now and the account is yours:\n"
                f"Email: {account['email']}\n"
                f"Password: {account['password']}\n\n"
                "Log into render.com with the email + password above. "
                "You can change the email to your own later from "
                "Account Settings (Render will send you a new "
                "confirmation link).\n\n"
                f"Order #{order['id']}")
        except Exception as exc:
            log.warning("could not send fallback credentials to buyer "
                        "%s: %s", buyer_id, exc)

    def _admin_id(self):
        # Nexa config: OWNER_ID (else the lowest ADMIN_IDS entry).
        return _nexa_admin_id()

    async def check_transfer_now(self, transfer_id: int) -> dict:
        """On-demand check for ONE transfer (immediate, no waiting
        for the window): returns {"state": "verified"|"fallback"|
        "pending"|"not_found"|"not_waiting", ...}."""
        import time as _time

        transfer = None
        for row in self.db.list_render_transfers():
            if row["id"] == int(transfer_id):
                transfer = row
                break
        if transfer is None:
            return {"state": "not_found"}
        if transfer.get("status") != "email_sent":
            return {"state": "not_waiting", "transfer": transfer}
        # Temporarily treat the window as passed for this one check.
        old_window = self.window_seconds
        self.window_seconds = 0
        try:
            result = await self.poll_once()
        finally:
            self.window_seconds = old_window
        if transfer["id"] in result["verified"]:
            return {"state": "verified", "transfer": transfer}
        if transfer["id"] in result["fallback"]:
            return {"state": "fallback", "transfer": transfer}
        return {"state": "pending", "transfer": transfer}

    async def run_forever(self):
        """The background task the bot starts on launch: poll,
        sleep, never die on a failed poll."""
        import asyncio as _asyncio
        import time as _time

        self._running = True
        while self._running:
            try:
                await self.poll_once()
            except Exception as exc:
                log.warning("render verification watcher poll failed: %s",
                            exc)
            await _asyncio.sleep(self.poll_interval)

    def stop(self):
        self._running = False


# --- Shop helpers -------------------------------------------------------------
def render_price(account: dict, default: float) -> float:
    """Price for a Render account: the admin-set price, else the
    default (0.25)."""
    price = (account or {}).get("price")
    return float(price) if price is not None else float(default)


def render_is_valuable(account: dict) -> bool:
    """A Render account worth a custom price (flag it for the admin
    like the Telegram rule): a paid plan, or credits, or services
    running."""
    plan = str((account or {}).get("plan") or "").lower()
    if plan in ("hobby", "professional", "pro"):
        return True
    if (account or {}).get("credits"):
        return True
    services = (account or {}).get("services")
    if services:
        try:
            parsed = json.loads(services)
            if parsed:
                return True
        except Exception:
            return True
    return False


def render_shop_label(account: dict) -> str:
    """Shop-facing label: plan + service count. NEVER the email,
    NEVER the password."""
    plan = (account or {}).get("plan") or "Render"
    services = (account or {}).get("services")
    count = 0
    if services:
        try:
            count = len(json.loads(services))
        except Exception:
            count = 0
    label = f"Render — {plan} plan"
    if count:
        label += f" — {count} service{'s' if count != 1 else ''}"
    return label


def _load_record(account: dict):
    """The verification record dict for a Render account row (the
    JSON stored by set_render_verification), or None."""
    verification = (account or {}).get("verification")
    if not verification:
        return None
    try:
        record = json.loads(verification)
    except Exception:
        return None
    return record if isinstance(record, dict) else None


def render_buyer_proof(account: dict) -> str:
    """The verification record shown to the buyer BEFORE purchase —
    proof the account is real and working (the Render equivalent of
    the Telegram capture). EVERY field is shown, but the workspace
    email is hidden and raw IDs are shortened until the account is
    paid for."""
    record = _load_record(account)
    if not record:
        return "Not verified yet."
    checked = record.get("checked_at") or "—"
    return (f"✅ Verified: {checked}\n"
            + render_verification_text(record, masked=True))


def render_full_proof(account: dict) -> str:
    """The FULL verification record, unmasked — for the ADMIN and for
    the buyer AFTER payment (the transfer confirmation)."""
    record = _load_record(account)
    if not record:
        return "Not verified yet."
    checked = record.get("checked_at") or "—"
    return (f"✅ Verified: {checked}\n"
            + render_verification_text(record, masked=False))


def render_delivery_message(account: dict, buyer_email: str,
                            order_id: int) -> str:
    """The buyer's DELIVERY message for a Render account — sent
    AFTER the crypto payment confirmed, the buyer pasted the
    confirmation link, the bot opened it authenticated, and the bot
    LOGGED IN and verified the account's live email is now the
    buyer's (verify_render_transfer).

    AUTOMATIC, no admin confirmation: the admin already approved
    the account when it entered stock, so the transfer runs on its
    own the moment the buyer sends their email. The message gives
    the buyer EVERYTHING:
      - the transfer status: VERIFIED — the new email is now
        ACTIVE on the account (the bot checked it by logging in),
      - the NEW email + the account PASSWORD (same password as
        before — log in with the new email + this password right
        now),
      - the FULL account summary (plan, tier, billing, services,
        usage — every field from the verification spec, unmasked:
        the buyer has paid).
    NO confirmation-link instruction: the buyer already pasted the
    link and the bot confirmed it — there is nothing left for the
    buyer to click. Buyer-only: never send this to anyone but the
    buyer."""
    account = account or {}
    full = render_full_proof(account)
    password = account.get("password") or "—"
    return (
        f"✅ Transfer complete — {buyer_email} is now the email on "
        "your Render account!\n\n"
        "📬 Transfer status: verified — the bot logged in and "
        "confirmed the account's live email is now yours.\n\n"
        "🔐 Your login (works right now):\n"
        f"Email: {buyer_email}\n"
        f"Password: {password}\n\n"
        "Log into render.com with that email + password and the "
        "account is yours.\n\n"
        f"Order #{int(order_id)} — thank you!\n\n"
        f"{full}")


# --- Nexa flow helpers: admin add / bulk-add / buyer transfer ----------
# Importable helpers the wiring step (bot.py) calls from its
# handlers. They are bot-framework agnostic: `bot` only needs
# `await bot.send_message(chat_id, text)` and
# `await bot.send_photo(chat_id, photo=fileobj, caption=...)`;
# `db` is duck-typed (see DB CONTRACT below). Long work runs as
# asyncio tasks the caller creates (handle_*_add / handle_*_buyer_*
# create the task themselves and return it, so the bot never
# blocks for other users while a verification or transfer runs).
#
# DB CONTRACT (same method names/signatures as
# sellingdb_ref.SellingDB; the wiring step's store must provide
# them — the DDL is in accounts_schema.sql):
#   add_render_account(email, password, plan=None, price=None,
#                      status="verifying") -> dict row
#   get_render_account(id) -> dict | None
#   set_render_status(id, status) -> bool
#   set_render_verification(id, verification_json) -> bool
#   record_render_transfer(order_id, render_account_id, buyer_email,
#                          status="pending") -> dict row
#   list_render_transfers(order_id=None, status=None) -> [dict]
#   set_render_transfer_status(id, status, notes=None, verified=None,
#                              fallback_delivered=None) -> bool
#   get_order(id) -> dict | None        (order: id, buyer_id)
#   mark_order_delivered(id) -> bool    (optional — guarded)
#   get_render_order_awaiting_email(buyer_id) -> dict | None
#                                        (optional — guarded)
#   get_render_order_awaiting_link(buyer_id)
#       -> (order, transfer) | (None, None)   (optional — guarded)
# Optional: set_render_listing_fields(id, plan=None, credits=None,
#   services_json=None) — when present, the verified plan/credits/
#   services are written to the listing columns as well as the
#   verification JSON; when absent the verification JSON is the
#   source of truth.
#
# NO PLAN PROMPT (hard rule): none of these helpers ever asks the
# admin (or the buyer) for a plan — verification reads the real
# plan itself. The add ack says so explicitly.

RENDER_BULK_MAX = 100

RENDER_ADD_FORMATS = (
    "Send email:password in one message (e.g. you@example.com:secret)"
    " — or a bare email and then the password.")

_EMAIL_RE = re.compile(r"^[^@\s]+@[^@\s]+\.[^@\s]+$")


def render_add_ack_text(email: str, account_id) -> str:
    """The add acknowledgement: receipt confirmed, background
    verification started. It states the plan is read by the bot —
    it NEVER asks for one."""
    return (
        f"🎨 Got it — {email} + password received.\n\n"
        f"Render account #{account_id} — verifying it in the "
        "background now (logging into render.com…). I will read the "
        "real plan automatically — no need to tell me. I will tell "
        "you the real plan/credits/services when the check finishes. "
        "The account is NOT listed until it passes.")


def _store_listing_fields(db, account_id, result) -> None:
    """Write the verified plan/credits/services to the listing
    columns when the db offers set_render_listing_fields; a no-op
    otherwise (the verification JSON carries them)."""
    setter = getattr(db, "set_render_listing_fields", None)
    if setter is None:
        return
    try:
        setter(int(account_id),
               plan=result.get("plan"),
               credits=result.get("credits"),
               services_json=json.dumps(result.get("services") or []))
    except Exception as exc:
        log.warning("could not store Render listing fields: %s", exc)


async def _send_captures(bot, chat_id, record, account_id,
                         what: str) -> None:
    """Send the dashboard screenshot + the all-fields details image
    (each only when the file exists). A failed send never fails
    the caller."""
    for path, caption in (
            ((record or {}).get("capture_path"),
             f"🎨 Render account #{account_id} — dashboard capture"
             + (f" ({what})" if what else "")),
            ((record or {}).get("details_path"),
             f"🎨 Render account #{account_id} — verification details"
             + (f" ({what})" if what else ""))):
        if path and os.path.exists(path):
            try:
                with open(path, "rb") as fh:
                    await bot.send_photo(chat_id, photo=fh,
                                         caption=caption)
            except Exception as exc:
                log.warning("could not send Render capture %s: %s",
                            path, exc)


# --- add-stock acceptance, delete-on-add cleanup, pre-listing gate
# (owner rules, 2026-12-06) -------------------------------------------
def _render_has_subscription_or_card(record: dict) -> bool:
    """Acceptance rule for Render stock: the account is accepted
    ONLY when it has a paid subscription OR a linked card. A paid
    plan is any plan except Hobby / unknown / missing (Hobby is the
    free tier); a linked card is a non-empty payment_method
    (e.g. "Visa •••• 0561"). The card is what upgrades the account
    to Pro automatically, so a Hobby account with no card is
    worthless as stock and is rejected."""
    plan = str((record or {}).get("plan") or "").strip().lower()
    if plan and plan not in ("hobby", "unknown", "none", ""):
        return True
    pm = (record or {}).get("payment_method")
    if pm and str(pm).strip() not in ("", "—", "none", "None"):
        return True
    return False


def _render_billing_data_missing(record: dict) -> bool:
    """True when the verification returned NO billing data at all
    (plan, tier, billing_status AND payment_method are all missing).
    That means the billing read failed silently (e.g. the batch
    query returned empty data under rate limiting) — the account
    must NOT be rejected as no_subscription_or_card, because we
    never actually learned whether it has a subscription or a card.
    It is unverified (retry later), not rejected."""
    rec = record or {}
    for key in ("plan", "tier", "billing_status", "payment_method"):
        val = rec.get(key)
        if val is not None and str(val).strip() not in ("", "—", "none",
                                                       "None", "unknown"):
            return False
    return True


async def _gql_mutate_bool(client, mutation_doc: str, variables: dict,
                           id_token: str, field: str) -> tuple:
    """Run one Boolean delete/revoke mutation. Returns (True, \"\")
    on success, (False, reason) on failure. A \"not found\" error
    counts as success — the resource is already gone, which is the
    outcome the cleanup wants. A 422 (field does not exist) or a
    transport error is a real failure. Never logs secret values."""
    try:
        payload = await _gql_post(client, mutation_doc, variables,
                                  id_token)
    except Exception as exc:
        return False, f"network_error: {type(exc).__name__}"
    errors = (payload or {}).get("errors") or []
    if errors:
        message = str((errors[0] or {}).get("message") or "")
        if "not found" in message.lower():
            return True, ""
        return False, message[:150]
    data = (payload or {}).get("data") or {}
    if field not in data:
        return False, "mutation returned no result"
    if data.get(field) is True:
        return True, ""
    return False, f"mutation returned {data.get(field)!r}"


async def _render_cleanup_session(email: str, password: str):
    """Sign in via GraphQL and confirm the session belongs to this
    email (whoami). Returns (client, id_token, owner_id, error) —
    error is None on success. The caller MUST close the client.
    The password is only sent to Render's GraphQL endpoint."""
    import httpx
    client = httpx.AsyncClient(proxy=_render_httpx_proxy(),
                               timeout=30.0)
    try:
        payload = await _gql_post(client, _SIGNIN_MUT,
                                  {"email": email, "password": password})
    except Exception as exc:
        await client.aclose()
        return None, None, None, f"network_error: {type(exc).__name__}"
    reason, detail = _gql_error_reason(payload)
    if reason:
        await client.aclose()
        return None, None, None, f"{reason}: {detail[:150]}"
    token = ((payload.get("data") or {}).get("signIn") or {}).get(
        "idToken")
    if not token:
        await client.aclose()
        return None, None, None, ("unauthorized: sign-in returned no "
                                  "session token")
    try:
        payload = await _gql_post(client, _VERIFY_WHOAMI_Q, {}, token)
    except Exception as exc:
        await client.aclose()
        return None, None, None, f"network_error: {type(exc).__name__}"
    reason, detail = _gql_error_reason(payload)
    if reason:
        await client.aclose()
        return None, None, None, f"{reason}: {detail[:150]}"
    me = (payload.get("data") or {}).get("whoami") or {}
    user = me.get("user") or {}
    current = (user.get("email") or "").strip().lower()
    if current and current != str(email).strip().lower():
        await client.aclose()
        return None, None, None, ("account_mismatch: the stored "
                                  "credentials log into a different "
                                  "Render account")
    owner_id = None
    workspaces = me.get("workspaces") or []
    if workspaces:
        owner_id = (workspaces[0] or {}).get("id")
    if not owner_id:
        await client.aclose()
        return None, None, None, "no workspace id in whoami"
    return client, token, owner_id, None


# Professional (Pro) plan price — from the dashboard's own plan data
# (TIER2 teamUsers.costPerUser is 1900 cents) and the live upgrade
# of apologetic-poplir@hidmail.org on 2026-12-07: $19/user/month
# billed monthly, or $228/year billed annually ("Save 2 months").
# Render charges the linked card on the NEXT invoice, NOT
# immediately (the upgrade notice says so, and no invoice appeared
# at upgrade time). The card on file is what pays.
RENDER_PRO_PRICE_MONTHLY = "$19/month"
RENDER_PRO_PRICE_YEARLY = "$228/year"


def _gql_escape_str(value) -> str:
    """Escape a value for embedding in a GraphQL inline string
    literal (double quotes + backslashes)."""
    return (str(value or "")
            .replace("\\", "\\\\").replace('"', '\\"')
            .replace("\n", "\\n").replace("\r", "\\r"))


async def upgrade_render_to_pro_requests(email: str, password: str,
                                         record: dict) -> dict:
    """Upgrade a Hobby Render account — try the MOST EXPENSIVE plan
    first (TIER3 = Enterprise/Scale), then fall back to Professional
    (TIER2 = Pro). Owner order 2026-12-07: "before Pro, try the
    most expensive plan, then Pro". The dashboard's own
    updateTeamProfile mutation is used (requests, no browser).
    Proven live 2026-12-07 for TIER2: the dashboard's Billing ->
    Update Plan -> Select Pro flow calls updateTeamProfile with
    {id, profileInput: {email, billingEmail, name, tier}} and the
    plan flips Hobby (TIER1) -> Professional (TIER2); the linked
    card is charged $19/month on the next invoice, not immediately.
    TIER3 pricing is CUSTOM (not $19/month) — the result reports
    price "custom" when TIER3 lands, and the admin is told the
    cost is custom/unknown.

    Only attempted when the plan is Hobby AND a linked card is
    present — the card is what pays. Never attempted on an account
    with no card and no subscription (it would fail with
    "a card is required to upgrade to the pro plan").

    Returns {ok, ran, plan_before, plan_after, price, reason,
    detail}:
      ran=False — not attempted (already Pro/Enterprise, no card,
        or the upgrade could not run at all: sign-in / network).
        The account is NOT blamed and NOT pulled for this.
      ok=True — the FRESH whoami/ownerBilling read AFTER the
        mutation shows the target tier (TIER3 or TIER2). A mutation
        success alone is NOT proof; the plan is re-read to confirm.
      ok=False — it ran but the plan did not become the target.
    Never logs a password, token, or card value."""
    plan_before = str((record or {}).get("plan") or "").strip()
    base = {"ok": False, "ran": False, "plan_before": plan_before,
            "plan_after": plan_before,
            "price": RENDER_PRO_PRICE_MONTHLY,
            "reason": "", "detail": ""}
    plan_l = plan_before.lower()
    # Which tiers to try, from most expensive down:
    # - Hobby -> try TIER3 (Enterprise/Scale) first, then TIER2 (Pro).
    # - Pro (TIER2) -> try TIER3 only (it is already Pro; the owner
    #   wants Pro accounts upgraded to the most expensive plan too —
    #   a recheck on a Pro account must NOT skip the TIER3 attempt).
    # - Already TIER3 (Enterprise/Scale/Organization) -> nothing to do.
    if plan_l in ("enterprise", "scale", "organization"):
        base["reason"] = "not_hobby"
        base["detail"] = (f"already on {plan_before} — no upgrade "
                          f"needed")
        return base
    if plan_l in ("professional", "pro"):
        _try_tiers = (("TIER3", "Enterprise", "custom pricing"),)
    elif plan_l and plan_l not in ("hobby", "unknown", "none", ""):
        # An unrecognised paid-plan name — treat it like Pro: only
        # TIER3 is above it.
        _try_tiers = (("TIER3", "Enterprise", "custom pricing"),)
    else:
        _try_tiers = (
            ("TIER3", "Enterprise", "custom pricing"),
            ("TIER2", "Professional", RENDER_PRO_PRICE_MONTHLY),
        )
    pm = (record or {}).get("payment_method")
    if not pm or str(pm).strip() in ("", "—", "none", "None"):
        base["reason"] = "no_card"
        base["detail"] = ("no linked card — the card is what pays "
                          "the $19/month Pro plan")
        return base
    client, token, owner_id, err = await _render_cleanup_session(
        email, password)
    if err:
        base["reason"] = "upgrade_unavailable"
        base["detail"] = f"upgrade could not sign in: {err}"
        return base
    try:
        # Fresh profile for the mutation input (the dashboard sends
        # the workspace's own email / billing email / name, plus the
        # target tier). whoami is the same query the session helper
        # already ran — re-read it here so the input is current.
        payload = await _gql_post(client, _VERIFY_WHOAMI_Q, {}, token)
        reason, detail = _gql_error_reason(payload)
        if reason:
            base["reason"] = "upgrade_unavailable"
            base["detail"] = f"upgrade could not read profile: {detail}"
            return base
        me = (payload.get("data") or {}).get("whoami") or {}
        user = me.get("user") or {}
        ws = (me.get("workspaces") or [{}])[0] or {}
        profile_email = user.get("email") or email
        billing_email = ws.get("email") or profile_email
        ws_name = ws.get("name") or "My Workspace"
        # The mutation takes {id, profileInput} (found in the
        # dashboard's BillingUpdatePlan JS: updateTeamProfile with
        # profileInput {email, billingEmail, name, tier,
        # tierChangeOptions, card}). The input is embedded inline
        # (the input type name is not exposed by the API, and
        # introspection is disabled) — the tier is an enum value.
        # Try the MOST EXPENSIVE tier first (TIER3 = Enterprise /
        # Scale), then fall back to TIER2 (Professional / Pro).
        # A mutation success alone is NOT proof — the plan is
        # re-read fresh after each attempt and only believed then.
        _targets = _try_tiers
        _last_err = ""
        for _target_tier, _target_label, _target_price in _targets:
            doc = (
                "mutation { updateTeamProfile(id: \""
                + _gql_escape_str(owner_id)
                + "\", profileInput: {email: \""
                + _gql_escape_str(profile_email)
                + "\", billingEmail: \""
                + _gql_escape_str(billing_email)
                + "\", name: \""
                + _gql_escape_str(ws_name)
                + "\", tier: " + _target_tier + "}) { __typename } }")
            try:
                mut = await _gql_post(client, doc, {}, token)
            except Exception as exc:
                base["reason"] = "upgrade_unavailable"
                base["detail"] = (f"upgrade mutation could not run: "
                                  f"{type(exc).__name__}")
                return base
            errors = (mut or {}).get("errors") or []
            if errors:
                # This tier refused the upgrade (e.g. Enterprise
                # needs sales / a card check) — fall through to the
                # next tier instead of failing outright.
                _last_err = str(
                    (errors[0] or {}).get("message") or "")[:200]
                base["ran"] = True
                continue
            base["ran"] = True
            billing = await _gql_best_effort(
                client, _VERIFY_OWNER_BILLING_Q, {"ownerId": owner_id},
                token)
            fresh_tier = None
            _fy2027_after = None
            if isinstance(billing, dict):
                _owner_after = (billing.get("owner") or {})
                fresh_tier = _owner_after.get("tier")
                _fy2027_after = ((_owner_after.get("pricingSetting")
                                  or {}).get("pricingFY2027Enabled"))
            if not fresh_tier:
                payload2 = await _gql_post(client, _VERIFY_WHOAMI_Q, {},
                                           token)
                me2 = (payload2.get("data") or {}).get("whoami") or {}
                ws2 = (me2.get("workspaces") or [{}])[0] or {}
                fresh_tier = ws2.get("tier")
            plan_after = _render_plan_name(fresh_tier, _fy2027_after) \
                if fresh_tier else None
            if not plan_after:
                plan_after = _TIER_PLAN.get(fresh_tier) if fresh_tier \
                    else None
            base["plan_after"] = plan_after or plan_before
            base["tier_after"] = fresh_tier
            if fresh_tier == _target_tier:
                base["ok"] = True
                base["reason"] = ""
                base["price"] = _target_price
                if _target_tier == "TIER3":
                    base["detail"] = (
                        f"upgraded {plan_before or 'Hobby'} -> "
                        f"{_target_label} "
                        f"({plan_after}) — CUSTOM pricing, the card "
                        f"will be charged per Render's Enterprise / "
                        f"Scale terms, NOT $19/month")
                else:
                    base["detail"] = (
                        f"upgraded {plan_before or 'Hobby'} -> "
                        f"Professional "
                        f"({RENDER_PRO_PRICE_MONTHLY}, charged "
                        f"on the next invoice)")
                return base
            # This tier did not take — try the next (cheaper) tier.
            _last_err = (f"mutation ran but the plan is still "
                         f"{plan_after or 'unknown'} "
                         f"(tier {fresh_tier or '?'})")
        base["reason"] = "plan_not_changed"
        base["detail"] = (_last_err or "upgrade did not change the plan")
        return base
    finally:
        try:
            await client.aclose()
        except Exception:
            pass


async def _attempt_render_upgrade(email: str, password: str,
                                  record: dict,
                                  upgrade_fn=None) -> dict:
    """Run the Hobby->Pro upgrade when the record qualifies and
    apply a successful upgrade to the record (plan + tier). Shared
    by the add, recheck, and bulk paths. Returns the upgrade result
    dict. Never raises and never blocks listing: a failed upgrade
    is reported, not fatal — the account stays listed at its
    current plan. `upgrade_fn` is injectable for tests (default is
    the real upgrade_render_to_pro_requests)."""
    fn = upgrade_fn or upgrade_render_to_pro_requests
    try:
        upgrade = await fn(email, password, record)
    except Exception as exc:
        upgrade = {"ok": False, "ran": False,
                   "plan_before": (record or {}).get("plan"),
                   "plan_after": (record or {}).get("plan"),
                   "price": RENDER_PRO_PRICE_MONTHLY,
                   "reason": "upgrade_unavailable",
                   "detail": f"upgrade raised {type(exc).__name__}"}
    if not isinstance(upgrade, dict):
        upgrade = {"ok": False, "ran": False,
                   "plan_before": (record or {}).get("plan"),
                   "plan_after": (record or {}).get("plan"),
                   "price": RENDER_PRO_PRICE_MONTHLY,
                   "reason": "upgrade_unavailable",
                   "detail": "upgrade returned no result"}
    if upgrade.get("ok") and upgrade.get("plan_after"):
        record["plan"] = upgrade["plan_after"]
        # Keep plan AND tier consistent: use the fresh tier the
        # upgrade verified (TIER2), not a string match on the plan
        # name — "Pro" (FY2027) is also TIER2 but is not the string
        # "professional", which is why the tier used to stay stale
        # at TIER1 after a real upgrade.
        _tier_after = upgrade.get("tier_after")
        if _tier_after:
            record["tier"] = _tier_after
        elif str(upgrade["plan_after"]).lower() in ("professional",
                                                    "pro"):
            record["tier"] = "TIER2"
    # Small audit trail in the record (no secrets, no card values).
    record["upgrade"] = {
        "ok": bool(upgrade.get("ok")),
        "ran": bool(upgrade.get("ran")),
        "plan_before": upgrade.get("plan_before"),
        "plan_after": upgrade.get("plan_after"),
        "price": upgrade.get("price"),
        "reason": upgrade.get("reason") or "",
        "detail": (upgrade.get("detail") or "")[:200],
    }
    return upgrade


def _render_upgrade_line(upgrade: dict) -> str:
    """One admin-facing line describing the upgrade outcome, or ""
    when there is nothing worth saying (already Pro)."""
    if not isinstance(upgrade, dict):
        return ""
    if upgrade.get("ok") and upgrade.get("ran"):
        _tier = upgrade.get("tier_after") or ""
        _price = upgrade.get("price") or RENDER_PRO_PRICE_MONTHLY
        if _tier == "TIER3":
            return (f"⬆️ Upgraded "
                    f"{upgrade.get('plan_before') or 'Hobby'} → "
                    f"{upgrade.get('plan_after') or 'Enterprise'} "
                    f"({ _price} — CUSTOM pricing, NOT $19/month).")
        return (f"⬆️ Upgraded "
                f"{upgrade.get('plan_before') or 'Hobby'} → "
                f"{upgrade.get('plan_after') or 'Professional'} "
                f"({_price}, "
                f"charged on the next invoice).")
    if upgrade.get("ran"):
        return (f"⚠️ Auto-upgrade to Pro FAILED "
                f"({upgrade.get('reason') or 'upgrade_failed'}): "
                f"{upgrade.get('detail') or ''} — stays listed at "
                f"{upgrade.get('plan_after') or upgrade.get('plan_before') or 'Hobby'}.")
    return ""


async def _render_list_resources(client, id_token: str,
                                 owner_id: str) -> dict:
    """Fresh inventory of everything the cleanup must delete:
    services (with __typename), databases, Redis instances,
    workflow services, and API tokens (metadata only — never a
    token value). Returns {"services": [...], "databases": [...],
    "redises": [...], "workflows": [...], "tokens": [...],
    "errors": [...]} — a query that cannot be read counts as an
    error, because the caller cannot prove the account is clean
    without it. Each item is {"id", "name"} (+ "type" for
    services)."""
    out = {"services": [], "databases": [], "redises": [],
           "workflows": [], "tokens": [], "errors": []}
    data = await _gql_best_effort(
        client, _VERIFY_SERVICES_Q, {"ownerId": owner_id}, id_token)
    if not isinstance(data, dict):
        out["errors"].append("servicesForOwner unreadable")
    else:
        for s in (data.get("servicesForOwner") or []):
            if (s or {}).get("id"):
                out["services"].append({
                    "id": s.get("id"), "name": s.get("name"),
                    "type": s.get("__typename") or "Server"})
    data = await _gql_best_effort(
        client, _VERIFY_RESOURCES_Q, {"ownerId": owner_id}, id_token)
    if not isinstance(data, dict):
        out["errors"].append("resources unreadable")
    else:
        for key, field in (
                ("databases", "databasesForOwner"),
                ("redises", "redisesForOwner"),
                ("workflows", "workflowServicesForOwner")):
            for it in (data.get(field) or []):
                if (it or {}).get("id"):
                    out[key].append({"id": it.get("id"),
                                     "name": it.get("name")})
    data = await _gql_best_effort(
        client, _VERIFY_APITOKENS_Q, {}, id_token)
    tokens = ((data or {}).get("user") or {}).get("apiTokens") \
        if isinstance(data, dict) else None
    if tokens is None:
        out["errors"].append("apiTokens unreadable")
    else:
        for t in (tokens or []):
            if (t or {}).get("id"):
                out["tokens"].append({"id": t.get("id"),
                                     "label": t.get("label")})
    return out


async def _refresh_render_record_resources(client, id_token: str,
                                           owner_id: str,
                                           record: dict) -> dict:
    """Re-read the live resource inventory and update the
    verification record's resource fields to the post-cleanup
    reality (see refresh_render_record_after_cleanup). Returns
    {"ok": True} or {"ok": False, "reason":
    "prelisting_unavailable", "detail": ...} when the inventory
    cannot be read reliably — a query that cannot be read counts
    as a failure, because the caller cannot prove the account is
    clean without it. Updates: svc_total / svc_active /
    svc_suspended / svc_names / services (detail) / service_ids,
    services_used (= svc_total — the inventory count, 0 when
    clean), databases / redises / workflow_services (names) +
    database_ids / redis_ids / workflow_ids, api_keys_count +
    api_tokens. services_limit is the plan limit and is unchanged
    by a cleanup, so it is left alone. deploy_count /
    env_vars_count are NOT updated (they are not derived from the
    inventory — the requests path never sets them);
    custom_domains is NOT updated either (it comes from
    customDomainsForOwner, not the inventory)."""
    # --- services: counts + names + detail (authoritative).
    data = await _gql_best_effort(
        client, _VERIFY_SERVICES_Q, {"ownerId": owner_id}, id_token)
    if not isinstance(data, dict):
        return {"ok": False, "reason": "prelisting_unavailable",
                "detail": "post-cleanup refresh: servicesForOwner "
                          "unreadable — the record is stale and the "
                          "account is NOT listed; retry later"}
    counts = data.get("serviceCountsForOwner") or {}
    services = data.get("servicesForOwner") or []
    if not isinstance(services, list):
        services = []
    if counts.get("totalCount") is not None:
        record["svc_total"] = counts.get("totalCount")
    else:
        record["svc_total"] = len(services)
    if counts.get("activeCount") is not None:
        record["svc_active"] = counts.get("activeCount")
    else:
        record["svc_active"] = len(
            [s for s in services if not (s or {}).get("suspenders")])
    if counts.get("suspendedCount") is not None:
        record["svc_suspended"] = counts.get("suspendedCount")
    else:
        record["svc_suspended"] = len(
            [s for s in services if (s or {}).get("suspenders")])
    record["svc_names"] = [
        (s or {}).get("name") for s in services
        if (s or {}).get("name")] or None
    record["service_ids"] = [
        {"id": (s or {}).get("id"), "name": (s or {}).get("name"),
         "type": (s or {}).get("__typename") or "Server"}
        for s in services if (s or {}).get("id")] or []
    record["services"] = [
        " — ".join(p for p in (
            (s or {}).get("name"),
            (s or {}).get("userFacingType"),
            ((s or {}).get("region") or {}).get("id"),
            ("suspended" if (s or {}).get("suspenders")
             else "live")) if p)
        for s in services] or []
    # services_used is the count of services — now the fresh
    # inventory count (0 when clean).
    record["services_used"] = record["svc_total"]
    # --- other resources: databases / Redis / workflows / keys.
    inv = await _render_list_resources(client, id_token, owner_id)
    if inv.get("errors"):
        return {"ok": False, "reason": "prelisting_unavailable",
                "detail": "post-cleanup refresh: "
                          + "; ".join(inv["errors"][:3])
                          + " — the record is stale and the account "
                            "is NOT listed; retry later"}
    for key, field, display_key in (
            ("database_ids", "databases", "databases"),
            ("redis_ids", "redises", "redises"),
            ("workflow_ids", "workflows", "workflow_services")):
        items = inv.get(field) or []
        record[key] = [
            {"id": (it or {}).get("id"), "name": (it or {}).get("name")}
            for it in items if (it or {}).get("id")] or []
        names = [(it or {}).get("name") for it in items
                 if (it or {}).get("name")]
        record[display_key] = ", ".join(names) if names else None
    record["api_tokens"] = [
        {"id": (t or {}).get("id"), "label": (t or {}).get("label")}
        for t in (inv.get("tokens") or []) if (t or {}).get("id")] or []
    record["api_keys_count"] = len(record["api_tokens"])
    return {"ok": True, "reason": "", "detail": ""}


async def refresh_render_record_after_cleanup(email: str, password: str,
                                              record: dict) -> dict:
    """Re-read the live resource inventory AFTER a successful
    cleanup + pre-listing gate and update the verification
    record's resource fields to the post-cleanup reality. The
    pre-cleanup record is STALE (it still lists the services the
    cleanup just deleted — account #49 showed 14 services after
    the cleanup had deleted them all, and the admin was told the
    cleanup "is not working" when it had worked) and must never
    be displayed or saved as-is. Returns {"ok": True} or {"ok":
    False, "reason": "prelisting_unavailable", "detail": ...}
    when the re-read fails (rate limit / unreadable) — the caller
    must NOT list the account on a stale record then; it returns
    unverified and the admin retries later. Never logs a
    password/token."""
    client, token, owner_id, err = await _render_cleanup_session(
        email, password)
    if err:
        return {"ok": False, "reason": "prelisting_unavailable",
                "detail": "post-cleanup refresh could not sign in: "
                          f"{err}"}
    try:
        return await _refresh_render_record_resources(
            client, token, owner_id, record)
    finally:
        try:
            await client.aclose()
        except Exception:
            pass


async def _render_delete_one(client, id_token: str, kind: str,
                             item: dict) -> tuple:
    """Delete one inventoried resource. kind is service / database /
    redis / workflow / token. Returns (True, \"\") or (False,
    reason). The mutation is chosen by the service's __typename
    (Server / CronJob / WorkflowService); a missing type defaults
    to deleteServer (web / background / static / private). Only
    the resource name + id are ever logged — never a secret."""
    item_id = (item or {}).get("id")
    if not item_id:
        return False, "no id"
    if kind == "service":
        svc_type = str((item or {}).get("type") or "Server")
        if svc_type == "CronJob":
            return await _gql_mutate_bool(
                client, _DELETE_CRONJOB_MUT, {"id": item_id},
                id_token, "deleteCronJob")
        if svc_type == "WorkflowService":
            return await _gql_mutate_bool(
                client, _DELETE_WORKFLOW_MUT, {"id": item_id},
                id_token, "deleteWorkflowService")
        return await _gql_mutate_bool(
            client, _DELETE_SERVER_MUT, {"id": item_id},
            id_token, "deleteServer")
    if kind == "database":
        return await _gql_mutate_bool(
            client, _DELETE_DATABASE_MUT, {"id": item_id},
            id_token, "deleteDatabase")
    if kind == "redis":
        return await _gql_mutate_bool(
            client, _DELETE_REDIS_MUT, {"id": item_id},
            id_token, "deleteRedis")
    if kind == "token":
        return await _gql_mutate_bool(
            client, _REVOKE_APITOKEN_MUT, {"id": item_id},
            id_token, "revokeAPIToken")
    return False, f"unknown resource kind {kind!r}"


async def _cleanup_render_account_requests(email: str, password: str,
                                           record: dict) -> dict:
    """Delete-on-add cleanup (owner 2026-12-06): the buyer gets a
    CLEAN account, so every service/project, database, Redis
    instance, workflow service and API key on the account is
    deleted before it is listed. Runs ONLY after verification
    succeeded AND the subscription/card rule passed, and ONLY for
    the account being added. Returns:
      {"ok": bool, "ran": bool, "deleted": [...], "failed": [...],
       "reason": str, "detail": str}
    ran=False means the cleanup could not run at all (no session /
    network / no owner id) — the account stays 'verifying' and the
    admin retries, exactly like verification_unavailable. ran=True
    + ok=False means it ran but something could not be deleted —
    the account is NOT listed (cleanup_incomplete) and the admin is
    told exactly what remains. deleted/failed items carry kind +
    name + id only — never a secret value. The inventory is re-read
    live (never trusted from the verification snapshot)."""
    empty = {"ok": False, "ran": False, "deleted": [], "failed": [],
             "reason": "cleanup_unavailable",
             "detail": "cleanup could not run"}
    client, token, owner_id, err = await _render_cleanup_session(
        email, password)
    if err:
        # A credential problem here (after verification just passed
        # with the same credentials) is almost certainly the
        # environment, not the account — except account_mismatch,
        # which is a real account problem.
        if err.startswith("account_mismatch"):
            empty["ran"] = True
            empty["ok"] = False
            empty["reason"] = "cleanup_incomplete"
            empty["detail"] = err
            return empty
        empty["detail"] = f"cleanup could not sign in: {err}"
        return empty
    try:
        inv = await _render_list_resources(client, token, owner_id)
        if inv.get("errors"):
            empty["detail"] = ("cleanup could not read the account "
                               "resources: " + "; ".join(inv["errors"]))
            return empty
        deleted, failed = [], []
        # Services, databases, Redis, workflows first; API tokens
        # LAST (revoking them cannot break the session, which runs
        # on the idToken — but if anything fails midway, the tokens
        # are still there for a retry).
        plan = ([("service", it) for it in inv["services"]]
                + [("database", it) for it in inv["databases"]]
                + [("redis", it) for it in inv["redises"]]
                + [("workflow", it) for it in inv["workflows"]]
                + [("token", it) for it in inv["tokens"]])
        for kind, item in plan:
            ok, reason = await _render_delete_one(
                client, token, kind, item)
            entry = {"kind": kind, "id": item.get("id"),
                     "name": item.get("name") or item.get("label")}
            if ok:
                deleted.append(entry)
                log.info("render cleanup: deleted %s %s (%s)",
                         kind, entry["name"], entry["id"])
            else:
                entry["reason"] = reason
                failed.append(entry)
                log.warning("render cleanup: could not delete %s %s "
                            "(%s): %s", kind, entry["name"],
                            entry["id"], reason)
        if failed:
            return {"ok": False, "ran": True, "deleted": deleted,
                    "failed": failed, "reason": "cleanup_incomplete",
                    "detail": _render_cleanup_detail(failed)}
        return {"ok": True, "ran": True, "deleted": deleted,
                "failed": [], "reason": "",
                "detail": _render_cleanup_detail(deleted, done=True)}
    finally:
        try:
            await client.aclose()
        except Exception:
            pass


def _render_cleanup_detail(items, done=False) -> str:
    """Human-readable list of deleted / remaining items (names
    only)."""
    if not items:
        return "nothing to delete — the account was already clean"
    parts = []
    for it in items:
        kind = (it or {}).get("kind") or "item"
        name = (it or {}).get("name") or (it or {}).get("id") or "?"
        if done:
            parts.append(f"{kind} {name}")
        else:
            reason = (it or {}).get("reason") or "?"
            parts.append(f"{kind} {name} ({reason})")
    verb = "deleted" if done else "still present"
    return f"{verb}: " + ", ".join(parts)


async def _prelisting_test_requests(email: str, password: str,
                                    record: dict) -> dict:
    """The final pre-listing test gate (owner 2026-12-06): the last
    step before an account goes live in the shop. Proves the
    account is actually sellable RIGHT NOW, in order:
      (1) login still works (fresh sign-in, same account);
      (2) the plan/subscription is as recorded (paid plan, or Hobby
          with a linked card — the same rule as add);
      (3) the cleanup held — zero services/projects and zero API
          keys remain (only enforced when the record says the
          account went through the cleanup);
      (4) billing is ACTIVE (not suspended / past-due).
    Returns {"ok","ran","checks","failed_check","reason","detail"}.
    ran=False means the test itself could not run (network /
    unreadable) — the account stays 'verifying' and the admin
    retries, exactly like verification_unavailable. ran=True +
    ok=False means a check failed — the account is NOT listed
    (prelisting_test_failed) and the admin is told which check
    failed and why. The full capture/images are NOT re-run here —
    they already exist from verification; only what the test needs
    to prove is re-fetched."""
    checks = {"login": False, "plan_or_card": False,
              "cleanup_held": False, "billing_active": False}
    base = {"ok": False, "ran": False, "checks": checks,
            "failed_check": None, "reason": "prelisting_unavailable",
            "detail": "pre-listing test could not run"}
    # Sign in — but a rate-limited sign-in is NOT a failure: Render's
    # limit clears within minutes, so retry the whole sign-in (up to
    # 3 attempts, 10s/30s apart) before declaring the test
    # unavailable. Kept short on purpose: a bulk recheck must
    # complete and report, not stall for minutes on one sign-in.
    client = token = owner_id = None
    err = ""
    for _signin_attempt in range(3):
        client, token, owner_id, err = await _render_cleanup_session(
            email, password)
        if not err:
            break
        if "rate limit" not in str(err).lower():
            break
        if _signin_attempt < 2:
            await asyncio.sleep(10.0 if _signin_attempt == 0 else 30.0)
    if err:
        if err.startswith("account_mismatch"):
            base["ran"] = True
            base["failed_check"] = "login"
            base["reason"] = "prelisting_test_failed"
            base["detail"] = err
            return base
        base["detail"] = f"pre-listing test could not sign in: {err}"
        return base
    try:
        # (1) login still works — proven by the fresh sign-in above
        # (and the session belongs to this account).
        checks["login"] = True
        # (2) plan / subscription, fresh from ownerBilling.
        billing = await _gql_best_effort(
            client, _VERIFY_OWNER_BILLING_Q, {"ownerId": owner_id},
            token)
        if not isinstance(billing, dict):
            base["detail"] = ("pre-listing test could not read the "
                              "billing state")
            return base
        owner = billing.get("owner") or {}
        _gate_fy2027 = ((owner.get("pricingSetting") or {})
                        .get("pricingFY2027Enabled"))
        _gate_plan = _render_plan_name(owner.get("tier"),
                                       _gate_fy2027)
        if not _gate_plan:
            _gate_plan = _TIER_PLAN.get(owner.get("tier"))
        fresh = {"plan": _gate_plan,
                 "payment_method": None}
        brand = owner.get("cardBrand")
        last4 = owner.get("cardLast4")
        if brand or last4:
            fresh["payment_method"] = (
                f"{brand or 'Card'} •••• {last4}" if last4
                else f"{brand or 'Card'}")
        if not _render_has_subscription_or_card(fresh):
            base["ran"] = True
            base["failed_check"] = "plan_or_card"
            base["reason"] = "prelisting_test_failed"
            base["detail"] = ("plan is "
                              f"{fresh['plan'] or 'unknown'} with no "
                              "linked card — no paid subscription and "
                              "no card")
            return base
        checks["plan_or_card"] = True
        # (3) the cleanup held — only for accounts that went through
        # the cleanup (record cleanup_done). Accounts added before
        # the feature have no flag and skip this check.
        if (record or {}).get("cleanup_done"):
            inv = await _render_list_resources(client, token, owner_id)
            if inv.get("errors"):
                base["detail"] = ("pre-listing test could not read "
                                  "the account resources: "
                                  + "; ".join(inv["errors"]))
                return base
            remaining = ([{"kind": "service", **it}
                          for it in inv["services"]]
                         + [{"kind": "database", **it}
                            for it in inv["databases"]]
                         + [{"kind": "redis", **it}
                            for it in inv["redises"]]
                         + [{"kind": "workflow", **it}
                            for it in inv["workflows"]]
                         + [{"kind": "token", **it}
                            for it in inv["tokens"]])
            if remaining:
                base["ran"] = True
                base["failed_check"] = "cleanup_held"
                base["reason"] = "prelisting_test_failed"
                base["detail"] = _render_cleanup_detail(remaining)
                return base
        checks["cleanup_held"] = True
        # (4) billing is ACTIVE.
        status = str(owner.get("billingStatus") or "").upper()
        if status != "ACTIVE":
            base["ran"] = True
            base["failed_check"] = "billing"
            base["reason"] = "prelisting_test_failed"
            base["detail"] = f"billing status is {status or 'unknown'}"
            return base
        checks["billing_active"] = True
        base["ok"] = True
        base["ran"] = True
        base["reason"] = ""
        base["detail"] = ("login OK, plan/card OK, 0 services and 0 "
                          "API keys, billing ACTIVE")
        return base
    finally:
        try:
            await client.aclose()
        except Exception:
            pass


async def verify_render_and_report(bot, db, admin_id: int,
                                   account: dict, verify_fn=None,
                                   capture_dir: str | None = None,
                                   claimed: dict | None = None,
                                   cleanup_fn=None,
                                   prelisting_fn=None,
                                   upgrade_fn=None,
                                   refresh_fn=None) -> dict:
    """Background verification for a newly added Render account
    (never blocks the bot): log in (requests first, browser
    fallback), read the REAL account state (the full field spec),
    take the dashboard CAPTURE + the all-fields details image, and
    show them to the admin BEFORE the account goes live. Success ->
    the account flips to 'available' with its verification record
    (the buyer-facing proof). Failure -> the account is REJECTED
    (status dead, never listed) and the admin is told exactly why.
    verification_unavailable (the ENVIRONMENT failed, not the
    login) -> the account stays 'verifying' (never listed, never
    rejected) until the admin retries it with /recheck_render.
    `verify_fn(email, password, capture_path, details_path)` is
    injectable for tests; the default is verify_render_account.
    After verification succeeds, the account must ALSO pass the
    subscription/card rule, the delete-on-add cleanup, and the
    final pre-listing test gate before it is listed — any of those
    failing stops the listing (see _render_has_subscription_or_card,
    _cleanup_render_account_requests, _prelisting_test_requests).
    cleanup_fn / prelisting_fn are injectable the same way
    (defaults are the requests implementations). Returns
    {"status": "verified"|"rejected"|"unverified", ...}."""
    claimed = claimed or {"plan": None, "credits": None}
    cap_dir = capture_dir or render_capture_dir(account["id"])
    capture_path, details_path = (os.path.join(cap_dir, "capture.png"),
                                  os.path.join(cap_dir, "details.png"))
    # Whether the caller injected a verify_fn (a synthetic record
    # for tests): the post-cleanup refresh re-reads the LIVE
    # inventory, so it only runs on a REAL verify — or when a
    # refresh_fn is explicitly injected (the refresh test).
    verify_injected = verify_fn is not None
    if verify_fn is None:
        async def verify_fn(email, password, capture_path=None,
                            details_path=None):
            return await verify_render_account(
                email, password, capture_path=capture_path,
                details_path=details_path)
    result = await verify_fn(account["email"], account["password"],
                             capture_path=capture_path,
                             details_path=details_path)
    if not result.get("ok"):
        if result.get("reason") == "verification_unavailable" or \
                _is_render_transient_failure(result):
            # Environment failure (rate limit / network / proxy) —
            # the login was NOT blamed and the account is NOT
            # rejected. (Belt and braces: the requests path already
            # normalizes transient failures to
            # verification_unavailable; this also catches a raw
            # transient reason from any other verify path.)
            await bot.send_message(
                admin_id,
                f"⚠️ Render account #{account['id']} could NOT be "
                f"verified right now.\n\n"
                f"Reason: verification unavailable\n"
                f"Detail: {result.get('detail')}\n\n"
                "The account is NOT listed and NOT rejected — the "
                "login was NOT blamed. Retry it with "
                f"/recheck_render {account['id']} once Render is "
                "reachable.")
            return {"status": "unverified",
                    "reason": result.get("reason"),
                    "detail": result.get("detail")}
        db.set_render_status(account["id"], "dead")
        await bot.send_message(
            admin_id,
            f"❌ Render account #{account['id']} REJECTED — not listed.\n\n"
            f"Reason: {result.get('reason')}\n"
            f"Detail: {result.get('detail')}\n\n"
            "Fix the login (wrong password / 2FA / captcha / suspended "
            "/ unverified email) and add it again.")
        return {"status": "rejected",
                "reason": result.get("reason"),
                "detail": result.get("detail")}
    record = result.get("record") or {}
    # 1. Subscription/card rule (owner 2026-12-06): only accounts
    # with a paid subscription OR a linked card go to stock. The
    # card is what upgrades the account to Pro automatically.
    # BUT: if NO billing data came back at all (plan/tier/billing/
    # card all missing), the billing read failed silently — do NOT
    # reject the account, it is unverified (retry later). We never
    # learned whether it has a subscription or a card.
    if _render_billing_data_missing(record):
        db.set_render_verification(account["id"], json.dumps(record))
        await bot.send_message(
            admin_id,
            f"⚠️ Render account #{account['id']} billing could NOT "
            f"be read right now.\n\n"
            f"Reason: billing_unreadable\n"
            f"Detail: the verification returned no billing data "
            f"(plan, tier, billing status and card all missing) — "
            f"the account is NOT rejected and NOT listed. Retry it "
            f"with /recheck_render {account['id']} once Render is "
            f"reachable.")
        return {"status": "unverified",
                "reason": "billing_unreadable",
                "detail": "no billing data returned"}
    if not _render_has_subscription_or_card(record):
        db.set_render_status(account["id"], "dead")
        db.set_render_verification(account["id"], json.dumps(record))
        await bot.send_message(
            admin_id,
            f"❌ Render account #{account['id']} REJECTED — not listed.\n\n"
            f"Reason: no_subscription_or_card\n"
            f"Detail: plan is {record.get('plan') or 'unknown'} with "
            f"no linked card — no paid subscription and no card "
            f"(the card is what upgrades the account to Pro).\n\n"
            f"Only accounts with a subscription or a card are "
            f"accepted into stock.")
        return {"status": "rejected",
                "reason": "no_subscription_or_card",
                "detail": "no paid subscription and no linked card"}
    # 1b. Hobby + linked card -> auto-upgrade to Professional (Pro,
    # $19/month, charged on the next invoice) via requests, BEFORE
    # the pre-listing gate so the gate sees the upgraded plan. A
    # failed upgrade NEVER blocks listing: the account stays listed
    # at its current plan and the admin is told why.
    upgrade = await _attempt_render_upgrade(
        account["email"], account["password"], record,
        upgrade_fn=upgrade_fn)
    upgrade_line = _render_upgrade_line(upgrade)
    if upgrade.get("ok") and upgrade.get("plan_after"):
        result["plan"] = upgrade["plan_after"]
    # 2. Delete-on-add cleanup: the buyer gets a CLEAN account —
    # every service/project, database, Redis instance, workflow
    # service and API key is deleted before listing.
    cleanup_fn = cleanup_fn or _cleanup_render_account_requests
    cleanup = await cleanup_fn(account["email"], account["password"],
                               record)
    if not cleanup.get("ran"):
        db.set_render_verification(account["id"], json.dumps(record))
        await bot.send_message(
            admin_id,
            f"⚠️ Render account #{account['id']} cleanup could NOT "
            f"run right now.\n\n"
            f"Reason: cleanup_unavailable\n"
            f"Detail: {cleanup.get('detail')}\n\n"
            f"The account is NOT listed and NOT rejected — retry it "
            f"with /recheck_render {account['id']} once Render is "
            f"reachable.")
        return {"status": "unverified",
                "reason": "cleanup_unavailable",
                "detail": cleanup.get("detail") or ""}
    if not cleanup.get("ok"):
        db.set_render_status(account["id"], "dead")
        db.set_render_verification(account["id"], json.dumps(record))
        await bot.send_message(
            admin_id,
            f"❌ Render account #{account['id']} REJECTED — not listed.\n\n"
            f"Reason: cleanup_incomplete\n"
            f"Detail: {cleanup.get('detail')}\n\n"
            f"The cleanup could not delete everything — the account "
            f"is NOT clean, so it is NOT listed. Fix or remove the "
            f"remaining items and add it again.")
        return {"status": "rejected",
                "reason": "cleanup_incomplete",
                "detail": cleanup.get("detail") or ""}
    record["cleanup_done"] = True
    record["cleanup_summary"] = cleanup.get("detail") or ""
    db.set_render_verification(account["id"], json.dumps(record))
    # 3. Pre-listing test gate: prove the account is sellable RIGHT
    # NOW (fresh login, plan/card, cleanup held, billing ACTIVE)
    # before it is displayed for sale.
    prelisting_fn = prelisting_fn or _prelisting_test_requests
    gate = await prelisting_fn(account["email"], account["password"],
                               record)
    if not gate.get("ran"):
        await bot.send_message(
            admin_id,
            f"⚠️ Render account #{account['id']} pre-listing test "
            f"could NOT run right now.\n\n"
            f"Reason: prelisting_unavailable\n"
            f"Detail: {gate.get('detail')}\n\n"
            f"The account is NOT listed and NOT rejected — retry it "
            f"with /recheck_render {account['id']} once Render is "
            f"reachable.")
        return {"status": "unverified",
                "reason": "prelisting_unavailable",
                "detail": gate.get("detail") or ""}
    if not gate.get("ok"):
        db.set_render_status(account["id"], "dead")
        db.set_render_verification(account["id"], json.dumps(record))
        await bot.send_message(
            admin_id,
            f"❌ Render account #{account['id']} REJECTED — not listed.\n\n"
            f"Reason: prelisting_test_failed\n"
            f"Detail: failed check "
            f"{gate.get('failed_check') or '?'} — "
            f"{gate.get('detail')}\n\n"
            f"The pre-listing test failed, so the account is NOT "
            f"displayed and CANNOT be bought.")
        return {"status": "rejected",
                "reason": "prelisting_test_failed",
                "detail": (f"failed check "
                           f"{gate.get('failed_check') or '?'}: "
                           f"{gate.get('detail') or ''}")}
    # 3b. Post-cleanup refresh: the record was written from the
    # PRE-cleanup verification and still lists the services the
    # cleanup just deleted (#49 showed 14 services after the
    # cleanup had deleted them all). Re-read the live inventory
    # and update the record BEFORE saving + displaying it, so the
    # admin sees 0 services on a clean account. If the re-read
    # fails, do NOT list the account on a stale record — it stays
    # unverified and the admin retries later. The refresh only
    # runs on a REAL verify (or an explicitly injected refresh_fn)
    # — a synthetic record from an injected verify_fn has no live
    # session to re-read.
    refresh = {"ok": True}
    if refresh_fn is not None or not verify_injected:
        _refresh = refresh_fn or refresh_render_record_after_cleanup
        refresh = await _refresh(account["email"], account["password"],
                                 record)
    if not refresh.get("ok"):
        db.set_render_verification(account["id"], json.dumps(record))
        await bot.send_message(
            admin_id,
            f"⚠️ Render account #{account['id']} passed the "
            f"pre-listing test, but the post-cleanup refresh could "
            f"NOT re-read its resources.\n\n"
            f"Reason: {refresh.get('reason') or 'prelisting_unavailable'}\n"
            f"Detail: {refresh.get('detail') or ''}\n\n"
            f"The account is NOT listed and NOT rejected — the "
            f"stored record is stale (it still lists the services "
            f"the cleanup deleted), so it must not be displayed. "
            f"Retry it with /recheck_render {account['id']} once "
            f"Render is reachable.")
        return {"status": "unverified",
                "reason": refresh.get("reason")
                or "prelisting_unavailable",
                "detail": refresh.get("detail") or ""}
    # The listing columns must also carry the refreshed services,
    # not the pre-cleanup ones.
    result["services"] = record.get("services") or []
    db.set_render_verification(account["id"], json.dumps(record))
    # The account was inserted as 'verifying' — only a passed check
    # puts it live in stock.
    db.set_render_status(account["id"], "available")
    _store_listing_fields(db, account["id"], result)
    corrections = []
    if result.get("plan") != "unknown" and claimed.get("plan") \
            and result["plan"] != str(claimed["plan"]).lower():
        corrections.append(
            f"plan: you said {claimed['plan']}, Render says "
            f"{result['plan']}")
    if result.get("credits") and claimed.get("credits") \
            and result["credits"] != claimed["credits"]:
        corrections.append(
            f"credits: you said {claimed['credits']}, Render says "
            f"{result['credits']}")
    fresh = db.get_render_account(account["id"]) or account
    if render_is_valuable(fresh) and account.get("price") is None:
        corrections.append(
            "this account looks valuable (paid plan / credits / "
            "services) — set a custom price with "
            f"/setrenderprice {account['id']} <price>")
    text = (f"✅ Render account #{account['id']} VERIFIED and listed.\n\n"
            f"{render_verification_text(record)}\n")
    if upgrade_line:
        # The admin is told the plan the account NOW has and
        # whether it was upgraded (or that the upgrade failed).
        text += f"\n{upgrade_line}\n"
    text += (f"\n🧹 Cleanup: {cleanup.get('detail') or 'done'} — the "
             f"buyer gets a clean account.\n"
             f"✅ Pre-listing test passed: {gate.get('detail') or ''}\n")
    text += ("\n📌 Transfer rule: this account can only be transferred "
             "to an email that does NOT already have a Render account "
             "— an already-registered email is refused and the buyer "
             "is asked for a different one.")
    if corrections:
        text += "\n⚠️ The listing was corrected to the REAL values:\n" \
                + "\n".join(f"• {c}" for c in corrections)
    if not record.get("capture_path"):
        # Requests-path verification: no browser, so no dashboard
        # screenshot — the details image is the proof.
        text += ("\n📷 Dashboard screenshot: not available — verified "
                 "via the Render API (no browser on this machine). "
                 "The details image above has every field the API "
                 "exposes.")
    await _send_captures(bot, admin_id, record, account["id"], "")
    await bot.send_message(admin_id, text)
    return {"status": "verified", "record": record,
            "plan": result.get("plan"), "corrections": corrections,
            "upgrade": upgrade}


async def recheck_render_and_report(bot, db, admin_id: int,
                                    account: dict, verify_fn=None,
                                    capture_dir: str | None = None,
                                    prelisting_fn=None,
                                    upgrade_fn=None) -> dict:
    """Admin: /recheck_render <id> — re-verify a Render account in
    stock. If it now fails, it is pulled from the shop (dead) and
    the admin is told why. verification_unavailable pulls nothing
    and blames no login. The recheck enforces the SAME rules as
    add (owner 2026-12-06): the subscription/card rule and the
    pre-listing test gate — a recheck that passes verification but
    fails either is a REJECTION (pulled from stock). The recheck
    does NOT re-run the cleanup: an account that was supposed to
    be clean but has services/API keys again is pulled and the
    admin is told exactly what remains. Accounts added BEFORE the
    cleanup feature have no cleanup_done flag in their stored
    record, so the gate skips the no-services/no-keys check for
    them (they were never cleaned). prelisting_fn is injectable
    for tests (default is the requests implementation). Returns
    {"status": "verified"|"rejected"|"unverified", ...}."""
    cap_dir = capture_dir or render_capture_dir(account["id"])
    capture_path, details_path = (os.path.join(cap_dir, "capture.png"),
                                  os.path.join(cap_dir, "details.png"))
    _cached = None
    if verify_fn is None:
        # Rate-limit bypass (cache): the account was verified
        # within the last 10 minutes — do NOT run the full
        # ~12-call verification again. The cached record is used
        # and the pre-listing gate below (fresh sign-in + billing
        # + resources) is the liveness proof.
        _cached = _render_fresh_stored_verification(db, account["id"])
    if _cached is not None:
        result = {"ok": True, "record": dict(_cached),
                  "plan": _cached.get("plan") or "unknown",
                  "credits": _cached.get("credits"),
                  "services": _cached.get("services") or [],
                  "warnings": _cached.get("warnings") or [],
                  "checked_at": _cached.get("checked_at"),
                  "cached": True, "path": "cache"}
    else:
        if verify_fn is None:
            async def verify_fn(email, password, capture_path=None,
                                details_path=None):
                return await verify_render_account(
                    email, password, capture_path=capture_path,
                    details_path=details_path)
        result = await verify_fn(account["email"], account["password"],
                                 capture_path=capture_path,
                                 details_path=details_path)
    if not result.get("ok"):
        if result.get("reason") == "verification_unavailable" or \
                _is_render_transient_failure(result):
            # Environment failure (rate limit / network / proxy) —
            # NOT pulled from the shop and the login was NOT
            # blamed. (Belt and braces: the requests path already
            # normalizes transient failures to
            # verification_unavailable.)
            await bot.send_message(
                admin_id,
                f"⚠️ Render account #{account['id']} could NOT be "
                f"re-checked right now.\n\n"
                f"Reason: verification unavailable\n"
                f"Detail: {result.get('detail')}\n\n"
                "It was NOT pulled from the shop and the login was "
                "NOT blamed. Retry later with "
                f"/recheck_render {account['id']}.")
            return {"status": "unverified",
                    "reason": result.get("reason"),
                    "detail": result.get("detail")}
        db.set_render_status(account["id"], "dead")
        await bot.send_message(
            admin_id,
            f"❌ Render account #{account['id']} FAILED its re-check and "
            f"was PULLED from the shop.\n\n"
            f"Reason: {result.get('reason')}\n"
            f"Detail: {result.get('detail')}")
        return {"status": "rejected",
                "reason": result.get("reason"),
                "detail": result.get("detail")}
    record = result.get("record") or {}
    # The cleanup flag lives in the STORED verification record (it
    # is a property of how the account entered stock, not of the
    # live account) — the fresh record does not carry it, so copy
    # it over before the gate runs. Accounts added before the
    # cleanup feature have no flag and skip the no-services/no-keys
    # check below.
    try:
        _stored = json.loads(
            ((db.get_render_account(account["id"]) or {})
             .get("verification") or "{}") or "{}") or {}
    except Exception:
        _stored = {}
    if _stored.get("cleanup_done"):
        record["cleanup_done"] = True
    # 1. Subscription/card rule — same as add. A recheck that
    # passes verification but fails the rule is a REJECTION.
    # BUT: if NO billing data came back at all, the billing read
    # failed silently — do NOT pull the account, it is unverified
    # (retry later).
    if _render_billing_data_missing(record):
        db.set_render_verification(account["id"], json.dumps(record))
        await bot.send_message(
            admin_id,
            f"⚠️ Render account #{account['id']} billing could NOT "
            f"be read right now.\n\n"
            f"Reason: billing_unreadable\n"
            f"Detail: the re-check returned no billing data "
            f"(plan, tier, billing status and card all missing) — "
            f"the account is NOT pulled and NOT rejected. Retry it "
            f"with /recheck_render {account['id']} once Render is "
            f"reachable.")
        return {"status": "unverified",
                "reason": "billing_unreadable",
                "detail": "no billing data returned"}
    if not _render_has_subscription_or_card(record):
        db.set_render_status(account["id"], "dead")
        db.set_render_verification(account["id"], json.dumps(record))
        await bot.send_message(
            admin_id,
            f"❌ Render account #{account['id']} FAILED its re-check "
            f"and was PULLED from the shop.\n\n"
            f"Reason: no_subscription_or_card\n"
            f"Detail: plan is {record.get('plan') or 'unknown'} with "
            f"no linked card — no paid subscription and no card.")
        return {"status": "rejected",
                "reason": "no_subscription_or_card",
                "detail": "no paid subscription and no linked card"}
    # 1b. Hobby + linked card -> auto-upgrade to Professional (Pro,
    # $19/month, charged on the next invoice) via requests, BEFORE
    # the gate so the gate sees the upgraded plan. A failed upgrade
    # NEVER pulls a sellable account from stock — it stays listed
    # at its current plan and the failure is reported to the admin.
    upgrade = await _attempt_render_upgrade(
        account["email"], account["password"], record,
        upgrade_fn=upgrade_fn)
    upgrade_line = _render_upgrade_line(upgrade)
    if upgrade.get("ok") and upgrade.get("plan_after"):
        result["plan"] = upgrade["plan_after"]
    # 2. Pre-listing test gate — same as add. NO cleanup re-run
    # here: if services/API keys are back on an account that was
    # supposed to be clean, the gate fails and the account is
    # pulled (the admin re-adds it to clean it again).
    prelisting_fn = prelisting_fn or _prelisting_test_requests
    gate = await prelisting_fn(account["email"], account["password"],
                               record)
    if not gate.get("ran"):
        # Verification itself passed — the environment failed, not
        # the account. Keep the account exactly as it is (still
        # listed) and tell the admin to retry the recheck.
        db.set_render_verification(account["id"], json.dumps(record))
        _gate_unavail_msg = (
            f"⚠️ Render account #{account['id']} re-check could NOT "
            f"complete the pre-listing test.\n\n"
            f"Reason: prelisting_unavailable\n"
            f"Detail: {gate.get('detail')}\n\n"
            f"It stays in stock — retry with "
            f"/recheck_render {account['id']} once Render is "
            f"reachable.")
        if upgrade_line:
            _gate_unavail_msg += f"\n\n{upgrade_line}"
        await bot.send_message(admin_id, _gate_unavail_msg)
        return {"status": "unverified",
                "reason": "prelisting_unavailable",
                "detail": gate.get("detail") or "",
                "upgrade": upgrade}
    if not gate.get("ok"):
        db.set_render_status(account["id"], "dead")
        db.set_render_verification(account["id"], json.dumps(record))
        await bot.send_message(
            admin_id,
            f"❌ Render account #{account['id']} FAILED its re-check "
            f"and was PULLED from the shop.\n\n"
            f"Reason: prelisting_test_failed\n"
            f"Detail: failed check "
            f"{gate.get('failed_check') or '?'} — "
            f"{gate.get('detail')}\n\n"
            f"The account is NOT listed until it is cleaned and "
            f"re-added.")
        return {"status": "rejected",
                "reason": "prelisting_test_failed",
                "detail": (f"failed check "
                           f"{gate.get('failed_check') or '?'}: "
                           f"{gate.get('detail') or ''}")}
    if result.get("cached"):
        # The gate just re-proved this cached record live — stamp
        # it fresh so the next recheck within 10 minutes can reuse
        # it again instead of re-verifying.
        record["checked_at"] = _utcnow()
    db.set_render_verification(account["id"], json.dumps(record))
    _store_listing_fields(db, account["id"], result)
    if account.get("status") == "dead":
        db.set_render_status(account["id"], "available")
    await _send_captures(bot, admin_id, record, account["id"],
                         "re-check")
    _recheck_msg = (
        f"✅ Render account #{account['id']} re-checked OK — still in "
        f"stock.\n\n{render_verification_text(record)}")
    if upgrade_line:
        _recheck_msg += f"\n\n{upgrade_line}"
    await bot.send_message(admin_id, _recheck_msg)
    return {"status": "verified", "record": record,
            "upgrade": upgrade}


async def _accept_render_add(bot, db, admin_id: int, email: str,
                             password: str, verify_fn=None,
                             capture_dir: str | None = None,
                             schedule: bool = True,
                             cleanup_fn=None,
                             prelisting_fn=None,
                             upgrade_fn=None,
                             refresh_fn=None) -> dict:
    """Insert the account as 'verifying' and start background
    verification IMMEDIATELY — no plan question, no price question.
    Returns {"status": "accepted", "account": ..., "message": ack,
    "verify_task": Task|coroutine}."""
    account = db.add_render_account(email, password, plan=None,
                                    price=None, status="verifying")
    ack = render_add_ack_text(email, account["id"])
    await bot.send_message(admin_id, ack)
    coro = verify_render_and_report(bot, db, admin_id, account,
                                    verify_fn=verify_fn,
                                    capture_dir=capture_dir,
                                    cleanup_fn=cleanup_fn,
                                    prelisting_fn=prelisting_fn,
                                    upgrade_fn=upgrade_fn,
                                    refresh_fn=refresh_fn)
    task = asyncio.create_task(coro) if schedule else coro
    return {"status": "accepted", "email": email, "account": account,
            "message": ack, "verify_task": task}


async def handle_render_add(bot, db, admin_id: int, text: str,
                            verify_fn=None,
                            capture_dir: str | None = None,
                            schedule: bool = True,
                            cleanup_fn=None,
                            prelisting_fn=None,
                            upgrade_fn=None,
                            refresh_fn=None) -> dict:
    """Admin add flow, ONE message: `email:password` (split on the
    FIRST colon — the password may itself contain colons),
    `email password` (space-separated), or a bare email (the
    password comes next — the caller keeps the email and calls
    handle_render_add_password with the next message).

    Returns:
      {"status": "invalid", "message": <formats message>} — not a
        credential; the caller sends the message and stays in the
        add flow.
      {"status": "need_password", "email": ..., "message": <ask for
        the password>} — the caller sends the message and waits for
        the password (never echoes it back).
      {"status": "accepted", ...} — the account is inserted as
        'verifying' and background verification is already running;
        the ack message was sent. NO plan question anywhere."""
    email, password = parse_single_credential(text or "")
    if email is None:
        message = ("That does not look like an email. "
                   + RENDER_ADD_FORMATS)
        return {"status": "invalid", "message": message}
    if password is None:
        message = (
            "Now send the Render login PASSWORD for this account.\n\n"
            "⚠️ I will delete this message after storing it, and the "
            "password is never shown anywhere — it is only used to log "
            "into Render for the verification and the transfer.")
        return {"status": "need_password", "email": email,
                "message": message}
    return await _accept_render_add(bot, db, admin_id, email, password,
                                    verify_fn=verify_fn,
                                    capture_dir=capture_dir,
                                    schedule=schedule,
                                    cleanup_fn=cleanup_fn,
                                    prelisting_fn=prelisting_fn,
                                    upgrade_fn=upgrade_fn,
                                    refresh_fn=refresh_fn)


async def handle_render_add_password(bot, db, admin_id: int,
                                     email: str, password: str,
                                     verify_fn=None,
                                     capture_dir: str | None = None,
                                     schedule: bool = True,
                                     cleanup_fn=None,
                                     prelisting_fn=None,
                                     upgrade_fn=None,
                                     refresh_fn=None) -> dict:
    """The password half of the add flow (after a bare email):
    straight to background verification — no plan question."""
    return await _accept_render_add(bot, db, admin_id, email, password,
                                    verify_fn=verify_fn,
                                    capture_dir=capture_dir,
                                    schedule=schedule,
                                    cleanup_fn=cleanup_fn,
                                    prelisting_fn=prelisting_fn,
                                    upgrade_fn=upgrade_fn,
                                    refresh_fn=refresh_fn)


async def run_render_bulk(bot, db, admin_id: int, entries,
                          verify_fn=None,
                          capture_dir: str | None = None,
                          cleanup_fn=None,
                          prelisting_fn=None,
                          upgrade_fn=None,
                          refresh_fn=None) -> dict:
    """Bulk verify+capture, one account at a time (sequential logins
    — Render rate-limits parallel logins from one IP). Each account
    gets its own capture + details image; the admin gets a
    per-account line and a final summary. `entries` is a list of
    (email, password). Each account must ALSO pass the
    subscription/card rule, the delete-on-add cleanup, and the
    final pre-listing test gate before it is listed — a failure at
    any of those stops that account (rejected, or left unverified
    when the step could not run) and the bulk run continues with
    the next account. Hobby accounts with a linked card are
    auto-upgraded to Professional ($19/month, charged on the next
    invoice) before the gate; a failed upgrade never blocks
    listing. Returns {"live": [...], "rejected": [...],
    "unverified": [...], "upgraded": [...],
    "upgrade_failed": [...]} (emails only — passwords are never put
    in a message)."""
    live = []
    rejected = []
    unverified = []
    upgraded = []
    upgrade_failed = []
    for email, password in entries:
        account = db.add_render_account(email, password,
                                        status="verifying")
        cap_dir = capture_dir or render_capture_dir(account["id"])
        capture_path = os.path.join(cap_dir, "capture.png")
        details_path = os.path.join(cap_dir, "details.png")
        if verify_fn is None:
            result = await verify_render_account(
                email, password, capture_path=capture_path,
                details_path=details_path)
        else:
            result = await verify_fn(email, password,
                                     capture_path=capture_path,
                                     details_path=details_path)
        if not result.get("ok"):
            if result.get("reason") == "verification_unavailable" or \
                    _is_render_transient_failure(result):
                # Environment failure (rate limit / network /
                # proxy) — NOT rejected, NOT listed. (Belt and
                # braces: the requests path already normalizes
                # transient failures to verification_unavailable.)
                unverified.append((email, result.get("detail") or ""))
                await bot.send_message(
                    admin_id,
                    f"⚠️ Render #{account['id']} ({email}) could NOT "
                    f"be verified right now (verification "
                    f"unavailable) — NOT rejected, NOT listed. "
                    f"Retry it later with "
                    f"/recheck_render {account['id']}.")
                continue
            db.set_render_status(account["id"], "dead")
            rejected.append((email, result.get("reason") or "unknown",
                             result.get("detail") or ""))
            await bot.send_message(
                admin_id,
                f"❌ Render #{account['id']} ({email}) REJECTED — "
                f"{result.get('reason')}: {result.get('detail')}")
            continue
        record = result.get("record") or {}
        # 1. Subscription/card rule — same as single add.
        # BUT: if NO billing data came back at all, the billing read
        # failed silently — do NOT reject, it is unverified.
        if _render_billing_data_missing(record):
            db.set_render_verification(account["id"],
                                       json.dumps(record))
            unverified.append((email, "billing unreadable"))
            await bot.send_message(
                admin_id,
                f"⚠️ Render #{account['id']} ({email}) billing could "
                f"NOT be read right now — NOT rejected, NOT listed. "
                f"Retry it later with /recheck_render "
                f"{account['id']}.")
            continue
        if not _render_has_subscription_or_card(record):
            db.set_render_status(account["id"], "dead")
            db.set_render_verification(account["id"],
                                       json.dumps(record))
            rejected.append((email, "no_subscription_or_card",
                             "no paid subscription and no linked card"))
            await bot.send_message(
                admin_id,
                f"❌ Render #{account['id']} ({email}) REJECTED — "
                f"no_subscription_or_card: plan is "
                f"{record.get('plan') or 'unknown'} with no linked "
                f"card.")
            continue
        # 1b. Hobby + linked card -> auto-upgrade (TIER3 first, then
        # Professional) before the gate. A failed upgrade never
        # blocks listing.
        upgrade = await _attempt_render_upgrade(
            email, password, record, upgrade_fn=upgrade_fn)
        upgrade_line = _render_upgrade_line(upgrade)
        if upgrade.get("ok") and upgrade.get("plan_after"):
            result["plan"] = upgrade["plan_after"]
            upgraded.append((account["id"], email,
                             upgrade.get("plan_before") or "Hobby",
                             upgrade.get("plan_after") or "Professional"))
        elif upgrade.get("ran"):
            upgrade_failed.append((account["id"], email,
                                   upgrade.get("reason") or ""))
        # 2. Delete-on-add cleanup.
        _cleanup = cleanup_fn or _cleanup_render_account_requests
        cleanup = await _cleanup(email, password, record)
        if not cleanup.get("ran"):
            unverified.append((email, "cleanup could not run"))
            await bot.send_message(
                admin_id,
                f"⚠️ Render #{account['id']} ({email}) cleanup could "
                f"NOT run right now ({cleanup.get('detail') or ''}) — "
                f"NOT rejected, NOT listed. Retry it later with "
                f"/recheck_render {account['id']}.")
            continue
        if not cleanup.get("ok"):
            db.set_render_status(account["id"], "dead")
            db.set_render_verification(account["id"],
                                       json.dumps(record))
            rejected.append((email, "cleanup_incomplete",
                             cleanup.get("detail") or ""))
            await bot.send_message(
                admin_id,
                f"❌ Render #{account['id']} ({email}) REJECTED — "
                f"cleanup_incomplete: {cleanup.get('detail')}")
            continue
        record["cleanup_done"] = True
        record["cleanup_summary"] = cleanup.get("detail") or ""
        db.set_render_verification(account["id"], json.dumps(record))
        # 3. Pre-listing test gate.
        _gate = prelisting_fn or _prelisting_test_requests
        gate = await _gate(email, password, record)
        if not gate.get("ran"):
            unverified.append((email, "pre-listing test could not run"))
            await bot.send_message(
                admin_id,
                f"⚠️ Render #{account['id']} ({email}) pre-listing "
                f"test could NOT run right now "
                f"({gate.get('detail') or ''}) — NOT rejected, NOT "
                f"listed. Retry it later with "
                f"/recheck_render {account['id']}.")
            continue
        if not gate.get("ok"):
            db.set_render_status(account["id"], "dead")
            db.set_render_verification(account["id"],
                                       json.dumps(record))
            rejected.append((email, "prelisting_test_failed",
                             f"failed check "
                             f"{gate.get('failed_check') or '?'}: "
                             f"{gate.get('detail') or ''}"))
            await bot.send_message(
                admin_id,
                f"❌ Render #{account['id']} ({email}) REJECTED — "
                f"prelisting_test_failed: failed check "
                f"{gate.get('failed_check') or '?'} — "
                f"{gate.get('detail')}")
            continue
        # 3b. Post-cleanup refresh (same as single add): the record
        # still lists the services the cleanup just deleted — re-read
        # the live inventory before saving + displaying it. If the
        # re-read fails, do NOT list on a stale record. Only runs
        # on a REAL verify (or an explicitly injected refresh_fn);
        # a synthetic record from an injected verify_fn is skipped.
        refresh = {"ok": True}
        if refresh_fn is not None or verify_fn is None:
            _refresh = refresh_fn or \
                refresh_render_record_after_cleanup
            refresh = await _refresh(email, password, record)
        if not refresh.get("ok"):
            db.set_render_verification(account["id"],
                                       json.dumps(record))
            unverified.append((email, refresh.get("detail") or ""))
            await bot.send_message(
                admin_id,
                f"⚠️ Render #{account['id']} ({email}) passed the "
                f"pre-listing test, but the post-cleanup refresh "
                f"could NOT re-read its resources "
                f"({refresh.get('detail') or ''}) — NOT listed, NOT "
                f"rejected. Retry it later with "
                f"/recheck_render {account['id']}.")
            continue
        result["services"] = record.get("services") or []
        db.set_render_verification(account["id"], json.dumps(record))
        db.set_render_status(account["id"], "available")
        _store_listing_fields(db, account["id"], result)
        live.append((account["id"], email, result.get("plan")))
        await _send_captures(bot, admin_id, record, account["id"], "")
        _live_msg = (
            f"✅ Render #{account['id']} ({email}) VERIFIED and listed.\n\n"
            f"{render_verification_text(record)}")
        if upgrade_line:
            _live_msg += f"\n\n{upgrade_line}"
        await bot.send_message(admin_id, _live_msg)
    # Report the REAL plans, not hardcoded labels: an upgrade is
    # "Pro → Scale" when that is what happened.
    _upgraded_to_scale = [u for u in upgraded
                          if str(u[3]).lower() in
                          ("scale", "enterprise", "organization")]
    _upgraded_to_pro = [u for u in upgraded
                        if u not in _upgraded_to_scale]
    summary = (f"🎨 Render bulk-add done.\n\n"
               f"✅ Verified + live: {len(live)}\n"
               f"❌ Rejected: {len(rejected)}\n"
               f"⚠️ Could not verify (retry later): {len(unverified)}\n"
               f"⬆️ Upgraded: {len(upgraded)}\n"
               f"⚠️ Upgrade failed: {len(upgrade_failed)}\n")
    if live:
        summary += "\nLive:\n" + "\n".join(
            f"• #{i} — {e} — {p}" for i, e, p in live)
    if _upgraded_to_scale:
        summary += "\nUpgraded to Scale (CUSTOM pricing, NOT " \
                   "$19/month):\n" + "\n".join(
                       f"• #{i} — {e} ({pb} → {pa})"
                       for i, e, pb, pa in _upgraded_to_scale)
    if _upgraded_to_pro:
        summary += "\nUpgraded to Professional ($19/month, " \
                   "charged on the next invoice):\n" + "\n".join(
                       f"• #{i} — {e} ({pb} → {pa})"
                       for i, e, pb, pa in _upgraded_to_pro)
    if upgrade_failed:
        summary += "\nUpgrade failed:\n" + \
            "\n".join(f"• #{i} — {e} — {r}" for i, e, r in
                      upgrade_failed)
    if rejected:
        summary += "\nRejected:\n" + "\n".join(
            f"• {e} — {r}" for e, r, _d in rejected)
    if unverified:
        summary += "\nCould not verify (NOT rejected — retry with " \
                   "/recheck_render <id>):\n" + "\n".join(
                       f"• {e}" for e, _d in unverified)
    await bot.send_message(admin_id, summary)
    return {"live": live, "rejected": rejected,
            "unverified": unverified, "upgraded": upgraded,
            "upgrade_failed": upgrade_failed}


async def handle_render_bulk_add(bot, db, admin_id: int, text: str,
                                 verify_fn=None,
                                 capture_dir: str | None = None,
                                 schedule: bool = True,
                                 cleanup_fn=None,
                                 prelisting_fn=None,
                                 upgrade_fn=None,
                                 refresh_fn=None) -> dict:
    """Admin bulk-add: `email:password` lines (or a file's text),
    max RENDER_BULK_MAX (100) per batch. Parses, inserts each as
    'verifying', acks, and runs the per-account verify+capture in
    the background. Returns {"status": "invalid"|"accepted",
    "count": n, "skipped": [line numbers], "capped": bool,
    "message": ack, "bulk_task": Task|coroutine}."""
    parsed = parse_render_accounts(text or "")
    entries = parsed["accounts"]
    if not entries:
        return {"status": "invalid",
                "message": "No valid accounts found. Send one "
                           "`email:password` per line (or upload a "
                           ".txt file).",
                "skipped": parsed["skipped"]}
    capped = len(entries) > RENDER_BULK_MAX
    if capped:
        entries = entries[:RENDER_BULK_MAX]
    ack = (f"🎨 Got {len(entries)} Render accounts — verifying each "
           f"in the background now (logging into render.com…). I "
           f"will read the real plan automatically for each one. "
           f"You will get a per-account summary.")
    if capped:
        ack += (f"\n\n⚠️ {len(parsed['accounts'])} accounts — I take "
                f"the first {RENDER_BULK_MAX} in this batch, send "
                f"the rest later.")
    await bot.send_message(admin_id, ack)
    coro = run_render_bulk(bot, db, admin_id, entries,
                           verify_fn=verify_fn, capture_dir=capture_dir,
                           cleanup_fn=cleanup_fn,
                           prelisting_fn=prelisting_fn,
                           upgrade_fn=upgrade_fn,
                           refresh_fn=refresh_fn)
    task = asyncio.create_task(coro) if schedule else coro
    return {"status": "accepted", "count": len(entries),
            "skipped": parsed["skipped"], "capped": capped,
            "message": ack, "bulk_task": task}


async def handle_render_bulk_recheck(bot, db, admin_id: int,
                                     verify_fn=None,
                                     prelisting_fn=None,
                                     capture_dir: str | None = None,
                                     schedule: bool = True,
                                     upgrade_fn=None) -> dict:
    """Admin bulk recheck (owner 2026-12-06): re-verify EVERY
    Render account currently in stock (status 'available') in one
    go, sequentially (Render rate-limits parallel logins from one
    IP, same as bulk-add). Reuses recheck_render_and_report per
    account, so each account gets the same treatment as a single
    recheck: the subscription/card rule, the pre-listing test gate
    (the cleanup-held check only for accounts that went through
    the cleanup), and a pull from stock on failure. Hobby accounts
    with a linked card are auto-upgraded to Professional on the
    recheck (a failed upgrade never pulls an account). The admin
    gets a per-account line (from each single recheck) plus a final
    summary: how many still qualify, how many were pulled and why,
    and which were upgraded to Pro / already Pro / failed to
    upgrade. Returns {"status": "accepted"|"done", "count": n,
    "bulk_task": Task|coroutine} — the task result is
    {"still_listed": [...], "pulled": [...], "unverified": [...],
    "upgraded": [...], "already_pro": [...],
    "upgrade_failed": [...]} with (id, email) pairs (pulled also
    carries the reason; upgrade_failed also carries the reason).
    NOTE: the bot.py command that calls this (e.g.
    /recheckall_render) is wired by the parent — this module only
    provides the entry point."""
    lister = getattr(db, "list_render_accounts", None)
    accounts = []
    if lister is not None:
        try:
            accounts = lister("available") or []
        except Exception as exc:
            log.warning("render bulk recheck: list failed: %s", exc)
            accounts = []
    if not accounts:
        await bot.send_message(
            admin_id, "🎨 No Render accounts in stock to recheck.")
        return {"status": "done", "count": 0, "still_listed": [],
                "pulled": [], "unverified": []}
    await bot.send_message(
        admin_id,
        f"🎨 Rechecking {len(accounts)} Render accounts in stock, "
        f"one by one (subscription/card rule + pre-listing test "
        f"for each)…")

    async def _run():
        still, pulled, unverified = [], [], []
        upgraded, already_pro, upgrade_failed = [], [], []
        for account in accounts:
            row = db.get_render_account(account["id"]) or account
            if (row or {}).get("status") != "available":
                continue
            result = await recheck_render_and_report(
                bot, db, admin_id, row, verify_fn=verify_fn,
                prelisting_fn=prelisting_fn,
                capture_dir=capture_dir,
                upgrade_fn=upgrade_fn)
            upgrade = result.get("upgrade") or {}
            if upgrade.get("ran") and upgrade.get("ok"):
                # Keep the real plans so the report says what
                # actually happened (e.g. "Pro → Scale"), not a
                # hardcoded "Hobby → Professional".
                upgraded.append((row["id"], row["email"],
                                 upgrade.get("plan_before") or "Hobby",
                                 upgrade.get("plan_after") or "Professional"))
            elif upgrade.get("ran"):
                upgrade_failed.append(
                    (row["id"], row["email"],
                     upgrade.get("reason") or "upgrade_failed"))
            elif upgrade.get("reason") == "not_hobby":
                already_pro.append((row["id"], row["email"],
                                    upgrade.get("plan_before")
                                    or (row or {}).get("plan")
                                    or "Pro"))
            if result.get("status") == "verified":
                still.append((row["id"], row["email"]))
            elif result.get("status") == "rejected":
                pulled.append((row["id"], row["email"],
                               result.get("reason") or "unknown"))
            else:
                unverified.append((row["id"], row["email"]))
        # Report the REAL plans, not hardcoded labels: an upgrade
        # is "Pro → Scale" when that is what happened, and an
        # already-paid account is "Already Scale" when it is TIER3.
        _upgraded_to_scale = [u for u in upgraded
                              if str(u[3]).lower() in
                              ("scale", "enterprise", "organization")]
        _upgraded_to_pro = [u for u in upgraded
                            if u not in _upgraded_to_scale]
        _already_scale = [a for a in already_pro
                          if str(a[2]).lower() in
                          ("scale", "enterprise", "organization")]
        _already_pro = [a for a in already_pro
                        if a not in _already_scale]
        summary = (f"🎨 Render bulk recheck done.\n\n"
                   f"✅ Still in stock: {len(still)}\n"
                   f"❌ Pulled from stock: {len(pulled)}\n"
                   f"⚠️ Could not recheck (retry later): "
                   f"{len(unverified)}\n"
                   f"⬆️ Upgraded: {len(upgraded)}\n"
                   f"✅ Already on a paid plan: {len(already_pro)}\n"
                   f"⚠️ Upgrade failed: {len(upgrade_failed)}\n")
        if still:
            summary += "\nStill in stock:\n" + "\n".join(
                f"• #{i} — {e}" for i, e in still)
        if _upgraded_to_scale:
            summary += "\nUpgraded to Scale (CUSTOM pricing, NOT " \
                       "$19/month):\n" + "\n".join(
                           f"• #{i} — {e} ({pb} → {pa})"
                           for i, e, pb, pa in _upgraded_to_scale)
        if _upgraded_to_pro:
            summary += "\nUpgraded to Professional ($19/month, " \
                       "charged on the next invoice):\n" + "\n".join(
                           f"• #{i} — {e} ({pb} → {pa})"
                           for i, e, pb, pa in _upgraded_to_pro)
        if _already_scale:
            summary += "\nAlready Scale (no upgrade needed):\n" + \
                "\n".join(f"• #{i} — {e}" for i, e, _p in _already_scale)
        if _already_pro:
            summary += "\nAlready Pro (no upgrade needed):\n" + \
                "\n".join(f"• #{i} — {e}" for i, e, _p in _already_pro)
        if upgrade_failed:
            summary += "\nUpgrade failed:\n" + \
                "\n".join(f"• #{i} — {e} — {r}" for i, e, r in
                          upgrade_failed)
        if pulled:
            summary += "\nPulled from stock:\n" + "\n".join(
                f"• #{i} — {e} — {r}" for i, e, r in pulled)
        if unverified:
            summary += "\nCould not recheck (NOT pulled — retry with " \
                       "/recheck_render <id>):\n" + "\n".join(
                           f"• #{i} — {e}" for i, e in unverified)
        await bot.send_message(admin_id, summary)
        return {"still_listed": still, "pulled": pulled,
                "unverified": unverified, "upgraded": upgraded,
                "already_pro": already_pro,
                "upgrade_failed": upgrade_failed}

    coro = _run()
    if schedule:
        task = asyncio.create_task(coro)
        return {"status": "accepted", "count": len(accounts),
                "bulk_task": task}
    result = await coro
    return {"status": "done", "count": len(accounts), **result}


def find_render_order_awaiting_email(db, buyer_id: int):
    """The buyer's most recent PAID Render order that still needs
    an email (no transfer yet, or the latest transfer failed with
    email_in_use). None when the db does not offer the lookup."""
    fn = getattr(db, "get_render_order_awaiting_email", None)
    if fn is None:
        return None
    return fn(int(buyer_id))


def find_render_order_awaiting_link(db, buyer_id: int):
    """The buyer's most recent PAID Render order whose transfer is
    waiting for the confirmation LINK (status email_sent).
    (None, None) when the db does not offer the lookup."""
    fn = getattr(db, "get_render_order_awaiting_link", None)
    if fn is None:
        return None, None
    return fn(int(buyer_id))


async def deliver_render_fallback(bot, db, order, account,
                                  transfer_id: int, reason: str,
                                  detail: str = "", why: str = "",
                                  buyer_email: str | None = None) -> None:
    """THE GENERAL FAILURE FALLBACK: for ANY failed transfer, the
    buyer gets the OLD email + password — the ORIGINAL working
    credentials — so they can log in and use the account right
    away, and is told the email transfer did not go through and
    they can change the email themselves later. A paid buyer is
    NEVER left with nothing. The failure + fallback delivery are
    recorded in render_transfers, and the ADMIN is told the exact
    reason. Sets status="failed" + fallback_delivered=1."""
    buyer_id = _order_buyer_id(order)
    db.set_render_transfer_status(
        transfer_id, "failed",
        f"{reason}: {detail} — fallback delivered (original "
        f"credentials sent to the buyer)",
        fallback_delivered=True)
    buyer_text = (
        "⚠️ The email transfer did not go through"
        + (f" — {why}" if why else "") + ".\n\n"
        "Here are the ORIGINAL working credentials — log in with "
        "these right now and the account is yours:\n"
        f"Email: {account['email']}\n"
        f"Password: {account['password']}\n\n"
        "Log into render.com with the email + password above. You "
        "can change the email to your own later from Account "
        "Settings (Render will send you a new confirmation link).\n\n"
        f"Order #{order['id']}")
    try:
        await bot.send_message(buyer_id, buyer_text)
    except Exception as exc:
        log.warning("could not send Render fallback credentials to "
                    "buyer %s: %s", buyer_id, exc)
    admin_id = _nexa_admin_id()
    if admin_id is None:
        return
    try:
        await bot.send_message(
            admin_id,
            f"⚠️ Render transfer FAILED — order #{order['id']}\n"
            f"Buyer: {buyer_id}\n"
            f"Buyer email: {buyer_email or ''}\n"
            f"Render account id: {account['id']}\n"
            f"Reason: {reason}\n"
            f"Detail: {detail}\n\n"
            "The buyer was given the ORIGINAL email + password as "
            "a fallback (they can log in right now). Fix the "
            "account / transfer manually, or REFUND them.")
    except Exception as exc:
        log.warning("could not notify admin of failed transfer: %s", exc)


def _render_failed_email_attempts(db, order_id: int) -> int:
    """How many failed Render transfer attempts this order has had
    (transfer rows with status failed). The bot asks the buyer for
    a different email up to 2 times, so up to 3 attempts total."""
    try:
        transfers = db.list_render_transfers(int(order_id)) or []
    except Exception:
        return 0
    return sum(1 for t in transfers if t.get("status") == "failed")


async def start_render_transfer(bot, db, order, account,
                                buyer_email: str, transfer_id: int,
                                transfer_fn=None, verify_fn=None,
                                capture_dir: str | None = None,
                                driver=None, http_client=None,
                                liveness_fn=None) -> dict:
    """The background Render transfer (run inside an asyncio task
    by the caller so the bot stays multi-use):
      1. PRE-TRANSFER RE-TEST: verify the account AGAIN right
         before the transfer. If it fails now for a genuine
         account reason (password changed, suspended, login
         blocked), DO NOT transfer — pull it from stock, tell the
         admin exactly why, and give the buyer the OLD credentials
         as a fallback. If it fails for an ENVIRONMENT reason
         (verification_unavailable / rate limited / network /
         proxy), the transfer is DELAYED instead: the account
         stays listed, NO fallback is sent, the buyer is told it
         will be retried, and the admin is told to retry it.
      2. Submit the email change (requests retry 2 → browser).
      3. On success: transfer row -> email_sent, and the buyer is
         asked to PASTE the confirmation link (never click it).
         The password is NOT sent yet and the order is NOT marked
         delivered until the link is confirmed + verified by login.
      4. email_in_use (the buyer's email already belongs to
         ANOTHER Render account): NEVER retried — the buyer is told
         in Arabic to send a DIFFERENT email, and gets the OLD
         credentials meanwhile. A fresh email restarts the
         transfer.
      5. Any other failure: the GENERAL FALLBACK.
    Returns {"status": "email_sent"|"blocked"|"email_in_use"|
    "failed"|"delayed", ...}."""
    buyer_id = _order_buyer_id(order)

    async def _progress(stage: str):
        try:
            await bot.send_message(buyer_id, f"🎨 {stage}")
        except Exception:
            pass

    # 1. Pre-transfer re-test.
    await _progress("re-testing the account before the transfer…")
    _fresh = None
    if verify_fn is None:
        # Rate-limit bypass (cache): the account was verified
        # within the last 10 minutes — do NOT run the full
        # ~12-call verification again. A light liveness check
        # (sign-in + billing, 2 calls) proves it is still alive
        # with its plan/card, and the fresh stored record is the
        # delivery proof.
        _fresh = _render_fresh_stored_verification(db, account["id"])
    if _fresh is not None:
        # Rate-limit fix (2026-12-07, order #17): when the stored
        # verification is VERY fresh (under 5 minutes), skip the
        # liveness sign-in entirely and trust the cached record.
        # The liveness check signs in again, and that extra sign-in
        # is what trips Render's per-IP rate limit when several
        # transfers run close together. The transfer itself signs
        # in right after and proves the account is alive, so
        # nothing is lost by skipping it.
        _very_fresh = _render_fresh_stored_verification(
            db, account["id"], ttl_seconds=300)
        if _very_fresh is not None:
            retest = {"ok": True, "record": dict(_very_fresh),
                      "plan": _very_fresh.get("plan"),
                      "credits": _very_fresh.get("credits"),
                      "services": _very_fresh.get("services") or [],
                      "cached": True, "liveness": False}
        else:
            _live_fn = liveness_fn or _render_liveness_check_requests
            _live = await _live_fn(account["email"], account["password"])
            if _live.get("ok"):
                # The liveness check's fresh plan/card/billing win
                # over the cached record's (the plan can change
                # between verifications, e.g. an upgrade).
                _cached_record = dict(_fresh)
                if _live.get("plan"):
                    _cached_record["plan"] = _live["plan"]
                if _live.get("tier"):
                    _cached_record["tier"] = _live["tier"]
                if _live.get("payment_method"):
                    _cached_record["payment_method"] = \
                        _live["payment_method"]
                if _live.get("billing_status"):
                    _cached_record["billing_status"] = \
                        _live["billing_status"]
                if _live.get("pay_method") is not None:
                    _cached_record["pay_method"] = _live["pay_method"]
                retest = {"ok": True, "record": _cached_record,
                          "plan": _live.get("plan") or _fresh.get("plan"),
                          "credits": _fresh.get("credits"),
                          "services": _fresh.get("services") or [],
                          "cached": True, "liveness": True}
            else:
                retest = {"ok": False, "reason": _live.get("reason"),
                          "detail": _live.get("detail"), "cached": True}
    elif verify_fn is None:
        retest = await verify_render_account(
            account["email"], account["password"])
    else:
        retest = await verify_fn(account["email"], account["password"])
    # The re-test's fresh record becomes the delivery proof.
    if retest.get("ok") and retest.get("record"):
        db.set_render_verification(account["id"],
                                   json.dumps(retest["record"]))
    if not retest.get("ok"):
        reason = retest.get("reason") or "unknown"
        detail = retest.get("detail") or ""
        if reason == "verification_unavailable" or \
                _is_render_transient_failure(retest):
            # ENVIRONMENT failure, not the account (order #11,
            # 2026-12-07: Render rate-limited the re-test 3/3 and
            # the browser fallback failed with a proxy error — the
            # account itself was fine, but the old code marked it
            # dead and sent the fallback anyway). Do NOT pull the
            # account from stock, do NOT send the fallback as a
            # failure. The transfer is DELAYED: the buyer is told
            # it will be retried, the admin is told to retry it,
            # and the transfer row stays pending (nothing was sent
            # yet). Only a genuine credential/account failure may
            # mark the account dead (the branch below).
            await bot.send_message(
                buyer_id,
                "⏳ The transfer is DELAYED — Render is temporarily "
                "unreachable right now (rate-limited), so I could "
                "not run the final check on the account.\n\n"
                "The account itself is fine and still yours — I "
                "will retry the transfer shortly. You do not need "
                "to do anything, and you do NOT need to send a new "
                f"email.\n\nOrder #{order['id']}")
            admin_id = _nexa_admin_id()
            if admin_id is not None:
                try:
                    await bot.send_message(
                        admin_id,
                        f"⏳ Render transfer DELAYED by an "
                        f"environment failure — order #{order['id']}\n"
                        f"Buyer: {buyer_id}\n"
                        f"Buyer email: {buyer_email}\n"
                        f"Render account id: {account['id']}\n"
                        f"Reason: {reason}\n"
                        f"Detail: {detail}\n\n"
                        "The account was NOT pulled from stock "
                        "(still available) and the buyer was NOT "
                        "sent fallback credentials — this was "
                        "Render rate-limiting / the network, not a "
                        "bad account. Retry the transfer once "
                        "Render is reachable (wait a few minutes "
                        "between attempts — Render rate-limits "
                        "sign-ins from one IP).")
                except Exception as exc:
                    log.warning("could not notify admin of delayed "
                                "transfer: %s", exc)
            return {"status": "delayed", "reason": reason,
                    "detail": detail}
        db.set_render_status(account["id"], "dead")
        await bot.send_message(
            buyer_id,
            "⏳ The transfer is DELAYED — the account failed its "
            "final check just before the transfer, so I did not move "
            "it.\n\n"
            "Try these ORIGINAL credentials — they may still work:\n"
            f"Email: {account['email']}\n"
            f"Password: {account['password']}\n\n"
            "If they do not work, the admin will fix the account or "
            "refund you — you will hear back shortly.")
        await deliver_render_fallback(
            bot, db, order, account, transfer_id,
            f"pre-transfer re-test failed: {reason}", detail,
            why="the account failed its final check",
            buyer_email=buyer_email)
        admin_id = _nexa_admin_id()
        if admin_id is not None:
            try:
                await bot.send_message(
                    admin_id,
                    f"⛔ Render transfer BLOCKED by the pre-transfer "
                    f"re-test — order #{order['id']}\n"
                    f"Buyer: {buyer_id}\n"
                    f"Buyer email: {buyer_email}\n"
                    f"Render account id: {account['id']}\n"
                    f"Reason: {reason}\n"
                    f"Detail: {detail}\n\n"
                    "The account was pulled from stock (status dead). "
                    "The buyer HAS ALREADY PAID — the fallback "
                    "credentials were sent to them (they may not work, "
                    "the re-test failed) — fix the account and transfer "
                    "it manually, or REFUND them.")
            except Exception as exc:
                log.warning("could not notify admin of blocked "
                            "transfer: %s", exc)
        return {"status": "blocked", "reason": reason, "detail": detail}

    # 2. Submit the email change.
    if transfer_fn is None:
        result = await transfer_render_account(
            account, buyer_email, driver=driver,
            http_client=http_client, on_progress=_progress)
    else:
        result = await transfer_fn(account, buyer_email)
    if result.get("ok"):
        db.set_render_transfer_status(
            transfer_id, "email_sent",
            "verification email sent — waiting for the buyer to "
            "paste the confirmation link")
        await bot.send_message(
            buyer_id,
            "📬 The verification email was sent to "
            f"{buyer_email} — check your inbox (AND spam).\n\n"
            "⚠️ Do NOT click the link inside it. PASTE the "
            "confirmation link here in this chat and I will confirm "
            "the transfer for you myself.\n\n"
            "You have 15 minutes — if you do not send the link in "
            "time, I will send you the original login details "
            "instead so you can use the account right away.")
        return {"status": "email_sent", "transfer_id": transfer_id}
    reason = result.get("reason") or "unknown"
    detail = result.get("detail") or ""
    if reason == "email_in_use":
        db.set_render_transfer_status(
            transfer_id, "failed",
            f"email_in_use: {detail} — buyer must send a different "
            "email; fallback credentials sent",
            fallback_delivered=True)
        # Ask for a different email — but only up to 2 times per
        # order (3 attempts total). After that the buyer already
        # has the fallback and the admin must step in.
        _asks_left = _render_failed_email_attempts(db, order["id"]) <= 2
        if _asks_left:
            try:
                await bot.send_message(
                    buyer_id,
                    "⚠️ هذا الإيميل لا يمكن استخدامه — لديه حساب Render "
                    "بالفعل، ولا يمكن نقل الحساب إليه.\n\n"
                    "أرسل إيميلاً مختلفاً (إيميل ليس لديه حساب Render) "
                    "وسأحوّل الحساب إليه فوراً.\n\n"
                    "وفي هذه الأثناء، هذه بيانات الدخول الأصلية "
                    "للحساب — يمكنك الدخول بها الآن:\n"
                    f"Email: {account['email']}\n"
                    f"Password: {account['password']}\n\n"
                    f"Order #{order['id']}")
            except Exception as exc:
                log.warning("could not send email_in_use message to "
                            "buyer %s: %s", buyer_id, exc)
        admin_id = _nexa_admin_id()
        if admin_id is not None:
            try:
                await bot.send_message(
                    admin_id,
                    f"⚠️ Render transfer FAILED (email already a Render "
                    f"account) — order #{order['id']}\n"
                    f"Buyer: {buyer_id}\n"
                    f"Buyer email: {buyer_email}\n"
                    f"Render account id: {account['id']}\n"
                    f"Reason: {reason}\n"
                    f"Detail: {detail}\n\n"
                    "The buyer was told (in Arabic) to send a DIFFERENT "
                    "email — a new email restarts the transfer — and was "
                    "given the original credentials as a fallback."
                    if _asks_left else
                    "The buyer already used up the 2 email asks for "
                    "this order — they were given the original "
                    "credentials as a fallback.")
            except Exception as exc:
                log.warning("could not notify admin of failed "
                            "transfer: %s", exc)
        return {"status": "email_in_use", "reason": reason,
                "detail": detail}
    await deliver_render_fallback(
        bot, db, order, account, transfer_id, reason, detail,
        why="the automatic transfer hit a problem",
        buyer_email=buyer_email)
    # Ask for a different email — up to 2 times per order (3
    # attempts total). A failed transfer is often the buyer's
    # email (already a Render account, or rejected by Render),
    # so a fresh email is worth one more try before the admin
    # has to step in. The fallback credentials were already
    # sent, so the buyer is not left with nothing either way.
    if _render_failed_email_attempts(db, order["id"]) <= 2:
        try:
            await bot.send_message(
                buyer_id,
                "⚠️ النقل فشل — جرّب إيميلاً مختلفاً وأرسله هنا "
                "وسأحاول النقل إليه مرة أخرى.\n\n"
                "تأكد إن الإيميل الجديد ليس لديه حساب Render.\n\n"
                f"Order #{order['id']}")
        except Exception as exc:
            log.warning("could not send retry-email ask to buyer "
                        "%s: %s", buyer_id, exc)
    return {"status": "failed", "reason": reason, "detail": detail}


async def handle_render_buyer_email(bot, db, order, account,
                                    buyer_email: str, transfer_fn=None,
                                    verify_fn=None,
                                    capture_dir: str | None = None,
                                    schedule: bool = True,
                                    driver=None,
                                    http_client=None) -> dict:
    """The buyer's reply with their email after a Render payment
    confirmed. Validates the email, records the transfer, and
    starts the transfer as a BACKGROUND task. Returns
    {"status": "invalid_email"|"started", "transfer": ..., "task":
    Task|coroutine, "message": ...}."""
    text = (buyer_email or "").strip()
    if not _EMAIL_RE.match(text):
        message = ("That does not look like an email address. Send the "
                   "email you want the Render account transferred to "
                   "(e.g. you@example.com).")
        return {"status": "invalid_email", "message": message}
    transfer = db.record_render_transfer(order["id"], account["id"],
                                         text, status="pending")
    ack = (f"📧 Got it — transferring the Render account to {text}.\n\n"
           "No admin approval needed — this is automatic. I am logging "
           "into Render now… I will tell you when the verification "
           "email is sent (check your inbox AND spam).")
    await bot.send_message(_order_buyer_id(order), ack)
    coro = start_render_transfer(bot, db, order, account, text,
                                 transfer["id"], transfer_fn=transfer_fn,
                                 verify_fn=verify_fn,
                                 capture_dir=capture_dir,
                                 driver=driver, http_client=http_client)
    task = asyncio.create_task(coro) if schedule else coro
    return {"status": "started", "transfer": transfer, "task": task,
            "message": ack}


async def handle_render_buyer_link(bot, db, order, account, transfer,
                                   link_text: str,
                                   confirm_fn=None, driver=None,
                                   http_client=None) -> dict:
    """The buyer PASTES the Render confirmation link (they must NOT
    click it). The bot opens it in an AUTHENTICATED session and
    verifies by logging in. On success: transfer verified, order
    marked delivered, the buyer gets the capture photos + the full
    delivery (password + full account summary). On failure: the
    GENERAL FALLBACK. Returns {"status": "no_link"|"verified"|
    "failed", ...}."""
    buyer_id = _order_buyer_id(order)
    buyer_email = transfer["buyer_email"]
    link = extract_render_confirmation_link(link_text or "")
    if not link:
        return {"status": "no_link",
                "message": "That message has no Render confirmation "
                           "link in it. Paste the link from the "
                           "verification email here (do NOT click it)."}
    await bot.send_message(
        buyer_id,
        "🔗 Got the confirmation link — opening it authenticated "
        "and verifying the transfer now…")
    if confirm_fn is None:
        async def _progress(stage: str):
            try:
                await bot.send_message(buyer_id, f"🎨 {stage}")
            except Exception:
                pass

        result = await confirm_render_email_change(
            account, buyer_email, link, driver=driver,
            http_client=http_client, on_progress=_progress)
    else:
        result = await confirm_fn(account, buyer_email, link)
    if result.get("ok"):
        db.set_render_transfer_status(
            transfer["id"], "verified",
            "buyer pasted the confirmation link; the bot confirmed "
            f"it ({result.get('path')}) and the live email is now "
            "the buyer's",
            verified=True)
        marker = getattr(db, "mark_order_delivered", None)
        if marker is not None:
            try:
                marker(order["id"])
            except Exception as exc:
                log.warning("could not mark Render order delivered: %s",
                            exc)
        fresh = db.get_render_account(account["id"]) or account
        record = _load_record(fresh) or {}
        await _send_captures(bot, buyer_id, record, account["id"], "")
        await bot.send_message(
            buyer_id,
            render_delivery_message(fresh, buyer_email, order["id"]))
        return {"status": "verified", "transfer_id": transfer["id"]}
    reason = result.get("reason") or "unknown"
    detail = result.get("detail") or ""
    why = {
        "invalid_link": "the confirmation link was invalid",
        "link_expired": "the confirmation link has expired",
        "not_verified": "the confirmation link did not take effect",
    }.get(reason, "the confirmation could not be completed")
    await deliver_render_fallback(
        bot, db, order, account, transfer["id"], reason, detail,
        why=why, buyer_email=buyer_email)
    return {"status": "failed", "reason": reason, "detail": detail}
