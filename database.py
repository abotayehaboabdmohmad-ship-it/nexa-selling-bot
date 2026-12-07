"""Selling bot's own database (selling.db) — customers and orders.

Kept SEPARATE from the factory's accounts.db. The factory DB is only
read for stock, plus one write: marking an account sold (see stock.py).
Nothing here touches the OTP panel's database.
"""
import os
import sqlite3
import time

import config


def _utcnow() -> str:
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())


_USERS_SCHEMA = """
CREATE TABLE IF NOT EXISTS users (
    telegram_id INTEGER PRIMARY KEY,
    username TEXT,
    balance REAL NOT NULL DEFAULT 0,
    created_at TEXT NOT NULL,
    last_seen_at TEXT
);
"""

_ORDERS_SCHEMA = """
CREATE TABLE IF NOT EXISTS orders (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    buyer_id INTEGER NOT NULL,
    platform TEXT NOT NULL DEFAULT 'telegram',
    phone TEXT NOT NULL,
    username TEXT,
    price REAL NOT NULL,
    status TEXT NOT NULL DEFAULT 'delivered',
    created_at TEXT NOT NULL,
    delivered_at TEXT
);
"""

_PRICES_SCHEMA = """
CREATE TABLE IF NOT EXISTS account_prices (
    phone TEXT PRIMARY KEY,
    price REAL NOT NULL,
    updated_at TEXT NOT NULL
);
"""

_SETTINGS_SCHEMA = """
CREATE TABLE IF NOT EXISTS settings (
    key TEXT PRIMARY KEY,
    value TEXT NOT NULL
);
"""

# OTP forwarding audit log. The CODE VALUE is never stored — only
# whether a code was found, so abuse can be spotted without keeping
# secrets in the database.
_OTP_REQUESTS_SCHEMA = """
CREATE TABLE IF NOT EXISTS otp_requests (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    order_id INTEGER NOT NULL,
    buyer_id INTEGER NOT NULL,
    phone TEXT NOT NULL,
    found INTEGER NOT NULL DEFAULT 0,
    requested_at TEXT NOT NULL
);
"""


# Restock alerts: a user who tapped a SOLD-OUT country in Browse
# asks to be told once when that country is back in stock. One-shot:
# the alert is deleted after the notification is sent (or attempted).
# country_code is the dial-code prefix (e.g. '972'), matching
# config.country_code_for_phone / stock.group_by_country.
_RESTOCK_ALERTS_SCHEMA = """
CREATE TABLE IF NOT EXISTS restock_alerts (
    user_id INTEGER NOT NULL,
    country_code TEXT NOT NULL,
    created_at TEXT NOT NULL,
    PRIMARY KEY (user_id, country_code)
);
"""

# Real crypto payments: every observed incoming transaction, so a
# payment can be audited (order id, method, amount, tx hash,
# confirmations). The tx hash is unique per method — a re-poll never
# double-records the same payment.
_CRYPTO_PAYMENTS_SCHEMA = """
CREATE TABLE IF NOT EXISTS crypto_payments (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    order_id INTEGER NOT NULL,
    method TEXT NOT NULL,
    crypto_amount TEXT NOT NULL,
    tx_hash TEXT NOT NULL,
    confirmations INTEGER NOT NULL DEFAULT 0,
    status TEXT NOT NULL DEFAULT 'seen',
    created_at TEXT NOT NULL,
    UNIQUE (method, tx_hash)
);
"""

# Render accounts for sale (new product type): the admin adds an
# account with its login email + password + plan/details. The
# password is stored ONLY so the transfer can log in — it is never
# logged or echoed anywhere. Status: available / sold / dead.
# `verification` is JSON: the background check record (checked_at,
# plan, credits, services, warnings) shown to the buyer as proof.
_RENDER_ACCOUNTS_SCHEMA = """
CREATE TABLE IF NOT EXISTS render_accounts (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    email TEXT NOT NULL,
    password TEXT NOT NULL,
    plan TEXT,
    credits TEXT,
    services TEXT,
    notes TEXT,
    price REAL,
    status TEXT NOT NULL DEFAULT 'available',
    verification TEXT,
    created_at TEXT NOT NULL,
    sold_at TEXT
);
"""

# Render transfers: one row per account transfer to a buyer.
_RENDER_TRANSFERS_SCHEMA = """
CREATE TABLE IF NOT EXISTS render_transfers (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    order_id INTEGER NOT NULL,
    render_account_id INTEGER NOT NULL,
    buyer_email TEXT NOT NULL,
    status TEXT NOT NULL DEFAULT 'pending',
    notes TEXT,
    verified INTEGER NOT NULL DEFAULT 0,
    fallback_delivered INTEGER NOT NULL DEFAULT 0,
    created_at TEXT NOT NULL,
    updated_at TEXT NOT NULL
);
"""

# The 15-minute verification watcher records its outcome on the
# transfer row: verified (the buyer clicked the Render confirmation
# link) and fallback_delivered (15 min passed unverified, so the
# buyer got the ORIGINAL working credentials instead). Old
# databases are migrated on open.
_RENDER_TRANSFER_OUTCOME_COLUMNS = {
    "verified": "INTEGER NOT NULL DEFAULT 0",
    "fallback_delivered": "INTEGER NOT NULL DEFAULT 0",
}

# iLovePDF accounts: same pattern as Render — an account added by
# the admin (login email + password + plan/details). The password
# is stored ONLY so the transfer can log in — it is never logged
# or echoed anywhere. Status: available / sold / dead (plus
# transient 'verifying' — inserted as verifying by the add flows,
# never listed until a passed check flips it to available).
# `verification` is JSON: the background check record (checked_at,
# plan, premium, limits, warnings) shown to the buyer as proof.
_ILOVEPDF_ACCOUNTS_SCHEMA = """
CREATE TABLE IF NOT EXISTS ilovepdf_accounts (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    email TEXT NOT NULL,
    password TEXT NOT NULL,
    plan TEXT,
    premium INTEGER NOT NULL DEFAULT 0,
    limits TEXT,
    notes TEXT,
    price REAL,
    status TEXT NOT NULL DEFAULT 'available',
    verification TEXT,
    created_at TEXT NOT NULL,
    sold_at TEXT
);
"""

# iLovePDF transfers: one row per account transfer to a buyer.
_ILOVEPDF_TRANSFERS_SCHEMA = """
CREATE TABLE IF NOT EXISTS ilovepdf_transfers (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    order_id INTEGER NOT NULL,
    ilovepdf_account_id INTEGER NOT NULL,
    buyer_email TEXT NOT NULL,
    status TEXT NOT NULL DEFAULT 'pending',
    notes TEXT,
    verified INTEGER NOT NULL DEFAULT 0,
    fallback_delivered INTEGER NOT NULL DEFAULT 0,
    created_at TEXT NOT NULL,
    updated_at TEXT NOT NULL
);
"""

# The 15-minute verification watcher records its outcome on the
# transfer row (verified / fallback_delivered). Old databases are
# migrated on open.
_ILOVEPDF_TRANSFER_OUTCOME_COLUMNS = {
    "verified": "INTEGER NOT NULL DEFAULT 0",
    "fallback_delivered": "INTEGER NOT NULL DEFAULT 0",
}

# Orders gained payment columns when real crypto payments replaced
# the demo balance (pay_method / pay_crypto_amount / pay_address /
# pay_expires_at / pay_tx_hash). Old databases are migrated on open.
_ORDER_PAYMENT_COLUMNS = {
    "pay_method": "TEXT",
    "pay_crypto_amount": "TEXT",
    "pay_address": "TEXT",
    "pay_expires_at": "TEXT",
    "pay_tx_hash": "TEXT",
}


class SellingDB:
    """SQLite store for the selling bot."""

    def __init__(self, path: str):
        self.path = path
        os.makedirs(os.path.dirname(os.path.abspath(path)) or ".", exist_ok=True)
        self.conn = sqlite3.connect(path)
        self.conn.row_factory = sqlite3.Row
        self.conn.executescript(
            _USERS_SCHEMA + _ORDERS_SCHEMA + _PRICES_SCHEMA
            + _SETTINGS_SCHEMA + _OTP_REQUESTS_SCHEMA
            + _RESTOCK_ALERTS_SCHEMA + _CRYPTO_PAYMENTS_SCHEMA
            + _RENDER_ACCOUNTS_SCHEMA + _RENDER_TRANSFERS_SCHEMA
            + _ILOVEPDF_ACCOUNTS_SCHEMA + _ILOVEPDF_TRANSFERS_SCHEMA
        )
        self._migrate_orders_payment_columns()
        self._migrate_render_transfer_columns()
        self._migrate_ilovepdf_transfer_columns()
        self.conn.commit()

    def _migrate_ilovepdf_transfer_columns(self):
        """Add the watcher-outcome columns to an ilovepdf_transfers
        table created before the 15-minute verification watcher
        existed (migration-safe: only adds what is missing)."""
        have = {r[1] for r in self.conn.execute(
            "PRAGMA table_info(ilovepdf_transfers)")}
        for col, typ in _ILOVEPDF_TRANSFER_OUTCOME_COLUMNS.items():
            if col not in have:
                self.conn.execute(
                    f"ALTER TABLE ilovepdf_transfers ADD COLUMN {col} {typ}")

    def _migrate_render_transfer_columns(self):
        """Add the watcher-outcome columns to a render_transfers
        table created before the 15-minute verification watcher
        existed (migration-safe: only adds what is missing)."""
        have = {r[1] for r in self.conn.execute(
            "PRAGMA table_info(render_transfers)")}
        for col, typ in _RENDER_TRANSFER_OUTCOME_COLUMNS.items():
            if col not in have:
                self.conn.execute(
                    f"ALTER TABLE render_transfers ADD COLUMN {col} {typ}")

    def _migrate_orders_payment_columns(self):
        """Add the crypto-payment columns to an orders table created
        before real payments existed (migration-safe: only adds what
        is missing)."""
        have = {r[1] for r in self.conn.execute(
            "PRAGMA table_info(orders)")}
        for col, typ in _ORDER_PAYMENT_COLUMNS.items():
            if col not in have:
                self.conn.execute(
                    f"ALTER TABLE orders ADD COLUMN {col} {typ}")

    # -- users ---------------------------------------------------------------
    def ensure_user(self, telegram_id: int, username=None) -> dict:
        row = self.conn.execute(
            "SELECT * FROM users WHERE telegram_id = ?", (telegram_id,)
        ).fetchone()
        now = _utcnow()
        if row is None:
            self.conn.execute(
                "INSERT INTO users (telegram_id, username, balance, created_at, last_seen_at)"
                " VALUES (?, ?, ?, ?, ?)",
                (telegram_id, username, config.STARTING_BALANCE, now, now),
            )
            self.conn.commit()
            row = self.conn.execute(
                "SELECT * FROM users WHERE telegram_id = ?", (telegram_id,)
            ).fetchone()
        else:
            self.conn.execute(
                "UPDATE users SET username = COALESCE(?, username), last_seen_at = ?"
                " WHERE telegram_id = ?",
                (username, now, telegram_id),
            )
            self.conn.commit()
        return dict(row)

    def get_user(self, telegram_id: int):
        row = self.conn.execute(
            "SELECT * FROM users WHERE telegram_id = ?", (telegram_id,)
        ).fetchone()
        return dict(row) if row else None

    def get_balance(self, telegram_id: int) -> float:
        user = self.get_user(telegram_id)
        return float(user["balance"]) if user else 0.0

    def add_balance(self, telegram_id: int, amount: float,
                    username=None) -> float:
        """Add (or subtract, if amount is negative) test coins. Returns the
        new balance. Never lets the balance go below zero. Balances are
        floats — the base price is 0.25, so an integer balance could
        never hold a price (int(0.25) == 0 == free)."""
        user = self.ensure_user(telegram_id, username)
        new_balance = max(0.0, float(user["balance"]) + float(amount))
        self.conn.execute(
            "UPDATE users SET balance = ? WHERE telegram_id = ?",
            (new_balance, telegram_id),
        )
        self.conn.commit()
        return new_balance

    def all_users(self):
        return [dict(r) for r in self.conn.execute(
            "SELECT * FROM users ORDER BY created_at ASC")]

    # -- orders --------------------------------------------------------------
    def create_order(self, buyer_id: int, phone: str, price: float,
                     username=None) -> dict:
        now = _utcnow()
        cur = self.conn.execute(
            "INSERT INTO orders (buyer_id, platform, phone, username, price,"
            " status, created_at, delivered_at) VALUES (?, 'telegram', ?, ?, ?,"
            " 'delivered', ?, ?)",
            (buyer_id, phone, username, price, now, now),
        )
        self.conn.commit()
        row = self.conn.execute(
            "SELECT * FROM orders WHERE id = ?", (cur.lastrowid,)
        ).fetchone()
        return dict(row)

    def list_orders(self, buyer_id: int = None, limit: int = 20):
        if buyer_id is None:
            rows = self.conn.execute(
                "SELECT * FROM orders ORDER BY id DESC LIMIT ?", (limit,)
            ).fetchall()
        else:
            rows = self.conn.execute(
                "SELECT * FROM orders WHERE buyer_id = ? ORDER BY id DESC LIMIT ?",
                (buyer_id, limit),
            ).fetchall()
        return [dict(r) for r in rows]

    def get_order(self, order_id: int):
        row = self.conn.execute(
            "SELECT * FROM orders WHERE id = ?", (int(order_id),)
        ).fetchone()
        return dict(row) if row else None

    # -- real crypto payments -------------------------------------------
    def create_payment_order(self, buyer_id: int, phone: str, price: float,
                             method: str, crypto_amount: str, address: str,
                             expires_at: str, platform: str = "telegram",
                             username=None) -> dict:
        """A pending_payment order: the account is already claimed
        (marked sold by the caller) and the buyer has 60 minutes to
        pay the exact crypto amount. The order starts as
        pending_payment — NOT delivered."""
        now = _utcnow()
        cur = self.conn.execute(
            "INSERT INTO orders (buyer_id, platform, phone, username, price,"
            " status, created_at, delivered_at, pay_method,"
            " pay_crypto_amount, pay_address, pay_expires_at)"
            " VALUES (?, ?, ?, ?, ?, 'pending_payment', ?, NULL, ?, ?, ?, ?)",
            (buyer_id, platform, phone, username, price, now,
             method, str(crypto_amount), address, expires_at),
        )
        self.conn.commit()
        row = self.conn.execute(
            "SELECT * FROM orders WHERE id = ?", (cur.lastrowid,)
        ).fetchone()
        return dict(row)

    def list_pending_payment_orders(self):
        rows = self.conn.execute(
            "SELECT * FROM orders WHERE status = 'pending_payment'"
            " ORDER BY created_at ASC"
        ).fetchall()
        return [dict(r) for r in rows]

    def set_order_paid(self, order_id: int, tx_hash: str) -> bool:
        """pending_payment -> paid (only from pending_payment, so a
        re-poll or a double delivery cannot pay the same order
        twice). Returns True when the flip happened."""
        cur = self.conn.execute(
            "UPDATE orders SET status = 'paid', pay_tx_hash = ?"
            " WHERE id = ? AND status = 'pending_payment'",
            (tx_hash, int(order_id)),
        )
        self.conn.commit()
        return cur.rowcount == 1

    def mark_order_delivered(self, order_id: int) -> bool:
        """paid -> delivered (the account was handed over)."""
        cur = self.conn.execute(
            "UPDATE orders SET status = 'delivered', delivered_at = ?"
            " WHERE id = ? AND status = 'paid'",
            (_utcnow(), int(order_id)),
        )
        self.conn.commit()
        return cur.rowcount == 1

    def expire_order(self, order_id: int) -> bool:
        """pending_payment -> expired (unpaid after the deadline).
        The caller releases the account back to available."""
        cur = self.conn.execute(
            "UPDATE orders SET status = 'expired'"
            " WHERE id = ? AND status = 'pending_payment'",
            (int(order_id),),
        )
        self.conn.commit()
        return cur.rowcount == 1

    def record_payment(self, order_id: int, method: str, crypto_amount: str,
                       tx_hash: str, confirmations: int,
                       status: str = "seen") -> None:
        """Record an observed incoming transaction (idempotent on
        method+tx_hash: a re-poll updates the confirmation count)."""
        self.conn.execute(
            "INSERT INTO crypto_payments (order_id, method, crypto_amount,"
            " tx_hash, confirmations, status, created_at)"
            " VALUES (?, ?, ?, ?, ?, ?, ?)"
            " ON CONFLICT(method, tx_hash) DO UPDATE SET"
            " confirmations = excluded.confirmations,"
            " status = excluded.status",
            (int(order_id), method, str(crypto_amount), tx_hash,
             int(confirmations), status, _utcnow()),
        )
        self.conn.commit()

    def list_payments(self, order_id: int = None):
        if order_id is None:
            rows = self.conn.execute(
                "SELECT * FROM crypto_payments ORDER BY id DESC"
            ).fetchall()
        else:
            rows = self.conn.execute(
                "SELECT * FROM crypto_payments WHERE order_id = ?"
                " ORDER BY id ASC",
                (int(order_id),),
            ).fetchall()
        return [dict(r) for r in rows]

    # -- Render accounts ---------------------------------------------------
    def add_render_account(self, email: str, password: str, plan=None,
                           credits=None, services=None, notes=None,
                           price: float = None,
                           status: str = "available") -> dict:
        """Add a Render account to stock. The password is stored so
        the transfer can log in — it is never logged or echoed.
        `services` is a JSON string (or None). `status` defaults to
        'available'; the bot's add flows insert as 'verifying' so an
        UNCHECKED account is never listed — only a passed background
        verification flips it to 'available'."""
        cur = self.conn.execute(
            "INSERT INTO render_accounts (email, password, plan, credits,"
            " services, notes, price, status, created_at)"
            " VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)",
            (email, password, plan, credits, services, notes,
             float(price) if price is not None else None, status,
             _utcnow()),
        )
        self.conn.commit()
        return self.get_render_account(cur.lastrowid)

    def get_render_account(self, account_id: int):
        row = self.conn.execute(
            "SELECT * FROM render_accounts WHERE id = ?", (int(account_id),)
        ).fetchone()
        return dict(row) if row else None

    def list_render_accounts(self, status: str = "available"):
        if status is None:
            rows = self.conn.execute(
                "SELECT * FROM render_accounts ORDER BY id ASC"
            ).fetchall()
        else:
            rows = self.conn.execute(
                "SELECT * FROM render_accounts WHERE status = ?"
                " ORDER BY id ASC",
                (status,),
            ).fetchall()
        return [dict(r) for r in rows]

    def claim_render_account(self, account_id: int) -> bool:
        """Claim a Render account for a payment: available -> sold,
        conditional on still being available (two buyers cannot
        reserve the same account). Returns True when claimed."""
        cur = self.conn.execute(
            "UPDATE render_accounts SET status = 'sold', sold_at = ?"
            " WHERE id = ? AND status = 'available'",
            (_utcnow(), int(account_id)),
        )
        self.conn.commit()
        return cur.rowcount == 1

    def set_render_status(self, account_id: int, status: str) -> bool:
        cur = self.conn.execute(
            "UPDATE render_accounts SET status = ?,"
            " sold_at = CASE WHEN ? = 'sold' THEN ? ELSE sold_at END"
            " WHERE id = ?",
            (status, status, _utcnow(), int(account_id)),
        )
        self.conn.commit()
        return cur.rowcount == 1

    def set_render_verification(self, account_id: int,
                                verification: str) -> bool:
        """Store the background check record (JSON) for a Render
        account — the buyer-facing proof it was verified."""
        cur = self.conn.execute(
            "UPDATE render_accounts SET verification = ? WHERE id = ?",
            (verification, int(account_id)),
        )
        self.conn.commit()
        return cur.rowcount == 1

    def set_render_price(self, account_id: int, price: float) -> bool:
        cur = self.conn.execute(
            "UPDATE render_accounts SET price = ? WHERE id = ?",
            (float(price), int(account_id)),
        )
        self.conn.commit()
        return cur.rowcount == 1

    def record_render_transfer(self, order_id: int, render_account_id: int,
                               buyer_email: str, status: str = "pending",
                               notes: str = None) -> dict:
        cur = self.conn.execute(
            "INSERT INTO render_transfers (order_id, render_account_id,"
            " buyer_email, status, notes, created_at, updated_at)"
            " VALUES (?, ?, ?, ?, ?, ?, ?)",
            (int(order_id), int(render_account_id), buyer_email, status,
             notes, _utcnow(), _utcnow()),
        )
        self.conn.commit()
        row = self.conn.execute(
            "SELECT * FROM render_transfers WHERE id = ?",
            (cur.lastrowid,),
        ).fetchone()
        return dict(row)

    def set_render_transfer_status(self, transfer_id: int, status: str,
                                   notes: str = None, verified: bool = None,
                                   fallback_delivered: bool = None) -> bool:
        """Update a transfer row. `verified` / `fallback_delivered`
        are only written when given (the 15-minute watcher sets
        them; other callers leave them alone)."""
        sets = ["status = ?", "notes = ?", "updated_at = ?"]
        values = [status, notes, _utcnow()]
        if verified is not None:
            sets.append("verified = ?")
            values.append(1 if verified else 0)
        if fallback_delivered is not None:
            sets.append("fallback_delivered = ?")
            values.append(1 if fallback_delivered else 0)
        values.append(int(transfer_id))
        cur = self.conn.execute(
            f"UPDATE render_transfers SET {', '.join(sets)} WHERE id = ?",
            values,
        )
        self.conn.commit()
        return cur.rowcount == 1

    def list_render_transfers(self, order_id: int = None,
                              status: str = None):
        if status is not None:
            rows = self.conn.execute(
                "SELECT * FROM render_transfers WHERE status = ?"
                " ORDER BY updated_at ASC",
                (status,),
            ).fetchall()
            return [dict(r) for r in rows]
        if order_id is None:
            rows = self.conn.execute(
                "SELECT * FROM render_transfers ORDER BY id DESC"
            ).fetchall()
        else:
            rows = self.conn.execute(
                "SELECT * FROM render_transfers WHERE order_id = ?"
                " ORDER BY id ASC",
                (int(order_id),),
            ).fetchall()
        return [dict(r) for r in rows]

    def get_render_order_awaiting_email(self, buyer_id: int):
        """The buyer's most recent PAID Render order that still needs
        an email: no transfer row yet (first email), or the latest
        transfer failed AND the order has had fewer than 3 failed
        email attempts (the buyer was asked to send a DIFFERENT
        email — up to 2 asks, so up to 3 transfer attempts total).
        Returns the order dict, or None.

        Why the DB, not user_data: the payment-confirmation callback
        only has the bot (no per-user context), so it cannot arm a
        user_data flag — the buyer's email reply is matched here
        instead. This also survives a bot restart. An order whose
        latest transfer failed 3 times is NOT awaiting an email
        anymore (the admin must fix it / the buyer already got the
        fallback credentials)."""
        rows = self.conn.execute(
            "SELECT * FROM orders WHERE buyer_id = ? AND platform = "
            "'render' AND status = 'paid' ORDER BY id DESC LIMIT 5",
            (int(buyer_id),),
        ).fetchall()
        for row in rows:
            order = dict(row)
            transfers = self.list_render_transfers(order["id"])
            if not transfers:
                return order
            latest = transfers[-1]  # list is ORDER BY id ASC
            if latest["status"] == "failed":
                # Ask for a new email up to 2 times (3 attempts
                # total): the count includes the latest failure.
                failed = sum(1 for t in transfers
                             if t["status"] == "failed")
                if failed <= 2:
                    return order
        return None

    def get_render_order_awaiting_link(self, buyer_id: int):
        """The buyer's most recent PAID Render order whose transfer
        is waiting for the confirmation LINK (status email_sent).
        The buyer pastes the link — they must NOT click it; the bot
        opens it authenticated. Returns (order, transfer) or
        (None, None)."""
        rows = self.conn.execute(
            "SELECT * FROM orders WHERE buyer_id = ? AND platform = "
            "'render' AND status = 'paid' ORDER BY id DESC LIMIT 5",
            (int(buyer_id),),
        ).fetchall()
        for row in rows:
            order = dict(row)
            transfers = self.list_render_transfers(order["id"])
            if not transfers:
                continue
            latest = transfers[-1]  # list is ORDER BY id ASC
            if latest["status"] == "email_sent":
                return order, latest
        return None, None

    # -- iLovePDF accounts -------------------------------------------------
    def add_ilovepdf_account(self, email: str, password: str, plan=None,
                             premium: bool = False, limits=None,
                             notes=None, price: float = None,
                             status: str = "available") -> dict:
        """Add an iLovePDF account to stock. The password is stored
        so the transfer can log in — it is never logged or echoed.
        `limits` is a JSON string (or None). `status` defaults to
        'available'; the bot's add flows insert as 'verifying' so an
        UNCHECKED account is never listed — only a passed background
        verification flips it to 'available'."""
        cur = self.conn.execute(
            "INSERT INTO ilovepdf_accounts (email, password, plan,"
            " premium, limits, notes, price, status, created_at)"
            " VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)",
            (email, password, plan, 1 if premium else 0, limits, notes,
             float(price) if price is not None else None, status,
             _utcnow()),
        )
        self.conn.commit()
        return self.get_ilovepdf_account(cur.lastrowid)

    def get_ilovepdf_account(self, account_id: int):
        row = self.conn.execute(
            "SELECT * FROM ilovepdf_accounts WHERE id = ?",
            (int(account_id),),
        ).fetchone()
        return dict(row) if row else None

    def list_ilovepdf_accounts(self, status: str = "available"):
        if status is None:
            rows = self.conn.execute(
                "SELECT * FROM ilovepdf_accounts ORDER BY id ASC"
            ).fetchall()
        else:
            rows = self.conn.execute(
                "SELECT * FROM ilovepdf_accounts WHERE status = ?"
                " ORDER BY id ASC",
                (status,),
            ).fetchall()
        return [dict(r) for r in rows]

    def claim_ilovepdf_account(self, account_id: int) -> bool:
        """Claim an iLovePDF account for a payment: available ->
        sold, conditional on still being available (two buyers
        cannot reserve the same account). Returns True when
        claimed."""
        cur = self.conn.execute(
            "UPDATE ilovepdf_accounts SET status = 'sold', sold_at = ?"
            " WHERE id = ? AND status = 'available'",
            (_utcnow(), int(account_id)),
        )
        self.conn.commit()
        return cur.rowcount == 1

    def set_ilovepdf_status(self, account_id: int, status: str) -> bool:
        cur = self.conn.execute(
            "UPDATE ilovepdf_accounts SET status = ?,"
            " sold_at = CASE WHEN ? = 'sold' THEN ? ELSE sold_at END"
            " WHERE id = ?",
            (status, status, _utcnow(), int(account_id)),
        )
        self.conn.commit()
        return cur.rowcount == 1

    def set_ilovepdf_verification(self, account_id: int,
                                  verification: str) -> bool:
        """Store the background check record (JSON) for an iLovePDF
        account — the buyer-facing proof it was verified."""
        cur = self.conn.execute(
            "UPDATE ilovepdf_accounts SET verification = ? WHERE id = ?",
            (verification, int(account_id)),
        )
        self.conn.commit()
        return cur.rowcount == 1

    def set_ilovepdf_price(self, account_id: int, price: float) -> bool:
        cur = self.conn.execute(
            "UPDATE ilovepdf_accounts SET price = ? WHERE id = ?",
            (float(price), int(account_id)),
        )
        self.conn.commit()
        return cur.rowcount == 1

    def record_ilovepdf_transfer(self, order_id: int,
                                 ilovepdf_account_id: int,
                                 buyer_email: str,
                                 status: str = "pending",
                                 notes: str = None) -> dict:
        cur = self.conn.execute(
            "INSERT INTO ilovepdf_transfers (order_id,"
            " ilovepdf_account_id, buyer_email, status, notes,"
            " created_at, updated_at) VALUES (?, ?, ?, ?, ?, ?, ?)",
            (int(order_id), int(ilovepdf_account_id), buyer_email, status,
             notes, _utcnow(), _utcnow()),
        )
        self.conn.commit()
        row = self.conn.execute(
            "SELECT * FROM ilovepdf_transfers WHERE id = ?",
            (cur.lastrowid,),
        ).fetchone()
        return dict(row)

    def set_ilovepdf_transfer_status(self, transfer_id: int, status: str,
                                     notes: str = None,
                                     verified: bool = None,
                                     fallback_delivered: bool = None) -> bool:
        """Update a transfer row. `verified` / `fallback_delivered`
        are only written when given (the 15-minute watcher sets
        them; other callers leave them alone)."""
        sets = ["status = ?", "notes = ?", "updated_at = ?"]
        values = [status, notes, _utcnow()]
        if verified is not None:
            sets.append("verified = ?")
            values.append(1 if verified else 0)
        if fallback_delivered is not None:
            sets.append("fallback_delivered = ?")
            values.append(1 if fallback_delivered else 0)
        values.append(int(transfer_id))
        cur = self.conn.execute(
            "UPDATE ilovepdf_transfers SET " + ", ".join(sets)
            + " WHERE id = ?",
            values,
        )
        self.conn.commit()
        return cur.rowcount == 1

    def list_ilovepdf_transfers(self, order_id: int = None,
                                status: str = None):
        if status is not None:
            rows = self.conn.execute(
                "SELECT * FROM ilovepdf_transfers WHERE status = ?"
                " ORDER BY updated_at ASC",
                (status,),
            ).fetchall()
            return [dict(r) for r in rows]
        if order_id is None:
            rows = self.conn.execute(
                "SELECT * FROM ilovepdf_transfers ORDER BY id DESC"
            ).fetchall()
        else:
            rows = self.conn.execute(
                "SELECT * FROM ilovepdf_transfers WHERE order_id = ?"
                " ORDER BY id ASC",
                (int(order_id),),
            ).fetchall()
        return [dict(r) for r in rows]

    def get_ilovepdf_order_awaiting_email(self, buyer_id: int):
        """The buyer's most recent PAID iLovePDF order that still
        needs an email: no transfer row yet (first email), or the
        latest transfer failed with email_in_use (the buyer was
        asked for a DIFFERENT email — the old one already has an
        iLovePDF account). Returns the order dict, or None. Same
        DB-lookup rationale as Render's (the payment callback has
        no per-user context and cannot arm a user_data flag)."""
        rows = self.conn.execute(
            "SELECT * FROM orders WHERE buyer_id = ? AND platform = "
            "'ilovepdf' AND status = 'paid' ORDER BY id DESC LIMIT 5",
            (int(buyer_id),),
        ).fetchall()
        for row in rows:
            order = dict(row)
            transfers = self.list_ilovepdf_transfers(order["id"])
            if not transfers:
                return order
            latest = transfers[-1]  # list is ORDER BY id ASC
            if latest["status"] == "failed" and \
                    (latest.get("notes") or "").startswith("email_in_use"):
                return order
        return None

    def get_ilovepdf_order_awaiting_link(self, buyer_id: int):
        """The buyer's most recent PAID iLovePDF order whose
        transfer is waiting for the confirmation LINK (status
        email_sent). The buyer pastes the link — they must NOT
        click it; the bot opens it authenticated. Returns (order,
        transfer) or (None, None)."""
        rows = self.conn.execute(
            "SELECT * FROM orders WHERE buyer_id = ? AND platform = "
            "'ilovepdf' AND status = 'paid' ORDER BY id DESC LIMIT 5",
            (int(buyer_id),),
        ).fetchall()
        for row in rows:
            order = dict(row)
            transfers = self.list_ilovepdf_transfers(order["id"])
            if not transfers:
                continue
            latest = transfers[-1]  # list is ORDER BY id ASC
            if latest["status"] == "email_sent":
                return order, latest
        return None, None

    # -- OTP forwarding audit log (code value is NEVER stored) --------------
    def log_otp_request(self, order_id: int, buyer_id: int, phone: str,
                        found: bool) -> None:
        self.conn.execute(
            "INSERT INTO otp_requests (order_id, buyer_id, phone, found,"
            " requested_at) VALUES (?, ?, ?, ?, ?)",
            (int(order_id), int(buyer_id), phone, 1 if found else 0,
             _utcnow()),
        )
        self.conn.commit()

    def list_otp_requests(self, buyer_id: int = None, limit: int = 20):
        if buyer_id is None:
            rows = self.conn.execute(
                "SELECT * FROM otp_requests ORDER BY id DESC LIMIT ?",
                (limit,),
            ).fetchall()
        else:
            rows = self.conn.execute(
                "SELECT * FROM otp_requests WHERE buyer_id = ?"
                " ORDER BY id DESC LIMIT ?",
                (buyer_id, limit),
            ).fetchall()
        return [dict(r) for r in rows]

    # -- per-account prices --------------------------------------------------
    def get_price(self, phone: str, default: float) -> float:
        row = self.conn.execute(
            "SELECT price FROM account_prices WHERE phone = ?", (phone,)
        ).fetchone()
        return float(row["price"]) if row else float(default)

    def set_price(self, phone: str, price: float) -> None:
        self.conn.execute(
            "INSERT INTO account_prices (phone, price, updated_at) VALUES (?, ?, ?)"
            " ON CONFLICT(phone) DO UPDATE SET price = excluded.price,"
            " updated_at = excluded.updated_at",
            (phone, float(price), _utcnow()),
        )
        self.conn.commit()

    # -- restock alerts -----------------------------------------------------
    def subscribe_restock(self, user_id: int, country_code: str) -> bool:
        """Subscribe a user to a restock alert for a country. Returns
        True when the alert is NEW (False when they were already
        subscribed). One user, one alert per country."""
        code = str(country_code or "").strip()
        if not code:
            return False
        cur = self.conn.execute(
            "INSERT OR IGNORE INTO restock_alerts"
            " (user_id, country_code, created_at) VALUES (?, ?, ?)",
            (int(user_id), code, _utcnow()),
        )
        self.conn.commit()
        return cur.rowcount == 1

    def unsubscribe_restock(self, user_id: int, country_code: str) -> bool:
        """Remove a user's restock alert for a country. Returns True
        when an alert was removed."""
        cur = self.conn.execute(
            "DELETE FROM restock_alerts WHERE user_id = ? AND country_code = ?",
            (int(user_id), str(country_code)),
        )
        self.conn.commit()
        return cur.rowcount == 1

    def is_restock_subscribed(self, user_id: int, country_code: str) -> bool:
        row = self.conn.execute(
            "SELECT 1 FROM restock_alerts WHERE user_id = ? AND country_code = ?",
            (int(user_id), str(country_code)),
        ).fetchone()
        return row is not None

    def list_restock_alerts(self, user_id: int):
        """A user's active restock alerts: [{"country_code", "created_at"}]."""
        rows = self.conn.execute(
            "SELECT country_code, created_at FROM restock_alerts"
            " WHERE user_id = ? ORDER BY created_at ASC",
            (int(user_id),),
        ).fetchall()
        return [dict(r) for r in rows]

    def restock_subscribers(self, country_code: str):
        """User ids subscribed to a country's restock alert."""
        rows = self.conn.execute(
            "SELECT user_id FROM restock_alerts WHERE country_code = ?"
            " ORDER BY created_at ASC",
            (str(country_code),),
        ).fetchall()
        return [int(r["user_id"]) for r in rows]

    def clear_restock_alerts(self, country_code: str) -> int:
        """Delete ALL alerts for a country (after the restock
        notification). Returns how many were removed."""
        cur = self.conn.execute(
            "DELETE FROM restock_alerts WHERE country_code = ?",
            (str(country_code),),
        )
        self.conn.commit()
        return cur.rowcount

    def list_restock_countries(self):
        """Country codes that have at least one restock subscriber
        (used by the restock-ready scan / the notify script)."""
        rows = self.conn.execute(
            "SELECT DISTINCT country_code FROM restock_alerts"
            " ORDER BY country_code ASC"
        ).fetchall()
        return [r["country_code"] for r in rows]

    # -- default price setting ------------------------------------------------
    def get_default_price(self, fallback: float) -> float:
        row = self.conn.execute(
            "SELECT value FROM settings WHERE key = 'default_price'"
        ).fetchone()
        if row is None:
            return float(fallback)
        try:
            return float(row["value"])
        except (TypeError, ValueError):
            return float(fallback)

    def set_default_price(self, price: float) -> None:
        self.conn.execute(
            "INSERT INTO settings (key, value) VALUES ('default_price', ?)"
            " ON CONFLICT(key) DO UPDATE SET value = excluded.value",
            (str(float(price)),),
        )
        self.conn.commit()
