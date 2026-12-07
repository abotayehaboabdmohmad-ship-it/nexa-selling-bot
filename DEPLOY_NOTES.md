# Nexa Selling Bot — Deploy Notes (Render)

## Environment variables (names only — set values in the Render dashboard)

Required:

- `BOT_TOKEN` — the @NexaLoginn_bot / shop bot token (from @BotFather)
- `ADMIN_IDS` — comma-separated Telegram user ids of the owner/admins
- `OWNER_ID` — the owner's Telegram user id

Shop / payments (set the ones the shop uses):

- `SHOP_NAME`, `BOT_USERNAME`, `SUPPORT_CONTACT`
- `DB_PATH` — SQLite path for now (defaults to `shop.db` in the project
  dir); replaced by `DATABASE_URL` after the Postgres migration
- `LTC_ADDRESS`, `ETH_ADDRESS`, `SOL_ADDRESS` — crypto receiving addresses
- `BINANCE_API_KEY`, `BINANCE_API_SECRET`, `BINANCE_PAY_ID`,
  `BINANCE_PAY_LINK`, `BINANCE_API_BASE`
- `BSCSCAN_API_KEY`, `ETHERSCAN_API_KEY`
- `BOT_PROXY`, `ALL_PROXY`, `HTTP_PROXY`, `HTTPS_PROXY`
- `AI_CLEAN_ENABLED`, `OLLAMA_BASE_URL`, `OLLAMA_MODEL`
- `RENDER_CAPTURE_DIR`, `RENDER_CHROME_PATH`, `CUSTOM_EMOJI`

## SQLite → Postgres migration: PENDING

This bot uses SQLite today (`database.py`, `sqlite3`, default
`shop.db`). The checker bot needed no migration (it keeps no state),
but this bot does: users, orders, stock, payments and Render
transfers all live in SQLite. Before this worker can run on Render
for real:

1. Port `database.py` to Postgres (psycopg adapter; `?` → `%s`,
   `INSERT OR REPLACE` → `ON CONFLICT`, `AUTOINCREMENT` → `IDENTITY`).
2. Point it at the shared `nexa-db` PostgreSQL (already live on
   Render) via `DATABASE_URL` — do NOT create a second Postgres.
3. Migrate the existing `shop.db` data (one-off dump / `COPY`).
4. Add the missing local modules (see `README.md` known gaps) and
   replace `config.py` with an env-based version.

## Worker

- Type: Background Worker `nexa-selling`, plan starter ($7/mo)
- Build: `pip install -r requirements.txt`
- Start: `python bot.py`
- No database is declared in `render.yaml` (uses shared `nexa-db` later).
