# Nexa Selling Bot

Telegram shop bot (@NexaOtpp_bot) that sells Telegram / WhatsApp /
Render / iLovePDF accounts: stock ingest (number or tdata), capture,
watcher, auto-sell, crypto payments, Render transfers.

## Status: NOT YET DEPLOYABLE — minimal file set

This repo currently holds only the core files, uploaded as a first
step toward a Render deployment. **It will not run as-is** — see the
known gaps below. The SQLite → Postgres migration is still pending
(`DEPLOY_NOTES.md`).

## Files

- `bot.py` — the Telegram bot (handlers, menus, buy flow)
- `render.py` — Render account verify / capture / transfer / upgrade
- `database.py` — SQLite shop database (users, orders, stock, transfers)
- `requirements.txt` — Python dependencies
- `render.yaml` — Render Blueprint (Background Worker `nexa-selling`)
- `DEPLOY_NOTES.md` — env vars the worker needs + migration status

## Known gaps (missing local modules — do NOT silently break imports)

`bot.py` imports these local modules, which are NOT in this repo yet
(they live in the private workspace and are uploaded in a later step,
after a secret review):

- `config` — **also excluded on purpose**: the local `config.py`
  contains a hard-coded bot token and can never be committed. It must
  be replaced by an env-based config module that reads `BOT_TOKEN`
  etc. from Render environment variables (see `DEPLOY_NOTES.md`).
- `accounts_wiring`, `ai_clean`, `binance_pay`, `bulk_report`,
  `chainwatch`, `fanout`, `ilovepdf`, `maintenance`, `muse_accts`,
  `payments`, `rich`, `src_export`, `tg_accounts`, `i18n`, `store`
- `database.py` also imports `config` (uses `config.STARTING_BALANCE`
  and `config.DB_PATH`).
- `render.py` lazily imports `config` inside a function.

Until those modules are added (and `config` replaced by an env-based
version), `python bot.py` fails at import time with
`ModuleNotFoundError`. That is expected at this stage — do not "fix"
it by committing the local files without a secret review.

## Secrets

No token, password, cookie, key, or session file is in this repo.
All secrets are Render environment variables (see `DEPLOY_NOTES.md`).
