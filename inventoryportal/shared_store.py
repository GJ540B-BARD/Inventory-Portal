from __future__ import annotations

import copy
import hashlib
import hmac
import json
import os
import secrets
import sqlite3
import threading
from contextlib import contextmanager
from pathlib import Path
from typing import Iterator

DEFAULT_DB_PATH = Path(__file__).resolve().parent.parent / "inventoryportal_data.sqlite3"
DB_PATH = Path(os.environ.get("INVENTO_DATABASE_PATH", str(DEFAULT_DB_PATH))).expanduser()
PASSWORD_ITERATIONS = 310_000
PASSWORD_PREFIX = "pbkdf2_sha256"
_SCHEMA_LOCK = threading.Lock()
_SCHEMA_PATH: Path | None = None


def hash_password(password: str) -> str:
    salt = secrets.token_bytes(16)
    digest = hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"), salt, PASSWORD_ITERATIONS)
    return f"{PASSWORD_PREFIX}${PASSWORD_ITERATIONS}${salt.hex()}${digest.hex()}"


def verify_password(encoded: str, password: str) -> bool:
    try:
        prefix, iterations, salt_hex, digest_hex = encoded.split("$", 3)
        if prefix != PASSWORD_PREFIX:
            return False
        iterations = int(iterations)
        if not 100_000 <= iterations <= 1_000_000:
            return False
        expected = bytes.fromhex(digest_hex)
        candidate = hashlib.pbkdf2_hmac(
            "sha256", password.encode("utf-8"), bytes.fromhex(salt_hex), iterations
        )
    except (ValueError, TypeError):
        return False
    return hmac.compare_digest(candidate, expected)


def _normalize(data: dict) -> dict:
    normalized = copy.deepcopy(data)
    normalized.setdefault("carts", {})
    normalized.setdefault("preferences", {})
    normalized.setdefault("terms_accepted", {})
    users = normalized.get("users")
    if not isinstance(users, dict):
        raise ValueError("Shared app data has an invalid accounts collection.")
    for username, password in users.items():
        if not isinstance(password, str):
            raise ValueError(f"Shared app data contains an invalid password for {username!r}.")
        if not password.startswith(PASSWORD_PREFIX + "$"):
            users[username] = hash_password(password)
    return normalized


def _connect() -> sqlite3.Connection:
    global _SCHEMA_PATH
    DB_PATH.parent.mkdir(parents=True, exist_ok=True)
    db = sqlite3.connect(DB_PATH, timeout=30, isolation_level=None)
    try:
        db.execute("PRAGMA busy_timeout = 30000")
        if _SCHEMA_PATH != DB_PATH:
            with _SCHEMA_LOCK:
                if _SCHEMA_PATH != DB_PATH:
                    db.execute("PRAGMA journal_mode = WAL")
                    db.execute(
                        "CREATE TABLE IF NOT EXISTS shared_app_state ("
                        "id INTEGER PRIMARY KEY CHECK (id = 1), "
                        "revision INTEGER NOT NULL, "
                        "payload TEXT NOT NULL, "
                        "updated_at TEXT NOT NULL DEFAULT (strftime('%Y-%m-%dT%H:%M:%fZ','now')))"
                    )
                    _SCHEMA_PATH = DB_PATH
        return db
    except Exception:
        db.close()
        raise


def _read_or_initialize(db: sqlite3.Connection, defaults: dict) -> tuple[dict, int]:
    row = db.execute("SELECT revision, payload FROM shared_app_state WHERE id = 1").fetchone()
    if row is None:
        data = _normalize(defaults)
        payload = json.dumps(data, ensure_ascii=False, separators=(",", ":"), allow_nan=False)
        db.execute("INSERT INTO shared_app_state (id, revision, payload) VALUES (1, 1, ?)", (payload,))
        return data, 1
    try:
        data = json.loads(row[1])
    except (TypeError, json.JSONDecodeError) as error:
        raise ValueError("Shared app data could not be decoded; the database was not changed.") from error
    if not isinstance(data, dict):
        raise ValueError("Shared app data has an invalid top-level structure.")
    return _normalize(data), int(row[0])


def load(defaults: dict) -> tuple[dict, int]:
    db = _connect()
    try:
        db.execute("BEGIN IMMEDIATE")
        data, revision = _read_or_initialize(db, defaults)
        db.commit()
        return data, revision
    except Exception:
        db.rollback()
        raise
    finally:
        db.close()


def revision() -> int | None:
    db = _connect()
    try:
        row = db.execute("SELECT revision FROM shared_app_state WHERE id = 1").fetchone()
        return int(row[0]) if row else None
    finally:
        db.close()


@contextmanager
def edit(defaults: dict) -> Iterator[tuple[dict, int]]:
    db = _connect()
    try:
        db.execute("BEGIN IMMEDIATE")
        data, revision = _read_or_initialize(db, defaults)
        yield data, revision
        payload = json.dumps(data, ensure_ascii=False, separators=(",", ":"), allow_nan=False)
        db.execute(
            "INSERT INTO shared_app_state (id, revision, payload, updated_at) "
            "VALUES (1, ?, ?, strftime('%Y-%m-%dT%H:%M:%fZ','now')) "
            "ON CONFLICT(id) DO UPDATE SET revision=excluded.revision, payload=excluded.payload, "
            "updated_at=excluded.updated_at",
            (revision + 1, payload),
        )
        db.commit()
    except Exception:
        db.rollback()
        raise
    finally:
        db.close()
