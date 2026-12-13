
from __future__ import annotations

import sqlite3
from contextlib import contextmanager
from datetime import datetime, timezone
from pathlib import Path

DB_PATH = Path(__file__).resolve().parent.parent / "marketplace_addresses.sqlite3"
ADDRESS_FIELDS = (
    "recipient", "phone", "region", "province", "city", "barangay", "postal_code", "street", "house",
    "building", "unit", "landmark", "latitude", "longitude", "label",
)

@contextmanager
def _connect():
    DB_PATH.parent.mkdir(parents=True, exist_ok=True)
    db = sqlite3.connect(DB_PATH, timeout=10)
    db.row_factory = sqlite3.Row
    db.execute("PRAGMA foreign_keys = ON")
    db.execute("""
        CREATE TABLE IF NOT EXISTS addresses (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            user_id TEXT NOT NULL,
            account_role TEXT NOT NULL,
            recipient TEXT NOT NULL,
            phone TEXT NOT NULL,
            region TEXT NOT NULL DEFAULT '',
            province TEXT NOT NULL DEFAULT '',
            city TEXT NOT NULL,
            barangay TEXT NOT NULL DEFAULT '',
            postal_code TEXT NOT NULL DEFAULT '',
            street TEXT NOT NULL,
            house TEXT NOT NULL,
            building TEXT NOT NULL DEFAULT '',
            unit TEXT NOT NULL DEFAULT '',
            landmark TEXT NOT NULL DEFAULT '',
            latitude REAL,
            longitude REAL,
            label TEXT NOT NULL DEFAULT 'Home',
            is_default INTEGER NOT NULL DEFAULT 0,
            created_at TEXT NOT NULL,
            updated_at TEXT NOT NULL
        )
    """)
    existing_columns = {row[1] for row in db.execute("PRAGMA table_info(addresses)")}
    if "building" not in existing_columns:
        db.execute("ALTER TABLE addresses ADD COLUMN building TEXT NOT NULL DEFAULT ''")
    if "postal_code" not in existing_columns:
        db.execute("ALTER TABLE addresses ADD COLUMN postal_code TEXT NOT NULL DEFAULT ''")
    db.execute("CREATE INDEX IF NOT EXISTS idx_addresses_owner ON addresses(user_id, id)")
    db.commit()
    try:
        yield db
        db.commit()
    except Exception:
        db.rollback()
        raise
    finally:
        db.close()

def _format(row: sqlite3.Row) -> dict[str, str]:
    parts = [row["unit"], row["building"], " ".join(part for part in (row["house"], row["street"]) if part),
             row["barangay"], row["city"], row["postal_code"], row["province"], row["region"], row["landmark"]]
    result = {key: str(row[key] or "") for key in ADDRESS_FIELDS}
    result.update({"id": str(row["id"]), "is_default": "1" if row["is_default"] else "0",
                   "created_at": row["created_at"], "updated_at": row["updated_at"],
                   "formatted": ", ".join(part.strip() for part in parts if part and part.strip())})
    return result

def list_for_user(user_id: str) -> list[dict[str, str]]:
    if not user_id:
        return []
    with _connect() as db:
        rows = db.execute("SELECT * FROM addresses WHERE user_id = ? ORDER BY is_default DESC, id DESC",
                          (user_id,)).fetchall()
    return [_format(row) for row in rows]

def default_for_user(user_id: str) -> dict[str, str] | None:
    if not user_id:
        return None
    with _connect() as db:
        row = db.execute("SELECT * FROM addresses WHERE user_id = ? AND is_default = 1 ORDER BY id LIMIT 1",
                          (user_id,)).fetchone()
    return _format(row) if row else None

def get_for_user(user_id: str, address_id: int) -> dict[str, str] | None:
    with _connect() as db:
        row = db.execute("SELECT * FROM addresses WHERE user_id = ? AND id = ?", (user_id, address_id)).fetchone()
    return _format(row) if row else None

def save_for_user(user_id: str, account_role: str, values: dict[str, str], address_id: int = 0,
                  make_default: bool = False) -> None:
    now = datetime.now(timezone.utc).isoformat(timespec="seconds")
    clean = {key: (values.get(key) or "").strip() for key in ADDRESS_FIELDS}
    lat = float(clean["latitude"]) if clean["latitude"] else None
    lon = float(clean["longitude"]) if clean["longitude"] else None
    if lat is not None and not -90 <= lat <= 90:
        raise ValueError("The selected latitude is out of range.")
    if lon is not None and not -180 <= lon <= 180:
        raise ValueError("The selected longitude is out of range.")
    if clean["label"] not in {"Home", "Work", "Other"}:
        clean["label"] = "Other"
    with _connect() as db:
        if address_id:
            owned = db.execute("SELECT id FROM addresses WHERE user_id = ? AND id = ?", (user_id, address_id)).fetchone()
            if not owned:
                raise ValueError("That address could not be found in your account.")
        existing_default = db.execute("SELECT id FROM addresses WHERE user_id = ? AND is_default = 1 LIMIT 1",
                                      (user_id,)).fetchone()
        is_default = bool(make_default or not existing_default)
        if is_default:
            db.execute("UPDATE addresses SET is_default = 0 WHERE user_id = ?", (user_id,))
        if address_id:
            assignments = ", ".join(f"{field} = ?" for field in ADDRESS_FIELDS)
            db.execute(f"UPDATE addresses SET {assignments}, account_role = ?, is_default = ?, updated_at = ? "
                       "WHERE user_id = ? AND id = ?",
                       (*[clean[f] for f in ADDRESS_FIELDS], account_role, int(is_default), now, user_id, address_id))
        else:
            columns = ", ".join(("user_id", "account_role", *ADDRESS_FIELDS, "is_default", "created_at", "updated_at"))
            marks = ", ".join("?" for _ in range(2 + len(ADDRESS_FIELDS) + 3))
            db.execute(f"INSERT INTO addresses ({columns}) VALUES ({marks})",
                       (user_id, account_role, *[clean[f] for f in ADDRESS_FIELDS], int(is_default), now, now))

def set_default_for_user(user_id: str, address_id: int) -> bool:
    with _connect() as db:
        exists = db.execute("SELECT id FROM addresses WHERE user_id = ? AND id = ?", (user_id, address_id)).fetchone()
        if not exists:
            return False
        db.execute("UPDATE addresses SET is_default = 0 WHERE user_id = ?", (user_id,))
        db.execute("UPDATE addresses SET is_default = 1, updated_at = ? WHERE user_id = ? AND id = ?",
                   (datetime.now(timezone.utc).isoformat(timespec="seconds"), user_id, address_id))
    return True

def delete_for_user(user_id: str, address_id: int) -> bool:
    with _connect() as db:
        row = db.execute("SELECT is_default FROM addresses WHERE user_id = ? AND id = ?",
                         (user_id, address_id)).fetchone()
        if not row:
            return False
        was_default = bool(row["is_default"])
        db.execute("DELETE FROM addresses WHERE user_id = ? AND id = ?", (user_id, address_id))
        if was_default:
            next_row = db.execute("SELECT id FROM addresses WHERE user_id = ? ORDER BY id DESC LIMIT 1",
                                  (user_id,)).fetchone()
            if next_row:
                db.execute("UPDATE addresses SET is_default = 1, updated_at = ? WHERE user_id = ? AND id = ?",
                           (datetime.now(timezone.utc).isoformat(timespec="seconds"), user_id, next_row["id"]))
    return True
