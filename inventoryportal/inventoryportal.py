
import asyncio
import base64
import copy
import hmac
import json
import math
import os
import re
import secrets
import threading
import time
from functools import wraps
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timedelta
from pathlib import Path
from urllib.parse import quote

import reflex as rx

from .images import IMG
from . import address_store, shared_store

BG = "#eaf1fb"
NAV_BG, CARD, SOFT, BORDER = "rgba(255,255,255,.54)", "rgba(255,255,255,.48)", "rgba(229,238,251,.40)", "rgba(105,143,197,.38)"
TEXT, MUTED, DIM = "#102d59", "#5d708c", "#8291a7"
ACCENT, ACCENT_DK, ACCENT_BG = "#245ca8", "#18477f", "#e8f0fb"
GRAD = "linear-gradient(110deg, #12366b 0%, #245ca8 100%)"
ACTION_BLUE = ACCENT
LOW, OVER = 5, 50
GRID = "1fr 3.4fr 2.2fr 1.4fr 2fr"

IMAGE_EXTS = (".png", ".jpg", ".jpeg", ".webp", ".gif")

_GEOCODE_LOCK = threading.Lock()
_GEOCODE_CACHE: dict[tuple[float, float], dict[str, str]] = {}
_GEOCODE_LAST_REQUEST = 0.0


def reverse_geocode_ph(lat: float, lon: float) -> dict[str, str]:
    global _GEOCODE_LAST_REQUEST
    cache_key = (round(lat, 5), round(lon, 5))
    if cache_key in _GEOCODE_CACHE:
        return dict(_GEOCODE_CACHE[cache_key])
    with _GEOCODE_LOCK:
        if cache_key in _GEOCODE_CACHE:
            return dict(_GEOCODE_CACHE[cache_key])
        wait = 1.05 - (time.monotonic() - _GEOCODE_LAST_REQUEST)
        if wait > 0:
            time.sleep(wait)
        params = urllib.parse.urlencode({"format": "jsonv2", "lat": lat, "lon": lon,
                                         "addressdetails": 1, "zoom": 18, "accept-language": "en"})
        req = urllib.request.Request(
            f"https://nominatim.openstreetmap.org/reverse?{params}",
            headers={"User-Agent": "InventoMarketplace/1.0 (user-confirmed address pin)",
                     "Accept": "application/json"})
        try:
            with urllib.request.urlopen(req, timeout=12) as response:
                result = json.loads(response.read().decode("utf-8"))
            address = result.get("address") or {}
            region = address.get("region") or address.get("state") or ""
            province = (address.get("province") or address.get("county") or
                        address.get("state_district") or "")
            if not province and address.get("state") and address.get("state") != region:
                province = address["state"]
            city = (address.get("municipality") or address.get("city") or address.get("town") or
                    address.get("village") or address.get("city_district") or address.get("county") or "")
            barangay = (address.get("barangay") or address.get("suburb") or address.get("neighbourhood") or
                        address.get("quarter") or address.get("hamlet") or "")
            found = {"region": region, "province": province, "city": city, "barangay": barangay,
                     "postal_code": address.get("postcode") or ""}
            _GEOCODE_CACHE[cache_key] = found
            _GEOCODE_LAST_REQUEST = time.monotonic()
            return dict(found)
        except Exception:
            _GEOCODE_LAST_REQUEST = time.monotonic()
            raise


MAP_PICKER_SCRIPT = r'''(()=>new Promise((resolve)=>{
  const overlay=document.getElementById("address-map-overlay"), mapNode=document.getElementById("address-map");
  const status=document.getElementById("address-map-status"), confirm=document.getElementById("address-map-confirm");
  const cancel=document.getElementById("address-map-cancel");
  if(!overlay||!mapNode){resolve("");return;}
  overlay.style.display="flex"; document.body.style.overflow="hidden";
  let selected=null, map=null, marker=null, accuracyCircle=null, done=false;
  const finish=(value)=>{if(done)return;done=true;document.body.style.overflow="";overlay.style.display="none";
    if(map){map.remove();map=null;}marker=null;accuracyCircle=null;mapNode.innerHTML="";resolve(value||"");};
  const say=(text)=>{if(status)status.textContent=text;};
  cancel.onclick=()=>finish("");
  confirm.onclick=()=>{if(!selected){say("Choose a point on the map first.");return;}
    finish(JSON.stringify({latitude:selected.lat,longitude:selected.lng}));};
  const loadLeaflet=()=>new Promise((ok,bad)=>{
    if(window.L){ok();return;}
    if(!document.getElementById("leaflet-css")){const l=document.createElement("link");l.id="leaflet-css";l.rel="stylesheet";l.href="https://unpkg.com/leaflet@1.9.4/dist/leaflet.css";document.head.appendChild(l);}
    const prior=document.getElementById("leaflet-js");if(prior){if(window.L){ok();return;}if(prior.dataset.failed==="true"){prior.remove();}else{prior.addEventListener("load",ok,{once:true});prior.addEventListener("error",bad,{once:true});return;}}
    const s=document.createElement("script");s.id="leaflet-js";s.src="https://unpkg.com/leaflet@1.9.4/dist/leaflet.js";s.onload=ok;s.onerror=()=>{s.dataset.failed="true";bad();};document.head.appendChild(s);
  });
  const showMap=(center,message,accuracy)=>loadLeaflet().then(()=>{
    say(message||"Drag the pin or tap the map to place it at your address.");
    if(!map){map=L.map(mapNode,{scrollWheelZoom:true}).setView(center,16);
      L.tileLayer("https://{s}.tile.openstreetmap.org/{z}/{x}/{y}.png",{maxZoom:19,attribution:'&copy; <a href="https://www.openstreetmap.org/copyright" target="_blank" rel="noreferrer">OpenStreetMap</a>'}).addTo(map);
    }else{map.setView(center,16);}
    map.off("click");
    map.on("click",e=>place(e.latlng,true));
    if(marker)marker.remove();place(L.latLng(center[0],center[1]));
    if(accuracyCircle)accuracyCircle.remove();
    if(Number.isFinite(accuracy)&&accuracy>0){
      accuracyCircle=L.circle(center,{radius:accuracy,color:"#245ca8",weight:1,fillColor:"#3b82f6",fillOpacity:.12}).addTo(map);
      say("Blue area shows GPS accuracy (about "+Math.round(accuracy)+" m). Drag the pin or tap the map to refine it.");
    }
    setTimeout(()=>map.invalidateSize(),120);
  }).catch(()=>say("The map could not load. Check your connection or enter the address fields manually."));
  function place(point,manual=false){selected=point;if(marker){marker.setLatLng(point);}else{marker=L.marker(point,{draggable:true}).addTo(map);marker.on("dragend",()=>{selected=marker.getLatLng();if(accuracyCircle){accuracyCircle.remove();accuracyCircle=null;}say("Pin moved. Confirm to look up this location's address.");});}
    if(manual&&accuracyCircle){accuracyCircle.remove();accuracyCircle=null;}
    say(manual?"Pin moved. Confirm to look up this location's address.":"Pin selected. Drag it or tap the map to refine the location, then confirm.");}
  if(!navigator.geolocation){showMap([14.5995,120.9842],"Location is unavailable in this browser. Move the pin manually.");return;}
  say("Requesting your location permission…");
  navigator.geolocation.getCurrentPosition(
    pos=>showMap([pos.coords.latitude,pos.coords.longitude],"Your current location is shown. Adjust the draggable pin before confirming.",pos.coords.accuracy),
    err=>showMap([14.5995,120.9842],err.code===1?"Location permission was denied. Move the pin manually to your area.":"Could not detect your location. Move the pin manually to your area."),
    {enableHighAccuracy:true,timeout:20000,maximumAge:0});
}))()'''


def money(x: float) -> str:
    return f"₱{x:,.2f}"


def tag_for(stock: int) -> dict:
    if stock < LOW:
        return {"tag": f"Low Stock ({stock})", "fg": "#b91c1c", "bg": "#fee2e2", "bd": "#fca5a5"}
    if stock > OVER:
        return {"tag": f"Over-Stock ({stock})", "fg": "#b45309", "bg": "#fef3c7", "bd": "#fcd34d"}
    return {"tag": f"In Stock ({stock})", "fg": "#047857", "bg": "#d1fae5", "bd": "#6ee7b7"}


def up_url(fname) -> rx.Var:
    return rx.get_upload_url(fname)


async def save_upload(files, prefix: str, max_bytes: int):
    if not files:
        return "", "Choose a photo first."
    f = files[0]
    ext = Path(getattr(f, "filename", None) or getattr(f, "name", "") or "").suffix.lower()
    if ext not in IMAGE_EXTS:
        return "", "Use a PNG, JPG, WEBP or GIF image."
    data = await f.read()
    if not data:
        return "", "That file is empty. Choose another photo."
    if len(data) > max_bytes:
        return "", f"Image must be under {max_bytes // 1_000_000} MB."
    name = f"{prefix}_{secrets.token_hex(6)}{ext}"
    out = rx.get_upload_dir() / name
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_bytes(data)
    return name, ""


def _grad(i, a, b, d="0 0 1 1"):
    x1, y1, x2, y2 = d.split()
    return (f'<linearGradient id="{i}" x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}">'
            f'<stop offset="0" stop-color="{a}"/><stop offset="1" stop-color="{b}"/></linearGradient>')


DEFS = ("<defs>" + _grad("t", "#ffffff", "#cdd8e8") + _grad("f", "#8fa2bd", "#5c6e8a", "0 0 0 1")
        + _grad("s", "#5c6e8a", "#3b4b66", "0 0 1 0") + _grad("bt", "#8db1f8", "#4a78e6")
        + _grad("bf", "#2f63d8", "#1d4ed8", "0 0 0 1") + _grad("bs", "#1d4ed8", "#16379c", "0 0 1 0")
        + _grad("dk", "#64748b", "#0f172a") + _grad("ms", "#ffffff", "#9fb0c8")
        + '<radialGradient id="fl"><stop offset="0" stop-color="#0f2742" stop-opacity=".30"/>'
          '<stop offset="1" stop-color="#0f2742" stop-opacity="0"/></radialGradient></defs>')


def _iso(x, y, w, h, dx, dy, t="t", f="f", s="s"):
    return (f'<polygon points="{x},{y} {x+w},{y} {x+w+dx},{y-dy} {x+dx},{y-dy}" fill="url(#{t})" stroke="#fff" stroke-opacity=".7" stroke-width=".5"/>'
            f'<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="url(#{f})"/>'
            f'<polygon points="{x+w},{y} {x+w+dx},{y-dy} {x+w+dx},{y-dy+h} {x+w},{y+h}" fill="url(#{s})"/>')


def _svg(body):
    return ('<svg viewBox="0 0 130 90" xmlns="http://www.w3.org/2000/svg">' + DEFS +
            '<ellipse cx="66" cy="78" rx="56" ry="8" fill="url(#fl)"/>' + body + "</svg>")


def _keyboard():
    P = lambda u, v: (14 + 80 * u + 24 * v, 58 - 22 * v)

    def key(u0, u1, v0, v1, fill="#ffffff"):
        pts = " ".join(f"{x:.1f},{y:.1f}" for x, y in (P(u0, v0), P(u1, v0), P(u1, v1), P(u0, v1)))
        return f'<polygon points="{pts}" fill="{fill}" stroke="#9aa9bf" stroke-width=".35"/>'

    keys = ""
    for r in range(3):
        for c in range(10):
            u0 = 0.035 + c * 0.095
            keys += key(u0, u0 + 0.078, 0.30 + r * 0.22, 0.47 + r * 0.22,
                        "#9db9f5" if (r == 0 and c == 9) else "#ffffff")
    for c in (0, 1, 8, 9):
        u0 = 0.035 + c * 0.095
        keys += key(u0, u0 + 0.078, 0.08, 0.25)
    keys += key(0.23, 0.74, 0.08, 0.25)
    return _svg(_iso(14, 58, 80, 9, 24, 22) + keys)


def _mouse():
    return _svg(
        '<path d="M44 76 C30 72 30 46 44 34 C56 24 80 26 88 40 C96 54 94 72 80 78 C70 82 56 80 44 76Z" fill="#53647e"/>'
        '<path d="M44 71 C30 67 30 41 44 29 C56 19 80 21 88 35 C96 49 94 67 80 73 C70 77 56 75 44 71Z" fill="url(#ms)" stroke="#6b7c96" stroke-width=".8"/>'
        '<path d="M64 22 L64 46 M42 45 C54 50 76 50 92 44" fill="none" stroke="#7a8aa3" stroke-width="1"/>'
        '<rect x="61.5" y="28" width="5" height="12" rx="2.5" fill="#1d4ed8"/>'
        '<ellipse cx="54" cy="34" rx="9" ry="4" fill="#fff" opacity=".65"/>'
        '<path d="M48 66 C58 72 74 72 84 66" fill="none" stroke="#4a78e6" stroke-width="1.6" stroke-linecap="round"/>')


def _hub():
    ports = "".join(f'<rect x="{24 + i * 11}" y="56" width="8" height="5.5" rx="1.2" fill="#0f172a"/>' for i in range(6))
    return _svg(_iso(18, 52, 72, 14, 24, 18) + ports +
                '<circle cx="84" cy="58.8" r="1.8" fill="#38bdf8"/>'
                '<path d="M114 38 C124 42 124 58 110 66" fill="none" stroke="#334155" stroke-width="2.4" stroke-linecap="round"/>')


def _headset():
    return _svg(
        '<path d="M30 52 C28 10 92 10 90 52" fill="none" stroke="#334155" stroke-width="6" stroke-linecap="round"/>'
        '<path d="M31 50 C30 17 89 17 89 50" fill="none" stroke="#94a3b8" stroke-width="1.2" opacity=".7"/>'
        '<rect x="18" y="42" width="24" height="36" rx="10" fill="url(#dk)"/>'
        '<rect x="78" y="42" width="24" height="36" rx="10" fill="url(#dk)"/>'
        '<rect x="38" y="48" width="8" height="24" rx="4" fill="url(#bf)"/>'
        '<rect x="74" y="48" width="8" height="24" rx="4" fill="url(#bf)"/>'
        '<ellipse cx="26" cy="54" rx="3" ry="7" fill="#fff" opacity=".28"/>'
        '<path d="M24 76 Q22 88 46 86" fill="none" stroke="#334155" stroke-width="2.2" stroke-linecap="round"/>'
        '<circle cx="48" cy="86" r="3" fill="#0f172a"/>')


def _box():
    return _svg(_iso(30, 50, 56, 26, 26, 18, "bt", "bf", "bs") +
                '<rect x="52" y="50" width="12" height="26" fill="#ffffff" opacity=".35"/>')


def _uri(svg):
    return "data:image/svg+xml;utf8," + quote(svg, safe="")


ART = dict(IMG)
ART["box"] = _uri(_box())
TV_PHOTO_PATH = Path(__file__).resolve().parents[1] / "uploaded_files" / "catalog_tv_centered.jpg"
TV_PHOTO = "data:image/jpeg;base64," + base64.b64encode(TV_PHOTO_PATH.read_bytes()).decode("ascii")

PHOTO_ART = {
    "kb": ART["kb"],
    "mouse": up_url("catalog_mouse.png"),
    "hub": ART["hub"],
    "headset": up_url("catalog_headset.jpg"),
    "monitor": up_url("catalog_monitor.webp"),
    "webcam": up_url("catalog_webcam_full.jpg"),
    "ssd": up_url("catalog_ssd_neutral.jpg"),
    "speaker": up_url("catalog_speaker_full.jpg"),
    "watch": up_url("catalog_watch.jpg"),
    "powerbank": up_url("catalog_powerbank_full.jpg"),
    "laptop": up_url("catalog_laptop.jpg"),
    "gamepad": up_url("catalog_gamepad.jpg"),
    "tablet": up_url("catalog_tablet.jpg"),
    "phone": up_url("catalog_phone.jpg"),
    "router": up_url("catalog_router.jpg"),
    "printer": up_url("catalog_printer.jpg"),
    "earbuds": up_url("catalog_earbuds.jpg"),
    "camera": up_url("catalog_camera.jpg"),
    "projector": up_url("catalog_projector.jpg"),
    "gpu": up_url("catalog_gpu.jpg"),
    "microphone": up_url("catalog_microphone.jpg"),
    "drone": up_url("catalog_drone.jpg"),
    "vr": up_url("catalog_vr.jpg"),
    "tv": TV_PHOTO,
    "console": up_url("catalog_console.jpg"),
    "securitycam": up_url("catalog_security_camera.jpg"),
}


KINDS = [("kb", ("keyboard",), "Keyboards"), ("mouse", ("mouse",), "Mice"),
         ("hub", ("hub", "dock"), "Docks & Hubs"),
         ("securitycam", ("security camera", "surveillance camera", "cctv"), "Security Cameras"),
         ("vr", ("vr headset", "virtual reality", "vr"), "VR & AR"),
         ("camera", ("mirrorless camera", "digital camera", "dslr", "camera"), "Cameras"),
         ("earbuds", ("earbuds", "earbud", "earphones", "earphone"), "Earbuds"),
         ("headset", ("headset", "headphone"), "Audio"),
         ("microphone", ("microphone", "mic"), "Microphones"),
         ("monitor", ("monitor", "display"), "Monitors"), ("webcam", ("webcam", "camera"), "Webcams"),
         ("ssd", ("ssd", "hard drive", "flash drive", "storage"), "Storage"),
         ("speaker", ("speaker",), "Speakers"), ("watch", ("watch",), "Wearables"),
         ("projector", ("projector",), "Projectors"),
         ("gpu", ("graphics card", "gpu", "video card"), "Graphics Cards"),
         ("drone", ("drone", "quadcopter"), "Drones"),
         ("tv", ("smart tv", "television", "tv"), "TVs"),
         ("powerbank", ("power bank", "powerbank", "charger"), "Power"),
         ("laptop", ("laptop", "notebook", "ultrabook"), "Laptops"),
         ("console", ("playstation", "game console", "xbox console"), "Consoles"),
         ("gamepad", ("controller", "gamepad", "game pad"), "Gaming"),
         ("tablet", ("tablet", "ipad"), "Tablets"),
         ("phone", ("smartphone", "mobile phone", "cellphone"), "Smartphones"),
         ("router", ("router", "network"), "Networking"),
         ("printer", ("printer",), "Printers")]


def _kind(name: str) -> str:
    n = name.lower()
    for k, words, _ in KINDS:
        if any(w in n for w in words):
            return k
    return "box"


def cat_for(name: str) -> str:
    k = _kind(name)
    for kk, _, c in KINDS:
        if kk == k:
            return c
    return "Accessories"


def generate_signup_code() -> str:
    return f"{secrets.randbelow(1_000_000):06d}"


def signup_code_matches(expected: str, candidate: str) -> bool:
    return (
        len(expected) == 6
        and len(candidate) == 6
        and candidate.isascii()
        and candidate.isdigit()
        and hmac.compare_digest(expected, candidate)
    )


def _load_semaphore_key(env_path: Path | None = None) -> str:
    key = os.environ.get("SEMAPHORE_API_KEY", "").strip()
    if key:
        return key

    path = env_path or Path(__file__).resolve().parent.parent / ".env"
    if not path.is_file():
        return ""
    for line_number, raw_line in enumerate(path.read_text(encoding="utf-8-sig").splitlines(), 1):
        line = raw_line.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith("export "):
            line = line[7:].lstrip()
        name, separator, value = line.partition("=")
        if name.strip() != "SEMAPHORE_API_KEY":
            continue
        if not separator:
            raise ValueError(f"{path}:{line_number} must use SEMAPHORE_API_KEY=value.")
        value = value.strip()
        if value and value[0] in ("'", '"'):
            if len(value) < 2 or value[-1] != value[0]:
                raise ValueError(f"{path}:{line_number} has an unterminated SEMAPHORE_API_KEY value.")
            value = value[1:-1]
        key = value
    return key


SEMAPHORE_KEY = _load_semaphore_key()
_SMS_SEND_LOCK = threading.Lock()
_SMS_SEND_HISTORY: dict[str, list[float]] = {}


def _reserve_sms_send(phone: str) -> str:
    now = time.monotonic()
    with _SMS_SEND_LOCK:
        recent = [sent_at for sent_at in _SMS_SEND_HISTORY.get(phone, []) if now - sent_at < 3600]
        if recent and now - recent[-1] < 60:
            return "Wait one minute before requesting another code."
        if len(recent) >= 5:
            return "Too many codes requested for this number. Try again in an hour."
        recent.append(now)
        _SMS_SEND_HISTORY[phone] = recent
    return ""

def send_sms(phone: str, code: str) -> tuple[bool, str]:
    if not SEMAPHORE_KEY:
        return False, "SMS is not configured. Add SEMAPHORE_API_KEY to .env or PowerShell, then restart the app."
    message = "Your Invento verification code is {otp}. It expires in 5 minutes."
    data = urllib.parse.urlencode({
        "apikey": SEMAPHORE_KEY,
        "number": phone.lstrip("+"),
        "message": message,
        "code": code,
    }).encode()
    req = urllib.request.Request(
        "https://api.semaphore.co/api/v4/otp",
        data=data,
        headers={"Accept": "application/json"},
    )
    try:
        with urllib.request.urlopen(req, timeout=15) as response:
            response_body = response.read()
    except urllib.error.HTTPError as error:
        if error.code in (401, 403):
            return False, "Semaphore rejected the API key. Check SEMAPHORE_API_KEY in .env or PowerShell."
        if error.code == 429:
            return False, "Semaphore rate-limited the request. Wait a moment and try again."
        return False, f"Semaphore rejected the OTP request (HTTP {error.code}). Check the API key and account credits."
    except (urllib.error.URLError, TimeoutError):
        return False, "Could not reach Semaphore. Check the server's internet connection and try again."

    try:
        result = json.loads(response_body.decode("utf-8"))
    except (json.JSONDecodeError, UnicodeDecodeError):
        return False, "Semaphore returned an unreadable response. Please try again."
    if not isinstance(result, list) or not result or not isinstance(result[0], dict):
        return False, "Semaphore did not accept the OTP request. Check the API key and account credits."

    message_result = result[0]
    if str(message_result.get("status", "")).casefold() not in {"queued", "pending", "sent"}:
        return False, "Semaphore rejected the SMS. Check your account credits and registered sender name."
    if str(message_result.get("code", "")) != code:
        return False, "Semaphore did not confirm the requested OTP code. Please try again."
    return True, ""


SMTP_HOST = os.environ.get("SMTP_HOST", "")
SMTP_PORT = int(os.environ.get("SMTP_PORT", "587") or 587)
SMTP_USER = os.environ.get("SMTP_USER", "")
SMTP_PASS = os.environ.get("SMTP_PASS", "")
SMTP_FROM = os.environ.get("SMTP_FROM", "") or SMTP_USER
DEMO_EMAIL = not (SMTP_HOST and SMTP_USER and SMTP_PASS)


def send_email(to: str, subject: str, body: str) -> bool:
    print(f"[EMAIL] {subject} delivery requested.")
    if DEMO_EMAIL:
        return True
    try:
        import smtplib
        from email.message import EmailMessage
        msg = EmailMessage()
        msg["From"], msg["To"], msg["Subject"] = SMTP_FROM, to, subject
        msg.set_content(body)
        with smtplib.SMTP(SMTP_HOST, SMTP_PORT, timeout=20) as server:
            server.starttls()
            server.login(SMTP_USER, SMTP_PASS)
            server.send_message(msg)
        return True
    except Exception as e:
        print("Email error:", e)
        return False


def valid_email(e: str) -> bool:
    return "@" in e and " " not in e and "." in e.split("@")[-1] and len(e.split("@")[0]) > 0 and not e.endswith(".")


def norm_phone(raw: str) -> str:
    d = "".join(c for c in raw if c.isdigit())
    if d.startswith("63") and len(d) == 12:
        d = d[2:]
    elif d.startswith("0") and len(d) == 11:
        d = d[1:]
    return "+63" + d if len(d) == 10 and d.startswith("9") else ""


SHIP_FEE = 50.0
FREE_SHIP_MIN = 2000.0
PRICE_COL = "#174f91"
PAY_METHODS = [("Cash on Delivery", "banknote"), ("GCash", "smartphone"), ("Maya", "wallet"),
               ("Credit / Debit Card", "credit-card")]
STATUS_STYLE = {"To Pay": ("#b45309", "#fef3c7"), "To Ship": ("#1d4ed8", "#e0ecff"),
                "To Receive": ("#0f766e", "#ccfbf1"), "Completed": ("#047857", "#d1fae5"),
                "Cancelled": ("#6b7280", "#eceff3")}
STATUS_NOTE = {"To Pay": "Waiting for your payment.", "To Ship": "The seller is preparing your parcel.",
               "To Receive": "Your parcel is on the way.", "Completed": "Order completed. Thank you for shopping!",
               "Cancelled": "This order was cancelled."}
ORDER_TABS = ["All", "To Pay", "To Ship", "To Receive", "Completed", "Cancelled"]
DESCS = {"Keyboards": "Responsive, durable keys with customizable lighting for work and play.",
         "Mice": "Precision tracking and a comfortable shape built for long sessions.",
         "Docks & Hubs": "Expand your laptop with multiple ports through a single USB-C connection.",
         "Audio": "Clear, immersive sound with a comfortable fit for all-day listening.",
         "Monitors": "Sharp, vivid display that makes work, movies and games look great.",
         "Webcams": "Crisp video and a built-in microphone for calls and streaming.",
         "Storage": "Fast, portable storage to keep your files safe and always within reach.",
         "Speakers": "Powerful 360-degree sound in a compact, portable design.",
         "Wearables": "Track your activity, notifications and time right from your wrist.",
         "Power": "High-capacity portable power to keep your devices charged on the go."}

ID_TYPES = ["Philippine National ID", "Driver's License", "Passport", "UMID", "SSS ID", "Postal ID",
            "PRC ID", "Voter's ID", "TIN ID"]


def compute_checkout(products, cart, selected, voucher):
    by_pid = {str(p["id"]): p for p in products}
    groups = {}
    for pid in selected:
        p, qty = by_pid.get(pid), cart.get(pid, 0)
        if not p or qty <= 0:
            continue
        g = groups.setdefault(p.get("seller", "seller_user"), {"lines": [], "items": 0.0})
        g["lines"].append({"pid": p["id"], "name": p["name"], "qty": qty, "price": p["price"],
                           "photo": p.get("photo", "")})
        g["items"] += qty * p["price"]
    for g in groups.values():
        g["ship"] = 0.0 if g["items"] >= FREE_SHIP_MIN else SHIP_FEE
    merch = sum(g["items"] for g in groups.values())
    ship_total = sum(g["ship"] for g in groups.values())
    discount = 0.0
    if voucher == "WELCOME100" and merch >= 1000:
        discount = 100.0
    elif voucher == "FREESHIP":
        discount = ship_total
    return groups, merch, ship_total, discount, max(merch + ship_total - discount, 0.0)


def visible_orders_for(orders, role, user):
    if role == "admin":
        return list(orders)
    if role == "seller":
        return [o for o in orders if o["seller"] == user or o["user"] == user]
    return [o for o in orders if o["user"] == user]


def shop_name(profiles, roles, u) -> str:
    return (profiles.get(u) or {}).get("shop") or ("Invento Official" if roles.get(u) == "admin" else u)


def seller_live(verifs, roles, u) -> bool:
    r = roles.get(u)
    return r == "admin" or (r == "seller" and (verifs.get(u) or {}).get("status") == "verified")


def seller_verification_progress(status: str, details: dict[str, str]) -> int:
    if status == "verified":
        return 100
    if status == "pending":
        return 80
    if status == "rejected":
        return 50
    weights = {"id_type": 15, "front": 20, "back": 20, "selfie": 20}
    return sum(weight for key, weight in weights.items() if details.get(key))


def admin_eight_week_totals(orders: list[dict]) -> list[float]:
    today = datetime.now().date()
    this_week_start = today - timedelta(days=today.weekday())
    first_week_start = this_week_start - timedelta(weeks=7)
    totals = [0.0] * 8
    for order in orders:
        if order["status"] == "Cancelled":
            continue
        try:
            order_day = datetime.strptime(order.get("time", "").split(" ", 1)[0], "%Y-%m-%d").date()
        except ValueError:
            continue
        week_index = (order_day - first_week_start).days // 7
        if 0 <= week_index < 8:
            totals[week_index] += order["total"]
    return totals


def shared_data_event(method):
    @wraps(method)
    def wrapped(self, *args, **kwargs):
        defaults = self._shared_data_snapshot()
        with shared_store.edit(defaults) as (data, revision):
            self._apply_shared_data(data, revision)
            result = method(self, *args, **kwargs)
            data.clear()
            data.update(self._shared_data_snapshot())
            self._shared_revision = revision + 1
            return result
    return wrapped


class State(rx.State):
    _users: dict[str, str] = {"admin_user": "admin123", "seller_user": "seller123", "customer_user": "cust123"}
    _terms_accepted: dict[str, bool] = {}
    roles: dict[str, str] = {"admin_user": "admin", "seller_user": "seller", "customer_user": "customer"}
    profiles: dict[str, dict[str, str]] = {
        "admin_user": {"name": "Alex Admin", "email": "", "phone": "", "addr": "", "city": "", "zip": "",
                       "photo": "", "shop": "Invento Official"},
        "seller_user": {"name": "Sam Seller", "email": "", "phone": "", "addr": "", "city": "", "zip": "",
                        "photo": "", "shop": "TechHub Manila"},
        "customer_user": {"name": "Casey Buyer", "email": "", "phone": "+639171234567",
                          "addr": "123 Rizal Street, Barangay San Roque", "city": "Antipolo, Rizal", "zip": "1870",
                          "photo": "", "shop": ""},
    }
    logged_in: bool = False
    current_user: str = ""
    auth_mode: str = "login"
    auth_user: str = ""
    auth_pass: str = ""
    show_auth_password: bool = False
    reset_email: str = ""
    reset_code_input: str = ""
    reset_code_hint: str = ""
    reset_new_password: str = ""
    reset_confirm_password: str = ""
    reset_code_sent: bool = False
    reset_code_verified: bool = False
    reset_attempts: int = 0
    _reset_code: str = ""
    _reset_user: str = ""
    _reset_expires: float = 0.0
    reg_first: str = ""
    reg_middle: str = ""
    reg_last: str = ""
    reg_phone: str = ""
    reg_user: str = ""
    reg_pass: str = ""
    reg_pass2: str = ""
    reg_step: str = "form"
    reg_verification_method: str = "generated"
    reg_phone_norm: str = ""
    otp_input: str = ""
    otp_attempts: int = 0
    otp_sent: bool = False
    phone_verified: bool = False
    _otp_code: str = ""
    _otp_expires: float = 0.0
    reg_generated_code_display: str = ""
    reg_generated_code_input: str = ""
    reg_generated_code_verified: bool = False
    reg_generated_code_attempts: int = 0
    _reg_generated_code: str = ""
    _reg_generated_code_expires: float = 0.0

    p_name: str = ""
    p_email: str = ""
    p_phone: str = ""
    p_addr: str = ""
    p_city: str = ""
    p_zip: str = ""
    p_photo: str = ""
    settings_section: str = "profile"
    admin_section: str = "overview"
    admin_search: str = ""
    sidebar_open: bool = False
    support_chat_open: bool = True
    support_chat_input: str = ""
    support_chat_messages: list[dict[str, str]] = []
    show_terms: bool = False
    terms_view: bool = False
    n_orders: bool = True
    n_stock: bool = True
    n_promos: bool = False
    pw_cur: str = ""
    pw_new: str = ""
    pw_conf: str = ""

    address_rows: list[dict[str, str]] = []
    address_form_open: bool = False
    address_edit_id: int = 0
    address_recipient: str = ""
    address_phone: str = ""
    address_region: str = ""
    address_province: str = ""
    address_city: str = ""
    address_barangay: str = ""
    address_postal_code: str = ""
    address_street: str = ""
    address_house: str = ""
    address_unit: str = ""
    address_landmark: str = ""
    address_latitude: str = ""
    address_longitude: str = ""
    address_label: str = "Home"
    address_default: bool = False
    address_geo_status: str = ""

    products: list[dict] = [
        {"id": 101, "name": "Wireless Mechanical Keyboard", "stock": 14, "price": 4990.00, "seller": "seller_user", "sold": 128},
        {"id": 102, "name": "Ergonomic Pro Gaming Mouse", "stock": 3, "price": 2490.00, "seller": "seller_user", "sold": 96},
        {"id": 103, "name": "USB-C 8-in-1 Docking Hub", "stock": 62, "price": 1890.00, "seller": "seller_user", "sold": 214},
        {"id": 104, "name": "Noise-Cancelling Studio Headset", "stock": 8, "price": 7490.00, "seller": "seller_user", "sold": 75},
        {"id": 105, "name": "27-inch 4K UHD Monitor", "stock": 11, "price": 18990.00, "seller": "seller_user", "sold": 41},
        {"id": 106, "name": "1080p HD Webcam with Mic", "stock": 25, "price": 1990.00, "seller": "seller_user", "sold": 63},
        {"id": 107, "name": "Portable SSD 1TB USB-C", "stock": 40, "price": 5490.00, "seller": "seller_user", "sold": 150},
        {"id": 108, "name": "Bluetooth Portable Speaker", "stock": 4, "price": 3290.00, "seller": "seller_user", "sold": 87},
        {"id": 109, "name": "Smartwatch Fitness Tracker", "stock": 18, "price": 4990.00, "seller": "seller_user", "sold": 59},
        {"id": 110, "name": "20,000mAh Power Bank", "stock": 58, "price": 1790.00, "seller": "seller_user", "sold": 102},
        {"id": 111, "name": "14-inch Ultrabook Laptop 16GB / 512GB", "stock": 8, "price": 34990.00, "seller": "seller_user", "sold": 24},
        {"id": 112, "name": "Wireless Bluetooth Gaming Controller", "stock": 21, "price": 2590.00, "seller": "seller_user", "sold": 66},
        {"id": 113, "name": "Portable SSD 2TB USB-C", "stock": 12, "price": 8990.00, "seller": "seller_user", "sold": 18},
        {"id": 114, "name": "Samsung Galaxy S25 256GB 5G Smartphone", "stock": 9, "price": 39990.00, "seller": "seller_user", "sold": 27},
        {"id": 115, "name": "10-inch Android Tablet 128GB", "stock": 14, "price": 14990.00, "seller": "seller_user", "sold": 35},
        {"id": 116, "name": "TP-Link Wi-Fi 6 AX3000 Router", "stock": 7, "price": 5990.00, "seller": "seller_user", "sold": 22},
        {"id": 117, "name": "Brother Compact Wi-Fi Laser Printer", "stock": 5, "price": 12990.00, "seller": "seller_user", "sold": 13},
        {"id": 118, "name": "True Wireless Earbuds with Charging Case", "stock": 18, "price": 3290.00, "seller": "seller_user", "sold": 43},
        {"id": 119, "name": "24MP Mirrorless Camera with Zoom Lens", "stock": 4, "price": 42990.00, "seller": "seller_user", "sold": 16},
        {"id": 120, "name": "Nebula Capsule Air Portable Projector", "stock": 7, "price": 18990.00, "seller": "seller_user", "sold": 14},
        {"id": 121, "name": "NVIDIA GeForce RTX 4060 8GB Graphics Card", "stock": 5, "price": 25990.00, "seller": "seller_user", "sold": 10},
        {"id": 122, "name": "USB Condenser Microphone with Desktop Stand", "stock": 12, "price": 2990.00, "seller": "seller_user", "sold": 30},
        {"id": 123, "name": "DJI Mavic Mini 4K Camera Drone", "stock": 6, "price": 26990.00, "seller": "seller_user", "sold": 9},
        {"id": 124, "name": "Meta Quest 3S VR Headset with Controllers", "stock": 4, "price": 19990.00, "seller": "seller_user", "sold": 7},
        {"id": 125, "name": "32-inch Full HD Smart Television", "stock": 8, "price": 15990.00, "seller": "seller_user", "sold": 21},
        {"id": 126, "name": "PlayStation 5 Slim Disc Console", "stock": 3, "price": 34990.00, "seller": "seller_user", "sold": 12},
        {"id": 127, "name": "Pan-Tilt Indoor Wi-Fi Security Camera", "stock": 16, "price": 2490.00, "seller": "seller_user", "sold": 25},
    ]
    next_id: int = 128
    new_name: str = ""
    new_stock: str = ""
    new_price: str = ""
    edit_id: int = 0
    edit_name: str = ""
    edit_stock: str = ""
    edit_price: str = ""
    new_photo: str = ""
    edit_photo: str = ""
    seller_add_open: bool = False
    seller_section: str = "inventory"
    inventory_search: str = ""
    inventory_filter: str = "All"
    search: str = ""
    catalog_sort: str = "Most sold"
    hide_low_stock: bool = False
    cart_selected: list[str] = []
    pay_method: str = "Cash on Delivery"
    voucher_code: str = ""
    voucher_applied: str = ""
    order_tab: str = "All"
    detail_qty: int = 1
    reg_type: str = "customer"
    reg_shop: str = ""
    p_shop: str = ""
    cart: dict[str, int] = {}
    orders: list[dict] = [
        {"id": 1001, "user": "customer_user", "seller": "seller_user", "status": "Completed",
         "method": "Cash on Delivery", "time": "2026-11-16 10:42", "ship": 50.0, "disc": 0.0, "total": 5040.0,
         "addr": "Casey Buyer | +639171234567 | 123 Rizal Street, Barangay San Roque, Antipolo, Rizal 1870",
         "lines": [{"pid": 101, "name": "Wireless Mechanical Keyboard", "qty": 1, "price": 4990.00}]},
        {"id": 1002, "user": "customer_user", "seller": "seller_user", "status": "To Receive",
         "method": "GCash", "time": "2026-11-27 15:10", "ship": 50.0, "disc": 0.0, "total": 2540.0,
         "addr": "Casey Buyer | +639171234567 | 123 Rizal Street, Barangay San Roque, Antipolo, Rizal 1870",
         "lines": [{"pid": 102, "name": "Ergonomic Pro Gaming Mouse", "qty": 1, "price": 2490.00}]},
        {"id": 1003, "user": "customer_user", "seller": "seller_user", "status": "To Ship",
         "method": "Cash on Delivery", "time": "2026-11-29 09:25", "ship": 0.0, "disc": 0.0, "total": 3780.0,
         "addr": "Casey Buyer | +639171234567 | 123 Rizal Street, Barangay San Roque, Antipolo, Rizal 1870",
         "lines": [{"pid": 103, "name": "USB-C 8-in-1 Docking Hub", "qty": 2, "price": 1890.00}]},
    ]
    _shared_carts: dict[str, dict[str, int]] = {}
    _shared_preferences: dict[str, dict[str, bool]] = {}
    _shared_revision: int = 0
    _live_refresh_running: bool = False

    verifs: dict[str, dict[str, str]] = {
        "seller_user": {"status": "verified", "id_type": "", "front": "", "back": "", "selfie": "",
                        "note": "", "time": ""}}
    verify_open: bool = False
    v_id_type: str = ""
    v_front: str = ""
    v_back: str = ""
    v_selfie: str = ""
    reject_reason: str = ""

    def set_auth_user(self, v: str): self.auth_user = v
    def set_auth_pass(self, v: str): self.auth_pass = v
    def toggle_auth_password(self): self.show_auth_password = not self.show_auth_password
    def set_reset_email(self, v: str): self.reset_email = v
    def set_reset_code_input(self, v: str): self.reset_code_input = "".join(c for c in v if c.isdigit())[:6]
    def set_reset_new_password(self, v: str): self.reset_new_password = v
    def set_reset_confirm_password(self, v: str): self.reset_confirm_password = v
    def set_reg_first(self, v: str): self.reg_first = v
    def set_reg_middle(self, v: str): self.reg_middle = v
    def set_reg_last(self, v: str): self.reg_last = v
    def set_reg_type(self, v: str): self.reg_type = v
    def set_reg_shop(self, v: str): self.reg_shop = v
    def set_p_shop(self, v: str): self.p_shop = v
    def set_support_chat_input(self, v: str): self.support_chat_input = v
    def set_sidebar_open(self, is_open: bool): self.sidebar_open = is_open
    def set_settings_section(self, section: str):
        if section in ("profile", "security", "notifications", "addresses", "legal", "about", "help"):
            self.settings_section = section
    def set_admin_section(self, section: str):
        if section in ("overview", "sellers", "buyers", "verification", "orders", "products"):
            self.admin_section = section
    def set_admin_search(self, value: str):
        self.admin_search = value
    def open_profile_settings(self):
        self.settings_section = "profile"
        return rx.redirect("/settings")
    def toggle_support_chat(self):
        self.support_chat_open = not self.support_chat_open
        if self.support_chat_open and not self.support_chat_messages:
            self._start_support_chat()
    def open_support_chat(self):
        self.support_chat_open = True
        if not self.support_chat_messages:
            self._start_support_chat()
    def _start_support_chat(self):
        self.support_chat_messages = [{
            "role": "assistant",
            "text": "Hi! I can help with passwords, shopping, orders, seller setup, and saved addresses. What would you like to do?",
            "href": "",
        }]
    def ask_support_question(self, question: str):
        question = (question or self.support_chat_input).strip()
        if not question:
            return
        answer, href = support_answer(question)
        messages = list(self.support_chat_messages)
        messages.extend([
            {"role": "user", "text": question, "href": ""},
            {"role": "assistant", "text": answer, "href": href},
        ])
        self.support_chat_messages = messages[-40:]
        self.support_chat_input = ""
    def send_support_message(self, form_data: dict[str, str]):
        self.ask_support_question(form_data.get("question") or self.support_chat_input)
    def clear_support_chat(self):
        self.support_chat_messages = []
        self.support_chat_open = False
        self.toggle_support_chat()
    def set_catalog_sort(self, value: str):
        if value in ("Most sold", "Newest", "Price: Low to High", "Price: High to Low"):
            self.catalog_sort = value
    def set_hide_low_stock(self, value: bool): self.hide_low_stock = value
    def set_address_recipient(self, v: str): self.address_recipient = v
    def set_address_phone(self, v: str): self.address_phone = v
    def set_address_region(self, v: str): self.address_region = v
    def set_address_province(self, v: str): self.address_province = v
    def set_address_city(self, v: str): self.address_city = v
    def set_address_barangay(self, v: str): self.address_barangay = v
    def set_address_postal_code(self, v: str): self.address_postal_code = v
    def set_address_street(self, v: str): self.address_street = v
    def set_address_house(self, v: str): self.address_house = v
    def set_address_unit(self, v: str): self.address_unit = v
    def set_address_landmark(self, v: str): self.address_landmark = v
    def set_address_label(self, v: str): self.address_label = v if v in ("Home", "Work", "Other") else "Other"
    def set_address_default(self, v: bool): self.address_default = v
    def set_pay_method(self, m: str): self.pay_method = m
    def set_voucher_code(self, v: str): self.voucher_code = v.strip().upper()
    def set_order_tab(self, t: str): self.order_tab = t
    def set_reg_phone(self, v: str):
        d = "".join(c for c in v if c.isdigit())
        if d.startswith("63") and len(d) >= 11:
            d = d[2:]
        if d.startswith("0"):
            d = d[1:]
        new_phone = d[:10]
        if new_phone != self.reg_phone:
            self._clear_reg_code_challenge()
        self.reg_phone = new_phone
        if norm_phone(self.reg_phone) != self.reg_phone_norm:
            self.phone_verified, self.otp_sent = False, False
            self._otp_code, self._otp_expires = "", 0.0

    def set_reg_verification_method(self, method: str):
        if method not in ("generated", "sms") or method == self.reg_verification_method:
            return
        self.reg_verification_method = method
        self.phone_verified = self.otp_sent = False
        self.reg_phone = self.reg_phone_norm = self.otp_input = self._otp_code = ""
        self._otp_expires = 0.0
        self._clear_reg_code_challenge()

    def _clear_reg_code_challenge(self):
        self.reg_generated_code_display = self.reg_generated_code_input = ""
        self.reg_generated_code_verified = False
        self.reg_generated_code_attempts = 0
        self._reg_generated_code = ""
        self._reg_generated_code_expires = 0.0

    def set_reg_user(self, v: str): self.reg_user = v
    def set_reg_pass(self, v: str): self.reg_pass = v
    def set_reg_pass2(self, v: str): self.reg_pass2 = v
    def set_otp_input(self, v: str): self.otp_input = "".join(c for c in v if c.isdigit())[:6]
    def set_reg_generated_code_input(self, v: str):
        self.reg_generated_code_input = "".join(c for c in v if c in "0123456789")[:6]
    def set_new_name(self, v: str): self.new_name = v
    def set_new_stock(self, v: str): self.new_stock = v
    def set_new_price(self, v: str): self.new_price = v
    def set_edit_name(self, v: str): self.edit_name = v
    def set_edit_stock(self, v: str): self.edit_stock = v
    def set_edit_price(self, v: str): self.edit_price = v
    def set_search(self, v: str): self.search = v
    def set_p_name(self, v: str): self.p_name = v
    def set_p_email(self, v: str): self.p_email = v
    def set_p_phone(self, v: str): self.p_phone = v
    def set_p_addr(self, v: str): self.p_addr = v
    def set_p_city(self, v: str): self.p_city = v
    def set_p_zip(self, v: str): self.p_zip = v
    def set_pw_cur(self, v: str): self.pw_cur = v
    def set_pw_new(self, v: str): self.pw_new = v
    def set_pw_conf(self, v: str): self.pw_conf = v
    @shared_data_event
    def set_n_orders(self, v: bool):
        self.n_orders = v
        self._save_preferences()

    @shared_data_event
    def set_n_stock(self, v: bool):
        self.n_stock = v
        self._save_preferences()

    @shared_data_event
    def set_n_promos(self, v: bool):
        self.n_promos = v
        self._save_preferences()

    def set_v_id_type(self, v: str): self.v_id_type = v
    def set_reject_reason(self, v: str): self.reject_reason = v
    def open_verify(self): self.verify_open = True
    def close_verify(self): self.verify_open = False

    def _shared_data_snapshot(self) -> dict:
        carts = copy.deepcopy(self._shared_carts)
        if self.current_user:
            carts[self.current_user] = copy.deepcopy(self.cart)
        preferences = copy.deepcopy(self._shared_preferences)
        if self.current_user:
            preferences[self.current_user] = {
                "orders": self.n_orders, "stock": self.n_stock, "promos": self.n_promos,
            }
        return {
            "users": copy.deepcopy(self._users),
            "roles": copy.deepcopy(self.roles),
            "profiles": copy.deepcopy(self.profiles),
            "products": copy.deepcopy(self.products),
            "orders": copy.deepcopy(self.orders),
            "verifs": copy.deepcopy(self.verifs),
            "next_id": self.next_id,
            "carts": carts,
            "preferences": preferences,
            "terms_accepted": copy.deepcopy(self._terms_accepted),
        }

    def _apply_shared_data(self, data: dict, revision: int):
        self._users = copy.deepcopy(data["users"])
        self.roles = copy.deepcopy(data["roles"])
        self.profiles = copy.deepcopy(data["profiles"])
        self.products = copy.deepcopy(data["products"])
        self.orders = copy.deepcopy(data["orders"])
        self.verifs = copy.deepcopy(data["verifs"])
        self.next_id = int(data["next_id"])
        self._shared_carts = copy.deepcopy(data.get("carts", {}))
        self._shared_preferences = copy.deepcopy(data.get("preferences", {}))
        self._terms_accepted = copy.deepcopy(data.get("terms_accepted", {}))
        self.cart = copy.deepcopy(self._shared_carts.get(self.current_user, {}))
        prefs = self._shared_preferences.get(self.current_user, {})
        self.n_orders = bool(prefs.get("orders", True))
        self.n_stock = bool(prefs.get("stock", True))
        self.n_promos = bool(prefs.get("promos", False))
        self._shared_revision = revision

    def _save_preferences(self):
        if not self.current_user:
            return
        self._shared_preferences[self.current_user] = {
            "orders": self.n_orders, "stock": self.n_stock, "promos": self.n_promos,
        }

    def _refresh_shared_data(self):
        db_revision = shared_store.revision()
        if db_revision is None or db_revision != self._shared_revision:
            data, revision = shared_store.load(self._shared_data_snapshot())
            previous_profile = copy.deepcopy(self.profiles.get(self.current_user, {}))
            profile_form_clean = bool(self.current_user) and all(
                getattr(self, state_name) == previous_profile.get(profile_name, "")
                for state_name, profile_name in (
                    ("p_name", "name"), ("p_email", "email"), ("p_phone", "phone"),
                    ("p_addr", "addr"), ("p_city", "city"), ("p_zip", "zip"),
                    ("p_photo", "photo"), ("p_shop", "shop"),
                )
            )
            self._apply_shared_data(data, revision)
            current_profile = self.profiles.get(self.current_user, {})
            if profile_form_clean and current_profile != previous_profile:
                self._load_profile()
        self._load_addresses()

    def sync_shared_data(self):
        self._refresh_shared_data()
        if self.logged_in and not self._live_refresh_running:
            self._live_refresh_running = True
            return State.live_refresh

    @rx.event(background=True)
    async def live_refresh(self):
        try:
            while True:
                await asyncio.sleep(2)
                async with self:
                    if not self.logged_in:
                        return
                    self._refresh_shared_data()
        finally:
            async with self:
                self._live_refresh_running = False

    @shared_data_event
    def accept_terms(self, reached_bottom: bool):
        if not self.show_terms:
            return
        if not reached_bottom:
            return rx.toast.error("Scroll to the bottom of the terms before agreeing.")
        if not self.current_user:
            return rx.toast.error("Your account session could not be restored. Please sign in again.")
        if self.current_user not in self._users or self.current_user not in self.roles:
            return rx.toast.error("Your account could not be found. Please contact support.")
        self.logged_in = True
        self._terms_accepted[self.current_user] = True
        self.show_terms = False
        self.terms_view = False
        self.verify_open = False
        return [
            rx.toast.success("Thank you! You accepted the Terms & Conditions."),
            rx.redirect("/"),
        ]

    def decline_terms(self):
        return self.logout()

    def open_terms(self):
        if self.roles.get(self.current_user) == "admin":
            return
        self.show_terms, self.terms_view = True, True

    def close_terms(self):
        self.show_terms = False

    def show_login(self):
        self.auth_mode, self.auth_user, self.auth_pass = "login", "", ""
        self.show_auth_password = False
        self._clear_reg_code_challenge()
        self.reg_verification_method = "generated"

    def show_forgot_password(self):
        self.auth_mode = "forgot"
        self.reset_email = self.auth_user.strip() if "@" in self.auth_user else ""
        self.reset_code_input = self.reset_code_hint = ""
        self.reset_new_password = self.reset_confirm_password = ""
        self.reset_code_sent = self.reset_code_verified = False
        self.reset_attempts = 0
        self._reset_code = self._reset_user = ""
        self._reset_expires = 0.0

    def send_password_reset_code(self):
        email = self.reset_email.strip().lower()
        if not valid_email(email):
            return rx.toast.error("Enter a valid email address.")
        user = next((name for name, profile in self.profiles.items()
                     if profile.get("email", "").strip().lower() == email and name in self._users), "")
        self._reset_user = user
        self._reset_code = f"{secrets.randbelow(1000000):06d}" if user else ""
        self._reset_expires = time.time() + 600
        self.reset_attempts = 0
        self.reset_code_input = ""
        self.reset_code_verified = False
        self.reset_code_hint = ""
        if user:
            body = (f"Your Invento password reset code is {self._reset_code}. It expires in 10 minutes.\n\n"
                    "If you did not request this, you can ignore this email.")
            if not send_email(email, "Reset your Invento password", body):
                self.reset_code_sent = False
                return rx.toast.error("Could not send the reset email. Please try again.")
            self.reset_code_hint = self._reset_code if DEMO_EMAIL else ""
        self.reset_code_sent = True
        return rx.toast.success("If an account matches that email, a reset code has been sent.")

    def verify_password_reset_code(self):
        if not self.reset_code_sent:
            return rx.toast.error("Request a reset code first.")
        if time.time() > self._reset_expires:
            return rx.toast.error("That code has expired. Request a new one.")
        if self.reset_attempts >= 5:
            return rx.toast.error("Too many attempts. Request a new code.")
        if not self._reset_user or self.reset_code_input.strip() != self._reset_code:
            self.reset_attempts += 1
            return rx.toast.error("That code is invalid. Check your email and try again.")
        self.reset_code_verified = True
        self.reset_code_input = self.reset_code_hint = ""
        return rx.toast.success("Email confirmed. Choose a new password.")

    @shared_data_event
    def complete_password_reset(self):
        if not self.reset_code_verified or not self._reset_user or time.time() > self._reset_expires:
            self.reset_code_verified = False
            return rx.toast.error("Verify your email with a new reset code first.")
        if len(self.reset_new_password) < 6:
            return rx.toast.error("New password needs at least 6 characters.")
        if self.reset_new_password != self.reset_confirm_password:
            return rx.toast.error("Passwords do not match.")
        self._users[self._reset_user] = shared_store.hash_password(self.reset_new_password)
        self.reset_email = self.reset_code_input = self.reset_code_hint = ""
        self.reset_new_password = self.reset_confirm_password = ""
        self.reset_code_sent = self.reset_code_verified = False
        self._reset_user = self._reset_code = ""
        self._reset_expires = 0.0
        self.auth_mode = "login"
        return [rx.toast.success("Password updated. You can now sign in."), rx.redirect("/login")]

    def show_register(self):
        self.auth_mode, self.auth_user, self.auth_pass = "register", "", ""
        self.reg_step = "form"
        if (self.reg_verification_method == "generated" and self._reg_generated_code
                and time.time() > self._reg_generated_code_expires):
            self._clear_reg_code_challenge()

    def generate_reg_code(self):
        if self.reg_verification_method != "generated":
            return rx.toast.error("Choose the free generated-code option first.")
        if not norm_phone(self.reg_phone):
            return rx.toast.error("Enter a valid Philippine mobile number first.")
        code = generate_signup_code()
        self._reg_generated_code = self.reg_generated_code_display = code
        self.reg_generated_code_input = ""
        self.reg_generated_code_verified = False
        self.reg_generated_code_attempts = 0
        self._reg_generated_code_expires = time.time() + 300
        return rx.toast.success("Your signup code is shown below. It is not sent by SMS.")

    def verify_reg_generated_code(self):
        if self.reg_verification_method != "generated" or not self._reg_generated_code:
            return rx.toast.error("Generate a signup code first.")
        if not norm_phone(self.reg_phone):
            return rx.toast.error("Enter a valid Philippine mobile number first.")
        if time.time() > self._reg_generated_code_expires:
            self._clear_reg_code_challenge()
            return rx.toast.error("The code expired. Generate a new signup code.")
        if self.reg_generated_code_attempts >= 5:
            return rx.toast.error("Too many attempts. Generate a new signup code.")
        if not signup_code_matches(self._reg_generated_code, self.reg_generated_code_input.strip()):
            self.reg_generated_code_attempts += 1
            return rx.toast.error(
                f"Incorrect code. {5 - self.reg_generated_code_attempts} attempts left.")
        self.reg_generated_code_verified = True
        self._reg_generated_code = ""
        self._reg_generated_code_expires = 0.0
        self._reg_generated_code = ""
        self.reg_generated_code_display = self.reg_generated_code_input = ""
        return rx.toast.success("Signup code verified.")

    @rx.var
    def phone_valid(self) -> bool:
        return bool(norm_phone(self.reg_phone))

    @rx.var
    def sms_configured(self) -> bool:
        return bool(SEMAPHORE_KEY)

    @rx.var
    def phone_note(self) -> str:
        d = self.reg_phone
        if not d:
            return "Type your 10-digit mobile number, e.g. 9171234567."
        if self.phone_valid:
            return f"Valid number: +63 {d[:3]} {d[3:6]} {d[6:]}"
        if not d.startswith("9"):
            return "PH mobile numbers start with 9, e.g. 9171234567."
        return f"{len(d)} of 10 digits"

    @rx.var
    def reg_phone_masked(self) -> str:
        p = self.reg_phone_norm
        return f"+63 9XX XXX {p[-4:]}" if len(p) == 13 else self.reg_phone

    @rx.var
    def is_admin(self) -> bool:
        return self.roles.get(self.current_user) == "admin"

    @rx.var
    def is_seller(self) -> bool:
        return self.roles.get(self.current_user) == "seller"

    @rx.var
    def is_customer(self) -> bool:
        return self.roles.get(self.current_user) == "customer"

    @rx.var
    def is_demo_switchable(self) -> bool:
        return self.current_user in ("customer_user", "seller_user")

    @rx.var
    def can_manage(self) -> bool:
        return self.roles.get(self.current_user) in ("admin", "seller")

    @rx.var
    def seller_status(self) -> str:
        if self.roles.get(self.current_user) != "seller":
            return "verified"
        return self.verifs.get(self.current_user, {}).get("status", "unsubmitted")

    @rx.var
    def needs_verify(self) -> bool:
        return self.roles.get(self.current_user) == "seller" and self.seller_status != "verified"

    @rx.var
    def can_post(self) -> bool:
        return self.roles.get(self.current_user) == "seller" and self.seller_status == "verified"

    @rx.var
    def verify_ready(self) -> bool:
        return bool(self.v_id_type and self.v_front and self.v_back and self.v_selfie)

    @rx.var
    def verify_title(self) -> str:
        return {"unsubmitted": "Verify your seller account", "pending": "Verification under review",
                "rejected": "Verification was not approved"}.get(self.seller_status, "")

    @rx.var
    def verify_text(self) -> str:
        s = self.seller_status
        if s == "pending":
            return "Your ID is waiting for admin review. You can post products once it is approved."
        if s == "rejected":
            note = self.verifs.get(self.current_user, {}).get("note") or "Your ID photos could not be verified."
            return f"Reason: {note} Please upload your documents again."
        return "Upload a valid ID and a selfie holding it. You cannot post products until an admin verifies you."

    @rx.var
    def pending_count(self) -> int:
        return len([1 for v in self.verifs.values() if v.get("status") == "pending"])

    @rx.var
    def verify_rows(self) -> list[dict[str, str]]:
        order = {"pending": 0, "rejected": 1, "verified": 2}
        style = {"pending": ("#b45309", "#fef3c7", "#fcd34d"), "rejected": ("#b91c1c", "#fee2e2", "#fca5a5"),
                 "verified": ("#047857", "#d1fae5", "#6ee7b7")}
        rows = []
        for u, v in self.verifs.items():
            st = v.get("status", "")
            if self.roles.get(u) != "seller" or st not in order or not v.get("front"):
                continue
            pr = self.profiles.get(u, {})
            fg, bg, bd = style[st]
            rows.append({"user": u, "name": pr.get("name") or u, "shop": pr.get("shop") or "-",
                         "id_type": v.get("id_type", ""), "front": v.get("front", ""), "back": v.get("back", ""),
                         "selfie": v.get("selfie", ""), "note": v.get("note", ""), "time": v.get("time", ""),
                         "status": st, "label": st.upper(), "fg": fg, "bg": bg, "bd": bd})
        rows.sort(key=lambda r: order[r["status"]])
        return rows

    @rx.var
    def admin_pending_rows(self) -> list[dict[str, str]]:
        return [row for row in self.verify_rows if row["status"] == "pending"]

    @rx.var
    def top_sellers(self) -> list[dict[str, str]]:
        agg = {}
        for o in self.orders:
            if o["status"] == "Cancelled":
                continue
            a = agg.setdefault(o["seller"], {"rev": 0.0, "orders": 0, "units": 0})
            a["rev"] += o["total"]
            a["orders"] += 1
            a["units"] += sum(l["qty"] for l in o["lines"])
        ranked = sorted(agg.items(), key=lambda kv: kv[1]["rev"], reverse=True)[:5]
        return [{"rank": str(i + 1), "user": u, "name": shop_name(self.profiles, self.roles, u),
                 "main": money(a["rev"]), "orders": str(a["orders"]), "units": str(a["units"])}
                for i, (u, a) in enumerate(ranked)]

    @rx.var
    def top_buyers(self) -> list[dict[str, str]]:
        agg = {}
        for o in self.orders:
            if o["status"] == "Cancelled":
                continue
            a = agg.setdefault(o["user"], {"spent": 0.0, "orders": 0, "units": 0})
            a["spent"] += o["total"]
            a["orders"] += 1
            a["units"] += sum(l["qty"] for l in o["lines"])
        ranked = sorted(agg.items(), key=lambda kv: kv[1]["spent"], reverse=True)[:5]
        return [{"rank": str(i + 1), "user": u, "name": (self.profiles.get(u) or {}).get("name") or u,
                 "main": money(a["spent"]), "orders": str(a["orders"]), "units": str(a["units"])}
                for i, (u, a) in enumerate(ranked)]

    @rx.var
    def posted_rows(self) -> list[dict[str, str]]:
        return [{"id": str(p["id"]), "name": p["name"], "seller": "@" + p.get("seller", "seller_user"),
                 "shop": shop_name(self.profiles, self.roles, p.get("seller", "seller_user")),
                 "price": money(p["price"]), "sold": f"{p.get('sold', 0):,}", **tag_for(p["stock"])}
                for p in reversed(self.products)]

    @rx.var
    def admin_posted_rows(self) -> list[dict[str, str]]:
        query = self.admin_search.strip().casefold()
        return [row for row in self.posted_rows
                if not query or query in row["name"].casefold() or query in row["shop"].casefold()
                or query in row["seller"].casefold() or query in row["id"]]

    @rx.var
    def admin_eight_week_sales(self) -> list[dict[str, str]]:
        totals = admin_eight_week_totals(self.orders)
        peak = max(totals, default=0.0)
        return [{"week": f"W{index + 1}", "value": money(total),
                 "height": f"{max(round(total / peak * 100), 2) if peak else 2}%"}
                for index, total in enumerate(totals)]

    @rx.var
    def purchase_rows(self) -> list[dict[str, str]]:
        rows = []
        for o in reversed(self.orders):
            fg, bg = STATUS_STYLE.get(o["status"], ("#475569", "#eef2f7"))
            rows.append({"oid": f"#{o['id']}", "buyer": "@" + o["user"],
                         "buyer_name": (self.profiles.get(o["user"]) or {}).get("name") or o["user"],
                         "shop": shop_name(self.profiles, self.roles, o["seller"]),
                         "items": ", ".join(f"{l['name']} x{l['qty']}" for l in o["lines"]),
                         "total": money(o["total"]), "time": o["time"], "status": o["status"].upper(),
                         "fg": fg, "bg": bg})
        return rows

    @rx.var
    def admin_seller_count(self) -> int:
        return len([1 for r in self.roles.values() if r == "seller"])

    @rx.var
    def admin_buyer_count(self) -> int:
        return len([1 for r in self.roles.values() if r == "customer"])

    @rx.var
    def admin_sales_text(self) -> str:
        return money(sum(o["total"] for o in self.orders if o["status"] != "Cancelled"))

    @rx.var
    def admin_order_count(self) -> int:
        return len(self.orders)

    @rx.var
    def admin_section_title(self) -> str:
        return {
            "overview": "Overview",
            "sellers": "Top sellers",
            "buyers": "Top buyers",
            "verification": "Seller verification",
            "orders": "Purchases",
            "products": "Posted items",
        }.get(self.admin_section, "Admin dashboard")

    @rx.var
    def role_label(self) -> str:
        return f"Role: {self.roles.get(self.current_user, 'customer').capitalize()} ({self.current_user})"

    @rx.var
    def avatar_letter(self) -> str:
        return (self.p_name or self.current_user or "?")[:1].upper()

    @rx.var
    def display_name(self) -> str:
        return self.p_name or self.current_user

    @rx.var
    def profile_completion_percent(self) -> int:
        default = next((row for row in self.address_rows if row.get("is_default") == "1"), None) or {}
        completed = sum(bool(value.strip()) for value in (
            self.p_name, self.p_email, self.p_phone,
            self.p_addr or default.get("formatted", ""),
            self.p_city or default.get("city", ""),
            self.p_zip or default.get("postal_code", ""),
            self.p_photo,
        ))
        return round(completed / 7 * 100)

    @rx.var
    def profile_completion_width(self) -> str:
        return f"{self.profile_completion_percent}%"

    @rx.var
    def seller_verification_percent(self) -> int:
        if self.roles.get(self.current_user) != "seller":
            return 0
        details = dict(self.verifs.get(self.current_user, {}))
        for key, value in (("id_type", self.v_id_type), ("front", self.v_front),
                           ("back", self.v_back), ("selfie", self.v_selfie)):
            if value:
                details[key] = value
        return seller_verification_progress(self.seller_status, details)

    @rx.var
    def seller_verification_width(self) -> str:
        return f"{self.seller_verification_percent}%"

    @rx.var
    def profile_delivery_details(self) -> dict[str, str]:
        default = next((row for row in self.address_rows if row.get("is_default") == "1"), None)
        if default:
            street = " ".join(part for part in (default.get("house", ""), default.get("street", "")) if part)
            barangay = f"Barangay {default['barangay']}" if default.get("barangay") else ""
            city = default.get("city", "")
            area = default.get("province") or default.get("region", "")
            return {
                "recipient": default.get("recipient") or self.display_name,
                "street": ", ".join(part for part in (street, barangay) if part) or "Address details not added yet",
                "city": ", ".join(part for part in (city, area) if part),
                "postal_code": default.get("postal_code") or "Not added yet",
                "label": default.get("label") or "Home",
                "is_default": "1",
            }
        return {
            "recipient": self.display_name,
            "street": self.p_addr or "Address details not added yet",
            "city": self.p_city,
            "postal_code": self.p_zip or "Not added yet",
            "label": "Profile address",
            "is_default": "0",
        }

    @rx.var
    def role_name(self) -> str:
        return {"admin": "Admin", "seller": "Seller", "customer": "Buyer"}.get(
            self.roles.get(self.current_user, "customer"), "Buyer")

    @rx.var
    def total_skus(self) -> int:
        return len([p for p in self.products if p.get("seller", "seller_user") == self.current_user])

    @rx.var
    def low_count(self) -> int:
        return len([p for p in self.products
                    if p.get("seller", "seller_user") == self.current_user and p["stock"] < LOW])

    @rx.var
    def stock_value(self) -> str:
        return money(sum(p["stock"] * p["price"] for p in self.products
                         if p.get("seller", "seller_user") == self.current_user))

    def set_seller_section(self, section: str):
        if section in ("dashboard", "inventory", "storefront"):
            self.seller_section = section

    def set_inventory_search(self, value: str):
        self.inventory_search = value

    def set_inventory_filter(self, value: str):
        if value in ("All", "Low stock", "In stock", "Over-stock"):
            self.inventory_filter = value

    def open_seller_product_form(self):
        if not self.can_post:
            return rx.toast.warning("Verify your seller account before adding products.")
        self.seller_add_open = True

    def close_seller_product_form(self):
        self.seller_add_open = False

    @rx.var
    def inventory_rows(self) -> list[dict[str, str]]:
        query = self.inventory_search.strip().lower()
        mine = [
            p for p in self.products
            if p.get("seller", "seller_user") == self.current_user
            and (not query or query in p["name"].lower())
            and (
                self.inventory_filter == "All"
                or (self.inventory_filter == "Low stock" and p["stock"] < LOW)
                or (self.inventory_filter == "In stock" and LOW <= p["stock"] <= OVER)
                or (self.inventory_filter == "Over-stock" and p["stock"] > OVER)
            )
        ]
        return [{"id": str(p["id"]), "name": p["name"], "price": money(p["price"]), "kind": _kind(p["name"]),
                 "photo": p.get("photo", ""), "shop": shop_name(self.profiles, self.roles, p.get("seller", "seller_user")),
                 "sold": f"{p.get('sold', 0):,} sold",
                 "editing": "1" if p["id"] == self.edit_id else "0", **tag_for(p["stock"])}
                for p in mine]

    @rx.var
    def store_rows(self) -> list[dict[str, str]]:
        q = self.search.strip().lower()
        products = [p for p in self.products
                    if seller_live(self.verifs, self.roles, p.get("seller", "seller_user"))
                    and (not q or q in p["name"].lower())
                    and (not self.hide_low_stock or p["stock"] >= LOW)]
        if self.catalog_sort == "Most sold":
            products.sort(key=lambda p: p.get("sold", 0), reverse=True)
        elif self.catalog_sort == "Price: Low to High":
            products.sort(key=lambda p: p["price"])
        elif self.catalog_sort == "Price: High to Low":
            products.sort(key=lambda p: p["price"], reverse=True)
        else:
            products.sort(key=lambda p: p["id"], reverse=True)
        return [{"id": str(p["id"]), "name": p["name"], "price": money(p["price"]), "kind": _kind(p["name"]),
                 "photo": p.get("photo", ""), "cat": cat_for(p["name"]),
                 "shop": shop_name(self.profiles, self.roles, p.get("seller", "seller_user")),
                 "sold": f"{p.get('sold', 0):,} sold", "is_new": "1" if 118 <= p["id"] <= 127 else "0",
                 **tag_for(p["stock"])}
                for p in products]

    @rx.var
    def featured_product(self) -> dict[str, str]:
        available = [p for p in self.products
                      if seller_live(self.verifs, self.roles, p.get("seller", "seller_user")) and p["stock"] > 0]
        if not available:
            return {"id": "", "name": "", "price": "", "kind": "box", "photo": "", "shop": "",
                     "sold": "", "stock": "", **tag_for(0)}
        p = max(available, key=lambda product: product.get("sold", 0))
        return {"id": str(p["id"]), "name": p["name"], "price": money(p["price"]), "kind": _kind(p["name"]),
                 "photo": p.get("photo", ""), "shop": shop_name(self.profiles, self.roles,
                                                                 p.get("seller", "seller_user")),
                 "sold": f"{p.get('sold', 0):,} sold", "stock": f"{p['stock']} left in stock",
                 **tag_for(p["stock"])}

    @rx.var
    def dashboard_stock_rows(self) -> list[dict[str, str]]:
        available = [p for p in self.products
                      if seller_live(self.verifs, self.roles, p.get("seller", "seller_user")) and p["stock"] > 0]
        available.sort(key=lambda p: p.get("sold", 0), reverse=True)
        top = available[:3]
        max_stock = max((p["stock"] for p in top), default=1)
        return [{"name": p["name"], "left": f"{p['stock']} left",
                  "percent": f"{max(8, round(p['stock'] / max_stock * 100))}%",
                  "bar": "#f6c453" if p["stock"] < LOW else "#54efb2"}
                 for p in top]

    @rx.var
    def dashboard_order_alert(self) -> dict[str, str]:
        role = self.roles.get(self.current_user, "")
        orders = visible_orders_for(self.orders, role, self.current_user)
        if not orders:
            return {"id": "", "items": "", "status": ""}
        order = max(orders, key=lambda item: item["id"])
        items = sum(line["qty"] for line in order["lines"])
        return {"id": str(order["id"]), "items": f"{items} item" + ("" if items == 1 else "s"),
                 "status": order["status"]}

    @rx.var
    def dashboard_low_stock(self) -> dict[str, str]:
        role = self.roles.get(self.current_user, "")
        low_stock = [p for p in self.products if 0 < p["stock"] < LOW
                      and seller_live(self.verifs, self.roles, p.get("seller", "seller_user"))
                      and (role != "seller" or p.get("seller", "seller_user") == self.current_user)]
        if not low_stock:
            return {"name": "", "left": ""}
        product = min(low_stock, key=lambda p: p["stock"])
        return {"name": product["name"], "left": f"{product['stock']} left"}

    @rx.var
    def cart_count(self) -> int:
        return len(self.cart)

    @rx.var
    def cart_flat(self) -> list[dict[str, str]]:
        by_pid = {str(p["id"]): p for p in self.products}
        groups = {}
        for pid, qty in self.cart.items():
            p = by_pid.get(pid)
            if p:
                groups.setdefault(p.get("seller", "seller_user"), []).append((pid, p, qty))
        rows = []
        for seller, items in groups.items():
            rows.append({"t": "shop", "seller": seller, "shop": shop_name(self.profiles, self.roles, seller),
                         "checked": "1" if all(pid in self.cart_selected for pid, _, _ in items) else "0"})
            for pid, p, qty in items:
                rows.append({"t": "item", "pid": pid, "name": p["name"], "kind": _kind(p["name"]),
                             "photo": p.get("photo", ""), "price": money(p["price"]), "qty": str(qty),
                             "line": money(p["price"] * qty), "checked": "1" if pid in self.cart_selected else "0"})
        return rows

    @rx.var
    def sel_count(self) -> int:
        return len([k for k in self.cart_selected if k in self.cart])

    @rx.var
    def sel_total_text(self) -> str:
        by_pid = {str(p["id"]): p for p in self.products}
        return money(sum(self.cart[k] * by_pid[k]["price"] for k in self.cart_selected if k in self.cart and k in by_pid))

    @rx.var
    def all_checked(self) -> str:
        return "1" if self.cart and all(k in self.cart_selected for k in self.cart) else "0"

    @rx.var
    def checkout_rows(self) -> list[dict[str, str]]:
        groups, merch, ship_total, disc, total = compute_checkout(self.products, self.cart, self.cart_selected, self.voucher_applied)
        rows = []
        for seller, g in groups.items():
            rows.append({"t": "shop", "shop": shop_name(self.profiles, self.roles, seller)})
            for l in g["lines"]:
                rows.append({"t": "item", "name": l["name"], "kind": _kind(l["name"]), "photo": l["photo"],
                             "price": money(l["price"]), "qty": str(l["qty"]), "line": money(l["qty"] * l["price"])})
            rows.append({"t": "foot", "count": str(sum(l["qty"] for l in g["lines"])),
                         "ship": "Free" if g["ship"] == 0 else money(g["ship"]), "total": money(g["items"] + g["ship"])})
        return rows

    @rx.var
    def merch_text(self) -> str:
        return money(compute_checkout(self.products, self.cart, self.cart_selected, self.voucher_applied)[1])

    @rx.var
    def ship_text(self) -> str:
        return money(compute_checkout(self.products, self.cart, self.cart_selected, self.voucher_applied)[2])

    @rx.var
    def disc_text(self) -> str:
        return "-" + money(compute_checkout(self.products, self.cart, self.cart_selected, self.voucher_applied)[3])

    @rx.var
    def total_text(self) -> str:
        return money(compute_checkout(self.products, self.cart, self.cart_selected, self.voucher_applied)[4])

    @rx.var
    def checkout_has_items(self) -> bool:
        return bool(compute_checkout(self.products, self.cart, self.cart_selected, self.voucher_applied)[0])

    @rx.var
    def has_discount(self) -> bool:
        return compute_checkout(self.products, self.cart, self.cart_selected, self.voucher_applied)[3] > 0

    @rx.var
    def addr_ok(self) -> bool:
        saved = next((a for a in self.address_rows if a.get("is_default") == "1"), None)
        if saved:
            return bool(saved.get("recipient") and saved.get("phone") and saved.get("formatted"))
        return bool(self.p_name.strip() and self.p_phone.strip() and self.p_addr.strip())

    @rx.var
    def addr_line(self) -> str:
        saved = next((a for a in self.address_rows if a.get("is_default") == "1"), None)
        if saved:
            return saved.get("formatted", "")
        return f"{self.p_addr.strip()}, {self.p_city.strip()} {self.p_zip.strip()}".strip(", ")

    @rx.var
    def shipping_name(self) -> str:
        saved = next((a for a in self.address_rows if a.get("is_default") == "1"), None)
        return saved.get("recipient", "") if saved else self.p_name

    @rx.var
    def shipping_phone(self) -> str:
        saved = next((a for a in self.address_rows if a.get("is_default") == "1"), None)
        return saved.get("phone", "") if saved else self.p_phone

    @rx.var
    def detail(self) -> dict[str, str]:
        pid = self.router.page.params.get("pid", "")
        for p in self.products:
            if str(p["id"]) == pid and seller_live(self.verifs, self.roles, p.get("seller", "seller_user")):
                cat = cat_for(p["name"])
                return {"found": "1", "id": pid, "name": p["name"], "price": money(p["price"]), "kind": _kind(p["name"]),
                        "photo": p.get("photo", ""), "cat": cat, "desc": DESCS.get(cat, "A quality tech product from a trusted seller."),
                        "shop": shop_name(self.profiles, self.roles, p.get("seller", "seller_user")),
                        "sold": f"{p.get('sold', 0):,}", "stock": str(p["stock"]),
                        "own": "1" if p.get("seller", "seller_user") == self.current_user else "0", **tag_for(p["stock"])}
        return {"found": "0", "id": "", "name": "", "price": "", "kind": "", "photo": "", "cat": "", "desc": "", "shop": "",
                "sold": "", "stock": "", "own": "0", "tag": "", "fg": "", "bg": "", "bd": ""}

    @rx.var
    def order_tabs(self) -> list[dict[str, str]]:
        vis = visible_orders_for(self.orders, self.roles.get(self.current_user), self.current_user)
        out = []
        for t in ORDER_TABS:
            n = len([o for o in vis if o["status"] == t]) if t in ("To Pay", "To Ship", "To Receive") else 0
            out.append({"name": t, "count": str(n) if n else ""})
        return out

    @rx.var
    def order_rows(self) -> list[dict[str, str]]:
        role = self.roles.get(self.current_user); me = self.current_user
        by_pid = {str(p["id"]): p for p in self.products}
        rows = []
        for o in reversed(visible_orders_for(self.orders, role, me)):
            st = o["status"]
            if self.order_tab != "All" and st != self.order_tab:
                continue
            fg, bg = STATUS_STYLE.get(st, ("#475569", "#eef2f7"))
            buyer, seller = o["user"] == me, o["seller"] == me
            rows.append({"t": "head", "oid": f"#{o['id']}", "shop": shop_name(self.profiles, self.roles, o["seller"]),
                         "buyer": o["user"], "status": st.upper(), "fg": fg, "bg": bg})
            for l in o["lines"]:
                p = by_pid.get(str(l["pid"]), {})
                rows.append({"t": "item", "name": l["name"], "kind": _kind(l["name"]), "photo": p.get("photo", ""),
                             "qty": f"x{l['qty']}", "price": money(l["price"]), "line": money(l["qty"] * l["price"])})
            rows.append({"t": "foot", "id": str(o["id"]), "total": money(o["total"]), "method": o["method"],
                         "time": o["time"], "note": STATUS_NOTE.get(st, ""), "addr": o["addr"],
                         "ship": "Free" if o["ship"] == 0 else money(o["ship"]),
                         "pay": "1" if buyer and st == "To Pay" else "0",
                         "cancel": "1" if buyer and st in ("To Pay", "To Ship") else "0",
                         "ship_it": "1" if seller and st == "To Ship" else "0",
                         "receive": "1" if buyer and st == "To Receive" else "0",
                         "again": "1" if buyer and st in ("Completed", "Cancelled") else "0"})
        return rows

    @rx.var
    def has_orders(self) -> bool:
        return len(self.order_rows) > 0

    @rx.var
    def order_count(self) -> int:
        vis = visible_orders_for(self.orders, self.roles.get(self.current_user), self.current_user)
        return len([o for o in vis if o["status"] in ("To Pay", "To Ship", "To Receive")])

    def _load_profile(self):
        p = self.profiles.get(self.current_user, {})
        self.p_name, self.p_email, self.p_phone = p.get("name", ""), p.get("email", ""), p.get("phone", "")
        self.p_addr, self.p_city, self.p_zip = p.get("addr", ""), p.get("city", ""), p.get("zip", "")
        self.p_photo = p.get("photo", "")
        self.p_shop = p.get("shop", "")
        self.pw_cur = self.pw_new = self.pw_conf = ""
        self._load_addresses()

    def _load_addresses(self):
        if self.roles.get(self.current_user) not in ("customer", "seller"):
            self.address_rows = []
            return
        self.address_rows = address_store.list_for_user(self.current_user)

    def open_new_address(self):
        if self.roles.get(self.current_user) not in ("customer", "seller"):
            return rx.toast.error("Addresses are available to buyer and seller accounts.")
        self.address_edit_id = 0
        self.address_recipient, self.address_phone = self.p_name, self.p_phone
        self.address_region = self.address_province = self.address_city = self.address_barangay = ""
        self.address_postal_code = ""
        self.address_street = self.address_house = self.address_unit = self.address_landmark = ""
        self.address_latitude = self.address_longitude = ""
        self.address_label = "Home"
        self.address_default = not any(a.get("is_default") == "1" for a in self.address_rows)
        self.address_geo_status = ""
        self.address_form_open = True

    def cancel_address(self):
        self.address_form_open = False
        self.address_edit_id = 0

    def edit_address(self, address_id: str):
        try:
            row = address_store.get_for_user(self.current_user, int(address_id))
        except (TypeError, ValueError):
            row = None
        if not row:
            return rx.toast.error("That address could not be found in your account.")
        self.address_edit_id = int(address_id)
        self.address_recipient, self.address_phone = row["recipient"], row["phone"]
        self.address_region, self.address_province = row["region"], row["province"]
        self.address_city, self.address_barangay = row["city"], row["barangay"]
        self.address_postal_code = row.get("postal_code", "")
        self.address_street, self.address_house = row["street"], row["house"]
        self.address_unit, self.address_landmark = row["unit"], row["landmark"]
        self.address_latitude, self.address_longitude = row["latitude"], row["longitude"]
        self.address_label, self.address_default = row["label"], row["is_default"] == "1"
        self.address_geo_status = "Adjust the map pin or update any address details before saving."
        self.address_form_open = True

    async def apply_address_map_pin(self, result: str):
        try:
            pin = json.loads(result or "{}")
            lat, lon = float(pin["latitude"]), float(pin["longitude"])
            if not (-90 <= lat <= 90 and -180 <= lon <= 180):
                raise ValueError
        except (TypeError, ValueError, KeyError, json.JSONDecodeError):
            return
        self.address_latitude, self.address_longitude = f"{lat:.7f}", f"{lon:.7f}"
        try:
            found = await asyncio.to_thread(reverse_geocode_ph, lat, lon)
        except Exception:
            self.address_geo_status = "Pin saved. Map address lookup is unavailable; complete these fields manually."
            return rx.toast.warning("Pin selected. Complete any missing administrative address fields manually.")
        self.address_region = found.get("region", "") or self.address_region
        self.address_province = found.get("province", "") or self.address_province
        self.address_city = found.get("city", "") or self.address_city
        self.address_barangay = found.get("barangay", "") or self.address_barangay
        self.address_postal_code = found.get("postal_code", "") or self.address_postal_code
        missing = [name for name in ("region", "city", "barangay") if not getattr(self, f"address_{name}").strip()]
        if missing:
            self.address_geo_status = "Some areas were not found. Fill in the missing fields manually."
            return rx.toast.warning("Location pinned. Fill in any administrative fields the map could not identify.")
        self.address_geo_status = "Location details added. Review them and enter your street and house number manually."
        return rx.toast.success("Map location selected. Confirm the address details below.")

    def save_address(self):
        if self.roles.get(self.current_user) not in ("customer", "seller"):
            return rx.toast.error("Addresses are available to buyer and seller accounts.")
        recipient = self.address_recipient.strip()
        phone = norm_phone(self.address_phone) or self.address_phone.strip()
        region, province = self.address_region.strip(), self.address_province.strip()
        city, barangay = self.address_city.strip(), self.address_barangay.strip()
        street, house = self.address_street.strip(), self.address_house.strip()
        if len(recipient) < 2:
            return rx.toast.error("Enter the recipient's full name.")
        if len("".join(c for c in phone if c.isdigit())) < 7:
            return rx.toast.error("Enter a valid contact number.")
        if not region or not city or not barangay:
            return rx.toast.error("Enter the region, city or municipality, and barangay. Province can be left blank where it does not apply.")
        if not street or not house:
            return rx.toast.error("Enter the street name and house or building number manually.")
        values = {"recipient": recipient, "phone": phone, "region": region, "province": province,
                  "city": city, "barangay": barangay, "postal_code": self.address_postal_code.strip(),
                  "street": street, "house": house,
                  "unit": self.address_unit, "landmark": self.address_landmark,
                  "latitude": self.address_latitude, "longitude": self.address_longitude,
                  "label": self.address_label}
        try:
            address_store.save_for_user(self.current_user, self.roles[self.current_user], values,
                                        self.address_edit_id, self.address_default)
        except (ValueError, OSError) as e:
            return rx.toast.error(str(e) or "Could not save this address.")
        self._load_addresses()
        self.address_form_open = False
        self.address_edit_id = 0
        return rx.toast.success("Address saved to your account.")

    def make_default_address(self, address_id: str):
        try:
            changed = address_store.set_default_for_user(self.current_user, int(address_id))
        except (TypeError, ValueError):
            changed = False
        if not changed:
            return rx.toast.error("That address could not be found in your account.")
        self._load_addresses()
        return rx.toast.success("Default address updated.")

    def delete_address(self, address_id: str):
        try:
            deleted = address_store.delete_for_user(self.current_user, int(address_id))
        except (TypeError, ValueError):
            deleted = False
        if not deleted:
            return rx.toast.error("That address could not be found in your account.")
        self._load_addresses()
        return rx.toast.success("Address removed.")

    def load_profile(self):
        self._load_profile()

    def guard_admin(self):
        if self.roles.get(self.current_user) == "admin":
            return rx.redirect("/")

    @shared_data_event
    def save_profile(self):
        email = self.p_email.strip().lower()
        if email and not valid_email(email):
            return rx.toast.error("Enter a valid email address.")
        if email and any(
            user != self.current_user and profile.get("email", "").strip().lower() == email
            for user, profile in self.profiles.items()
        ):
            return rx.toast.error("That email address is already linked to another account.")
        self.profiles[self.current_user] = {"name": self.p_name.strip(), "email": email,
                                            "phone": self.p_phone.strip(), "addr": self.p_addr.strip(),
                                            "city": self.p_city.strip(), "zip": self.p_zip.strip(),
                                            "photo": self.p_photo, "shop": self.p_shop.strip()}
        return rx.toast.success("Profile and address saved.")

    @shared_data_event
    def _save_photo(self):
        p = dict(self.profiles.get(self.current_user, {}))
        p["photo"] = self.p_photo
        self.profiles[self.current_user] = p

    async def handle_upload(self, files: list[rx.UploadFile]):
        safe = "".join(c for c in self.current_user if c.isalnum() or c in "_-") or "user"
        name, err = await save_upload(files, f"avatar_{safe}", 3_000_000)
        if err:
            return rx.toast.error(err)
        self.p_photo = name
        self._save_photo()
        return [rx.clear_selected_files("avatar"), rx.toast.success("Profile photo updated.")]

    def remove_photo(self):
        self.p_photo = ""
        self._save_photo()

    @shared_data_event
    def change_password(self):
        if not shared_store.verify_password(self._users.get(self.current_user, ""), self.pw_cur):
            return rx.toast.error("Current password is incorrect.")
        if len(self.pw_new) < 4:
            return rx.toast.error("New password needs at least 4 characters.")
        if self.pw_new != self.pw_conf:
            return rx.toast.error("New passwords do not match.")
        self._users[self.current_user] = shared_store.hash_password(self.pw_new)
        self.pw_cur = self.pw_new = self.pw_conf = ""
        return rx.toast.success("Password changed.")

    def _clear_register(self):
        self.reg_first = self.reg_middle = self.reg_last = self.reg_phone = self.reg_user = ""
        self.reg_pass = self.reg_pass2 = self.reg_phone_norm = self.otp_input = ""
        self.reg_step, self.otp_attempts, self._otp_code = "form", 0, ""
        self._otp_expires = 0.0
        self.otp_sent = self.phone_verified = False
        self.reg_verification_method = "generated"
        self._clear_reg_code_challenge()
        self.reg_type, self.reg_shop = "customer", ""

    def send_otp(self):
        phone = norm_phone(self.reg_phone)
        if not phone:
            return rx.toast.error("Enter all 10 digits of your mobile number, starting with 9 (e.g. 9171234567).")
        if not SEMAPHORE_KEY:
            self.otp_sent = False
            return rx.toast.error("SMS verification is not configured. Ask the administrator to configure Semaphore.")
        self.reg_phone_norm = phone
        rate_error = _reserve_sms_send(phone)
        if rate_error:
            return rx.toast.error(rate_error)
        code = f"{secrets.randbelow(1000000):06d}"
        self._otp_code, self._otp_expires = code, time.time() + 300
        self.otp_attempts, self.otp_input, self.phone_verified = 0, "", False
        sent, error = send_sms(phone, code)
        if not sent:
            self.otp_sent = False
            self._otp_code, self._otp_expires = "", 0.0
            return rx.toast.error(error)
        self.otp_sent = True
        return rx.toast.success("Verification code sent.")

    def verify_otp(self):
        if not self.otp_sent or not self._otp_code:
            return rx.toast.error("Request a new SMS code first.")
        if time.time() > self._otp_expires:
            return rx.toast.error("The code expired. Press Resend OTP.")
        if self.otp_attempts >= 5:
            return rx.toast.error("Too many attempts. Press Resend OTP.")
        if self.otp_input.strip() != self._otp_code:
            self.otp_attempts += 1
            return rx.toast.error(f"Wrong code. {5 - self.otp_attempts} attempts left.")
        self.phone_verified, self.otp_sent, self.otp_input = True, False, ""
        return rx.toast.success("Mobile number verified.")

    def _clear_verify_form(self):
        self.v_id_type = self.v_front = self.v_back = self.v_selfie = ""

    def _prompt_verify(self):
        self._clear_verify_form()
        status = self.verifs.get(self.current_user, {}).get("status", "unsubmitted")
        self.verify_open = self.roles.get(self.current_user) == "seller" and status in ("unsubmitted", "rejected")

    @shared_data_event
    def start_register(self):
        u = self.reg_user.strip()
        first, middle, last = self.reg_first.strip(), self.reg_middle.strip(), self.reg_last.strip()
        if len(first) < 2:
            return rx.toast.error("Please enter your first name.")
        if len(last) < 2:
            return rx.toast.error("Please enter your last name.")
        name = " ".join(x for x in (first, middle, last) if x)
        if self.reg_type == "seller" and len(self.reg_shop.strip()) < 2:
            return rx.toast.error("Please enter your shop name.")
        if self.reg_verification_method == "generated":
            if not self.reg_generated_code_verified:
                return rx.toast.error("Generate and verify your signup code first.")
            phone = norm_phone(self.reg_phone)
            if not phone:
                return rx.toast.error("Enter a valid Philippine mobile number.")
        elif self.reg_verification_method == "sms":
            phone = norm_phone(self.reg_phone)
            if not (self.phone_verified and phone == self.reg_phone_norm):
                return rx.toast.error("Please verify your mobile number with the SMS code first.")
        else:
            return rx.toast.error("Choose an account verification method.")
        if len(u) < 3:
            return rx.toast.error("Username needs at least 3 characters.")
        if u in self._users:
            return rx.toast.error("That username is taken.")
        if len(self.reg_pass) < 6:
            return rx.toast.error("Password needs at least 6 characters.")
        if self.reg_pass != self.reg_pass2:
            return rx.toast.error("Passwords do not match.")
        is_seller = self.reg_type == "seller"
        self._users[u], self.roles[u] = shared_store.hash_password(self.reg_pass), (
            "seller" if is_seller else "customer")
        self.profiles[u] = {"name": name, "email": "", "phone": phone,
                            "addr": "", "city": "", "zip": "", "photo": "",
                            "shop": self.reg_shop.strip() if is_seller else ""}
        if is_seller:
            self.verifs[u] = {"status": "unsubmitted", "id_type": "", "front": "", "back": "", "selfie": "",
                              "note": "", "time": ""}
        self.current_user, self.logged_in = u, True
        self.show_terms, self.terms_view = True, False
        self.cart = {}
        self._clear_register()
        self._load_profile()
        self._prompt_verify()
        return [rx.toast.success("Account created. Welcome to Invento!"), rx.redirect("/")]

    @shared_data_event
    def do_auth(self):
        u, p = self.auth_user.strip(), self.auth_pass
        if "@" in u:
            u = next((name for name, profile in self.profiles.items()
                      if profile.get("email", "").strip().lower() == u.lower()), u)
        if self.auth_mode == "login":
            if not u or not shared_store.verify_password(self._users.get(u, ""), p):
                return rx.toast.error("Invalid username or password.")
        else:
            if len(u) < 3 or len(p) < 4:
                return rx.toast.error("Username needs 3+ characters and password 4+.")
            if u in self._users:
                return rx.toast.error("That username is taken.")
            self._users[u], self.roles[u] = shared_store.hash_password(p), "customer"
        self.current_user, self.logged_in = u, True
        self.show_terms = self.roles.get(u) != "admin" and not self._terms_accepted.get(u, False)
        self.terms_view = False
        self.auth_user = self.auth_pass = ""
        self.cart = copy.deepcopy(self._shared_carts.get(u, {}))
        self._load_profile()
        self._prompt_verify()
        return rx.redirect("/")

    def logout(self):
        self.logged_in, self.current_user, self.cart, self.edit_id = False, "", {}, 0
        self.show_terms = False
        self.verify_open = False
        self.seller_add_open = False
        self.seller_section = "inventory"
        self.inventory_search = ""
        self.inventory_filter = "All"
        self._clear_verify_form()
        self.auth_mode = "login"
        return rx.redirect("/")

    def switch_demo_role(self, role: str):
        if self.current_user not in ("customer_user", "seller_user"):
            return rx.toast.error("Role switching is available only for demo Buyer and Seller accounts.")
        if role not in ("customer", "seller"):
            return rx.toast.error("Choose either the Buyer or Seller demo role.")
        self.current_user = "customer_user" if role == "customer" else "seller_user"
        self.cart = copy.deepcopy(self._shared_carts.get(self.current_user, {}))
        self.edit_id, self.cart_selected = 0, []
        self.show_terms = False
        self._load_profile()
        self._prompt_verify()
        return rx.redirect("/")

    async def _kyc_upload(self, files, kind: str):
        if self.roles.get(self.current_user) != "seller":
            return "", "Only sellers need to verify."
        if self.verifs.get(self.current_user, {}).get("status") in ("verified", "pending"):
            return "", "Your verification is already submitted."
        safe = "".join(c for c in self.current_user if c.isalnum() or c in "_-") or "seller"
        return await save_upload(files, f"kyc_{safe}_{kind}", 5_000_000)

    async def upload_v_front(self, files: list[rx.UploadFile]):
        name, err = await self._kyc_upload(files, "front")
        if err:
            return rx.toast.error(err)
        self.v_front = name
        return [rx.clear_selected_files("vfront"), rx.toast.success("Front of ID uploaded.")]

    async def upload_v_back(self, files: list[rx.UploadFile]):
        name, err = await self._kyc_upload(files, "back")
        if err:
            return rx.toast.error(err)
        self.v_back = name
        return [rx.clear_selected_files("vback"), rx.toast.success("Back of ID uploaded.")]

    async def upload_v_selfie(self, files: list[rx.UploadFile]):
        name, err = await self._kyc_upload(files, "selfie")
        if err:
            return rx.toast.error(err)
        self.v_selfie = name
        return [rx.clear_selected_files("vselfie"), rx.toast.success("Selfie uploaded.")]

    @shared_data_event
    def submit_verify(self):
        if self.roles.get(self.current_user) != "seller":
            return rx.toast.error("Only sellers need to verify.")
        if self.verifs.get(self.current_user, {}).get("status") == "verified":
            return rx.toast.info("Your seller account is already verified.")
        if not self.verify_ready:
            return rx.toast.error("Choose an ID type and upload the front, back and selfie first.")
        self.verifs[self.current_user] = {"status": "pending", "id_type": self.v_id_type, "front": self.v_front,
                                          "back": self.v_back, "selfie": self.v_selfie, "note": "",
                                          "time": datetime.now().strftime("%Y-%m-%d %H:%M")}
        self._clear_verify_form()
        self.verify_open = False
        return rx.toast.success("Submitted! An admin will review your ID.")

    @shared_data_event
    def approve_seller(self, user: str):
        if self.roles.get(self.current_user) != "admin":
            return rx.toast.error("Only admins can verify sellers.")
        v = dict(self.verifs.get(user, {}))
        if not v:
            return rx.toast.error("Seller not found.")
        v["status"], v["note"] = "verified", ""
        self.verifs[user] = v
        return rx.toast.success(f"{user} is now a verified seller.")

    @shared_data_event
    def reject_seller(self, user: str):
        if self.roles.get(self.current_user) != "admin":
            return rx.toast.error("Only admins can verify sellers.")
        v = dict(self.verifs.get(user, {}))
        if not v:
            return rx.toast.error("Seller not found.")
        v["status"] = "rejected"
        v["note"] = self.reject_reason.strip() or "Your ID photos could not be verified."
        self.verifs[user] = v
        self.reject_reason = ""
        return rx.toast.info(f"{user} was rejected and can upload again.")

    def _can_edit(self, p: dict) -> bool:
        return self.roles.get(self.current_user) == "seller" and p.get("seller", "seller_user") == self.current_user

    @shared_data_event
    def add_item(self):
        if self.roles.get(self.current_user) != "seller":
            return rx.toast.error("Only sellers can add products.")
        if not self.can_post:
            return rx.toast.error("Your seller account must be verified by an admin before you can post products.")
        try:
            stock, price = int(self.new_stock), float(self.new_price)
            assert self.new_name.strip() and stock >= 0 and math.isfinite(price) and price >= 0
        except Exception:
            return rx.toast.error("Enter a name, a whole-number stock and a price.")
        self.products.append({"id": self.next_id, "name": self.new_name.strip(), "stock": stock, "price": price,
                              "photo": self.new_photo, "seller": self.current_user, "sold": 0})
        self.next_id += 1
        self.new_name = self.new_stock = self.new_price = self.new_photo = ""
        self.seller_add_open = False
        return rx.toast.success("Product added to your shop.")

    async def upload_new_photo(self, files: list[rx.UploadFile]):
        if self.roles.get(self.current_user) != "seller":
            return rx.toast.error("Only sellers can add products.")
        name, err = await save_upload(files, "product", 4_000_000)
        if err:
            return rx.toast.error(err)
        self.new_photo = name
        return [rx.clear_selected_files("pphoto"), rx.toast.success("Photo attached to the new item.")]

    async def upload_edit_photo(self, files: list[rx.UploadFile]):
        if self.roles.get(self.current_user) != "seller":
            return rx.toast.error("Only sellers can edit products.")
        name, err = await save_upload(files, "product", 4_000_000)
        if err:
            return rx.toast.error(err)
        self.edit_photo = name
        return [rx.clear_selected_files("ephoto"), rx.toast.success("Photo ready - press Save.")]

    def start_edit(self, pid: str):
        for p in self.products:
            if p["id"] == int(pid) and self._can_edit(p):
                self.edit_id, self.edit_name = p["id"], p["name"]
                self.edit_stock, self.edit_price = str(p["stock"]), str(p["price"])
                self.edit_photo = p.get("photo", "")

    def cancel_edit(self):
        self.edit_id = 0

    @shared_data_event
    def save_edit(self):
        try:
            stock, price = int(self.edit_stock), float(self.edit_price)
            assert self.edit_name.strip() and stock >= 0 and math.isfinite(price) and price >= 0
        except Exception:
            return rx.toast.error("Invalid name, stock or price.")
        for p in self.products:
            if p["id"] == self.edit_id and self._can_edit(p):
                p["name"], p["stock"], p["price"] = self.edit_name.strip(), stock, price
                p["photo"] = self.edit_photo
        self.products = list(self.products)
        self.edit_id = 0
        return rx.toast.success("Product updated.")

    @shared_data_event
    def delete_item(self, pid: str):
        self.products = [p for p in self.products if not (p["id"] == int(pid) and self._can_edit(p))]
        if not any(str(p["id"]) == pid for p in self.products):
            self.cart.pop(pid, None)

    def _add(self, pid: str, qty: int):
        if self.roles.get(self.current_user) == "admin":
            return rx.toast.info("Admins can only monitor sellers and buyers.")
        for p in self.products:
            if str(p["id"]) == pid:
                if not seller_live(self.verifs, self.roles, p.get("seller", "seller_user")):
                    return rx.toast.warning("This product is not available right now.")
                if p.get("seller", "seller_user") == self.current_user:
                    return rx.toast.info("This is your own product, so you can't buy it.")
                if p["stock"] <= 0:
                    return rx.toast.warning("Sorry, this item is out of stock.")
                if self.cart.get(pid, 0) + qty > p["stock"]:
                    return rx.toast.warning(f"Only {p['stock']} in stock.")
                self.cart[pid] = self.cart.get(pid, 0) + qty
                return rx.toast.success("Item added to your cart.")

    @shared_data_event
    def add_to_cart(self, pid: str):
        return self._add(pid, 1)

    @shared_data_event
    def cart_inc(self, pid: str):
        for p in self.products:
            if str(p["id"]) == pid:
                if self.cart.get(pid, 0) >= p["stock"]:
                    return rx.toast.warning(f"Only {p['stock']} in stock.")
                self.cart[pid] = self.cart.get(pid, 0) + 1

    @shared_data_event
    def cart_dec(self, pid: str):
        if self.cart.get(pid, 0) > 1:
            self.cart[pid] -= 1

    @shared_data_event
    def cart_remove(self, pid: str):
        self.cart.pop(pid, None)
        self.cart_selected = [k for k in self.cart_selected if k != pid]

    def toggle_item(self, pid: str):
        if pid in self.cart_selected:
            self.cart_selected = [k for k in self.cart_selected if k != pid]
        elif pid in self.cart:
            self.cart_selected = self.cart_selected + [pid]

    def toggle_shop(self, seller: str):
        by_pid = {str(p["id"]): p for p in self.products}
        ids = [k for k in self.cart if k in by_pid and by_pid[k].get("seller", "seller_user") == seller]
        if all(k in self.cart_selected for k in ids):
            self.cart_selected = [k for k in self.cart_selected if k not in ids]
        else:
            self.cart_selected = self.cart_selected + [k for k in ids if k not in self.cart_selected]

    def toggle_all(self):
        if self.cart and all(k in self.cart_selected for k in self.cart):
            self.cart_selected = []
        else:
            self.cart_selected = list(self.cart.keys())

    @shared_data_event
    def delete_selected(self):
        if not self.sel_count:
            return rx.toast.info("Select the items you want to delete.")
        for k in list(self.cart_selected):
            self.cart.pop(k, None)
        self.cart_selected = []

    def go_checkout(self):
        if not self.sel_count:
            return rx.toast.warning("Please select at least one product to check out.")
        self.voucher_code = self.voucher_applied = ""
        return rx.redirect("/checkout")

    def reset_detail(self):
        self.detail_qty = 1

    def detail_inc(self):
        mx = int(self.detail.get("stock", "1") or 1)
        self.detail_qty = min(self.detail_qty + 1, max(mx, 1))

    def detail_dec(self):
        self.detail_qty = max(self.detail_qty - 1, 1)

    @shared_data_event
    def add_detail_to_cart(self, pid: str):
        return self._add(pid, self.detail_qty)

    @shared_data_event
    def buy_now(self, pid: str):
        res = self._add(pid, self.detail_qty)
        if pid in self.cart:
            self.cart_selected = [pid]
            self.voucher_code = self.voucher_applied = ""
            return rx.redirect("/checkout")
        return res

    def apply_voucher(self):
        code = self.voucher_code.strip().upper()
        merch = compute_checkout(self.products, self.cart, self.cart_selected, "")[1]
        if code == "WELCOME100":
            if merch < 1000:
                return rx.toast.warning("WELCOME100 needs a minimum spend of \u20b11,000.")
        elif code != "FREESHIP":
            return rx.toast.error("Invalid voucher code.")
        self.voucher_applied = code
        return rx.toast.success(f"Voucher {code} applied.")

    def remove_voucher(self):
        self.voucher_applied = self.voucher_code = ""

    @shared_data_event
    def place_order(self):
        if self.roles.get(self.current_user) == "admin":
            return rx.toast.info("Admins can only monitor sellers and buyers.")
        groups, merch, ship_total, disc, total = compute_checkout(self.products, self.cart, self.cart_selected, self.voucher_applied)
        if not groups:
            return rx.toast.warning("Select items in your cart first.")
        if not (self.p_name.strip() and self.p_phone.strip() and self.p_addr.strip()):
            return rx.toast.error("Please add your name, phone and delivery address in your Profile first.")
        by_pid = {p["id"]: p for p in self.products}
        for g in groups.values():
            for l in g["lines"]:
                if l["qty"] > by_pid[l["pid"]]["stock"]:
                    return rx.toast.error(f"Not enough stock for {l['name']}.")
        addr = f"{self.shipping_name.strip()} | {self.shipping_phone.strip()} | {self.addr_line}"
        status = "To Ship" if self.pay_method == "Cash on Delivery" else "To Pay"
        free_ship = self.voucher_applied == "FREESHIP"
        oid = max([o["id"] for o in self.orders], default=1000) + 1
        now = datetime.now().strftime("%Y-%m-%d %H:%M")
        for seller, g in groups.items():
            ship = 0.0 if free_ship else g["ship"]
            d = round(disc * g["items"] / merch, 2) if (merch and self.voucher_applied == "WELCOME100") else 0.0
            self.orders.append({"id": oid, "user": self.current_user, "seller": seller, "status": status,
                                "method": self.pay_method, "time": now, "ship": ship, "disc": d,
                                "total": round(g["items"] + ship - d, 2), "addr": addr,
                                "lines": [{"pid": l["pid"], "name": l["name"], "qty": l["qty"], "price": l["price"]}
                                          for l in g["lines"]]})
            oid += 1
            for l in g["lines"]:
                by_pid[l["pid"]]["stock"] -= l["qty"]
                self.cart.pop(str(l["pid"]), None)
        self.cart_selected = []
        self.voucher_code = self.voucher_applied = ""
        self.products = list(self.products)
        self.orders = list(self.orders)
        self.order_tab = status
        msg = "Order placed! Please complete your payment." if status == "To Pay" else "Order placed! The seller will prepare your parcel."
        return [rx.redirect("/orders"), rx.toast.success(msg)]

    def _find_order(self, oid: str):
        for o in self.orders:
            if str(o["id"]) == oid:
                return o
        return None

    @shared_data_event
    def pay_order(self, oid: str):
        o = self._find_order(oid)
        if o and o["user"] == self.current_user and o["status"] == "To Pay":
            o["status"] = "To Ship"
            self.orders = list(self.orders)
            return rx.toast.success(f"Payment received via {o['method']}.")

    @shared_data_event
    def cancel_order(self, oid: str):
        o = self._find_order(oid)
        if o and o["user"] == self.current_user and o["status"] in ("To Pay", "To Ship"):
            for l in o["lines"]:
                for p in self.products:
                    if p["id"] == l["pid"]:
                        p["stock"] += l["qty"]
            o["status"] = "Cancelled"
            self.products, self.orders = list(self.products), list(self.orders)
            return rx.toast.info("Order cancelled.")

    @shared_data_event
    def ship_order(self, oid: str):
        o = self._find_order(oid)
        if o and o["seller"] == self.current_user and o["status"] == "To Ship":
            o["status"] = "To Receive"
            self.orders = list(self.orders)
            return rx.toast.success("Order is now on its way to the buyer.")

    @shared_data_event
    def receive_order(self, oid: str):
        o = self._find_order(oid)
        if o and o["user"] == self.current_user and o["status"] == "To Receive":
            o["status"] = "Completed"
            for l in o["lines"]:
                for p in self.products:
                    if p["id"] == l["pid"]:
                        p["sold"] = p.get("sold", 0) + l["qty"]
            self.products, self.orders = list(self.products), list(self.orders)
            return rx.toast.success("Order completed. Thank you!")

    @shared_data_event
    def buy_again(self, oid: str):
        o = self._find_order(oid)
        if not o:
            return
        added = []
        for l in o["lines"]:
            for p in self.products:
                if (p["id"] == l["pid"] and p.get("seller", "seller_user") != self.current_user and p["stock"] > 0
                        and seller_live(self.verifs, self.roles, p.get("seller", "seller_user"))):
                    k = str(p["id"])
                    self.cart[k] = min(self.cart.get(k, 0) + l["qty"], p["stock"])
                    added.append(k)
        if not added:
            return rx.toast.warning("Those items are no longer available.")
        self.cart_selected = added
        return rx.redirect("/cart")


def card(*children, **props) -> rx.Component:
    base = dict(class_name="glass-surface", background=CARD, border=f"1px solid {BORDER}", border_radius="16px", padding="20px",
                width="100%", box_shadow="0 16px 38px rgba(16,45,89,.10)",
                backdrop_filter="blur(22px) saturate(145%)")
    base.update(props)
    return rx.box(*children, **base)


def label(text) -> rx.Component:
    return rx.text(text, font_size="12px", font_weight="700", letter_spacing="0.06em", color=MUTED,
                   margin_bottom="8px", text_transform="uppercase")


def field(placeholder, value, on_change, **props) -> rx.Component:
    return rx.input(placeholder=placeholder, value=value, on_change=on_change, background=CARD,
                    border=f"1px solid {BORDER}", color=TEXT, radius="large", height="42px", width="100%", **props)


def lfield(text, placeholder, value, on_change, **props) -> rx.Component:
    return rx.box(label(text), field(placeholder, value, on_change, **props), width="100%")


def pill(text, fg, bg, bd) -> rx.Component:
    return rx.box(text, color=fg, background=bg, border=f"1px solid {bd}", padding="2px 10px",
                  border_radius="999px", font_size="12px", font_weight="600", width="fit-content")


def small_btn(text, on_click, fg=TEXT, bg=SOFT, bd=BORDER) -> rx.Component:
    return rx.button(text, on_click=on_click, background=bg, color=fg, border=f"1px solid {bd}",
                     padding="0 14px", height="36px", font_size="13px", font_weight="600", cursor="pointer",
                     radius="large", variant="soft",
                     _hover={"border_color": ACCENT, "color": ACCENT, "background": ACCENT_BG})


def primary_btn(*content, on_click, **props) -> rx.Component:
    style = dict(height="42px", background=GRAD, color="white", cursor="pointer", radius="large",
                 font_weight="700", box_shadow="0 6px 16px rgba(18,54,107,0.20)",
                 _hover={"filter": "brightness(1.08)", "transform": "translateY(-1px)",
                         "box_shadow": "0 9px 20px rgba(18,54,107,0.24)"},
                 _disabled={"opacity": "0.45", "cursor": "not-allowed", "filter": "none"})
    style.update(props)
    return rx.button(*content, on_click=on_click, **style)


def art_img(kind, **props) -> rx.Component:
    cases = [(k, v) for k, v in PHOTO_ART.items()]
    return rx.image(src=rx.match(kind, *cases, ART["box"]), **props)


def prod_img(r, **props) -> rx.Component:
    return rx.cond(
        r["photo"] != "",
        rx.image(src=up_url(r["photo"]), object_fit="contain", object_position="center", display="block",
                 class_name="product-display-image uploaded-product-image", **props),
        art_img(r["kind"], object_fit="contain", object_position="center", display="block",
                class_name="product-display-image catalog-product-image", **props))


def art_box(r, size="100%", height="110px", **props) -> rx.Component:
    return rx.box(prod_img(r, width="100%", height="100%"), width=size, height=height,
                  background=CARD, border=f"1px solid {BORDER}",
                  border_radius="12px", padding="0", flex_shrink="0", overflow="hidden", **props)


LOGO_SVG = (
    '<svg viewBox="0 0 100 100" xmlns="http://www.w3.org/2000/svg"><defs>'
    + _grad("lt", "#6a96f2", "#4474e0") + _grad("ll", "#2f5ad0", "#1f46b4", "0 0 0 1")
    + _grad("lr", "#1d3a96", "#122a78", "0 0 0 1") + "</defs>"
    '<polygon points="50,4 91,27 50,50 9,27" fill="url(#lt)"/>'
    '<polygon points="9,27 50,50 50,96 9,73" fill="url(#ll)"/>'
    '<polygon points="50,50 91,27 91,73 50,96" fill="url(#lr)"/>'
    '<polygon points="66.4,13.2 25.4,36.2 33.6,40.8 74.6,17.8" fill="#ffffff" opacity=".93"/>'
    '<polygon points="25.4,36.2 33.6,40.8 33.6,86.8 25.4,82.2" fill="#ffffff" opacity=".78"/>'
    '<polygon points="60.25,58.05 76.65,48.85 76.65,60.35 60.25,69.55" fill="#ffffff" opacity=".93"/>'
    '<path d="M62.7 60.3 L74.2 53.9 M62.7 65.5 L70 61.4" stroke="#1c3a9e" stroke-width="1.6" stroke-linecap="round"/>'
    '<path d="M50 50 L50 96 M50 50 L9 27 M50 50 L91 27" stroke="#ffffff" stroke-opacity=".45" stroke-width="1"/></svg>')
LOGO_URI = _uri(LOGO_SVG)


def logo(size="46px") -> rx.Component:
    return rx.image(src=LOGO_URI, width=size, height=size, flex_shrink="0", object_fit="contain",
                    filter="drop-shadow(0 3px 6px rgba(20,41,122,0.25))")


def sidebar_link(text, href, icon, count=None) -> rx.Component:
    active = State.router.page.path == href
    items = [rx.icon(icon, size=18), rx.text(text, font_weight="650", font_size="14px")]
    if count is not None:
        items.append(rx.box(count, background="rgba(36,92,168,.10)", border_radius="999px",
                            padding="2px 9px", font_size="12px", font_weight="700", margin_left="auto"))
    return rx.link(
        rx.hstack(*items, spacing="3", align="center", width="100%"),
        href=href, on_click=State.set_sidebar_open(False), text_decoration="none",
        width="100%", padding="11px 14px", border_radius="12px",
        border_left=rx.cond(active, f"3px solid {ACCENT}", "3px solid transparent"),
        color=rx.cond(active, ACCENT_DK, MUTED),
        background=rx.cond(active, "rgba(36,92,168,.10)", "transparent"),
        class_name=rx.cond(active, "portfolio-sidebar-link portfolio-sidebar-link-active",
                           "portfolio-sidebar-link"),
        aria_current=rx.cond(active, "page", "false"))


def marketplace_tile(title, href, icon, count) -> rx.Component:
    return rx.link(
        rx.vstack(
            rx.hstack(rx.icon(icon, size=16), rx.text(count, class_name="portfolio-market-count"),
                      justify="between", align="center", width="100%"),
            rx.text(title, font_size="12px", font_weight="650"),
            spacing="2", align="start", width="100%"),
        href=href, on_click=State.set_sidebar_open(False), text_decoration="none",
        class_name="portfolio-market-tile", aria_label=title)


def avatar(size="28px", font="13px") -> rx.Component:
    return rx.cond(
        State.p_photo != "",
        rx.image(src=up_url(State.p_photo), width=size, height=size, border_radius="50%", object_fit="cover",
                 flex_shrink="0", border="2px solid rgba(255,255,255,0.92)",
                 box_shadow="0 0 0 2px rgba(36,92,168,0.32)"),
        rx.center(State.avatar_letter, width=size, height=size, border_radius="50%", background=GRAD,
                  color="white", font_size=font, font_weight="700", flex_shrink="0"))


def user_menu() -> rx.Component:
    return rx.button(
        rx.hstack(
            rx.icon("log-out", size=17, color="#b42318"),
            rx.text("Log out", font_size="14px", font_weight="700", color=TEXT),
            spacing="3", align="center", width="100%"),
        on_click=State.logout, type="button", aria_label="Log out",
        width="100%", height="44px", padding="0 14px",
        border="1px solid rgba(105,143,197,.28)", border_radius="13px",
        background="rgba(255,255,255,.68)", box_shadow="0 5px 14px rgba(16,45,89,.06)",
        backdrop_filter="blur(18px) saturate(140%)", cursor="pointer",
        class_name="account-logout-button",
        _hover={"background": "rgba(254,242,242,.88)", "border_color": "rgba(180,35,24,.30)",
                "box_shadow": "0 8px 18px rgba(180,35,24,.09)", "transform": "translateY(-1px)"})


def navbar() -> rx.Component:
    name = State.display_name
    navigation = rx.vstack(
        rx.text("PAGES", class_name="portfolio-nav-caption"),
        sidebar_link("Home", "/", "house"),
        sidebar_link("Profile", "/profile", "user-round"),
        sidebar_link("Settings", "/settings", "settings"),
        sidebar_link("Contact & Help", "/help", "messages-square"),
        spacing="1", width="100%", align="stretch", class_name="portfolio-drawer-pages")
    shopping = rx.cond(
        State.is_admin,
        rx.fragment(),
        rx.vstack(
            rx.text("MARKETPLACE", class_name="portfolio-nav-caption"),
            rx.grid(
                marketplace_tile("Cart", "/cart", "shopping-cart", State.cart_count),
                marketplace_tile(rx.cond(State.can_manage, "Orders", "My Purchases"),
                                 "/orders", "clipboard-list", State.order_count),
                columns="2", gap="10px", width="100%", class_name="portfolio-market-grid"),
            spacing="1", width="100%", align="stretch", class_name="portfolio-shopping-links"))
    drawer = rx.drawer.root(
        rx.box(
            rx.drawer.trigger(
                rx.button(
                    rx.vstack(
                        rx.icon(rx.cond(State.sidebar_open, "x", "menu"), size=18),
                        rx.text(name, class_name="portfolio-name-vertical"),
                        spacing="5", align="center", justify="start", height="100%"),
                    type="button", aria_label=rx.cond(State.sidebar_open, "Close navigation", "Open navigation"),
                    aria_expanded=State.sidebar_open, aria_controls="portfolio-navigation-panel",
                    class_name="portfolio-name-button")),
            class_name="portfolio-nav-rail"),
        rx.drawer.portal(
            rx.drawer.overlay(
                background="rgba(13,36,72,.38)", backdrop_filter="blur(9px) saturate(125%)",
                class_name="portfolio-sidebar-overlay"),
            rx.drawer.content(
                rx.vstack(
                    rx.hstack(
                        rx.hstack(logo("34px"), rx.drawer.title("INVENTO"),
                                  spacing="2", align="center"),
                        rx.drawer.close(
                            rx.button(rx.icon("x", size=17), type="button",
                                      aria_label="Close navigation",
                                      class_name="portfolio-drawer-close")),
                        spacing="3", align="center", width="100%", class_name="portfolio-drawer-header"),
                    rx.hstack(
                        rx.box(avatar("38px", "15px"), class_name="portfolio-account-avatar"),
                        rx.vstack(
                            rx.text(name, class_name="portfolio-account-name"),
                            rx.text(State.role_name + " account", class_name="portfolio-account-caption"),
                            spacing="0", align="start", min_width="0"),
                        spacing="3", align="center", width="100%", class_name="portfolio-account-card"),
                    navigation,
                    shopping,
                    rx.box(flex="1", min_height="20px"),
                    rx.box(user_menu(), width="100%", class_name="portfolio-drawer-footer"),
                    spacing="4", width="100%", height="100%", align="stretch",
                    padding="18px 17px 16px", min_width="0"),
                id="portfolio-navigation-panel", width="min(330px, 100vw)", height="100vh",
                max_height="100dvh", padding="0", class_name="portfolio-sidebar-drawer"),
        ),
        direction="left", open=State.sidebar_open, on_open_change=State.set_sidebar_open,
        modal=True, dismissible=True)
    return rx.cond(
        (State.router.page.path == "/settings") | (State.router.page.path == "/profile") |
        (State.is_seller & (State.router.page.path == "/")) |
        (State.is_admin & ((State.router.page.path == "/") |
                           (State.router.page.path == "/login") |
                           (State.router.page.path == "/register"))),
        rx.fragment(), drawer)


FONT = "Inter, system-ui, sans-serif"

WELCOME_TECH_SCENE = _uri(
    '<svg viewBox="0 0 1600 1000" xmlns="http://www.w3.org/2000/svg">'
    '<defs>'
    '<linearGradient id="welcome-tech-sky" x2="0" y2="1"><stop stop-color="#0b2a55"/><stop offset=".55" stop-color="#0a2148"/><stop offset="1" stop-color="#071936"/></linearGradient>'
    '<radialGradient id="welcome-tech-glow"><stop stop-color="#1b7ab0" stop-opacity=".40"/><stop offset="1" stop-color="#1b7ab0" stop-opacity="0"/></radialGradient>'
    '</defs>'
    '<rect width="1600" height="1000" fill="url(#welcome-tech-sky)"/>'
    '<circle cx="1300" cy="400" r="480" fill="url(#welcome-tech-glow)"/>'
    '<g fill="none" stroke="#60d9ff" stroke-width="3" stroke-linecap="round" stroke-linejoin="round" opacity=".54">'
    '<path d="M0 220h185l74 74h205l62 62h87"/>'
    '<path d="M0 710h210l62-62h125l48-48h186"/>'
    '<path d="M0 430h56m52 0h54l72 72h198"/>'
    '<path d="M328 0v92l46 46v98"/>'
    '<path d="M1600 780h-188l-58 58v162"/>'
    '<path d="M1600 336h-122l-58 58h-96"/>'
    '<path d="M1205 0v72l58 58h112"/>'
    '<path d="M1600 120h-84l-60 60v66"/>'
    '</g>'
    '<g fill="#78e6ff" opacity=".92">'
    '<circle cx="613" cy="356" r="12"/><circle cx="368" cy="294" r="5"/><circle cx="387" cy="664" r="11"/>'
    '<circle cx="371" cy="138" r="11"/><circle cx="1412" cy="838" r="10"/><circle cx="1263" cy="130" r="10"/>'
    '<circle cx="1478" cy="394" r="9"/><circle cx="210" cy="710" r="8"/>'
    '</g>'
    '<g fill="#d2fbff" opacity=".95">'
    '<circle cx="34" cy="220" r="5"/><circle cx="109" cy="220" r="5"/><circle cx="259" cy="294" r="5"/>'
    '<circle cx="34" cy="710" r="5"/><circle cx="272" cy="648" r="5"/><circle cx="445" cy="600" r="5"/>'
    '<circle cx="328" cy="92" r="5"/><circle cx="374" cy="236" r="5"/><circle cx="1412" cy="838" r="5"/>'
    '<circle cx="1478" cy="394" r="5"/><circle cx="1205" cy="72" r="5"/>'
    '</g>'
    '<path d="M104 101h1192M104 100v-34h202v35m-202 0v-8" fill="none" stroke="#c1eaff" stroke-opacity=".32" stroke-width="2"/>'
    '<path d="M0 718h1600M0 0v1000h1600V0" fill="none" stroke="#59cfff" stroke-opacity=".15" stroke-width="2"/>'
    '</svg>'
)

CSS = """
.bg-decor{position:fixed;inset:0;overflow:hidden;z-index:0;pointer-events:none;background:linear-gradient(135deg,#e7effb 0%,#dfeafb 48%,#f1f5fc 100%)}
.glass-surface,.glass-nav{-webkit-backdrop-filter:blur(22px) saturate(145%);backdrop-filter:blur(22px) saturate(145%)}
.glass-surface{background:linear-gradient(145deg,rgba(255,255,255,.82),rgba(230,241,255,.62))!important;border:1px solid rgba(255,255,255,.9)!important;box-shadow:0 20px 46px rgba(27,65,123,.12),inset 0 1px 0 rgba(255,255,255,.96),inset 0 -1px 0 rgba(106,145,197,.08)!important}
.product-display-image{box-sizing:border-box!important;display:block!important;width:100%;height:100%;padding:0!important;object-fit:contain!important;object-position:center center!important;transition:transform .28s cubic-bezier(.2,.8,.2,1),filter .28s ease}
.catalog-product-image{mix-blend-mode:multiply;filter:saturate(1.06) contrast(1.025)}
.uploaded-product-image{mix-blend-mode:normal}
.catalog-image-frame{isolation:isolate;perspective:1000px}
.catalog-image-frame:after{content:"";position:absolute;inset:0;z-index:2;pointer-events:none;border-radius:inherit;background:linear-gradient(145deg,rgba(255,255,255,.28),transparent 38%,rgba(36,92,168,.035))}
.catalog-product-card:hover .catalog-product-image{transform:translateY(-2px) rotateX(1deg);filter:saturate(1.12) contrast(1.04)}
.account-menu-glass{background:linear-gradient(145deg,rgba(255,255,255,.995),rgba(247,250,255,.99))!important;-webkit-backdrop-filter:blur(30px) saturate(155%);backdrop-filter:blur(30px) saturate(155%);isolation:isolate}
.portfolio-nav-rail{position:fixed;inset:0 auto 0 0;width:68px;display:flex;justify-content:center;align-items:flex-start;padding:18px 8px;background:rgba(255,255,255,.78);border-right:1px solid rgba(105,143,197,.24);box-shadow:8px 0 28px rgba(16,45,89,.06);-webkit-backdrop-filter:blur(24px) saturate(145%);backdrop-filter:blur(24px) saturate(145%);z-index:40}
.portfolio-name-button{width:50px;height:258px;padding:15px 8px;border:1px solid rgba(255,255,255,.92);border-radius:999px;background:linear-gradient(160deg,rgba(255,255,255,.92),rgba(232,241,253,.78));color:#173b68;display:flex;align-items:center;justify-content:center;cursor:pointer;box-shadow:0 10px 24px rgba(22,61,111,.10);transition:transform .28s cubic-bezier(.2,.8,.2,1),box-shadow .28s ease,background .28s ease}
.portfolio-name-button:hover{transform:translateY(-2px);box-shadow:0 14px 28px rgba(22,61,111,.16);background:rgba(255,255,255,.98)}
.portfolio-name-vertical{writing-mode:vertical-rl;text-orientation:mixed;transform:rotate(180deg);white-space:nowrap;font-size:12px;font-weight:800;letter-spacing:.13em;color:#173b68}
.portfolio-shell-content{box-sizing:border-box!important;padding:24px 20px 32px 92px!important}
.portfolio-sidebar-overlay[data-state="open"]{animation:portfolio-overlay-in .24s ease both}
.portfolio-sidebar-overlay[data-state="closed"]{animation:portfolio-overlay-out .2s ease both}
.portfolio-sidebar-drawer{position:fixed!important;inset:0 auto 0 0!important;width:min(330px,100vw)!important;max-width:100vw!important;height:100dvh!important;max-height:100dvh!important;z-index:51!important;overflow:hidden!important;border:1px solid rgba(255,255,255,.88)!important;border-right:1px solid rgba(255,255,255,.96)!important;border-radius:0 25px 25px 0!important;background:linear-gradient(145deg,rgba(246,250,255,.80),rgba(224,237,255,.70) 56%,rgba(233,246,255,.78))!important;box-shadow:24px 0 76px rgba(7,28,58,.24),inset 1px 0 0 rgba(255,255,255,.70),inset -1px 0 0 rgba(255,255,255,.48)!important;-webkit-backdrop-filter:blur(38px) saturate(175%)!important;backdrop-filter:blur(38px) saturate(175%)!important;transition:transform .46s cubic-bezier(.22,.85,.25,1)!important}
.portfolio-sidebar-link{transition:background .18s ease,color .18s ease,transform .18s ease}
.portfolio-sidebar-link:hover{background:rgba(36,92,168,.08)!important;color:#18477f!important;transform:translateX(3px)}
.portfolio-nav-caption{margin:8px 0 5px 13px;color:#8291a7;font-size:10px;font-weight:800;letter-spacing:.14em}
.portfolio-drawer-close{width:36px;height:36px;display:flex;align-items:center;justify-content:center;border:1px solid rgba(105,143,197,.26);border-radius:11px;background:rgba(255,255,255,.76);color:#245ca8;cursor:pointer;transition:all .18s ease}
.portfolio-drawer-close:hover{background:#fff;box-shadow:0 5px 14px rgba(16,45,89,.12);transform:rotate(4deg)}
.portfolio-drawer-header{min-height:42px;padding:0 1px 13px;border-bottom:1px solid rgba(255,255,255,.70);box-shadow:0 1px 0 rgba(105,143,197,.10)}
.portfolio-drawer-header [data-slot="dialog-title"]{color:#19385f;font-size:13px;font-weight:850;letter-spacing:.055em}
.portfolio-drawer-header img{filter:drop-shadow(0 5px 9px rgba(20,41,122,.24))}
.portfolio-account-card{min-height:66px;padding:11px 12px;border:1px solid rgba(255,255,255,.20);border-radius:16px;background:linear-gradient(120deg,rgba(25,65,123,.96),rgba(54,107,184,.91));box-shadow:0 10px 24px rgba(25,65,123,.18),inset 0 1px 0 rgba(255,255,255,.20);color:#fff}
.portfolio-account-avatar>div{background:rgba(255,255,255,.96)!important;color:#245ca8!important;box-shadow:0 3px 10px rgba(4,23,56,.20)}
.portfolio-account-card img{box-shadow:0 0 0 2px rgba(255,255,255,.82),0 4px 12px rgba(4,23,56,.20)!important}
.portfolio-account-name{overflow:hidden;max-width:220px;color:#fff;font-size:13px;font-weight:800;text-overflow:ellipsis;white-space:nowrap}
.portfolio-account-caption{color:rgba(255,255,255,.76);font-size:10px;font-weight:600}
.portfolio-nav-caption{margin:2px 0 5px 4px;color:#7184a1;font-size:9px;font-weight:850;letter-spacing:.13em}
.portfolio-sidebar-link{min-height:37px;padding:8px 11px;border:1px solid transparent;border-left:0!important;border-radius:11px;color:#344b6c!important;font-size:12px}
.portfolio-sidebar-link>div{gap:10px!important}
.portfolio-sidebar-link svg{color:#6683ab}
.portfolio-sidebar-link:hover{background:rgba(255,255,255,.56)!important;color:#173b68!important;border-color:rgba(255,255,255,.70);box-shadow:0 4px 13px rgba(35,70,117,.06);transform:translateX(2px)}
.portfolio-sidebar-link-active,.portfolio-sidebar-link-active:hover{background:linear-gradient(110deg,rgba(255,255,255,.96),rgba(255,255,255,.78))!important;border:1px solid rgba(255,255,255,.88)!important;color:#173b68!important;box-shadow:0 5px 15px rgba(35,70,117,.10),inset 0 1px 0 #fff;transform:none}
.portfolio-sidebar-link-active svg{color:#245ca8}
.portfolio-market-grid{grid-template-columns:repeat(2,minmax(0,1fr))!important}
.portfolio-market-tile{min-width:0;min-height:72px;padding:11px 12px;border:1px solid rgba(255,255,255,.78);border-radius:14px;background:linear-gradient(145deg,rgba(255,255,255,.65),rgba(239,246,255,.44));box-shadow:0 6px 16px rgba(35,70,117,.06),inset 0 1px 0 rgba(255,255,255,.88);color:#344b6c;transition:transform .18s ease,background .18s ease,box-shadow .18s ease}
.portfolio-market-tile:hover{transform:translateY(-2px);background:rgba(255,255,255,.86);box-shadow:0 10px 22px rgba(35,70,117,.11),inset 0 1px 0 #fff}
.portfolio-market-tile svg{color:#426894}
.portfolio-market-count{color:#173b68;font-size:17px;font-weight:850;line-height:1}
.portfolio-drawer-footer{padding-top:12px;border-top:1px solid rgba(255,255,255,.72)}
.portfolio-drawer-footer .account-logout-button{height:39px;justify-content:center;border-color:rgba(180,35,24,.20);background:linear-gradient(145deg,rgba(255,255,255,.74),rgba(255,246,245,.62));box-shadow:0 6px 16px rgba(35,70,117,.07),inset 0 1px 0 rgba(255,255,255,.94)}
.portfolio-drawer-footer .account-logout-button>div{justify-content:center}
.portfolio-drawer-footer .account-logout-button:hover{background:rgba(255,241,239,.90)!important}
@keyframes portfolio-overlay-in{from{opacity:0}to{opacity:1}}
@keyframes portfolio-overlay-out{from{opacity:1}to{opacity:0}}
@media(max-width:600px){.portfolio-nav-rail{width:56px;padding:12px 6px}.portfolio-name-button{width:44px;height:236px;padding:12px 6px}.portfolio-name-vertical{font-size:10px;letter-spacing:.10em}.portfolio-shell-content{padding:16px 12px 26px 70px!important}.portfolio-sidebar-drawer{width:min(330px,100vw)!important;border-radius:0 22px 22px 0!important}}
@media(prefers-reduced-motion:reduce){.portfolio-name-button,.portfolio-sidebar-drawer,.portfolio-sidebar-link{transition:none!important;animation:none!important}.portfolio-sidebar-overlay[data-state]{animation:none!important}}
.settings-route-content{padding:24px 24px 38px!important}
.settings-topbar{position:sticky;top:12px;z-index:20;display:flex;gap:14px;padding:10px 14px;border:1px solid rgba(255,255,255,.92);border-radius:20px;background:linear-gradient(145deg,rgba(255,255,255,.88),rgba(236,244,255,.76));box-shadow:0 12px 32px rgba(27,65,123,.10),inset 0 1px 0 rgba(255,255,255,.96);-webkit-backdrop-filter:blur(28px) saturate(155%);backdrop-filter:blur(28px) saturate(155%)}
.settings-brand{flex-shrink:0;color:#173b68;font-size:20px;font-weight:850;letter-spacing:-.045em;padding:0 8px}
.settings-tabs{flex:1;min-width:0;overflow-x:auto;scrollbar-width:none;white-space:nowrap}
.settings-tabs::-webkit-scrollbar{display:none}
.settings-tab{height:40px;flex-shrink:0;padding:0 13px;border:1px solid transparent;border-radius:12px;background:transparent;color:#53657d;font-size:13px;font-weight:650;white-space:nowrap;cursor:pointer;transition:background .18s ease,color .18s ease,transform .18s ease,border-color .18s ease}
.settings-tab:hover{background:rgba(36,92,168,.08);color:#18477f;transform:translateY(-1px)}
.settings-tab-active,.settings-tab-active:hover{border-color:rgba(255,255,255,.18);background:linear-gradient(145deg,#244f87,#173b68);color:#fff;box-shadow:0 7px 16px rgba(23,59,104,.19)}
.settings-logout{display:flex;align-items:center;gap:8px;flex-shrink:0;height:39px;padding:0 13px;border:1px solid rgba(180,35,24,.2);border-radius:12px;background:rgba(255,247,246,.86);color:#a52c26;font-size:13px;font-weight:700;cursor:pointer;transition:background .18s ease,transform .18s ease}
.settings-logout:hover{background:#fff0ee;transform:translateY(-1px)}
.settings-profile-content{animation:settings-panel-in .38s cubic-bezier(.2,.8,.2,1) both}
.settings-profile-summary,.settings-form-card{border:1px solid rgba(255,255,255,.94)!important;background:linear-gradient(145deg,rgba(255,255,255,.88),rgba(235,244,255,.72))!important;box-shadow:0 18px 42px rgba(27,65,123,.10),inset 0 1px 0 rgba(255,255,255,.98)!important;-webkit-backdrop-filter:blur(26px) saturate(150%);backdrop-filter:blur(26px) saturate(150%)}
.settings-route-content .glass-surface{border-color:rgba(255,255,255,.86)!important;background:linear-gradient(145deg,rgba(255,255,255,.76),rgba(222,237,255,.52))!important;box-shadow:0 22px 50px rgba(27,65,123,.13),inset 0 1px 0 rgba(255,255,255,.92),inset 0 -1px 0 rgba(105,143,197,.08)!important;-webkit-backdrop-filter:blur(34px) saturate(165%)!important;backdrop-filter:blur(34px) saturate(165%)!important}
.settings-route-content input{background:rgba(255,255,255,.66)!important;border-color:rgba(105,143,197,.22)!important;box-shadow:inset 0 1px 3px rgba(28,66,119,.035)}
.settings-profile-summary-grid{grid-template-columns:minmax(0,1fr) minmax(210px,250px)!important}
.settings-profile-details{min-width:0}
.settings-profile-avatar{flex-shrink:0;padding:4px;border:1px solid rgba(255,255,255,.95);border-radius:50%;background:linear-gradient(145deg,#fff,#eaf2ff);box-shadow:0 9px 22px rgba(36,92,168,.17)}
.settings-role-badge{padding:5px 11px;border:1px solid rgba(36,92,168,.18);border-radius:999px;background:rgba(36,92,168,.09);color:#245ca8;font-size:11px;font-weight:800;letter-spacing:.03em}
.settings-photo-button,.settings-remove-photo,.settings-upload-submit{display:inline-flex;align-items:center;justify-content:center;gap:7px;height:34px;padding:0 11px;border:1px solid rgba(105,143,197,.24);border-radius:10px;background:rgba(255,255,255,.74);color:#245ca8;font-size:11px;font-weight:700;cursor:pointer;transition:background .18s ease,transform .18s ease}
.settings-photo-button:hover,.settings-remove-photo:hover,.settings-upload-submit:hover{background:#fff;transform:translateY(-1px)}
.settings-remove-photo{color:#a52c26;border-color:rgba(180,35,24,.18)}
.settings-upload-submit{background:#245ca8;color:#fff;border-color:#245ca8}
.settings-upload-submit:hover{background:#19477f}
.settings-completion-card{padding:14px;border:1px solid rgba(105,143,197,.18);border-radius:16px;background:rgba(255,255,255,.64);box-shadow:inset 0 1px 0 rgba(255,255,255,.9)}
.settings-completion-label{color:#718096;font-size:9px;font-weight:850;letter-spacing:.12em}
.settings-completion-value{color:#173b68;font-size:30px;font-weight:800;line-height:1.2}
.settings-completion-track{height:8px;margin:12px 0 10px;overflow:hidden;border-radius:999px;background:rgba(36,92,168,.12)}
.settings-completion-fill{height:100%;border-radius:inherit;background:linear-gradient(90deg,#2c67b3,#69a9ed);transition:width .35s ease}
.settings-form-card{min-width:0;border-radius:20px!important}
.settings-profile-columns{grid-template-columns:minmax(0,1fr) minmax(0,1fr)!important}
.settings-field-grid{margin-top:14px}
.settings-address-preview{margin-top:16px;padding:13px 14px;border:1px solid rgba(255,255,255,.12);border-radius:14px;background:linear-gradient(130deg,#173b68,#245ca8);box-shadow:0 10px 22px rgba(23,59,104,.17)}
.settings-save-bar{padding:13px 16px;border:1px solid rgba(255,255,255,.9);border-radius:17px;background:rgba(255,255,255,.76);box-shadow:0 12px 28px rgba(27,65,123,.09),inset 0 1px 0 rgba(255,255,255,.96);-webkit-backdrop-filter:blur(22px) saturate(145%);backdrop-filter:blur(22px) saturate(145%)}
@keyframes settings-panel-in{from{opacity:0;transform:translateY(8px)}to{opacity:1;transform:translateY(0)}}
@media(max-width:900px){.settings-topbar{gap:8px;padding:9px 10px}.settings-brand{font-size:18px;padding:0 5px}.settings-tab{padding:0 10px;font-size:12px}.settings-profile-summary-grid{gap:16px!important}}
@media(max-width:680px){.settings-route-content{padding:16px 12px 26px!important}.settings-topbar{flex-wrap:wrap;position:relative;top:auto}.settings-brand{order:1}.settings-logout{order:2;margin-left:auto}.settings-tabs{order:3;flex-basis:100%;padding-top:2px}.settings-profile-summary{padding:18px!important}.settings-profile-summary-grid{grid-template-columns:minmax(0,1fr)!important}.settings-profile-details{align-items:flex-start!important;gap:14px!important}.settings-profile-avatar{align-self:flex-start}.settings-profile-columns{grid-template-columns:minmax(0,1fr)!important}.settings-save-bar{align-items:stretch!important;gap:12px;flex-direction:column!important}.settings-save-bar>button{width:100%}}
@media(max-width:440px){.settings-profile-details{flex-direction:column!important}.settings-profile-avatar{align-self:center}.settings-field-grid{grid-template-columns:minmax(0,1fr)!important}.settings-completion-card{max-width:none}}
@media(prefers-reduced-motion:reduce){.settings-profile-content,.settings-tab,.settings-logout,.settings-photo-button,.settings-remove-photo,.settings-upload-submit,.settings-completion-fill{animation:none!important;transition:none!important}}
.seller-shell-content{max-width:none!important;width:100%!important;margin:0!important;padding:0!important}
.seller-workspace{display:grid;grid-template-columns:166px minmax(0,1fr);gap:22px;min-height:100vh;max-width:none!important;margin:0!important;padding:14px!important}
.seller-sidebar{position:sticky;top:14px;align-self:start;display:flex;flex-direction:column;height:calc(100vh - 28px);min-height:440px;padding:12px 10px;border:1px solid rgba(255,255,255,.92);border-radius:23px;background:linear-gradient(145deg,rgba(255,255,255,.82),rgba(226,239,255,.72));box-shadow:0 12px 32px rgba(27,65,123,.12),inset 0 1px 0 rgba(255,255,255,.98);-webkit-backdrop-filter:blur(28px) saturate(155%);backdrop-filter:blur(28px) saturate(155%)}
.seller-nav-brand{display:flex;align-items:center;height:42px;padding:0 5px}
.seller-sidebar-nav{padding-top:2px}
.seller-nav-item{display:flex;align-items:center;min-height:31px;padding:0 10px;border:1px solid transparent;border-radius:9px;color:#425a78;transition:background .16s ease,color .16s ease,transform .16s ease}
.seller-nav-item svg{color:#657f9f}
.seller-nav-item:hover{background:rgba(255,255,255,.66);color:#173b68;transform:translateX(2px)}
.seller-nav-item-active,.seller-nav-item-active:hover{background:linear-gradient(105deg,#326cdb,#244ebc);color:white;box-shadow:0 6px 15px rgba(36,78,188,.25);transform:none}
.seller-nav-item-active svg{color:white}
.seller-account-link{display:block;padding:9px;border:1px solid rgba(255,255,255,.88);border-radius:14px;background:rgba(255,255,255,.68);box-shadow:0 6px 15px rgba(27,65,123,.06)}
.seller-account-summary{min-width:0}
.seller-account-status{padding:3px 8px;border:1px solid transparent;border-radius:999px;font-size:8px;font-weight:800;line-height:1.2}
.seller-account-status-verified{border-color:#a7e4c4;background:#e6f8ee;color:#137346}
.seller-account-status-pending{border-color:#f5d58b;background:#fff6dd;color:#90530e}
.seller-account-status-unverified{border-color:#f5d58b;background:#fff2d6;color:#90530e}
.seller-main{padding:13px 10px 24px}
.seller-page-header{min-height:72px}
.seller-eyebrow{padding:3px 9px;border:1px solid rgba(36,92,168,.20);border-radius:999px;background:rgba(255,255,255,.72);color:#355fae;font-size:8px;font-weight:850;letter-spacing:.08em}
.seller-page-title{margin:0;font-size:25px!important;font-weight:850!important;letter-spacing:-.045em;line-height:1.1}
.seller-add-product-button{flex-shrink:0;transition:transform .16s ease,box-shadow .16s ease}
.seller-add-product-button:not(:disabled):hover{transform:translateY(-1px);box-shadow:0 9px 18px rgba(27,65,123,.24)}
.seller-verify-banner{padding:12px 15px;border:1px solid #f5d58b;border-radius:16px;background:linear-gradient(105deg,#fff8e6,#fff1ce);box-shadow:0 8px 20px rgba(162,104,22,.08)}
.seller-verification-steps{padding-top:4px}
.seller-verification-step{gap:5px!important}
.seller-verify-button{flex-shrink:0}
.seller-stat-card{min-height:58px;border-radius:15px!important}
.seller-inventory-card{min-width:0;border-radius:18px!important}
.seller-inventory-toolbar{min-height:36px}
.seller-inventory-search{flex-shrink:0}
.seller-inventory-filter{transition:filter .15s ease,transform .15s ease}
.seller-inventory-filter:hover{filter:brightness(.96);transform:translateY(-1px)}
.seller-inventory-table-header{grid-template-columns:.6fr 2.3fr 1.5fr 1fr 1.3fr!important}
.seller-inventory-table .seller-inventory-row{grid-template-columns:.6fr 2.3fr 1.5fr 1fr 1.3fr!important}
.seller-inventory-empty{min-height:235px;padding:26px 18px}
.seller-add-form-card{border-radius:15px!important}
.seller-verification-profile-card{padding:15px 16px!important;border-radius:19px!important}
.seller-verification-profile-track{height:8px;overflow:hidden;border-radius:999px;background:rgba(36,92,168,.12)}
.seller-verification-profile-fill{height:100%;border-radius:inherit;background:linear-gradient(90deg,#3978d4,#7db6f1);transition:width .35s ease}
@media(max-width:820px){.seller-workspace{grid-template-columns:minmax(0,1fr);gap:10px;padding:10px!important}.seller-sidebar{position:relative;top:auto;width:100%;height:auto;min-height:0;flex-direction:row;align-items:center;gap:8px!important;padding:8px}.seller-nav-brand{display:none}.seller-sidebar-nav{display:flex!important;flex-direction:row!important;overflow-x:auto;min-width:0;padding:0}.seller-nav-item{flex-shrink:0;min-height:32px;padding:0 9px}.seller-account-link{flex-shrink:0;margin-left:auto;padding:5px 7px}.seller-account-summary>div:first-child>div:last-child{display:none}.seller-main{padding:5px 3px 20px}.seller-shell-content{padding:0!important}}
@media(max-width:600px){.seller-workspace{gap:8px;padding:7px!important}.seller-sidebar{border-radius:17px;padding:6px}.seller-sidebar-nav{gap:2px!important}.seller-nav-item{padding:0 7px;font-size:9px}.seller-nav-item>div{gap:5px!important}.seller-nav-item svg{width:12px;height:12px}.seller-account-link{display:none}.seller-page-header{align-items:flex-start!important}.seller-page-title{font-size:21px!important}.seller-stats-grid{grid-template-columns:minmax(0,1fr)!important}.seller-inventory-toolbar{align-items:stretch!important}.seller-inventory-search{width:100%!important}.seller-inventory-filters{overflow-x:auto;flex-wrap:nowrap!important;padding-bottom:3px}.seller-inventory-toolbar>div:last-child{margin-left:auto}.seller-verification-steps{gap:5px!important}.seller-verify-banner{padding:11px}.seller-verify-button{width:100%}}
@media(prefers-reduced-motion:reduce){.seller-nav-item,.seller-add-product-button,.seller-inventory-filter,.seller-verification-profile-fill{transition:none!important}}
.profile-route-content{padding:24px 28px 42px 128px!important}
.profile-page-rail{position:fixed;top:14px;left:14px;z-index:30;width:78px;padding:10px 8px 12px;border:1px solid rgba(255,255,255,.92);border-radius:24px;background:linear-gradient(145deg,rgba(255,255,255,.72),rgba(213,232,255,.50));box-shadow:0 18px 42px rgba(27,65,123,.14),inset 0 1px 0 rgba(255,255,255,.94);-webkit-backdrop-filter:blur(30px) saturate(165%);backdrop-filter:blur(30px) saturate(165%)}
.profile-rail-home{display:flex;align-items:center;justify-content:center;width:58px;height:53px;border-radius:17px}
.profile-rail-link{display:flex;align-items:center;justify-content:center;width:58px;height:55px;border:1px solid transparent;border-radius:17px;color:#29486f;transition:background .18s ease,transform .18s ease,color .18s ease}
.profile-rail-link:hover{background:rgba(255,255,255,.72);transform:translateY(-1px)}
.profile-rail-link-active,.profile-rail-link-active:hover{background:linear-gradient(145deg,#193c70,#244f87);color:#fff;box-shadow:0 8px 18px rgba(19,54,102,.20);transform:none}
.profile-page-header{min-height:44px}
.profile-page-title{margin:0;color:#173b68;font-size:30px;font-weight:850;letter-spacing:-.045em;line-height:1.08}
.profile-page-subtitle{color:#5d718d;font-size:12px;line-height:1.5}
.profile-edit-button{display:inline-flex;align-items:center;justify-content:center;gap:8px;height:41px;padding:0 17px;border:1px solid rgba(255,255,255,.26);border-radius:13px;background:linear-gradient(140deg,#173b68,#245ca8);box-shadow:0 10px 22px rgba(27,65,123,.20),inset 0 1px 0 rgba(255,255,255,.16);color:#fff;font-size:12px;font-weight:750;cursor:pointer;transition:transform .18s ease,box-shadow .18s ease}
.profile-edit-button:hover{transform:translateY(-2px);box-shadow:0 14px 26px rgba(27,65,123,.25),inset 0 1px 0 rgba(255,255,255,.18)}
.profile-overview-grid{grid-template-columns:minmax(230px,252px) minmax(0,1fr)!important}
.profile-identity-card{position:relative;isolation:isolate;overflow:hidden;min-height:435px;padding:27px 19px 19px;border:1px solid rgba(255,255,255,.20);border-radius:28px;background:linear-gradient(155deg,#173762 0%,#214d88 48%,#3266ad 100%);box-shadow:0 22px 48px rgba(20,54,101,.23),inset 0 1px 0 rgba(255,255,255,.18);color:#fff}
.profile-identity-card:before,.profile-identity-card:after{position:absolute;z-index:-1;content:"";pointer-events:none;border:26px solid rgba(255,255,255,.045);border-radius:50%}
.profile-identity-card:before{width:205px;height:205px;top:-104px;right:-58px;box-shadow:0 0 0 24px rgba(255,255,255,.025),0 0 0 48px rgba(255,255,255,.018)}
.profile-identity-card:after{width:146px;height:146px;left:-88px;bottom:-74px;border-width:22px}
.profile-overview-avatar{padding:6px;border:1px solid rgba(255,255,255,.68);border-radius:50%;background:rgba(255,255,255,.14);box-shadow:0 0 0 1px rgba(255,255,255,.18),0 12px 28px rgba(5,25,57,.20)}
.profile-overview-avatar>div{background:#fff!important;color:#1b4378!important;font-size:42px!important;box-shadow:none!important}
.profile-overview-avatar img{border:3px solid #fff!important;box-shadow:0 0 0 1px rgba(255,255,255,.44)!important}
.profile-overview-name{max-width:100%;overflow:hidden;color:#fff;font-size:22px;font-weight:850;letter-spacing:-.04em;text-align:center;text-overflow:ellipsis;white-space:nowrap}
.profile-overview-role{padding:5px 13px;border:1px solid rgba(255,255,255,.32);border-radius:999px;background:rgba(255,255,255,.15);color:#fff;font-size:10px;font-weight:750}
.profile-completion-block{margin-top:5px;padding:4px 2px 2px}
.profile-progress-segment{height:7px;flex:1;border-radius:999px;box-shadow:inset 0 1px 1px rgba(255,255,255,.18)}
.profile-overview-hint{max-width:190px;min-height:32px;color:rgba(255,255,255,.78);font-size:11px;font-weight:550;line-height:1.45}
.profile-stats-grid{margin-top:auto}
.profile-stat-tile{min-width:0;min-height:80px;padding:12px 13px;border:1px solid rgba(255,255,255,.22);border-radius:17px;background:linear-gradient(145deg,rgba(255,255,255,.13),rgba(255,255,255,.08));box-shadow:inset 0 1px 0 rgba(255,255,255,.12);color:#fff;transition:transform .18s ease,background .18s ease}
.profile-stat-tile:hover{transform:translateY(-2px);background:rgba(255,255,255,.19)}
.profile-stat-number{color:#fff;font-size:25px;font-weight:850;line-height:1}
.profile-stat-label{color:rgba(255,255,255,.78);font-size:10px;font-weight:650;line-height:1.3}
.profile-delivery-card{overflow:hidden;min-height:222px;border:1px solid rgba(255,255,255,.94)!important;border-radius:27px!important;background:linear-gradient(115deg,rgba(255,255,255,.82),rgba(235,244,255,.68) 63%,rgba(207,231,255,.70))!important;box-shadow:0 22px 46px rgba(35,81,145,.13),inset 0 1px 0 rgba(255,255,255,.98)!important;-webkit-backdrop-filter:blur(32px) saturate(160%)!important;backdrop-filter:blur(32px) saturate(160%)!important}
.profile-delivery-header{min-height:56px;padding:0 22px}
.profile-delivery-title{color:#183a68;font-size:14px;font-weight:800}
.profile-default-badge{padding:5px 12px;border:1px solid rgba(255,255,255,.20);border-radius:999px;background:linear-gradient(130deg,#193d70,#254f88);box-shadow:0 4px 10px rgba(18,54,101,.16);color:white;font-size:10px;font-weight:750}
.profile-delivery-divider{height:1px;width:100%;border-top:1px dashed rgba(45,96,157,.28)}
.profile-delivery-body{grid-template-columns:minmax(0,1fr) 170px!important;padding:21px 24px 20px}
.profile-field-label{color:#6b7f9b;font-size:10px;font-weight:550}
.profile-delivery-recipient{max-width:100%;overflow:hidden;color:#173b68;font-size:20px;font-weight:850;letter-spacing:-.03em;text-overflow:ellipsis;white-space:nowrap}
.profile-delivery-line{color:#29486f;font-size:13px;line-height:1.55;overflow-wrap:anywhere}
.profile-postal-code{color:#173b68;font-size:43px;font-weight:850;letter-spacing:-.045em;line-height:1.05}
.profile-barcode{width:142px;height:33px;margin-top:8px;background:repeating-linear-gradient(90deg,#173b68 0 2px,transparent 2px 4px,#173b68 4px 5px,transparent 5px 8px,#173b68 8px 11px,transparent 11px 13px,#173b68 13px 14px,transparent 14px 17px);opacity:.94}
.profile-contact-grid{grid-template-columns:repeat(2,minmax(0,1fr))!important}
.profile-contact-card{min-height:132px;border:1px solid rgba(255,255,255,.92)!important;border-radius:23px!important;background:linear-gradient(145deg,rgba(255,255,255,.78),rgba(231,241,255,.58))!important;box-shadow:0 18px 38px rgba(35,81,145,.11),inset 0 1px 0 rgba(255,255,255,.96)!important;-webkit-backdrop-filter:blur(28px) saturate(155%)!important;backdrop-filter:blur(28px) saturate(155%)!important;transition:transform .18s ease,box-shadow .18s ease}
.profile-contact-card:hover{transform:translateY(-2px);box-shadow:0 22px 42px rgba(35,81,145,.15),inset 0 1px 0 rgba(255,255,255,.98)!important}
.profile-contact-icon{margin-bottom:4px;box-shadow:0 5px 12px rgba(34,83,151,.08)}
.profile-contact-value{max-width:100%;overflow:hidden;color:#173b68;font-size:15px;font-weight:750;text-overflow:ellipsis;white-space:nowrap}
@media(max-width:900px){.profile-route-content{padding-left:112px!important;padding-right:20px!important}.profile-overview-grid{grid-template-columns:minmax(210px,235px) minmax(0,1fr)!important;gap:14px!important}.profile-delivery-body{grid-template-columns:minmax(0,1fr) 130px!important;padding:18px!important}.profile-postal-code{font-size:36px}.profile-barcode{width:120px}}
@media(max-width:720px){.profile-route-content{padding:16px 14px 28px 98px!important}.profile-overview-grid{grid-template-columns:minmax(0,1fr)!important}.profile-identity-card{min-height:0;display:grid!important;grid-template-columns:minmax(0,1fr);justify-items:center}.profile-completion-block{width:100%}.profile-overview-hint{max-width:100%}.profile-stats-grid{margin-top:4px}.profile-delivery-card{min-height:0}.profile-contact-card{min-height:125px}}
@media(max-width:520px){.profile-route-content{padding:14px 12px 24px!important}.profile-page-rail{position:relative;top:auto;left:auto;z-index:2;display:flex;flex-direction:row;width:100%;height:auto;margin:0 auto 2px;padding:7px;border-radius:20px}.profile-rail-home,.profile-rail-link{width:58px;height:49px}.profile-page-header{align-items:flex-start!important;gap:12px}.profile-page-title{font-size:25px}.profile-edit-button{height:38px;padding:0 12px;font-size:11px;white-space:nowrap}.profile-delivery-header{padding:0 15px}.profile-delivery-body{grid-template-columns:minmax(0,1fr) 105px!important;gap:8px!important;padding:16px 15px!important}.profile-delivery-recipient{font-size:17px}.profile-delivery-line{font-size:12px}.profile-postal-code{font-size:30px}.profile-barcode{width:94px;height:26px}.profile-contact-grid{grid-template-columns:minmax(0,1fr)!important}.profile-contact-card{min-height:118px}}
@media(prefers-reduced-motion:reduce){.profile-rail-link,.profile-edit-button,.profile-stat-tile,.profile-contact-card{transition:none!important}}
.admin-shell-content{width:100vw!important;max-width:none!important;margin:0!important;padding:0!important}
.admin-console{box-sizing:border-box!important;display:grid!important;grid-template-columns:66px minmax(0,1fr);gap:clamp(24px,4vw,58px);align-items:start;width:100%;min-height:100vh;padding:24px clamp(20px,3vw,48px) 40px 18px;background:radial-gradient(ellipse at 75% 4%,rgba(47,104,181,.25),transparent 40%),radial-gradient(ellipse at 30% 90%,rgba(15,102,151,.15),transparent 36%),linear-gradient(145deg,#06162e 0%,#091e3c 48%,#0a2347 100%);color:#eaf3ff}
.admin-nav-rail{position:sticky;top:calc(50vh - 190px);z-index:4;width:66px;height:max-content;padding:10px 8px;border:1px solid rgba(126,175,239,.18);border-radius:24px;background:linear-gradient(160deg,rgba(16,43,79,.83),rgba(8,28,57,.76));box-shadow:0 20px 46px rgba(0,0,0,.24),inset 0 1px 0 rgba(255,255,255,.07);-webkit-backdrop-filter:blur(28px) saturate(145%);backdrop-filter:blur(28px) saturate(145%)}
.admin-rail-brand{width:46px;height:48px;margin-bottom:4px;border:1px solid rgba(130,183,255,.16);border-radius:15px;background:rgba(255,255,255,.07)}
.admin-rail-button,.admin-rail-logout{display:flex;align-items:center;justify-content:center;width:48px;height:46px;border:1px solid transparent;border-radius:14px;background:transparent;color:#9eb8db;cursor:pointer;transition:background .18s ease,color .18s ease,transform .18s ease,box-shadow .18s ease}
.admin-rail-button:hover{transform:translateY(-1px);background:rgba(95,150,230,.16);color:#fff}
.admin-rail-button-active,.admin-rail-button-active:hover{background:linear-gradient(145deg,#2875dd,#20a8c7);color:white;box-shadow:0 8px 18px rgba(24,128,220,.25),inset 0 1px 0 rgba(255,255,255,.20);transform:none}
.admin-rail-logout{color:#ff9baf}
.admin-rail-logout:hover{background:rgba(208,67,103,.15);color:#ffd4dc}
.admin-main-content{width:min(1100px,100%);margin:0 auto;min-width:0}
.admin-page-header{min-height:68px;margin-bottom:2px}
.admin-eyebrow{color:#94afd4;font-size:12px;font-weight:650;letter-spacing:.025em}
.admin-page-title{margin:0;color:#f1f6ff;font-size:clamp(28px,3vw,38px);font-weight:850;letter-spacing:-.055em;line-height:1.1}
.admin-header-actions{flex-shrink:0}
.admin-header-search{width:min(240px,24vw)!important;height:42px!important;border:1px solid rgba(170,200,241,.20)!important;border-radius:14px!important;background:rgba(255,255,255,.075)!important;color:#eff6ff!important;box-shadow:inset 0 1px 0 rgba(255,255,255,.05)!important}
.admin-header-search::placeholder,.admin-console input::placeholder{color:#9bb2d1!important}
.admin-header-avatar{padding:3px;border:1px solid rgba(255,255,255,.20);border-radius:50%;background:linear-gradient(145deg,#3879df,#876df2);box-shadow:0 7px 18px rgba(39,81,161,.28)}
.admin-kpi-grid{grid-template-columns:repeat(4,minmax(0,1fr))!important}
.admin-kpi-card{min-width:0;min-height:92px;border:1px solid rgba(158,194,243,.18)!important;border-radius:20px!important;background:linear-gradient(145deg,rgba(22,51,91,.80),rgba(13,38,72,.72))!important;box-shadow:0 16px 34px rgba(0,0,0,.16),inset 0 1px 0 rgba(255,255,255,.07)!important;-webkit-backdrop-filter:blur(24px) saturate(140%)!important;backdrop-filter:blur(24px) saturate(140%)!important}
.admin-metric-label{color:#9bb2d2;font-size:12px;font-weight:600}
.admin-metric-value{max-width:100%;overflow:hidden;color:#f0f6ff;font-size:23px;font-weight:850;letter-spacing:-.035em;text-overflow:ellipsis;white-space:nowrap}
.admin-overview-middle{grid-template-columns:minmax(0,1.65fr) minmax(340px,1fr)!important}
.admin-console .glass-surface,.admin-console .admin-panel,.admin-console .admin-table-card,.admin-console .admin-verification-panel,.admin-console .admin-verification-row{border:1px solid rgba(149,190,245,.22)!important;border-radius:21px!important;background:linear-gradient(145deg,rgba(18,47,87,.96),rgba(9,29,57,.95))!important;box-shadow:0 18px 42px rgba(0,0,0,.22),inset 0 1px 0 rgba(255,255,255,.07)!important;color:#e8f2ff;-webkit-backdrop-filter:blur(28px) saturate(150%)!important;backdrop-filter:blur(28px) saturate(150%)!important}
.admin-console .glass-surface h1,.admin-console .glass-surface h2,.admin-console .glass-surface h3,.admin-console .glass-surface p{color:#e8f2ff!important}
.admin-console .admin-panel p:not(.admin-panel-title),.admin-console .admin-table-card>p,.admin-console .admin-verification-panel>p{color:#aac0df!important}
.admin-console .glass-surface input{border:1px solid rgba(160,194,235,.18)!important;border-radius:12px!important;background:rgba(4,17,37,.58)!important;color:#f1f6ff!important}
.admin-console .glass-surface input::placeholder{color:#8fa9ca!important}
.admin-panel-title{color:#edf5ff;font-size:18px;font-weight:800;letter-spacing:-.02em}
.admin-panel-subtitle{margin-top:5px;color:#a6bad7;font-size:12px;line-height:1.5}
.admin-panel-note{color:#9eb5d7;font-size:11px;text-align:right}
.admin-sales-total{color:#8bc5ff;font-size:13px;font-weight:750}
.admin-sales-panel{min-height:350px}
.admin-chart-svg{height:232px;margin-top:12px}
.admin-chart-svg svg{display:block;width:100%;height:100%;overflow:visible}
.admin-chart-empty{position:absolute;margin-top:-126px;align-self:center;color:#8da9cd;font-size:12px}
.admin-chart-labels{padding:0 8px}
.admin-chart-day{color:#8da8cb;font-size:10px}
.admin-verification-preview{min-width:0;min-height:350px}
.admin-pending-badge{margin-left:auto;padding:5px 10px;border:1px solid rgba(255,187,94,.22);border-radius:999px;background:rgba(217,143,45,.14);color:#ffd184;font-size:10px;font-weight:750;white-space:nowrap}
.admin-rejection-input{width:100%;height:42px;margin-top:12px;padding:0 13px;border:1px solid rgba(160,194,235,.18)!important;border-radius:12px!important;background:rgba(4,17,37,.58)!important;color:#f1f6ff!important}
.admin-verification-preview-row{gap:9px;min-width:0;padding:11px 10px;border:1px solid rgba(155,191,238,.13);border-radius:15px;background:linear-gradient(120deg,rgba(255,255,255,.075),rgba(255,255,255,.035))}
.admin-seller-avatar{flex-shrink:0;width:36px;height:36px;border-radius:50%;background:linear-gradient(145deg,#3679e7,#856df0);color:#fff}
.admin-seller-name{max-width:160px;overflow:hidden;color:#edf5ff;font-size:12px;font-weight:780;text-overflow:ellipsis;white-space:nowrap}
.admin-seller-meta{max-width:160px;overflow:hidden;color:#91a9c9;font-size:10px;text-overflow:ellipsis;white-space:nowrap}
.admin-verification-actions{flex-shrink:0}
.admin-approve-button,.admin-reject-button{height:34px;padding:0 11px;border:1px solid transparent;border-radius:10px;color:#fff;font-size:11px;font-weight:750;cursor:pointer;transition:filter .15s ease,transform .15s ease}
.admin-approve-button{background:#119d7a;box-shadow:0 5px 12px rgba(17,157,122,.16)}
.admin-reject-button{background:#dc4b60;box-shadow:0 5px 12px rgba(220,75,96,.14)}
.admin-approve-button:hover,.admin-reject-button:hover{filter:brightness(1.12);transform:translateY(-1px)}
.admin-empty-state{display:flex;flex-direction:column;align-items:center;justify-content:center;gap:9px;min-height:140px;margin-top:10px;border:1px dashed rgba(160,194,235,.18);border-radius:15px;color:#86a9d8}
.admin-empty-copy{color:#9db3d2;font-size:12px}
.admin-overview-rankings{grid-template-columns:repeat(2,minmax(0,1fr))!important}
.admin-table-card{min-width:0}
.admin-table-card h2{color:#edf5ff!important}
.admin-table-card .admin-table-shell{border-color:rgba(145,184,233,.16)!important;background:rgba(3,17,37,.35)!important}
.admin-table-head{background:rgba(68,111,169,.16)!important}
.admin-table-head p{color:#9fb8d8!important;font-size:10px!important}
.admin-table-row{border-color:rgba(145,184,233,.12)!important}
.admin-table-row:hover{background:rgba(84,143,216,.10)!important}
.admin-table-row p{color:#dbe9fb!important}
.admin-table-row [style*="color"]{color:#dbe9fb!important}
.admin-verification-row{border:1px solid rgba(145,184,233,.17)!important;border-radius:16px!important;background:linear-gradient(145deg,rgba(21,51,91,.84),rgba(10,31,61,.82))!important;color:#eaf3ff}
.admin-verification-row p{color:#dce9fa!important}
.admin-verification-panel{border-color:rgba(149,190,245,.18)!important}
.admin-section-panel{min-width:0;animation:admin-panel-enter .24s ease both}
.admin-section-panel .admin-table-body{max-height:min(62vh,680px)!important}
.admin-section-panel .admin-table-shell{overflow-x:auto!important}
.admin-console .admin-section-panel .glass-surface{background:linear-gradient(145deg,rgba(16,42,79,.91),rgba(9,29,57,.90))!important}
@keyframes admin-panel-enter{from{opacity:0;transform:translateY(7px)}to{opacity:1;transform:translateY(0)}}
@media(max-width:1000px){.admin-console{gap:22px;padding-right:24px}.admin-overview-middle{grid-template-columns:minmax(0,1fr)!important}.admin-sales-panel,.admin-verification-preview{min-height:0}.admin-verification-preview-row{flex-wrap:wrap}.admin-seller-name,.admin-seller-meta{max-width:220px}}
@media(max-width:700px){.admin-console{grid-template-columns:minmax(0,1fr);gap:15px;padding:14px 12px 28px}.admin-nav-rail{position:relative;top:auto;display:flex;flex-direction:row;width:100%;height:auto;overflow-x:auto;padding:7px;border-radius:18px;scrollbar-width:none}.admin-nav-rail::-webkit-scrollbar{display:none}.admin-rail-brand{flex-shrink:0;width:43px;height:42px;margin:0 3px 0 0}.admin-rail-button,.admin-rail-logout{flex-shrink:0;width:42px;height:42px}.admin-nav-rail>.rt-Box{display:none}.admin-main-content{width:100%}.admin-page-header{align-items:flex-start!important;gap:14px}.admin-page-title{font-size:26px}.admin-header-actions{gap:7px!important}.admin-header-search{width:min(180px,38vw)!important}.admin-kpi-grid{grid-template-columns:repeat(2,minmax(0,1fr))!important}.admin-kpi-card{min-height:78px;padding:12px!important}.admin-metric-value{font-size:20px}.admin-overview-rankings{grid-template-columns:minmax(0,1fr)!important}.admin-table-card{overflow-x:auto}.admin-table-shell{min-width:680px}.admin-verification-actions{margin-left:auto}}
@media(max-width:440px){.admin-header-search{display:none!important}.admin-page-title{font-size:23px}.admin-overview-middle{gap:12px!important}.admin-sales-panel{padding:16px!important}.admin-chart-svg{height:185px}.admin-verification-preview{padding:15px!important}.admin-verification-preview-row{align-items:flex-start!important}.admin-seller-name,.admin-seller-meta{max-width:140px}}
.admin-console{background:radial-gradient(ellipse at 75% 4%,rgba(112,164,231,.16),transparent 40%),linear-gradient(145deg,#edf4ff 0%,#e4efff 52%,#f7faff 100%)!important;color:#173b68!important}
.admin-nav-rail{border-color:rgba(125,162,210,.26)!important;background:linear-gradient(160deg,rgba(255,255,255,.96),rgba(232,242,255,.91))!important;box-shadow:0 20px 46px rgba(27,65,123,.12),inset 0 1px 0 #fff!important}
.admin-rail-brand{border-color:rgba(125,162,210,.2)!important;background:rgba(255,255,255,.82)!important}
.admin-rail-button,.admin-rail-logout{color:#52749f}
.admin-rail-button:hover{background:rgba(63,125,205,.12);color:#173b68}
.admin-rail-button-active,.admin-rail-button-active:hover{background:linear-gradient(145deg,#347bd6,#268db8);color:#fff}
.admin-page-title,.admin-console .glass-surface h1,.admin-console .glass-surface h2,.admin-console .glass-surface h3,.admin-console .glass-surface p{color:#173b68!important}
.admin-console .admin-panel p:not(.admin-panel-title),.admin-console .admin-table-card>p,.admin-console .admin-verification-panel>p{color:#617fa7!important}
.admin-eyebrow,.admin-metric-label,.admin-panel-subtitle,.admin-panel-note,.admin-chart-day,.admin-chart-empty,.admin-empty-copy,.admin-seller-meta{color:#617fa7!important}
.admin-header-search,.admin-console input,.admin-rejection-input{border:1px solid rgba(112,151,202,.34)!important;border-radius:12px!important;background:#fff!important;color:#173b68!important;box-shadow:inset 0 1px 2px rgba(24,62,111,.05),0 3px 10px rgba(34,76,132,.05)!important}
.admin-console input::placeholder{color:#7892b4!important;opacity:1}
.admin-header-search:focus,.admin-console input:focus{border-color:#5a91d4!important;box-shadow:0 0 0 3px rgba(73,132,205,.15)!important;outline:none}
.admin-kpi-card,.admin-console .glass-surface,.admin-console .admin-panel,.admin-console .admin-table-card,.admin-console .admin-verification-panel,.admin-console .admin-verification-row,.admin-console .admin-section-panel .glass-surface{border:1px solid rgba(135,171,218,.34)!important;border-radius:21px!important;background:linear-gradient(145deg,rgba(255,255,255,.97),rgba(231,241,255,.91))!important;box-shadow:0 18px 42px rgba(27,65,123,.11),inset 0 1px 0 #fff!important;color:#173b68!important;-webkit-backdrop-filter:blur(28px) saturate(150%)!important;backdrop-filter:blur(28px) saturate(150%)!important}
.admin-metric-value,.admin-panel-title,.admin-table-card h2,.admin-table-row p{color:#173b68!important}
.admin-sales-total{color:#2877c7!important}
.admin-verification-preview-row{border-color:rgba(125,162,210,.26);background:linear-gradient(120deg,rgba(255,255,255,.9),rgba(226,239,255,.8))}
.admin-empty-state{border-color:rgba(105,148,204,.35);color:#4d7fb8}
.admin-table-card .admin-table-shell,.admin-console .admin-table-shell{border-color:rgba(125,162,210,.32)!important;background:rgba(255,255,255,.78)!important}
.admin-table-head{background:rgba(211,229,252,.82)!important}
.admin-table-head p{color:#617fa7!important}
.admin-table-row{border-color:rgba(125,162,210,.2)!important}
.admin-table-row:hover{background:rgba(87,145,213,.09)!important}
.admin-table-row p,.admin-table-row [style*="color"]{color:#294c77!important}
.admin-verification-row{border-color:rgba(125,162,210,.3)!important;background:linear-gradient(145deg,rgba(255,255,255,.96),rgba(231,241,255,.9))!important;color:#173b68!important}
.admin-verification-row p{color:#294c77!important}
.admin-chart-svg line{stroke:rgba(63,103,158,.2)!important}
.admin-chart-svg path:nth-of-type(1){fill:rgba(71,142,222,.14)!important}
.admin-chart-svg path:nth-of-type(2){stroke:#438bd4!important}
.admin-console{grid-template-columns:266px minmax(0,1fr)!important;gap:clamp(16px,1.3vw,22px)!important;padding:8px 46px 28px 8px!important;background:radial-gradient(ellipse at 74% 2%,rgba(50,116,190,.25),transparent 42%),radial-gradient(ellipse at 12% 90%,rgba(21,102,151,.17),transparent 38%),linear-gradient(145deg,#102b50 0%,#153d69 52%,#0d2b4d 100%)!important;color:#eef5ff!important}
.admin-nav-rail{position:sticky!important;top:8px!important;display:flex!important;flex-direction:column!important;align-items:stretch!important;width:266px!important;height:calc(100vh - 16px)!important;min-height:560px!important;padding:14px 12px!important;border:1px solid rgba(160,194,238,.18)!important;border-radius:22px!important;background:linear-gradient(160deg,rgba(23,58,98,.92),rgba(12,37,69,.9))!important;box-shadow:0 18px 44px rgba(0,0,0,.2),inset 0 1px 0 rgba(255,255,255,.09)!important;-webkit-backdrop-filter:blur(30px) saturate(155%)!important;backdrop-filter:blur(30px) saturate(155%)!important}
.admin-sidebar-brand{min-height:58px;margin-bottom:12px;padding:2px 6px 14px;border-bottom:1px solid rgba(120,158,209,.22)}
.admin-sidebar-brand-name{color:#173b68;font-size:15px;font-weight:850;letter-spacing:.04em}
.admin-sidebar-brand-caption{margin-top:3px;color:#7892b4;font-size:9px;font-weight:750;letter-spacing:.1em}
.admin-nav-section-label{margin:8px 10px 4px;color:#8198b7;font-size:9px;font-weight:800;letter-spacing:.14em}
.admin-nav-item{display:flex!important;align-items:center!important;justify-content:flex-start!important;width:100%!important;min-height:42px;padding:0 11px!important;border:1px solid transparent!important;border-radius:13px!important;background:transparent!important;color:#526f97!important;text-align:left!important;text-decoration:none!important;cursor:pointer;transition:background .18s ease,border-color .18s ease,color .18s ease,transform .18s ease,box-shadow .18s ease}
.admin-nav-item svg{flex-shrink:0;color:#6b87ac}
.admin-nav-item-label{color:inherit;font-size:12px;font-weight:700}
.admin-nav-item:hover{transform:translateX(2px);border-color:rgba(117,158,211,.2)!important;background:rgba(255,255,255,.64)!important;color:#214f86!important}
.admin-nav-item-active,.admin-nav-item-active:hover{border-color:rgba(100,151,216,.25)!important;background:linear-gradient(120deg,rgba(255,255,255,.96),rgba(207,227,252,.82))!important;color:#245ca8!important;box-shadow:0 7px 16px rgba(39,87,151,.10),inset 0 1px 0 #fff!important;transform:none}
.admin-nav-item-active svg{color:#347bd6}
.admin-nav-logout{color:#b24d62!important}
.admin-nav-logout:hover{border-color:rgba(192,91,112,.18)!important;background:rgba(255,237,240,.72)!important;color:#a52d48!important}
.admin-main-content{width:100%!important;max-width:none!important;margin:0!important;min-width:0}
.admin-page-header{min-height:70px;margin:0 0 14px;padding:0 0 10px;border-bottom:1px solid rgba(193,217,247,.2)}
.admin-page-title{color:#173b68!important;font-size:clamp(27px,2.5vw,34px)!important;letter-spacing:-.045em!important}
.admin-header-search{background:rgba(255,255,255,.66)!important}
.admin-header-cta{display:flex;align-items:center;justify-content:center;gap:8px;min-height:40px;padding:0 14px;border:1px solid rgba(255,255,255,.78);border-radius:12px;background:linear-gradient(135deg,#438bd4,#3477c5);box-shadow:0 8px 18px rgba(44,102,171,.18),inset 0 1px 0 rgba(255,255,255,.24);color:#fff;font-size:11px;font-weight:800;white-space:nowrap;cursor:pointer;transition:transform .18s ease,filter .18s ease}
.admin-header-cta:hover{transform:translateY(-1px);filter:brightness(1.05)}
.admin-header-avatar{border-color:rgba(255,255,255,.84);box-shadow:0 6px 16px rgba(39,81,161,.18)}
.admin-overview-layout{display:grid!important;grid-template-columns:minmax(0,1fr) 276px;gap:17px;align-items:start;width:100%}
.admin-overview-primary,.admin-overview-aside{min-width:0}
.admin-overview-aside{position:sticky;top:18px}
.admin-overview-primary .admin-kpi-grid{grid-template-columns:repeat(4,minmax(0,1fr))!important}
.admin-overview-primary .admin-overview-middle{grid-template-columns:minmax(0,1.55fr) minmax(270px,1fr)!important}
.admin-sidebar-card{padding:17px!important}
.admin-sidebar-card h2{color:#173b68!important;font-size:15px!important}
.admin-sidebar-card-subtitle{margin:-4px 0 7px;color:#718bad!important;font-size:11px}
.admin-sidebar-seller-row{min-width:0;margin-top:6px;padding:10px 11px;border:1px solid rgba(104,145,197,.12);border-radius:13px;background:rgba(239,246,255,.72)}
.admin-sidebar-seller-row:last-child{border-bottom:1px solid rgba(104,145,197,.12)}
.admin-sidebar-rank{flex-shrink:0;width:25px;height:25px;border:1px solid rgba(112,157,216,.25);border-radius:50%;background:rgba(219,235,255,.74);color:#3673b9;font-size:10px;font-weight:850}
.admin-sidebar-seller-name{max-width:112px;overflow:hidden;color:#25496f;font-size:10px;font-weight:780;text-overflow:ellipsis;white-space:nowrap}
.admin-sidebar-seller-meta{color:#7b91af;font-size:9px}
.admin-sidebar-seller-revenue{margin-left:auto;color:#245ca8;font-size:10px;font-weight:800;white-space:nowrap}
.admin-sidebar-empty{padding:14px 0;color:#718bad;font-size:11px}
.admin-sidebar-view-all{width:100%;margin-top:9px;padding:8px 10px;border:1px solid rgba(108,153,211,.25);border-radius:10px;background:rgba(233,243,255,.64);color:#2e67a8;font-size:10px;font-weight:800;cursor:pointer;transition:background .18s ease,transform .18s ease}
.admin-sidebar-view-all:hover{transform:translateY(-1px);background:rgba(213,232,255,.88)}
.admin-quick-link{width:100%;padding:9px 7px;border:1px solid transparent;border-radius:12px;background:transparent;text-align:left;cursor:pointer;transition:background .18s ease,border-color .18s ease}
.admin-quick-link:hover{border-color:rgba(114,155,207,.2);background:rgba(255,255,255,.68)}
.admin-quick-link-icon{flex-shrink:0;width:30px;height:30px;border:1px solid rgba(112,157,216,.2);border-radius:10px;background:rgba(218,235,255,.72);color:#3475bb}
.admin-quick-link-title{color:#25496f;font-size:10px;font-weight:780}
.admin-quick-link-subtitle{margin-top:2px;color:#8196b1;font-size:9px}
.admin-quick-link-arrow{margin-left:auto;flex-shrink:0;color:#8298b6}
.admin-sidebar-card .admin-quick-link-icon{background:rgba(218,235,255,.72)}
.admin-sidebar-card .admin-kpi-card{background:rgba(255,255,255,.8)!important}
@media(max-width:1200px){.admin-overview-layout{grid-template-columns:minmax(0,1fr) 248px;gap:13px}.admin-console{grid-template-columns:214px minmax(0,1fr)!important;gap:18px!important;padding-left:8px!important;padding-right:24px!important}.admin-nav-rail{width:214px!important}}
@media(max-width:1000px){.admin-overview-layout{grid-template-columns:minmax(0,1fr)}.admin-overview-aside{position:static;display:grid;grid-template-columns:repeat(2,minmax(0,1fr));align-items:start}.admin-overview-primary .admin-overview-middle{grid-template-columns:minmax(0,1fr)!important}.admin-overview-primary .admin-kpi-grid{grid-template-columns:repeat(2,minmax(0,1fr))!important}}
@media(max-width:760px){.admin-console{grid-template-columns:minmax(0,1fr)!important;gap:13px!important;padding:12px 14px 28px!important}.admin-nav-rail{position:relative!important;top:auto!important;flex-direction:row!important;align-items:center!important;width:100%!important;height:auto!important;min-height:0!important;overflow-x:auto;padding:7px!important;border-radius:17px!important;scrollbar-width:none}.admin-nav-rail::-webkit-scrollbar{display:none}.admin-sidebar-brand{flex-shrink:0;min-height:0;margin:0 5px 0 0;padding:0 8px 0 3px;border:0;border-right:1px solid rgba(120,158,209,.22)}.admin-sidebar-brand>img{width:30px!important;height:30px!important}.admin-sidebar-brand-caption,.admin-nav-section-label,.admin-nav-spacer{display:none!important}.admin-nav-item{flex-shrink:0;width:auto!important;min-height:39px;padding:0 10px!important}.admin-nav-item-label{font-size:10px}.admin-main-content{width:100%!important}.admin-overview-aside{grid-template-columns:minmax(0,1fr)}.admin-page-header{align-items:flex-start!important;gap:12px}.admin-page-title{font-size:25px!important}.admin-header-actions{gap:7px!important}.admin-header-search{width:min(180px,36vw)!important}.admin-header-cta{min-height:38px;padding:0 9px;font-size:10px}.admin-overview-primary .admin-kpi-grid{grid-template-columns:repeat(2,minmax(0,1fr))!important}.admin-overview-primary .admin-overview-middle{grid-template-columns:minmax(0,1fr)!important}.admin-table-card{overflow-x:auto}.admin-table-shell{min-width:620px}}
@media(max-width:440px){.admin-console{padding-right:10px!important;padding-left:10px!important}.admin-sidebar-brand{display:none!important}.admin-nav-item{padding:0 8px!important}.admin-nav-item-label{font-size:9px}.admin-header-search{display:none!important}.admin-page-title{font-size:23px!important}.admin-overview-primary .admin-kpi-grid{gap:9px!important}.admin-kpi-card{min-height:76px;padding:10px!important}.admin-metric-value{font-size:18px}.admin-overview-aside{gap:10px}}
.admin-console{background:radial-gradient(ellipse at 74% 2%,rgba(50,116,190,.25),transparent 42%),radial-gradient(ellipse at 12% 90%,rgba(21,102,151,.17),transparent 38%),linear-gradient(145deg,#102b50 0%,#153d69 52%,#0d2b4d 100%)!important;color:#eef5ff!important}
.admin-nav-rail{border-color:rgba(160,194,238,.18)!important;background:linear-gradient(160deg,rgba(23,58,98,.92),rgba(12,37,69,.9))!important;box-shadow:0 18px 44px rgba(0,0,0,.2),inset 0 1px 0 rgba(255,255,255,.09)!important}
.admin-sidebar-brand{border-bottom-color:rgba(189,215,246,.16)}
.admin-sidebar-brand-name{color:#f0f6ff}
.admin-sidebar-brand-caption,.admin-nav-section-label{color:#94afd1}
.admin-nav-item{color:#c5d6ec!important}
.admin-nav-item svg{color:#a7c0e0}
.admin-nav-item:hover{border-color:rgba(168,204,246,.14)!important;background:rgba(255,255,255,.08)!important;color:#fff!important}
.admin-nav-item-active,.admin-nav-item-active:hover{border-color:rgba(255,255,255,.16)!important;background:linear-gradient(120deg,#347bd6,#268db8)!important;color:#fff!important;box-shadow:0 8px 18px rgba(3,19,43,.2),inset 0 1px 0 rgba(255,255,255,.2)!important}
.admin-nav-item-active svg{color:#fff}
.admin-nav-logout{color:#ffc0cb!important}
.admin-nav-logout:hover{border-color:rgba(255,177,192,.18)!important;background:rgba(187,66,92,.18)!important;color:#fff!important}
.admin-page-title{color:#f3f7ff!important}
.admin-eyebrow{color:#a7bfdf!important}
.admin-page-header{border-bottom-color:rgba(193,217,247,.2)}
.admin-sidebar-brand-name,.admin-sidebar-brand-caption{filter:none}
.admin-console .admin-panel,.admin-console .admin-kpi-card{border-color:rgba(255,255,255,.72)!important;background:linear-gradient(145deg,rgba(255,255,255,.97),rgba(246,250,255,.94))!important;box-shadow:0 16px 38px rgba(0,13,39,.16),inset 0 1px 0 #fff!important;color:#173b68!important}
.admin-overview-layout{grid-template-columns:minmax(0,2fr) minmax(320px,1fr)!important;gap:16px!important}
.admin-overview-primary{gap:16px!important}
.admin-overview-aside{position:static!important;gap:16px!important}
.admin-kpi-grid{grid-template-columns:repeat(4,minmax(0,1fr))!important}
.admin-sales-bars-card{min-height:360px!important;padding:21px 23px 17px!important}
.admin-sales-bars{grid-template-columns:repeat(8,minmax(0,1fr))!important;align-items:end;gap:13px!important;margin-top:16px}
.admin-sales-week{min-width:0;height:100%}
.admin-sales-bar-track{display:flex;align-items:flex-end;justify-content:center;width:100%;height:218px;padding:0 4px;border-bottom:1px solid rgba(86,125,179,.2)}
.admin-sales-bar-fill{min-height:3px;border-radius:10px 10px 0 0;background:linear-gradient(180deg,#88aaff 0%,#79c8d0 100%);box-shadow:0 8px 16px rgba(68,134,208,.16);transition:height .3s ease,filter .2s ease}
.admin-sales-week:hover .admin-sales-bar-fill{filter:saturate(1.15) brightness(1.03)}
.admin-sales-week:last-child .admin-sales-bar-fill{background:linear-gradient(180deg,#4389ff 0%,#15b6a4 100%)}
.admin-sales-week-label{color:#7188ac;font-size:11px;font-weight:650}
.admin-verification-summary{min-height:131px;padding:17px!important}
.admin-verification-summary h2{color:#173b68!important;font-size:16px!important}
.admin-verification-count{color:#173b68;font-size:32px;font-weight:850;letter-spacing:-.04em}
.admin-verification-summary-label{color:#7188ac;font-size:12px}
.admin-verification-review{min-height:36px;padding:0 15px;border:0;border-radius:11px;background:linear-gradient(135deg,#347bff,#3269e8);box-shadow:0 7px 15px rgba(47,104,224,.2);color:white;font-size:11px;font-weight:800;cursor:pointer;transition:filter .18s ease,transform .18s ease}
.admin-verification-review:hover{transform:translateY(-1px);filter:brightness(1.06)}
.admin-sidebar-card,.admin-top-buyers-card{background:linear-gradient(145deg,rgba(255,255,255,.97),rgba(246,250,255,.94))!important}
.admin-sidebar-card-subtitle{color:#7188ac}
.admin-sidebar-seller-row{border-bottom-color:rgba(99,137,190,.15)}
.admin-sidebar-rank{background:linear-gradient(145deg,#4389ff,#16b5a6);border:0;color:#fff}
.admin-sidebar-seller-name,.admin-top-buyer-row .admin-sidebar-seller-name{color:#1d385f;font-size:12px}
.admin-sidebar-seller-meta{color:#7a8eac;font-size:10px}
.admin-sidebar-seller-revenue{color:#18355f;font-size:12px}
.admin-sidebar-view-all{border-color:rgba(84,133,197,.18);background:rgba(235,243,255,.72);color:#2866ad}
.admin-quick-link:hover{border-color:rgba(84,133,197,.16);background:rgba(235,243,255,.62)}
.admin-quick-link-icon{background:rgba(219,234,255,.68);color:#3475bb}
.admin-quick-link-title{color:#1d385f;font-size:11px}
.admin-quick-link-subtitle{color:#7a8eac;font-size:10px}
.admin-quick-link-arrow{color:#55749d}
.admin-top-buyers-card{min-height:160px}
.admin-top-buyer-row{min-height:54px}
.admin-header-cta{min-height:42px}
@media(max-width:1120px){.admin-overview-layout{grid-template-columns:minmax(0,1fr) 300px!important}.admin-kpi-grid{grid-template-columns:repeat(2,minmax(0,1fr))!important}}
@media(max-width:900px){.admin-overview-layout{grid-template-columns:minmax(0,1fr)!important}.admin-overview-aside{display:grid!important;grid-template-columns:repeat(2,minmax(0,1fr))!important;align-items:start}.admin-overview-aside .admin-quick-links-card{grid-column:1/-1}.admin-kpi-grid{grid-template-columns:repeat(2,minmax(0,1fr))!important}}
@media(max-width:760px){.admin-overview-aside{grid-template-columns:minmax(0,1fr)!important}.admin-sales-bars{gap:7px!important}.admin-sales-bar-track{height:170px}.admin-sales-bars-card{min-height:300px!important;padding:17px!important}}
@media(max-width:440px){.admin-kpi-grid{gap:9px!important}.admin-sales-bars{gap:4px!important}.admin-sales-bar-track{height:135px;padding:0 1px}.admin-sales-bars-card{min-height:250px!important}.admin-sidebar-seller-name{max-width:96px}}
@media(prefers-reduced-motion:reduce){.admin-rail-button,.admin-rail-logout,.admin-approve-button,.admin-reject-button,.admin-section-panel{transition:none!important;animation:none!important}}
.storefront-glass{background:linear-gradient(145deg,rgba(255,255,255,.82),rgba(231,241,255,.67))!important;border:1px solid rgba(255,255,255,.88)!important;box-shadow:0 24px 58px rgba(27,65,123,.13),inset 0 1px 0 rgba(255,255,255,.88)!important;-webkit-backdrop-filter:blur(30px) saturate(155%)!important;backdrop-filter:blur(30px) saturate(155%)!important}
.catalog-featured-product{display:grid!important;grid-template-columns:106px minmax(0,1fr) max-content;gap:18px;padding:16px 20px;margin:18px 0 20px;border:1px solid rgba(255,255,255,.84);border-radius:20px;background:linear-gradient(110deg,rgba(161,187,255,.84),rgba(189,223,255,.84) 58%,rgba(180,240,247,.78));box-shadow:0 16px 34px rgba(49,93,163,.14),inset 0 1px 0 rgba(255,255,255,.78);-webkit-backdrop-filter:blur(20px) saturate(145%);backdrop-filter:blur(20px) saturate(145%)}
.catalog-featured-image{width:106px;height:106px;overflow:hidden;border:1px solid rgba(255,255,255,.88);border-radius:17px;background:linear-gradient(145deg,#9b8cff,#b07be9);box-shadow:0 8px 18px rgba(71,61,169,.18),inset 0 1px 0 rgba(255,255,255,.4)}
.catalog-featured-info{min-width:0}
.catalog-featured-name{overflow-wrap:anywhere}
.catalog-featured-label{font-size:11px;font-weight:800;letter-spacing:.04em;color:#245ca8}
.catalog-featured-meta{flex-wrap:wrap;font-size:13px;color:rgba(22,52,95,.72)}
.catalog-featured-actions{min-width:132px}
.catalog-product-card{background:linear-gradient(155deg,rgba(255,255,255,.84),rgba(244,249,255,.64))!important;border:1px solid rgba(255,255,255,.9)!important;border-radius:22px!important;box-shadow:0 14px 34px rgba(28,66,119,.10),inset 0 1px 0 rgba(255,255,255,.92)!important;-webkit-backdrop-filter:blur(24px) saturate(150%);backdrop-filter:blur(24px) saturate(150%);transition:transform .2s ease,box-shadow .2s ease,border-color .2s ease}
.catalog-product-card:hover{border-color:rgba(81,137,209,.58)!important;box-shadow:0 20px 42px rgba(31,78,143,.17),inset 0 1px 0 rgba(255,255,255,.94)!important;transform:translateY(-3px)}
.catalog-image-frame{display:flex!important;align-items:center!important;justify-content:center!important;box-sizing:border-box!important;width:100%!important;height:auto!important;aspect-ratio:1/1;padding:0!important;background:linear-gradient(145deg,rgba(204,228,251,.72),rgba(218,222,255,.58))!important;border:1px solid rgba(255,255,255,.9)!important;border-radius:18px!important;box-shadow:0 12px 24px rgba(34,71,126,.10),inset 0 1px 12px rgba(255,255,255,.7),inset 0 -1px 0 rgba(92,132,188,.12)}
.catalog-sort{background:rgba(255,255,255,.58)!important;border:1px solid rgba(255,255,255,.88)!important;border-radius:14px!important;color:#16345f!important;box-shadow:0 6px 16px rgba(31,67,119,.07);-webkit-backdrop-filter:blur(16px);backdrop-filter:blur(16px)}
.inventory-panel-glass{background:linear-gradient(145deg,rgba(255,255,255,.78),rgba(232,242,255,.62))!important;border:1px solid rgba(255,255,255,.88)!important;box-shadow:0 20px 48px rgba(27,65,123,.12),inset 0 1px 0 rgba(255,255,255,.88)!important;-webkit-backdrop-filter:blur(26px) saturate(150%)!important;backdrop-filter:blur(26px) saturate(150%)!important}
@media(max-width:680px){.catalog-header{align-items:stretch!important;flex-direction:column!important}.catalog-controls{width:100%!important}.catalog-search{flex:1!important;width:auto!important;min-width:0!important}.catalog-summary-row{align-items:flex-start!important;flex-direction:column!important;gap:8px!important}.catalog-featured-product{grid-template-columns:72px minmax(0,1fr)!important;gap:12px!important;padding:12px!important}.catalog-featured-image{width:72px;height:72px}.catalog-featured-info{grid-column:2}.catalog-featured-name{font-size:17px!important}.catalog-featured-meta{font-size:11px}.catalog-featured-actions{grid-column:1/-1;flex-direction:row!important;justify-content:space-between!important;align-items:center!important}.catalog-featured-actions>button{width:132px!important}.catalog-featured-price{font-size:20px!important}.catalog-product-card{padding:10px!important}.catalog-image-frame{height:auto!important;aspect-ratio:1/1}}
.blob{position:fixed;border-radius:50%;filter:blur(105px);opacity:.30;pointer-events:none;z-index:0}
.b1{width:480px;height:480px;background:#8eb6eb;top:-220px;left:-210px}
.b2{width:440px;height:440px;background:#b2c8ee;bottom:-210px;right:-180px}
.b3{display:none}
@keyframes floaty{0%,100%{transform:translate(0,0) scale(1)}33%{transform:translate(70px,45px) scale(1.1)}66%{transform:translate(-45px,80px) scale(.94)}}
@keyframes fadeUp{from{opacity:0;transform:translateY(16px)}to{opacity:1;transform:none}}
.fade-in{animation:fadeUp .32s ease both}
.fade-in-2{animation:fadeUp .32s .06s ease both}
@keyframes bob{0%,100%{transform:translateY(0)}50%{transform:translateY(-12px)}}
.float-a,.float-b{animation:none}
html{scroll-behavior:smooth}
body{font-family:Inter,system-ui,sans-serif;color:#102d59;background:linear-gradient(135deg,#e7effb 0%,#edf3fc 55%,#e5eefb 100%)}
button,input,textarea,select{font:inherit}
button{transition:background-color .18s ease,border-color .18s ease,box-shadow .18s ease,transform .18s ease,color .18s ease}
input,textarea,select{background:rgba(255,255,255,.46)!important;border-color:rgba(105,143,197,.40)!important;-webkit-backdrop-filter:blur(16px);backdrop-filter:blur(16px);transition:border-color .16s ease,box-shadow .16s ease,background-color .16s ease}
input:focus,textarea:focus,select:focus{outline:none!important;border-color:#245ca8!important;box-shadow:0 0 0 3px rgba(36,92,168,.14)!important}
::selection{background:#dbeafe;color:#102d59}
*:focus-visible{outline:2px solid #4a83c7;outline-offset:2px}
@media(max-width:760px){.desktop-only{display:none!important}}
.dashboard-hero{position:relative;isolation:isolate;overflow:hidden;width:100%;min-height:550px;padding:clamp(22px,5vw,70px);border:1px solid rgba(255,255,255,.22);border-radius:38px;background:linear-gradient(112deg,#142f68 0%,#2469b6 58%,#83c8c0 100%);box-shadow:0 28px 74px rgba(11,42,91,.25);animation:dashboard-hero-enter .7s cubic-bezier(.2,.8,.2,1) both}
.dashboard-hero:before{content:"";position:absolute;inset:0;z-index:0;pointer-events:none;background:radial-gradient(ellipse at 47% 4%,rgba(0,221,255,.40),transparent 30%),radial-gradient(ellipse at 4% 95%,rgba(204,45,255,.62),transparent 30%),radial-gradient(ellipse at 94% 95%,rgba(148,230,191,.40),transparent 32%);animation:dashboard-aura 12s ease-in-out infinite alternate}
.dashboard-hero:after{content:"";position:absolute;inset:0;z-index:0;pointer-events:none;background:linear-gradient(135deg,rgba(255,255,255,.08),transparent 30%,transparent 72%,rgba(255,255,255,.08))}
.dashboard-hero-grid{position:relative;z-index:1;grid-template-columns:minmax(0,1.05fr) minmax(0,.95fr)!important;gap:clamp(24px,4vw,56px)!important;align-items:center!important}
.dashboard-hero-copy{position:relative;isolation:isolate;justify-content:center;min-height:420px;padding:clamp(28px,4vw,46px);overflow:hidden;border:1px solid rgba(255,255,255,.38);border-radius:30px;background:radial-gradient(ellipse at 7% 100%,rgba(206,46,255,.82),transparent 34%),linear-gradient(135deg,rgba(37,79,158,.98),rgba(30,111,224,.96) 76%);box-shadow:0 22px 55px rgba(8,28,70,.24),inset 0 1px 0 rgba(255,255,255,.28);animation:dashboard-copy-in .72s .08s cubic-bezier(.2,.8,.2,1) both}
.dashboard-hero-title{white-space:pre-line;text-wrap:balance}
.dashboard-live-pill{padding:8px 14px;border:1px solid rgba(255,255,255,.48);border-radius:999px;background:rgba(255,255,255,.20);color:rgba(255,255,255,.88);box-shadow:inset 0 1px 0 rgba(255,255,255,.22);-webkit-backdrop-filter:blur(14px);backdrop-filter:blur(14px)}
.dashboard-live-dot{width:10px;height:10px;flex-shrink:0;border-radius:50%;background:#56f4b0;box-shadow:0 0 0 4px rgba(86,244,176,.16),0 0 16px rgba(86,244,176,.72);animation:dashboard-live-pulse 1.8s ease-in-out infinite}
.dashboard-hero-buttons{margin-top:8px}
.dashboard-hero-primary,.dashboard-hero-secondary{height:54px!important;padding:0 26px!important;border-radius:17px!important;font-size:15px!important;font-weight:800!important;transition:transform .22s ease,box-shadow .22s ease,background .22s ease!important}
.dashboard-hero-primary{border:1px solid rgba(255,255,255,.96)!important;background:#fff!important;color:#173b70!important;box-shadow:0 12px 25px rgba(9,30,72,.2)!important}
.dashboard-hero-primary:hover{transform:translateY(-3px)!important;box-shadow:0 17px 30px rgba(9,30,72,.28)!important;background:#f1f7ff!important}
.dashboard-hero-secondary{border:1px solid rgba(255,255,255,.42)!important;background:rgba(255,255,255,.18)!important;color:white!important;box-shadow:inset 0 1px 0 rgba(255,255,255,.25)!important;-webkit-backdrop-filter:blur(14px);backdrop-filter:blur(14px)}
.dashboard-hero-secondary:hover{transform:translateY(-3px)!important;background:rgba(255,255,255,.28)!important}
.dashboard-hero-visual{position:relative;min-width:0;padding:20px 0;animation:dashboard-panel-in .78s .16s cubic-bezier(.2,.8,.2,1) both}
.dashboard-stock-panel{position:relative;padding:25px 24px;border:1px solid rgba(255,255,255,.38);border-radius:30px;background:linear-gradient(145deg,rgba(53,166,255,.43),rgba(99,178,255,.27) 58%,rgba(180,244,226,.30));box-shadow:0 22px 52px rgba(5,36,93,.22),inset 0 1px 0 rgba(255,255,255,.32);-webkit-backdrop-filter:blur(22px) saturate(145%);backdrop-filter:blur(22px) saturate(145%)}
.dashboard-stock-list{min-width:0}
.dashboard-stock-row{padding:13px 15px;border:1px solid rgba(255,255,255,.28);border-radius:18px;background:rgba(255,255,255,.11);box-shadow:inset 0 1px 0 rgba(255,255,255,.12);animation:dashboard-row-in .55s both}
.dashboard-stock-row:nth-child(1){animation-delay:.24s}.dashboard-stock-row:nth-child(2){animation-delay:.36s}.dashboard-stock-row:nth-child(3){animation-delay:.48s}
.dashboard-stock-fill{transform:scaleX(0);transform-origin:left center;animation:dashboard-stock-fill .9s .48s cubic-bezier(.2,.8,.2,1) forwards}
.dashboard-order-toast,.dashboard-low-stock-toast{position:absolute;z-index:3;max-width:min(250px,80%);padding:11px 15px;border:1px solid rgba(255,255,255,.42);border-radius:18px;background:rgba(255,255,255,.20);box-shadow:0 12px 28px rgba(5,32,78,.2),inset 0 1px 0 rgba(255,255,255,.30);-webkit-backdrop-filter:blur(18px) saturate(145%);backdrop-filter:blur(18px) saturate(145%);animation:dashboard-toast-float 4s ease-in-out infinite}
.dashboard-order-toast{top:0;right:10px;transform:translateY(-10px)}
.dashboard-low-stock-toast{bottom:0;left:18px;transform:translateY(8px);animation-delay:-1.7s}
@keyframes dashboard-hero-enter{from{opacity:0;transform:translateY(18px) scale(.99)}to{opacity:1;transform:translateY(0) scale(1)}}
@keyframes dashboard-copy-in{from{opacity:0;transform:translateX(-22px)}to{opacity:1;transform:translateX(0)}}
@keyframes dashboard-panel-in{from{opacity:0;transform:translateX(24px)}to{opacity:1;transform:translateX(0)}}
@keyframes dashboard-row-in{from{opacity:0;transform:translateY(10px)}to{opacity:1;transform:translateY(0)}}
@keyframes dashboard-stock-fill{to{transform:scaleX(1)}}
@keyframes dashboard-toast-float{0%,100%{translate:0 0}50%{translate:0 -7px}}
@keyframes dashboard-live-pulse{0%,100%{box-shadow:0 0 0 4px rgba(86,244,176,.16),0 0 14px rgba(86,244,176,.65)}50%{box-shadow:0 0 0 7px rgba(86,244,176,.08),0 0 22px rgba(86,244,176,.9)}}
@keyframes dashboard-aura{from{transform:scale(1);opacity:.82}to{transform:scale(1.09);opacity:1}}
@media(max-width:820px){.dashboard-hero{min-height:0;padding:18px;border-radius:30px}.dashboard-hero-grid{grid-template-columns:minmax(0,1fr)!important;gap:30px!important}.dashboard-hero-copy{min-height:0;padding:clamp(26px,6vw,42px)}.dashboard-hero-visual{padding:30px 0 38px}.dashboard-order-toast{top:4px;right:8px}.dashboard-low-stock-toast{bottom:0;left:12px}}
@media(max-width:520px){.dashboard-hero{padding:12px;border-radius:24px}.dashboard-hero-copy{border-radius:23px;padding:24px 20px}.dashboard-hero-title{font-size:clamp(38px,11vw,52px)!important}.dashboard-hero-buttons{width:100%;gap:9px}.dashboard-hero-primary,.dashboard-hero-secondary{height:48px!important;padding:0 17px!important;font-size:13px!important}.dashboard-stock-panel{padding:19px 15px;border-radius:24px}.dashboard-stock-row{padding:12px}.dashboard-order-toast,.dashboard-low-stock-toast{max-width:84%;padding:9px 12px}.dashboard-order-toast{right:4px}.dashboard-low-stock-toast{left:6px}}
@media(max-width:600px){.fade-in{animation-duration:.2s}}
@media (prefers-reduced-motion:reduce){.blob,.fade-in,.fade-in-2,.float-a,.float-b,.dashboard-hero,.dashboard-hero-copy,.dashboard-hero-visual,.dashboard-live-dot,.dashboard-stock-row,.dashboard-stock-fill,.dashboard-order-toast,.dashboard-low-stock-toast,.dashboard-hero:before{animation:none!important}.product-display-image{transition:none!important}.catalog-product-card:hover .catalog-product-image{transform:none!important}.dashboard-stock-fill{transform:scaleX(1)}}
.support-chat-launcher{animation:support-bounce 2.8s ease-in-out infinite}
@keyframes support-bounce{0%,76%,100%{transform:translateY(0)}82%{transform:translateY(-9px)}88%{transform:translateY(0)}94%{transform:translateY(-4px)}}
@media(prefers-reduced-motion:reduce){.support-chat-launcher{animation:none!important}}
.auth-scene{isolation:isolate;background:#0a2b4a!important}
.auth-scene-image{position:absolute;inset:0;width:100%;height:100%;object-fit:cover;z-index:0;filter:saturate(1.16) contrast(1.12);transform:scale(1.015)}
.auth-scene-wash{position:absolute;inset:0;z-index:0;background:radial-gradient(ellipse at 18% 18%,rgba(117,210,255,.24),transparent 32%),radial-gradient(ellipse at 82% 9%,rgba(74,164,231,.18),transparent 30%),linear-gradient(145deg,transparent 0 43%,rgba(4,24,52,.20) 43% 59%,transparent 59%),linear-gradient(30deg,transparent 0 58%,rgba(6,38,72,.25) 58% 76%,transparent 76%),linear-gradient(105deg,rgba(7,30,63,.54) 0%,rgba(9,47,80,.26) 48%,rgba(3,20,45,.60) 100%),linear-gradient(0deg,rgba(4,20,43,.54),transparent 62%)}
.auth-welcome-scene .auth-scene-image,.auth-account-scene .auth-scene-image{transform:scale(1.035);animation:auth-tech-parallax 28s ease-in-out infinite alternate;transform-origin:center}
.auth-welcome-scene .auth-scene-wash,.auth-account-scene .auth-scene-wash{overflow:hidden;background:radial-gradient(ellipse at 72% 45%,rgba(22,202,255,.14),transparent 34%),radial-gradient(ellipse at 30% 16%,rgba(102,112,255,.20),transparent 36%),linear-gradient(105deg,rgba(5,20,43,.60),rgba(4,22,47,.25) 52%,rgba(3,16,36,.58)),linear-gradient(0deg,rgba(3,14,31,.56),transparent 70%);animation:auth-scene-glow 9s ease-in-out infinite alternate}
.auth-welcome-scene .auth-scene-wash:after,.auth-account-scene .auth-scene-wash:after{content:"";position:absolute;inset:-30% -60%;pointer-events:none;background:linear-gradient(112deg,transparent 42%,rgba(124,229,255,.15) 49%,rgba(197,244,255,.24) 50%,rgba(124,229,255,.12) 51%,transparent 58%);transform:translateX(-35%);animation:auth-light-sweep 12s ease-in-out infinite}
@keyframes auth-tech-parallax{0%{transform:scale(1.035) translate3d(0,0,0);filter:saturate(1.08) contrast(1.1)}50%{transform:scale(1.075) translate3d(-.7%,.35%,0);filter:saturate(1.25) contrast(1.15)}100%{transform:scale(1.045) translate3d(.7%,-.3%,0);filter:saturate(1.16) contrast(1.12)}}
.auth-3d-cube{position:absolute;top:12%;right:7%;z-index:1;width:clamp(140px,18vw,190px);aspect-ratio:1;transform-style:preserve-3d;animation:auth-cube-float 8s ease-in-out infinite;pointer-events:none;filter:drop-shadow(0 26px 26px rgba(2,19,51,.34))}
.auth-cube-face{position:absolute;border:1px solid rgba(211,241,255,.58)}
.auth-cube-front{inset:0;clip-path:polygon(0 28%,73% 48%,73% 100%,0 76%);background:linear-gradient(145deg,#8ec9ff,#427ff1 55%,#3153c7);box-shadow:inset 12px 10px 24px rgba(255,255,255,.25),inset -12px -14px 25px rgba(12,44,142,.40)}
.auth-cube-back,.auth-cube-left,.auth-cube-bottom{display:none}
.auth-cube-right{inset:0;clip-path:polygon(73% 48%,100% 28%,100% 76%,73% 100%);background:linear-gradient(145deg,#3969dc,#102a7e 78%);box-shadow:inset -12px -12px 22px rgba(5,25,82,.35)}
.auth-cube-top{inset:0;clip-path:polygon(0 28%,27% 0,100% 28%,73% 48%);background:linear-gradient(145deg,#e1f6ff,#9dbdff 55%,#6a8ff2);box-shadow:inset 0 8px 18px rgba(255,255,255,.35)}
.auth-glass-orb{position:absolute;z-index:1;width:clamp(42px,8vw,88px);aspect-ratio:1;border:1px solid rgba(217,244,255,.44);border-radius:50%;background:radial-gradient(circle at 32% 26%,rgba(234,250,255,.76),rgba(138,205,245,.28) 38%,rgba(61,131,204,.14) 72%,rgba(227,247,255,.22));box-shadow:inset -8px -10px 20px rgba(10,48,105,.24),inset 5px 5px 16px rgba(255,255,255,.48),0 18px 34px rgba(3,19,52,.24);pointer-events:none;animation:auth-orb-float 7s ease-in-out infinite}
.auth-orb-top{top:14%;right:27%}
.auth-orb-bottom{bottom:19%;right:43%;width:clamp(38px,6vw,68px);animation-delay:-3.2s}
.auth-topbar{position:relative;z-index:2;display:flex;align-items:center;justify-content:space-between;width:min(1320px,100%);margin:0 auto;padding:14px clamp(30px,6vw,76px);border-bottom:1px solid rgba(255,255,255,.10)}
.auth-topbar .auth-nav-link{font-size:11px}
.auth-layout{position:relative;z-index:1;display:grid;grid-template-columns:minmax(0,1fr) clamp(350px,37.8vw,440px);gap:clamp(32px,5vw,64px);align-items:center;width:min(1120px,100%);min-height:calc(100vh - 82px);margin:0 auto;padding:28px clamp(30px,7vw,76px) 28px clamp(30px,6.5vw,76px);box-sizing:border-box}
.auth-register-layout{grid-template-columns:minmax(0,1fr) clamp(350px,37.8vw,440px);gap:clamp(32px,5vw,64px);width:min(1120px,100%);min-height:calc(100vh - 82px);align-items:center!important;padding:20px clamp(30px,7vw,76px) 30px clamp(30px,6.5vw,76px)!important;box-sizing:border-box}
.auth-welcome-layout{position:relative;z-index:2;display:grid;grid-template-columns:minmax(0,1fr) clamp(350px,37.8vw,440px);gap:clamp(32px,5vw,64px);align-items:center;width:min(1120px,100%);min-height:calc(100vh - 82px);margin:0 auto;padding:32px clamp(30px,7vw,76px) 46px clamp(30px,6.5vw,76px)}
.auth-welcome-layout,.auth-layout:not(.auth-register-layout){transform:translateY(-8px)}
.auth-layout:not(.auth-register-layout)>div:first-child{transform:translateY(-42px)}
.auth-glass{position:relative;background:linear-gradient(145deg,rgba(232,246,255,.88),rgba(211,231,247,.76) 54%,rgba(194,218,238,.82));border:1px solid rgba(255,255,255,.94);border-radius:28px;box-shadow:0 38px 110px rgba(2,17,42,.42),0 12px 30px rgba(83,174,238,.16),inset 0 1px 0 rgba(255,255,255,.98),inset 0 -1px 0 rgba(44,95,148,.20);-webkit-backdrop-filter:blur(34px) saturate(165%);backdrop-filter:blur(34px) saturate(165%)}
.auth-welcome-glass{overflow:hidden;padding:22px 24px!important;border-color:rgba(207,239,255,.88)!important;border-radius:25px!important;background:linear-gradient(145deg,rgba(77,143,199,.82),rgba(47,102,159,.78) 50%,rgba(35,71,128,.86))!important;box-shadow:0 44px 100px rgba(1,12,36,.5),0 22px 48px rgba(20,103,198,.24),0 0 48px rgba(66,175,255,.22),inset 0 1px 0 rgba(255,255,255,.7),inset 0 -22px 42px rgba(6,34,82,.22)!important;-webkit-backdrop-filter:blur(30px) saturate(155%)!important;backdrop-filter:blur(30px) saturate(155%)!important;transform-style:preserve-3d;animation:auth-card-glow 7s ease-in-out infinite alternate,auth-depth-float 8s ease-in-out infinite}
.auth-welcome-glass:after{content:"";position:absolute;inset:1px;border-radius:inherit;pointer-events:none;background:linear-gradient(135deg,rgba(255,255,255,.28),transparent 30%,transparent 66%,rgba(190,233,255,.14));box-shadow:inset 0 1px 0 rgba(255,255,255,.48),inset 0 -1px 0 rgba(25,65,123,.22);transform:translateZ(2px)}
.auth-welcome-glass.auth-glass:before{content:none!important;display:none!important}
.auth-welcome-glass>*{position:relative;z-index:1;transform:translateZ(18px)}
.auth-welcome-glass>div:first-child{background:linear-gradient(145deg,rgba(255,255,255,.88),rgba(218,239,255,.72))!important;box-shadow:0 10px 24px rgba(4,32,89,.22),inset 0 1px 0 white!important}
.auth-welcome-glass>p,.auth-welcome-glass h1,.auth-welcome-glass h2{color:#fff!important;text-shadow:0 2px 12px rgba(5,35,86,.18)}
.auth-welcome-glass .welcome-choice{position:relative;overflow:hidden;border-color:rgba(214,238,255,.55)!important;border-radius:17px!important;box-shadow:0 14px 28px rgba(4,22,69,.23),inset 0 1px 0 rgba(255,255,255,.46)!important}
.auth-welcome-glass .welcome-choice:first-child{background:linear-gradient(120deg,#3979f2,#2645bd)!important}
.auth-welcome-glass .welcome-choice:last-child{background:linear-gradient(145deg,rgba(248,253,255,.97),rgba(213,233,251,.94))!important}
.auth-welcome-glass .welcome-choice:last-child p:first-child{color:#173762!important;text-shadow:none}
.auth-welcome-glass .welcome-choice:last-child p:last-child{color:#637b9b!important;text-shadow:none}
.auth-welcome-glass .welcome-choice:hover{box-shadow:0 19px 34px rgba(3,18,58,.32),inset 0 1px 0 rgba(255,255,255,.58)!important}
.auth-welcome-glass .welcome-choice>div>div:first-child{box-shadow:inset 0 1px 0 rgba(255,255,255,.45),0 8px 16px rgba(3,24,67,.16)}
.auth-welcome-glass>div:last-child{color:rgba(240,249,255,.90)!important}
.auth-welcome-mark{width:54px!important;height:54px!important;margin-bottom:12px!important;border-radius:16px!important}
.auth-welcome-kicker{font-size:9px!important;letter-spacing:.13em!important}
.auth-welcome-title{margin-top:4px!important;font-size:26px!important;line-height:1.12!important}
.auth-welcome-subtitle{margin-top:4px!important;font-size:12px!important;line-height:1.45!important}
.auth-welcome-options{margin-top:14px!important}
.auth-welcome-options .welcome-choice{padding:9px 12px!important;border-radius:14px!important;transform-style:preserve-3d}
.auth-welcome-options .welcome-choice>div>div:first-child{width:36px!important;height:36px!important;border-radius:11px!important}
.auth-welcome-options .welcome-choice>div>div:last-child{width:28px!important;height:28px!important}
.auth-welcome-options .welcome-choice p:first-child{font-size:12px!important}
.auth-welcome-options .welcome-choice p:last-child{font-size:10px!important}
.auth-welcome-footnote{margin-top:12px!important}
.auth-feature-pills>div{padding:7px 12px;border:1px solid rgba(220,244,255,.3);border-radius:999px;background:linear-gradient(145deg,rgba(207,238,255,.18),rgba(86,144,195,.12));box-shadow:0 8px 20px rgba(0,10,30,.18),inset 0 1px 0 rgba(255,255,255,.18);-webkit-backdrop-filter:blur(12px);backdrop-filter:blur(12px)}
.auth-welcome-scene .auth-orb-top{display:none}
.auth-welcome-layout:before{content:"";position:absolute;inset:22px 18px;z-index:-1;border:1px solid rgba(51,163,255,.45);box-shadow:0 0 22px rgba(34,150,255,.10),inset 0 0 20px rgba(26,116,209,.07);pointer-events:none;animation:auth-frame-glow 5s ease-in-out infinite alternate}
.auth-orbit-ring{position:absolute;z-index:1;width:clamp(250px,32vw,420px);height:clamp(110px,14vw,184px);border:1px solid rgba(149,225,255,.38);border-radius:50%;box-shadow:0 0 22px rgba(49,168,255,.15),inset 0 0 18px rgba(126,220,255,.08);pointer-events:none;transform:perspective(600px) rotateX(66deg) rotateZ(-18deg);animation:auth-ring-drift 18s linear infinite}
.auth-orbit-ring:after{content:"";position:absolute;top:50%;left:13%;width:7px;height:7px;border-radius:50%;background:#c9faff;box-shadow:0 0 12px 4px rgba(80,216,255,.66)}
.auth-orbit-ring-one{top:20%;right:1%}
.auth-orbit-ring-two{right:12%;bottom:14%;width:clamp(180px,23vw,300px);height:clamp(82px,10vw,130px);opacity:.6;animation-duration:24s;animation-direction:reverse}
.auth-welcome-scene .auth-3d-cube{top:6.5%;right:1%;width:clamp(145px,16vw,176px);opacity:.94}
.auth-account-scene .auth-3d-cube{top:4%;right:2%;opacity:.9;scale:1}
.auth-account-scene .auth-glass-orb{opacity:.72}
.auth-tech-float{position:absolute;z-index:1;display:flex;align-items:center;justify-content:center;width:52px;height:52px;border:1px solid rgba(201,239,255,.48);border-radius:16px;background:linear-gradient(145deg,rgba(205,241,255,.34),rgba(60,108,159,.20) 58%,rgba(12,40,87,.30));box-shadow:inset 2px 2px 5px rgba(255,255,255,.20),inset -5px -7px 12px rgba(5,23,61,.26),0 18px 32px rgba(1,14,36,.38),0 0 20px rgba(80,193,255,.12);-webkit-backdrop-filter:blur(15px);backdrop-filter:blur(15px);pointer-events:none;transform:perspective(500px) rotateX(12deg) rotateY(-15deg) rotateZ(-7deg);animation:auth-token-float 7s ease-in-out infinite}
.auth-tech-float svg{filter:drop-shadow(0 2px 5px rgba(99,228,255,.5))}
.auth-tech-float-cpu{top:11%;left:59.5%;transform:rotate(-8deg)}
.auth-tech-float-code{top:47%;right:4%;animation-delay:-2.2s}
.auth-tech-float-wifi{bottom:10%;left:4%;animation-delay:-4.1s}
.auth-tech-float-data{bottom:5%;left:43%;animation-delay:-1.3s}
.auth-account-scene .auth-glass:not(.auth-welcome-glass){border-color:rgba(202,235,255,.72);background:linear-gradient(145deg,rgba(64,132,195,.88),rgba(32,83,145,.86) 54%,rgba(23,56,108,.9));box-shadow:0 44px 104px rgba(0,8,27,.52),0 18px 44px rgba(22,121,217,.22),0 0 42px rgba(61,171,255,.20),inset 0 1px 0 rgba(255,255,255,.5);transform:perspective(1400px) rotateY(-4deg) rotateX(1deg) translateZ(18px);transform-style:preserve-3d;animation:auth-card-glow 7s ease-in-out infinite alternate,auth-depth-float 8s ease-in-out infinite}
.auth-account-scene .auth-register-header h1,.auth-account-scene .auth-register-header h2,.auth-account-scene .auth-register-welcome-title{color:#fff!important}
.auth-account-scene .auth-register-header p,.auth-account-scene .auth-register-welcome-subtitle,.auth-account-scene .auth-glass .auth-register-grid>div>p{color:rgba(239,248,255,.82)!important}
.auth-account-scene .auth-register-tabs{background:rgba(6,27,59,.38)!important;border-color:rgba(214,239,255,.28)!important}
.auth-account-scene .auth-register-tabs>button:not([data-state="active"]){color:rgba(239,248,255,.84)!important}
.auth-account-scene .auth-register-footer{background:linear-gradient(180deg,rgba(19,58,105,.48),rgba(10,36,77,.76))!important;border-top-color:rgba(214,239,255,.32)!important}
.auth-account-scene .auth-glass:before{background:linear-gradient(90deg,#c3efff,#6de1ff,#b7baff);box-shadow:0 2px 12px rgba(83,211,255,.40)}
.auth-account-scene .auth-glass h1,.auth-account-scene .auth-glass h2{color:#fff!important}
.auth-account-scene .auth-glass p{color:rgba(239,248,255,.84)!important}
.auth-register-card{max-height:none;overflow:visible;padding:16px 18px 0!important;border-radius:18px!important}
.auth-register-card .auth-register-grid{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:8px 14px;width:100%}
.auth-register-card .auth-register-grid>*{min-width:0}
.auth-register-card .auth-register-full{grid-column:1/-1}
.auth-register-card .auth-field-label{margin-bottom:3px!important;font-size:9px!important;line-height:1.2!important;letter-spacing:.07em!important}
.auth-register-card input{height:34px!important;font-size:12px!important}
.auth-register-card .auth-register-grid>div>p{font-size:9px!important;line-height:1.2!important;margin:0 0 3px!important;letter-spacing:.07em!important}
.auth-register-card .rt-TextFieldRoot{height:34px!important;min-height:34px!important}
.auth-register-card .rt-TextFieldSlot svg{width:14px!important;height:14px!important}
.auth-register-card .auth-phone-field>p{font-size:9px!important;line-height:1.2!important;margin:0 0 3px!important;letter-spacing:.07em!important}
.auth-register-card .auth-phone-field>p:last-child{font-size:10px!important;line-height:1.4!important;margin:6px 0 0!important;letter-spacing:0!important;color:#35577b!important}
.auth-register-card .auth-phone-field p{line-height:1.2!important}
.auth-register-card .auth-register-form{gap:7px!important}
.auth-register-card .auth-type-toggle>div{height:30px!important;padding:0 11px!important}
.auth-register-card .auth-type-toggle>div svg{width:14px!important;height:14px!important}
.auth-register-card .auth-type-toggle>div p{font-size:10px!important}
.auth-register-card .auth-verification-toggle>button{height:42px!important;padding:3px 7px!important}
.auth-account-scene .auth-register-card .auth-verification-toggle>button p{font-size:12px!important;font-weight:800!important;color:#111827!important;line-height:1.15!important;white-space:normal!important;text-align:center;min-width:0}
.auth-account-scene .auth-register-card .auth-verification-toggle>button svg{color:#111827!important;flex-shrink:0}
.auth-register-card .auth-generated-code{min-height:32px}
.auth-register-card .auth-generated-code p{font-family:ui-monospace,SFMono-Regular,Consolas,monospace!important;overflow-wrap:anywhere}
.auth-register-card .auth-register-welcome-title{font-size:20px!important;line-height:1.2!important}
.auth-register-card .auth-register-title{font-size:18px!important;line-height:1.2!important}
.auth-register-card .auth-register-welcome-subtitle,.auth-register-card .auth-register-subtitle{font-size:10px!important;line-height:1.35!important}
.auth-register-card .auth-register-tabs{height:34px!important}
.auth-register-card .auth-register-tabs>button{height:28px!important;padding:0 10px!important;font-size:10px!important}
.auth-register-card.auth-glass:before{content:none!important;display:none!important}
.auth-register-card .auth-register-footer{width:calc(100% + 36px);box-sizing:border-box;margin:10px -18px 0;padding:8px 18px 10px;background:linear-gradient(180deg,rgba(239,248,255,.55),rgba(213,230,245,.82));border-top:1px solid rgba(255,255,255,.64);border-radius:0 0 16px 16px}
.auth-hero-title{font-size:clamp(42px,5.7vw,72px);line-height:1.02;letter-spacing:-.055em;font-weight:800;color:#fff;text-shadow:0 5px 34px rgba(1,17,42,.46)}
.auth-hero-copy{max-width:440px;color:rgba(255,255,255,.88);font-size:15px;line-height:1.55}
.auth-eyebrow{display:flex;align-items:center;gap:10px;color:#f8dfb7;font-size:12px;font-weight:800;letter-spacing:.16em;text-transform:uppercase}
.auth-eyebrow:before{content:"";width:28px;height:1px;background:#f8dfb7}
.auth-nav-link{color:rgba(255,255,255,.84);font-size:13px;font-weight:600;text-decoration:none}
.auth-nav-link:hover{color:#fff}
.welcome-choice{transition:transform .18s ease,box-shadow .18s ease,background .18s ease!important}
.welcome-choice:hover{transform:perspective(900px) translateY(-4px) rotateX(3deg) translateZ(8px)!important}
@media(hover:hover) and (min-width:901px){.auth-glass{transform:perspective(1500px) rotateY(-1deg);transition:transform .45s cubic-bezier(.2,.8,.2,1),box-shadow .45s ease}.auth-glass:hover{transform:perspective(1500px) rotateY(0deg) translateY(-3px) translateZ(16px);box-shadow:0 46px 120px rgba(2,17,42,.48),0 16px 36px rgba(83,174,238,.20),inset 0 1px 0 rgba(255,255,255,.98)}.auth-account-scene .auth-glass:not(.auth-welcome-glass):hover{transform:perspective(1400px) rotateY(0deg) rotateX(0deg) translateY(-4px) translateZ(28px)}.auth-welcome-glass{transform:perspective(1300px) rotateY(-6deg) rotateX(2deg) translateZ(20px)!important;transition:transform .5s cubic-bezier(.2,.8,.2,1),box-shadow .5s ease}.auth-welcome-glass:hover{transform:perspective(1300px) rotateY(-2deg) rotateX(0deg) translateY(-5px) translateZ(38px)!important;box-shadow:0 58px 125px rgba(0,8,27,.58),0 22px 58px rgba(83,174,238,.3),inset 0 1px 0 rgba(255,255,255,.72)!important}}
.auth-glass:before{content:"";display:block;width:54px;height:4px;margin:-8px 0 18px;border-radius:999px;background:linear-gradient(90deg,#123c7d,#62b7ef,#d4f2ff);box-shadow:0 2px 9px rgba(36,92,168,.28)}
@keyframes auth-cube-float{0%,100%{transform:perspective(900px) rotateX(5deg) rotateY(-8deg) rotateZ(-7deg) translateY(0) scale(1)}50%{transform:perspective(900px) rotateX(-2deg) rotateY(7deg) rotateZ(-2deg) translateY(-16px) scale(1.045)}}
@keyframes auth-orb-float{0%,100%{transform:translate3d(0,0,0)}50%{transform:translate3d(0,-12px,8px)}}
@keyframes auth-token-float{0%,100%{translate:0 0}50%{translate:0 -11px}}
@keyframes auth-depth-float{0%,100%{translate:0 0 0}50%{translate:0 -6px 8px}}
@keyframes auth-ring-drift{from{rotate:0deg}to{rotate:360deg}}
@keyframes auth-light-sweep{0%,42%{transform:translateX(-42%);opacity:0}55%{opacity:.7}100%{transform:translateX(42%);opacity:0}}
@keyframes auth-card-glow{from{box-shadow:0 34px 90px rgba(1,18,47,.40),0 0 26px rgba(66,175,255,.14),inset 0 1px 0 rgba(255,255,255,.54),inset 0 -18px 35px rgba(6,34,82,.18)}to{box-shadow:0 38px 96px rgba(1,18,47,.48),0 0 42px rgba(66,175,255,.26),inset 0 1px 0 rgba(255,255,255,.62),inset 0 -18px 35px rgba(6,34,82,.18)}}
@keyframes auth-frame-glow{from{opacity:.52;box-shadow:0 0 14px rgba(34,150,255,.08),inset 0 0 12px rgba(26,116,209,.04)}to{opacity:1;box-shadow:0 0 26px rgba(34,150,255,.22),inset 0 0 24px rgba(26,116,209,.11)}}
@keyframes terms-agree-pop{0%{transform:scale(.94);box-shadow:0 0 0 0 rgba(37,99,235,0)}65%{transform:scale(1.06);box-shadow:0 0 0 5px rgba(37,99,235,.2)}100%{transform:scale(1.02);box-shadow:0 0 0 4px rgba(37,99,235,.16)}}
.terms-agree-locked{opacity:.45!important;cursor:not-allowed!important;pointer-events:none!important;filter:none!important}
.terms-agree-ready{animation:terms-agree-pop .45s cubic-bezier(.2,.8,.2,1) both;opacity:1!important;pointer-events:auto!important;box-shadow:0 0 0 4px rgba(37,99,235,.16),0 8px 22px rgba(37,99,235,.28)!important;transform:translateY(-2px) scale(1.02)!important}
@keyframes auth-scene-glow{from{filter:brightness(.92) saturate(1)}to{filter:brightness(1.12) saturate(1.14)}}
@media(prefers-reduced-motion:reduce){.auth-3d-cube,.auth-glass-orb,.auth-tech-float,.auth-orbit-ring,.auth-welcome-glass,.auth-account-scene .auth-glass:not(.auth-welcome-glass),.auth-welcome-scene .auth-scene-image,.auth-account-scene .auth-scene-image,.auth-welcome-scene .auth-scene-wash,.auth-account-scene .auth-scene-wash,.auth-welcome-layout:before{animation:none!important}.auth-glass,.auth-glass:hover,.welcome-choice:hover{transition:none!important;transform:none!important}.auth-welcome-scene .auth-scene-image,.auth-account-scene .auth-scene-image{transform:scale(1.02)}.auth-3d-cube{transform:perspective(900px) rotateZ(-7deg)}}
@media(max-width:900px){.auth-register-layout{display:grid!important;grid-template-columns:minmax(0,1fr)!important;gap:0!important;width:min(560px,100%)!important;max-width:560px!important;min-height:unset!important;margin:0 auto!important;padding:20px 18px 36px!important}.auth-register-layout>div:first-child{display:none!important}.auth-register-card{width:100%!important;max-height:none!important;overflow:visible!important;padding:12px 18px 0!important}.auth-register-card .auth-register-grid{grid-template-columns:repeat(2,minmax(0,1fr))!important}.auth-register-card .auth-register-footer{width:calc(100% + 36px);margin-left:-18px;margin-right:-18px;padding-left:18px;padding-right:18px}}
@media(max-width:800px){.auth-layout,.auth-welcome-layout{grid-template-columns:minmax(0,1fr);gap:24px;min-height:unset;padding:28px 22px 48px}.auth-layout{max-width:560px}.auth-welcome-layout{max-width:620px}.auth-welcome-layout,.auth-layout:not(.auth-register-layout){transform:none}.auth-layout:not(.auth-register-layout)>div:first-child{transform:none}.auth-tech-float{display:none}.auth-register-card{max-height:none!important;overflow:visible;padding:14px 18px 0!important}.auth-register-card .auth-register-grid{grid-template-columns:minmax(0,1fr)!important}.auth-register-card .auth-register-full{grid-column:auto}.auth-register-card .auth-register-footer{margin-left:-18px;margin-right:-18px;padding-left:18px;padding-right:18px}.auth-hero-title{font-size:clamp(38px,9vw,58px)}}
@media(max-width:800px){.auth-orbit-ring{opacity:.42}.auth-orbit-ring-one{right:-22%}.auth-orbit-ring-two{right:-12%;bottom:6%}}
@media(max-width:520px){body{overflow-x:hidden}.auth-topbar{padding:14px 16px}.auth-topbar>div:last-child>a:first-child{display:none!important}.auth-layout,.auth-register-layout,.auth-welcome-layout{padding:16px 12px 28px}.auth-welcome-layout{display:flex;flex-direction:column;justify-content:center}.auth-welcome-layout>div:first-child{display:none}.auth-glass{border-radius:22px;box-shadow:0 18px 55px rgba(5,24,39,.32)}.auth-layout,.auth-register-layout{display:flex;flex-direction:column;justify-content:flex-start}.auth-layout>div:first-child,.auth-register-layout>div:first-child{display:none}.auth-register-card{padding:12px 14px 0!important}.auth-register-card .auth-register-footer{width:calc(100% + 28px);margin-left:-14px;margin-right:-14px;padding-left:14px;padding-right:14px}.auth-3d-cube{top:12%;right:-7%;opacity:.24}.auth-glass-orb{opacity:.32}.auth-hero-title{font-size:clamp(34px,10vw,48px)}.auth-nav-link{font-size:12px}}
/* Shared dark-blue, white-glass theme. Keep each page's existing layout intact. */
html{scroll-behavior:auto!important}
*,*::before,*::after{animation:none!important;transition:none!important;scroll-behavior:auto!important}
body{background:#eaf1fb!important;color:#102d59}
.bg-decor{background-color:#eaf1fb!important;background-image:linear-gradient(rgba(54,99,160,.055) 1px,transparent 1px),linear-gradient(90deg,rgba(54,99,160,.055) 1px,transparent 1px),radial-gradient(ellipse at 82% 4%,rgba(83,139,220,.25),transparent 38%),linear-gradient(135deg,#f9fbff 0%,#e8f0fc 54%,#dce8f8 100%)!important;background-size:36px 36px,36px 36px,auto,auto!important}
.blob{opacity:.12!important;filter:blur(110px)}
.glass-surface,.storefront-glass,.inventory-panel-glass,.settings-profile-summary,.settings-form-card,.settings-route-content .glass-surface,.profile-delivery-card,.profile-contact-card,.catalog-product-card,.catalog-featured-product,.admin-kpi-card,.admin-console .admin-panel,.admin-console .admin-table-card,.admin-console .admin-verification-panel,.admin-console .admin-verification-row,.admin-sidebar-card,.admin-top-buyers-card,.admin-sales-bars-card,.admin-verification-summary,.seller-inventory-card,.seller-add-form-card,.seller-stat-card{border:1px solid rgba(255,255,255,.84)!important;border-radius:20px!important;background:linear-gradient(145deg,rgba(255,255,255,.88),rgba(235,243,255,.73))!important;box-shadow:0 18px 42px rgba(26,61,112,.12),inset 0 1px 0 rgba(255,255,255,.96)!important;color:#173b68!important;-webkit-backdrop-filter:blur(26px) saturate(150%)!important;backdrop-filter:blur(26px) saturate(150%)!important}
.glass-surface p,.glass-surface h1,.glass-surface h2,.glass-surface h3,.glass-surface h4,.storefront-glass p,.storefront-glass h1,.storefront-glass h2,.storefront-glass h3,.seller-inventory-card p,.seller-inventory-card h1,.seller-inventory-card h2,.seller-inventory-card h3{color:#173b68!important}
.glass-surface button p{color:inherit!important}
input,textarea,select{background:rgba(255,255,255,.88)!important;border-color:rgba(73,112,167,.30)!important;color:#173b68!important;box-shadow:inset 0 1px 2px rgba(30,65,112,.05)!important}
input::placeholder,textarea::placeholder{color:#6e83a1!important;opacity:1}
.portfolio-nav-rail,.admin-nav-rail,.profile-page-rail{border:1px solid rgba(255,255,255,.22)!important;background:linear-gradient(155deg,rgba(17,48,91,.96),rgba(8,29,60,.94))!important;box-shadow:0 18px 42px rgba(14,39,78,.24),inset 0 1px 0 rgba(255,255,255,.16)!important;-webkit-backdrop-filter:blur(28px) saturate(145%)!important;backdrop-filter:blur(28px) saturate(145%)!important}
.portfolio-name-vertical,.portfolio-name-button,.portfolio-nav-rail button,.admin-nav-item,.admin-sidebar-brand-name,.admin-nav-section-label{color:#f5f8ff!important}
.portfolio-name-button{border-color:rgba(255,255,255,.18)!important;background:rgba(255,255,255,.08)!important}
.portfolio-name-vertical{color:#fff!important}
.portfolio-sidebar-drawer,.settings-topbar,.settings-save-bar{border:1px solid rgba(255,255,255,.86)!important;background:linear-gradient(145deg,rgba(255,255,255,.92),rgba(232,241,253,.82))!important;box-shadow:0 20px 48px rgba(20,54,102,.16),inset 0 1px 0 #fff!important;-webkit-backdrop-filter:blur(30px) saturate(155%)!important;backdrop-filter:blur(30px) saturate(155%)!important}
.portfolio-sidebar-link-active,.portfolio-sidebar-link-active:hover,.settings-tab-active,.settings-tab-active:hover{background:linear-gradient(135deg,#173b68,#245ca8)!important;color:#fff!important;border-color:rgba(255,255,255,.3)!important}
.portfolio-sidebar-link-active svg,.settings-tab-active svg{color:#fff!important}
.portfolio-account-card,.seller-nav-item-active,.seller-nav-item-active:hover{background:linear-gradient(135deg,#173b68,#245ca8)!important;color:#fff!important}
.seller-sidebar{border:1px solid rgba(255,255,255,.88)!important;background:linear-gradient(145deg,rgba(255,255,255,.88),rgba(229,239,253,.74))!important;box-shadow:0 16px 38px rgba(26,61,112,.13),inset 0 1px 0 #fff!important;-webkit-backdrop-filter:blur(26px) saturate(150%)!important;backdrop-filter:blur(26px) saturate(150%)!important}
.seller-page-title,.profile-page-title,.admin-page-title{color:#173b68!important}
.seller-eyebrow,.profile-role-badge{color:#245ca8}
.seller-nav-item-active svg{color:#fff!important}
.admin-console{background-image:linear-gradient(rgba(54,99,160,.055) 1px,transparent 1px),linear-gradient(90deg,rgba(54,99,160,.055) 1px,transparent 1px),radial-gradient(ellipse at 82% 4%,rgba(83,139,220,.23),transparent 38%),linear-gradient(135deg,#f9fbff 0%,#e8f0fc 54%,#dce8f8 100%)!important;background-color:#eaf1fb!important;color:#173b68!important}
.admin-nav-rail{color:#fff!important}
.admin-nav-item{color:#dce9fa!important}
.admin-nav-item-active,.admin-nav-item-active:hover{background:linear-gradient(135deg,#347bd6,#245ca8)!important;color:#fff!important}
.admin-page-title,.admin-console .glass-surface h1,.admin-console .glass-surface h2,.admin-console .glass-surface h3,.admin-console .glass-surface p,.admin-panel-title,.admin-metric-value,.admin-table-row p{color:#173b68!important}
.admin-panel-subtitle,.admin-panel-note,.admin-eyebrow,.admin-metric-label,.admin-chart-day,.admin-seller-meta{color:#617b9c!important}
.dashboard-hero{border-color:rgba(255,255,255,.72)!important;background:linear-gradient(120deg,#102b53 0%,#173b68 58%,#2d68ad 100%)!important;box-shadow:0 24px 58px rgba(16,45,89,.2)!important}
.dashboard-hero:before{display:none!important}
.dashboard-hero-copy{border-color:rgba(255,255,255,.3)!important;background:linear-gradient(145deg,rgba(27,65,119,.84),rgba(16,45,89,.76))!important;box-shadow:0 18px 40px rgba(5,24,57,.2),inset 0 1px 0 rgba(255,255,255,.18)!important}
.dashboard-stock-panel,.dashboard-stock-row,.dashboard-order-toast,.dashboard-low-stock-toast{border-color:rgba(255,255,255,.56)!important;background:linear-gradient(145deg,rgba(255,255,255,.88),rgba(225,237,253,.74))!important;color:#173b68!important;box-shadow:0 14px 32px rgba(15,46,91,.14),inset 0 1px 0 #fff!important;-webkit-backdrop-filter:blur(24px) saturate(150%)!important;backdrop-filter:blur(24px) saturate(150%)!important}
.dashboard-stock-row p,.dashboard-order-toast p,.dashboard-low-stock-toast p{color:#173b68!important}
.dashboard-stock-fill{transform:scaleX(1)!important}
.catalog-featured-product{background:linear-gradient(120deg,rgba(255,255,255,.92),rgba(220,234,252,.82))!important}
.catalog-featured-image{background:linear-gradient(145deg,#244f87,#347bd6)!important}
.auth-scene{background:#eaf1fb!important}
.auth-scene-image{opacity:.08!important;filter:grayscale(.5) saturate(.72)!important}
.auth-scene-wash{background-image:linear-gradient(rgba(54,99,160,.06) 1px,transparent 1px),linear-gradient(90deg,rgba(54,99,160,.06) 1px,transparent 1px),radial-gradient(ellipse at 82% 4%,rgba(83,139,220,.24),transparent 38%),linear-gradient(135deg,#f9fbff 0%,#e8f0fc 54%,#dce8f8 100%)!important;background-size:36px 36px,36px 36px,auto,auto!important}
.auth-scene-wash:after{display:none!important}
.auth-topbar>div:first-child p,.auth-topbar .auth-nav-link{color:#173b68!important}
.auth-welcome-scene .auth-hero-title,.auth-account-scene .auth-hero-title{color:#112f61!important;text-shadow:0 2px 14px rgba(255,255,255,.55)!important}
.auth-welcome-scene .auth-hero-copy,.auth-account-scene .auth-hero-copy{color:#526f98!important}
.auth-welcome-scene .auth-eyebrow,.auth-account-scene .auth-eyebrow{color:#245ca8!important}
.auth-welcome-scene .auth-welcome-kicker{color:#245ca8!important}
.auth-account-scene .auth-glass:not(.auth-welcome-glass),.auth-welcome-glass{border-color:rgba(255,255,255,.92)!important;background:linear-gradient(145deg,rgba(255,255,255,.92),rgba(230,240,254,.78))!important;box-shadow:0 24px 58px rgba(21,58,108,.18),inset 0 1px 0 #fff!important;color:#173b68!important;-webkit-backdrop-filter:blur(30px) saturate(155%)!important;backdrop-filter:blur(30px) saturate(155%)!important}
.auth-account-scene .auth-register-tabs{border-color:rgba(100,135,182,.24)!important;background:rgba(212,228,249,.70)!important}
.auth-account-scene .auth-register-tabs>button.auth-mode-tab-active{border-color:rgba(255,255,255,.64)!important;background:linear-gradient(135deg,#173b68,#245ca8)!important;color:#fff!important}
.auth-account-scene .auth-register-tabs>button.auth-mode-tab-inactive{border-color:rgba(95,128,171,.2)!important;background:rgba(255,255,255,.90)!important;color:#173b68!important}
.auth-register-tabs .auth-mode-tab-inactive{border:1px solid rgba(95,128,171,.2)!important;background:rgba(255,255,255,.78)!important;color:#173b68!important}
.auth-register-tabs .auth-mode-tab-active{border:1px solid rgba(255,255,255,.6)!important;background:linear-gradient(135deg,#173b68,#245ca8)!important;color:#fff!important}
.auth-account-scene .auth-glass h1,.auth-account-scene .auth-glass h2,.auth-account-scene .auth-glass p,.auth-welcome-glass h1,.auth-welcome-glass h2,.auth-welcome-glass p{color:#173b68!important;text-shadow:none!important}
.auth-account-scene .auth-register-welcome-subtitle,.auth-account-scene .auth-glass .auth-register-grid>div>p{color:#536b8a!important}
.auth-welcome-glass .welcome-choice:first-child p{color:#fff!important;text-shadow:none!important}
.auth-welcome-glass .welcome-choice:last-child{background:rgba(255,255,255,.94)!important}
.auth-feature-pills>div{border-color:rgba(63,104,161,.22)!important;background:rgba(255,255,255,.78)!important;box-shadow:0 6px 16px rgba(23,59,104,.08),inset 0 1px 0 #fff!important}
.auth-feature-pills>div p,.auth-feature-pills>div svg{color:#173b68!important}
"""


def decor() -> rx.Component:
    return rx.fragment(rx.el.style(CSS), rx.box(class_name="bg-decor"),
                       rx.box(class_name="blob b1"), rx.box(class_name="blob b2"), rx.box(class_name="blob b3"))


TERMS = [
    ("1. Acceptance of Terms", "By creating an account or signing in to Invento you agree to these Terms & Conditions. If you do not agree, please decline and log out; you will not be able to use the system."),
    ("2. Your Account", "You are responsible for keeping your username and password confidential and for all activity under your account. Notify the administrator immediately if you suspect unauthorised use."),
    ("3. Roles and Access", "Invento uses role-based access control. Administrators monitor sellers, buyers and orders, and verify new sellers. Sellers post and manage their own products once verified. Customers may browse the storefront, manage a cart and place orders. Attempting to access features outside your role is not permitted."),
    ("4. Orders and Stock", "Submitting an order reduces stock levels immediately. Orders are limited to the quantity currently in stock, and quantities shown are updated live and may change without notice."),
    ("5. Pricing and Payment", "All prices are shown in Philippine Pesos (PHP) and may be changed by the posting seller at any time. The price at the moment an order is submitted is the price that applies to that order."),
    ("6. Personal Information", "We store the details you provide, such as your name, contact information, delivery address and profile photo, only to operate the service. You can review and update this information from your Profile page at any time."),
    ("7. Acceptable Use", "You agree not to misuse the system, attempt to bypass security, upload unlawful or offensive images, or interfere with other users. Accounts that break these rules may be suspended."),
    ("8. Data Accuracy", "Sellers are responsible for keeping product names, prices and stock counts accurate. Invento is a functional assessment preview, and displayed data is for demonstration purposes."),
    ("9. Availability", "We aim to keep the system available but do not guarantee uninterrupted access. Maintenance, updates or restarts may reset temporary data held in memory."),
    ("10. Limitation of Liability", "To the fullest extent permitted by law, Invento and its developers are not liable for indirect or consequential losses arising from the use of this system."),
    ("11. Changes to These Terms", "These Terms may be updated from time to time. Continued use of Invento after changes are published means you accept the updated Terms."),
    ("12. Contact", "For questions about these Terms or your account, please contact your system administrator."),
]

TERMS_SETUP_JS = """(() => {
    let read = false;
    let attempts = 0;
    const setup = () => {
        const box = Array.from(document.querySelectorAll('[id="terms-box"]')).find((element) => {
            const rect = element.getBoundingClientRect();
            return rect.width > 0 && rect.height > 0;
        });
        const button = document.getElementById("terms-agree-button");
        const status = document.getElementById("terms-status-text");
        const icon = document.getElementById("terms-scroll-icon");
        if (!box || !button || !status) {
            if (attempts++ < 20) window.setTimeout(setup, 50);
            return;
        }
        const update = () => {
            if (!read && Math.ceil(box.scrollTop + box.clientHeight) >= box.scrollHeight - 2) {
                read = true;
                button.setAttribute("aria-disabled", "false");
                button.tabIndex = 0;
                button.classList.remove("terms-agree-locked");
                button.classList.add("terms-agree-ready");
                status.textContent = "You have reached the end. You can now continue.";
                if (icon) icon.style.display = "none";
            }
        };
        box.addEventListener("scroll", update, { passive: true });
        update();
    };
    setup();
})()"""

def terms_modal() -> rx.Component:
    body = rx.box(
        rx.vstack(*[rx.box(rx.text(t, font_weight="700", font_size="15px"),
                           rx.text(b, color=MUTED, font_size="14px", line_height="1.65", margin_top="4px"))
                    for t, b in TERMS], spacing="4", align="start", width="100%"),
        id="terms-box", on_mount=rx.call_script(TERMS_SETUP_JS),
        max_height="300px", overflow_y="auto", padding="18px 20px", width="100%", background=SOFT,
        border=f"1px solid {BORDER}", border_radius="14px")
    status = rx.hstack(
        rx.icon("arrow-down", id="terms-scroll-icon", size=16, color=ACCENT),
        rx.text("Scroll through all terms to the bottom to enable I Agree.",
                id="terms-status-text", color=MUTED, font_size="13px"),
        spacing="2", align="center")
    actions = rx.cond(
        State.terms_view,
        rx.hstack(small_btn("Close", State.close_terms), justify="end", width="100%"),
        rx.hstack(small_btn("Decline & log out", State.decline_terms),
                 primary_btn(
                     "I Agree", on_click=State.accept_terms(True),
                     type="button", id="terms-agree-button", class_name="terms-agree-locked",
                     aria_disabled=True, tab_index=-1, height="40px"),
                  justify="end", spacing="3", width="100%"))
    return rx.cond(
        State.show_terms & ~State.is_admin,
        rx.center(
            rx.box(
                rx.hstack(rx.icon("shield-check", size=22, color=ACCENT),
                          rx.heading("Terms & Conditions", size="5"), spacing="2", align="center"),
                rx.text("Please read the terms below before using Invento.", color=MUTED, font_size="14px",
                        margin="6px 0 16px"),
                body,
                rx.box(status, margin="14px 0 18px"),
                actions,
                max_width="580px", width="100%", padding="28px", border_radius="22px",
                background=CARD, border=f"1px solid {BORDER}",
                box_shadow="0 30px 80px rgba(0,0,0,0.5)", class_name="fade-in"),
            position="fixed", top="0", left="0", width="100%", height="100%", z_index="100",
            background="rgba(11,42,91,0.55)", backdrop_filter="blur(6px)", padding="24px"),
        rx.fragment())


PHOTO_ACCEPT = {"image/png": [".png"], "image/jpeg": [".jpg", ".jpeg"], "image/webp": [".webp"],
                "image/gif": [".gif"]}


def id_chip(t) -> rx.Component:
    active = State.v_id_type == t
    return rx.box(t, on_click=State.set_v_id_type(t), cursor="pointer", padding="8px 14px", border_radius="10px",
                  font_size="13px", font_weight="600", background=rx.cond(active, ACCENT_BG, CARD),
                  color=rx.cond(active, ACCENT, MUTED),
                  border=rx.cond(active, f"1.5px solid {ACCENT}", f"1px solid {BORDER}"),
                  _hover={"border_color": ACCENT})


def upload_slot(title, hint, uid, fname, handler) -> rx.Component:
    return rx.vstack(
        rx.hstack(rx.text(title, font_weight="700", font_size="14px"),
                  rx.cond(fname != "", rx.icon("circle-check", size=16, color="#059669"), rx.fragment()),
                  spacing="2", align="center"),
        rx.text(hint, color=MUTED, font_size="12px"),
        rx.box(rx.cond(fname != "",
                       rx.image(src=up_url(fname), width="100%", height="150px", object_fit="contain"),
                       rx.center(rx.icon("image", size=30, color=DIM), width="100%", height="150px")),
               width="100%", background=SOFT, border=f"1px solid {BORDER}", border_radius="12px", padding="6px"),
        rx.upload(rx.text("Click or drop a photo here", font_size="12px", color=MUTED, text_align="center"),
                  id=uid, multiple=False, max_files=1, accept=PHOTO_ACCEPT, border="1.5px dashed #b5cff5",
                  padding="8px 12px", border_radius="10px", cursor="pointer", background=CARD, width="100%"),
        rx.foreach(rx.selected_files(uid), lambda f: rx.text(f, font_size="12px", color=MUTED)),
        small_btn("Upload", handler(rx.upload_files(upload_id=uid)), ACCENT, ACCENT_BG, "#b5cff5"),
        spacing="2", align="start", width="100%")


def verify_modal() -> rx.Component:
    form = rx.vstack(
        rx.text("1. Choose a valid ID", font_weight="700"),
        rx.hstack(*[id_chip(t) for t in ID_TYPES], spacing="2", wrap="wrap"),
        rx.text("2. Upload photos of your ID", font_weight="700", margin_top="6px"),
        rx.grid(
            upload_slot("Front of ID", "All four corners and the details must be visible.", "vfront",
                        State.v_front, State.upload_v_front),
            upload_slot("Back of ID", "Upload the back side of the same ID.", "vback",
                        State.v_back, State.upload_v_back),
            columns="2", gap="16px", width="100%"),
        rx.text("3. Selfie holding your ID", font_weight="700", margin_top="6px"),
        upload_slot("Selfie with ID", "Hold the same ID next to your face. Your face and the ID must be clear.",
                    "vselfie", State.v_selfie, State.upload_v_selfie),
        rx.hstack(small_btn("Do this later", State.close_verify),
                  primary_btn(rx.icon("send", size=15), "Submit for verification", on_click=State.submit_verify,
                              disabled=~State.verify_ready, padding="0 22px"),
                  justify="end", spacing="3", width="100%", margin_top="8px"),
        spacing="3", align="start", width="100%")
    pending = rx.vstack(
        rx.hstack(rx.icon("clock", size=18, color="#b45309"),
                  rx.text("An admin is reviewing your documents. This usually takes a short while.",
                          color="#b45309", font_size="14px", font_weight="600"),
                  spacing="2", align="center", background="#fef3c7", border="1px solid #fcd34d",
                  padding="12px 16px", border_radius="12px", width="100%"),
        rx.hstack(small_btn("Close", State.close_verify), justify="end", width="100%"),
        spacing="4", align="start", width="100%")
    return rx.cond(
        State.needs_verify & State.verify_open & ~State.show_terms,
        rx.center(
            rx.box(
                rx.hstack(rx.icon("shield-check", size=22, color=ACCENT),
                          rx.heading(State.verify_title, size="5"), spacing="2", align="center"),
                rx.text(State.verify_text, color=MUTED, font_size="14px", margin="6px 0 18px"),
                rx.cond(State.seller_status == "pending", pending, form),
                max_width="720px", width="100%", max_height="92vh", overflow_y="auto", padding="28px",
                border_radius="22px", background=CARD, border=f"1px solid {BORDER}",
                backdrop_filter="blur(24px) saturate(145%)",
                box_shadow="0 30px 80px rgba(0,0,0,0.5)", class_name="fade-in"),
            position="fixed", top="0", left="0", width="100%", height="100%", z_index="90",
            background="rgba(11,42,91,0.55)", backdrop_filter="blur(6px)", padding="24px"),
        rx.fragment())


def verify_banner() -> rx.Component:
    has_documents = (State.seller_status == "pending") | (State.seller_status == "rejected") | (
        State.seller_status == "verified")

    def step(number: str, title: str, complete) -> rx.Component:
        return rx.hstack(
            rx.center(
                rx.cond(complete, rx.icon("check", size=11), number),
                width="19px", height="19px", border_radius="50%",
                color=rx.cond(complete, "white", "#9a5b16"),
                background=rx.cond(complete, "#8d4b0d", "transparent"),
                border=rx.cond(complete, "1px solid #8d4b0d", "1px solid #d99a32"),
                font_size="10px", font_weight="800", flex_shrink="0"),
            rx.text(title, font_size="10px", font_weight="700", color="#89551e", white_space="nowrap"),
            spacing="1", align="center", class_name="seller-verification-step")

    return rx.box(
        rx.hstack(
            rx.hstack(
                rx.center(rx.icon("shield-check", size=17, color="#a95b0c"),
                          width="38px", height="38px", border_radius="12px", background="#fff2d6",
                          border="1px solid #ffe1a1", flex_shrink="0"),
                rx.vstack(
                    rx.text(State.verify_title, font_size="13px", font_weight="800", color="#78420f"),
                    rx.text(State.verify_text, font_size="10px", color="#8f602a", line_height="1.35"),
                    rx.hstack(
                        step("1", "Upload ID", has_documents),
                        rx.box(width="20px", height="1px", background="#dfb66f"),
                        step("2", "Selfie with ID", has_documents),
                        rx.box(width="20px", height="1px", background="#dfb66f"),
                        step("3", "Admin review", State.seller_status == "verified"),
                        spacing="2", align="center", wrap="wrap", class_name="seller-verification-steps"),
                    spacing="1", align="start", min_width="0"),
                spacing="3", align="center", flex="1", min_width="0"),
            primary_btn(
                rx.icon("lock-keyhole", size=13),
                rx.cond(State.seller_status == "pending", "View status", "Verify now"),
                on_click=State.open_verify, height="36px", padding="0 17px",
                class_name="seller-verify-button"),
            justify="between", align="center", width="100%", wrap="wrap", spacing="3"),
        class_name="seller-verify-banner")


def verify_card(r) -> rx.Component:
    def photo(title, fname):
        return rx.vstack(
            rx.text(title, font_size="12px", font_weight="700", color=MUTED),
            rx.link(rx.image(src=up_url(fname), width="100%", height="130px", object_fit="contain", background=SOFT,
                             border=f"1px solid {BORDER}", border_radius="10px", padding="4px"),
                    href=up_url(fname), is_external=True, width="100%"),
            spacing="1", align="start", width="100%")

    return rx.box(
        rx.hstack(
            rx.vstack(rx.text(r["name"], font_weight="800", font_size="16px"),
                      rx.text("@" + r["user"] + "  ·  Shop: " + r["shop"], font_size="13px", color=MUTED),
                      rx.text("ID: " + r["id_type"] + "  ·  Submitted " + r["time"], font_size="12px", color=DIM),
                      spacing="0", align="start"),
            pill(r["label"], r["fg"], r["bg"], r["bd"]),
            justify="between", align="start", width="100%"),
        rx.grid(photo("FRONT OF ID", r["front"]), photo("BACK OF ID", r["back"]),
                photo("SELFIE WITH ID", r["selfie"]), columns="3", gap="14px", width="100%", margin_top="14px"),
        rx.cond(r["note"] != "",
                rx.text("Rejection reason: " + r["note"], color="#b91c1c", font_size="13px", margin_top="10px"),
                rx.fragment()),
        rx.hstack(
            rx.cond(r["status"] != "verified",
                    primary_btn(rx.icon("circle-check", size=15), "Approve", on_click=State.approve_seller(r["user"]),
                                height="36px", padding="0 20px"),
                    rx.fragment()),
            rx.cond(r["status"] != "rejected",
                    small_btn("Reject", State.reject_seller(r["user"]), "#b91c1c", "#fee2e2", "#fca5a5"),
                    rx.fragment()),
            spacing="3", align="center", margin_top="14px"),
        background=CARD, border=f"1px solid {BORDER}", border_radius="16px", padding="18px 20px", width="100%",
            backdrop_filter="blur(22px) saturate(145%)", box_shadow="0 16px 38px rgba(16,45,89,.10)",
            class_name="admin-verification-row")


def verify_panel() -> rx.Component:
    return card(
        rx.hstack(
            rx.vstack(
                rx.hstack(rx.icon("user-check", size=22, color=ACCENT), rx.heading("Seller Verification", size="6"),
                          rx.box(State.pending_count.to_string() + " pending", font_size="12px", font_weight="700",
                                 color="#b45309", background="#fef3c7", border="1px solid #fcd34d",
                                 padding="3px 12px", border_radius="999px"),
                          spacing="3", align="center", wrap="wrap"),
                rx.text("Review each seller's ID and selfie. Sellers cannot post products until you approve them.",
                        color=MUTED, font_size="15px"),
                spacing="2", align="start"),
            justify="between", align="start", width="100%"),
        rx.box(height="1px", background=BORDER, margin="22px 0"),
        rx.box(label("Rejection reason (used when you press Reject)"),
               field("e.g. The ID photo is blurry", State.reject_reason, State.set_reject_reason),
               width="100%", max_width="520px", margin_bottom="18px"),
        rx.cond(State.verify_rows.length() > 0,
                rx.vstack(rx.foreach(State.verify_rows, verify_card), spacing="4", width="100%"),
                rx.text("No verification requests yet. Sellers appear here after they upload their ID.",
                        color=MUTED)), class_name="admin-verification-panel admin-section-panel")


def shell(*children) -> rx.Component:
    return rx.box(
        decor(),
        rx.box(
            navbar(),
            rx.vstack(*children, spacing="4", width="100%", max_width="1320px", margin="0 auto",
                      padding="24px 20px 32px",
                      class_name=rx.cond(
                          State.is_seller & (State.router.page.path == "/"),
                          "seller-shell-content fade-in",
                          rx.cond(
                              State.is_admin & ((State.router.page.path == "/") |
                                                (State.router.page.path == "/login") |
                                                (State.router.page.path == "/register")),
                              "portfolio-shell-content admin-shell-content fade-in",
                              rx.cond(State.router.page.path == "/settings",
                                      "portfolio-shell-content settings-route-content fade-in",
                                      rx.cond(State.router.page.path == "/profile",
                                              "portfolio-shell-content profile-route-content fade-in",
                                              "portfolio-shell-content fade-in"))))),
            position="relative", z_index="1", width="100%"),
            rx.cond(State.router.page.path == "/help", support_chat_widget(), rx.fragment()),
        verify_modal(),
        terms_modal(),
        background=BG, color=TEXT, min_height="100vh", width="100%", font_family=FONT, position="relative")


def iconfield(icon, text, placeholder, value, on_change, **props) -> rx.Component:
    return rx.box(label(text),
                  rx.input(rx.input.slot(rx.icon(icon, size=16, color=ACCENT)), placeholder=placeholder,
                           value=value, on_change=on_change, background="#ffffff", border=f"1px solid {BORDER}",
                           color=TEXT, radius="large", height="42px", width="100%", **props), width="100%")


def login_view() -> rx.Component:
    return rx.vstack(
        rx.heading("Welcome back", size="6"),
        rx.text("Sign in to manage inventory and place orders.", color=MUTED, font_size="14px"),
        iconfield("user", "Username or email", "Enter your username or email", State.auth_user, State.set_auth_user,
                  auto_complete="username"),
        rx.box(label("Password"),
               rx.hstack(
                   rx.input(rx.input.slot(rx.icon("lock", size=16, color=ACCENT)),
                            placeholder="Enter your password", value=State.auth_pass,
                            on_change=State.set_auth_pass,
                            type=rx.cond(State.show_auth_password, "text", "password"),
                            auto_complete="current-password", background="#ffffff",
                            border=f"1px solid {BORDER}", color=TEXT, radius="large", height="42px", flex="1"),
                   rx.button(rx.icon(rx.cond(State.show_auth_password, "eye-off", "eye"), size=16),
                             on_click=State.toggle_auth_password, type="button", aria_label="Show or hide password",
                             background=CARD, color=MUTED, border=f"1px solid {BORDER}",
                             height="42px", width="44px", border_radius="10px", cursor="pointer"),
                   spacing="2", width="100%"), width="100%"),
        rx.hstack(rx.fragment(),
                  rx.button("Forgot password?", on_click=State.show_forgot_password, type="button",
                            background="transparent", border="none", padding="0", cursor="pointer",
                            color=ACCENT, font_size="13px", font_weight="600",
                            _hover={"text_decoration": "underline"}),
                  justify="end", width="100%", margin_top="-8px"),
        primary_btn("Login", on_click=State.do_auth, width="100%", height="44px"),
        spacing="4", width="100%", align="start")


def forgot_password_view() -> rx.Component:
    return rx.vstack(
        rx.heading("Reset your password", size="6"),
        rx.text("Enter the email address linked to your account. We will send a one-time code.",
                color=MUTED, font_size="14px", line_height="1.5"),
        iconfield("mail", "Email address", "you@example.com", State.reset_email, State.set_reset_email,
                  type="email", auto_complete="email", disabled=State.reset_code_sent),
        primary_btn(rx.icon("mail", size=15), rx.cond(State.reset_code_sent, "Send code again", "Send reset code"),
                    on_click=State.send_password_reset_code, width="100%", height="42px", background=ACTION_BLUE,
                    box_shadow="none"),
        rx.cond(
            State.reset_code_sent,
            rx.vstack(
                rx.text("If an account matches that email, a reset code has been sent. The code expires in 10 minutes.",
                        color=MUTED, font_size="12px", line_height="1.5"),
                rx.cond(State.reset_code_hint != "",
                        rx.box(rx.text("Demo mode: email delivery is not configured. Use this reset code:",
                                       color=MUTED, font_size="12px"),
                               rx.text(State.reset_code_hint, color=ACCENT, font_size="23px", font_weight="800",
                                       letter_spacing="0.25em"),
                               background=SOFT, border=f"1px dashed {BORDER}", border_radius="10px",
                               padding="10px 12px", width="100%"),
                        rx.fragment()),
                rx.vstack(
                    rx.cond(
                        State.reset_code_verified,
                        rx.vstack(
                            lfield("New password", "At least 6 characters", State.reset_new_password,
                                   State.set_reset_new_password, type="password", auto_complete="new-password"),
                            lfield("Confirm new password", "Repeat your new password", State.reset_confirm_password,
                                   State.set_reset_confirm_password, type="password", auto_complete="new-password"),
                            primary_btn(rx.icon("lock-keyhole", size=15), "Save new password",
                                        on_click=State.complete_password_reset, width="100%", background=ACTION_BLUE,
                                        box_shadow="none"), spacing="3", width="100%", align="start"),
                        rx.hstack(
                            rx.input(rx.input.slot(rx.icon("shield-check", size=16, color=ACCENT)),
                                     placeholder="6-digit reset code", value=State.reset_code_input,
                                     on_change=State.set_reset_code_input, max_length=6, input_mode="numeric",
                                     background="#ffffff", border=f"1px solid {BORDER}", color=TEXT,
                                     radius="large", height="42px", flex="1"),
                            primary_btn("Verify", on_click=State.verify_password_reset_code, height="42px",
                                        padding="0 20px", background=ACTION_BLUE, box_shadow="none"),
                            spacing="2", width="100%", align="center")),
                    width="100%", align="start", spacing="3"),
                spacing="3", width="100%", align="start"),
            rx.fragment()),
        rx.button(rx.hstack(rx.icon("arrow-left", size=14), "Back to login", spacing="2", align="center"),
                  on_click=State.show_login, type="button", background="transparent", border="none",
                  color=MUTED, cursor="pointer", padding="0", font_size="13px",
                  _hover={"color": ACCENT}),
        spacing="4", width="100%", align="start")


def _star(cx, cy, r):
    import math
    pts = []
    for k in range(10):
        a = math.radians(-90 + 36 * k); rr = r if k % 2 == 0 else r * 0.42
        pts.append(f"{cx + rr * math.cos(a):.2f},{cy + rr * math.sin(a):.2f}")
    return f'<polygon points="{" ".join(pts)}" fill="#fcd116"/>'


def _ph_flag() -> str:
    import math
    rays = "".join(f'<line x1="{8.5 + 3.9 * math.cos(math.radians(k * 45)):.2f}" y1="{15 + 3.9 * math.sin(math.radians(k * 45)):.2f}" '
                   f'x2="{8.5 + 6.2 * math.cos(math.radians(k * 45)):.2f}" y2="{15 + 6.2 * math.sin(math.radians(k * 45)):.2f}" '
                   f'stroke="#fcd116" stroke-width="1"/>' for k in range(8))
    return ('<svg viewBox="0 0 60 30" xmlns="http://www.w3.org/2000/svg">'
            '<rect width="60" height="15" fill="#0038a8"/><rect y="15" width="60" height="15" fill="#ce1126"/>'
            '<polygon points="0,0 26,15 0,30" fill="#ffffff"/><circle cx="8.5" cy="15" r="3.1" fill="#fcd116"/>'
            + rays + _star(2.6, 4.6, 2.3) + _star(2.6, 25.4, 2.3) + _star(21.0, 15, 2.3) + "</svg>")


PH_FLAG = _uri(_ph_flag())


def ph_phone_input() -> rx.Component:
    flag = rx.hstack(rx.image(src=PH_FLAG, width="26px", height="13px", border_radius="2px",
                              box_shadow="0 0 0 1px rgba(11,42,91,0.15)"),
                     rx.text("+63", font_weight="700", font_size="13px", color=TEXT), spacing="2", align="center")
    return rx.input(rx.input.slot(flag), placeholder="9XX XXX XXXX", value=State.reg_phone,
                    on_change=State.set_reg_phone, max_length=13, background="#ffffff",
                    border=f"1px solid {BORDER}", color=TEXT, radius="large", height="34px",
                    width="100%", flex="1", min_width="0")


def phone_block() -> rx.Component:
    verified = rx.hstack(rx.icon("circle-check", size=16, color="#059669"),
                         rx.text("Mobile number verified", font_size="13px", font_weight="600", color="#047857"),
                         spacing="2", align="center", background="#d1fae5", border="1px solid #6ee7b7",
                         padding="0 10px", border_radius="9px", width="fit-content", height="32px")
    send_button = rx.button(rx.cond(State.sms_configured,
                                    rx.cond(State.otp_sent, "Resend OTP", "Send OTP"),
                                    "Unavailable"),
                            on_click=State.send_otp, type="button",
                            background="rgba(255,255,255,.88)", color=ACCENT_DK,
                            border=f"1px solid {BORDER}", border_radius="9px",
                            padding="0 10px", height="32px", font_size="10px",
                            font_weight="700", white_space="nowrap", cursor="pointer",
                            disabled=~State.sms_configured,
                            _disabled={"opacity": "0.62", "cursor": "not-allowed", "filter": "none",
                                       "box_shadow": "none"},
                            _hover={"background": "#ffffff", "border_color": ACCENT,
                                    "box_shadow": "0 5px 13px rgba(36,92,168,.14)"})
    otp_row = rx.vstack(
        rx.hstack(
            rx.input(rx.input.slot(rx.icon("shield-check", size=16, color=ACCENT)), placeholder="Enter the 6-digit code",
                     value=State.otp_input, on_change=State.set_otp_input, max_length=6, input_mode="numeric",
                     background="#ffffff", border=f"1px solid {BORDER}", color=TEXT, radius="large",
                     height="34px", flex="1"),
            primary_btn("Verify", on_click=State.verify_otp, height="34px", padding="0 18px"),
            width="100%", spacing="2", align="center"),
        spacing="2", width="100%", align="start")
    return rx.vstack(
        rx.box(label("Mobile number"),
               rx.hstack(
                   ph_phone_input(),
                   rx.cond(State.phone_verified, verified, send_button),
                   width="100%", spacing="2", align="center"),
               rx.text(
                   rx.cond(
                       State.sms_configured,
                       "Use a 10-digit PH mobile number to receive your verification code.",
                       "SMS verification is unavailable until an administrator configures the service."),
                   font_size="10px", line_height="1.3", color=DIM),
               width="100%", class_name="auth-phone-field"),
        rx.cond(
            State.otp_sent,
            rx.vstack(rx.text("Code sent to " + State.reg_phone_masked, font_size="11px", color=MUTED),
                      otp_row, spacing="2", width="100%", align="start"),
            rx.fragment()),
        spacing="2", width="100%", align="start")


def type_toggle() -> rx.Component:
    def opt(text, value, icon):
        active = State.reg_type == value
        return rx.hstack(rx.icon(icon, size=16, flex_shrink="0"),
                         rx.text(text, font_weight="700", font_size="13px", white_space="nowrap"),
                         on_click=State.set_reg_type(value), justify="center", align="center", spacing="2",
                         flex="1 1 0%", min_width="0", height="46px", padding="0 8px",
                         border_radius="12px", cursor="pointer",
                         background=rx.cond(active, ACCENT_BG, CARD), color=rx.cond(active, ACCENT, MUTED),
                         border=rx.cond(active, f"1.5px solid {ACCENT}", f"1px solid {BORDER}"))
    return rx.hstack(opt("I want to buy", "customer", "shopping-bag"), opt("I want to sell", "seller", "store"),
                     spacing="2", width="100%", align="center", class_name="auth-type-toggle")


def verification_method_toggle() -> rx.Component:
    def option(text: str, method: str, icon: str) -> rx.Component:
        active = State.reg_verification_method == method
        is_unavailable_sms = method == "sms" and not SEMAPHORE_KEY
        return rx.button(
            rx.hstack(rx.icon(icon, size=15), rx.text(text, font_size="12px", font_weight="800"),
                      spacing="1", align="center", justify="center"),
            on_click=State.set_reg_verification_method(method),
            disabled=is_unavailable_sms,
            height="32px", flex="1", min_width="0", padding="0 6px", border_radius="9px",
            background=rx.cond(active, ACCENT_BG, "transparent"),
            color="#111827",
            border=rx.cond(active, f"1px solid {ACCENT}", "1px solid transparent"),
            _disabled={"opacity": "1", "cursor": "not-allowed"},
            _hover={"background": rx.cond(active, ACCENT_BG, "#f5f8fc")})

    return rx.hstack(option("Generated code - Free", "generated", "key-round"),
                     option("SMS - Paid", "sms", "message-square"),
                     spacing="1", width="100%", padding="3px", border=f"1px solid {BORDER}",
                     border_radius="12px", background="rgba(241,245,250,.76)",
                     class_name="auth-verification-toggle")


def generated_code_block() -> rx.Component:
    verified = rx.hstack(
        rx.icon("circle-check", size=15, color="#059669"),
        rx.text("Signup code verified", font_size="11px", font_weight="700", color="#047857"),
        spacing="2", align="center", background="#d1fae5", border="1px solid #6ee7b7",
        padding="5px 9px", border_radius="9px", width="fit-content")
    setup = rx.vstack(
        rx.box(label("Phone number"),
               ph_phone_input(), width="100%", class_name="auth-phone-field"),
        rx.text("Your phone number is saved for contact only; no SMS is sent.",
                font_size="9px", line_height="1.25", color=MUTED),
        rx.button(
            rx.hstack(rx.icon("key-round", size=14), rx.text("Generate signup code"),
                      spacing="2", align="center"),
            on_click=State.generate_reg_code, type="button", height="32px", padding="0 12px",
            background=ACCENT_BG, color=ACCENT_DK, border=f"1px solid {BORDER}",
            border_radius="9px", cursor="pointer", font_size="11px", font_weight="700"),
        rx.cond(
            State.reg_generated_code_display != "",
            rx.vstack(
                rx.text("Your generated code (not sent)", font_size="9px", font_weight="700", color=MUTED),
                rx.box(
                    rx.text(State.reg_generated_code_display, font_size="15px", font_weight="800",
                            letter_spacing=".18em", color="#173b70", user_select="all"),
                    width="100%", padding="7px 10px", border=f"1px solid {BORDER}",
                    border_radius="8px", background="rgba(255,255,255,.82)",
                    class_name="auth-generated-code"),
                spacing="1", width="100%", align="start"),
            rx.fragment()),
        rx.hstack(
            rx.input(rx.input.slot(rx.icon("shield-check", size=15, color=ACCENT)),
                     placeholder="Enter the code shown above", value=State.reg_generated_code_input,
                     on_change=State.set_reg_generated_code_input, max_length=6, input_mode="numeric",
                     background="#ffffff", border=f"1px solid {BORDER}", color=TEXT,
                     radius="large", height="34px", flex="1", min_width="0"),
            primary_btn("Verify", on_click=State.verify_reg_generated_code,
                        height="34px", padding="0 18px"),
            width="100%", spacing="2", align="center"),
        rx.hstack(
            rx.text("Code expires in 5 minutes", font_size="9px", color=DIM),
            rx.button("Generate a new code", on_click=State.generate_reg_code,
                      type="button", background="transparent", border="none", color=ACCENT,
                      cursor="pointer", padding="0", font_size="10px", font_weight="700"),
            width="100%", justify="between", align="center"),
        rx.text("This local signup check does not verify phone ownership. Use SMS for phone verification.",
                font_size="9px", line_height="1.25", color=MUTED),
        spacing="1", width="100%", align="start")
    return rx.cond(State.reg_generated_code_verified, verified, setup)


def register_form() -> rx.Component:
    return rx.vstack(
        rx.heading("Create your account", size="4", margin_bottom="0", class_name="auth-register-title"),
        rx.text("Generate a free signup code here or use paid SMS to verify your phone number.",
                color=MUTED, font_size="12px", margin_top="0", class_name="auth-register-subtitle"),
        rx.box(type_toggle(), class_name="auth-register-full"),
        rx.cond(State.reg_type == "seller",
                rx.vstack(
                    iconfield("store", "Shop name", "e.g. TechHub Manila", State.reg_shop, State.set_reg_shop),
                    rx.text("An admin verifies your ID before you can post products.",
                            font_size="11px", color=DIM),
                    spacing="1", width="100%", align="start", class_name="auth-register-full"),
                rx.fragment()),
        rx.grid(
            iconfield("user", "First name", "Your first name", State.reg_first, State.set_reg_first),
            iconfield("user", "Middle name", "Optional", State.reg_middle, State.set_reg_middle),
            iconfield("user", "Last name", "Your last name", State.reg_last, State.set_reg_last),
            iconfield("at-sign", "Username", "Choose a username", State.reg_user, State.set_reg_user),
            rx.box(verification_method_toggle(), class_name="auth-register-full"),
            rx.cond(
                State.reg_verification_method == "generated",
                rx.box(generated_code_block(), class_name="auth-register-full"),
                rx.box(phone_block(), class_name="auth-register-full")),
            iconfield("lock", "Password", "Create password", State.reg_pass, State.set_reg_pass, type="password"),
            iconfield("lock-keyhole", "Confirm password", "Repeat password", State.reg_pass2, State.set_reg_pass2,
                     type="password"),
            class_name="auth-register-grid",
        ),
        rx.box(primary_btn("Create account", on_click=State.start_register, width="100%", height="36px",
                           border_radius="9px", box_shadow="0 7px 17px rgba(18,54,107,.26)"),
               class_name="auth-register-footer"),
        spacing="2", width="100%", align="start", class_name="auth-register-form")


def auth_3d_decoration() -> rx.Component:
    faces = ("front", "back", "right", "left", "top", "bottom")
    return rx.fragment(
        rx.box(class_name="auth-orbit-ring auth-orbit-ring-one", aria_hidden=True),
        rx.box(class_name="auth-orbit-ring auth-orbit-ring-two", aria_hidden=True),
        rx.box(*[rx.box(class_name=f"auth-cube-face auth-cube-{face}") for face in faces],
               class_name="auth-3d-cube"),
        rx.box(class_name="auth-glass-orb auth-orb-top"),
        rx.box(class_name="auth-glass-orb auth-orb-bottom"),
        rx.center(rx.icon("cpu", size=22, color="#c8f7ff"),
                  class_name="auth-tech-float auth-tech-float-cpu", aria_hidden=True),
        rx.center(rx.icon("code", size=22, color="#c8f7ff"),
                  class_name="auth-tech-float auth-tech-float-code", aria_hidden=True),
        rx.center(rx.icon("wifi", size=22, color="#c8f7ff"),
                  class_name="auth-tech-float auth-tech-float-wifi", aria_hidden=True),
        rx.center(rx.icon("database", size=22, color="#c8f7ff"),
                  class_name="auth-tech-float auth-tech-float-data", aria_hidden=True),
    )


def auth_screen() -> rx.Component:
    is_login = State.auth_mode == "login"
    is_register = State.auth_mode == "register"

    def tab(text, event, active):
        return rx.button(text, on_click=event, cursor="pointer", height="42px", flex="1", radius="large",
                         font_weight="700", background=rx.cond(active, GRAD, "transparent"),
                         color=rx.cond(active, "white", MUTED),
                         class_name=rx.cond(active, "auth-mode-tab-active", "auth-mode-tab-inactive"),
                         _hover={"background": rx.cond(active, GRAD, "#eaf0f8")})

    return rx.box(
        rx.el.style(CSS),
        rx.image(src=WELCOME_TECH_SCENE, class_name="auth-scene-image",
                 alt="Animated 3D circuit board and technology devices"),
        rx.box(class_name="auth-scene-wash"),
        auth_3d_decoration(),
        rx.box(
            rx.hstack(
                rx.hstack(logo("24px"),
                          rx.text("INVENTO", font_family="Montserrat, Inter, sans-serif", font_size="15px",
                                  font_weight="800", color="white", letter_spacing="0.16em"),
                          spacing="2", align="center"),
                rx.hstack(
                    rx.text("A better way to do business", class_name="auth-nav-link"),
                    rx.link(rx.hstack(rx.cond(is_register, "SIGN IN", "HOME"),
                                      rx.icon("arrow-up-right", size=14), spacing="2", align="center"),
                            href=rx.cond(is_register, "/login", "/"), class_name="auth-nav-link",
                            border="1px solid rgba(255,255,255,.42)", border_radius="999px",
                            padding="9px 15px"),
                    spacing="5", align="center"),
                class_name="auth-topbar"),
            rx.box(
                rx.vstack(
                    rx.text("THE CLEARER WAY TO WORK", class_name="auth-eyebrow"),
                    rx.heading("Make room for what matters.", class_name="auth-hero-title"),
                    rx.text("Your products, your customers, and every moving part of your business — together in one beautifully simple place.",
                            class_name="auth-hero-copy"),
                    rx.hstack(
                        rx.hstack(rx.icon("circle-check", size=16, color="#f8dfb7"),
                                  rx.text("One connected workspace", color="white", font_size="13px"),
                                  spacing="2", align="center"),
                        rx.hstack(rx.icon("shield-check", size=16, color="#f8dfb7"),
                                  rx.text("Made for buyers & sellers", color="white", font_size="13px"),
                                  spacing="2", align="center"),
                        spacing="3", align="center", wrap="wrap", margin_top="8px",
                        class_name="auth-feature-pills"),
                    spacing="4", align="start", max_width="570px", class_name="fade-in"),
                rx.box(
                    rx.hstack(rx.vstack(rx.heading(rx.cond(is_register, "Create your account", "Welcome back"),
                                                  size="4", color="white",
                                                  class_name="auth-register-welcome-title"),
                                        rx.text(rx.cond(is_register, "Set up your buyer or seller account.",
                                                        "Sign in to your Invento account."),
                                                color="rgba(239,248,255,.82)",
                                                font_size="12px", class_name="auth-register-welcome-subtitle"),
                                        spacing="1", align="start"),
                              rx.icon("sparkles", size=21, color="#c8f7ff"),
                              justify="between", align="center", width="100%",
                              class_name="auth-register-header"),
                    rx.hstack(tab("Sign in", State.show_login, is_login),
                              tab("Create account", State.show_register, is_register),
                                              background="#f1f5fa", border=f"1px solid {BORDER}", border_radius="12px",
                                              padding="3px", width="100%", spacing="1", margin_top="8px",
                                              class_name="auth-register-tabs"),
                    rx.box(rx.cond(is_login, login_view(),
                                   rx.cond(is_register, register_form(), forgot_password_view())),
                           margin_top=rx.cond(is_register, "4px", "22px"), width="100%"),
                    width="100%", padding=rx.cond(is_register, "24px 28px", "clamp(22px, 4vw, 34px)"),
                    class_name=rx.cond(is_register, "auth-glass auth-register-card fade-in", "auth-glass fade-in")),
                class_name=rx.cond(is_register, "auth-layout auth-register-layout", "auth-layout")),
        ),
        color=TEXT, font_family=FONT, position="relative", overflow="hidden",
        min_height="100vh", width="100%", background="#173b50", class_name="auth-scene auth-account-scene")


def welcome_page() -> rx.Component:
    def choice(icon, title, detail, href, primary=False):
        fg = "white" if primary else TEXT
        secondary = "rgba(255,255,255,.82)" if primary else MUTED
        badge_bg = "rgba(255,255,255,.14)" if primary else ACCENT_BG
        arrow_bg = "rgba(255,255,255,.13)" if primary else "#f3f6fa"
        return rx.link(
            rx.hstack(
                rx.center(rx.icon(icon, size=20, color="white" if primary else ACCENT),
                          width="46px", height="46px", border_radius="14px",
                          background=badge_bg, flex_shrink="0"),
                rx.vstack(rx.text(title, font_size="15px", font_weight="700", color=fg),
                          rx.text(detail, font_size="12px", color=secondary, line_height="1.5"),
                          spacing="1", align="start", flex="1"),
                rx.center(rx.icon("arrow-right", size=16, color="white" if primary else ACCENT),
                          width="32px", height="32px", border_radius="50%", background=arrow_bg),
                spacing="3", align="center", width="100%"),
            href=href, text_decoration="none", width="100%", padding="16px 18px",
            background="#245ca8" if primary else "#ffffff",
            border="1px solid #245ca8" if primary else f"1px solid {BORDER}",
            border_radius="16px", box_shadow="0 8px 22px rgba(16,45,89,.08)",
            class_name="welcome-choice",
            _hover={"transform": "translateY(-2px)", "box_shadow": "0 14px 30px rgba(16,45,89,.16)",
                    "background": "#1d4e8f" if primary else "#f8fbff"})
    return rx.box(
        rx.el.style(CSS),
        rx.image(src=WELCOME_TECH_SCENE, class_name="auth-scene-image",
                 alt="Animated 3D circuit board and technology devices"),
        rx.box(class_name="auth-scene-wash"),
        rx.box(
            rx.hstack(
                rx.hstack(logo("24px"), rx.text("INVENTO", font_family="Montserrat, Inter, sans-serif",
                          font_size="15px", font_weight="800", color="white", letter_spacing="0.16em"),
                          spacing="2", align="center"),
                rx.hstack(
                    rx.link("A better way to do business", href="#welcome", class_name="auth-nav-link"),
                    rx.link(rx.hstack("SIGN IN", rx.icon("arrow-up-right", size=14), spacing="2", align="center"),
                            href="/login", class_name="auth-nav-link",
                            border="1px solid rgba(255,255,255,.42)", border_radius="999px",
                            padding="9px 15px"),
                    spacing="5", align="center"),
                class_name="auth-topbar"),
            rx.box(
                rx.vstack(
                    rx.text("THE CLEARER WAY TO WORK", class_name="auth-eyebrow"),
                    rx.heading("Make room for what matters.", class_name="auth-hero-title"),
                    rx.text("Your products, your customers, and every moving part of your business — together in one beautifully simple place.",
                            class_name="auth-hero-copy"),
                    rx.hstack(
                        rx.hstack(rx.icon("circle-check", size=16, color="#f8dfb7"),
                                  rx.text("One connected workspace", color="white", font_size="13px"),
                                  spacing="2", align="center"),
                        rx.hstack(rx.icon("shield-check", size=16, color="#f8dfb7"),
                                  rx.text("Made for buyers & sellers", color="white", font_size="13px"),
                                  spacing="2", align="center"),
                        spacing="4", wrap="wrap", margin_top="8px", class_name="auth-feature-pills"),
                    spacing="4", align="start", max_width="570px", class_name="fade-in"),
                rx.box(
                    rx.center(logo("34px"), width="54px", height="54px", border_radius="16px",
                              background="#edf3fb", margin_bottom="12px", class_name="auth-welcome-mark"),
                    rx.text("YOUR NEXT CHAPTER STARTS HERE", color="#ffe08a", font_size="10px",
                            font_weight="800", letter_spacing="0.13em", class_name="auth-welcome-kicker"),
                    rx.heading("Welcome to Invento", size="6", color="white", margin_top="4px",
                               class_name="auth-welcome-title"),
                    rx.text("Choose how you’d like to get started.", color="rgba(239,248,255,.88)", font_size="14px",
                            line_height="1.45", margin_top="4px", class_name="auth-welcome-subtitle"),
                    rx.vstack(
                        choice("log-in", "I already have an account", "Sign in and pick up where you left off",
                               "/login", True),
                        choice("user-plus", "I’m new to Invento", "Create a buyer or seller account", "/register"),
                        spacing="2", width="100%", margin_top="14px", class_name="auth-welcome-options"),
                    rx.hstack(rx.icon("lock-keyhole", size=13, color="rgba(235,247,255,.88)"),
                              rx.text("Your account and information stay protected.",
                                      color="rgba(235,247,255,.88)", font_size="11px"),
                              spacing="2", align="center", margin_top="12px", class_name="auth-welcome-footnote"),
                    width="100%", padding="clamp(24px, 4vw, 34px)",
                    class_name="auth-glass auth-welcome-glass fade-in"),
                class_name="auth-welcome-layout", id="welcome"),
        ),
        auth_3d_decoration(),
        color=TEXT, font_family=FONT, position="relative", overflow="hidden",
        min_height="100vh", width="100%", background="#173b50", class_name="auth-scene auth-welcome-scene")


def page(*children) -> rx.Component:
    return rx.cond(State.logged_in, shell(*children), welcome_page())


def stat(title, value, icon, color) -> rx.Component:
    icon_background = {"#b91c1c": "#fee2e2", "#047857": "#d1fae5"}.get(color, ACCENT_BG)
    return card(
        rx.hstack(
            rx.center(rx.icon(icon, size=17, color=color), width="36px", height="36px",
                      background=icon_background, border_radius="11px"),
            rx.vstack(rx.text(title, color=MUTED, font_size="11px"),
                      rx.text(value, font_size="20px", font_weight="800", line_height="1.1"),
                      spacing="0", align="start"),
            spacing="3", align="center"),
        padding="12px 15px", class_name="seller-stat-card")


def inventory_filter_chip(name: str) -> rx.Component:
    active = State.inventory_filter == name
    styles = {
        "All": (ACCENT, ACCENT),
        "Low stock": ("#b91c1c", "#fee2e2"),
        "In stock": ("#047857", "#d1fae5"),
        "Over-stock": ("#4f46e5", "#e0e7ff"),
    }
    color, background = styles[name]
    return rx.button(
        name, on_click=State.set_inventory_filter(name), type="button",
        height="28px", padding="0 12px", border="1px solid transparent", border_radius="999px",
        background=rx.cond(active, color, background),
        color=rx.cond(active, "white", color), font_size="10px", font_weight="750",
        white_space="nowrap", cursor="pointer", class_name="seller-inventory-filter")


def view_row(r) -> rx.Component:
    return rx.grid(
        rx.text("#" + r["id"], color=DIM, font_family="monospace", font_size="14px"),
        rx.hstack(art_box(r, size="84px", height="60px"),
                  rx.vstack(rx.text(r["name"], font_weight="600"),
                            rx.text(r["shop"] + " · " + r["sold"], font_size="12px", color=DIM),
                            spacing="0", align="start"),
                  spacing="3", align="center"),
        pill(r["tag"], r["fg"], r["bg"], r["bd"]),
        rx.text(r["price"], font_weight="500"),
        rx.hstack(small_btn("Edit", State.start_edit(r["id"])),
                  small_btn("Delete", State.delete_item(r["id"]), "#b91c1c", "#fee2e2", "#fca5a5"),
                  justify="end", spacing="2"),
        columns=GRID, align="center", padding="12px 20px", border_top=f"1px solid {BORDER}",
        width="100%", class_name="seller-inventory-row", _hover={"background": "#f1f6fd"})


def edit_row(r) -> rx.Component:
    return rx.grid(
        rx.text("#" + r["id"], color=DIM, font_family="monospace", font_size="14px"),
        rx.vstack(field("Name", State.edit_name, State.set_edit_name),
                  rx.hstack(rx.upload(rx.text("Change photo", font_size="12px", color=MUTED), id="ephoto",
                                      multiple=False, max_files=1, accept=PHOTO_ACCEPT,
                                      border="1px dashed #b5cff5", padding="4px 12px", border_radius="8px",
                                      cursor="pointer"),
                            small_btn("Upload", State.upload_edit_photo(rx.upload_files(upload_id="ephoto"))),
                            rx.cond(State.edit_photo != "", rx.text("photo set", font_size="12px", color="#047857"),
                                    rx.fragment()),
                            spacing="2", align="center"),
                  spacing="2", padding_right="12px", width="100%"),
        rx.box(field("Stock", State.edit_stock, State.set_edit_stock), padding_right="12px"),
        rx.box(field("Price", State.edit_price, State.set_edit_price), padding_right="12px"),
        rx.hstack(small_btn("Save", State.save_edit, "#047857", "#d1fae5", "#6ee7b7"),
                  small_btn("Cancel", State.cancel_edit), justify="end", spacing="2"),
        columns=GRID, align="center", padding="12px 20px", border_top=f"1px solid {BORDER}", width="100%",
        class_name="seller-inventory-row")


def photo_row() -> rx.Component:
    return rx.hstack(
        rx.upload(rx.hstack(rx.icon("image-up", size=16, color=ACCENT),
                            rx.text("Attach a product photo (optional)", font_size="13px", color=MUTED),
                            spacing="2", align="center"),
                  id="pphoto", multiple=False, max_files=1, accept=PHOTO_ACCEPT, border="1.5px dashed #b5cff5",
                  padding="8px 14px", border_radius="10px", cursor="pointer", background=CARD),
        rx.foreach(rx.selected_files("pphoto"), lambda f: rx.text(f, font_size="12px", color=MUTED)),
        small_btn("Upload", State.upload_new_photo(rx.upload_files(upload_id="pphoto"))),
        rx.cond(State.new_photo != "",
                rx.hstack(rx.image(src=up_url(State.new_photo), width="34px", height="34px", object_fit="cover",
                                   border_radius="8px", border=f"1px solid {BORDER}"),
                          rx.icon("circle-check", size=15, color="#059669"),
                          rx.text("Photo attached", font_size="13px", color="#047857"), spacing="2", align="center"),
                rx.fragment()),
        spacing="3", align="center", margin_top="14px", wrap="wrap")


def add_form() -> rx.Component:
    return rx.box(rx.grid(
        rx.box(label("Product name"), field("e.g. 4K IPS Monitor 27-inch", State.new_name, State.set_new_name)),
        rx.box(label("Stock qty"), field("e.g. 15", State.new_stock, State.set_new_stock)),
        rx.box(label("Unit price (₱)"), field("e.g. 12500", State.new_price, State.set_new_price)),
        primary_btn(rx.icon("plus", size=16), "Add Item", on_click=State.add_item, width="100%",
                    margin_top="28px"),
        columns="3.2fr 1.6fr 2.2fr 1.6fr", gap="16px", align="start", width="100%"),
        photo_row(),
        background=SOFT, border=f"1px solid {BORDER}", border_radius="14px", padding="20px", width="100%")


def locked_form() -> rx.Component:
    return rx.hstack(
        rx.icon("lock", size=24, color="#b45309"),
        rx.vstack(rx.text("Posting is locked", font_weight="800", color="#92400e"),
                  rx.text(State.verify_text, font_size="14px", color="#92400e"),
                  spacing="0", align="start"),
        rx.box(flex="1"),
        primary_btn(rx.cond(State.seller_status == "pending", "View status", "Verify now"),
                    on_click=State.open_verify, padding="0 24px"),
        spacing="3", align="center", background="#fffbeb", border="1px solid #fcd34d", border_radius="14px",
        padding="20px", width="100%", wrap="wrap")


def inventory_panel() -> rx.Component:
    heads = ["ID", "PRODUCT", "STOCK LEVEL & TAG", "UNIT PRICE", "CRUD ACTIONS"]
    empty_state = rx.vstack(
        rx.center(rx.icon("package-open", size=22, color=ACCENT), width="42px", height="42px",
                  border_radius="13px", background=ACCENT_BG),
        rx.text(rx.cond(State.total_skus == 0, "No products yet", "No products match this view"),
                font_size="13px", font_weight="800", color=TEXT),
        rx.text(
            rx.cond(
                State.total_skus == 0,
                rx.cond(State.can_post,
                        "Your listings will appear here after you add your first product.",
                        "Your listings will appear here once your account is verified and you add your first product."),
                "Try another search or stock filter."),
            font_size="10px", color=MUTED, text_align="center", max_width="280px", line_height="1.5"),
        spacing="2", align="center", justify="center", class_name="seller-inventory-empty")
    table = rx.box(
        rx.grid(*[rx.text(t, font_size="9px", font_weight="800", letter_spacing="0.08em", color=MUTED,
                          text_align="right" if t == "CRUD ACTIONS" else "left") for t in heads],
                columns=GRID, padding="12px 15px", width="100%", background="rgba(255,255,255,.62)",
                min_width="700px", class_name="seller-inventory-table-header"),
        rx.cond(
            State.inventory_rows.length() > 0,
            rx.foreach(State.inventory_rows, lambda r: rx.cond(r["editing"] == "1", edit_row(r), view_row(r))),
            empty_state),
        background="rgba(255,255,255,.54)", border=f"1px solid {BORDER}", border_radius="13px",
        overflow="hidden", width="100%", class_name="seller-inventory-table")
    add_product_form = rx.cond(
        State.seller_add_open & State.can_post,
        card(
            rx.hstack(
                rx.vstack(rx.text("Add a product", font_size="14px", font_weight="800", color=TEXT),
                          rx.text("Add the item details for your shop.", font_size="10px", color=MUTED),
                          spacing="0", align="start"),
                small_btn("Close", State.close_seller_product_form),
                justify="between", align="center", width="100%"),
            add_form(), padding="15px", class_name="seller-add-form-card"),
        rx.fragment())
    toolbar = rx.hstack(
        rx.input(
            rx.input.slot(rx.icon("search", size=13, color=MUTED)),
            placeholder="Search products", value=State.inventory_search, on_change=State.set_inventory_search,
            background="rgba(255,255,255,.78)", border=f"1px solid {BORDER}", color=TEXT,
            radius="large", height="32px", width="210px", max_width="100%", font_size="10px",
            class_name="seller-inventory-search"),
        rx.hstack(inventory_filter_chip("All"), inventory_filter_chip("Low stock"),
                  inventory_filter_chip("In stock"), inventory_filter_chip("Over-stock"),
                  spacing="2", wrap="wrap", class_name="seller-inventory-filters"),
        rx.box(flex="1", min_width="8px"),
        rx.hstack(rx.text("Total SKUs:", color=MUTED, font_size="10px"),
                  rx.text(State.total_skus, color=TEXT, font_size="10px", font_weight="800"),
                  spacing="1", align="center", white_space="nowrap"),
        width="100%", spacing="2", align="center", wrap="wrap", class_name="seller-inventory-toolbar")
    return card(
        rx.vstack(toolbar, add_product_form,
                  rx.box(table, width="100%", overflow_x="auto", class_name="seller-inventory-scroll"),
                  spacing="3", align="stretch", width="100%"),
        padding="13px", class_name="seller-inventory-card", id="inventory", scroll_margin_top="16px")


def product_card(r) -> rx.Component:
    go = rx.redirect("/product/" + r["id"])
    return rx.box(
        rx.box(
            prod_img(r, width="100%", height="100%"),
            rx.box(pill(r["tag"], r["fg"], r["bg"], r["bd"]), position="absolute", top="10px", left="10px",
                   z_index="3"),
            rx.cond(r["is_new"] == "1",
                    rx.box("NEW", position="absolute", top="10px", right="10px", padding="4px 9px",
                           border_radius="999px", background="rgba(255,255,255,.82)", color=ACCENT, font_size="10px",
                           font_weight="800", letter_spacing="0.05em", border="1px solid rgba(255,255,255,.92)",
                           box_shadow="0 4px 12px rgba(31,67,119,.10)", z_index="3"),
                    rx.fragment()),
            position="relative", height="204px", border_radius="18px", overflow="hidden", cursor="pointer",
            background="linear-gradient(145deg, rgba(204,228,251,.72), rgba(218,222,255,.58))",
            border="1px solid rgba(255,255,255,.9)", class_name="catalog-image-frame", on_click=go),
        rx.text(r["cat"], font_size="11px", font_weight="700", letter_spacing="0.08em", color=ACCENT,
                text_transform="uppercase", margin_top="12px"),
        rx.text(r["name"], font_weight="600", font_size="15px", line_height="1.3", min_height="40px", margin_top="2px",
                cursor="pointer", on_click=go),
        rx.hstack(rx.icon("store", size=13, color=MUTED), rx.text(r["shop"], font_size="12px", color=MUTED),
                  spacing="1", align="center", margin_top="2px"),
        rx.hstack(rx.text(r["price"], font_weight="800", font_size="20px", color=PRICE_COL),
                  rx.text(r["sold"], font_size="12px", color=MUTED), justify="between", align="end", width="100%",
                  margin="8px 0 12px"),
        primary_btn(rx.icon("shopping-cart", size=15), "Add to Cart", on_click=State.add_to_cart(r["id"]),
                    width="100%", height="38px"),
        background="rgba(255,255,255,.72)", border="1px solid rgba(255,255,255,.9)", border_radius="22px",
        padding="14px", class_name="catalog-product-card", display="flex", flex_direction="column",
        box_shadow="0 14px 34px rgba(28,66,119,.10)", transition="all .2s")


def featured_product_card(r) -> rx.Component:
    return rx.hstack(
        rx.box(prod_img(r, width="100%", height="100%"), class_name="catalog-featured-image"),
        rx.vstack(
            rx.text("TOP SELLER RIGHT NOW", class_name="catalog-featured-label"),
            rx.text(r["name"], font_size="20px", font_weight="800", color=TEXT, line_height="1.2",
                    class_name="catalog-featured-name"),
            rx.hstack(rx.text(r["shop"]), rx.text("·"), rx.text(r["sold"]), rx.text("·"), rx.text(r["stock"]),
                      spacing="2", align="center", class_name="catalog-featured-meta"),
            spacing="2", align="start", min_width="0", class_name="catalog-featured-info"),
        rx.vstack(
            rx.text(r["price"], font_size="23px", font_weight="800", color=TEXT, white_space="nowrap",
                    class_name="catalog-featured-price"),
            primary_btn("Add to Cart", on_click=State.add_to_cart(r["id"]), width="132px", height="40px"),
            spacing="2", align="end", class_name="catalog-featured-actions"),
        align="center", width="100%", class_name="catalog-featured-product")


def storefront() -> rx.Component:
    return card(
        rx.hstack(
            rx.vstack(rx.hstack(rx.icon("shopping-bag", size=22, color=ACCENT),
                                rx.heading("Marketplace", size="6"), align="center", spacing="2"),
                      rx.text("Products from verified sellers across Invento, with live stock levels.", color=MUTED,
                              font_size="15px"), spacing="1", align="start"),
            rx.hstack(
                rx.input(rx.input.slot(rx.icon("search", size=16, color=MUTED)), placeholder="Search products...",
                         value=State.search, on_change=State.set_search, background="rgba(255,255,255,.58)",
                         border="1px solid rgba(255,255,255,.88)", color=TEXT, radius="large", height="42px",
                         width="250px", class_name="catalog-search"),
                rx.el.select(
                    rx.el.option("Most sold", value="Most sold"),
                    rx.el.option("Newest", value="Newest"),
                    rx.el.option("Price: Low to High", value="Price: Low to High"),
                    rx.el.option("Price: High to Low", value="Price: High to Low"),
                    value=State.catalog_sort, on_change=State.set_catalog_sort,
                    width="178px", height="42px", padding="0 12px", class_name="catalog-sort"),
                spacing="2", align="center", class_name="catalog-controls"),
            justify="between", align="center", width="100%", spacing="4", class_name="catalog-header"),
        rx.cond(State.featured_product["id"] != "", featured_product_card(State.featured_product), rx.fragment()),
        rx.hstack(
            rx.hstack(rx.text(State.store_rows.length(), font_weight="700", color=TEXT),
                      rx.text("products", color=MUTED), spacing="1", align="center"),
            rx.hstack(rx.checkbox(checked=State.hide_low_stock, on_change=State.set_hide_low_stock),
                      rx.text("Hide low stock", color=MUTED, font_size="13px"), spacing="2", align="center",
                      cursor="pointer"),
            justify="between", align="center", width="100%", margin="8px 0 14px",
            class_name="catalog-summary-row"),
        rx.grid(rx.foreach(State.store_rows, product_card), columns="4", gap="18px", width="100%",
                style={"gridTemplateColumns": "repeat(auto-fit, minmax(min(100%, 220px), 1fr))"}),
        padding="24px", class_name="storefront-glass")


RANK_GRID = "0.5fr 2.5fr 1.6fr 1fr 1fr"
POST_GRID = "0.8fr 3.4fr 2fr 2.2fr 1.4fr 1.2fr"
BUY_GRID = "1.4fr 2fr 2fr 3.4fr 1.4fr 1.6fr"


def head_row(titles, grid) -> rx.Component:
    return rx.grid(*[rx.text(t, font_size="12px", font_weight="700", letter_spacing="0.08em", color=MUTED)
                     for t in titles],
                   columns=grid, padding="14px 20px", width="100%", background=SOFT,
                   class_name="admin-table-head")


def rank_row(r) -> rx.Component:
    return rx.grid(
        rx.center(r["rank"], width="28px", height="28px", border_radius="50%", background=ACCENT_BG, color=ACCENT,
                  font_weight="800", font_size="13px"),
        rx.vstack(rx.text(r["name"], font_weight="600"),
                  rx.text("@" + r["user"], font_size="12px", color=DIM), spacing="0", align="start"),
        rx.text(r["main"], font_weight="800", color=PRICE_COL),
        rx.text(r["orders"]),
        rx.text(r["units"]),
        columns=RANK_GRID, align="center", padding="12px 20px", border_top=f"1px solid {BORDER}", width="100%",
        _hover={"background": "#f1f6fd"}, class_name="admin-table-row")


def posted_row(r) -> rx.Component:
    return rx.grid(
        rx.text("#" + r["id"], color=DIM, font_family="monospace", font_size="14px"),
        rx.text(r["name"], font_weight="600"),
        rx.vstack(rx.text(r["shop"], font_weight="600"),
                  rx.text(r["seller"], font_size="12px", color=DIM), spacing="0", align="start"),
        pill(r["tag"], r["fg"], r["bg"], r["bd"]),
        rx.text(r["price"], font_weight="500"),
        rx.text(r["sold"]),
        columns=POST_GRID, align="center", padding="12px 20px", border_top=f"1px solid {BORDER}", width="100%",
        _hover={"background": "#f1f6fd"}, class_name="admin-table-row")


def purchase_row(r) -> rx.Component:
    return rx.grid(
        rx.vstack(rx.text(r["oid"], font_weight="700"),
                  rx.text(r["time"], font_size="12px", color=DIM), spacing="0", align="start"),
        rx.vstack(rx.text(r["buyer_name"], font_weight="600"),
                  rx.text(r["buyer"], font_size="12px", color=DIM), spacing="0", align="start"),
        rx.text(r["shop"], font_weight="600"),
        rx.text(r["items"], color=MUTED, font_size="14px"),
        rx.text(r["total"], font_weight="800", color=PRICE_COL),
        rx.box(r["status"], color=r["fg"], background=r["bg"], padding="3px 12px", border_radius="999px",
               font_size="12px", font_weight="800", letter_spacing="0.04em", width="fit-content"),
        columns=BUY_GRID, align="center", padding="12px 20px", border_top=f"1px solid {BORDER}", width="100%",
        _hover={"background": "#f1f6fd"}, class_name="admin-table-row")


def table_card(icon, title, sub, heads, grid, rows, row_fn, empty_text) -> rx.Component:
    return card(
        rx.hstack(rx.icon(icon, size=22, color=ACCENT), rx.heading(title, size="6"), spacing="2", align="center"),
        rx.text(sub, color=MUTED, font_size="15px", margin_top="6px"),
        rx.box(height="1px", background=BORDER, margin="20px 0"),
        rx.cond(rows.length() > 0,
                rx.box(head_row(heads, grid),
                       rx.box(rx.foreach(rows, row_fn), max_height="460px", overflow_y="auto", width="100%",
                              class_name="admin-table-body"),
                       background=CARD, border=f"1px solid {BORDER}", border_radius="14px",
                       overflow="hidden", width="100%", class_name="admin-table-shell"),
                rx.text(empty_text, color=MUTED)), class_name="admin-table-card admin-section-panel")


def admin_metric(title, value, icon, tone) -> rx.Component:
    return card(
        rx.hstack(
            rx.center(rx.icon(icon, size=20, color=tone), width="46px", height="46px",
                      border_radius="15px", background="rgba(89,157,255,.15)",
                      border="1px solid rgba(126,182,255,.16)"),
            rx.vstack(rx.text(title, class_name="admin-metric-label"),
                      rx.text(value, class_name="admin-metric-value"),
                      spacing="0", align="start", min_width="0"),
            spacing="3", align="center", width="100%"),
        padding="17px 18px", class_name="admin-kpi-card")


def admin_preview_row(row) -> rx.Component:
    return rx.hstack(
        rx.center(rx.icon("user-round", size=17), class_name="admin-seller-avatar"),
        rx.vstack(
            rx.text(row["name"], class_name="admin-seller-name"),
            rx.text("@" + row["shop"] + " · " + row["time"], class_name="admin-seller-meta"),
            spacing="0", align="start", min_width="0"),
        rx.hstack(
            rx.button("Approve", on_click=State.approve_seller(row["user"]),
                      type="button", class_name="admin-approve-button"),
            rx.button("Reject", on_click=State.reject_seller(row["user"]),
                      type="button", class_name="admin-reject-button"),
            spacing="2", align="center", class_name="admin-verification-actions"),
        justify="between", align="center", width="100%", class_name="admin-verification-preview-row")


def admin_verification_preview() -> rx.Component:
    return card(
        rx.hstack(rx.icon("shield-check", size=19, color="#a9caff"),
                  rx.heading("Seller verification", class_name="admin-panel-title"),
                  rx.box(State.pending_count.to_string() + " pending", class_name="admin-pending-badge"),
                  spacing="2", align="center", wrap="wrap"),
        rx.text("Review each seller's ID and selfie before they can post.",
                class_name="admin-panel-subtitle"),
        rx.input(placeholder="Rejection reason, e.g. blurry ID", value=State.reject_reason,
                 on_change=State.set_reject_reason, class_name="admin-rejection-input"),
        rx.cond(State.admin_pending_rows.length() > 0,
                rx.vstack(rx.foreach(State.admin_pending_rows[:2], admin_preview_row),
                          spacing="2", width="100%", margin_top="12px"),
                rx.box(rx.icon("badge-check", size=20),
                       rx.text("No sellers are waiting for review.", class_name="admin-empty-copy"),
                       class_name="admin-empty-state")),
        padding="20px", class_name="admin-panel admin-verification-preview")


def admin_sales_week(week) -> rx.Component:
    return rx.vstack(
        rx.box(
            rx.box(width="100%", height=week["height"], class_name="admin-sales-bar-fill",
                   title=week["value"], aria_label=week["week"] + ": " + week["value"]),
            class_name="admin-sales-bar-track"),
        rx.text(week["week"], class_name="admin-sales-week-label"),
        spacing="2", align="center", width="100%", class_name="admin-sales-week")


def admin_sales_panel() -> rx.Component:
    return card(
        rx.vstack(rx.heading("Sales, last 8 weeks", class_name="admin-panel-title"),
                  rx.text("Cancelled orders excluded", class_name="admin-panel-subtitle"),
                  spacing="0", align="start"),
        rx.grid(rx.foreach(State.admin_eight_week_sales, admin_sales_week),
                columns="8", gap="12px", width="100%", class_name="admin-sales-bars"),
        padding="20px 22px 17px", class_name="admin-panel admin-sales-panel admin-sales-bars-card")


def admin_verification_summary() -> rx.Component:
    return card(
        rx.hstack(rx.icon("shield-check", size=18, color=ACCENT),
                  rx.heading("Verification", size="5"),
                  justify="start", align="center", spacing="2"),
        rx.hstack(
            rx.hstack(rx.text(State.pending_count.to_string(), class_name="admin-verification-count"),
                      rx.text("sellers waiting", class_name="admin-verification-summary-label"),
                      spacing="2", align="baseline"),
            rx.button("Review", on_click=State.set_admin_section("verification"), type="button",
                      class_name="admin-verification-review"),
            justify="between", align="center", width="100%"),
        padding="17px", class_name="admin-panel admin-verification-summary")


def admin_top_buyer(row) -> rx.Component:
    return rx.hstack(
        rx.center(row["rank"], class_name="admin-sidebar-rank"),
        rx.vstack(rx.text(row["name"], class_name="admin-sidebar-seller-name"),
                  rx.text("@" + row["user"], class_name="admin-sidebar-seller-meta"),
                  spacing="0", align="start", min_width="0"),
        rx.vstack(rx.text(row["main"], class_name="admin-sidebar-seller-revenue"),
                  rx.text(row["orders"] + " orders · " + row["units"] + " units",
                          class_name="admin-sidebar-seller-meta"),
                  spacing="0", align="end", margin_left="auto"),
        spacing="3", align="center", width="100%", class_name="admin-sidebar-seller-row admin-top-buyer-row")


def admin_top_buyers_card() -> rx.Component:
    return card(
        rx.hstack(rx.icon("crown", size=19, color=ACCENT), rx.heading("Top buyers", size="5"),
                  spacing="2", align="center"),
        rx.text("Ranked by total spent.", class_name="admin-sidebar-card-subtitle"),
        rx.cond(State.top_buyers.length() > 0,
                rx.vstack(rx.foreach(State.top_buyers[:3], admin_top_buyer),
                          spacing="0", width="100%"),
                rx.text("No purchases yet.", class_name="admin-sidebar-empty")),
        padding="18px 20px", class_name="admin-panel admin-top-buyers-card")


def admin_overview() -> rx.Component:
    metrics = rx.grid(
        admin_metric("Sellers", State.admin_seller_count, "store", "#438bd4"),
        admin_metric("Buyers", State.admin_buyer_count, "users-round", "#24a89a"),
        admin_metric("Total orders", State.admin_order_count, "clipboard-list", "#db9e28"),
        admin_metric("Total sales", State.admin_sales_text, "wallet", "#8b70d6"),
        columns="4", gap="14px", width="100%", class_name="admin-kpi-grid")
    primary = rx.vstack(admin_sales_panel(), admin_top_buyers_card(),
                        spacing="4", width="100%", class_name="admin-overview-primary")
    aside = rx.vstack(
        admin_verification_summary(),
        admin_sidebar_sellers(),
        admin_quick_links(),
        spacing="4", width="100%", class_name="admin-overview-aside")
    return rx.vstack(metrics, rx.box(primary, aside, class_name="admin-overview-layout"),
                     spacing="4", width="100%", class_name="admin-section-panel")


def admin_nav_button(title: str, section: str, icon: str) -> rx.Component:
    active = State.admin_section == section
    return rx.button(
        rx.hstack(rx.icon(icon, size=18), rx.text(title, class_name="admin-nav-item-label"),
                  spacing="3", align="center", width="100%"),
        on_click=State.set_admin_section(section), type="button", title=title, aria_label=title,
        aria_current=rx.cond(active, "page", "false"),
        class_name=rx.cond(active, "admin-nav-item admin-nav-item-active", "admin-nav-item"))


def admin_nav_rail() -> rx.Component:
    return rx.vstack(
        rx.hstack(logo("38px"),
                  rx.vstack(rx.text("INVENTO", class_name="admin-sidebar-brand-name"),
                            rx.text("ADMIN WORKSPACE", class_name="admin-sidebar-brand-caption"),
                            spacing="0", align="start"),
                  spacing="3", align="center", class_name="admin-sidebar-brand"),
        rx.text("WORKSPACE", class_name="admin-nav-section-label"),
        admin_nav_button("Dashboard", "overview", "layout-dashboard"),
        admin_nav_button("Sellers", "sellers", "store"),
        admin_nav_button("Buyers", "buyers", "users-round"),
        admin_nav_button("Verification", "verification", "shield-check"),
        admin_nav_button("Purchases", "orders", "trophy"),
        admin_nav_button("Posted items", "products", "package"),
        rx.box(flex="1", min_height="20px", class_name="admin-nav-spacer"),
        rx.link(rx.hstack(rx.icon("settings", size=18), rx.text("Settings", class_name="admin-nav-item-label"),
                          spacing="3", align="center", width="100%"),
                href="/settings", title="Settings", aria_label="Settings", class_name="admin-nav-item"),
        rx.button(rx.hstack(rx.icon("log-out", size=18), rx.text("Log out", class_name="admin-nav-item-label"),
                            spacing="3", align="center", width="100%"),
                  on_click=State.logout, type="button", title="Log out", aria_label="Log out",
                  class_name="admin-nav-item admin-nav-logout"),
        spacing="2", align="stretch", class_name="admin-nav-rail")


def admin_sidebar_seller(row) -> rx.Component:
    return rx.hstack(
        rx.center(row["rank"], class_name="admin-sidebar-rank"),
        rx.vstack(rx.text(row["name"], class_name="admin-sidebar-seller-name"),
                  rx.text(row["orders"] + " orders", class_name="admin-sidebar-seller-meta"),
                  spacing="0", align="start", min_width="0"),
        rx.text(row["main"], class_name="admin-sidebar-seller-revenue"),
        spacing="2", align="center", width="100%", class_name="admin-sidebar-seller-row")


def admin_sidebar_sellers() -> rx.Component:
    return card(
        rx.hstack(rx.icon("trophy", size=17, color=ACCENT), rx.heading("Top sellers", size="5"),
                  justify="start", align="center", spacing="2"),
        rx.text("Ranked by revenue.", class_name="admin-sidebar-card-subtitle"),
        rx.cond(State.top_sellers.length() > 0,
                rx.vstack(rx.foreach(State.top_sellers[:4], admin_sidebar_seller),
                          spacing="2", width="100%"),
                rx.text("Sales rankings will appear here.", class_name="admin-sidebar-empty")),
        rx.button("View all sellers", on_click=State.set_admin_section("sellers"), type="button",
                  class_name="admin-sidebar-view-all"),
        padding="17px", class_name="admin-panel admin-sidebar-card")


def admin_quick_link(title: str, subtitle: str, section: str, icon: str) -> rx.Component:
    return rx.button(
        rx.hstack(rx.center(rx.icon(icon, size=16), class_name="admin-quick-link-icon"),
                  rx.vstack(rx.text(title, class_name="admin-quick-link-title"),
                            rx.text(subtitle, class_name="admin-quick-link-subtitle"),
                            spacing="0", align="start", min_width="0"),
                  rx.icon("chevron-right", size=15, class_name="admin-quick-link-arrow"),
                  spacing="2", align="center", width="100%"),
        on_click=State.set_admin_section(section), type="button", class_name="admin-quick-link")


def admin_quick_links() -> rx.Component:
    return card(
        rx.hstack(rx.icon("layers-2", size=17, color=ACCENT), rx.heading("Quick links", size="5"),
                  justify="start", align="center", spacing="2"),
        rx.vstack(
            admin_quick_link("Seller verification", "Review submitted IDs", "verification", "shield-check"),
            admin_quick_link("Purchases", "Order activity", "orders", "receipt"),
            admin_quick_link("Posted items", "Manage the catalog", "products", "package"),
            spacing="2", width="100%"),
        padding="17px", class_name="admin-panel admin-sidebar-card admin-quick-links-card")


def admin_section_content() -> rx.Component:
    sellers = table_card("store", "Top sellers", "Sellers ranked by revenue (cancelled orders excluded).",
                         ["#", "SELLER", "REVENUE", "ORDERS", "UNITS"], RANK_GRID,
                         State.top_sellers, rank_row, "No sales yet.")
    buyers = table_card("users-round", "Top buyers", "Buyers ranked by total spend (cancelled orders excluded).",
                        ["#", "BUYER", "SPENT", "ORDERS", "UNITS"], RANK_GRID,
                        State.top_buyers, rank_row, "No purchases yet.")
    purchases = table_card("receipt", "Purchases", "Every order and the buyer and seller involved.",
                           ["ORDER", "BOUGHT BY", "SOLD BY", "ITEMS", "TOTAL", "STATUS"], BUY_GRID,
                           State.purchase_rows, purchase_row, "No purchases yet.")
    posted_items = table_card("package-search", "Posted items", "Every item and the seller who posted it.",
                              ["ID", "ITEM", "POSTED BY", "STOCK", "PRICE", "SOLD"], POST_GRID,
                              State.admin_posted_rows, posted_row, "No items match your search.")
    product_section = rx.box(posted_items, width="100%", class_name="admin-section-panel")
    return rx.cond(
        State.admin_section == "overview", admin_overview(),
        rx.cond(State.admin_section == "sellers", sellers,
                rx.cond(State.admin_section == "buyers", buyers,
                        rx.cond(State.admin_section == "verification", verify_panel(),
                                rx.cond(State.admin_section == "orders", purchases, product_section)))))


def admin_console() -> rx.Component:
    header = rx.hstack(
        rx.vstack(rx.text(rx.cond(State.admin_section == "overview", "INVENTO ADMIN", "ADMIN WORKSPACE"),
                          class_name="admin-eyebrow"),
                  rx.heading(State.admin_section_title, class_name="admin-page-title"),
                  spacing="0", align="start", min_width="0"),
        rx.hstack(
            rx.cond(State.admin_section == "products",
                    rx.input(rx.input.slot(rx.icon("search", size=16)),
                            placeholder="Search posted items...", value=State.admin_search,
                            on_change=State.set_admin_search, class_name="admin-header-search"),
                    rx.fragment()),
            rx.button(rx.icon("shield-check", size=16), rx.text("Review queue"),
                     on_click=State.set_admin_section("verification"), type="button",
                     class_name="admin-header-cta"),
            rx.box(avatar("42px", "15px"), class_name="admin-header-avatar"),
            spacing="3", align="center", class_name="admin-header-actions"),
        justify="between", align="center", width="100%", class_name="admin-page-header")
    main = rx.vstack(header, admin_section_content(), spacing="4", width="100%",
                     class_name="admin-main-content")
    return page(rx.box(admin_nav_rail(), main, class_name="admin-console"))


def dashboard_stock_row(r) -> rx.Component:
    return rx.vstack(
        rx.hstack(rx.text(r["name"], font_size="14px", font_weight="700", color="white"),
                  rx.text(r["left"], font_size="13px", color="rgba(255,255,255,.78)"),
                  justify="between", align="center", width="100%", spacing="2"),
        rx.box(rx.box(width=r["percent"], height="100%", border_radius="999px", background=r["bar"],
                      class_name="dashboard-stock-fill"),
               height="7px", width="100%", border_radius="999px", background="rgba(255,255,255,.18)",
               overflow="hidden"),
        spacing="2", width="100%", class_name="dashboard-stock-row")


def hero() -> rx.Component:
    shop_button = rx.link(
        rx.button("Shop now", class_name="dashboard-hero-primary"),
        href="#storefront", text_decoration="none")
    inventory_button = rx.link(
        rx.button(rx.cond(State.is_admin, "View monitoring", "View inventory"),
                  class_name="dashboard-hero-secondary"),
        href=rx.cond(State.is_admin, "#monitor", rx.cond(State.is_seller, "#inventory", "#storefront")),
        text_decoration="none")
    return rx.box(
        rx.grid(
            rx.vstack(
                rx.box(rx.hstack(rx.box(class_name="dashboard-live-dot"),
                                 rx.text("Live stock tracking", font_size="14px", font_weight="700"),
                                 spacing="2", align="center"),
                       class_name="dashboard-live-pill"),
                rx.heading("Inventory,\nmade simple.", font_size="clamp(38px, 5vw, 64px)", font_weight="800",
                           color="white", line_height=".98", letter_spacing="-0.045em", max_width="520px",
                           class_name="dashboard-hero-title"),
                rx.text("Track stock in real time, manage products with ease and let customers order in a few clicks.",
                        color="rgba(237,245,255,.86)", font_size="16px", max_width="520px", line_height="1.55"),
                rx.hstack(shop_button, inventory_button, spacing="3", wrap="wrap", class_name="dashboard-hero-buttons"),
                spacing="4", align="start", class_name="dashboard-hero-copy"),
            rx.box(
                rx.vstack(
                    rx.hstack(rx.text("Stock overview", font_size="18px", font_weight="800", color="white"),
                              rx.text("Updated just now", font_size="13px", color="rgba(255,255,255,.65)"),
                              justify="between", align="center", width="100%", spacing="2"),
                    rx.vstack(rx.foreach(State.dashboard_stock_rows, dashboard_stock_row),
                              spacing="3", width="100%", class_name="dashboard-stock-list"),
                    spacing="4", width="100%", class_name="dashboard-stock-panel"),
                rx.cond(
                    State.dashboard_order_alert["id"] != "",
                    rx.box(
                        rx.vstack(
                            rx.text("Recent order #" + State.dashboard_order_alert["id"],
                                    font_size="14px", font_weight="800", color="white"),
                            rx.text(State.dashboard_order_alert["items"] + " · " +
                                    State.dashboard_order_alert["status"],
                                    font_size="12px", font_weight="600", color="rgba(255,255,255,.86)"),
                            spacing="0", align="start"),
                        class_name="dashboard-order-toast"),
                    rx.fragment()),
                rx.cond(
                    State.dashboard_low_stock["name"] != "",
                    rx.box(
                        rx.vstack(
                            rx.text("Low stock alert", font_size="14px", font_weight="800", color="white"),
                            rx.text(State.dashboard_low_stock["name"] + " · " + State.dashboard_low_stock["left"],
                                    font_size="12px", font_weight="600", color="rgba(255,255,255,.9)"),
                            spacing="0", align="start"),
                        class_name="dashboard-low-stock-toast"),
                    rx.fragment()),
                class_name="dashboard-hero-visual"),
            columns="1fr 1fr", gap="clamp(24px, 4vw, 56px)", align="center", width="100%",
            class_name="dashboard-hero-grid"),
        class_name="dashboard-hero")


def step(icon, title, text) -> rx.Component:
    return rx.vstack(
        rx.center(rx.icon(icon, size=24, color=ACCENT), width="60px", height="60px", border_radius="50%",
                  border="1px solid #b5cff5", background=CARD, backdrop_filter="blur(16px)",
                  box_shadow="0 5px 14px rgba(26,115,217,0.10)"),
        rx.text(title, font_weight="700", font_size="15px", text_align="center"),
        rx.text(text, color=MUTED, font_size="14px", text_align="center", max_width="250px", line_height="1.55"),
        spacing="3", align="center", flex_shrink="0")


def dots() -> rx.Component:
    return rx.box(flex="1", min_width="40px", border_top="2px dashed #b5cff5", margin_top="39px")


def how_it_works() -> rx.Component:
    return card(
        rx.heading("How It Works", size="7", text_align="center"),
        rx.hstack(step("layout-grid", "Browse the storefront", "Pick products with live stock levels and clear peso prices."),
                  dots(),
                  step("shopping-cart", "Add to your cart", "Review quantities and your total before you order."),
                  dots(),
                  step("package-check", "Submit and sync", "Your order is saved and the inventory updates instantly."),
        align="start", justify="center", width="100%", margin_top="24px", spacing="3"),
        padding="30px 28px")


def why_band() -> rx.Component:
    feats = [("refresh-cw", "Real-time stock sync", "Seller changes appear in the storefront instantly."),
             ("shield-check", "Verified sellers", "Every seller is ID-verified by an admin before posting."),
             ("banknote", "Peso pricing", "Clear Philippine Peso prices on every product."),
             ("lock", "Secure accounts", "Protected login with password management.")]
    tiles = [rx.vstack(
        rx.center(rx.icon(i, size=21, color="white"), width="50px", height="50px", border_radius="50%",
                  background="rgba(255,255,255,0.12)", border="1px solid rgba(255,255,255,0.28)"),
        rx.text(t, font_weight="700", color="white", text_align="center"),
        rx.text(d, color="rgba(255,255,255,0.78)", font_size="14px", text_align="center", line_height="1.55"),
        spacing="2", align="center") for i, t, d in feats]
    return rx.box(
        rx.heading("Why Invento", size="7", color="white", text_align="center"),
        rx.grid(*tiles, columns="4", gap="20px", margin_top="24px", width="100%"),
        background="linear-gradient(135deg, #12366b 0%, #1757a5 55%, #2877bf 100%)", border_radius="22px",
        padding="34px 28px", width="100%", box_shadow="0 14px 34px rgba(13,74,168,0.16)")


def seller_navigation_item(title: str, href: str, icon: str, section: str = "") -> rx.Component:
    active = ((State.router.page.path == "/") & (State.seller_section == section)
              if section else State.router.page.path == href)
    link_props = {"href": href, "text_decoration": "none", "class_name": rx.cond(
        active, "seller-nav-item seller-nav-item-active", "seller-nav-item")}
    if section:
        link_props["on_click"] = State.set_seller_section(section)
    return rx.link(
        rx.hstack(rx.icon(icon, size=14), rx.text(title, font_size="11px", font_weight="700"),
                  spacing="2", align="center"),
        **link_props)


def seller_sidebar() -> rx.Component:
    account_status = rx.cond(
        State.seller_status == "verified", "Verified",
        rx.cond(State.seller_status == "pending", "Pending review", "Not verified"))
    account_status_class = rx.cond(
        State.seller_status == "verified", "seller-account-status seller-account-status-verified",
        rx.cond(State.seller_status == "pending",
                "seller-account-status seller-account-status-pending",
                "seller-account-status seller-account-status-unverified"))
    return rx.vstack(
        rx.link(
            rx.hstack(logo("24px"), rx.text("INVENTO", font_size="13px", font_weight="900",
                                           letter_spacing=".16em", color=TEXT),
                      spacing="2", align="center"),
            href="/#seller-dashboard", on_click=State.set_seller_section("dashboard"),
            text_decoration="none", class_name="seller-nav-brand"),
        rx.vstack(
            seller_navigation_item("Dashboard", "/#seller-dashboard", "layout-dashboard", "dashboard"),
            seller_navigation_item("My Inventory", "/#inventory", "package", "inventory"),
            seller_navigation_item("Orders", "/orders", "clipboard-list"),
            seller_navigation_item("Storefront", "/#storefront", "store", "storefront"),
            seller_navigation_item("Edit Profile", "/settings", "user-round"),
            spacing="1", width="100%", align="stretch", class_name="seller-sidebar-nav"),
        rx.box(flex="1", min_height="12px"),
        rx.link(
            rx.vstack(
                rx.hstack(avatar("31px", "12px"),
                          rx.vstack(rx.text(State.display_name, font_size="10px", font_weight="800",
                                            color=TEXT, white_space="nowrap", overflow="hidden",
                                            text_overflow="ellipsis", max_width="92px"),
                                    rx.text("Seller account", font_size="9px", color=MUTED),
                                    spacing="0", align="start", min_width="0"),
                          spacing="2", align="center", width="100%"),
                rx.box(account_status, class_name=account_status_class),
                spacing="2", align="start", width="100%", class_name="seller-account-summary"),
            href="/profile", text_decoration="none", class_name="seller-account-link"),
        spacing="3", align="stretch", class_name="seller-sidebar")


def seller_dashboard() -> rx.Component:
    header = rx.hstack(
        rx.vstack(
            rx.box("SELLER CENTER", class_name="seller-eyebrow"),
            rx.heading("My Shop Inventory", size="6", color=TEXT, class_name="seller-page-title"),
            rx.text("Add products, update stock and pricing, or remove listings. "
                    "Low stock (<5) and over-stock (>50) are tagged automatically.",
                    color=MUTED, font_size="10px", line_height="1.45", max_width="470px"),
            spacing="1", align="start"),
        rx.button(
            rx.icon(rx.cond(State.can_post, "plus", "lock-keyhole"), size=13),
            rx.text("Add product", font_size="10px", font_weight="750"),
            on_click=State.open_seller_product_form, type="button",
            disabled=~State.can_post, height="34px", padding="0 14px", border="none",
            border_radius="10px", background=rx.cond(State.can_post, ACCENT, "#8ca4c5"),
            color="white", box_shadow="0 7px 16px rgba(27,65,123,.18)",
            cursor=rx.cond(State.can_post, "pointer", "not-allowed"),
            _disabled={"opacity": "0.68", "cursor": "not-allowed"},
            class_name="seller-add-product-button"),
        justify="between", align="center", width="100%", wrap="wrap", spacing="3",
        id="seller-dashboard", class_name="seller-page-header")
    main = rx.vstack(
        header,
        rx.cond(State.needs_verify, verify_banner(), rx.fragment()),
        rx.grid(
            stat("My products", State.total_skus, "package", ACCENT),
            stat("Low stock alerts", State.low_count, "triangle-alert", "#b91c1c"),
            stat("Inventory value", State.stock_value, "wallet", "#047857"),
            columns="3", gap="10px", width="100%", class_name="seller-stats-grid"),
        inventory_panel(),
        rx.box(storefront(), id="storefront", width="100%", scroll_margin_top="18px"),
        spacing="3", width="100%", min_width="0", align="stretch", class_name="seller-main")
    return rx.box(seller_sidebar(), main, class_name="seller-workspace")


def dashboard_content() -> rx.Component:
    buyer_dashboard = page(
        hero(),
        rx.box(storefront(), id="storefront", width="100%", scroll_margin_top="90px"))
    return rx.cond(
        State.is_admin, admin_console(),
        rx.cond(State.is_seller, page(seller_dashboard()), buyer_dashboard))


def index() -> rx.Component:
    return rx.cond(State.logged_in, dashboard_content(), welcome_page())


def login_route() -> rx.Component:
    return rx.cond(State.logged_in, dashboard_content(), auth_screen())


def register_route() -> rx.Component:
    return rx.cond(State.logged_in, dashboard_content(), auth_screen())


def action_btn(*content, on_click, **props) -> rx.Component:
    style = dict(height="44px", padding="0 28px", background=ACTION_BLUE, color="white", cursor="pointer",
                 radius="medium", font_weight="800", letter_spacing="0.03em",
                 box_shadow="0 8px 20px rgba(18,54,107,0.24)",
                 _hover={"filter": "brightness(1.08)", "transform": "translateY(-1px)"},
                 _disabled={"opacity": "0.5", "cursor": "not-allowed"})
    style.update(props)
    return rx.button(*content, on_click=on_click, **style)


def outline_btn(*content, on_click, **props) -> rx.Component:
    style = dict(height="44px", padding="0 24px", background=ACCENT_BG, color=ACCENT_DK, cursor="pointer",
                 radius="medium", font_weight="700", border=f"1px solid {BORDER}",
                 _hover={"background": "#dce9f8", "border_color": ACCENT})
    style.update(props)
    return rx.button(*content, on_click=on_click, **style)


CART_GRID = "40px 4.2fr 1.2fr 1.6fr 1.2fr 1fr"


def cart_line(r) -> rx.Component:
    shop = rx.hstack(
        rx.checkbox(checked=r["checked"] == "1", on_change=lambda v: State.toggle_shop(r["seller"])),
        rx.icon("store", size=18, color=ACCENT), rx.text(r["shop"], font_weight="700"),
        spacing="3", align="center", padding="14px 20px", background=SOFT, border=f"1px solid {BORDER}",
        border_radius="14px 14px 0 0", width="100%", margin_top="16px")
    item = rx.grid(
        rx.checkbox(checked=r["checked"] == "1", on_change=lambda v: State.toggle_item(r["pid"])),
        rx.hstack(art_box(r, size="84px", height="64px"), rx.text(r["name"], font_weight="600"), spacing="3",
                  align="center", cursor="pointer", on_click=rx.redirect("/product/" + r["pid"])),
        rx.text(r["price"], color=MUTED),
        rx.hstack(small_btn("−", State.cart_dec(r["pid"])), rx.box(r["qty"], min_width="38px", text_align="center",
                                                                   font_weight="700"),
                  small_btn("+", State.cart_inc(r["pid"])), spacing="1", align="center"),
        rx.text(r["line"], font_weight="800", color=PRICE_COL),
        small_btn("Delete", State.cart_remove(r["pid"]), "#b91c1c", "#fee2e2", "#fca5a5"),
        columns=CART_GRID, align="center", padding="14px 20px", border=f"1px solid {BORDER}", border_top="none",
        background=CARD, width="100%")
    return rx.cond(r["t"] == "shop", shop, item)


def cart_page() -> rx.Component:
    head = rx.grid(rx.box(), rx.text("Product"), rx.text("Unit Price"), rx.text("Quantity"), rx.text("Total Price"),
                   rx.text("Actions"), columns=CART_GRID, padding="14px 20px", background=CARD,
                   border=f"1px solid {BORDER}", border_radius="14px", color=MUTED, font_size="13px",
                   font_weight="600", width="100%")
    bar = rx.hstack(
        rx.hstack(rx.checkbox(checked=State.all_checked == "1", on_change=lambda v: State.toggle_all()),
                  rx.text("Select All", font_weight="600"), rx.text("(" + State.sel_count.to_string() + " selected)",
                                                                       color=MUTED, font_size="13px"),
                  small_btn("Delete", State.delete_selected, "#b91c1c", "#fee2e2", "#fca5a5"),
                  spacing="3", align="center"),
        rx.hstack(rx.text("Total (" + State.sel_count.to_string() + " items):", color=MUTED),
                  rx.text(State.sel_total_text, font_size="24px", font_weight="800", color=PRICE_COL),
                  action_btn("Check Out", on_click=State.go_checkout, margin_left="14px"),
                  spacing="2", align="center"),
        justify="between", align="center", width="100%", padding="16px 24px", background=CARD,
        border=f"1px solid {BORDER}", border_radius="16px", box_shadow="0 -6px 24px rgba(11,42,91,0.10)",
        backdrop_filter="blur(22px) saturate(145%)",
        position="sticky", bottom="12px", z_index="5", margin_top="20px")
    empty = card(rx.vstack(rx.icon("shopping-cart", size=46, color=DIM),
                           rx.text("Your shopping cart is empty", font_size="18px", font_weight="700"),
                           rx.text("Browse the marketplace and add products you like.", color=MUTED),
                           action_btn("Go Shopping", on_click=rx.redirect("/")),
                           align="center", spacing="3", padding="30px"))
    return page(rx.heading("Shopping Cart", size="7"),
                rx.cond(State.cart_count > 0,
                        rx.vstack(head, rx.foreach(State.cart_flat, cart_line), bar, spacing="0", width="100%"),
                        empty))


def checkout_line(r) -> rx.Component:
    shop = rx.hstack(rx.icon("store", size=18, color=ACCENT), rx.text(r["shop"], font_weight="700"), spacing="2",
                     align="center", padding="12px 20px", background=SOFT, border=f"1px solid {BORDER}",
                     border_radius="12px 12px 0 0", width="100%", margin_top="14px")
    item = rx.grid(rx.hstack(art_box(r, size="72px", height="56px"), rx.text(r["name"], font_weight="600"),
                             spacing="3", align="center"),
                   rx.text(r["price"], color=MUTED), rx.text("x" + r["qty"], color=MUTED),
                   rx.text(r["line"], font_weight="700", color=PRICE_COL, text_align="right"),
                   columns="4fr 1.2fr 0.8fr 1.4fr", align="center", padding="12px 20px",
                   border=f"1px solid {BORDER}", border_top="none", background=CARD, width="100%")
    foot = rx.hstack(rx.hstack(rx.icon("truck", size=16, color=ACCENT),
                               rx.text("Shipping: Standard Local", font_size="13px", color=MUTED),
                               rx.text(r["ship"], font_size="13px", font_weight="700"), spacing="2", align="center"),
                     rx.text("Order Total (" + r["count"] + " item):", color=MUTED, font_size="13px"),
                     rx.text(r["total"], font_weight="800", color=PRICE_COL),
                     justify="between", align="center", padding="12px 20px", border=f"1px solid {BORDER}",
                     border_top="none", border_radius="0 0 12px 12px", background=SOFT, width="100%")
    return rx.cond(r["t"] == "shop", shop, rx.cond(r["t"] == "item", item, foot))


def pay_tile(name, icon) -> rx.Component:
    active = State.pay_method == name
    return rx.hstack(rx.icon(icon, size=18), rx.text(name, font_weight="600", font_size="14px"),
                     on_click=State.set_pay_method(name), spacing="2", align="center", cursor="pointer",
                     padding="10px 16px", border_radius="10px", background=rx.cond(active, ACCENT_BG, CARD),
                     color=rx.cond(active, ACCENT, TEXT),
                     border=rx.cond(active, f"1.5px solid {ACCENT}", f"1px solid {BORDER}"))


def sum_row(label_, value, **props) -> rx.Component:
    return rx.hstack(rx.text(label_, color=MUTED, **props), rx.text(value, font_weight="600", **props),
                     justify="between", width="100%")


def checkout_page() -> rx.Component:
    address = card(
        rx.hstack(rx.icon("map-pin", size=20, color=PRICE_COL), rx.heading("Delivery Address", size="5"),
                  spacing="2", align="center"),
        rx.cond(State.addr_ok,
                rx.hstack(rx.vstack(rx.text(State.shipping_name + "  |  " + State.shipping_phone, font_weight="700"),
                                    rx.text(State.addr_line, color=MUTED), spacing="1", align="start"),
                          small_btn("Change", rx.redirect("/settings#addresses"), ACCENT, ACCENT_BG, "#b5cff5"),
                          justify="between", align="center", width="100%", margin_top="12px"),
                rx.hstack(rx.text("You have no delivery address yet. Add your name, phone and address to continue.",
                                  color="#b91c1c", font_size="14px"),
                          small_btn("Add address", rx.redirect("/settings#addresses"), ACCENT, ACCENT_BG, "#b5cff5"),
                          justify="between", align="center", width="100%", margin_top="12px")),
        padding="22px 28px")
    products = card(
        rx.heading("Products Ordered", size="5"),
        rx.grid(rx.text("Product"), rx.text("Unit Price"), rx.text("Qty"), rx.text("Item Subtotal", text_align="right"),
                columns="4fr 1.2fr 0.8fr 1.4fr", color=MUTED, font_size="13px", font_weight="600",
                padding="10px 20px 0", width="100%"),
        rx.foreach(State.checkout_rows, checkout_line), padding="22px 28px")
    voucher = card(
        rx.hstack(rx.icon("ticket", size=20, color=PRICE_COL), rx.heading("Invento Voucher", size="5"),
                  spacing="2", align="center"),
        rx.text("Try WELCOME100 (₱100 off, min. spend ₱1,000) or FREESHIP (free shipping).", color=MUTED,
                font_size="13px", margin="6px 0 12px"),
        rx.hstack(rx.input(placeholder="Enter voucher code", value=State.voucher_code, on_change=State.set_voucher_code,
                           background="#ffffff", border=f"1px solid {BORDER}", color=TEXT, radius="large",
                           height="42px", flex="1", max_width="320px"),
                  primary_btn("Apply", on_click=State.apply_voucher, height="42px", padding="0 24px"),
                  rx.cond(State.voucher_applied != "",
                          rx.hstack(rx.icon("circle-check", size=16, color="#059669"),
                                    rx.text(State.voucher_applied + " applied", font_size="13px", color="#047857",
                                            font_weight="600"),
                                    small_btn("Remove", State.remove_voucher), spacing="2", align="center"),
                          rx.fragment()),
                  spacing="3", align="center", wrap="wrap"), padding="22px 28px")
    payment = card(
        rx.hstack(rx.icon("credit-card", size=20, color=PRICE_COL), rx.heading("Payment Method", size="5"),
                  spacing="2", align="center"),
        rx.hstack(*[pay_tile(n, i) for n, i in PAY_METHODS], spacing="3", wrap="wrap", margin_top="14px"),
        rx.text("Online payments are completed from your My Purchases page after you place the order (demo).",
                color=DIM, font_size="12px", margin_top="10px"),
        rx.box(height="1px", background=BORDER, margin="20px 0"),
        rx.vstack(sum_row("Merchandise Subtotal", State.merch_text), sum_row("Shipping Subtotal", State.ship_text),
                  rx.cond(State.has_discount, sum_row("Voucher Discount", State.disc_text), rx.fragment()),
                  rx.hstack(rx.text("Total Payment", font_size="16px", font_weight="700"),
                            rx.text(State.total_text, font_size="28px", font_weight="800", color=PRICE_COL),
                            justify="between", align="center", width="100%", margin_top="6px"),
                  spacing="2", width="100%", max_width="440px", margin_left="auto"),
        rx.hstack(rx.text("Free shipping per shop on orders of ₱2,000 or more.", color=DIM, font_size="12px"),
                  action_btn("Place Order", on_click=State.place_order, disabled=~State.checkout_has_items,
                             height="48px", padding="0 44px"),
                  justify="between", align="center", width="100%", margin_top="18px"), padding="22px 28px")
    return page(rx.heading("Checkout", size="7"),
                rx.cond(State.checkout_has_items,
                        rx.vstack(address, products, voucher, payment, spacing="5", width="100%"),
                        card(rx.vstack(rx.text("No items selected for checkout.", font_weight="700"),
                                       action_btn("Back to Cart", on_click=rx.redirect("/cart")),
                                       align="center", spacing="3", padding="24px"))))


def order_line(r) -> rx.Component:
    head = rx.hstack(
        rx.hstack(rx.icon("store", size=18, color=ACCENT), rx.text(r["shop"], font_weight="700"),
                  rx.text("·  Order " + r["oid"] + "  ·  Buyer: " + r["buyer"], color=MUTED, font_size="12px"),
                  spacing="2", align="center"),
        rx.box(r["status"], padding="4px 12px", border_radius="999px", font_size="12px", font_weight="800",
               letter_spacing="0.05em", color=r["fg"], background=r["bg"]),
        justify="between", align="center", padding="14px 20px", background=SOFT, border=f"1px solid {BORDER}",
        border_radius="14px 14px 0 0", width="100%", margin_top="18px")
    item = rx.hstack(rx.hstack(art_box(r, size="84px", height="64px"),
                               rx.vstack(rx.text(r["name"], font_weight="600"), rx.text(r["qty"], color=MUTED,
                                                                                         font_size="13px"),
                                         spacing="1", align="start"), spacing="3", align="center"),
                     rx.text(r["price"], font_weight="600", color=PRICE_COL), justify="between", align="center",
                     padding="14px 20px", border=f"1px solid {BORDER}", border_top="none", background=CARD,
                     width="100%")
    foot = rx.vstack(
        rx.hstack(rx.text(r["note"], color=MUTED, font_size="13px"),
                  rx.hstack(rx.text("Order Total:", color=MUTED), rx.text(r["total"], font_size="22px",
                                                                         font_weight="800", color=PRICE_COL),
                            spacing="2", align="center"), justify="between", align="center", width="100%"),
        rx.hstack(rx.text(r["method"] + "  ·  Shipping " + r["ship"] + "  ·  " + r["time"], color=DIM,
                          font_size="12px"),
                  rx.hstack(rx.cond(r["pay"] == "1", action_btn("Pay Now", on_click=State.pay_order(r["id"]),
                                                               height="40px", padding="0 22px"), rx.fragment()),
                            rx.cond(r["receive"] == "1", action_btn("Order Received", on_click=State.receive_order(r["id"]),
                                                                    height="40px", padding="0 22px"), rx.fragment()),
                            rx.cond(r["ship_it"] == "1", action_btn("Ship Order", on_click=State.ship_order(r["id"]),
                                                                   height="40px", padding="0 22px"), rx.fragment()),
                            rx.cond(r["again"] == "1", action_btn("Buy Again", on_click=State.buy_again(r["id"]),
                                                                 height="40px", padding="0 22px"), rx.fragment()),
                            rx.cond(r["cancel"] == "1", outline_btn("Cancel Order", on_click=State.cancel_order(r["id"]),
                                                                    height="40px", padding="0 22px",
                                                                    background=CARD, color=MUTED,
                                                                    border=f"1px solid {BORDER}"), rx.fragment()),
                            spacing="2", wrap="wrap"),
                  justify="between", align="center", width="100%", wrap="wrap", spacing="3"),
        spacing="3", padding="16px 20px", border=f"1px solid {BORDER}", border_top="none",
        border_radius="0 0 14px 14px", background=SOFT, width="100%")
    return rx.cond(r["t"] == "head", head, rx.cond(r["t"] == "item", item, foot))


def tab_chip(t) -> rx.Component:
    active = State.order_tab == t["name"]
    return rx.hstack(rx.text(t["name"], font_weight="600", font_size="14px"),
                     rx.cond(t["count"] != "", rx.box(t["count"], background=ACCENT, color="white", font_size="11px",
                                                      font_weight="700", padding="0 7px", border_radius="999px"),
                             rx.fragment()),
                     on_click=State.set_order_tab(t["name"]), spacing="2", align="center", cursor="pointer",
                     padding="10px 18px", border_radius="12px", background=rx.cond(active, ACCENT_BG, "transparent"),
                     color=rx.cond(active, ACCENT, MUTED),
                     border=rx.cond(active, f"1px solid {ACCENT}", "1px solid transparent"),
                     _hover={"color": ACCENT})


def orders() -> rx.Component:
    return page(
        rx.heading(rx.cond(State.is_seller, "My Orders", "My Purchases"), size="7"),
        rx.hstack(rx.foreach(State.order_tabs, tab_chip), spacing="1", wrap="wrap", background=CARD,
                  border=f"1px solid {BORDER}", border_radius="16px", padding="6px", width="100%"),
        rx.cond(State.has_orders,
                rx.vstack(rx.foreach(State.order_rows, order_line), spacing="0", width="100%"),
                card(rx.vstack(rx.icon("package-open", size=44, color=DIM), rx.text("No orders yet", font_weight="700",
                                                                                     font_size="18px"),
                               rx.text("Orders in this tab will appear here.", color=MUTED), align="center",
                               spacing="2", padding="30px"))))


def product_page() -> rx.Component:
    d = State.detail
    detail = card(
        rx.grid(
            rx.box(rx.center(prod_img(d, width="100%", height="100%"), width="100%", height="100%", padding="20px"),
                   height="420px", border_radius="16px", border=f"1px solid {BORDER}",
                   background="linear-gradient(160deg, #f7faff 0%, #dfeafb 100%)"),
            rx.vstack(
                rx.text(d["cat"], font_size="12px", font_weight="700", letter_spacing="0.1em", color=ACCENT,
                        text_transform="uppercase"),
                rx.heading(d["name"], size="7", line_height="1.2"),
                rx.hstack(rx.text(d["sold"] + " sold", color=MUTED), rx.text("|", color=DIM),
                          pill(d["tag"], d["fg"], d["bg"], d["bd"]), spacing="3", align="center"),
                rx.box(rx.text(d["price"], font_size="34px", font_weight="800", color=PRICE_COL), background=ACCENT_BG,
                       padding="14px 20px", border_radius="12px", width="100%"),
                rx.hstack(rx.icon("truck", size=18, color=ACCENT),
                          rx.text("Shipping: ₱50 · free on orders of ₱2,000 or more from this shop", color=MUTED,
                                  font_size="14px"), spacing="2", align="center"),
                rx.hstack(rx.text("Quantity", color=MUTED, width="90px"),
                          rx.hstack(small_btn("−", State.detail_dec), rx.box(State.detail_qty, min_width="44px",
                                                                          text_align="center", font_weight="700"),
                                    small_btn("+", State.detail_inc), spacing="1", align="center"),
                          rx.text(d["stock"] + " pieces available", color=MUTED, font_size="13px"),
                          spacing="3", align="center"),
                rx.cond(d["own"] == "1",
                        rx.text("This is your own product.", color="#b45309", font_weight="600"),
                        rx.hstack(outline_btn(rx.icon("shopping-cart", size=18), "Add To Cart",
                                              on_click=State.add_detail_to_cart(d["id"])),
                                  action_btn("Buy Now", on_click=State.buy_now(d["id"])), spacing="3", wrap="wrap")),
                rx.box(height="1px", background=BORDER, width="100%", margin="6px 0"),
                rx.hstack(rx.icon("store", size=20, color=ACCENT),
                          rx.vstack(rx.text("Sold by", color=MUTED, font_size="12px"),
                                    rx.text(d["shop"], font_weight="700"), spacing="0", align="start"),
                          spacing="3", align="center"),
                rx.text("Product Description", font_weight="700", margin_top="8px"),
                rx.text(d["desc"], color=MUTED, line_height="1.6"),
                spacing="4", align="start", width="100%"),
            columns="1fr 1.2fr", gap="40px", width="100%"), padding="32px")
    missing = card(rx.vstack(rx.text("This product is no longer available.", font_weight="700"),
                             action_btn("Back to Marketplace", on_click=rx.redirect("/")), align="center",
                             spacing="3", padding="30px"))
    return page(small_btn("← Back to Marketplace", rx.redirect("/"), ACCENT, ACCENT_BG, "#b5cff5"),
                rx.cond(d["found"] == "1", detail, missing))


def profile_content() -> rx.Component:
    summary = card(
        rx.grid(
            rx.hstack(
                rx.box(avatar("92px", "38px"), class_name="settings-profile-avatar"),
                rx.vstack(
                    rx.hstack(
                        rx.heading(State.display_name, size="6", color=TEXT),
                        rx.box(State.role_name, class_name="settings-role-badge"),
                        spacing="3", align="center", wrap="wrap"),
                    rx.text("Keep your account details current for a smoother checkout.",
                            color=MUTED, font_size="13px"),
                    rx.cond(
                        State.is_seller,
                        rx.cond(State.seller_status == "verified",
                                pill("ID Verified", "#047857", "#d1fae5", "#6ee7b7"),
                                rx.cond(State.seller_status == "pending",
                                        pill("Verification pending", "#b45309", "#fef3c7", "#fcd34d"),
                                        pill("Not verified", "#b91c1c", "#fee2e2", "#fca5a5"))),
                        rx.fragment()),
                    rx.hstack(
                        rx.upload(
                            rx.button(rx.icon("image-up", size=15), "Change photo", type="button",
                                      class_name="settings-photo-button"),
                            id="avatar", multiple=False, max_files=1, accept=PHOTO_ACCEPT,
                            cursor="pointer"),
                        rx.button(rx.icon("trash-2", size=14), "Remove photo", on_click=State.remove_photo,
                                  type="button", class_name="settings-remove-photo"),
                        rx.foreach(rx.selected_files("avatar"),
                                   lambda f: rx.text(f, font_size="11px", color=MUTED)),
                        rx.button("Upload", on_click=State.handle_upload(
                            rx.upload_files(upload_id="avatar")), type="button",
                                  class_name="settings-upload-submit"),
                        spacing="2", align="center", wrap="wrap"),
                    spacing="2", align="start", min_width="0"),
                align="center", spacing="5", min_width="0", class_name="settings-profile-details"),
            rx.box(
                rx.hstack(
                    rx.vstack(
                        rx.text("PROFILE COMPLETION", class_name="settings-completion-label"),
                        rx.text(State.profile_completion_percent, class_name="settings-completion-value"),
                        spacing="0", align="start"),
                    rx.icon("circle-check", size=22, color=ACCENT),
                    justify="between", align="center", width="100%"),
                rx.box(
                    rx.box(class_name="settings-completion-fill",
                           width=State.profile_completion_width),
                    class_name="settings-completion-track"),
                rx.text("Complete your profile to help keep your account up to date.",
                        color=MUTED, font_size="12px", line_height="1.5"),
                class_name="settings-completion-card"),
            columns="minmax(0, 1fr) minmax(210px, 250px)", gap="28px", width="100%",
            align="center", class_name="settings-profile-summary-grid"),
        class_name="settings-profile-summary", padding="23px 26px")

    contact = card(
        rx.hstack(rx.center(rx.icon("contact-round", size=17, color=ACCENT), width="36px", height="36px",
                            border_radius="11px", background=ACCENT_BG),
                  rx.vstack(rx.heading("Contact details", size="4", color=TEXT),
                  rx.text("Add or update your email and phone here. Email enables password recovery.",
                          color=MUTED, font_size="12px"),
                            spacing="0", align="start"),
                  spacing="3", align="center", margin_bottom="18px"),
        lfield("Full name", "Your full name", State.p_name, State.set_p_name, auto_complete="name"),
        rx.grid(lfield("Email address", "you@example.com", State.p_email, State.set_p_email,
                       type="email", auto_complete="email"),
                lfield("Phone number", "+63 900 000 0000", State.p_phone, State.set_p_phone,
                       type="tel", auto_complete="tel"),
                columns="2", gap="14px", width="100%", class_name="settings-field-grid"),
        rx.cond(State.can_manage,
                lfield("Shop name", "e.g. TechHub Manila", State.p_shop, State.set_p_shop),
                rx.fragment()),
        class_name="settings-form-card", padding="20px")

    delivery = card(
        rx.hstack(rx.center(rx.icon("map-pin", size=17, color=ACCENT), width="36px", height="36px",
                            border_radius="11px", background=ACCENT_BG),
                  rx.vstack(rx.heading("Delivery address", size="4", color=TEXT),
                            rx.text("Where your orders should be delivered.", color=MUTED, font_size="12px"),
                            spacing="0", align="start"),
                  spacing="3", align="center", margin_bottom="18px"),
        lfield("Street address", "House no., street, barangay", State.p_addr, State.set_p_addr,
               auto_complete="street-address"),
        rx.grid(lfield("City / Province", "Antipolo, Rizal", State.p_city, State.set_p_city,
                       auto_complete="address-level2"),
                lfield("Postal code", "1870", State.p_zip, State.set_p_zip, auto_complete="postal-code"),
                columns="minmax(0, 1fr) 120px", gap="14px", width="100%", class_name="settings-field-grid"),
        rx.box(
            rx.hstack(rx.center(rx.icon("navigation", size=15, color="#dbeafe"), width="32px", height="32px",
                                border_radius="10px", background="rgba(255,255,255,.14)"),
                      rx.vstack(rx.text("Default delivery address", color="white", font_size="12px",
                                        font_weight="700"),
                                rx.text(State.p_addr + ", " + State.p_city + " " + State.p_zip,
                                        color="rgba(255,255,255,.78)", font_size="11px", line_height="1.5"),
                                spacing="1", align="start", min_width="0"),
                      spacing="3", align="center", width="100%"),
            class_name="settings-address-preview"),
        class_name="settings-form-card", padding="20px")

    save_bar = rx.hstack(
        rx.hstack(rx.center(rx.icon("shield-check", size=16, color=ACCENT), width="34px", height="34px",
                            border_radius="11px", background=ACCENT_BG),
                  rx.vstack(rx.text("Your information stays private", font_weight="700", color=TEXT,
                                    font_size="13px"),
                            rx.text("Save changes to update your profile.", color=MUTED, font_size="11px"),
                            spacing="0", align="start"),
                  spacing="3", align="center"),
        primary_btn(rx.icon("save", size=15), "Save changes", on_click=State.save_profile,
                    height="42px", margin_top="0", background=ACTION_BLUE, box_shadow="none"),
        justify="between", align="center", width="100%", class_name="settings-save-bar")

    return rx.vstack(
        summary,
        rx.grid(contact, delivery, columns="2", gap="18px", width="100%",
                class_name="settings-profile-columns"),
        save_bar,
        spacing="4", width="100%", align="stretch", class_name="settings-profile-content")


def profile_rail_link(title: str, href: str, icon: str) -> rx.Component:
    active = State.router.page.path == href
    return rx.link(
        rx.vstack(rx.icon(icon, size=17), rx.text(title, font_size="10px", font_weight="700"),
                  spacing="1", align="center", justify="center"),
        href=href, aria_current=rx.cond(active, "page", "false"),
        class_name=rx.cond(active, "profile-rail-link profile-rail-link-active", "profile-rail-link"),
        text_decoration="none")


def profile_rail() -> rx.Component:
    return rx.vstack(
        rx.link(rx.center(logo("28px"), width="44px", height="44px", border_radius="15px",
                          background="rgba(255,255,255,.82)"),
                href="/", aria_label="Home", class_name="profile-rail-home"),
        profile_rail_link("Profile", "/profile", "user-round"),
        profile_rail_link("Settings", "/settings", "sliders-horizontal"),
        spacing="2", align="center", class_name="profile-page-rail")


def seller_verification_card() -> rx.Component:
    status_text = rx.cond(
        State.seller_status == "verified", "Verified by an admin. You can list products.",
        rx.cond(State.seller_status == "pending", "Your documents are waiting for admin review.",
                rx.cond(State.seller_status == "rejected",
                        "Updates are needed before your account can be approved.",
                        "Upload your ID and selfie to start seller verification.")))
    status_label = rx.cond(
        State.seller_status == "verified", "Verified",
        rx.cond(State.seller_status == "pending", "Under review",
                rx.cond(State.seller_status == "rejected", "Needs updates", "Not verified")))
    return card(
        rx.hstack(
            rx.center(rx.icon("shield-check", size=16, color=ACCENT), width="34px", height="34px",
                      border_radius="11px", background=ACCENT_BG),
            rx.vstack(rx.text("Seller verification", font_size="12px", font_weight="800", color=TEXT),
                      rx.text(status_label, font_size="9px", font_weight="700", color=MUTED),
                      spacing="0", align="start"),
            justify="start", align="center", spacing="2", width="100%"),
        rx.hstack(
            rx.text("Verification progress", font_size="9px", font_weight="700", color=MUTED),
            rx.text(State.seller_verification_percent.to_string() + "%", font_size="12px",
                    font_weight="850", color=TEXT),
            justify="between", width="100%"),
        rx.box(
            rx.box(class_name="seller-verification-profile-fill",
                   width=State.seller_verification_width),
            class_name="seller-verification-profile-track", width="100%"),
        rx.text(status_text, font_size="9px", line_height="1.45", color=MUTED),
        rx.cond(
            (State.seller_status != "verified") & (State.seller_status != "pending"),
            primary_btn("Continue verification", on_click=State.open_verify,
                        height="31px", font_size="9px", padding="0 12px"),
            rx.fragment()),
        spacing="2", width="100%", align="stretch", class_name="seller-verification-profile-card")


def profile_overview() -> rx.Component:
    purchases_label = rx.cond(State.can_manage, "My orders", "My purchases")
    profile_card = rx.vstack(
        rx.box(avatar("112px", "44px"), class_name="profile-overview-avatar"),
        rx.text(State.display_name, class_name="profile-overview-name"),
        rx.box(State.role_name + " account", class_name="profile-overview-role"),
        rx.vstack(
            rx.hstack(rx.text("Profile complete", font_size="12px", font_weight="750", color="white"),
                      rx.text(State.profile_completion_percent.to_string() + "%",
                              font_size="12px", font_weight="800", color="white"),
                      justify="between", width="100%"),
            rx.hstack(
                *[
                    rx.box(class_name="profile-progress-segment",
                           background=rx.cond(State.profile_completion_percent >= threshold,
                                              "linear-gradient(90deg,#9de8ff,#b9efff)",
                                              "rgba(255,255,255,.20)"))
                    for threshold in (15, 29, 43, 57, 71, 86, 100)
                ],
                spacing="1", width="100%", role="progressbar",
                aria_valuenow=State.profile_completion_percent, aria_valuemin="0", aria_valuemax="100",
                aria_label="Profile completion"),
            rx.text(
                rx.cond(State.p_email == "",
                        rx.cond(State.p_photo == "", "Add your email and profile photo to finish.",
                                "Add your email to finish."),
                        rx.cond(State.p_photo == "", "Add your profile photo to finish.",
                                "Your profile is up to date.")),
                class_name="profile-overview-hint"),
            spacing="2", width="100%", align="stretch", class_name="profile-completion-block"),
        rx.grid(
            rx.link(
                rx.vstack(rx.text(State.order_count, class_name="profile-stat-number"),
                          rx.text(purchases_label, class_name="profile-stat-label"),
                          spacing="0", align="start"),
                href="/orders", class_name="profile-stat-tile", text_decoration="none"),
            rx.link(
                rx.vstack(rx.text(State.cart_count, class_name="profile-stat-number"),
                          rx.text("In cart", class_name="profile-stat-label"),
                          spacing="0", align="start"),
                href="/cart", class_name="profile-stat-tile", text_decoration="none"),
            columns="2", gap="10px", width="100%", class_name="profile-stats-grid"),
        spacing="3", align="center", width="100%", class_name="profile-identity-card")

    delivery_card = card(
        rx.hstack(
            rx.text("Delivery label", class_name="profile-delivery-title"),
            rx.box(
                rx.cond(State.profile_delivery_details["is_default"] == "1",
                        "Default address", "Profile address"),
                class_name="profile-default-badge"),
            justify="between", align="center", width="100%", class_name="profile-delivery-header"),
        rx.box(class_name="profile-delivery-divider"),
        rx.grid(
            rx.vstack(
                rx.text("Deliver to", class_name="profile-field-label"),
                rx.text(State.profile_delivery_details["recipient"], class_name="profile-delivery-recipient"),
                rx.text(State.profile_delivery_details["street"], class_name="profile-delivery-line"),
                rx.text(State.profile_delivery_details["city"], class_name="profile-delivery-line"),
                spacing="1", align="start", min_width="0", class_name="profile-delivery-address"),
            rx.vstack(
                rx.text("Postal code", class_name="profile-field-label"),
                rx.text(State.profile_delivery_details["postal_code"], class_name="profile-postal-code"),
                rx.box(class_name="profile-barcode", aria_hidden="true"),
                spacing="1", align="end", class_name="profile-postal"),
            columns="minmax(0, 1fr) 170px", gap="18px", width="100%",
            class_name="profile-delivery-body"),
        padding="0", class_name="profile-delivery-card")

    contact_cards = rx.grid(
        card(
            rx.center(rx.icon("phone", size=17, color="#245ca8"), width="38px", height="38px",
                      border_radius="13px", background="rgba(255,255,255,.88)",
                      border="1px solid rgba(255,255,255,.95)", class_name="profile-contact-icon"),
            rx.text("Phone number", class_name="profile-field-label"),
            rx.text(rx.cond(State.p_phone != "", State.p_phone, "Not added yet"),
                    class_name="profile-contact-value"),
            padding="18px 20px", class_name="profile-contact-card"),
        card(
            rx.center(rx.icon("mail", size=17, color="#245ca8"), width="38px", height="38px",
                      border_radius="13px", background="rgba(255,255,255,.88)",
                      border="1px solid rgba(255,255,255,.95)", class_name="profile-contact-icon"),
            rx.text("Email address", class_name="profile-field-label"),
            rx.text(rx.cond(State.p_email != "", State.p_email, "Not added yet"),
                    class_name="profile-contact-value"),
            padding="18px 20px", class_name="profile-contact-card"),
        columns="2", gap="16px", width="100%", class_name="profile-contact-grid")

    content = rx.vstack(
        rx.hstack(
            rx.vstack(rx.heading("My profile", class_name="profile-page-title"),
                      rx.text("This is what is saved on your account.", class_name="profile-page-subtitle"),
                      spacing="0", align="start"),
            rx.button(rx.icon("pencil", size=15), "Edit profile", on_click=State.open_profile_settings,
                      type="button", class_name="profile-edit-button"),
            justify="between", align="center", width="100%", class_name="profile-page-header"),
        rx.grid(
                rx.vstack(
                    profile_card,
                    rx.cond(State.is_seller, seller_verification_card(), rx.fragment()),
                    spacing="4", width="100%", align="stretch"),
                rx.vstack(delivery_card, contact_cards, spacing="4", width="100%", align="stretch"),
                columns="minmax(230px, 252px) minmax(0, 1fr)", gap="17px", width="100%",
                align="start", class_name="profile-overview-grid"),
        spacing="4", width="100%", align="stretch", class_name="profile-overview")
    return content


def profile_page() -> rx.Component:
    return page(profile_rail(), profile_overview())


def switch_row(title, desc, checked, on_change) -> rx.Component:
    return rx.hstack(
        rx.vstack(rx.text(title, font_weight="600"), rx.text(desc, color=MUTED, font_size="13px"),
                  spacing="0", align="start"),
        rx.switch(checked=checked, on_change=on_change, color_scheme="blue"),
        justify="between", align="center", width="100%", padding="12px 0", border_bottom=f"1px solid {BORDER}")


def section_head(icon, title, sub) -> rx.Component:
    return rx.vstack(rx.hstack(rx.icon(icon, size=20, color=ACCENT), rx.heading(title, size="5"),
                               spacing="2", align="center"),
                     rx.text(sub, color=MUTED, font_size="14px"), spacing="1", align="start", margin_bottom="16px")


def address_label_choice(name: str) -> rx.Component:
    active = State.address_label == name
    return rx.button(name, on_click=State.set_address_label(name), type="button", cursor="pointer",
                     height="34px", padding="0 16px", border_radius="999px", font_size="13px",
                     font_weight="700", background=rx.cond(active, ACCENT_BG, CARD),
                     color=rx.cond(active, ACCENT, MUTED),
                     border=rx.cond(active, f"1px solid {ACCENT}", f"1px solid {BORDER}"))


def address_map_overlay() -> rx.Component:
    return rx.box(
        rx.box(
            rx.vstack(
                rx.hstack(rx.vstack(rx.heading("Pin your address", size="5"),
                                    rx.text("Move the marker to your exact location.", color=MUTED, font_size="13px"),
                                    spacing="1", align="start"),
                          rx.button(rx.icon("x", size=17), id="address-map-cancel", type="button",
                                    background="#f1f5f9", color=TEXT, border="none", border_radius="999px",
                                    width="36px", height="36px", cursor="pointer"),
                          justify="between", align="center", width="100%"),
                rx.box(id="address-map", width="100%", height="min(55vh, 450px)", min_height="300px",
                       border_radius="12px", overflow="hidden", background=SOFT, border=f"1px solid {BORDER}"),
                rx.text("Select and adjust a pin, then confirm. OpenStreetMap contributors.",
                        color=MUTED, font_size="11px"),
                rx.text("After confirmation, the pin coordinates are sent to OpenStreetMap Nominatim to look up the area. Nothing is saved until you choose Save address.",
                        color=MUTED, font_size="11px", line_height="1.5"),
                rx.text("Requesting your location permission…", id="address-map-status", color=ACCENT,
                        font_size="13px", min_height="20px"),
                rx.hstack(small_btn("Cancel", State.cancel_address),
                          rx.button("Confirm pin", id="address-map-confirm", type="button", height="40px",
                                    padding="0 20px", background=ACTION_BLUE, color="white", border="none",
                                    border_radius="9px", font_weight="700", cursor="pointer"),
                          justify="end", spacing="3", width="100%"),
                spacing="3", width="100%", align="stretch"),
            width="min(760px, calc(100vw - 28px))", max_height="calc(100vh - 28px)", overflow_y="auto",
            background=CARD, border=f"1px solid {BORDER}", border_radius="16px", padding="20px",
            backdrop_filter="blur(24px) saturate(145%)", box_shadow="0 24px 80px rgba(11,42,91,.28)"),
        id="address-map-overlay", position="fixed", top="0", left="0", width="100vw", height="100vh",
        display="none", align_items="center", justify_content="center", padding="14px",
        background="rgba(11,25,46,.58)", z_index="1000")


def address_form() -> rx.Component:
    return card(
        rx.hstack(rx.vstack(rx.heading(rx.cond(State.address_edit_id > 0, "Edit address", "Add a new address"),
                                         size="5"),
                            rx.text("Add a saved delivery or business location.", color=MUTED, font_size="13px"),
                            spacing="1", align="start"),
                  rx.button(rx.icon("x", size=16), on_click=State.cancel_address, type="button",
                            background="transparent", color=MUTED, border="none", cursor="pointer"),
                  width="100%", justify="between", align="center"),
        rx.grid(lfield("Recipient's full name", "Full name", State.address_recipient,
                       State.set_address_recipient, auto_complete="name"),
                lfield("Contact number", "+63 9XX XXX XXXX", State.address_phone,
                       State.set_address_phone, type="tel", auto_complete="tel"),
                columns="2", gap="14px", width="100%", margin_top="16px",
                style={"gridTemplateColumns": "repeat(auto-fit, minmax(min(100%, 250px), 1fr))"}),
        rx.vstack(rx.text("ADDRESS LABEL", font_size="11px", color=MUTED, font_weight="800",
                          letter_spacing="0.07em"),
                  rx.hstack(address_label_choice("Home"), address_label_choice("Work"),
                            address_label_choice("Other"), spacing="2", wrap="wrap"),
                  spacing="2", align="start", margin_top="16px"),
        rx.box(rx.hstack(rx.icon("map-pin", size=17, color=ACCENT),
                         rx.vstack(rx.text("Pin your exact location", font_size="14px", font_weight="700"),
                                   rx.text("Choose your location on an OpenStreetMap map.", color=MUTED,
                                           font_size="12px"), spacing="0", align="start"),
                         spacing="3", align="center", flex="1"),
               rx.button(rx.icon("locate-fixed", size=15), "Pin My Exact Location",
                         on_click=rx.call_script(MAP_PICKER_SCRIPT, callback=State.apply_address_map_pin),
                         type="button", height="38px", padding="0 14px", background=ACCENT_BG, color=ACCENT_DK,
                         border=f"1px solid {BORDER}", border_radius="9px", cursor="pointer", font_weight="700",
                         _hover={"background": "#dce9f8", "border_color": ACCENT}),
               display="flex", flex_direction="row", gap="14px", align_items="center", flex_wrap="wrap",
               padding="14px", margin_top="16px", background=SOFT, border=f"1px solid {BORDER}",
               border_radius="12px"),
        rx.cond(State.address_geo_status != "",
                rx.text(State.address_geo_status, color=ACCENT, font_size="12px", margin_top="8px"), rx.fragment()),
        rx.text("The selected pin will look up the region, province, city, barangay, and postal code when available. Enter your house or block number and street manually for delivery accuracy.",
                color=MUTED, font_size="12px", line_height="1.55", margin_top="12px"),
        rx.grid(lfield("Region", "Region", State.address_region, State.set_address_region),
                lfield("Province (if applicable)", "Province", State.address_province, State.set_address_province),
                lfield("City / Municipality", "City or municipality", State.address_city, State.set_address_city),
                lfield("Barangay", "Barangay", State.address_barangay, State.set_address_barangay),
                lfield("Postal code", "Auto-filled when available", State.address_postal_code,
                       State.set_address_postal_code),
                columns="2", gap="14px", width="100%", margin_top="16px",
                style={"gridTemplateColumns": "repeat(auto-fit, minmax(min(100%, 250px), 1fr))"}),
        rx.grid(lfield("House / Block / Building no.", "Enter manually", State.address_house,
                       State.set_address_house),
                lfield("Street name", "Enter manually", State.address_street, State.set_address_street),
                columns="2", gap="14px", width="100%", margin_top="14px",
                style={"gridTemplateColumns": "repeat(auto-fit, minmax(min(100%, 250px), 1fr))"}),
        rx.grid(lfield("Unit / Floor (optional)", "Unit, floor, building", State.address_unit,
                       State.set_address_unit),
                lfield("Landmark (optional)", "Nearby landmark", State.address_landmark,
                       State.set_address_landmark),
                columns="2", gap="14px", width="100%", margin_top="14px",
                style={"gridTemplateColumns": "repeat(auto-fit, minmax(min(100%, 250px), 1fr))"}),
        rx.hstack(rx.checkbox(checked=State.address_default, on_change=State.set_address_default),
                  rx.text("Set as my default address", font_size="13px", font_weight="600"),
                  spacing="2", align="center", margin_top="14px"),
        rx.hstack(small_btn("Cancel", State.cancel_address),
                  rx.button(rx.icon("save", size=15), "Save address", on_click=State.save_address,
                            type="button", height="40px", padding="0 18px", background=ACTION_BLUE,
                            color="white", border="none", border_radius="9px", font_weight="700",
                            cursor="pointer"),
                  justify="end", spacing="3", width="100%", margin_top="18px"),
        padding="18px", border_radius="12px", box_shadow="none", id="address-editor")


def address_row(row) -> rx.Component:
    return card(
        rx.hstack(rx.vstack(rx.hstack(rx.text(row["recipient"], font_weight="700", font_size="15px"),
                                      rx.text(row["label"], color=ACCENT_DK, background=ACCENT_BG,
                                              font_size="11px", font_weight="700", padding="3px 9px",
                                              border_radius="999px"),
                                      rx.cond(row["is_default"] == "1",
                                              pill("DEFAULT", "#047857", "#d1fae5", "#a7e9cb"), rx.fragment()),
                                      spacing="2", align="center", wrap="wrap"),
                            rx.text(row["phone"], color=MUTED, font_size="13px"),
                            rx.text(row["formatted"], color=TEXT, font_size="13px", line_height="1.5"),
                            spacing="2", align="start", flex="1"),
                  rx.hstack(small_btn("Edit", State.edit_address(row["id"]), ACCENT, ACCENT_BG, "#c9dcff"),
                            rx.cond(row["is_default"] == "1", rx.fragment(),
                                    small_btn("Set default", State.make_default_address(row["id"]),
                                              ACCENT, ACCENT_BG, BORDER)),
                            small_btn("Delete", State.delete_address(row["id"]), "#b42318", "#fff5f4", "#f3c5c1"),
                            spacing="2", wrap="wrap", justify="end"),
                  align="center", justify="between", width="100%", wrap="wrap"),
        padding="15px", border_radius="12px", box_shadow="none", border=f"1px solid {BORDER}")


def address_book() -> rx.Component:
    address_list = card(
        rx.hstack(rx.vstack(rx.hstack(rx.icon("map-pin", size=19, color=ACCENT),
                                      rx.heading("My Addresses", size="5"), spacing="2", align="center"),
                            rx.text("Manage saved delivery locations and your checkout default.",
                                    color=MUTED, font_size="13px"), spacing="1", align="start"),
                  rx.button(rx.icon("plus", size=15), "Add new address", on_click=State.open_new_address,
                            type="button", height="38px", padding="0 14px", background=ACTION_BLUE,
                            color="white", border="none", border_radius="9px", font_weight="700",
                            cursor="pointer"),
                  justify="between", align="center", width="100%", wrap="wrap"),
        rx.cond(State.address_rows.length() > 0,
                rx.vstack(rx.foreach(State.address_rows, address_row), spacing="3", width="100%",
                          margin_top="16px"),
                rx.box(rx.vstack(rx.icon("map-pin", size=24, color=ACCENT),
                                 rx.text("No saved addresses yet", font_weight="700"),
                                 rx.text("Add an address and choose one to use as your default.",
                                         color=MUTED, font_size="13px"),
                                 spacing="2", align="center"),
                       padding="26px 12px", background=SOFT, border_radius="12px", margin_top="16px")),
        padding="18px", id="addresses")
    return rx.vstack(rx.cond(State.address_form_open, address_form(), address_list),
                     address_map_overlay(), spacing="4", width="100%", align="stretch")


def about_panel() -> rx.Component:
    features = [
        ("store", "One shared marketplace",
         "Buyers can discover products while sellers manage a storefront in the same place."),
        ("boxes", "Clearer inventory",
         "Sellers manage stock and prices, with stock levels reflected as orders are placed."),
        ("package-check", "Order visibility",
         "Buyers can follow order statuses, while sellers and admins have role-specific order tools."),
        ("shield-check", "Seller verification",
         "Seller identity documents are reviewed by an admin before product posting is enabled."),
        ("map-pin", "Saved delivery details",
         "Save Home, Work, or Other addresses; map lookup can help fill area details when available."),
        ("bell", "Account controls",
         "Manage your profile, password, and notification preferences from Settings."),
    ]
    feature_cards = [
        card(
            rx.hstack(rx.center(rx.icon(icon, size=17, color=ACCENT), width="38px", height="38px",
                               border_radius="11px", background=ACCENT_BG),
                      rx.text(title, font_size="14px", font_weight="700", color=TEXT),
                      spacing="3", align="center"),
            rx.text(detail, color=MUTED, font_size="13px", line_height="1.55", margin_top="10px"),
            padding="15px", border_radius="13px", box_shadow="none", border=f"1px solid {BORDER}")
        for icon, title, detail in features
    ]
    return rx.vstack(
        rx.heading("About Invento", size="7"),
        rx.text("A marketplace and inventory workspace for buyers, sellers, and administrators.",
                color=MUTED, font_size="14px"),
        card(
            section_head("sparkles", "A clearer way to manage buying and selling",
                         "Invento brings product discovery, stock management, and order follow-through together."),
            rx.text("Buyers can browse available products, place orders, and manage delivery addresses. Sellers can maintain their catalog and inventory after verification. Administrators oversee marketplace activity and seller approvals.",
                    color=TEXT, font_size="14px", line_height="1.7"),
            padding="20px"),
        rx.grid(*feature_cards, columns="2", gap="14px", width="100%",
                style={"gridTemplateColumns": "repeat(auto-fit, minmax(min(100%, 220px), 1fr))"}),
        card(
            rx.hstack(rx.icon("circle-help", size=18, color=ACCENT),
                      rx.vstack(rx.text("Need help getting started?", font_weight="700", color=TEXT),
                                rx.text("Browse setup steps, order guidance, and answers in Help centre.",
                                        color=MUTED, font_size="13px"),
                                spacing="1", align="start"),
                      rx.button("Open Help", on_click=rx.redirect("/help"), type="button",
                                height="36px", padding="0 14px", background=ACCENT_BG, color=ACCENT_DK,
                                border=f"1px solid {BORDER}", border_radius="9px", cursor="pointer",
                                font_weight="700"),
                      justify="between", align="center", width="100%", wrap="wrap"),
            padding="16px"),
        spacing="4", width="100%", align="stretch")


def settings() -> rx.Component:
    security = card(
        section_head("key-round", "Security", "Change your password to keep your account safe."),
        rx.grid(lfield("Current password", "Current password", State.pw_cur, State.set_pw_cur, type="password"),
                lfield("New password", "New password", State.pw_new, State.set_pw_new, type="password"),
                lfield("Confirm new password", "Repeat new password", State.pw_conf, State.set_pw_conf,
                       type="password"), columns="2", gap="16px", width="100%"),
        primary_btn(rx.icon("lock", size=15), "Update password", on_click=State.change_password,
                    margin_top="18px", background=ACTION_BLUE, box_shadow="none"), id="security")
    notifications = card(
        section_head("bell", "Notifications", "Choose which updates you want to receive."),
        switch_row("Order updates", "Status changes for your orders.", State.n_orders, State.set_n_orders),
        switch_row("Low stock alerts", "Be notified when items run low.", State.n_stock, State.set_n_stock),
        switch_row("Promotions and news", "Occasional product announcements.", State.n_promos, State.set_n_promos),
        id="notifications")
    legal = card(
        section_head("shield-check", "Legal", "Review the terms that apply to your use of Invento."),
        small_btn("View Terms & Conditions", State.open_terms), id="legal")
    help_card = card(
        section_head("circle-help", "Help & support", "Find answers to common questions."),
        small_btn("Open Help page", rx.redirect("/help")))

    def settings_tab(title, section):
        active = State.settings_section == section
        on_click = rx.redirect("/help") if section == "help" else State.set_settings_section(section)
        return rx.button(
            title, on_click=on_click, type="button",
            class_name=rx.cond(active, "settings-tab settings-tab-active", "settings-tab"),
            aria_current=rx.cond(active, "page", "false"))

    topbar = rx.hstack(
        rx.link("Invento", href="/", class_name="settings-brand", text_decoration="none"),
        rx.hstack(
            settings_tab("My profile", "profile"),
            settings_tab("Password", "security"),
            settings_tab("Notifications", "notifications"),
            rx.cond(State.is_customer | State.is_seller, settings_tab("Addresses", "addresses"),
                    rx.fragment()),
            rx.cond(State.is_admin, rx.fragment(), settings_tab("Terms", "legal")),
            settings_tab("About", "about"),
            settings_tab("Help centre", "help"),
            class_name="settings-tabs", spacing="1", align="center"),
        rx.button(rx.icon("log-out", size=15), "Log out", on_click=State.logout, type="button",
                  class_name="settings-logout"),
        class_name="settings-topbar", width="100%", align="center", spacing="4")

    main = rx.cond(
        State.settings_section == "profile", profile_content(),
        rx.cond(
            State.settings_section == "security", security,
            rx.cond(
                State.settings_section == "notifications", notifications,
                rx.cond(
                    State.settings_section == "addresses",
                    rx.cond(State.is_customer | State.is_seller, address_book(), profile_content()),
                    rx.cond(
                        State.settings_section == "legal",
                        rx.cond(State.is_admin, help_card, legal),
                        rx.cond(State.settings_section == "about", about_panel(), help_card))))))
    return page(topbar, main)


FAQ = [
    ("How do I buy something?", "Open a product, choose the quantity, then press Add To Cart or Buy Now. In your Cart tick the items you want, press Check Out, choose a payment method and press Place Order."),
    ("What do To Pay, To Ship and To Receive mean?", "To Pay means waiting for your online payment. To Ship means the seller is preparing your parcel. To Receive means it is on the way, and you press Order Received when it arrives."),
    ("Can I cancel an order?", "Yes. You can cancel an order while it is To Pay or To Ship. The stock goes back to the shop."),
    ("How do I start selling on Invento?", "Register and choose I want to sell, enter your shop name, and verify your email and mobile number. After you log in, upload a valid ID (front and back) and a selfie holding it. Once an admin approves it, your Dashboard unlocks the Add Item form for My Shop Inventory."),
    ("Why can't I post products as a seller?", "Sellers must be verified first. Upload your valid ID and selfie from the verification window or banner on your Dashboard. You can post as soon as an admin approves it. If it is rejected, read the reason and upload again."),
    ("Who can see and buy my products?", "Once you are verified, every product you add appears in the storefront under your shop name. Customers can add it to the cart, and you see their orders on the Orders page. You cannot buy your own products."),
    ("What are the three account types?", "Admins monitor sellers, buyers and orders, and verify new sellers (they do not post or buy). Sellers post and manage their own shop inventory once verified. Users browse the storefront, add to cart and place orders."),
    ("What can an admin see?", "The admin Dashboard shows the top sellers, the top buyers, every item posted and which seller posted it, and every purchase with the client who bought it."),
    ("How do I place an order?", "Open the Dashboard, press Add to Cart on the products you want, then open your Cart, tick the items and press Check Out."),
    ("What do the stock tags mean?", "Low Stock means fewer than 5 units are left. In Stock means a healthy amount, and Over-Stock means more than 50 units."),
    ("Why can't I see the inventory table?", "Posting and inventory management are only for verified Seller accounts. Customers can browse the storefront and place orders, and admins monitor activity from their Dashboard."),
    ("How do I change my password?", "Open the menu at the top right, choose Settings, then use the Security card to update your password."),
    ("How do I update my profile or delivery addresses?", "Update your name and contact details from Profile. Manage saved Home, Work and Other addresses from Settings > My Addresses. Choose a default address to use it at checkout."),
    ("How do sellers add a product photo?", "In the Add Item form, use Attach a product photo, press Upload, then Add Item. You can also change a photo from the Edit button on any row."),
]


def support_answer(question: str) -> tuple[str, str]:
    query = question.casefold()
    if any(term in query for term in ("password", "forgot login", "can't log in", "cannot log in", "reset login")):
        return ("If you forgot your password, open Sign in, choose “Forgot password?”, enter your account email, "
                "verify the reset code, then set a new password. If you are already signed in, open Settings → "
                "Change password and enter your current password.", "/login")
    if any(term in query for term in ("seller", "sell", "verify", "verification", "post product",
                                      "start a shop", "open a shop")):
        return ("To sell, create an account with “I want to sell”, verify your email and phone, then submit the "
                "required ID and selfie for admin review. Product posting becomes available after approval.",
                "/register")
    if any(term in query for term in ("buy", "purchase", "checkout", "check out", "cart")):
        return ("Open the storefront, choose a product and quantity, then add it to your cart. In Cart, select "
                "the items you want and choose Check Out to review delivery and payment before placing the order.",
                "/")
    if any(term in query for term in ("address", "delivery", "location", "map", "pin")):
        return ("Open Settings → My addresses → Add new address. Use the map pin to look up area details when "
                "available; enter your house or block number and street yourself, review the result, then save it.",
                "/settings")
    if any(term in query for term in ("track", "status", "where is", "my order", "orders", "cancel")):
        return ("Open My Purchases to review your order status. Orders can be cancelled while they are To Pay or "
                "To Ship; once an order is To Receive, confirm it after the parcel arrives.", "/")
    if any(term in query for term in ("stock", "inventory", "product photo", "add product")):
        return ("Inventory tools are available to verified sellers from the Dashboard. You can add products, "
                "update prices and stock, and attach product photos there.", "/")
    if any(term in query for term in ("account type", "admin", "buyer", "customer", "role")):
        return ("Buyers browse products and place orders. Sellers manage their shop after verification. "
                "Administrators review sellers and monitor marketplace activity.", "/help")

    stop_words = {"a", "an", "and", "are", "can", "do", "for", "how", "i", "in", "is", "it", "me",
                  "my", "of", "on", "the", "to", "what", "where", "when", "with", "you"}
    query_words = {word for word in re.findall(r"[a-z0-9]+", query) if word not in stop_words}
    best_answer, best_score = "", 0.0
    for faq_question, faq_answer in FAQ:
        faq_words = {word for word in re.findall(r"[a-z0-9]+", f"{faq_question} {faq_answer}".casefold())
                     if word not in stop_words}
        score = len(query_words & faq_words) / max(len(query_words), 1)
        if score > best_score:
            best_answer, best_score = faq_answer, score
    if best_score >= 0.35:
        return best_answer, "/help"
    return ("I couldn't find a confident answer in the Invento help guide. Try asking about password resets, "
            "buying, orders, seller verification, inventory, or delivery addresses.", "/help")


def support_chat_message(message: dict) -> rx.Component:
    is_user = message["role"] == "user"
    return rx.vstack(
        rx.box(rx.text(message["text"], font_size="13px", line_height="1.5", white_space="pre-wrap"),
               max_width="88%", padding="10px 12px", border_radius="14px",
               border_bottom_right_radius=rx.cond(is_user, "4px", "14px"),
               border_bottom_left_radius=rx.cond(is_user, "14px", "4px"),
               background=rx.cond(is_user, ACCENT, SOFT),
               color=rx.cond(is_user, "white", TEXT), align_self=rx.cond(is_user, "flex-end", "flex-start")),
        rx.cond(message["href"] != "",
                rx.link("Open relevant page", href=message["href"], color=ACCENT, font_size="12px",
                        font_weight="700", text_decoration="none"),
                rx.fragment()),
        spacing="1", width="100%", align="stretch")


def support_chat_widget() -> rx.Component:
    quick_questions = rx.hstack(
        rx.button("Reset password", on_click=State.ask_support_question("How do I reset my password?"),
                  type="button", height="30px", padding="0 9px", font_size="11px", color=ACCENT,
                  background=ACCENT_BG, border=f"1px solid {BORDER}", border_radius="999px", cursor="pointer"),
        rx.button("Buy an item", on_click=State.ask_support_question("How do I buy an item?"),
                  type="button", height="30px", padding="0 9px", font_size="11px", color=ACCENT,
                  background=ACCENT_BG, border=f"1px solid {BORDER}", border_radius="999px", cursor="pointer"),
        rx.button("Track an order", on_click=State.ask_support_question("How do I track my order?"),
                  type="button", height="30px", padding="0 9px", font_size="11px", color=ACCENT,
                  background=ACCENT_BG, border=f"1px solid {BORDER}", border_radius="999px", cursor="pointer"),
        spacing="2", width="100%", wrap="wrap")
    chat_panel = rx.cond(
        State.support_chat_open,
        rx.box(
            rx.vstack(
                rx.hstack(rx.vstack(rx.text("Invento Help Assistant", font_weight="800", font_size="15px"),
                                    rx.text("Instant answers from the Invento help guide", font_size="11px",
                                            color=MUTED), spacing="0", align="start"),
                          rx.hstack(
                              rx.button(rx.icon("rotate-ccw", size=15), on_click=State.clear_support_chat,
                                        type="button", title="Start a new chat", background="transparent",
                                        color=MUTED, border="none", cursor="pointer"),
                              rx.button(rx.icon("x", size=17), on_click=State.toggle_support_chat,
                                        type="button", title="Close chat", background="transparent",
                                        color=MUTED, border="none", cursor="pointer"),
                              spacing="1"),
                          justify="between", align="center", width="100%", padding="14px 16px",
                          border_bottom=f"1px solid {BORDER}"),
                rx.box(rx.cond(
                           State.support_chat_messages.length() > 0,
                           rx.foreach(State.support_chat_messages, support_chat_message),
                           rx.text("Hi! Ask me about resetting your password, shopping, orders, seller setup, or delivery addresses.",
                                   color=MUTED, font_size="13px", line_height="1.5",
                                   padding="10px 12px", background=SOFT, border_radius="14px",
                                   max_width="88%")),
                       flex="1", min_height="0", overflow_y="auto", padding="14px",
                       width="100%", display="flex", flex_direction="column", gap="10px"),
                rx.box(quick_questions, padding="0 14px 10px", width="100%"),
                rx.form(
                    rx.hstack(
                        rx.input(placeholder="Ask about Invento…", value=State.support_chat_input,
                                 on_change=State.set_support_chat_input, name="question",
                                 aria_label="Ask the Invento Help Assistant",
                                 background="#ffffff", border=f"1px solid {BORDER}", color=TEXT,
                                 radius="large", height="40px", flex="1", min_width="0"),
                        rx.button(rx.icon("send", size=16), type="submit",
                                  aria_label="Send message", height="40px", width="42px",
                                  background=ACTION_BLUE, color="white", border="none",
                                  border_radius="10px", cursor="pointer"),
                        spacing="2", width="100%"),
                    on_submit=State.send_support_message,
                    padding="12px 14px", border_top=f"1px solid {BORDER}", width="100%"),
                spacing="0", width="100%", height="100%", align="stretch"),
            position="fixed", right="22px", bottom="86px", z_index="1200",
            width="min(380px, calc(100vw - 28px))", height="min(560px, calc(100vh - 112px))",
            background="rgba(247,250,255,.68)", border=f"1px solid {BORDER}", border_radius="18px",
            backdrop_filter="blur(24px) saturate(145%)",
            box_shadow="0 20px 60px rgba(16,45,89,.24)", overflow="hidden"),
        rx.fragment())
    return rx.fragment(
        chat_panel,
        rx.button(rx.hstack(rx.icon("message-circle", size=21),
                            rx.text("Ask Invento", font_weight="700", font_size="13px"),
                            spacing="2", align="center"),
                  on_click=State.toggle_support_chat, type="button", aria_label="Open Invento Help Assistant",
                  position="fixed", right="22px", bottom="22px", z_index="1201", height="56px",
                  padding="0 20px", background=GRAD, color="white", border="none",
                  border_radius="999px", box_shadow="0 10px 28px rgba(16,45,89,.28)", cursor="pointer",
                  class_name="support-chat-launcher",
                  _hover={"transform": "translateY(-2px)"}))


def help_page() -> rx.Component:
    return page(
        rx.heading("Help & Support", size="7"),
        rx.text("Learn what Invento offers and find answers to common questions.", color=MUTED),
        why_band(),
        card(section_head("circle-help", "Frequently asked questions", "Tap a question to see the answer."),
             rx.accordion.root(*[rx.accordion.item(header=q, content=a) for q, a in FAQ],
                               type="single", collapsible=True, width="100%", variant="outline")),
        card(section_head("life-buoy", "Still need help?", "Use the Invento Help Assistant for common account, shopping, order, and seller questions.")))


app = rx.App(
    theme=rx.theme(appearance="light", accent_color="blue"),
    stylesheets=["https://fonts.googleapis.com/css2?family=Inter:wght@400;500;600;700;800&family=Montserrat:wght@600;700;800&display=swap"],
)
app.add_page(index, route="/", title="Invento", on_load=State.sync_shared_data)
app.add_page(login_route, route="/login", title="Login | Invento",
             on_load=[State.sync_shared_data, State.show_login])
app.add_page(register_route, route="/register", title="Register | Invento",
             on_load=[State.sync_shared_data, State.show_register])
app.add_page(orders, route="/orders", title="Orders | Invento",
             on_load=[State.sync_shared_data, State.guard_admin])
app.add_page(profile_page, route="/profile", title="Profile | Invento",
             on_load=[State.sync_shared_data, State.load_profile])
app.add_page(help_page, route="/help", title="Help | Invento",
             on_load=[State.sync_shared_data, State.open_support_chat])
app.add_page(cart_page, route="/cart", title="Shopping Cart | Invento",
             on_load=[State.sync_shared_data, State.guard_admin])
app.add_page(checkout_page, route="/checkout", title="Checkout | Invento",
             on_load=[State.sync_shared_data, State.guard_admin])
app.add_page(product_page, route="/product/[pid]", title="Product | Invento",
             on_load=[State.sync_shared_data, State.reset_detail, State.guard_admin])
app.add_page(settings, route="/settings", title="Settings | Invento",
             on_load=[State.sync_shared_data, State.load_profile])
