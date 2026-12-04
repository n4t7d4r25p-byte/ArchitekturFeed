#!/usr/bin/env python3
"""
Architektur-Feed – sammelt Neuigkeiten von Architekturbüros.

Für jedes Büro in bueros.ini:
  1. RSS/Atom-Feed lesen (angegeben oder automatisch gefunden)
  2. Projekt-/News-Seiten auf neue Links prüfen
  3. optional einen Instagram-RSS-Feed lesen
Ergebnis: docs/index.html (die Website) und data/state.json (Gedächtnis).

Nur Python-Standardbibliothek, keine Installation nötig.
Lokal testen:  python3 build.py
"""
import configparser
import gzip
import hashlib
import html
import json
import os
import re
import sys
import time
import zlib
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone, timedelta
from email.utils import parsedate_to_datetime
from html.parser import HTMLParser
from urllib.parse import urljoin, urlparse, urldefrag
from urllib.request import Request, urlopen
import xml.etree.ElementTree as ET

ROOT = os.path.dirname(os.path.abspath(__file__))
STATE_FILE = os.path.join(ROOT, "data", "state.json")
OUT_FILE = os.path.join(ROOT, "docs", "index.html")
TEMPLATE = os.path.join(ROOT, "vorlage.html")

UA = ("Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 "
      "(KHTML, like Gecko) Chrome/130.0 Safari/537.36")
TIMEOUT = 25
MAX_ITEMS = 2000           # so viele Einträge merkt sich der Feed
MAX_DETAIL_FETCH = 6       # Detailseiten pro Büro und Lauf (für Bild/Titel)
FEED_RECHECK_DAYS = 7      # wie oft erneut nach einem Feed gesucht wird
FEED_PATHS = ["/feed/", "/rss", "/rss.xml", "/index.xml", "/feed.xml", "/atom.xml"]

# Nur ganze Pfadteile ausschließen – sonst fliegen Projekte wie /projekte/buerogebaeude-x raus
SKIP_PATH = re.compile(
    r"((^|/)(impressum|imprint|kontakt|contact|contact-us|datenschutz|privacy|privacy-policy|cookies?|"
    r"disclaimer|legal|agb|login|wp-admin|wp-login|feed|tag|tags|category|categories|author|jobs?|"
    r"karriere|career|careers|stellen|newsletter|team|about|about-us|ueber|ueber-uns|über|über-uns|"
    r"buero|büro|office|people|profil|profile|search|cart|shop)(/|$)|/info/?$|/page/\d|\?s=)", re.I)
SKIP_EXT = re.compile(r"\.(pdf|jpe?g|png|gif|webp|svg|zip|docx?|mp4|mov|ics)$", re.I)


def now_iso():
    return datetime.now(timezone.utc).replace(microsecond=0).isoformat()


def log(*a):
    print(*a, flush=True)


# ───────────────────────── Netzwerk ─────────────────────────

def fetch(url):
    req = Request(url, headers={
        "User-Agent": UA,
        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
        "Accept-Language": "de,en;q=0.8",
        "Accept-Encoding": "gzip, deflate",
    })
    with urlopen(req, timeout=TIMEOUT) as r:
        data = r.read(6_000_000)
        enc = (r.headers.get("Content-Encoding") or "").lower()
        if enc == "gzip":
            data = gzip.decompress(data)
        elif enc == "deflate":
            data = zlib.decompress(data)
        ctype = r.headers.get("Content-Type", "")
        final = r.geturl()
    m = re.search(r"charset=([\w-]+)", ctype)
    if not m:
        m = re.search(rb'<meta[^>]+charset=["\']?([\w-]+)', data[:3000], re.I)
        charset = m.group(1).decode() if m else "utf-8"
    else:
        charset = m.group(1)
    try:
        text = data.decode(charset, "replace")
    except LookupError:
        text = data.decode("utf-8", "replace")
    return text, ctype.lower(), final


def looks_like_feed(text):
    head = text.lstrip()[:600].lower()
    return ("<rss" in head or "<feed" in head or "<rdf:rdf" in head) and "<html" not in head


# ───────────────────────── HTML lesen ─────────────────────────

class PageParser(HTMLParser):
    """Sammelt Feeds, Meta-Tags und alle Links (mit Bild und Text)."""
    NAV_TAGS = {"nav", "header", "footer"}

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.feeds, self.meta, self.links = [], {}, []
        self.title, self.text = "", []
        self._a = None
        self._in_title = False
        self._skip = 0
        self._nav = 0
        self._first_img = None

    def handle_starttag(self, tag, attrs):
        a = {k.lower(): (v or "") for k, v in attrs}
        if tag in ("script", "style"):
            self._skip += 1
        elif tag in self.NAV_TAGS:
            self._nav += 1
        if tag == "link" and "alternate" in a.get("rel", "").lower():
            t = a.get("type", "").lower()
            if ("rss" in t or "atom" in t) and a.get("href"):
                self.feeds.append(a["href"])
        elif tag == "meta":
            key = (a.get("property") or a.get("name") or "").lower()
            if key and key not in self.meta:
                self.meta[key] = a.get("content", "")
        elif tag == "title":
            self._in_title = True
        elif tag == "a" and a.get("href"):
            self._a = {"href": a["href"], "text": [], "img": None,
                       "title": a.get("title", ""), "nav": self._nav > 0}
            self.links.append(self._a)
        elif tag in ("img", "source"):
            src = img_src(a)
            if src:
                if self._a is not None and not self._a["img"]:
                    self._a["img"] = src
                if self._first_img is None and self._nav == 0:
                    self._first_img = src
            if tag == "img" and self._a is not None and a.get("alt"):
                self._a["text"].append(" " + a["alt"] + " ")
        # Hintergrundbilder (häufig bei Portfolio-Seiten)
        style = a.get("style", "")
        if self._a is not None and not self._a["img"] and "url(" in style:
            m = re.search(r"url\(['\"]?([^'\")]+)", style)
            if m and not m.group(1).startswith("data:"):
                self._a["img"] = m.group(1)

    def handle_endtag(self, tag):
        if tag in ("script", "style") and self._skip:
            self._skip -= 1
        elif tag in self.NAV_TAGS and self._nav:
            self._nav -= 1
        if tag == "title":
            self._in_title = False
        if tag == "a":
            self._a = None

    def handle_data(self, d):
        if self._skip:
            return
        if self._in_title:
            self.title += d
        if self._a is not None:
            self._a["text"].append(d)
        if not self._nav:
            self.text.append(d)


def img_src(a):
    for key in ("data-src", "data-lazy-src", "data-original", "data-srcset", "src", "srcset"):
        v = a.get(key, "").strip()
        if not v or v.startswith("data:"):
            continue
        if "srcset" in key:
            # größtes Bild aus srcset nehmen
            parts = [p.strip().split() for p in v.split(",") if p.strip()]
            best = parts[-1][0] if parts else ""
            if best:
                return best
            continue
        return v
    return None


def parse_page(text):
    p = PageParser()
    try:
        p.feed(text)
    except Exception:
        pass
    return p


def clean(s, n=None):
    s = html.unescape(re.sub(r"<[^>]+>", " ", s or ""))
    s = re.sub(r"\s+", " ", s).strip()
    if n and len(s) > n:
        s = s[: n - 1].rsplit(" ", 1)[0] + "…"
    return s


# ───────────────────────── Feeds lesen ─────────────────────────

def parse_date(s):
    if not s:
        return None
    s = s.strip()
    try:
        d = parsedate_to_datetime(s)
    except Exception:
        d = None
    if d is None:
        try:
            d = datetime.fromisoformat(s.replace("Z", "+00:00"))
        except Exception:
            m = re.match(r"(\d{4}-\d{2}-\d{2})", s)
            if not m:
                return None
            d = datetime.fromisoformat(m.group(1))
    if d.tzinfo is None:
        d = d.replace(tzinfo=timezone.utc)
    return d.astimezone(timezone.utc).replace(microsecond=0).isoformat()


def local(tag):
    return tag.rsplit("}", 1)[-1].lower()


def parse_feed(text, base):
    text = re.sub(r"^\s*<\?xml[^>]*\?>", "", text)
    root = ET.fromstring(text)
    entries = [el for el in root.iter() if local(el.tag) in ("item", "entry")]
    items = []
    for e in entries:
        it = {"title": "", "url": "", "date": None, "summary": "", "img": None}
        content_html = ""
        for c in e:
            name, full = local(c.tag), c.tag
            val = (c.text or "").strip()
            if name == "title":
                it["title"] = clean(val)
            elif name == "link":
                href = c.get("href")
                rel = c.get("rel", "alternate")
                if href and rel == "alternate":
                    it["url"] = href
                elif val and not it["url"]:
                    it["url"] = val
            elif name in ("pubdate", "published", "date", "issued") and not it["date"]:
                it["date"] = parse_date(val)
            elif name == "updated" and not it["date"]:
                it["date"] = parse_date(val)
            elif name in ("description", "summary"):
                content_html = content_html or val
                it["summary"] = it["summary"] or clean(val, 260)
            elif name in ("encoded", "content"):
                content_html = val or content_html
                if not it["summary"]:
                    it["summary"] = clean(val, 260)
            elif name == "enclosure" and "image" in (c.get("type") or "image"):
                it["img"] = it["img"] or c.get("url")
            elif name in ("thumbnail", "content") and "media" in full:
                it["img"] = it["img"] or c.get("url")
            elif name == "group":
                for g in c:
                    if local(g.tag) in ("thumbnail", "content") and g.get("url"):
                        it["img"] = it["img"] or g.get("url")
        if not it["img"] and content_html:
            m = re.search(r'<img[^>]+src=["\']([^"\']+)', html.unescape(content_html))
            if m:
                it["img"] = m.group(1)
        if it["url"]:
            it["url"] = urljoin(base, it["url"])
            if it["img"]:
                it["img"] = urljoin(it["url"], it["img"])
            items.append(it)
    return items


def discover_feed(src, st, home_page):
    """Sucht einen Feed und merkt sich das Ergebnis eine Woche lang."""
    if src.get("feed"):
        return src["feed"]
    checked = st.get("feed_checked")
    if checked and (datetime.now(timezone.utc) - datetime.fromisoformat(checked)
                    < timedelta(days=FEED_RECHECK_DAYS)):
        return st.get("feed_url")
    st["feed_checked"] = now_iso()
    st["feed_url"] = None
    candidates = []
    if home_page is not None:
        base = src["website"]
        for f in home_page.feeds:
            u = urljoin(base, f)
            if "comment" not in u.lower():
                candidates.append(u)
    if not candidates and src.get("website"):
        root = "{0.scheme}://{0.netloc}".format(urlparse(src["website"]))
        candidates = [root + p for p in FEED_PATHS]
    for u in candidates[:6]:
        try:
            text, ctype, final = fetch(u)
            if looks_like_feed(text) and parse_feed(text, final):
                st["feed_url"] = final
                log(f"   Feed gefunden: {final}")
                return final
        except Exception:
            continue
    return None


# ───────────────────────── Seiten beobachten ─────────────────────────

def norm_host(h):
    return h.lower().removeprefix("www.")


def norm_url(u):
    u = urldefrag(u)[0]
    p = urlparse(u)
    path = p.path.rstrip("/") or "/"
    q = ("?" + p.query) if p.query else ""
    return f"{p.scheme}://{p.netloc.lower()}{path}{q}"


def project_links(page, page_url, website):
    """Wählt aus allen Links diejenigen aus, die wie Projekte/Beiträge aussehen."""
    hosts = {norm_host(urlparse(page_url).netloc)}
    if website:
        hosts.add(norm_host(urlparse(website).netloc))
    skip = {norm_url(page_url)}
    if website:
        skip.add(norm_url(website))
    root = "{0.scheme}://{0.netloc}".format(urlparse(page_url))
    skip.add(norm_url(root))

    found = {}
    for a in page.links:
        href = a["href"].strip()
        if not href or href.startswith(("mailto:", "tel:", "javascript:", "#")):
            continue
        u = urljoin(page_url, href)
        p = urlparse(u)
        if p.scheme not in ("http", "https") or norm_host(p.netloc) not in hosts:
            continue
        if SKIP_EXT.search(p.path) or SKIP_PATH.search(p.path + ("?" + p.query if p.query else "")):
            continue
        nu = norm_url(u)
        if nu in skip:
            continue
        text = clean(" ".join(a["text"])) or clean(a["title"])
        img = urljoin(page_url, a["img"]) if a["img"] else None
        if nu in found:
            f = found[nu]
            f["text"] = f["text"] if len(f["text"]) >= len(text) else text
            f["img"] = f["img"] or img
            f["nav"] = f["nav"] and a["nav"]
        else:
            found[nu] = {"url": nu, "text": text, "img": img, "nav": a["nav"]}

    links = [f for f in found.values() if not f["nav"]]
    # Liegen viele Links unterhalb der beobachteten Seite, nur diese nehmen
    base_path = urlparse(page_url).path.rstrip("/")
    if base_path:
        under = [f for f in links if urlparse(f["url"]).path.startswith(base_path + "/")]
        if len(under) >= 3:
            links = under
    return links


def page_fingerprint(page):
    txt = re.sub(r"\s+", " ", " ".join(page.text)).strip()
    txt = re.sub(r"\d", "", txt)  # Zahlen (Datum, Zähler) ignorieren
    return hashlib.sha1(txt.encode("utf-8", "ignore")).hexdigest()


def detail_info(url):
    try:
        text, ctype, final = fetch(url)
    except Exception:
        return {}
    p = parse_page(text)
    m = p.meta
    img = m.get("og:image") or m.get("twitter:image") or p._first_img
    return {
        "title": clean(m.get("og:title") or p.title, 140),
        "summary": clean(m.get("og:description") or m.get("description"), 260),
        "img": urljoin(final, img) if img else None,
    }


# ───────────────────────── Ein Büro verarbeiten ─────────────────────────

def process(src, st):
    """Gibt neue Einträge zurück und aktualisiert den Zustand des Büros."""
    new_items = []
    errors = []
    st.setdefault("seen", {})
    st.setdefault("projects", [])
    known_urls = set(st["seen"])
    home_page = None

    # Startseite (für Feed-Suche) holen, wenn Feed noch unbekannt
    if src.get("website") and not src.get("feed"):
        needs_check = not st.get("feed_checked") or (
            datetime.now(timezone.utc) - datetime.fromisoformat(st["feed_checked"])
            >= timedelta(days=FEED_RECHECK_DAYS))
        if needs_check:
            try:
                text, _, _ = fetch(src["website"])
                home_page = parse_page(text)
            except Exception as e:
                errors.append(f"Startseite: {type(e).__name__}")

    # 1) Feeds (Website + Instagram)
    feeds = []
    feed_url = discover_feed(src, st, home_page) if src.get("website") else None
    if feed_url:
        feeds.append((feed_url, "feed"))
    if src.get("instagram_feed"):
        feeds.append((src["instagram_feed"], "instagram"))
    for url, kind in feeds:
        try:
            text, _, final = fetch(url)
            for it in parse_feed(text, final)[:40]:
                nu = norm_url(it["url"])
                if nu in known_urls:
                    continue
                known_urls.add(nu)
                st["seen"][nu] = now_iso()
                new_items.append({**it, "url": it["url"], "kind": kind})
        except Exception as e:
            errors.append(f"{'Instagram-' if kind == 'instagram' else ''}Feed: {type(e).__name__}")

    # 2) Seiten beobachten
    detail_budget = MAX_DETAIL_FETCH
    any_links = False
    any_ok = False
    for wurl in src.get("watch", []):
        try:
            text, _, final = fetch(wurl)
        except Exception as e:
            errors.append(f"{urlparse(wurl).path or '/'}: {type(e).__name__}")
            continue
        any_ok = True
        page = parse_page(text)
        links = project_links(page, final, src.get("website"))
        fp_key = "fp:" + norm_url(wurl)
        fp = page_fingerprint(page)
        # Erster erfolgreicher Abruf dieser Seite = Bestand, nichts ist "neu"
        first_run = fp_key not in st

        if len(links) >= 2:
            any_links = True
            fresh = [l for l in links if l["url"] not in known_urls]
            # Sehr viele neue Links auf einmal = Website umgebaut → als Bestand
            baseline = first_run or len(fresh) > 12
            for l in fresh:
                known_urls.add(l["url"])
                st["seen"][l["url"]] = now_iso()
                proj = {"url": l["url"], "title": l["text"][:140], "img": l["img"]}
                if baseline:
                    st["projects"].append(proj)   # Bestand, kein "neu"
                    continue
                if detail_budget > 0:
                    detail_budget -= 1
                    d = detail_info(l["url"])
                    proj["title"] = proj["title"] if len(proj["title"]) > 3 else (d.get("title") or "")
                    proj["img"] = proj["img"] or d.get("img")
                    proj["summary"] = d.get("summary", "")
                st["projects"].insert(0, proj)
                new_items.append({**proj, "kind": "neu", "date": now_iso()})
        elif st.get(fp_key) and st[fp_key] != fp:
            # Seite ohne erkennbare Projektlinks – nur Änderung melden
            new_items.append({"url": final, "kind": "update", "date": now_iso(),
                              "title": "Website wurde aktualisiert",
                              "summary": clean(page.meta.get("og:description") or page.title, 200),
                              "img": urljoin(final, page.meta["og:image"]) if page.meta.get("og:image") else None})
        st[fp_key] = fp

    if any_ok:
        st["mode"] = "links" if any_links else "page"
    st["projects"] = st["projects"][:60]
    st["errors"] = errors
    st["last_run"] = now_iso()
    if not errors:
        st["last_ok"] = st["last_run"]
    return new_items


# ───────────────────────── Ablauf ─────────────────────────

def slug(name):
    s = name.lower()
    for a, b in (("ä", "ae"), ("ö", "oe"), ("ü", "ue"), ("ß", "ss"), ("é", "e"), ("š", "s"), ("á", "a")):
        s = s.replace(a, b)
    return re.sub(r"[^a-z0-9]+", "-", s).strip("-")


def load_sources():
    cp = configparser.ConfigParser(interpolation=None, strict=False)
    with open(os.path.join(ROOT, "bueros.ini"), encoding="utf-8") as f:
        cp.read_file(f)
    out = []
    for name in cp.sections():
        s = cp[name]
        get = lambda k: (s.get(k) or "").strip()
        out.append({
            "id": slug(name),
            "name": name.strip(),
            "ort": get("ort"),
            "website": get("website"),
            "watch": get("beobachten").split(),
            "feed": get("feed"),
            "instagram": get("instagram").lstrip("@"),
            "instagram_feed": get("instagram_feed"),
            "hinweis": get("hinweis"),
            "kartei": get("kartei"),
        })
    return out


def load_state():
    try:
        with open(STATE_FILE, encoding="utf-8") as f:
            return json.load(f)
    except FileNotFoundError:
        return {"sources": {}, "items": []}


def main():
    sources = load_sources()
    state = load_state()
    state.setdefault("sources", {})
    state.setdefault("items", [])
    if "--nur-seite" in sys.argv:   # nur die Website neu bauen, nichts abrufen
        render(sources, state)
        log("Seite neu gebaut.")
        return
    only = {a for a in sys.argv[1:] if not a.startswith("--")}  # optional: nur bestimmte Büros (slug)

    def job(src):
        st = state["sources"].setdefault(src["id"], {})
        if only and src["id"] not in only:
            return src, []
        t = time.time()
        try:
            items = process(src, st)
        except Exception as e:
            st["errors"] = [f"Fehler: {type(e).__name__}: {e}"[:200]]
            items = []
        log(f"{src['name']:<32} {len(items):>3} neu  {time.time() - t:5.1f}s"
            + (f"  ⚠ {', '.join(st.get('errors', []))}" if st.get("errors") else ""))
        return src, items

    with ThreadPoolExecutor(max_workers=8) as ex:
        results = list(ex.map(job, sources))

    stamp = now_iso()
    existing = {i["url"] for i in state["items"]}
    added = 0
    for src, items in results:
        for it in items:
            if it["url"] in existing and it.get("kind") != "update":
                continue
            existing.add(it["url"])
            state["items"].append({
                "id": hashlib.sha1((src["id"] + it["url"] + (it.get("date") or stamp)).encode()).hexdigest()[:12],
                "source": src["id"],
                "kind": it.get("kind", "feed"),
                "title": it.get("title") or "",
                "url": it["url"],
                "img": it.get("img"),
                "summary": it.get("summary", ""),
                "date": it.get("date") or stamp,
                "found": stamp,
            })
            added += 1
    state["items"].sort(key=lambda i: i["date"], reverse=True)
    state["items"] = state["items"][:MAX_ITEMS]
    state["updated"] = stamp

    os.makedirs(os.path.dirname(STATE_FILE), exist_ok=True)
    with open(STATE_FILE, "w", encoding="utf-8") as f:
        json.dump(state, f, ensure_ascii=False, indent=1)

    render(sources, state)
    log(f"\nFertig: {added} neue Einträge, {len(state['items'])} insgesamt.")


def render(sources, state):
    bueros = []
    for s in sources:
        st = state["sources"].get(s["id"], {})
        if not s["website"]:
            status = "keine Website"
        elif st.get("errors") and not st.get("last_ok"):
            status = "nicht erreichbar"
        elif st.get("feed_url") or s.get("feed"):
            status = "Feed"
        elif st.get("mode") == "links":
            status = "Seite beobachtet"
        elif st.get("mode") == "page":
            status = "Änderungen"
        elif not s["watch"]:
            status = "nur Link"
        else:
            status = "noch nicht geprüft"
        bueros.append({
            "id": s["id"], "name": s["name"], "ort": s["ort"],
            "website": s["website"], "instagram": s["instagram"],
            "hinweis": s["hinweis"], "status": status,
            "errors": st.get("errors", []), "last_ok": st.get("last_ok"),
            "projects": st.get("projects", [])[:24],
        })
    data = {"updated": state.get("updated"), "bueros": bueros, "items": state["items"]}
    with open(TEMPLATE, encoding="utf-8") as f:
        tpl = f.read()
    payload = json.dumps(data, ensure_ascii=False).replace("</", "<\\/")
    os.makedirs(os.path.dirname(OUT_FILE), exist_ok=True)
    with open(OUT_FILE, "w", encoding="utf-8") as f:
        f.write(tpl.replace("/*__DATA__*/null", payload))
    # Die Seite soll nicht in Suchmaschinen auftauchen (sie zeigt Bilder fremder Büros)
    with open(os.path.join(os.path.dirname(OUT_FILE), "robots.txt"), "w", encoding="utf-8") as f:
        f.write("User-agent: *\nDisallow: /\n")


if __name__ == "__main__":
    main()
