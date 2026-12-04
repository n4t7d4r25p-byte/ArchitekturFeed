#!/usr/bin/env python3
"""
Kartei – sammelt die Projekte aller Büros aus bueros.ini und schlägt Tags vor.

Ablauf pro Büro:
  1. Projektliste(n) und Sitemap lesen → Adressen aller Projektseiten
  2. Jede neue Projektseite laden: Titel, Bild, Kurztext, Fakten (Jahr, Ort,
     Bauherrschaft, Fläche …) und Volltext-Auszug herauslesen
  3. Tags vergeben (Typologie, Bauaufgabe, Konstruktion, Material, Bauträger-Art,
     Land, Ort, Jahrzehnt, Status)
Ergebnis: docs/kartei.json (für die Website) und data/kartei_state.json (Gedächtnis).

Aufruf:
  python kartei.py                  normaler Durchlauf
  python kartei.py --pro-buero 40   weniger Seiten pro Büro und Durchlauf
  python kartei.py --neu-taggen     nur Tags neu berechnen (nichts laden)
  python kartei.py --nur pool-architekten buchner-bruendler

Nur Python-Standardbibliothek. Respektiert robots.txt und wartet zwischen Abrufen.
"""
import argparse
import html
import json
import os
import re
import sys
import threading
import time
import unicodedata
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone, timedelta
from html.parser import HTMLParser
from urllib.error import HTTPError
from urllib.parse import urljoin, urlparse
from urllib.robotparser import RobotFileParser

import build

ROOT = build.ROOT
STATE = os.path.join(ROOT, "data", "kartei_state.json")
OUT = os.path.join(ROOT, "docs", "kartei.json")
REPORT = os.path.join(ROOT, "data", "kartei_bericht.txt")
FIXES = os.path.join(ROOT, "korrekturen.txt")

BOT = "ArchitekturKartei"
build.UA = f"Mozilla/5.0 (compatible; {BOT}/1.0; persoenliches Referenzarchiv)"
DELAY = 0.4              # Sekunden Pause zwischen zwei Abrufen derselben Website
MAX_CANDIDATES = 500     # mehr Projektseiten pro Büro werden nicht verfolgt
REDISCOVER_HOURS = 20
THIS_YEAR = datetime.now().year


def now_iso():
    return datetime.now(timezone.utc).replace(microsecond=0).isoformat()


def log(*a):
    print(*a, flush=True)


def fold(s):
    """Kleinbuchstaben ohne Akzente/Umlaute – für robuste Vergleiche."""
    s = (s or "").replace("ß", "ss").replace("’", "'").replace("‘", "'")
    return "".join(c for c in unicodedata.normalize("NFKD", s) if not unicodedata.combining(c)).lower()


# ═════════════════════════ Netzwerk (höflich) ═════════════════════════

_last, _lock, _robots = {}, threading.Lock(), {}


def polite_fetch(url):
    host = urlparse(url).netloc
    with _lock:
        wait = _last.get(host, 0) + DELAY - time.time()
        _last[host] = time.time() + max(wait, 0)
    if wait > 0:
        time.sleep(wait)
    return build.fetch(url)


def erlaubt(url):
    p = urlparse(url)
    key = f"{p.scheme}://{p.netloc}"
    if key not in _robots:
        rp = RobotFileParser()
        try:
            text, _, _ = build.fetch(key + "/robots.txt")
            if text.lstrip().lower().startswith("<"):
                raise ValueError("kein robots.txt")
            rp.parse(text.splitlines())
            _robots[key] = rp
        except Exception:
            _robots[key] = None
    rp = _robots[key]
    return True if rp is None else rp.can_fetch(BOT, url)


# ═════════════════════════ Projektseiten finden ═════════════════════════

PAGER = re.compile(r"([?&](page|seite|paged|pg|pagina)=\d+|/(page|seite|seiten|pagina)/\d+/?$)", re.I)
PROJECT_WORDS = re.compile(r"(projekt|project|projet|werk|work|arbeit|bauten|realis|portfolio|progett|proyecto|"
                           r"obra|built|gebaut|oeuvre|archiv|archive|opere)", re.I)
STOP_TITLES = {"projekte", "projects", "projets", "projecten", "progetti", "proyectos", "work", "werk", "news",
               "aktuell", "kontakt", "contact", "about", "uber uns", "buro", "team", "impressum", "home", "start",
               "archiv", "archive", "publikationen", "publications", "wettbewerbe", "competitions", "presse",
               "press", "jobs", "index", "404", "page not found", "seite nicht gefunden", "nicht gefunden",
               "info", "office", "studio", "arbeiten", "bauten", "realisierungen", "selected work"}


def _segs(u):
    return [s for s in urlparse(u).path.split("/") if s]


def lang_of(u):
    s = _segs(u)
    return s[0].lower() if len(s) > 1 and re.fullmatch(r"[a-zA-Z]{2}", s[0]) else None


def first_seg(u):
    s = _segs(u)
    if lang_of(u):
        s = s[1:]
    return s[0].lower() if len(s) >= 2 else ""


def listing(url, website, maxpages=8):
    """Liest eine Projektliste inklusive Seite 2, 3 … Gibt (links, fehler) zurück."""
    found, errs, seen, queue = {}, [], set(), [url]
    base = urlparse(url)
    while queue and len(seen) < maxpages:
        u = queue.pop(0)
        if u in seen or not erlaubt(u):
            continue
        seen.add(u)
        try:
            text, _, final = polite_fetch(u)
        except Exception as e:
            errs.append(f"{urlparse(u).path or '/'}: {type(e).__name__}")
            continue
        page = build.parse_page(text)
        for l in build.project_links(page, final, website):
            if not PAGER.search(l["url"]):
                found.setdefault(l["url"], l)
        for a in page.links:
            h = urljoin(final, a["href"])
            pu = urlparse(h)
            if (PAGER.search(h) and pu.netloc == base.netloc and h not in seen
                    and pu.path.rstrip("/").startswith(base.path.rstrip("/"))):
                queue.append(h)
    return found, errs


def sitemap_urls(website):
    root = "{0.scheme}://{0.netloc}".format(urlparse(website))
    loc = re.compile(r"<loc>\s*([^<]+?)\s*</loc>")
    for path in ("/sitemap.xml", "/sitemap_index.xml", "/wp-sitemap.xml", "/sitemap-index.xml"):
        if not erlaubt(root + path):
            continue
        try:
            text, _, _ = polite_fetch(root + path)
        except Exception:
            continue
        locs = [html.unescape(x).strip() for x in loc.findall(text)]
        if not locs:
            continue
        subs = [l for l in locs if l.lower().split("?")[0].endswith(".xml")]
        pages = [l for l in locs if l not in subs]
        subs.sort(key=lambda s: 0 if PROJECT_WORDS.search(s) else 1)
        for s in subs[:12]:
            try:
                t, _, _ = polite_fetch(s)
            except Exception:
                continue
            pages += [html.unescape(x).strip() for x in loc.findall(t)
                      if not x.strip().lower().split("?")[0].endswith(".xml")]
        return pages
    return []


def discover(src):
    """Alle Adressen, die nach Projektseiten aussehen."""
    website = src["website"]
    watch = src["watch"] or [website]
    found, errs = {}, []
    for w in watch:
        f, e = listing(w, website)
        found.update(f)
        errs += e
    cands = dict(found)
    dom = None
    if cands:
        seg, n = Counter(first_seg(u) for u in cands).most_common(1)[0]
        if n >= 5:      # klar erkennbare Projektliste: nur diese Adressen verfolgen
            dom = seg
            cands = {u: l for u, l in cands.items() if first_seg(u) == dom}
        elif n >= 2:    # kleine Liste: Verzeichnis merken, damit die Sitemap ergänzen kann
            dom = seg
    # Sitemap ergänzt, was die Liste nicht zeigt (z. B. „Mehr laden“)
    if dom:
        wlang = lang_of(watch[0])
        known = {build.norm_url(u) for u in cands}
        wh = build.norm_host(urlparse(website).netloc)
        for u in sitemap_urls(website):
            pu = urlparse(u)
            if (build.norm_host(pu.netloc) != wh or build.SKIP_PATH.search(pu.path)
                    or build.SKIP_EXT.search(pu.path) or PAGER.search(u)):
                continue
            if first_seg(u) != dom or lang_of(u) != wlang:
                continue
            nu = build.norm_url(u)
            if nu not in known:
                known.add(nu)
                cands[nu] = {"url": nu, "text": "", "img": None}
    urls = list(cands)[:MAX_CANDIDATES]
    return urls, errs


# ═════════════════════════ Projektseite lesen ═════════════════════════

BADIMG = re.compile(r"(logo|icon|sprite|favicon|avatar|spacer|pixel|blank|loader|placeholder|\.svg|\.gif|"
                    r"gravatar|emoji|arrow|close|cursor|/flags?/)", re.I)


class Detail(HTMLParser):
    SKIP = {"script", "style", "noscript", "svg", "template", "nav", "footer", "iframe", "select", "option"}

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.meta, self.title, self.h1 = {}, "", ""
        self.nodes, self.imgs = [], []
        self._skip, self._title, self._h1, self._h1done = 0, False, False, False

    def handle_starttag(self, tag, attrs):
        a = {k.lower(): (v or "") for k, v in attrs}
        if tag in self.SKIP:
            self._skip += 1
            return
        if tag == "meta":
            key = (a.get("property") or a.get("name") or "").lower()
            if key and key not in self.meta:
                self.meta[key] = a.get("content", "")
        elif tag == "title":
            self._title = True
        elif tag == "h1" and not self._h1done:
            self._h1 = True
        elif tag in ("img", "source") and not self._skip:
            src = build.img_src(a)
            w = a.get("width", "")
            if src and not BADIMG.search(src) and not (w.isdigit() and int(w) < 120):
                self.imgs.append(src)

    def handle_endtag(self, tag):
        if tag in self.SKIP:
            if self._skip:
                self._skip -= 1
        elif tag == "title":
            self._title = False
        elif tag == "h1" and self._h1:
            self._h1, self._h1done = False, True

    def handle_data(self, data):
        if self._title:
            self.title += data
            return
        if self._skip:
            return
        if self._h1:
            self.h1 += data
        for line in re.split(r"[\r\n]+", data):
            t = re.sub(r"\s+", " ", line).strip()
            if t:
                self.nodes.append(t)


# Bezeichnungen, hinter denen Fakten stehen (mehrsprachig) → Feld
FIELD_LABELS = {
    "jahr": ["jahr", "jahre", "year", "annee", "jaar", "anno", "año", "fertigstellung", "completion", "completed",
             "realisiert", "realisierung", "realisation", "bauzeit", "ausführung", "built", "gebaut", "oplevering",
             "voltooid", "uitgevoerd", "completamento", "finalización", "realizacion", "baujahr", "year of completion",
             "année de réalisation", "date de livraison", "livraison", "bezug", "übergabe", "completion date"],
    "wettbewerb": ["wettbewerb", "competition", "concours", "prijsvraag", "concorso", "concurso", "studienauftrag",
                   "wettbewerbsjahr"],
    "planung": ["planung", "planungszeit", "design", "ontwerp", "progetto", "diseño", "etude", "études"],
    "ort": ["ort", "standort", "location", "lieu", "localisation", "adresse", "address", "plaats", "locatie", "adres",
            "luogo", "località", "localita", "ubicación", "ubicacion", "lugar", "stadt", "city", "projektort",
            "baustandort", "site", "place", "situation", "emplacement", "lokalisatie"],
    "land": ["land", "country", "pays", "paese", "país", "pais"],
    "bauherr": ["bauherrschaft", "bauherr", "bauherrin", "bauherren", "bauherrschaft/auftraggeber", "auftraggeber",
                "auftraggeberin", "bauträger", "bauträgerin", "eigentümer", "eigentümerin", "investor", "client",
                "clients", "owner", "developer", "maître d'ouvrage", "maitre d'ouvrage", "maître d’ouvrage",
                "opdrachtgever", "bouwheer", "committente", "cliente", "promotore", "promotor", "propietario",
                "promoteur", "commanditaire", "bauherrschaft / auftraggeber", "auftrag von", "für", "for",
                "builder", "kunde", "kunden", "projektträger", "trägerschaft"],
    "typologie": ["programm", "program", "programme", "programma", "nutzung", "use", "typologie", "typology",
                  "typologia", "tipologia", "tipología", "gebäudetyp", "building type", "type", "typ", "kategorie",
                  "category", "categorie", "catégorie", "categoria", "bauaufgabe", "aufgabe", "functie", "fonction",
                  "funktion", "function", "usage", "uso", "gebäudeart", "projekttyp", "project type", "genre",
                  "nutzungen", "programmes"],
    "konstruktion": ["konstruktion", "construction", "bauweise", "tragwerk", "structure", "structuur",
                     "konstruktionsart", "tragkonstruktion", "bouwsysteem", "costruzione", "struttura", "estructura",
                     "constructie", "bautechnik", "bausystem", "system", "tragstruktur"],
    "material": ["material", "materialien", "materials", "matériaux", "materiaal", "materiali", "materiales",
                 "fassade", "facade", "façade", "gevel", "facciata", "fachada", "materialisierung", "materialität"],
    "flaeche": ["bruttogeschossfläche", "bgf", "geschossfläche", "gesamtfläche", "nutzfläche", "gfa", "floor area",
                "gross floor area", "surface", "oppervlakte", "area", "superficie", "grundstücksfläche", "hnf",
                "geschossfläche gf", "gf", "surface de plancher", "vloeroppervlakte", "surface plancher"],
    "status": ["status", "phase", "fase", "stato", "estado", "projektstatus", "stand der arbeiten"],
}
LABEL2FIELD = {fold(l): f for f, ls in FIELD_LABELS.items() for l in ls}
INLINE = re.compile(r"^([^:：]{2,40}?)\s*[:：]\s*(.+)$")


def norm_label(s):
    return fold(s).strip(" :*.-–—·|")


def extract_facts(nodes):
    facts = {}
    parts = []
    for n in nodes:
        parts += [p.strip() for p in re.split(r"\s+[|•·]\s+|;\s+", n) if p.strip()] if ":" in n else [n]
    n_ = len(parts)
    for i, node in enumerate(parts):
        m = INLINE.match(node)
        if m:
            field = LABEL2FIELD.get(norm_label(m.group(1)))
            if field and field not in facts and len(m.group(2)) <= 200:
                facts[field] = m.group(2).strip()
                continue
        if len(node) > 40:
            continue
        field = LABEL2FIELD.get(norm_label(node))
        if field and field not in facts and i + 1 < n_:
            nxt = parts[i + 1]
            if norm_label(nxt) in LABEL2FIELD or len(nxt) > 200:
                continue
            facts[field] = nxt
    return facts


def clean_title(raw, office, h1):
    t = raw or h1 or ""
    parts = [p.strip() for p in re.split(r"\s+[|–—·•»]\s+|\s+-\s+|\s*\|\s*", t) if p.strip()]
    on = fold(office)

    def is_office(p):
        pf = fold(p)
        return pf == on or (len(pf) > 2 and (on in pf or pf in on))

    parts = [p for p in parts if not is_office(p) and fold(p) not in STOP_TITLES]
    title = parts[0] if parts else (h1 or "").strip()
    return re.sub(r"\s+", " ", title)[:160]


def years(s):
    return [int(y) for y in re.findall(r"(?<!\d)(19\d\d|20[0-4]\d)(?!\d)", s or "")]


def extract(src, url, final, text):
    """Projektseite → Rohdaten. None, wenn die Seite kein Projekt zu sein scheint."""
    d = Detail()
    try:
        d.feed(text)
    except Exception:
        pass
    titel = clean_title(d.meta.get("og:title") or d.title, src["name"], clean_h1(d.h1))
    if not titel or fold(titel) in STOP_TITLES:
        return None
    # Büroname aus allen Texten entfernen (steckt sonst als Stichwort in jedem Projekt)
    strip_office = re.compile(re.escape(src["name"]), re.I)
    desc = build.clean(d.meta.get("og:description") or d.meta.get("description") or "", 320)
    desc = strip_office.sub("", desc).strip()
    if not desc:   # keine Meta-Beschreibung: ersten richtigen Absatz nehmen
        for n in d.nodes:
            if len(n) >= 50 and "cookie" not in n.lower() and "©" not in n and not INLINE.match(n[:45]):
                desc = build.clean(strip_office.sub("", n), 320)
                break
    bilder = []
    og = d.meta.get("og:image") or d.meta.get("twitter:image")
    if og:
        bilder.append(urljoin(final, og))
    for im in d.imgs:
        u = urljoin(final, im)
        if u not in bilder:
            bilder.append(u)
        if len(bilder) >= 7:
            break
    facts = extract_facts(d.nodes)
    body = " ".join(n for n in d.nodes if "cookie" not in n.lower())
    body = strip_office.sub(" ", body)
    if not bilder and not desc and not facts and len(body) < 200:
        return None
    core = " ".join([titel, desc[:400]] + [facts.get(k, "") for k in ("typologie", "konstruktion", "material", "status")])
    broad = core + " " + body[:1800]
    return {
        "buero": src["id"], "url": final, "titel": titel, "text": desc,
        "bild": bilder[0] if bilder else None, "bilder": bilder[1:7],
        "fakten": {k: v[:200] for k, v in facts.items()},
        "roh": {"k": core[:700], "b": broad[:2300]}, "geladen": now_iso(),
    }


def clean_h1(h):
    return re.sub(r"\s+", " ", h or "").strip()


# ═════════════════════════ Orte und Länder ═════════════════════════

COUNTRY_TXT = """Schweiz: schweiz|suisse|switzerland|svizzera|zwitserland|suiza|swiss
Deutschland: deutschland|germany|allemagne|duitsland|germania|alemania
Österreich: österreich|austria|autriche|oostenrijk
Niederlande: niederlande|netherlands|the netherlands|pays-bas|nederland|holland|olanda|paises bajos
Belgien: belgien|belgium|belgique|belgië|belgie|belgio|belgica
Frankreich: frankreich|france|frankrijk|francia
Italien: italien|italy|italie|italia
Spanien: spanien|spain|espagne|españa|spanje|espana
Vereinigtes Königreich: vereinigtes königreich|united kingdom|uk|england|scotland|schottland|wales|grossbritannien|great britain|royaume-uni|engeland|inghilterra|reino unido
Luxemburg: luxemburg|luxembourg|luxemburgo
Liechtenstein: liechtenstein
Portugal: portugal
Dänemark: dänemark|denmark|danemark|denemarken|dinamarca
Schweden: schweden|sweden|suède|zweden|svezia
Norwegen: norwegen|norway|norvège|noorwegen|noruega
Finnland: finnland|finland|finlande
Polen: polen|poland|pologne|polonia
Tschechien: tschechien|czech republic|czechia|tchéquie|tsjechië|repubblica ceca
Ungarn: ungarn|hungary|hongrie
Griechenland: griechenland|greece|grèce|griekenland|grecia
Kroatien: kroatien|croatia|croatie|kroatië|croazia
Slowenien: slowenien|slovenia|slovénie|slovenië
USA: usa|united states|vereinigte staaten|états-unis|verenigde staten|stati uniti
Kanada: kanada|canada
Mexiko: mexiko|mexico|mexique|messico|méxico
Japan: japan|japon|giappone|japón
China: china|chine|cina
Türkei: türkei|turkey|türkiye|turquie|turkije|turchia
Marokko: marokko|morocco|maroc|marocco|marruecos
Libanon: libanon|lebanon|liban
Irland: irland|ireland|irlande|ierland
"""
CODES = {"CH": "Schweiz", "DE": "Deutschland", "AT": "Österreich", "NL": "Niederlande", "BE": "Belgien",
         "FR": "Frankreich", "IT": "Italien", "ES": "Spanien", "UK": "Vereinigtes Königreich",
         "GB": "Vereinigtes Königreich", "LU": "Luxemburg", "LI": "Liechtenstein", "PT": "Portugal",
         "DK": "Dänemark", "SE": "Schweden", "NO": "Norwegen", "FI": "Finnland", "PL": "Polen",
         "CZ": "Tschechien", "US": "USA"}

# Städte (erste Schreibweise = Anzeigename). Ein „*“ am Ende: nur aus dem Feld „Ort“, nicht aus Fließtext.
CITY_TXT = """Schweiz: Zürich|Zurich, Basel|Bâle, Bern|Berne, Genf|Geneva|Genève, Lausanne, Luzern|Lucerne, St. Gallen|Sankt Gallen|St Gallen, Winterthur, Lugano, Zug*, Chur, Biel|Bienne, Fribourg, Thun, Aarau, Olten, Solothurn, Schaffhausen, Sion, Vevey, Montreux, Neuchâtel|Neuenburg, Uster, Dübendorf, Wädenswil, Horgen, Riehen, Muttenz, Liestal, Allschwil, Baden*, Locarno, Bellinzona, Frauenfeld, Rapperswil, Küsnacht, Kloten, Opfikon, Dietikon, Schlieren, Wettingen, Brugg, Burgdorf, Langenthal, Yverdon, Nyon, Morges, Martigny, Davos, St. Moritz|St Moritz, Arosa, Zermatt
Deutschland: Berlin, München|Munich, Hamburg, Köln|Cologne, Frankfurt|Frankfurt am Main, Stuttgart, Düsseldorf, Leipzig, Dresden, Hannover|Hanover, Nürnberg|Nuremberg, Bremen, Darmstadt, Freiburg|Freiburg im Breisgau, Karlsruhe, Mannheim, Heidelberg, Potsdam, Augsburg, Ulm, Regensburg, Dortmund, Bonn, Münster, Kassel, Mainz, Wiesbaden, Konstanz, Würzburg, Rostock, Weimar, Erfurt, Jena, Magdeburg, Kiel, Lübeck, Aachen, Bochum, Duisburg, Wuppertal, Bielefeld, Braunschweig, Göttingen, Tübingen, Reutlingen, Heilbronn, Pforzheim, Ingolstadt, Bamberg, Bayreuth, Passau, Rosenheim, Chemnitz, Cottbus, Essen*
Österreich: Wien|Vienna|Vienne, Graz, Linz, Salzburg, Innsbruck, Dornbirn, Bregenz, Lustenau, Klagenfurt, Feldkirch, Hohenems, St. Pölten, Villach, Wels, Steyr, Krems, Eisenstadt
Niederlande: Amsterdam, Rotterdam, Den Haag|The Hague|La Haye, Utrecht, Eindhoven, Groningen, Delft, Maastricht, Arnhem, Nijmegen|Nimwegen, Haarlem, Leiden, Tilburg, Breda, Almere, Zwolle, Amersfoort, Enschede, Apeldoorn, Dordrecht
Belgien: Brüssel|Brussels|Bruxelles|Brussel, Antwerpen|Antwerp|Anvers, Gent|Ghent|Gand, Brügge|Bruges|Brugge, Leuven|Löwen|Louvain, Lüttich|Liège|Liege|Luik, Mechelen, Hasselt, Namur, Charleroi, Mons, Kortrijk, Oostende|Ostende, Aalst, Genk, Turnhout, Tournai, Verviers
Frankreich: Paris, Lyon, Marseille, Bordeaux, Toulouse, Nantes, Strasbourg|Straßburg, Lille, Montpellier, Rennes, Grenoble, Dijon, Nancy, Metz, Rouen, Le Havre, Reims, Tours, Angers, Clermont-Ferrand, Saint-Étienne|Saint-Etienne, Toulon, Nîmes|Nimes, Avignon, Annecy, Chambéry, Brest, Caen, Limoges, Perpignan, Montreuil, Saint-Denis, Nanterre, Bagnolet, Villeurbanne, Mulhouse, Colmar, Nice*
Italien: Mailand|Milano|Milan, Rom|Roma|Rome, Turin|Torino, Bologna, Florenz|Firenze|Florence, Venedig|Venezia|Venice, Neapel|Napoli|Naples, Genua|Genova|Genoa, Bozen|Bolzano, Brixen|Bressanone, Meran|Merano, Trient|Trento, Verona, Padua|Padova, Brescia, Bergamo, Parma, Modena, Palermo, Catania, Bari, Triest|Trieste, Udine, Cagliari, Como, Varese, Lecco, Vicenza, Pisa, Siena, Lucca, Cuneo, Aosta, Sterzing|Vipiteno, Bruneck|Brunico, Klausen|Chiusa, Eppan|Appiano, Kaltern|Caldaro, Lana*
Spanien: Barcelona, Madrid, Valencia, Sevilla|Seville, Bilbao, Girona, Palma, Málaga|Malaga, Zaragoza|Saragossa, San Sebastián|Donostia, Granada, Valladolid, Vigo, Pamplona, Tarragona, Lleida, Sabadell, Terrassa, Badalona
Vereinigtes Königreich: London, Manchester, Liverpool, Glasgow, Edinburgh, Birmingham, Bristol, Leeds, Sheffield, Cambridge, Oxford, Newcastle, Nottingham, Cardiff, Belfast, Brighton, Margate, Norwich, Southampton, Plymouth
Luxemburg: Luxemburg|Luxembourg, Esch-sur-Alzette
Portugal: Lissabon|Lisbon|Lisboa, Porto, Coimbra, Braga, Faro, Évora
Dänemark: Kopenhagen|Copenhagen|København, Aarhus, Odense, Aalborg
Schweden: Stockholm, Göteborg|Gothenburg, Malmö|Malmo
Norwegen: Oslo, Bergen, Trondheim
Finnland: Helsinki, Tampere
Polen: Warschau|Warsaw|Warszawa, Krakau|Krakow|Kraków, Danzig|Gdansk|Gdańsk, Breslau|Wroclaw|Wrocław, Posen|Poznan|Poznań
Tschechien: Prag|Prague|Praha, Brünn|Brno
Ungarn: Budapest
Griechenland: Athen|Athens|Athina
Kroatien: Zagreb, Split*
Slowenien: Ljubljana
USA: New York, Los Angeles, Chicago, San Francisco, Boston, Seattle, Houston, Miami
Mexiko: Mexiko-Stadt|Mexico City|Ciudad de México, Guadalajara
Japan: Tokio|Tokyo, Osaka, Kyoto
China: Peking|Beijing, Shanghai, Shenzhen, Hongkong|Hong Kong
Türkei: Istanbul, Ankara
Marokko: Marrakesch|Marrakech, Casablanca
Libanon: Beirut
"""

COUNTRY = {}
for _l in COUNTRY_TXT.strip().splitlines():
    _c, _v = _l.split(":", 1)
    for _x in _v.split("|"):
        COUNTRY[fold(_x.strip())] = _c.strip()
CITY, CITY_TEXT = {}, {}
for _l in CITY_TXT.strip().splitlines():
    _c, _v = _l.split(":", 1)
    for _entry in _v.split(","):
        _entry = _entry.strip()
        _label_only = _entry.endswith("*")
        _vars = [x.strip() for x in _entry.rstrip("*").split("|")]
        for _x in _vars:
            CITY[fold(_x)] = (_vars[0], _c.strip())
            if not _label_only:
                CITY_TEXT[fold(_x)] = (_vars[0], _c.strip())
CITY_RX = re.compile(r"(?<![a-z])(" + "|".join(re.escape(k) for k in sorted(CITY_TEXT, key=len, reverse=True)) + r")(?![a-z])")
STREET = re.compile(r"(strasse|str\.|weg\b|platz\b|gasse|allee|rue |avenue|via |straat|laan|chemin|ring\b|quai)")


def parse_ort(value, land_value=""):
    """'Rue du Lac 12, 1800 Vevey, CH' → ('Vevey', 'Schweiz')."""
    ort = land = None
    if land_value:
        land = COUNTRY.get(fold(land_value.strip(" .()")))
    parts = [p.strip() for p in re.split(r"[,/;|]|\s[-–]\s", value or "") if p.strip()]
    keep = []
    for p in parts:
        bare = p.strip("() .")
        if fold(bare) in COUNTRY:
            land = COUNTRY[fold(bare)]
        elif bare in CODES:
            land = CODES[bare]
        else:
            keep.append(p)
    for p in keep:
        m = re.search(r"(?:\b[A-Z]{1,2}-)?\b\d{4,5}\s+([^\d].*)$", p)
        cand = re.sub(r"\(.*?\)", "", m.group(1) if m else p).strip(" .")
        hit = CITY.get(fold(cand))
        if hit:
            ort, l = hit
            land = land or l
            break
        if m and not ort:
            ort = cand[:40]
    if not ort:
        simple = [re.sub(r"\(.*?\)", "", p).strip(" .") for p in keep
                  if not re.search(r"\d", p) and not STREET.search(fold(p)) and len(p) <= 40]
        if simple:
            ort = simple[-1] if len(simple) > 1 else simple[0]
            hit = CITY.get(fold(ort))
            if hit:
                ort, l = hit
                land = land or l
    return (ort or None), land


def ort_aus_text(text):
    m = CITY_RX.search(fold(text))
    return CITY_TEXT[m.group(1)] if m else (None, None)


# ═════════════════════════ Tag-Regeln ═════════════════════════
# Jede Regel: (Gruppe, Tag, nur-im-Kerntext?, Muster). Muster werden ohne Umlaute/Akzente verglichen.
# „Kerntext“ = Titel + Kurzbeschreibung + Fakten. Strenge Regeln (strict) gelten nur dort,
# alle anderen auch im Fließtext (dann ab 2 Treffern).

RULES = []


def rule(group, tag, pattern, strict=False):
    RULES.append((group, tag, strict, re.compile(fold(pattern), re.I)))


T, E, K, M = "typologie", "eingriff", "konstruktion", "material"

rule(T, "Wohnungsbau", r"mehrfamilien|wohnbau|wohnungsbau|wohnhaus|wohnhäuser|wohnsiedlung|\bsiedlung|wohnüberbauung|wohnanlage|wohnungen|wohnquartier|wohnturm|\bapartments?\b|\bhousing\b|residential|multi-?family|\blogements?\b|woningbouw|woningen|appartementen|\babitazioni|\balloggi|\bviviendas?\b|\bwohnen\b")
rule(T, "Besondere Wohnformen", r"studentenwohn|studierendenwohn|student housing|student residence|studentenhuis|résidence étudiante|wohnheim|alterswohn|seniorenwohn|wohnen im alter|assisted living|résidence seniors|cluster ?wohn|clusterwohnung|co-?living|co-?housing|wohngemeinschaft|wohnexperiment|gemeinschaftliches wohnen|serviced apartment|pflegewohn")
rule(T, "Einfamilienhaus", r"einfamilienhaus|einfamilienhäuser|\bvilla\b|single-?family|family house|private house|country house|holiday home|ferienhaus|ferienwohnung|zweitwohnsitz|weekend house|woonhuis|eengezins|casa unifamiliar|vivienda unifamiliar|maison individuelle|maison familiale|landhaus|chalet|reihenhaus|row house|townhouse|terraced house|doppelhaus|semi-detached")
rule(T, "Bildung", r"\bschul|\bschool|\bcollege\b|gymnasium|kindergarten|\bkita\b|kindertages|\bcampus|hochschule|universit|\bécole\b|\blycée|\bcrèche|onderwijs|\bscuola|\basilo|\bescuela|\bcolegio|bildungs|tagesschule|berufsschule|\bakademie|academy|kinderhaus|kinderbetreuung|primarschule|oberstufe")
rule(T, "Kultur", r"museum|\bmusée|\bmuseo\b|\bmuzeum|ausstellung|\bgalerie\b|\bgallery\b|theater|theatre|schauspielhaus|konzert|concert|\boper\b|\bopera\b|kulturhaus|kulturzentrum|cultural|centre culturel|kunsthalle|kunstmuseum|bibliothek|\blibrary|bibliothèque|bibliotheek|biblioteca|\barchiv\b|\barchive\b|filmhaus|\bcinema|\bkino\b|stadtsaal|festsaal|kulturbau|\bsaal\b|veranstaltungs|mehrzweckhalle|dorfhaus|gemeindesaal|begegnungs")
rule(T, "Sakralbau", r"\bkirche|kapelle|\bchurch|\bchapel|cathedral|\bkloster|monaster|\béglise|\bchapelle|\bkerk\b|\bkapel\b|\bchiesa|cappella|iglesia|moschee|mosque|synagoge|friedhof|cemetery|krematorium|aufbahrung|abdankung|pfarrhaus|pfarrei|gemeindezentrum")
rule(T, "Büro & Verwaltung", r"bürogebäude|bürohaus|büro- und|bürobau|bürokomplex|verwaltung|office building|office block|headquarters|hauptsitz|\bbureaux\b|\bkantoor|\bkantoren|\buffici\b|oficinas|rathaus|town hall|stadthaus|gemeindehaus|hôtel de ville|stadhuis|municipio|ayuntamiento|gericht|courthouse|tribunal|polizei|\bpolice\b|arbeitsplatz|workplace|coworking|geschäftshaus", strict=True)
rule(T, "Gewerbe & Industrie", r"gewerbe|industri|fabrik|factory|manufactur|werkstatt|workshop|produktion|\bhalle\b|lagerhalle|logistik|logistic|warehouse|entrepôt|\busine\b|fabriek|magazijn|stabilimento|capannone|werkhof|bauhof|\bdepot\b|\bgarage\b|brauerei|brewery|weingut|winery|kelterei|molkerei|sägerei|schreinerei|zimmerei|bäckerei")
rule(T, "Forschung & Labor", r"\blabor|laborator|forschung|\bresearch|recherche|onderzoek|\bricerca|investigación|\binstitut|wissenschaft")
rule(T, "Hotel & Gastronomie", r"\bhotel|gasthaus|gasthof|restaurant|\bcafé\b|\bcafe\b|\bbar\b|\bpension\b|hostel|herberge|berghütte|\bhütte\b|\bcabane|\brefuge\b|\bgîte|guesthouse|guest house|\blodge\b|brasserie|gastronomie|catering|bistro|kantine|\bmensa|cafeteria|beherbergung|bed and breakfast|\bspa\b|\bwellness")
rule(T, "Gesundheit & Pflege", r"spital|krankenhaus|hospital|klinik|clinic|pflegeheim|altersheim|alterszentrum|pflegezentrum|care home|nursing home|maison de retraite|ehpad|ziekenhuis|woonzorg|\bzorg|ospedale|\brsa\b|arztpraxis|\bpraxis\b|therapie|gesundheit|\bhealth|\bsanté\b|\bsalud\b|medical|medizin|rehabilitation|hospiz|\bpflege")
rule(T, "Sport & Freizeit", r"sporthalle|turnhalle|\bsport|schwimmbad|badeanstalt|hallenbad|freibad|\bpiscine|swimming|stadion|stadium|fussball|\btennis|eishalle|ice rink|fitness|spielplatz|playground|freizeit|leisure|vereinshaus|clubhaus|\bbad\b|\bsauna|\bthermal|kletterhalle|bouldering|reithalle|sportanlage")
rule(T, "Handel", r"\bladen\b|ladenlokal|\bshop\b|\bstore\b|retail|verkauf|supermarkt|supermarket|einkaufs|shopping|commercial|\bwinkel|negozio|tienda|markthalle|market hall|\bmarché\b|\bboutique|showroom|geschäftsräume", strict=True)
rule(T, "Infrastruktur", r"bahnhof|\bstation\b|haltestelle|\bbrücke|\bbridge|\bsteg\b|passerelle|\bpont\b|\bbrug\b|\bponte\b|\bpuente\b|parkhaus|parking|tunnel|infrastruktur|infrastructure|verkehr|mobilit|bushof|busdepot|feuerwehr|fire station|caserne|brandweer|vigili del fuoco|bomberos|\bzoll|customs|\bhafen|\bport\b|flughafen|airport|kraftwerk|power plant|wasserkraft|\benergie|\benergy|wasserwerk|kläranlage|trafostation|umspannwerk|entsorgung|recyclinghof|\bsilo\b|aussichtsturm|lookout", strict=True)
rule(T, "Städtebau & Freiraum", r"städtebau|stadtplanung|masterplan|stadtentwicklung|arealentwicklung|urban design|urban planning|urbanism|stedenbouw|urbanistic|freiraum|landschaftsarchitektur|landscape architecture|landschaftsgestaltung|platzgestaltung|\bpark\b|testplanung|quartierentwicklung|quartierplan|gestaltungsplan|richtplan|rahmenplan|stadtquartier|siedlungsentwicklung|ortsplanung|dorfentwicklung|\bplaza\b|\bplatz\b|promenade|stadtraum|city planning", strict=True)
rule(T, "Pavillon & Installation", r"pavillon|pavilion|installation|ausstellungsarchitektur|szenograf|scenograph|temporär|temporary|provisorium|interim|bühnenbild|stage design|set design", strict=True)
rule(T, "Hochhaus", r"hochhaus|\btower\b|high-?rise|\btour\b|\btoren\b|\btorre\b|wolkenkratzer|skyscraper", strict=True)

rule(E, "Neubau", r"neubau|new build|new building|new construction|nieuwbouw|nouvelle construction|construction neuve|neubauten|newly built|nuovo edificio|nueva construcción|obra nueva|neubauprojekt")
rule(E, "Ersatzneubau", r"ersatzneubau|replacement building|replacement of|vervangende nieuwbouw|vervangingsbouw|remplacement|sostituzione edilizia|abbruch und neubau|abriss und neubau|demolition and (new|reconstruction)")
rule(E, "Umbau", r"umbau|\bconversion\b|transformation|verbouwing|transformación|riconversione|\bumgebaut|umgestaltung|reconversion")
rule(E, "Sanierung", r"sanierung|renovation|renovierung|refurbish|retrofit|renovatie|restauro|rehabilitación|instandsetzung|modernisierung|revitalis|restoration|restaurierung|erneuerung|energetische|\brénovat")
rule(E, "Erweiterung", r"erweiterung|\bextension\b|\banbau\b|\bausbau\b|uitbreiding|ampliamento|ampliación|agrandissement|ergänzungsbau|\bannex|\bergänzung|erweiterungsbau|\badditions?\b")
rule(E, "Aufstockung", r"aufstockung|aufstocken|rooftop|roof extension|vertical extension|surélévation|dakopbouw|\bopbouw|sopraelevazione|sobreelevación|dachaufbau|dachausbau|dachaufstockung|auf dem dach|aufgestockt|additional storeys|additional floors|extra verdieping|vertical densification|\bsurélev")
rule(E, "Umnutzung", r"umnutzung|nutzungsänderung|adaptive reuse|change of use|herbestemming|cambio de uso|umwidmung|converted (into|to)|umgenutzt|transformed into|umgebaut zu|umgebaut in")
rule(E, "Nachverdichtung", r"nachverdichtung|verdichtung|densif|verdichting|densificazione|densificación|\binfill\b|lückenschluss|baulücke|innenentwicklung|inner development|nachverdichten|verdichten")
rule(E, "Denkmalpflege", r"denkmal|\bheritage|listed building|monument|patrimoine|erfgoed|patrimonio|schützenswert|inventar|unter schutz|historic building|historisches gebäude|unesco")

rule(K, "Holzbau", r"holzbau|holzkonstruktion|holzbauweise|holzmassivbau|massivholz|brettsperrholz|brettschichtholz|cross[- ]laminated|\bclt\b|glulam|timber (frame|construction|structure|building)|wood(en)? (construction|structure|frame|building)|timber-?frame|ossature bois|construction en bois|structure bois|houtbouw|houtskelet|costruzione in legno|struttura in legno|construcción en madera|holzrahmen|holzständer|holztafel|holzmodul|holzelement|bois massif|massief hout|holzskelett|holzhaus|holzgebäude|holzturm")
rule(K, "Holzhybrid", r"holz-?beton|holzhybrid|hybridbau|timber-?concrete|timber hybrid|hybrid (construction|structure|timber)|bois-?béton|holz-?stahl|timber-steel|holz-lehm|verbunddecke|\bhbv\b")
rule(K, "Brettsperrholz", r"brettsperrholz|\bbsp\b|cross[- ]laminated|\bclt\b|massivholzplatten|massivholzwände|massivholz")
rule(K, "Holzrahmenbau", r"holzrahmenbau|holzrahmen|holztafelbau|holzständerbau|timber frame|ossature bois|houtskeletbouw|platform frame|holzständer")
rule(K, "Massivbau (Beton)", r"massivbau|stahlbeton|reinforced concrete|béton armé|gewapend beton|cemento armato|hormigón armado|ortbeton|in-?situ concrete|cast-in-place|betonbau|concrete (structure|construction|frame)|betonkonstruktion|betonskelett|betonbauweise|massivbauweise|recyclingbeton|rc-beton|leichtbeton")
rule(K, "Skelettbau", r"skelettbau|skelettkonstruktion|skeleton (frame|structure|construction)|frame structure|poteaux|skeletbouw|struttura a telaio|pilzdecke|flachdecke")
rule(K, "Mauerwerk", r"mauerwerk|backstein|\bziegel|\bbrick|masonry|maçonnerie|\bbrique|metselwerk|baksteen|muratura|mattoni|ladrillo|einsteinmauerwerk|monolithisch|monolithic|zweischalig|kalksandstein|klinker|bimsstein|poroton|porenbeton|thermoplan|dämmstein|einschalig")
rule(K, "Stahlbau", r"stahlbau|stahlkonstruktion|steel (structure|frame|construction)|charpente métallique|staalbouw|staalconstructie|struttura in acciaio|estructura metálica|stahlskelett|stahltragwerk|stahlfachwerk")
rule(K, "Lehmbau", r"lehmbau|stampflehm|rammed earth|\bpisé\b|terre crue|earth (building|construction)|lehmziegel|lehmstein|\bleem|\badobe\b|compressed earth|lehmputz|\blehm\b|construction en terre")
rule(K, "Vorfertigung & Modular", r"vorfertig|fertigteil|prefab|prefabricat|préfabriqu|voorgefabriceerd|prefabbricat|modulbau|\bmodular|systembau|serielle|serial construction|elementbau|vorgefertigt|raummodul|\bmodule\b")
rule(K, "Wiederverwendung", r"wiederverwendung|wiederverwendet|(?<!adaptive )(?<!adaptive-)\bre-?use|recycl|kreislauf|circular|upcycl|second-?hand|bauteilbörse|urban mining|réemploi|hergebruik|riuso|reutilización|bauteile aus|gebrauchte bauteile|salvaged|reclaimed")

rule(M, "Holz", r"holzfassade|holzverkleidung|holzschalung|timber cladding|wood cladding|bardage bois|houten gevel|holzlamell|\blärche|\blarch\b|tannenholz|fichtenholz|douglasie|eichenholz|\boak\b|\beiche\b|sichtholz|\bkastanie|schindeln|\bshingle|verbretterung|brettfassade|lattung")
rule(M, "Sichtbeton", r"sichtbeton|exposed concrete|béton apparent|zichtbeton|calcestruzzo a vista|béton brut|hormigón visto|fair-?faced concrete")
rule(M, "Ziegel", r"backsteinfassade|ziegelfassade|klinker|brick facade|façade en brique|baksteen gevel|sichtbackstein|sichtmauerwerk|clinker")
rule(M, "Naturstein", r"naturstein|natural stone|pierre naturelle|natuursteen|pietra naturale|piedra natural|steinfassade|kalkstein|sandstein|granit|marmor|marble|limestone|sandstone|\btravertin|\bgneis|tuffstein|\bschiefer|\bslate\b|steinbau|trockenmauer|dry stone")
rule(M, "Putz", r"putzfassade|verputzt|\bputz\b|plaster|\brender\b|crépi|stucwerk|intonaco|enlucido|kalkputz|\bstucco|mineralischer putz|sgraffito|kratzputz")
rule(M, "Metall", r"metallfassade|kupfer|copper|\bzink\b|\bzinc\b|aluminium|corten|cortenstahl|wellblech|stahlblech|\btôle\b|\bmetal\b|metall|edelstahl|stainless steel|messing|\bbrass\b")
rule(M, "Glas", r"glasfassade|ganzglas|glass facade|curtain wall|vorhangfassade|façade vitrée|glazen gevel|vetrata|glasbaustein|glass brick|glass block|polycarbonat|stegplatten|doppelfassade|double facade|glashaus|greenhouse|gewächshaus")
rule(M, "Faserzement", r"faserzement|eternit|fibre cement|fibrociment|vezelcement|fiber cement")
rule(M, "Lehm", r"lehm|stampflehm|rammed earth|\bpisé\b|terre crue|\bleem|\badobe\b|earth plaster")

TOP_N = 3


def tags_for(core, broad):
    core, broad = fold(core), fold(broad)
    need = 1 if len(broad) < 700 else 2     # kurze Seiten: ein Treffer genügt
    out = {}
    for group in (T, E, K, M):
        scored = []
        for g, tag, strict, rx in RULES:
            if g != group:
                continue
            c = len(rx.findall(core))
            if strict:
                if c:
                    scored.append((c * 3, tag))
            else:
                b = len(rx.findall(broad))
                if c or b >= need:
                    scored.append((c * 3 + b, tag))
        scored.sort(key=lambda x: -x[0])
        out[group] = [t for _, t in scored[:TOP_N]]
    if "Ersatzneubau" in out[E] and "Neubau" in out[E]:
        out[E].remove("Neubau")
    # Brettsperrholz/Holzrahmenbau nur zusätzlich zu Holzbau sinnvoll
    ks = out[K]
    if ("Brettsperrholz" in ks or "Holzrahmenbau" in ks or "Holzhybrid" in ks) and "Holzbau" not in ks:
        ks.insert(0, "Holzbau")
    out[K] = ks[:4]
    return out


# ═════════════════════════ Bauträger, Status ═════════════════════════

TRAEGER = [
    ("Genossenschaft", r"genossenschaft|coopérative|cooperative|coöperatie|cooperativa|baugenossenschaft"),
    ("Stiftung", r"stiftung|fondation|foundation|stichting|fondazione|fundación"),
    ("Hochschule", r"universit|hochschule|\beth\b|epfl|hogeschool|school of|fachhochschule"),
    ("Kirche", r"kirche|kirchgemeinde|pfarrei|paroisse|parish|diözese|diocese|bistum|kloster|église|\bkerk\b|chiesa|parrocchia"),
    ("Öffentliche Hand", r"\bstadt\b|\bstadt |gemeinde|kanton|\bbund\b|bundes|kommune|landkreis|landratsamt|ministerium|bezirk|hochbauamt|regierung|ville de|\bcommune|canton|\bétat\b|département|province|gemeente|\bstad\b|provincie|vlaams|waals|\bregion\b|city of|council|municipality|borough|government|comune|ayuntamiento|generalitat|\bamt\b|stadtwerke|stadt "),
    ("Privat", r"\bprivat|\bprivate\b|particulier|\bprivé|\bfamilie\b|\bfamily\b|\bherr |\bfrau |ehepaar|privatperson"),
    ("Unternehmen & Investoren", r"\bag\b|gmbh|\bltd\b|\bsa\b|sàrl|\bbv\b|\bnv\b|\bspa\b|& co|immobilien|versicherung|\bbank\b|real estate|investor|developer|promotion|vastgoed|pensionskasse|holding|\bgroup\b|gruppe|partners|\bkg\b|\bplc\b|\binc\b"),
]
TRAEGER = [(n, re.compile(fold(p), re.I)) for n, p in TRAEGER]


def traeger_art(client, core):
    c = fold(client)
    if c:
        for name, rx in TRAEGER:
            if rx.search(c):
                return name
        return None
    if re.search(r"genossenschaft|cooperative|coopérative", fold(core)):
        return "Genossenschaft"
    return None


def status_aus(f, titel):
    s = fold(f.get("status", "") + " " + titel)
    if re.search(r"im bau\b|under construction|en construction|in uitvoering|in costruzione|en obra|bauphase|baustelle", s):
        return "Im Bau"
    if re.search(r"wettbewerb|competition|concours|prijsvraag|concorso|concurso|studienauftrag|testplanung|mehrfachbeauftragung", fold(titel + " " + f.get("status", ""))):
        return "Wettbewerb"
    if "wettbewerb" in f and "jahr" not in f:
        return "Wettbewerb"
    if re.search(r"\bstudie\b|\bstudy\b|étude|machbarkeit|feasibility", s):
        return "Studie"
    if re.search(r"realisiert|fertiggestellt|completed|\bbuilt\b|réalisé|gebouwd|realizzato|terminado|abgeschlossen", fold(f.get("status", ""))):
        return "Realisiert"
    return None


# ═════════════════════════ Zusammenbauen ═════════════════════════

def derive(rec, fix=None):
    """Rohdaten → Eintrag für die Website."""
    f, roh = rec["fakten"], rec["roh"]
    core, broad = roh["k"], roh["b"]
    titel = rec["titel"]
    tags = tags_for(core, broad)
    if not tags[T] and re.match(r"(haus|house|maison|casa|huis|villa)\b", fold(titel)):
        tags[T] = ["Einfamilienhaus"]
    # Jahr
    jahr = None
    for key in ("jahr", "wettbewerb", "planung"):
        ys = [y for y in years(f.get(key, "")) if y <= THIS_YEAR + 4]
        if ys:
            jahr = max(ys)
            break
    # Ort / Land
    ort, land = parse_ort(f.get("ort", ""), f.get("land", "")) if (f.get("ort") or f.get("land")) else (None, None)
    if not ort:
        o2, l2 = ort_aus_text(titel + " " + rec.get("text", ""))
        ort, land = o2, land or l2
    bauherr = (f.get("bauherr") or "").strip(" ,;.")[:120] or None
    art = traeger_art(bauherr or "", core)
    status = status_aus(f, titel)
    out = {
        "id": re.sub(r"\W", "", rec["_id"])[:12], "buero": rec["buero"], "titel": titel, "url": rec["url"],
        "bild": rec.get("bild"), "bilder": rec.get("bilder", []), "text": rec.get("text", ""),
        "jahr": jahr, "ort": ort, "land": land, "bauherr": bauherr, "flaeche": (f.get("flaeche") or "")[:60] or None,
        "status": status, "tags": tags,
    }
    # Korrekturen von Hand (korrekturen.txt)
    if fix:
        for k in (T, E, K, M):
            if k in fix:
                out["tags"][k] = fix[k]
        for k in ("titel", "ort", "land", "bauherr", "status", "flaeche"):
            if k in fix:
                out[k] = fix[k][0] if isinstance(fix[k], list) else fix[k]
        if "jahr" in fix:
            ys = years(fix["jahr"][0] if isinstance(fix["jahr"], list) else fix["jahr"])
            out["jahr"] = ys[0] if ys else None
        if "traeger" in fix:
            art = fix["traeger"][0]
        if "land" in fix or "ort" in fix:
            pass
    out["tags"]["traeger"] = [art] if art else []
    out["tags"]["status"] = [out["status"]] if out["status"] else []
    out["tags"]["land"] = [out["land"]] if out["land"] else []
    out["tags"]["ort"] = [out["ort"]] if out["ort"] else []
    out["tags"]["jahrzehnt"] = [f"{out['jahr'] // 10 * 10}er"] if out["jahr"] else []
    return out


def load_fixes():
    """korrekturen.txt: 'Adresse | feld = wert, wert ; feld = wert' (# = Kommentar)."""
    fixes = {}
    if not os.path.exists(FIXES):
        return fixes
    with open(FIXES, encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#") or "|" not in line:
                continue
            url, rest = [x.strip() for x in line.split("|", 1)]
            d = {}
            for part in rest.split(";"):
                if "=" not in part:
                    continue
                k, v = [x.strip() for x in part.split("=", 1)]
                k = fold(k).replace("bauträger", "traeger")
                k = {"typ": T, "bauaufgabe": E, "konstruktionsart": K, "baeuherr": "bauherr", "bauherrschaft": "bauherr",
                     "bautraeger": "traeger", "fläche": "flaeche", "ausschliessen": "ausschliessen"}.get(k, k)
                d[k] = [x.strip() for x in v.split(",") if x.strip()] if k in (T, E, K, M, "traeger") else v
            fixes[build.norm_url(url)] = d
    return fixes


# ═════════════════════════ Zustand ═════════════════════════

def load_state():
    try:
        with open(STATE, encoding="utf-8") as f:
            s = json.load(f)
    except FileNotFoundError:
        s = {}
    for k in ("projekte", "verworfen", "versuche", "buero"):
        s.setdefault(k, {})
    return s


def save_state(state):
    def block(name, d):
        lines = ",\n".join(f"{json.dumps(k, ensure_ascii=False)}: {json.dumps(v, ensure_ascii=False, sort_keys=True)}"
                           for k, v in sorted(d.items()))
        return f'"{name}": {{\n{lines}\n}}'
    os.makedirs(os.path.dirname(STATE), exist_ok=True)
    with open(STATE, "w", encoding="utf-8") as f:
        f.write("{\n" + ",\n".join(block(n, state[n]) for n in ("buero", "verworfen", "versuche", "projekte")) + "\n}\n")


def age_hours(iso):
    return (datetime.now(timezone.utc) - datetime.fromisoformat(iso)).total_seconds() / 3600


# ═════════════════════════ Ein Büro verarbeiten ═════════════════════════

def bearbeite(src, state, pro_buero, deadline):
    b = state["buero"].setdefault(src["id"], {})
    if not b.get("entdeckt") or age_hours(b["entdeckt"]) > REDISCOVER_HOURS:
        urls, errs = discover(src)
        known = set(state["projekte"]) | set(state["verworfen"])
        queue = list(b.get("queue", []))
        inq = set(queue)
        for u in urls:
            if u not in known and u not in inq:
                queue.append(u)
        b.update(queue=queue, entdeckt=now_iso(), gefunden=len(urls), fehler=errs)
    laden, neu, fehler = 0, 0, list(b.get("fehler", []))
    while b["queue"] and laden < pro_buero and time.time() < deadline:
        u = b["queue"].pop(0)
        if not erlaubt(u):
            state["verworfen"][u] = "robots.txt"
            continue
        laden += 1
        try:
            text, _, final = polite_fetch(u)
        except HTTPError as e:
            if e.code in (404, 410):
                state["verworfen"][u] = f"HTTP {e.code}"
                continue
            n = state["versuche"].get(u, 0) + 1
            state["versuche"][u] = n
            (state["verworfen"].__setitem__(u, f"HTTP {e.code}") if n >= 3 else b["queue"].append(u))
            continue
        except Exception as e:
            n = state["versuche"].get(u, 0) + 1
            state["versuche"][u] = n
            (state["verworfen"].__setitem__(u, type(e).__name__) if n >= 3 else b["queue"].append(u))
            continue
        try:
            rec = extract(src, u, final, text)
        except Exception as e:
            rec = None
            fehler.append(f"Lesefehler {type(e).__name__}")
        if rec is None:
            state["verworfen"][u] = "keine Projektseite"
        else:
            state["projekte"][u] = rec
            neu += 1
    b["fehler"] = fehler[:6]
    return laden, neu


# ═════════════════════════ Ausgabe ═════════════════════════

FACETTEN = [
    {"key": "typologie", "label": "Typologie"}, {"key": "eingriff", "label": "Bauaufgabe"},
    {"key": "konstruktion", "label": "Konstruktion"}, {"key": "material", "label": "Material"},
    {"key": "traeger", "label": "Bauträger"}, {"key": "land", "label": "Land"}, {"key": "ort", "label": "Ort"},
    {"key": "jahrzehnt", "label": "Jahrzehnt"}, {"key": "status", "label": "Status"}, {"key": "buero", "label": "Büro"},
]


def schreibe(sources, state):
    fixes = load_fixes()
    names = {s["id"]: s["name"] for s in sources}
    # Wiederkehrende Texte/Bilder innerhalb eines Büros sind Seitenkopf, kein Projektinhalt
    descs, imgs, titles = Counter(), Counter(), Counter()
    for r in state["projekte"].values():
        descs[(r["buero"], r.get("text"))] += 1
        imgs[(r["buero"], r.get("bild"))] += 1
        titles[(r["buero"], r["titel"])] += 1
    projekte, stats = [], {}
    for url, r in state["projekte"].items():
        if r["buero"] not in names:
            continue
        fx = fixes.get(build.norm_url(url), {})
        if fx.get("ausschliessen", "").lower() in ("ja", "yes", "1", "x"):
            continue
        if titles[(r["buero"], r["titel"])] >= 4:
            continue
        r = dict(r)
        r["_id"] = __import__("hashlib").sha1(url.encode()).hexdigest()
        if r.get("text") and descs[(r["buero"], r["text"])] >= 4:
            r["text"] = ""
        if r.get("bild") and imgs[(r["buero"], r["bild"])] >= 4:
            r["bild"] = (r.get("bilder") or [None])[0]
            r["bilder"] = (r.get("bilder") or [])[1:]
        projekte.append(derive(r, fx))
    projekte.sort(key=lambda p: (-(p["jahr"] or 0), p["titel"].lower()))
    for s in sources:
        mine = [p for p in projekte if p["buero"] == s["id"]]
        b = state["buero"].get(s["id"], {})
        n = len(mine) or 1
        stats[s["id"]] = {
            "gefunden": b.get("gefunden", 0), "geladen": len(mine), "offen": len(b.get("queue", [])),
            "bild": round(100 * sum(1 for p in mine if p["bild"]) / n),
            "jahr": round(100 * sum(1 for p in mine if p["jahr"]) / n),
            "ort": round(100 * sum(1 for p in mine if p["ort"]) / n),
            "bauherr": round(100 * sum(1 for p in mine if p["bauherr"]) / n),
            "typologie": round(100 * sum(1 for p in mine if p["tags"]["typologie"]) / n),
            "fehler": b.get("fehler", []),
        }
    out = {"updated": now_iso(), "facetten": FACETTEN, "projekte": projekte, "stats": stats}
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, "w", encoding="utf-8") as f:
        json.dump(out, f, ensure_ascii=False, separators=(",", ":"))
    lines = [f"Kartei-Bericht {out['updated']}", f"{len(projekte)} Projekte in {sum(1 for s in stats.values() if s['geladen'])} Büros", "",
             f"{'Büro':<34}{'gefunden':>9}{'geladen':>8}{'offen':>6}{'Bild':>6}{'Jahr':>6}{'Ort':>6}{'Bauh.':>6}{'Typ.':>6}  Fehler"]
    for s in sources:
        st = stats[s["id"]]
        lines.append(f"{s['name'][:33]:<34}{st['gefunden']:>9}{st['geladen']:>8}{st['offen']:>6}{st['bild']:>5}%{st['jahr']:>5}%"
                     f"{st['ort']:>5}%{st['bauherr']:>5}%{st['typologie']:>5}%  {', '.join(st['fehler'])[:60]}")
    with open(REPORT, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    return len(projekte)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pro-buero", type=int, default=120, help="neue Projektseiten pro Büro und Durchlauf")
    ap.add_argument("--zeitlimit", type=int, default=40, help="Minuten, danach wird nichts Neues mehr geladen")
    ap.add_argument("--neu-taggen", action="store_true", help="nur Tags neu berechnen")
    ap.add_argument("--nur", nargs="*", default=[], help="nur diese Büros (Kurzname wie in data/state.json)")
    args = ap.parse_args()

    sources = [s for s in build.load_sources() if s["website"] and (s.get("kartei") or "").lower() not in ("nein", "no", "0", "aus")]
    state = load_state()
    if not args.neu_taggen:
        deadline = time.time() + args.zeitlimit * 60

        def job(src):
            if args.nur and src["id"] not in args.nur:
                return
            t = time.time()
            try:
                laden, neu = bearbeite(src, state, args.pro_buero, deadline)
            except Exception as e:
                state["buero"].setdefault(src["id"], {})["fehler"] = [f"{type(e).__name__}: {e}"[:120]]
                laden = neu = 0
            b = state["buero"][src["id"]]
            log(f"{src['name']:<32} gefunden {b.get('gefunden', 0):>4}  geladen {laden:>3}  neu {neu:>3}  "
                f"offen {len(b.get('queue', [])):>4}  {time.time() - t:5.1f}s" + (f"  ⚠ {', '.join(b['fehler'])[:80]}" if b.get("fehler") else ""))

        with ThreadPoolExecutor(max_workers=10) as ex:
            list(ex.map(job, sources))
        save_state(state)
    n = schreibe(sources, state)
    log(f"\nFertig: {n} Projekte in der Kartei.")


if __name__ == "__main__":
    main()
