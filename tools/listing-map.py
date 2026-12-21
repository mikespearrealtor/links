"""Draw the neighbourhood map for each listing page.

Every listing page has a full-bleed street map of the blocks around the
house: the roads, parks and water, the restaurants, coffee, bars, grocery,
schools, parks and hospital closest to it, and the house itself. Nothing on
it is picked by hand, so a new listing gets its map the day it appears.

  * Data comes from OpenStreetMap through the Overpass API, fetched once per
    listing. The finished map is committed to listing-maps/<slug>.html and a
    listing that already has one makes no network call at all, so a normal
    day costs nothing.
  * Places are chosen by rule: per category, the nearest named places inside
    the frame, one of each chain, up to a fixed count. A label that cannot be
    placed without covering another is dropped rather than drawn on top.
  * Landmark names (tools/landmarks.json) sit on the landmark itself, and the
    tags of everyday places make way for them: see arrange().
  * Every place links to Google Maps by its OpenStreetMap street address
    (so a chain opens that exact store), or failing that by its name and the
    street it sits on, searched around its own coordinates.
  * Street names, neighbourhood names, water names and freeway shields are
    placed automatically along the straightest stretch of each road.

Two drawings per listing: a wide one for computers, rendered far wider than
any window so the page can crop it to the screen (preserveAspectRatio slice),
and a tighter, taller one for phones. Text is measured from width tables of
the site's own fonts (tools/font-widths.json), so this stays stdlib only.

The computer map carries two views of its places, switched by the page: the
highlights above, and every restaurant, cafe and bar (labelled where they
fit, bare dots where not). Past a full-colour oval round the house it fades
to gray, since nothing there gets places; the page lays a scale bar and the
view switch over its bottom-left corner, which the places keep clear of.

Usage:
    python tools/listing-map.py              # maps for listings that lack one
    python tools/listing-map.py --rebuild    # redraw every map (refetches)
    python tools/listing-map.py --only 1265-du-barry-lane
"""

import argparse
import gzip
import hashlib
import json
import math
import os
import pathlib
import re
import sys
import time
import urllib.parse
import urllib.request

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT_DIR = ROOT / "listing-maps"
# Building outlines traced from satellite imagery (Microsoft Global ML
# Building Footprints), as [[lat, lon], ...] rings. Off (empty) unless set:
# drawn faintly under the streets, and used for a school or store that
# OpenStreetMap has only as a point.
FOOTPRINTS: list = []
# The Houston tile of that dataset (quadkey 023131022, 138 MB). Kept outside
# the repo; with it missing the maps simply go without buildings.
FOOTPRINT_DIR = pathlib.Path(os.environ.get("FOOTPRINT_DIR") or pathlib.Path.home() / "Documents" / "Claude Misc" / "ms-building-footprints")
FOOTPRINT_INDEX = "https://minedbuildings.z5.web.core.windows.net/global-buildings/dataset-links.csv"
# How the building layer is drawn: "all" (across the map), "near" (only
# around the house, fading out), "wide" (computer map only) or "none"
# (outlines for schools and stores only).
FOOTPRINT_LAYER = "wide"
FOOTPRINT_NEAR_M = (650, 1000)  # solid out to the first distance, gone by the second
WIDTHS = json.loads((ROOT / "tools" / "font-widths.json").read_text(encoding="utf-8"))

OVERPASS = [
    "https://overpass-api.de/api/interpreter",
    "https://overpass.private.coffee/api/interpreter",
    "https://overpass.kumi.systems/api/interpreter",
]

# Frames, as half-spans in degrees around the house. The core is what must
# stay on screen on a computer; the wide drawing runs on east and west of it
# at the same scale so wide windows get more streets instead of margins.
CORE_LON, CORE_LAT, CORE_W = 0.02475, 0.0122, 1600
WIDE_LON = 0.0755
TALL_LON, TALL_LAT, TALL_W = 0.0093, 0.0094, 460
FETCH_LAT = CORE_LAT + 0.0015

CATS = {
    "eat": "#B5432E", "coffee": "#8B5A2B", "drink": "#6C3E7C", "shop": "#1D6F6A", "grocery": "#1D6F6A",
    "school": "#2A5B9D", "park": "#3D7C39", "health": "#A8325E",
}
# how many of each category the computer map and the phone map show (for
# landmarks, only those drawn as a dot: too small to be named on the spot)
CAPS_WIDE = {"landmark": 7, "eat": 8, "coffee": 6, "drink": 4, "grocery": 6, "shop": 1, "school": 6, "park": 4, "health": 1}
CAPS_TALL = {"landmark": 3, "eat": 2, "coffee": 2, "drink": 1, "grocery": 3, "shop": 0, "school": 3, "park": 2, "health": 0}
# Buyers ask about the grocery store and the schools first, so these are
# placed right after the landmarks, grocery stores before anything else (never
# the ones squeezed out), and drawn a little heavier than the restaurants and
# bars.
KEY_CATS = {"grocery", "school"}
# The computer map's second view, picked with a switch in its corner: every
# restaurant, cafe and bar in the core (fast food included), nothing else.
# As many as fit get a label, nearest and independent first; the rest are
# bare dots, so the count on the switch is what the map shows.
FOOD_CATS = ("eat", "coffee", "drink")
CAPS_FOOD = {"eat": 999, "coffee": 999, "drink": 999}
# Past the core the computer map is scenery for wide windows, never given
# places. An oval around the house (wider than the core, so every place is
# inside it) stays in full colour; past it the colour drains out and a light
# gray comes in, and the building outlines fill the same oval. Map units.
EDGE_RX, EDGE_RY, EDGE_SOFT = 1000, 950, 60
EDGE_TINT, EDGE_TINT_OP = "#9a9a9a", 0.28
# The page lays the view switch and the scale bar over the map's bottom-left
# corner; places keep out of this much of the core's corner (map units).
# That clears both at full size; on a window under about 1270 px the map is
# drawn smaller, and the page hides the scale bar if something is under it.
CORNER_W, CORNER_H = 540, 126
# Grocery stores people know by name come ahead of a closer corner store
# that OpenStreetMap happens to tag as a supermarket.
GROCERY_CHAINS = re.compile(r"h-?e-?b|whole foods|kroger|aldi|trader joe|randalls|sprouts|central market|fiesta|"
                            r"costco|sam's club|phoenicia|rice epicurean|food town|sellers bros|el rancho|joe v|"
                            r"99 ranch|h mart|hong kong food|walmart|target|natural grocers|tom thumb|el super|la michoacana", re.I)
# The big stores people buy groceries at that OpenStreetMap files as
# department or wholesale stores. Not what sits inside one ("Walmart
# Pharmacy", "Target Optical"), so the whole name has to match.
BIG_BOX = r"(costco( wholesale)?|sam'?s club|(super ?)?target( greatland)?|walmart( (supercenter|supercentre|neighborhood market))?)"
BIG_BOX_SHOPS = ("department_store", "wholesale", "general", "variety_store")

# The can't-miss places (tools/landmarks.json, kept by tools/landmarks.py):
# whichever fall inside the frame are drawn before anything else, so a house
# by Hermann Park says so at first glance. Each is drawn as its real outline
# with its name in italics on it ("short" where the full one is long); boxed
# tags are for everyday places. "tier" is its level, and sets its size: 1 for
# places that cover many acres (campuses, airports, the biggest parks), 2 for
# the most famous single buildings, 3 for the rest. Levels 1 and 2 can have a
# drawing over the name ("icon", a file in map-icons/), the second level's
# about half as wide; which of them get it on a map is settled in draw().
_MARKS = json.loads((ROOT / "tools" / "landmarks.json").read_text(encoding="utf-8"))
LANDMARKS = [m for m in _MARKS if m.get("kind") != "trail"]

# Hand fixes for what OpenStreetMap has wrong: places that closed or moved
# ("now": null leaves them off) and ones with a new name. A fix only holds
# while OpenStreetMap still has the old name ("was"), so a new restaurant
# mapped on the same spot shows up by itself.
PLACE_FIXES = {(m["osm"], m["was"]): m["now"] for m in json.loads((ROOT / "tools" / "place-fixes.json").read_text(encoding="utf-8"))}


def fix_places(pois):
    out = []
    for e in pois:
        was = e.get("tags", {}).get("name")
        now = PLACE_FIXES.get((f'{e.get("type")}/{e.get("id")}', was), was)
        if was and not now:
            continue
        out.append(e if now == was else {**e, "tags": {**e["tags"], "name": now}})
    return out

# What a map was drawn by: this script and the data files it draws from. Each
# map carries it, and a map drawn by anything else is redrawn on the next run,
# so a change here reaches every listing, not only new ones. Line endings are
# evened out so a Windows checkout reads the same as the Actions runner.
DRAWN_BY = hashlib.sha1(b"".join(
    f.read_bytes().replace(b"\r\n", b"\n")
    for f in (pathlib.Path(__file__), ROOT / "tools" / "landmarks.json", ROOT / "tools" / "place-fixes.json",
              ROOT / "tools" / "font-widths.json",
              *sorted((ROOT / "map-icons").glob("*.svg")))
)).hexdigest()[:12]


def stamp_of(lat: float, lon: float) -> str:
    """The first line of a saved map: what drew it and the point it is centred
    on (to about a metre), so a home whose location is corrected is redrawn."""
    return f"<!-- listing-map {DRAWN_BY} {lat:.5f},{lon:.5f} -->"


# Trails and greenways: being a walk from one is a big draw in Houston, but a
# greenway is dozens of OpenStreetMap paths (often one per bank), so they are
# found by the phrases their names contain, then joined and drawn as one line.
TRAILS = [m for m in _MARKS if m.get("kind") == "trail"]
TRAIL_GREEN = "#3D7C39"
TRAIL_MIN_M = 300      # shorter pieces are a footbridge or a stub, not the trail
TRAIL_BANKS_M = 70     # a path this close to one already drawn is the other bank
LM_KIND = {  # kind: (dot and name colour, outline fill, outline edge)
    "park": ("#3D7C39", "#DCE8D5", "#A9C3A0"), "campus": ("#2A5B9D", "#DFE6F1", "#AEBFD9"),
    "health": ("#A8325E", "#F2E0E7", "#D7AEBE"), "sight": ("#2B2B2B", "#E2D9C6", "#A99A7C"),
}
# which everyday kinds a landmark of each kind stands in for, when the same
# place also turns up among the restaurants, schools and parks
LM_SAME = {"park": {"park"}, "campus": {"school"}, "health": {"health"}, "sight": {"eat", "coffee", "drink", "grocery", "shop"}}

LIGHT_ROADS = {  # class: (fill width, edge width, fill, edge)
    "motorway": (10.0, 10.0, "#6a6a6a", "#6a6a6a"),
    "motorway_link": (3.4, 3.4, "#8E8E8E", "#8E8E8E"),
    "primary": (6.4, 8.2, "#fff", "#7A7A7A"),
    "secondary": (5.4, 7.0, "#fff", "#8A8A8A"),
    "frontage": (3.2, 4.6, "#fff", "#A6A6A6"),
    "tertiary": (4.2, 5.6, "#fff", "#959595"),
    "link": (2.2, 3.4, "#fff", "#B4B4B4"),
    "residential": (2.3, 3.5, "#fff", "#B4B4B4"),
}
ORDER = ["residential", "link", "frontage", "tertiary", "secondary", "primary", "motorway_link", "motorway"]

# Scoped under .lm so the map's short class names cannot meet the page's.
CSS = ".lm text{font-family:\"InterVar\",Arial,sans-serif;font-weight:300;fill:#1d1d1d}" \
      ".lm .st{fill:#4a4a4a;paint-order:stroke;stroke:#fff;stroke-width:3.4px;stroke-linejoin:round}" \
      ".lm .st.maj{fill:#000;font-weight:500}" \
      ".lm .pl{font-size:12.5px;fill:#1d1d1d}.lm .pl.key{font-weight:500}" \
      ".lm .lmn{font-family:\"Fraunces\",Georgia,serif;font-style:italic;font-weight:600;paint-order:stroke;stroke-width:3.5px;stroke-linejoin:round}" \
      ".lm .hint{font-family:\"Fraunces\",Georgia,serif;font-style:italic;font-weight:600;font-size:11.8px;fill:#111}" \
      ".lm .hl{fill:#fff;font-size:14.5px;font-weight:600}" \
      ".lm .hw{fill:#fff;font-size:10.5px;font-weight:600}" \
      ".lm .wt{font-family:\"Fraunces\",Georgia,serif;font-style:italic;font-weight:600;font-size:13px;fill:#111;paint-order:stroke;stroke:#fff;stroke-width:4px;stroke-linejoin:round}" \
      ".lm .nb{font-family:\"Fraunces\",Georgia,serif;font-style:italic;font-weight:500;font-size:25px;fill:#5a5a5a;paint-order:stroke;stroke:#fff;stroke-width:5px;stroke-linejoin:round}" \
      ".lm .sc{font-size:11px;fill:#1d1d1d;paint-order:stroke;stroke:#fff;stroke-width:4px;stroke-linejoin:round}" \
      ".lm a.lm-home{cursor:pointer}.lm a.lm-home rect,.lm a.lm-home circle{transition:fill .2s ease}" \
      ".lm a.lm-home:hover rect,.lm a.lm-home:focus-visible rect{fill:#444}" \
      ".lm a.lm-home:hover circle:last-of-type{fill:#444}.lm a.lm-home:focus{outline:none}" \
      ".lm:not(.food) .lm-v-food,.lm.food .lm-v-hl{display:none}"


def log(msg: str) -> None:
    print(msg, flush=True)


def text_w(s: str, size: float, font: str = "inter300") -> float:
    table = WIDTHS[font]
    return sum(table.get(c, 58) for c in s) * size / 100


def esc(s: str) -> str:
    return s.replace("&", "&amp;").replace("<", "&lt;").replace('"', "&quot;")


def slug_of(address: str) -> str:
    return re.sub(r"[^a-z0-9]+", "-", address.lower()).strip("-")


def geo_key(url: str) -> str | None:
    m = re.search(r"/homedetails/([^/]+)/", url or "")
    return m.group(1) if m else None


# ── Fetch ────────────────────────────────────────────────────────────────
def overpass(query: str) -> dict:
    body = urllib.parse.urlencode({"data": query}).encode()
    last = None
    for attempt in range(3):
        for url in OVERPASS:
            try:
                req = urllib.request.Request(url, data=body, headers={"User-Agent": "listing-map/1.0"})
                raw = urllib.request.urlopen(req, timeout=120).read()
                if not raw.lstrip().startswith(b"{"):
                    raise ValueError("not JSON: " + raw[:80].decode("latin1"))
                return json.loads(raw)
            except Exception as e:  # try the next mirror
                last = e
                log(f"  overpass {url.split('/')[2]}: {e}")
        time.sleep(10 * (attempt + 1))
    raise RuntimeError(f"Overpass unavailable: {last}")


def fetch_stores(lat: float, lon: float) -> list:
    """Grocery store buildings: stores mapped as their own outline, and the
    building under each store mapped as a single point."""
    big = f'["shop"~"^({"|".join(BIG_BOX_SHOPS)})$"]["name"~"^{BIG_BOX}$",i]'
    cb = f"({lat - CORE_LAT},{lon - CORE_LON},{lat + CORE_LAT},{lon + CORE_LON})"
    return overpass(
        f'[out:json][timeout:90];(way["shop"="supermarket"]{cb};relation["shop"="supermarket"]{cb};wr{big}{cb};)->.a;'
        f'(node["shop"="supermarket"]{cb};node{big}{cb};)->.n;way(around.n:25)["building"]->.b;(.a;.b;);out geom;')["elements"]


def trail_of(name: str):
    """The curated trail a path's name belongs to, or None."""
    n = name.lower()
    return next((t for t in TRAILS if any(v in n for v in t["names"])), None)


def fetch_trails(lat: float, lon: float) -> list:
    """Named paths that belong to one of the curated trails, in the wide frame."""
    s, n = lat - FETCH_LAT, lat + FETCH_LAT
    w, e = lon - WIDE_LON - 0.002, lon + WIDE_LON + 0.002
    pat = "|".join(re.escape(v) for t in TRAILS for v in t["names"])
    els = overpass(f'[out:json][timeout:90];way["highway"~"^(cycleway|footway|path|track|bridleway)$"]'
                   f'["name"~"({pat})",i]({s},{w},{n},{e});out tags geom;')["elements"]
    return [e for e in els if trail_of(e.get("tags", {}).get("name", ""))]


def fetch(lat: float, lon: float) -> tuple[list, list, list, list, list]:
    s, n = lat - FETCH_LAT, lat + FETCH_LAT
    w, e = lon - WIDE_LON - 0.002, lon + WIDE_LON + 0.002
    bb = f"({s},{w},{n},{e})"
    roads = overpass(
        f'[out:json][timeout:90];(way["highway"~"^(motorway|trunk|primary|secondary|tertiary|residential|unclassified|living_street|motorway_link|trunk_link|primary_link|secondary_link|tertiary_link)$"]{bb};'
        f'way["railway"="rail"]{bb};);out geom;')["elements"]
    land = overpass(
        f'[out:json][timeout:90];(way["leisure"~"^(park|golf_course|nature_reserve)$"]{bb};relation["leisure"~"^(park|golf_course)$"]{bb};'
        f'way["landuse"~"^(recreation_ground|cemetery|forest)$"]{bb};way["natural"~"^(water|wood)$"]{bb};relation["natural"="water"]{bb};'
        f'way["waterway"~"^(river|stream|canal)$"]{bb};);out geom;')["elements"]
    cb = f"({lat - CORE_LAT},{lon - CORE_LON},{lat + CORE_LAT},{lon + CORE_LON})"
    pois = overpass(
        f'[out:json][timeout:90];(nwr["amenity"~"^(restaurant|fast_food|food_court|cafe|bar|pub|biergarten|ice_cream|school|library|hospital)$"]["name"]{cb};'
        f'nwr["shop"~"^(supermarket|bakery|pastry|coffee|doityourself)$"]["name"]{cb};nwr["craft"="brewery"]["name"]{cb};'
        f'nwr["shop"~"^({"|".join(BIG_BOX_SHOPS)})$"]["name"~"^{BIG_BOX}$",i]{cb};'
        f'nwr["leisure"="park"]["name"]{cb};node["place"~"^(neighbourhood|quarter)$"]["name"]{cb};);out center tags;')["elements"]
    return roads, land, pois, fetch_stores(lat, lon), fetch_trails(lat, lon)


# ── Geometry helpers ─────────────────────────────────────────────────────
class Frame:
    def __init__(self, lat, lon, half_lon, half_lat, width):
        self.cos = math.cos(math.radians(lat))
        self.w_lon, self.n_lat = lon - half_lon, lat + half_lat
        self.k = width / (2 * half_lon * self.cos)
        self.cw = width
        self.ch = round(2 * half_lat * self.k)

    def xy(self, lat, lon):
        return ((lon - self.w_lon) * self.cos * self.k, (self.n_lat - lat) * self.k)

    def inside(self, x, y, pad=0):
        return -pad <= x <= self.cw + pad and -pad <= y <= self.ch + pad


def point_in(x, y, ring):
    inside = False
    for (x1, y1), (x2, y2) in zip(ring, ring[1:] + ring[:1]):
        if (y1 > y) != (y2 > y) and x < x1 + (y - y1) * (x2 - x1) / (y2 - y1):
            inside = not inside
    return inside


def rdp(pts, tol):
    if len(pts) < 3:
        return pts
    (ax, ay), (bx, by) = pts[0], pts[-1]
    dx, dy = bx - ax, by - ay
    L = math.hypot(dx, dy)
    i, dmax = 0, -1.0
    for j in range(1, len(pts) - 1):
        # a closed ring starts and ends on the same point: measure from it,
        # or every point reads as on the line and the ring collapses to nothing
        d = abs(dy * (pts[j][0] - ax) - dx * (pts[j][1] - ay)) / L if L else math.hypot(pts[j][0] - ax, pts[j][1] - ay)
        if d > dmax:
            i, dmax = j, d
    if dmax <= tol:
        return [pts[0], pts[-1]]
    return rdp(pts[:i + 1], tol)[:-1] + rdp(pts[i:], tol)


def clip_runs(pts, fr, pad=30):
    """Split a polyline into the stretches that are on (or next to) the frame."""
    runs, cur = [], []
    for i, p in enumerate(pts):
        near = fr.inside(*p, pad) or (i > 0 and fr.inside(*pts[i - 1], pad)) or (i + 1 < len(pts) and fr.inside(*pts[i + 1], pad))
        if near:
            cur.append(p)
        elif cur:
            runs.append(cur)
            cur = []
    if cur:
        runs.append(cur)
    return [r for r in runs if len(r) > 1]


def path_d(p, close=False):
    """Whole map units (~3 m, under half a pixel on screen): tenths made the
    roads a fifth bigger for nothing anyone could see."""
    pts = []
    for x, y in p:
        q = f"{x:.0f},{y:.0f}"
        if not pts or q != pts[-1]:
            pts.append(q)
    return "M" + "L".join(pts) + ("Z" if close else "")


def overlap(a, b, m=0):
    return a[0] < b[2] + m and b[0] < a[2] + m and a[1] < b[3] + m and b[1] < a[3] + m


def straight_runs(poly, max_turn=9):
    """Stretches of a polyline that stay within max_turn degrees of their start heading."""
    out, i = [], 0
    while i < len(poly) - 1:
        (x0, y0), (x1, y1) = poly[i], poly[i + 1]
        h0 = math.atan2(y1 - y0, x1 - x0)
        j, length = i + 1, math.hypot(x1 - x0, y1 - y0)
        while j < len(poly) - 1:
            (a, b), (c, d) = poly[j], poly[j + 1]
            h = math.atan2(d - b, c - a)
            turn = abs((math.degrees(h - h0) + 180) % 360 - 180)
            if turn > max_turn:
                break
            length += math.hypot(c - a, d - b)
            j += 1
        out.append((length, poly[i:j + 1]))
        i = j
    return out


def point_at(run, frac=0.5):
    total = sum(math.hypot(b[0] - a[0], b[1] - a[1]) for a, b in zip(run, run[1:]))
    goal = total * frac
    for a, b in zip(run, run[1:]):
        seg = math.hypot(b[0] - a[0], b[1] - a[1])
        if goal <= seg and seg > 0:
            t = goal / seg
            return a[0] + t * (b[0] - a[0]), a[1] + t * (b[1] - a[1])
        goal -= seg
    return run[-1]


ABBR = [(r"^West ", "W "), (r"^East ", "E "), (r"^North ", "N "), (r"^South ", "S "),
        (r" Street$", " St"), (r" Boulevard$", " Blvd"), (r" Drive$", " Dr"), (r" Road$", " Rd"),
        (r" Lane$", " Ln"), (r" Avenue$", " Ave"), (r" Parkway$", " Pkwy"), (r" Freeway$", " Fwy"),
        (r" Court$", " Ct"), (r" Place$", " Pl"), (r" Circle$", " Cir"), (r" Highway$", " Hwy"),
        (r" Trail$", " Trl"), (r" Terrace$", " Ter")]


def abbreviate(name: str) -> str:
    for a, b in ABBR:
        name = re.sub(a, b, name)
    return name


def join_lines(lines, tol):
    """Chain polylines whose ends meet (within tol) into longer ones."""
    lines = [list(l) for l in lines]
    joined = True
    while joined:
        joined = False
        for i in range(len(lines)):
            for j in range(i + 1, len(lines)):
                a, b = lines[i], lines[j]
                for a2, b2 in ((a, b), (a, b[::-1]), (a[::-1], b), (a[::-1], b[::-1])):
                    if math.hypot(a2[-1][0] - b2[0][0], a2[-1][1] - b2[0][1]) <= tol:
                        lines[i] = a2 + b2[1:]
                        del lines[j]
                        joined = True
                        break
                if joined:
                    break
            if joined:
                break
    return lines


def line_len(l):
    return sum(math.hypot(b[0] - a[0], b[1] - a[1]) for a, b in zip(l, l[1:]))


def densify(l, step):
    out = [l[0]]
    for a, b in zip(l, l[1:]):
        n = max(1, int(math.hypot(b[0] - a[0], b[1] - a[1]) / step))
        out += [(a[0] + (b[0] - a[0]) * k / n, a[1] + (b[1] - a[1]) * k / n) for k in range(1, n + 1)]
    return out


def merge_banks(lines, gap):
    """Longest first; of each later line keep only the stretches farther than
    gap from what is kept, so paths on both banks of a bayou draw as one."""
    grid = {}
    kept = []
    cell = lambda x, y: (int(x // gap), int(y // gap))

    def near(x, y):
        cx, cy = cell(x, y)
        return any(math.hypot(x - qx, y - qy) < gap
                   for i in (-1, 0, 1) for j in (-1, 0, 1) for qx, qy in grid.get((cx + i, cy + j), ()))

    for l in sorted(lines, key=line_len, reverse=True):
        run, runs = [], []
        for q in densify(l, gap / 6):
            if near(*q):
                if len(run) > 1:
                    runs.append(run)
                run = []
            else:
                run.append(q)
        if len(run) > 1:
            runs.append(run)
        for r in runs:
            kept.append(r)
            for q in r:
                grid.setdefault(cell(*q), []).append(q)
    return kept


# ── Places ───────────────────────────────────────────────────────────────
# Chains whose name says nothing to most Houston buyers: they keep their
# hint even though OpenStreetMap tags them as a brand.
KEEP_HINT = {"amorino"}


def category(t: dict) -> tuple[str, str] | None:
    """(category, hint) for a POI's tags, or None to leave it off.

    A chain (one OpenStreetMap tags with a brand:wikidata id, like Kroger or
    Starbucks) needs no hint, unless it is listed in KEEP_HINT."""
    c = _category(t)
    if c and c[1] and t.get("brand:wikidata"):
        brand = (t.get("brand") or t.get("name", "")).lower()
        if brand not in KEEP_HINT:
            return c[0], ""
    return c


def food_category(t: dict) -> tuple[str, str] | None:
    """category() for the food & drink view: fast food counts there."""
    if t.get("amenity") in ("fast_food", "food_court"):
        return "eat", ""
    c = category(t)
    return c if c and c[0] in FOOD_CATS else None


def _category(t: dict) -> tuple[str, str] | None:
    a, s, n = t.get("amenity"), t.get("shop"), t.get("name", "").lower()
    has = lambda *words: any(w in n for w in words)
    if a == "restaurant":
        return "eat", ""
    if a == "cafe" or s == "coffee":
        return "coffee", "" if has("coffee", "café", "cafe", "espresso", "roast", "tea", "java", "brew") else "(coffee)"
    if a == "ice_cream":
        return "coffee", "" if has("ice cream", "gelato", "creamery", "frozen", "paleta", "yogurt") else "(ice cream)"
    if s in ("bakery", "pastry"):
        return "coffee", "" if has("bake", "bakery", "donut", "do-nut", "pastr", "kolache", "bread", "cake", "boulangerie", "patisserie") else "(bakery)"
    if a in ("bar", "pub", "biergarten") or t.get("craft") == "brewery":
        return "drink", "" if has("bar", "pub", "brew", "tavern", "saloon", "lounge", "wine", "beer", "ice house", "icehouse", "taproom", "tap", "cocktail", "spirits", "distill") else "(bar)"
    if s in BIG_BOX_SHOPS and re.fullmatch(BIG_BOX, n):
        return "grocery", ""
    if s == "supermarket":
        return "grocery", "" if has("market", "grocery", "foods", "h-e-b", "heb") else "(grocery)"
    if s == "doityourself":
        return "shop", ""
    if a == "school":
        return "school", "" if has("school", "elementary", "academy", "middle", "high", "prep", "montessori", "college", "university") else "(school)"
    if a == "library":
        return "school", "" if has("library") else "(library)"
    if t.get("leisure") == "park":
        # Whole words only: "T C Jester Parkway" is a park, but reads as a road.
        parky = re.search(r"\b(park|parks|green|garden|gardens|plaza|square|playground|field|fields|commons|greenway|"
                          r"trail|preserve|arboretum|nature|sanctuary|reserve|pocket park)\b", n)
        return "park", "" if parky else "(park)"
    if a == "hospital":
        # Only a hospital you would drive to in an emergency: surgical,
        # rehab, psychiatric and other specialty hospitals are left off.
        if t.get("emergency") == "no" or re.search(SPECIALTY, n):
            return None
        return "health", "" if has("hospital", "medical center", "emergency") else "(hospital)"
    return None


SPECIALTY = (r"\b(pain|spine|surgical|surgery|surgi|rehab|rehabilitation|behavioral|psychiatric|mental|orthopa?edic|"
             r"specialty|long[- ]term|ltac|kindred|select|cancer|heart|eye|women|children|shriners|veterans|"
             r"hospice|dialysis|sleep|plastic|bariatric|fertility|vein)\b")


def clean_name(name: str) -> str:
    name = re.sub(r" Elementary School$", " Elementary", name)
    # co-branded stores ("Marble Slab Creamery/Great American Cookies"): the first brand
    if "/" in name and not re.search(r"\d/\d", name):
        name = name.split("/")[0]
    name = re.sub(r"\s+", " ", name).strip()
    return name


def split_long(name: str, limit: int = 30) -> list[str]:
    if len(name) <= limit:
        return [name]
    words, best = name.split(" "), None
    for i in range(1, len(words)):
        a, b = " ".join(words[:i]), " ".join(words[i:])
        score = max(len(a), len(b))
        if best is None or score < best[0]:
            best = (score, [a, b])
    return best[1]


def nearest_street(roads, lat, lon, within=90):
    best = (within, None)
    for e in roads:
        t = e.get("tags", {})
        nm = t.get("name")
        if not nm or "highway" not in t or t["highway"].startswith("motorway"):
            continue
        g = [((q["lon"] - lon) * 96000, (q["lat"] - lat) * 111000) for q in e.get("geometry") or []]
        for (ax, ay), (bx, by) in zip(g, g[1:]):
            dx, dy = bx - ax, by - ay
            u = max(0, min(1, -(ax * dx + ay * dy) / (dx * dx + dy * dy or 1)))
            d = math.hypot(ax + u * dx, ay + u * dy)
            if d < best[0]:
                best = (d, nm)
    return best[1]


def maps_link(name, tags, lat, lon, roads):
    city = tags.get("addr:city") or "Houston"
    if tags.get("addr:housenumber") and tags.get("addr:street"):
        q = f'{name}, {tags["addr:housenumber"]} {tags["addr:street"]}, {city}, TX {tags.get("addr:postcode", "")}'.strip()
        return "https://www.google.com/maps/search/?api=1&query=" + urllib.parse.quote_plus(q)
    street = nearest_street(roads, lat, lon)
    q = f"{name}, {street}, {city}, TX" if street else f"{name}, {city}, TX"
    return f"https://www.google.com/maps/search/{urllib.parse.quote(q)}/@{lat:.5f},{lon:.5f},17z"


def park_areas(land) -> dict:
    """Largest mapped area, in square metres, of each named park."""
    out = {}
    for e in land:
        t = e.get("tags", {})
        if t.get("leisure") != "park" or not t.get("name") or e.get("type") != "way":
            continue
        g = e.get("geometry") or []
        if len(g) < 3:
            continue
        pts = [(q["lon"] * 96000, q["lat"] * 111000) for q in g]
        a = abs(sum(x1 * y2 - x2 * y1 for (x1, y1), (x2, y2) in zip(pts, pts[1:] + pts[:1]))) / 2
        out[t["name"]] = max(a, out.get(t["name"], 0))
    return out


COMMON = {"park", "parks", "school", "elementary", "middle", "high", "academy", "library", "neighborhood", "center",
          "campus", "coffee", "cafe", "restaurant", "grill", "kitchen", "house", "market", "bakery", "street", "houston",
          "early", "college", "the", "and", "bar", "pizza", "taco", "tacos", "food", "foods", "brewing", "company"}
MIN_PARK_M2 = 6000   # leaves off esplanades and street-corner triangles


def pick_places(pois, roads, lat, lon, frame, caps, parks=None, marks=(), cat_of=None):
    """Nearest named places per category inside the frame, one per chain.
    Restaurants, coffee and bars put chains (a brand OpenStreetMap knows)
    after the independents, so a Denny's only shows where nothing else is."""
    cat_of = cat_of or category
    cand = {}
    parks = parks or {}
    words = lambda nm: {w for w in re.findall(r"[a-z']{4,}", nm.lower()) if w not in COMMON}
    norm = lambda nm: re.sub(r"[^a-z0-9]", "", nm.lower())

    def a_landmark(name, cat, la, lo):
        """True when a landmark on the map already stands for this place."""
        for m in marks:
            if norm(m["name"]) == norm(name):
                return True
            if cat not in LM_SAME[m["kind"]] or math.hypot((m["lat"] - la) * 111000, (m["lon"] - lo) * 96000) > 400:
                continue
            a, b = words(name), words(m["name"])
            if a and b and (a <= b or b <= a):
                return True
        return False
    for e in pois:
        t = e.get("tags", {})
        c = cat_of(t)
        if not c:
            continue
        la, lo = (e["lat"], e["lon"]) if "lat" in e else (e["center"]["lat"], e["center"]["lon"])
        x, y = frame.xy(la, lo)
        if not frame.inside(x, y, -40):
            continue
        if c[0] == "park" and parks.get(t["name"], MIN_PARK_M2) < MIN_PARK_M2:
            continue
        name = clean_name(t["name"])
        if len(re.findall(r"[A-Za-z]", name)) < 2:  # "1", "#3": a unit number, not a name ("H-E-B" is one)
            continue
        if a_landmark(name, c[0], la, lo):
            continue
        d = math.hypot((la - lat) * 111000, (lo - lon) * 96000)
        if d < 25:  # the listing itself, or something sharing its lot
            continue
        key = re.sub(r"[^a-z0-9]", "", name.lower())
        if key in cand and cand[key]["d"] <= d:
            continue
        cand[key] = dict(name=name, hint=c[1], cat=c[0], lat=la, lon=lo, d=d, tags=t,
                         key=c[0] in KEY_CATS and t.get("amenity") != "library")
    # Fold near-duplicates: two places of a kind within 250 m sharing a
    # distinctive word are one place mapped twice ("Clayton House" and the
    # "Family History Research Center at the Clayton Library Campus").
    ranked = []
    for cat, cap in caps.items():
        if cat == "landmark":
            continue
        group = []
        if cat == "grocery":
            order = lambda p: (not GROCERY_CHAINS.search(p["name"]), p["d"])
        elif cat in FOOD_CATS:
            order = lambda p: (bool(p["tags"].get("brand:wikidata")), p["d"])
        else:
            order = lambda p: p["d"]
        for p in sorted((p for p in cand.values() if p["cat"] == cat), key=order):
            if any(words(p["name"]) & words(q["name"]) and math.hypot((p["lat"] - q["lat"]) * 111000, (p["lon"] - q["lon"]) * 96000) < 250
                   for q in group):
                continue
            group.append(p)
        # three spares per kind, so a label with no room gives way to the next nearest
        for rank, p in enumerate(group[:cap + 3]):
            p["rank"] = rank
            ranked.append(p)
    for p in ranked:
        p["href"] = maps_link(p["name"], p["tags"], p["lat"], p["lon"], roads)
    return ranked


def quadkey(lat, lon, level=9):
    """Bing-maps quadkey of the tile holding a point; Microsoft's footprints
    come in one file per level-9 tile."""
    lat = max(min(lat, 85.05112878), -85.05112878)
    x = (lon + 180) / 360
    sl = math.sin(math.radians(lat))
    y = 0.5 - math.log((1 + sl) / (1 - sl)) / (4 * math.pi)
    n = 1 << level
    tx, ty = min(int(x * n), n - 1), min(int(y * n), n - 1)
    return "".join(str(((tx >> i) & 1) + 2 * ((ty >> i) & 1)) for i in range(level - 1, -1, -1))


def footprint_tile(qk):
    """The footprint file for one tile, downloaded the first time it's needed
    (about 50-150 MB for a city tile) and kept in FOOTPRINT_DIR. None when it
    can't be had; the map then simply goes without buildings."""
    path = FOOTPRINT_DIR / f"{qk}.csv.gz"
    if qk == "023131022" and not path.exists() and (FOOTPRINT_DIR / "houston.csv.gz").exists():
        return FOOTPRINT_DIR / "houston.csv.gz"   # the first Houston download
    if path.exists():
        return path
    try:
        FOOTPRINT_DIR.mkdir(parents=True, exist_ok=True)
        index = FOOTPRINT_DIR / "dataset-links.csv"
        if not index.exists():
            urllib.request.urlretrieve(FOOTPRINT_INDEX, index)
        url = next((row.split(",")[2] for row in index.read_text(encoding="utf-8").splitlines()
                    if row.startswith("UnitedStates,") and row.split(",")[1] == qk), None)
        if not url:
            log(f"no building footprints published for tile {qk}")
            return None
        log(f"downloading building footprints for tile {qk}")
        tmp = path.with_suffix(".part")
        urllib.request.urlretrieve(url, tmp)
        tmp.replace(path)
        return path
    except OSError as exc:
        log(f"building footprints for tile {qk} unavailable ({exc}); map goes without them")
        return None


def load_footprints(lat, lon, cache=None):
    """Footprints across a listing's core frame and the oval past it (the
    phone map lies inside), read from its tile(s) in one pass each and cached next to the map
    data. A frame on a tile edge reads both tiles."""
    hit = cache / f"fp2-{lat:.5f},{lon:.5f}.json" if cache else None
    if hit and hit.exists():
        return json.loads(hit.read_text(encoding="utf-8"))
    # as wide as the computer map's full-colour oval, which reaches past the core
    half = CORE_LON * max(1, (EDGE_RX + 40) / (CORE_W / 2))
    s, n = lat - CORE_LAT - 0.0015, lat + CORE_LAT + 0.0015
    w, e = lon - half - 0.002, lon + half + 0.002
    tiles = sorted({quadkey(a, b) for a in (s, n) for b in (w, e)})
    out = []
    for qk in tiles:
        tile = footprint_tile(qk)
        if not tile:
            continue
        with gzip.open(tile, "rt", encoding="utf-8") as f:
            for line in f:
                i = line.find("[[[")
                if i < 0:
                    continue
                x, y = map(float, line[i + 3:line.find("]", i)].split(","))
                if w < x < e and s < y < n:
                    ring = json.loads(line)["geometry"]["coordinates"][0]
                    out.append([[round(b, 6), round(a, 6)] for a, b in ring])
    if hit:
        hit.write_text(json.dumps(out, separators=(",", ":")), encoding="utf-8")
    return out


def footprint_at(lat, lon, min_m2=400, near_m=60):
    """The footprint a place sits in, else the biggest one close by."""
    x, y = lon * 96000, lat * 111000
    best = None
    for ring in FOOTPRINTS:
        if abs(ring[0][0] - lat) > 0.001 or abs(ring[0][1] - lon) > 0.001:
            continue
        pts = [(b * 96000, a * 111000) for a, b in ring]
        a = abs(sum(x1 * y2 - x2 * y1 for (x1, y1), (x2, y2) in zip(pts, pts[1:] + pts[:1]))) / 2
        if a < min_m2:
            continue
        inside = False
        for (x1, y1), (x2, y2) in zip(pts, pts[1:] + pts[:1]):
            if (y1 > y) != (y2 > y) and x < x1 + (y - y1) * (x2 - x1) / (y2 - y1):
                inside = not inside
        cx, cy = sum(q[0] for q in pts) / len(pts), sum(q[1] for q in pts) / len(pts)
        if inside or math.hypot(cx - x, cy - y) <= near_m:
            rank = (not inside, -a)
            if best is None or rank < best[0]:
                best = (rank, ring)
    return [{"lat": a, "lon": b} for a, b in best[1]] if best else None


def store_outline(q, stores):
    """The building a grocery store is in, as lat/lon points, or None."""
    m2 = lambda g: [(p["lon"] * 96000, p["lat"] * 111000) for p in g]
    area = lambda pts: abs(sum(x1 * y2 - x2 * y1 for (x1, y1), (x2, y2) in zip(pts, pts[1:] + pts[:1]))) / 2

    def holds(pts, x, y):
        inside = False
        for (x1, y1), (x2, y2) in zip(pts, pts[1:] + pts[:1]):
            if (y1 > y) != (y2 > y) and x < x1 + (y - y1) * (x2 - x1) / (y2 - y1):
                inside = not inside
        return inside

    x, y = q["lon"] * 96000, q["lat"] * 111000
    best = None
    for e in stores:
        g = e.get("geometry")
        if e.get("type") == "relation":
            g = next((mb["geometry"] for mb in e.get("members", []) if mb.get("role") == "outer" and mb.get("geometry")), None)
        if not g or len(g) < 4:
            continue
        pts = m2(g)
        a = area(pts)
        if not 300 <= a <= 60000:  # a shop, not a strip-centre parcel or a shed
            continue
        t = e.get("tags", {})
        if t.get("shop") == "supermarket" and t.get("name") and clean_name(t["name"]) == q["name"]:
            return g
        if holds(pts, x, y):
            if best is None or a < best[0]:
                best = (a, g)
    return best[1] if best else None


# ── Placing names ────────────────────────────────────────────────────────
# A landmark's name belongs on its place. Each name starts centred on its
# building (or, for a park or campus, the middle of it); names and tags that
# would collide are moved together, as a group, by whichever arrangement keeps
# them closest overall. Distance counts squared, so two small moves beat one
# big one, and a landmark's counts LM_WEIGHT times a restaurant's or school's.
LM_WEIGHT = 2
LM_PADX, LM_PADY = 7, 2    # clear space kept round a landmark's name (map units)
LM_REACH = 40              # a name ending up farther than this is drawn with a line to its dot
ICON_DIR = ROOT / "map-icons"


def load_icons() -> dict:
    """The drawings of the biggest landmarks (map-icons/<icon>.svg), with the
    width and height each is drawn at."""
    out = {}
    for f in sorted(ICON_DIR.glob("*.svg")) if ICON_DIR.exists() else []:
        raw = f.read_bytes().replace(b"\r\n", b"\n")
        m = re.search(rb'<svg[^>]*? width="([\d.]+)" height="([\d.]+)"', raw)
        if m:
            out[f.stem] = (float(m.group(1)), float(m.group(2)), f"/map-icons/{f.name}?v={hashlib.sha1(raw).hexdigest()[:8]}")
    return out


def slant_quad(cx, cy, w, size, ang):
    """Corners of a name's letters, set at (cx, cy) along a slanted road."""
    a = math.radians(ang)
    c, s = math.cos(a), math.sin(a)
    return [(cx + x * c - y * s, cy + x * s + y * c)
            for x, y in ((-w / 2, -0.78 * size), (w / 2, -0.78 * size), (w / 2, 0.22 * size), (-w / 2, 0.22 * size))]


def on_quad(b, q):
    """True when an upright box and a slanted one touch."""
    xs, ys = [p[0] for p in q], [p[1] for p in q]
    if max(xs) <= b[0] or min(xs) >= b[2] or max(ys) <= b[1] or min(ys) >= b[3]:
        return False
    corners = ((b[0], b[1]), (b[2], b[1]), (b[2], b[3]), (b[0], b[3]))
    for i in (0, 1):
        nx, ny = q[i][1] - q[i + 1][1], q[i + 1][0] - q[i][0]
        m, n = [x * nx + y * ny for x, y in corners], [x * nx + y * ny for x, y in q]
        if max(m) <= min(n) or max(n) <= min(m):
            return False
    return True


def on_ring(b, ring, box):
    """True when an upright box lies over any of an outline (box: its extent)."""
    if not overlap(b, box):
        return False
    if any(b[0] < x < b[2] and b[1] < y < b[3] for x, y in ring):
        return True
    return any(point_in(b[0] + (b[2] - b[0]) * i / 8, y, ring) for i in range(9) for y in (b[1], (b[1] + b[3]) / 2, b[3]))


def extent(rings):
    xs, ys = [x for r in rings for x, _ in r], [y for r in rings for _, y in r]
    return (min(xs), min(ys), max(xs), max(ys))


def centroid(rings):
    """Middle of a building by area; several buildings count by their size."""
    t = sx = sy = 0.0
    for r in rings:
        a = cx = cy = 0.0
        for (x1, y1), (x2, y2) in zip(r, r[1:] + r[:1]):
            k = x1 * y2 - x2 * y1
            a, cx, cy = a + k, cx + (x1 + x2) * k, cy + (y1 + y2) * k
        if abs(a) > 1e-6:
            t, sx, sy = t + abs(a), sx + abs(a) * cx / (3 * a), sy + abs(a) * cy / (3 * a)
    if t:
        return sx / t, sy / t
    e = extent(rings)
    return (e[0] + e[2]) / 2, (e[1] + e[3]) / 2


def gap_to(p, b):
    """Distance from a point to a box, 0 inside it."""
    return math.hypot(max(b[0] - p[0], 0, p[0] - b[2]), max(b[1] - p[1], 0, p[1] - b[3]))


def crosses(seg, box):
    # sample the leader; its two ends sit on its own dot and box
    x1, y1, x2, y2 = seg
    return any(box[0] < x1 + (x2 - x1) * t < box[2] and box[1] < y1 + (y2 - y1) * t < box[3] for t in (i / 12 for i in range(1, 12)))


def seg_cross(a, b):
    (x1, y1, x2, y2), (x3, y3, x4, y4) = a, b
    den = (x2 - x1) * (y4 - y3) - (y2 - y1) * (x4 - x3)
    if abs(den) < 1e-9:
        return False
    t = ((x3 - x1) * (y4 - y3) - (y3 - y1) * (x4 - x3)) / den
    u = ((x3 - x1) * (y2 - y1) - (y3 - y1) * (x2 - x1)) / den
    return 0 < t < 1 and 0 < u < 1


def clash(a, b):
    """True when two spots cannot both be used: each is a dict with its box
    "b" (clear space included) and, with a line to its dot, that line "ln"."""
    la, lb = a.get("ln"), b.get("ln")
    return (overlap(a["b"], b["b"]) or bool(la and crosses(la, b["b"])) or bool(lb and crosses(lb, a["b"]))
            or bool(la and lb and seg_cross(la, lb)))


def arrange(items, cap=20000):
    """Choose one spot per item so that none clash and the total cost is the
    least there is. Each item has "c", its spots cheapest first, and "pick", a
    spot that already fits with every other item's pick; "pick" is replaced.

    Every item first takes its own cheapest spot. Items that then clash become
    a group, solved exactly; a group whose answer clashes with another item
    takes it in and is solved again. cap bounds the search of one group (it
    then keeps the best answer found, never worse than the picks it began with)."""
    seeds = [it["pick"] for it in items]

    def solve(group):
        best = [sum(seeds[i]["v"] for i in group), {i: seeds[i] for i in group}]
        for k in range(len(group)):  # cheapest-first from each end: a better start prunes more
            got = {}
            for i in group[k:] + group[:k]:
                s = next((s for s in items[i]["c"] if not any(clash(s, o) for o in got.values())), None)
                if s is None:
                    break
                got[i] = s
            if len(got) == len(group) and sum(s["v"] for s in got.values()) < best[0]:
                best = [sum(s["v"] for s in got.values()), got]
        steps = 0

        def go(left, cost, got):
            nonlocal best, steps
            if not left:
                if cost < best[0]:
                    best = [cost, dict(got)]
                return
            steps += 1
            low = cost + sum(sp[0]["v"] for _, sp in left)
            if low >= best[0] - 1e-9 or steps > cap:
                return
            # spots that could still be part of a better answer, per item
            left = [(i, [s for s in sp if low - sp[0]["v"] + s["v"] < best[0]]) for i, sp in left]
            if not all(sp for _, sp in left):
                return
            i, spots = min(left, key=lambda e: len(e[1]))
            for s in spots:
                if low - spots[0]["v"] + s["v"] >= best[0] - 1e-9 or steps > cap:
                    break
                rest = [(j, [o for o in sp if not clash(s, o)]) for j, sp in left if j != i]
                if all(sp for _, sp in rest):
                    got[i] = s
                    go(rest, cost + s["v"], got)
                    del got[i]
        go([(i, items[i]["c"]) for i in group], 0, {})
        for i, s in best[1].items():
            items[i]["pick"] = s

    groups = [[i] for i in range(len(items))]
    for i, it in enumerate(items):
        if it["c"] and it["c"][0]["v"] < seeds[i]["v"]:
            it["pick"] = it["c"][0]
    while True:
        hit = next(((a, b) for n, a in enumerate(groups) for b in groups[n + 1:]
                    if any(clash(items[i]["pick"], items[j]["pick"]) for i in a for j in b)), None)
        if not hit:
            return
        merged = hit[0] + hit[1]
        groups = [g for g in groups if g is not hit[0] and g is not hit[1]] + [merged]
        solve(merged)


# ── Drawing ──────────────────────────────────────────────────────────────
SIDES = {"E": (1, 0), "W": (-1, 0), "N": (0, -1), "S": (0, 1), "NE": (1, -1), "NW": (-1, -1), "SE": (1, 1), "SW": (-1, 1)}
FS, HS, LH, PADX = 12.5, 11.8, 16.0, 7


def box_for(x, y, w, h, side, gap):
    sx, sy = SIDES[side]
    x0 = x - w / 2 if sx == 0 else x + gap if sx > 0 else x - gap - w
    g = gap * (0.75 if sx else 1)
    y0 = y - h / 2 if sy == 0 else y + g if sy > 0 else y - g - h
    return (x0, y0, x0 + w, y0 + h)


ICONS = load_icons()
LM_SIZE = {1: 16.5, 2: 14, 3: 12.5}  # a landmark's name, by level
MAX_ART = 5                # drawings on one map, at most
ART_BUSY, ART_NEAR = 4, 40  # none where more than 4 other names are within 40 units (about 275 feet) of it


def building_order(d: str):
    x, y = map(float, d[1:].split("L", 1)[0].split(","))
    row = int(y // 60)
    return row, x if row % 2 else -x


def edge_defs(cx, cy, w, h):
    """Gradients for the computer map's full-colour oval round the house:
    one grays the scenery past it, one drains its colour, one is the mask
    the building outlines fade out with."""
    inner = max(0.0, 1 - EDGE_SOFT / EDGE_RX)
    tf = f'gradientTransform="translate({cx:.1f} {cy:.1f}) scale(1 {EDGE_RY / EDGE_RX:.4f}) translate({-cx:.1f} {-cy:.1f})"'

    def grad(id_, a, b):
        return (f'<radialGradient id="{id_}" gradientUnits="userSpaceOnUse" cx="{cx:.1f}" cy="{cy:.1f}" r="{EDGE_RX}" {tf}>'
                f'<stop offset="{inner:.3f}" {a}/><stop offset="1" {b}/></radialGradient>')
    return ("<defs>"
            + grad("lme-g", f'stop-color="{EDGE_TINT}" stop-opacity="0"', f'stop-color="{EDGE_TINT}" stop-opacity="{EDGE_TINT_OP}"')
            + grad("lme-d", 'stop-color="#808080" stop-opacity="0"', 'stop-color="#808080" stop-opacity="1"')
            + grad("lme-w", 'stop-color="#fff"', 'stop-color="#000"')
            + f'<mask id="lme-m" maskUnits="userSpaceOnUse" x="0" y="0" width="{w}" height="{h}"><rect width="{w}" height="{h}" fill="url(#lme-w)"/></mask>'
            + "</defs>")


def edge_layers(w, h):
    # a gray source blended by saturation takes the colour out of what is under it
    return (f'<rect width="{w}" height="{h}" fill="url(#lme-d)" style="mix-blend-mode:saturation" pointer-events="none"/>'
            f'<rect width="{w}" height="{h}" fill="url(#lme-g)" pointer-events="none"/>')


def rotated_box(cx, cy, w, size, ang):
    a = math.radians(ang)
    bw = abs(w * math.cos(a)) + abs(size * math.sin(a))
    bh = abs(w * math.sin(a)) + abs(size * math.cos(a))
    return (cx - bw / 2, cy - bh / 2 - 3, cx + bw / 2, cy + bh / 2)


def draw(listing, data, lat, lon, kind):
    roads, land, pois, stores, trail_ways = data
    pois = fix_places(pois)
    if kind == "wide":
        fr = Frame(lat, lon, WIDE_LON, CORE_LAT, round(CORE_W * WIDE_LON / CORE_LON))
        core = Frame(lat, lon, CORE_LON, CORE_LAT, CORE_W)
        cx0 = (fr.cw - core.cw) / 2
        # where labels may go: the core, clear of the strips that fade out
        # into the page above and below the map in the light theme
        zone = (cx0 + 10, 72, cx0 + core.cw - 10, fr.ch - 72)
        caps = CAPS_WIDE
    else:
        fr = Frame(lat, lon, TALL_LON, TALL_LAT, TALL_W)
        core = fr
        zone = (8, 40, fr.cw - 8, fr.ch - 40)
        caps = CAPS_TALL
    in_zone = lambda b: b[0] >= zone[0] and b[1] >= zone[1] and b[2] <= zone[2] and b[3] <= zone[3]
    HX, HY = fr.xy(lat, lon)
    tol = 0.8

    # base layers
    parks, waters, water_lines, rail = [], [], [], []
    for e in land:
        t = e.get("tags", {})
        if t.get("waterway"):
            for run in clip_runs([fr.xy(p["lat"], p["lon"]) for p in e.get("geometry", [])], fr):
                water_lines.append((t["waterway"], t.get("name", ""), rdp(run, tol)))
            continue
        if t.get("leisure") or t.get("natural") == "wood" or t.get("landuse"):
            target = parks
        elif t.get("natural") == "water":
            target = waters
        else:
            continue
        geoms = [e["geometry"]] if e["type"] == "way" else [m["geometry"] for m in e.get("members", []) if m.get("role") != "inner" and "geometry" in m]
        for g in geoms:
            p = [fr.xy(q["lat"], q["lon"]) for q in g]
            if len(p) > 2 and any(fr.inside(x, y, 30) for x, y in p):
                target.append(rdp(p, tol))
    by_class = {k: [] for k in ORDER}
    named, shields = {}, {}
    for e in roads:
        t = e.get("tags", {})
        pts = [fr.xy(q["lat"], q["lon"]) for q in e.get("geometry", [])]
        for run in clip_runs(pts, fr):
            run = rdp(run, tol)
            if t.get("railway"):
                rail.append(run)
                continue
            h, name = t.get("highway", ""), t.get("name", "")
            if h in ("primary_link", "secondary_link", "tertiary_link", "trunk_link"):
                cls = "link"
            elif h in ("unclassified", "living_street"):
                cls = "residential"
            elif h == "trunk":
                cls = "primary"
            elif "Frontage" in name or "Service" in name:
                cls = "frontage"
            else:
                cls = h
            by_class[cls].append(run)
            if name and cls in ("primary", "secondary", "tertiary", "residential"):
                named.setdefault(name, {"cls": cls, "runs": []})["runs"].append(run)
                if ORDER.index(cls) > ORDER.index(named[name]["cls"]):
                    named[name]["cls"] = cls
            if cls == "motorway" and t.get("ref"):
                num = re.sub(r"[^0-9]", "", t["ref"].split(";")[0])
                if num:
                    shields.setdefault(num, []).extend(run)

    # trails: each curated trail's paths joined, both banks merged into one
    # line, stubs dropped; the trail nearest the house first
    px_m = fr.k / 111000
    by_trail = {}
    for e in trail_ways:
        t = trail_of(e.get("tags", {}).get("name", ""))
        for run in clip_runs([fr.xy(q["lat"], q["lon"]) for q in e.get("geometry", [])], fr):
            by_trail.setdefault(t["name"], []).append(run)
    trails = []
    for tname, runs in by_trail.items():
        lines = join_lines(merge_banks(join_lines(runs, 3 * px_m), TRAIL_BANKS_M * px_m), 25 * px_m)
        lines = [rdp(l, tol) for l in lines if line_len(l) >= TRAIL_MIN_M * px_m]
        if lines:
            d = min(math.hypot(x - HX, y - HY) for l in lines for x, y in densify(l, 5)) / px_m
            trails.append(dict(name=tname, lines=lines, d=d))
    trails.sort(key=lambda t: t["d"])

    m = [f'<rect width="{fr.cw}" height="{fr.ch}" fill="#fff"/>']
    if kind == "wide":
        m.append(edge_defs(HX, HY, fr.cw, fr.ch))
    if parks:
        m.append(f'<path fill="{LM_KIND["park"][1]}" d="{"".join(path_d(p, True) for p in parks)}"/>')
    if waters:
        m.append(f'<path fill="#CFCFCF" d="{"".join(path_d(p, True) for p in waters)}"/>')
    for wk, _, p in water_lines:
        m.append(f'<path d="{path_d(p)}" fill="none" stroke="#CFCFCF" stroke-width="{13 if wk == "river" else 3}" stroke-linecap="round" stroke-linejoin="round"/>')
    layer = FOOTPRINT_LAYER if not (FOOTPRINT_LAYER == "wide" and kind == "tall") else "none"
    if FOOTPRINTS and layer != "none":
        # every building, faint: on the wide map only across the full-colour
        # oval round the house, fading out with it; sheds and garages left out
        oval = kind == "wide"
        bd = {}
        r0, r1 = FOOTPRINT_NEAR_M
        for ring in FOOTPRINTS:
            pts = [fr.xy(a, b) for a, b in ring]
            if oval:
                if not any(((x - HX) / (EDGE_RX + 10)) ** 2 + ((y - HY) / (EDGE_RY + 10)) ** 2 < 1 for x, y in pts):
                    continue
            elif not all(-20 <= x <= fr.cw + 20 and -20 <= y <= fr.ch + 20 for x, y in pts):
                continue
            a = abs(sum(x1 * y2 - x2 * y1 for (x1, y1), (x2, y2) in zip(pts, pts[1:] + pts[:1]))) / 2 / (fr.k / 111000) ** 2
            if a < 50:
                continue
            band = 5
            if layer == "near":
                d = min(math.hypot(x - HX, y - HY) for x, y in pts) / (fr.k / 111000)
                if d >= r1:
                    continue
                band = 5 if d <= r0 else int(5 * (r1 - d) / (r1 - r0))
            bd.setdefault(band, []).append("M" + "L".join(f"{x:.0f},{y:.0f}" for x, y in rdp(pts, 0.6)[:-1]) + "Z")
        mask = ' mask="url(#lme-m)"' if oval else ""
        for band, ds in sorted(bd.items()):
            # in rows, snaking, so each outline starts near the one before it
            # and the page writes the step between them as a short relative move
            ds.sort(key=building_order)
            op = "" if band == 5 else f' opacity="{(band + 0.5) / 5.5:.2f}"'
            m.append(f'<path fill="#EEEEEE" stroke="#DADADA" stroke-width=".6"{op}{mask} d="{"".join(ds)}"/>')
    # landmark outlines, over the park fill and under the roads
    lm_areas = []
    for lmk in LANDMARKS:
        # every landmark is drawn as itself, however small its footprint
        # (Jones Hall, the Alley): a name too big to sit inside its building
        # gets a label beside it instead
        if not lmk.get("shape"):
            continue
        rings = [rdp([fr.xy(a, b) for a, b in ring], tol) for ring in lmk["shape"]]
        if any(max(x for x, _ in r) > 0 and min(x for x, _ in r) < fr.cw and max(y for _, y in r) > 0 and min(y for _, y in r) < fr.ch
               for r in rings):
            lm_areas.append((lmk, rings))
    lm_areas.sort(key=lambda a: -a[0]["area"])  # the zoo drawn over Hermann Park, not under it
    for lmk, rings in lm_areas:
        _, fill, edge = LM_KIND[lmk["kind"]]
        m.append(f'<path fill="{fill}" stroke="{edge}" stroke-width="1" d="{"".join(path_d(r, True) for r in rings)}"/>')
    if rail:
        m.append(f'<path d="{"".join(path_d(p) for p in rail)}" fill="none" stroke="#8E8E8E" stroke-width="1.3" stroke-dasharray="7 4"/>')
    # Each road class is drawn twice (its edge, then its fill over every
    # edge), so its line is written once and drawn by reference: copied out,
    # the second copy sits too far from the first for gzip to fold, and roads
    # were a third of the page.
    rid = f"lm{kind[0]}r"
    m.append("<defs>" + "".join(f'<path id="{rid}-{cls}" d="{"".join(path_d(p) for p in by_class[cls])}"/>' for cls in ORDER if by_class[cls])
             + (f'<path id="{rid}-trail" d="{"".join(path_d(l) for t in trails for l in t["lines"])}"/>' if trails else "") + "</defs>")
    use = lambda name, stroke, w: f'<use href="#{rid}-{name}" fill="none" stroke="{stroke}" stroke-width="{w}" stroke-linecap="round" stroke-linejoin="round"/>'
    for i in (3, 2):
        for cls in ORDER:
            if by_class[cls]:
                st = LIGHT_ROADS[cls]
                m.append(use(cls, st[i], st[i - 2]))
            if i == 2 and cls == "tertiary" and trails:
                # over the neighbourhood streets, under the main roads
                m.append(use("trail", "#fff", 6))
                m.append(use("trail", TRAIL_GREEN, 3))

    # fixed things labels must avoid
    address = listing["address"]
    hw = text_w(address, 14.5, "inter600") + 24
    hh = 27
    house_box = (HX - 16, HY - 16, HX + 16, HY + 16)
    house_label = (HX + 14, HY - 23 - hh, HX + 14 + hw, HY - 23)
    if house_label[2] > zone[2]:
        house_label = (HX - 14 - hw, HY - 23 - hh, HX - 14, HY - 23)
    if house_label[0] < zone[0]:
        # too long for either side (a unit number on the phone map): centre
        # it over the house, kept inside the map
        x0 = min(max(HX - hw / 2, zone[0]), zone[2] - hw)
        house_label = (x0, HY - 23 - hh, x0 + hw, HY - 23)
    fixed = [house_box, house_label]
    if kind == "wide":
        # the page's view switch and scale bar sit over this corner
        fixed.append((cx0, fr.ch - CORNER_H, cx0 + CORNER_W, fr.ch))
    if kind == "tall":
        fixed += [(14, fr.ch - 56, 14 + 0.5 * fr.k / 69.05 + 60, fr.ch), (fr.cw - 120, fr.ch - 24, fr.cw, fr.ch)]
    corner = fixed[2] if kind == "wide" else None
    text_boxes, shield_boxes = [], []
    hard_slants = []  # trail and water names, slanted: a landmark's name keeps off them

    def free(b, m_=4):
        return in_zone(b) and not any(overlap(b, f, m_) for f in fixed + text_boxes)

    # freeway shields
    sv = []
    zc = ((zone[0] + zone[2]) / 2, (zone[1] + zone[3]) / 2)
    for num, pts in sorted(shields.items()):
        sw = 14 + 8 * len(num)
        for q in sorted(pts, key=lambda q: math.hypot(q[0] - zc[0], q[1] - zc[1])):
            b = (q[0] - sw / 2, q[1] - 9, q[0] + sw / 2, q[1] + 9)
            if free(b, 2):
                text_boxes.append(b)
                shield_boxes.append(b)
                sv.append(f'<g transform="translate({b[0]:.1f},{b[1]:.1f})"><rect width="{sw}" height="18" fill="#000" stroke="#fff" stroke-width="1.5"/><text class="hw" x="{sw / 2}" y="13" text-anchor="middle">{num}</text></g>')
                break

    # trail names, before the street names claim the space: along the
    # straightest stretch, nearest the house first
    for t in trails:
        w = text_w(t["name"], 13, "frauncesItalic600")
        segs = [seg for l in t["lines"] for length, seg in straight_runs(l, 14) if length >= w + 24]
        for seg in sorted(segs, key=lambda sg: math.hypot(point_at(sg)[0] - HX, point_at(sg)[1] - HY)):
            px_, py_ = point_at(seg)
            (x1, y1), (x2, y2) = seg[0], seg[-1]
            ang = math.degrees(math.atan2(y2 - y1, x2 - x1))
            ang = ang - 180 if ang > 90 else ang + 180 if ang < -90 else ang
            a = math.radians(ang)
            cx, cy = px_ + math.sin(a) * 9, py_ - math.cos(a) * 9
            b = rotated_box(cx, cy, w, 13, ang)
            if free(b, 2):
                text_boxes.append(b)
                hard_slants.append(slant_quad(cx, cy + 4, w, 13, ang))
                sv.append(f'<text class="lmn" font-size="13" fill="{TRAIL_GREEN}" stroke="#fff" text-anchor="middle" '
                          f'transform="translate({cx:.1f},{cy + 4:.1f}) rotate({ang:.1f})">{esc(t["name"])}</text>')
                break

    # landmark names. A park or campus big enough to hold its name has it in
    # the middle of what shows on screen (the biggest with their drawing over
    # the name); a building has it centred on itself; a place smaller than its
    # own name, or with no outline, has a dot and the name beside it.
    near = lambda lmk: math.hypot(*(a - b for a, b in zip(fr.xy(lmk["lat"], lmk["lon"]), (HX, HY))))
    here = lambda lmk: math.hypot((lmk["lat"] - lat) * 111000, (lmk["lon"] - lon) * 96000)
    pframe = core if kind == "wide" else fr
    marks, lm_items = [], []
    for lmk in LANDMARKS:
        x, y = fr.xy(lmk["lat"], lmk["lon"])
        rings = next((r for a, r in lm_areas if a is lmk), None)
        if rings and not (zone[0] < x < zone[2] and zone[1] < y < zone[3]):
            # an outline reaching into the frame from outside it
            if any(zone[0] + 20 < q[0] < zone[2] - 20 and zone[1] + 20 < q[1] < zone[3] - 20 for r in rings for q in r):
                marks.append(lmk)
        elif pframe.inside(*pframe.xy(lmk["lat"], lmk["lon"]), -40):
            marks.append(lmk)
        size = LM_SIZE[lmk["tier"]]
        it = dict(lmk=lmk, size=size, name=lmk.get("short") or lmk["name"], rings=rings, dot=False, lz=zone)
        if rings:
            e = it["extent"] = extent(rings)
            # a landmark in the strips beside the core (shown on wide windows
            # only), or a building on the line between, is named where it is
            if kind == "wide" and (e[2] < zone[0] or e[0] > zone[2] or e[2] - e[0] < 200 and (e[0] < zone[0] or e[2] > zone[2])):
                it["lz"] = (8, zone[1], fr.cw - 8, zone[3])
            lz = it["lz"]
            it["vis"] = v = (max(lz[0], e[0]), max(lz[1], e[1]), min(lz[2], e[2]), min(lz[3], e[3]))
            if v[2] - v[0] < 1 or v[3] - v[1] < 1:
                continue
            if v == e:
                it["at"] = centroid(rings)
            else:
                # the middle of what shows: average of the grid points inside it
                step = max(2, min(12, int(min(v[2] - v[0], v[3] - v[1]) / 5)))
                seen = [(gx, gy) for gy in range(int(v[1]), int(v[3]) + 1, step) for gx in range(int(v[0]), int(v[2]) + 1, step)
                        if any(point_in(gx, gy, r) for r in rings)]
                if not seen:
                    continue
                it["at"] = sum(p[0] for p in seen) / len(seen), sum(p[1] for p in seen) / len(seen)
            it["dot"] = min(e[2] - e[0], e[3] - e[1]) < size * 1.25
        elif lmk in marks and zone[0] < x < zone[2] and zone[1] < y < zone[3]:
            it["at"], it["dot"] = (x, y), True
        else:
            continue
        if here(lmk) < 25 and not rings:  # the listing itself
            continue
        # a dot under the page's controls
        if it["dot"] and corner and overlap((it["at"][0] - 4, it["at"][1] - 4, it["at"][0] + 4, it["at"][1] + 4), corner):
            continue
        lm_items.append(it)
    lm_items.sort(key=lambda it: (it["lmk"]["tier"], near(it["lmk"])))
    drawn = []  # the landmarks shown with their drawing, chosen below
    # where each building's name would like to be: street names stay out of
    # there when their street has anywhere else to carry them
    wish = []
    for it in lm_items:
        # an outline about the size of a name: a building, not a park others sit in
        it["small"] = bool(it["rings"]) and min(it["extent"][2] - it["extent"][0], it["extent"][3] - it["extent"][1]) < 70
        if it["small"]:
            lines = split_long(it["name"], 0) if " " in it["name"] and len(it["name"]) > 12 else [it["name"]]
            w2 = max(text_w(l, it["size"], "frauncesItalic600") for l in lines) / 2 + LM_PADX
            h2 = it["size"] * (0.94 + 1.2 * (len(lines) - 1)) / 2 + LM_PADY
            wish.append((it["at"][0] - w2, it["at"][1] - h2, it["at"][0] + w2, it["at"][1] + h2))

    # the freeways' paving, on an 8-unit grid: names and tags keep off it
    freeway = set()
    for run in by_class["motorway"]:
        for x, y in densify(run, 8) if len(run) > 1 else []:
            freeway.update((int((x + a) // 8), int((y + b) // 8)) for a in (-6, 0, 6) for b in (-6, 0, 6))

    def on_freeway(b):
        return any((i, j) in freeway for i in range(int(b[0] // 8), int(b[2] // 8) + 1) for j in range(int(b[1] // 8), int(b[3] // 8) + 1))

    # street names: along the straightest stretches, nearest the house first
    house_street = nearest_street(roads, lat, lon, 120)
    roads_to_label = []
    for name, r in named.items():
        major = r["cls"] in ("primary", "secondary")
        if r["cls"] == "residential" and name != house_street:
            continue
        dist = min(math.hypot(q[0] - HX, q[1] - HY) for run in r["runs"] for q in run)
        roads_to_label.append((0 if name == house_street else 1 if major else 2, dist, name, major))
    roads_to_label.sort()
    minors = 0
    street_labels = []

    def street_label(text, w, size, major, seg, f):
        px, py = point_at(seg, f)
        (x1, y1), (x2, y2) = seg[0], seg[-1]
        ang = math.degrees(math.atan2(y2 - y1, x2 - x1))
        ang = ang - 180 if ang > 90 else ang + 180 if ang < -90 else ang
        off = -(7.5 if major else 5.5)
        a = math.radians(ang)
        cx, cy = px - math.sin(a) * off, py + math.cos(a) * off
        return dict(box=rotated_box(cx, cy, w, size, ang), quad=slant_quad(cx, cy, w, size, ang), major=major, cx=cx, cy=cy, ang=ang, w=w, size=size,
                    svg=f'<text class="st{" maj" if major else ""}" font-size="{size}" text-anchor="middle" '
                        f'transform="translate({cx:.1f},{cy:.1f}) rotate({ang:.1f})">{esc(text)}</text>')

    def name_on_freeway(l):
        c, s = math.cos(math.radians(l["ang"])), math.sin(math.radians(l["ang"]))
        return any(on_freeway((l["cx"] + c * d, l["cy"] + s * d - 4) * 2) for d in (l["w"] * k / 8 for k in range(-4, 5)))

    for _, dist, name, major in roads_to_label:
        if not major and name != house_street:
            if minors >= (8 if kind == "wide" else 3):
                continue
        text = abbreviate(name)
        size = 12.5 if major else 10.5
        w = text_w(text, size, "inter500" if major else "inter300")
        runs = []
        for run in named[name]["runs"]:
            for length, seg in straight_runs(run):
                if length >= w + 30:
                    mx, my = point_at(seg)
                    runs.append((math.hypot(mx - HX, my - HY), seg))
        runs.sort(key=lambda r: r[0])
        placed_here = []
        # the middle of each stretch, then (to stay off a landmark) nearer its
        # ends; a street with nowhere else to go keeps the middle regardless
        tries = [(seg, 0.5, True) for _, seg in runs]
        tries += [(seg, f, True) for _, seg in runs for f in (0.35, 0.65, 0.2, 0.8)
                  if min(f, 1 - f) * math.hypot(seg[-1][0] - seg[0][0], seg[-1][1] - seg[0][1]) >= w / 2 + 8]
        tries += [(seg, 0.5, False) for _, seg in runs]
        for seg, f, clear in tries:
            if len(placed_here) >= (2 if major and kind == "wide" else 1):
                break
            l = street_label(text, w, size, major, seg, f)
            if any(math.hypot(l["cx"] - a, l["cy"] - b) < 450 for a, b in placed_here):
                continue
            if not free(l["box"], 2) or clear and (any(on_quad(q, l["quad"]) for q in wish) or name_on_freeway(l)):
                continue
            text_boxes.append(l["box"])
            placed_here.append((l["cx"], l["cy"]))
            # drawn per view (below): where a view's places land on a name, it
            # moves to another of its street's spots, or is left out
            street_labels.append(dict(l, keep=name == house_street, street=name, spots=[(text, w, size, major, seg, f) for seg, f, clear in tries if clear]))
        if placed_here and not major and name != house_street:
            minors += 1
    street_boxes = [l["box"] for l in street_labels]

    # water names
    for _, wname, p in sorted(water_lines, key=lambda w: -len(w[2])):
        if not wname or any(wname in s for s in sv + [l["svg"] for l in street_labels]):
            continue
        w = text_w(wname, 13, "frauncesItalic600")
        for length, seg in sorted(straight_runs(p, 14), key=lambda r: -r[0]):
            if length < w + 20:
                break
            px, py = point_at(seg)
            (x1, y1), (x2, y2) = seg[0], seg[-1]
            ang = math.degrees(math.atan2(y2 - y1, x2 - x1))
            ang = ang - 180 if ang > 90 else ang + 180 if ang < -90 else ang
            b = rotated_box(px, py - 9, w, 13, ang)
            if free(b, 2):
                text_boxes.append(b)
                hard_slants.append(slant_quad(px, py - 9, w, 13, ang))
                sv.append(f'<text class="wt" text-anchor="middle" transform="translate({px:.1f},{py - 9:.1f}) rotate({ang:.1f})">{esc(wname)}</text>')
                break

    # a landmark's name keeps off the house's own street name; another
    # street's it may land on, and that one then moves along its street
    hard_slants += [l["quad"] for l in street_labels if l["keep"]]
    soft_slants = [(l["quad"], 400 if l["major"] else 200) for l in street_labels if not l["keep"]]

    parks_m2 = park_areas(land)
    # the everyday places this view would like to show first: a landmark's
    # name shifts a little to leave their dots clear, but not far
    wanted = [(fr.xy(p["lat"], p["lon"]), 400 if p["key"] else 150)
              for p in pick_places(pois, roads, lat, lon, pframe, caps, parks_m2, marks) if p["rank"] < caps[p["cat"]]]
    def spots_for(it, dots_only=False):
        """Every usable spot for a landmark's name, nearest its place first."""
        lmk, size, at, lz = it["lmk"], it["size"], it["at"], it["lz"]
        breaks = [[it["name"]]] if len(it["name"]) <= 24 else []
        if " " in it["name"] and len(it["name"]) > 8:
            breaks.append(split_long(it["name"], 0))
        breaks = breaks or [[it["name"]]]
        rings, out = it["rings"], []

        def spot(lines, w, h, cx, cy, cost, **more):
            # cx, cy: middle of the letters (with the drawing, when there is one)
            b = (cx - w / 2 - LM_PADX, cy - h / 2 - LM_PADY, cx + w / 2 + LM_PADX, cy + h / 2 + LM_PADY)
            if b[0] >= lz[0] and b[1] >= lz[1] and b[2] <= lz[2] and b[3] <= lz[3]:
                out.append(dict(b=b, lines=lines, cx=cx, cy=cy, v=cost, **more))

        mid = ICONS.get(lmk.get("icon")) if lmk in drawn and lmk["tier"] == 2 and not dots_only else None
        if mid:
            # a building's drawing sits on the building, its name under it; on
            # a wide one it can go farther from the middle and still touch it
            for far in (48, 96):
                for k, lines in enumerate(breaks):
                    w, h = max(mid[0], max(text_w(l, size, "frauncesItalic600") for l in lines)), mid[1] + 2 + size * (0.94 + 1.2 * (len(lines) - 1))
                    for dy in range(-far, far + 1, 4):
                        for dx in range(-far, far + 1, 4):
                            x, y = at[0] + dx, at[1] + dy
                            if far == 48 or overlap((x - mid[0] / 2, y - mid[1] / 2, x + mid[0] / 2, y + mid[1] / 2), it["extent"], -2):
                                spot(lines, w, h, x, y + (h - mid[1]) / 2, LM_WEIGHT * (dx * dx + dy * dy + 45 * k) / 2, art=mid)
                with_mid, out[:] = keep(it, out), []
                if with_mid:
                    return with_mid
                if not rings:
                    break
        dims = [(lines, max(text_w(l, size, "frauncesItalic600") for l in lines), size * (0.94 + 1.2 * (len(lines) - 1))) for lines in breaks]
        if not dots_only and not it["dot"]:
            v = it["vis"]
            vw, vh = v[2] - v[0], v[3] - v[1]
            around = [r for o in lm_items if o is not it and o["rings"] and not o["small"] and o["lmk"]["kind"] == lmk["kind"] for r in o["rings"]]
            icon = ICONS.get(lmk.get("icon")) if lmk in drawn and lmk["tier"] == 1 else None
            with_art = []
            pull = 0.3 * min(1, 60 / min(vw, vh))
            for art in ((icon, None) if icon else (None,)):
                for k, (lines, tw, th) in enumerate(dims):
                    w, h = (max(tw, art[0]), th + art[1] + 5) if art else (tw, th)
                    if vw < w * 1.15 or vh < h * (1.3 if art else 2):
                        continue
                    for gy in range(int(v[1]), int(v[3]) + 1, 6):
                        for gx in range(int(v[0] - w / 4), int(v[2] + w / 4) + 1, 6 if vw < 500 else 12):
                            # how much of the name lies off the place, of 15 points
                            # (spilling onto the park round it counts half)
                            out_ = [p for p in ((gx + w / 2 * i, gy + h / 2 * j) for i in (-1, -.5, 0, .5, 1) for j in (-1, 0, 1)) if not any(point_in(*p, r) for r in rings)]
                            off = sum(0.5 if any(point_in(*p, r) for r in around) else 1 for p in out_)
                            if off <= 5:
                                d = 1.5 * off + pull * math.hypot(gx - at[0], gy - at[1])
                                spot(lines, w, h, gx, gy, LM_WEIGHT * (d * d + 45 * k), art=art)
                if art:
                    with_art, out[:] = keep(it, out), []
            if with_art:  # the name alone only if nothing holds the drawing too
                return with_art + [dict(s, v=s["v"] + 3000, base=s["base"] + 3000) for s in keep(it, out, 100)]
            if not out:
                for k, (lines, w, h) in enumerate(dims):
                    for dy in range(-int(h / 2) - 33, int(h / 2) + 34, 3):
                        for dx in range(-int(w / 2) - 33, int(w / 2) + 34, 3):
                            cx, cy = at[0] + dx, at[1] + dy
                            d = gap_to(at, (cx - w / 2, cy - h / 2, cx + w / 2, cy + h / 2)) + 0.3 * math.hypot(dx, dy)
                            if d <= LM_REACH:
                                spot(lines, w, h, cx, cy, LM_WEIGHT * (d * d + 45 * k))
        else:
            # beside its dot, level with it if it can be; failing that above or
            # below; failing that farther off, with a line to the dot
            for k, (lines, w, h) in enumerate(dims):
                for g in (9.5, 12, 15, 18, 25, 38, 56):
                    far = g > 18
                    for sx in (1, -1):
                        for dy in ((0, -15, 15, -30, 30) if far else (0, -3, 3, -6, 6, -9, 9)):
                            cx, cy = at[0] + sx * (g + w / 2), at[1] + dy
                            spot(lines, w, h, cx, cy, LM_WEIGHT * (g * g + dy * dy + 25 * k), far=far)
                    for sy in (1, -1):
                        for dx in (0, -w / 4, w / 4, -w / 2, w / 2):
                            e = g - 2
                            spot(lines, w, h, at[0] + dx, at[1] + sy * (e + h / 2), LM_WEIGHT * (e * e + 60 + abs(dx) / 4 + 25 * k), far=far)
            for s in out:
                inner = (s["b"][0] + LM_PADX, s["b"][1] + LM_PADY, s["b"][2] - LM_PADX, s["b"][3] - LM_PADY)
                if s["far"]:
                    s["ln"] = (*at, min(max(at[0], inner[0] - 2), inner[2] + 2), min(max(at[1], inner[1] - 1), inner[3] + 1))
        return keep(it, out)

    def keep(it, spots, most=400):
        """The cheapest spots that cover nothing they must not, with the cost
        of what they would cover that they may."""
        ok = []
        for s in sorted(spots, key=lambda s: s["v"]):
            b, ln = s["b"], s.get("ln")
            if any(overlap(b, f, 1) for f in fixed + shield_boxes) or any(on_quad(b, q) for q in hard_slants):
                continue
            if any(o is not it and overlap(b, (o["at"][0] - 6, o["at"][1] - 6, o["at"][0] + 6, o["at"][1] + 6)) for o in lm_items if o["dot"]):
                continue
            if ln and any(crosses(ln, f) for f in fixed + shield_boxes):
                continue
            v = s["v"] + sum(c for q, c in soft_slants if on_quad(b, q)) + (600 if on_freeway(b) else 0)
            for o in lm_items:  # nor another landmark's building
                if o is not it and not o["dot"] and o["small"] and overlap(b, o["extent"]) and any(on_ring(b, r, extent([r])) for r in o["rings"]):
                    v += 80 if o["lmk"]["kind"] == "park" else 500
            s["base"] = v
            s["v"] = v + sum(pen for (x, y), pen in wanted if b[0] - 6 < x < b[2] + 6 and b[1] - 6 < y < b[3] + 6)
            ok.append(s)
            if len(ok) >= most:
                break
        return sorted(ok, key=lambda s: s["v"])

    if kind == "wide":
        # Which landmarks get their drawing: MAX_ART at most, none where other
        # names crowd it, and none without room (a campus just showing a
        # corner). What is always on screen comes first, then by level, then by
        # distance in half-mile steps (the Menil, a few blocks off, before the
        # Museum of Fine Arts, over a mile), then the least crowded.
        half_mile = 804.7 * fr.k / 111000
        drawn = [it["lmk"] for it in lm_items if it["lmk"].get("icon")]
        can = []
        for it in lm_items:
            if it["lmk"] not in drawn:
                continue
            spots = spots_for(it)
            b = next((s["b"] for s in spots if s.get("art")), None)
            if b:
                others = [o["at"] for o in lm_items if o is not it] + [q for q, _ in wanted]
                n = sum(1 for q in others if gap_to(q, b) < ART_NEAR)
                if n <= ART_BUSY:
                    d = near(it["lmk"])
                    can.append((not zone[0] < it["at"][0] < zone[2], it["lmk"]["tier"], int(d / half_mile), n, d, it, spots))
        can = sorted(can, key=lambda c: c[:5])[:MAX_ART]
        drawn = [c[5]["lmk"] for c in can]
        for *_, it, spots in can:
            it["ready"], it["dot"] = spots, False
    placed_lm, n_dot = [], 0
    for it in lm_items:
        # one after another first, most important first, so that each has a
        # spot that works; what finds none near its place gets a dot and a line
        for dots_only in (False, True):
            if it["dot"] and dots_only:
                break
            if dots_only:
                it["dot"] = True
            it["c"] = it.pop("ready", None) or spots_for(it, dots_only)
            it["pick"] = next((s for s in it["c"] if not any(clash(s, o["pick"]) for o in placed_lm)), None)
            if it["pick"]:
                break
        if not it["pick"]:
            continue
        if it["dot"] and it["lz"] is zone:
            if n_dot >= caps["landmark"]:
                continue
            n_dot += 1
        placed_lm.append(it)
    lm_items = placed_lm
    arrange(lm_items)
    dot_box = lambda p, r=6: (p[0] - r, p[1] - r, p[0] + r, p[1] + r)
    lm_dots = [dot_box(it["at"]) for it in lm_items if it["dot"]]

    def landmark_svg(it):
        lmk, s, size = it["lmk"], it["pick"], it["size"]
        col = LM_KIND[lmk["kind"]][0]
        href = maps_link(lmk["name"], {}, lmk["lat"], lmk["lon"], roads)
        g = [f'<a class="lm-pl" href="{esc(href)}" target="_blank" rel="noopener" style="--c:{col}">']
        top = s["b"][1] + LM_PADY
        if it["dot"]:
            (x, y), ln = it["at"], s.get("ln")
            if ln:
                g.append(f'<line x1="{x:.1f}" y1="{y:.1f}" x2="{ln[2]:.1f}" y2="{ln[3]:.1f}" stroke="{col}" stroke-width="1.3"/>')
            g.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="4.8" fill="{col}" stroke="#fff" stroke-width="1.5"/>')
        if s.get("art"):
            w, h, src = s["art"]
            g.append(f'<image href="{src}" x="{s["cx"] - w / 2:.1f}" y="{top:.1f}" width="{w:g}" height="{h:g}"/>')
            top += h + (5 if lmk["tier"] == 1 else 2)
        spans = "".join(f'<tspan x="{s["cx"]:.1f}" y="{top + size * 0.74 + i * size * 1.2:.1f}">{esc(l)}</tspan>' for i, l in enumerate(s["lines"]))
        g.append(f'<text class="lmn" font-size="{size}" text-anchor="middle" fill="{col}" stroke="#fff">{spans}</text></a>')
        return "".join(g)

    # places: the nearest of each everyday kind, round the landmarks. The
    # computer map lays them out twice, as two views the page switches
    # between: the highlights, and every restaurant, cafe and bar.
    house_street_boxes = [l["box"] for l in street_labels if l["keep"]]

    def line_w(i, d):
        w = text_w(d["lines"][i], FS, "inter500" if d.get("key") else "inter300")
        if i == len(d["lines"]) - 1 and d["hint"]:
            w += 4 + text_w(d["hint"], HS, "frauncesItalic600")
        return w

    def leader(d, b):
        cx, cy = min(max(d["x"], b[0]), b[2]), min(max(d["y"], b[1]), b[3])
        return (d["x"], d["y"], cx, cy)

    def on_label(px, py, l, pad=4):
        """True when a point lies on a street name, measured along its own
        slant (the upright box round a slanted name is mostly empty)."""
        a = math.radians(l["ang"])
        dx, dy = px - l["cx"], py - l["cy"]
        along = dx * math.cos(a) + dy * math.sin(a)
        across = -dx * math.sin(a) + dy * math.cos(a) + l["size"] * 0.35
        return abs(along) < l["w"] / 2 + pad and abs(across) < l["size"] / 2 + pad

    def tag_spots(d, others):
        """Every usable spot for a tag, nearest its dot first: not over the
        house, a name along the house's street, or another place's dot. One
        over a street name, a freeway or a landmark's building costs extra."""
        out = []
        dot = (d["x"], d["y"])
        for gap in (8, 15, 25, 38, 56):
            for n, sd in enumerate(("E", "W", "NE", "SE", "NW", "SW", "N", "S")):
                b = box_for(*dot, d["w"], d["h"], sd, gap)
                if not in_zone(b) or any(overlap(b, f, 4) for f in fixed):
                    continue
                if any(overlap(b, f, 2) for f in plain_boxes) or any(overlap(b, f, 1) for f in house_street_boxes):
                    continue
                if any(overlap(b, o) for o in others) or any(overlap(b, o) for o in lm_dots):
                    continue
                ln = leader(d, b)
                if any(crosses(ln, f) for f in fixed):
                    continue
                far = max(0, math.hypot(ln[2] - ln[0], ln[3] - ln[1]) - 8)
                cost = far * far + n / 2 + (1200 if on_freeway(b) else 0)
                cost += sum(120 if l["major"] else 60 for l in street_labels if overlap(b, l["box"]) and on_quad(b, l["quad"]))
                for it in lm_items:
                    if it["small"] and it["lmk"]["kind"] != "park" and overlap(b, it["extent"]) and any(on_ring(b, r, extent([r])) for r in it["rings"]):
                        cost += 150
                out.append(dict(b=(b[0] - 2, b[1] - 2, b[2] + 2, b[3] + 2), box=b, ln=ln, v=cost))
        return sorted(out, key=lambda s: s["v"])

    plain_boxes = [b for b in text_boxes if b not in street_boxes]  # highway signs, trail and water names
    covered = set()  # street names a landmark's took the place of

    def lay(caps_v, cat_of, every, settle=False):
        """One view's places: (svg under the text, svg of the text, places
        labelled, food places counted). With every, each place of the view
        that got no label is still drawn, as a bare dot."""
        base_boxes = list(text_boxes)
        lm_boxes = [it["pick"]["b"] for it in lm_items]
        text_boxes.extend(lm_boxes)
        places = pick_places(pois, roads, lat, lon, pframe, caps_v, parks_m2, marks, cat_of)
        dots = []
        for p in places:
            x, y = fr.xy(p["lat"], p["lon"])
            dots.append(dict(p, x=x, y=y, lines=split_long(p["name"])))
        crowd = lambda d: -sum(1 for o in dots if math.hypot(o["x"] - d["x"], o["y"] - d["y"]) < 90)
        placed, leaders, placed_dots = [], [], []
        kept = {cat: 0 for cat in caps_v}
        # nearest of each kind first, then the spares in the order they rank
        for d in sorted(dots, key=lambda d: (d["cat"] != "grocery", not d.get("key"), d["rank"], d["d"] > 1500, crowd(d))):
            if kept[d["cat"]] >= caps_v[d["cat"]]:
                continue
            if corner and overlap((d["x"] - 6, d["y"] - 6, d["x"] + 6, d["y"] + 6), corner):
                continue
            if any(overlap((d["x"] - 6, d["y"] - 6, d["x"] + 6, d["y"] + 6), q) for q in [q["box"] for q in placed] + lm_boxes):
                continue  # its dot would sit under a label already drawn
            w = max(line_w(i, d) for i in range(len(d["lines"]))) + PADX * 2
            h = LH * len(d["lines"]) + 5
            d["w"], d["h"] = w, h
            near_dots = [dot_box((o["x"], o["y"])) for o in dots
                         if o is not d and (o["rank"] < caps_v[o["cat"]] or any(o is q_ for q_ in placed_dots))]
            best = None
            for s in tag_spots(d, near_dots):
                if any(overlap(s["box"], q["box"], 4) for q in placed):
                    continue
                # nor across another label, nor a landmark's name
                if any(crosses(s["ln"], f) for f in [q["box"] for q in placed] + lm_boxes):
                    continue
                if any(crosses(l, s["box"]) or seg_cross(s["ln"], l) for l in leaders):
                    continue
                if any(overlap(s["box"], f, 2) for f in lm_boxes):
                    continue
                best = s
                break
            if best is None:
                continue  # no room: the next nearest of its kind gets a turn
            placed.append(dict(d, box=best["box"], spot=best))
            placed_dots.append(d)
            leaders.append(best["ln"])
            kept[d["cat"]] += 1
        if settle:
            # what is on the map is settled: now the landmarks' names and the
            # tags shift together to where everything sits closest
            for it in lm_items:
                off = [dot_box((o["x"], o["y"])) for o in placed_dots]
                fits = [s for s in it["c"] if not any(overlap(s["b"], o) for o in off)]
                for s in {id(s): s for s in fits + [it["pick"]]}.values():
                    s["v"] = s["base"]
                it["c"] = sorted(fits, key=lambda s: s["v"])
            for q in placed:
                q["c"] = tag_spots(q, [dot_box((o["x"], o["y"])) for o in placed_dots if (o["x"], o["y"]) != (q["x"], q["y"])])
                q["pick"] = q["spot"]
            arrange(lm_items + placed)
            for q in placed:
                q["box"] = q["pick"]["box"]
            leaders = [q["pick"]["ln"] for q in placed]
            for b in lm_boxes:
                text_boxes.remove(b)
            lm_boxes = [it["pick"]["b"] for it in lm_items]
            text_boxes.extend(lm_boxes)
            covered.update(n for n, l in enumerate(street_labels) if not l["keep"] and any(on_quad(b, l["quad"]) for b in lm_boxes))
        # A place wins over a street name its label, dot or leader lands on;
        # that street's other label (or its neighbours) still name it.
        hidden = set(covered)
        steps = [i / 8 for i in range(1, 8)]
        for n, l in enumerate(street_labels):
            if n in covered:
                text_boxes.remove(l["box"])
            if n in covered:
                continue
            if l["keep"] and not (any(on_label(q["x"], q["y"], l) for q in placed)
                                  and any(o is not l and o["street"] == l["street"] and m not in hidden for m, o in enumerate(street_labels))):
                continue  # the house's own street stays named; a copy with a dot on it can move
            if (any(overlap(l["box"], q["box"]) and on_quad((q["box"][0] - 2, q["box"][1] - 2, q["box"][2] + 2, q["box"][3] + 2), l["quad"]) for q in placed) or any(on_label(q["x"], q["y"], l) for q in placed)
                    or any(on_label(x1 + (x2 - x1) * t, y1 + (y2 - y1) * t, l, 1) for x1, y1, x2, y2 in leaders for t in steps)):
                hidden.add(n)
                text_boxes.remove(l["box"])
        under, text = [], []
        for q in placed:
            if q["cat"] == "grocery":
                g = store_outline(q, stores) or (FOOTPRINTS and footprint_at(q["lat"], q["lon"]))
                if g:
                    under.append(f'<path d="{path_d([fr.xy(p["lat"], p["lon"]) for p in g], True)}" fill="#CFE5E1" stroke="#7FB3AB" stroke-width="1.2" stroke-linejoin="round"/>')
            elif q["cat"] == "school" and FOOTPRINTS:
                g = footprint_at(q["lat"], q["lon"])
                if g:
                    under.append(f'<path d="{path_d([fr.xy(p["lat"], p["lon"]) for p in g], True)}" fill="#DFE6F1" stroke="#AEBFD9" stroke-width="1.2" stroke-linejoin="round"/>')
        n_all = 0
        if every:
            got = {(round(q["lat"], 6), round(q["lon"], 6)) for q in placed}
            seen = set()
            for e in pois:
                t = e.get("tags", {})
                c = cat_of(t)
                if not c or (e.get("type"), e.get("id")) in seen:
                    continue
                seen.add((e.get("type"), e.get("id")))
                la, lo = (e["lat"], e["lon"]) if "lat" in e else (e["center"]["lat"], e["center"]["lon"])
                if not pframe.inside(*pframe.xy(la, lo)) or math.hypot((la - lat) * 111000, (lo - lon) * 96000) < 25:
                    continue
                n_all += 1
                if (round(la, 6), round(lo, 6)) not in got:
                    x, y = fr.xy(la, lo)
                    if any(overlap(dot_box((x, y), 5), b) for b in lm_boxes):
                        continue  # it would peek out from behind a landmark's icon or name
                    under.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="4" fill="{CATS[c[0]]}" stroke="#fff" stroke-width="1.2"/>')
        for q in placed:
            b, x, y, col = q["box"], q["x"], q["y"], CATS[q["cat"]]
            cx, cy = min(max(x, b[0]), b[2]), min(max(y, b[1]), b[3])
            key = q.get("key")
            g = [f'<a class="lm-pl{" key" if key else ""}" href="{esc(q["href"])}" target="_blank" rel="noopener" style="--c:{col}">']
            if math.hypot(cx - x, cy - y) > 4:
                g.append(f'<line x1="{x:.1f}" y1="{y:.1f}" x2="{cx:.1f}" y2="{cy:.1f}" stroke="{col}" stroke-width="{1.6 if key else 1.3}"/>')
            g.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{5.8 if key else 4.8}" fill="{col}" stroke="#fff" stroke-width="1.5"/>')
            edge = f'stroke="{col}" stroke-width="1.6"' if key else 'stroke="#6a6a6a" stroke-width="1"'
            g.append(f'<g transform="translate({b[0]:.1f},{b[1]:.1f})"><rect x=".8" y=".8" width="{b[2] - b[0] - 1.6:.1f}" height="{b[3] - b[1] - 1.6:.1f}" fill="#fff" {edge}/>')
            for i, line in enumerate(q["lines"]):
                hint = f'<tspan class="hint" dx="4">{esc(q["hint"])}</tspan>' if q["hint"] and i == len(q["lines"]) - 1 else ""
                g.append(f'<text class="pl{" key" if key else ""}" x="{PADX}" y="{2.5 + LH * i + LH * 0.74:.1f}">{esc(line)}{hint}</text>')
            g.append("</g></a>")
            text_boxes.append(b)
            text.append("".join(g))
        # neighbourhood names, wherever they fit, under the rest
        if kind == "wide":
            for e in pois:
                t = e.get("tags", {})
                if not t.get("place"):
                    continue
                x, y = fr.xy(e["lat"], e["lon"])
                w = text_w(t["name"], 25, "frauncesItalic600")
                if math.hypot(x - HX, y - HY) <= 120:
                    continue
                for dy in (0, 12, -12, 24, -24, 36, -36, 48, -48):  # a neighbourhood is wide: its name can step off a freeway
                    b = (x - w / 2, y + dy - 22, x + w / 2, y + dy + 6)
                    if not on_freeway(b) and free(b, 6) and not any(overlap(b, (o["x"] - 8, o["y"] - 8, o["x"] + 8, o["y"] + 8)) for o in placed_dots):
                        text_boxes.append(b)
                        text.insert(0, f'<text class="nb" x="{x:.1f}" y="{y + dy:.1f}" text-anchor="middle">{esc(t["name"])}</text>')
                        break
        shown = [l for n, l in enumerate(street_labels) if n not in hidden]
        marks_here = [dot_box((o["x"], o["y"]), 7) for o in placed_dots] + lm_dots
        for n in sorted(hidden):
            l = street_labels[n]
            for s in l["spots"]:
                a = street_label(*s)
                if (not free(a["box"], 2) or name_on_freeway(a) or any(math.hypot(a["cx"] - o["cx"], a["cy"] - o["cy"]) < 450 for o in shown if o["street"] == l["street"])
                        or any(on_quad(q, a["quad"]) for q in marks_here)
                        or any(on_label(x1 + (x2 - x1) * t, y1 + (y2 - y1) * t, a, 1) for x1, y1, x2, y2 in leaders for t in steps)):
                    continue
                text_boxes.append(a["box"])
                shown.append(dict(a, street=l["street"]))
                break
        streets = [l["svg"] for l in shown]
        text_boxes[:] = base_boxes  # the next view starts from the same map
        return under, streets + text, len(placed), n_all

    views = [("hl", lay(caps, category, False, settle=True))]
    if kind == "wide":
        views.append(("food", lay(CAPS_FOOD, food_category, True)))
    wrap = (lambda name, parts: f'<g class="lm-v lm-v-{name}">{"".join(parts)}</g>') if kind == "wide" else (lambda name, parts: "".join(parts))
    m.extend(wrap(name, v[0]) for name, v in views)
    m.extend(sv)
    m.extend(landmark_svg(it) for it in lm_items)
    m.extend(wrap(name, v[1]) for name, v in views)
    if kind == "wide":
        m.append(edge_layers(fr.cw, fr.ch))
    # the house, linked to its listing
    m.append(f'<a class="lm-home" href="{esc(listing["url"])}" target="_blank" rel="noopener" aria-label="{esc(address)} on Compass">')
    lx = house_label[0] + 10 if house_label[0] > HX else house_label[2] - 10 if house_label[2] < HX else HX
    m.append(f'<line x1="{HX:.1f}" y1="{HY:.1f}" x2="{lx:.1f}" y2="{house_label[3] - 3:.1f}" stroke="#000" stroke-width="2"/>')
    m.append(f'<circle cx="{HX:.1f}" cy="{HY:.1f}" r="14.5" fill="#fff" stroke="#000" stroke-width="1.5"/><circle cx="{HX:.1f}" cy="{HY:.1f}" r="9" fill="#000"/>')
    m.append(f'<g transform="translate({house_label[0]:.1f},{house_label[1]:.1f})"><rect width="{hw:.1f}" height="{hh}" fill="#000"/><text class="hl" x="12" y="18.8">{esc(address)}</text></g></a>')
    if kind == "tall":
        mile = fr.k / 69.05
        half = 0.5 * mile
        bar = f'M0 0v7h{half:.1f}v-7M{half / 2:.1f} 3v4'
        m.append(f'<g transform="translate(22,{fr.ch - 38})"><path d="{bar}" fill="none" stroke="#fff" stroke-width="5" stroke-linecap="square"/><path d="{bar}" fill="none" stroke="#1d1d1d" stroke-width="1.5"/>'
                 f'<text class="sc" x="0" y="23">0</text><text class="sc" x="{half / 2:.1f}" y="23" text-anchor="middle">¼ mile</text><text class="sc" x="{half:.1f}" y="23" text-anchor="middle">½ mile</text></g>')
        m.append(f'<text class="sc" x="{fr.cw - 12}" y="{fr.ch - 10}" text-anchor="end">© OpenStreetMap</text>')
    n_food = views[1][1][3] if len(views) > 1 else 0
    # the page sizes its scale bar from data-mile (map units per mile) and
    # labels its switch from data-food
    attrs = f' preserveAspectRatio="xMidYMid slice" data-mile="{fr.k / 69.05:.2f}" data-food="{n_food}"' if kind == "wide" else ""
    svg = (f'<svg class="lm-{kind}"{attrs} xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {fr.cw} {fr.ch}" role="img" '
           f'aria-label="Map of the streets around {esc(address)} with nearby parks, schools, restaurants, coffee and grocery">{"".join(m)}</svg>')
    return svg, fr, views[0][1][2], n_food


def build(listing, lat, lon, cache=None):
    # v2: the places fetch takes in fast food, for the food & drink view
    hit = cache / f"v3-{lat:.5f},{lon:.5f}.json" if cache else None
    if hit and hit.exists():
        data = tuple(json.loads(hit.read_text(encoding="utf-8")))
        if len(data) == 3:  # cached before store buildings were drawn
            data = (*data, fetch_stores(lat, lon))
            hit.write_text(json.dumps(data), encoding="utf-8")
        if len(data) == 4:  # cached before trails were drawn
            data = (*data, fetch_trails(lat, lon))
            hit.write_text(json.dumps(data), encoding="utf-8")
    else:
        data = fetch(lat, lon)
        if hit:
            hit.write_text(json.dumps(data), encoding="utf-8")
    global FOOTPRINTS
    FOOTPRINTS = load_footprints(lat, lon, cache)
    wide, fr, n_wide, n_food = draw(listing, data, lat, lon, "wide")
    tall, _, n_tall, _ = draw(listing, data, lat, lon, "tall")
    # Tall enough that the core fits across the window, never more than 0.8x
    # its drawn size; the sides crop away on narrower windows.
    size = f".lm .lm-wide{{height:min({fr.ch * 0.8:.0f}px,{fr.ch / (CORE_W * 1.04) * 100:.2f}vw)}}"
    # Laid over the map's bottom-left corner by the page (the map keeps its
    # places out of it): a scale bar the page sizes to the drawn map, and the
    # switch between the highlights and every restaurant, cafe and bar.
    controls = ('<div class="lm-ctl"><div class="lm-scale" aria-hidden="true"><svg height="30"><g transform="translate(1,2)">'
                '<path class="h" stroke="#fff" stroke-width="5"/><path class="b" stroke="#1d1d1d" stroke-width="1.5"/>'
                '<text class="t0" y="24">0</text><text class="t1" y="24" text-anchor="middle">\u00bc</text>'
                '<text class="t2" y="24" text-anchor="middle">\u00bd mile</text></g></svg></div>')
    if n_food:
        controls += ('<div class="lm-switch" role="group" aria-label="Places shown on the map">'
                     '<button type="button" data-view="hl" aria-pressed="true">Highlights</button>'
                     f'<button type="button" data-view="food" aria-pressed="false">All food &amp; drink ({n_food})</button></div>')
    controls += "</div>"
    html = (f"<style>{CSS}{size}</style>\n"
            f'<div class="lm">{wide}{tall}{controls}<span class="lm-credit">© OpenStreetMap</span></div>\n')
    return html, n_wide, n_tall, n_food


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--rebuild", action="store_true", help="redraw every map, even those drawn by this very code")
    ap.add_argument("--only", help="just this listing (page slug)")
    ap.add_argument("--cache", type=pathlib.Path, help="keep the raw OpenStreetMap data here and reuse it, for redrawing while tuning")
    args = ap.parse_args()
    listings = json.loads((ROOT / "listings.json").read_text(encoding="utf-8"))
    geo = json.loads((ROOT / "geo.json").read_text(encoding="utf-8"))
    # Hand fixes for Compass's mistakes (see render-listings.py): a corrected
    # address renames the page, a corrected point moves the map.
    cpath = ROOT / "corrections.json"
    corrections = json.loads(cpath.read_text(encoding="utf-8")) if cpath.exists() else {}
    OUT_DIR.mkdir(exist_ok=True)
    if args.cache:
        args.cache.mkdir(parents=True, exist_ok=True)
    keep = set()
    failed = 0
    for l in listings:
        fix = corrections.get(geo_key(l.get("url", "")) or "")
        if isinstance(fix, dict):
            for field in ("address", "area"):
                if isinstance(fix.get(field), str):
                    l[field] = fix[field]
            if isinstance(fix.get("geo"), list) and len(fix["geo"]) == 2:
                geo[geo_key(l["url"])] = fix["geo"]
        if not l.get("address"):
            continue
        slug = slug_of(l["address"])
        keep.add(f"{slug}.html")
        if args.only and slug != args.only:
            continue
        out = OUT_DIR / f"{slug}.html"
        ll = geo.get(geo_key(l.get("url", "")) or "")
        if not ll:
            log(f"{slug}: no coordinates in geo.json yet; "
                + ("keeping the saved map" if out.exists() else "page goes without a map"))
            continue
        lon, lat = ll
        stamp = stamp_of(lat, lon)
        if out.exists() and not args.rebuild and stamp in out.read_text(encoding="utf-8")[:200]:
            continue  # drawn by this very code, for this very spot, already
        try:
            html, nw, nt, nf = build(l, lat, lon, args.cache)
        except Exception as e:  # one listing's map must not cost the others theirs
            failed += 1
            log(f"{slug}: map failed ({e}); page goes without a map until the next run")
            continue
        # a failed redraw (above) leaves the old map up, to be tried again next run
        out.write_text(stamp + "\n" + html, encoding="utf-8", newline="\n")
        log(f"{slug}: map drawn, {nw} places on the computer map ({nf} food & drink), {nt} on the phone map, {len(html) // 1024} KB")
    if not args.only:
        for f in OUT_DIR.glob("*.html"):
            if f.name not in keep:
                f.unlink()
                log(f"{f.stem}: listing gone, map removed")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
