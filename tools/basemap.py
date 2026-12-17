"""Build basemap.json: the geometry the homepage map is drawn on.

A rounded rectangle labelled "610" is not a map of Houston. What makes the
city legible at a glance is the real shape of the Loop, the spokes coming off
it - I-10, 45, 59/69, 288, 290 and the tollways - and the water: Buffalo Bayou
running through downtown and the Ship Channel widening out to the east. This
fetches all of that from the Census Bureau's TIGERweb service, projects it
into the map's frame, clips it, simplifies it, and writes the result as
ready-made SVG path strings.

Roads come out in four tiers rather than one, because a single grey weight for
every road is what makes a drawing look like a diagram. 610 is heaviest, the
interstates and US highways next, then the tollways, then the state highways
that break up the ground in between.

The Loop is also emitted as a closed ring, not just a line. That is what lets
the page wash the inside of it with a tint - the map's whole point is that
the work is concentrated in there.

Run by hand, not in CI. Freeways do not move, so the output is committed and
the daily workflow just reads it.

basemap.json also carries the frame bounds and viewBox, and is the single
source of truth for both: tools/render-listings.py projects its dots using
the frame recorded here, so the geometry and the dots cannot drift out of
register. Change a bound below and re-run this, or the two disagree.

TIGER/Line is US Census work product and therefore public domain - no API
key, no attribution requirement, no terms that a commercial tile provider
would attach.

Stdlib only.

Usage:
    python tools/basemap.py
    python tools/basemap.py --dry-run
"""

import argparse
import json
import math
import pathlib
import time
import urllib.error
import urllib.parse
import urllib.request

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent

# ── The frame ──────────────────────────────────────────────────────────────
# Cropped tight around 610, which fills about 60% of the width here. A wider
# frame leaves the Loop as a small shape in a lot of empty land and the map
# stops being about the thing it is meant to be about; much tighter and the
# spokes have no room to read as spokes. The far suburbs fall out either way -
# Katy, Manvel and Clear Lake are each a good half-hour past the edge, and
# widening the box to hold them would squeeze the inner loop into a smudge.
# render-listings.py reads these back out of basemap.json.
# The north/south bounds are cropped tighter than the east/west ones so the
# frame comes out about 1.4:1. Two of these now sit on the page where one
# photo used to, and at the natural 1.25:1 they ate more of the scroll than
# the rows they belong to. This costs no listings at all - the nearest one to
# an edge is still comfortably inside - and 610 keeps a couple of miles of
# margin top and bottom.
MAP_WEST, MAP_EAST = -95.545, -95.215
MAP_SOUTH, MAP_NORTH = 29.652, 29.856
MAP_W = 340

TIGERWEB = "https://tigerweb.geo.census.gov/arcgis/rest/services/TIGERweb"
ROADS = (f"{TIGERWEB}/Transportation/MapServer", 2)      # Primary Roads
ARTERIALS = (f"{TIGERWEB}/Transportation/MapServer", 4)  # Secondary Roads
WATER_LINES = (f"{TIGERWEB}/Hydro/MapServer", 0)         # Linear Hydrography
WATER_AREAS = (f"{TIGERWEB}/Hydro/MapServer", 1)         # Areal Hydrography

# The bayous themselves come from OpenStreetMap, which has each one as a
# continuous centreline. TIGER's linear hydrography has gaps exactly where
# the water matters most - Buffalo Bayou through River Oaks and Allen Parkway
# exists there only as a lake polygon, so it was drawn as that polygon's
# outline: two jagged banks a unit apart that read as a sawtooth once zoomed.
# TIGER stays as the fallback when Overpass is down.
OVERPASS = [
    "https://overpass-api.de/api/interpreter",
    "https://overpass.private.coffee/api/interpreter",
    "https://overpass.kumi.systems/api/interpreter",
]
OSM_BAYOUS = {"Buffalo Bayou", "White Oak Bayou", "Little White Oak Bayou",
              "Brays Bayou", "Sims Bayou", "Greens Bayou", "Hunting Bayou",
              "Halls Bayou", "Carpenters Bayou", "Keegans Bayou",
              "Berry Bayou", "Vince Bayou"}
# The two that carry the city's shape get a heavier line.
MAJOR_BAYOUS = {"Buffalo Bayou", "White Oak Bayou", "Brays Bayou"}

USER_AGENT = "Mozilla/5.0 (compatible; mikespear.com basemap build)"
TIMEOUT = 120

# TIGER splits one physical freeway across many names, so 610 arrives as
# "I- 610" plus each of its four named sides.
LOOP_NAMES = {"i- 610", "w loop fwy", "n loop fwy", "s loop fwy", "e loop fwy"}

# Anything whose name carries one of these is a tollway or a state spur, drawn
# lighter than the free freeways. Matching on tokens rather than an exhaustive
# list of names means a road TIGER renames next year still lands somewhere
# sensible instead of vanishing.
TOLL_TOKENS = ("toll", "pkwy", "beltway", "loop 8", "spur",
               "hwy 99", "hwy 249", "hwy 6")

# HOV lanes, access roads and bridge decks are separate features that trace
# the freeway they belong to. Drawn, they just thicken lines by a random
# amount depending on how TIGER happened to split that stretch.
SKIP_TOKENS = ("hov", "acc", "brg", "ramp")

# The bayous a Houstonian would recognise. TIGER's linear hydrography in this
# frame is 1,197 features, almost all of them unnamed drainage ditches; drawing
# them all would bury the roads under blue lint.
BAYOUS = ("buffalo byu", "white oak byu", "little white oak byu",
          "little whiteoak byu", "brays byu", "sims byu", "greens byu",
          "hunting byu", "halls byu", "carpenters byu")

# Areal water worth drawing is the wide stuff - the Ship Channel and the lower
# bayous, which TIGER files as river/stream polygons.
WATER_AREA_CLASSES = {"H3010", "H3020"}

# H2030 is "lake or pond", which in Houston means 1,700 subdivision retention
# ponds - but it is also, unnamed and unremarked, how TIGER stores Buffalo
# Bayou for the eleven miles from Memorial Park through River Oaks and Allen
# Parkway to downtown, picking up again as a named river polygon exactly where
# this one ends. Excluding the class outright put an eight-mile hole in the
# most recognisable water in the city.
#
# Size tells them apart with room to spare: that polygon is 11.4 miles across
# and the next largest pond anywhere near downtown is 0.09 miles, so anything
# reaching more than about a mile and a half is a waterway, not a pond.
WATER_AREA_MIN_SPAN = 25.0

# With OSM's centreline drawing Buffalo Bayou, that lake polygon is only
# worth keeping where the water is genuinely wide: from the Turning Basin
# east, where it becomes the Ship Channel. West of here it is a channel a
# unit or two across, and its outline is the sawtooth OSM replaced.
SHIP_CHANNEL_WEST = -95.30

# Douglas-Peucker tolerance in SVG units. The map zooms to 4x, where a unit
# is about six screen pixels: at the old 0.7 every curve became a chain of
# visible straight segments with corners between them. 0.2 keeps the error
# around a pixel at full zoom. Only the bayous are drawn as curves: TIGER
# draws each freeway as several overlapping lines (one per carriageway,
# plus ramps), and curving those made every interchange wobble.
SIMPLIFY = 0.2
WATER_SIMPLIFY = 0.2
# How far outside the frame a vertex may sit before the line is cut. A little
# slack keeps roads bleeding past the edge instead of stopping short of it.
BLEED = 6.0

# The Loop ring is rebuilt as one radius per angular step around its middle.
# 610 is convex enough for that to trace it faithfully, and it turns 17
# overlapping TIGER fragments into a single closed shape that can be filled.
RING_STEPS = 240

MID_LAT_COS = math.cos(math.radians((MAP_SOUTH + MAP_NORTH) / 2))
MAP_H = round(MAP_W * (MAP_NORTH - MAP_SOUTH)
              / ((MAP_EAST - MAP_WEST) * MID_LAT_COS))


def project(lon: float, lat: float) -> tuple[float, float]:
    x = (lon - MAP_WEST) / (MAP_EAST - MAP_WEST) * MAP_W
    y = (MAP_NORTH - lat) / (MAP_NORTH - MAP_SOUTH) * MAP_H
    return x, y


def runs_inside(points: list) -> list[list]:
    """Split a projected line into the stretches that fall within the frame.

    Dropping whole features that poke outside would lose I-10 entirely; this
    keeps the part that shows and cuts the rest.
    """
    runs, current = [], []
    for x, y in points:
        if -BLEED <= x <= MAP_W + BLEED and -BLEED <= y <= MAP_H + BLEED:
            current.append((x, y))
        else:
            if len(current) > 1:
                runs.append(current)
            current = []
    if len(current) > 1:
        runs.append(current)
    return runs


def simplify(points: list, tolerance: float) -> list:
    """Douglas-Peucker, iteratively - TIGER lines are long enough to blow the
    recursion limit on a bad day."""
    if len(points) < 3:
        return points
    keep = [False] * len(points)
    keep[0] = keep[-1] = True
    stack = [(0, len(points) - 1)]
    while stack:
        start, end = stack.pop()
        x1, y1 = points[start]
        x2, y2 = points[end]
        dx, dy = x2 - x1, y2 - y1
        span = math.hypot(dx, dy)
        worst, index = 0.0, start
        for i in range(start + 1, end):
            x, y = points[i]
            if span:
                gap = abs(dy * x - dx * y + x2 * y1 - y2 * x1) / span
            else:
                gap = math.hypot(x - x1, y - y1)
            if gap > worst:
                worst, index = gap, i
        if worst > tolerance:
            keep[index] = True
            stack.append((start, index))
            stack.append((index, end))
    return [p for p, k in zip(points, keep) if k]


def fetch(service: tuple[str, int], fields: str) -> list[dict]:
    """Every feature of one layer intersecting the frame, as GeoJSON."""
    base, layer = service
    envelope = {
        "xmin": MAP_WEST - 0.05, "ymin": MAP_SOUTH - 0.05,
        "xmax": MAP_EAST + 0.05, "ymax": MAP_NORTH + 0.05,
        "spatialReference": {"wkid": 4326},
    }
    query = urllib.parse.urlencode({
        "geometry": json.dumps(envelope),
        "geometryType": "esriGeometryEnvelope",
        "inSR": "4326",
        "spatialRel": "esriSpatialRelIntersects",
        "where": "1=1",
        "outFields": fields,
        "returnGeometry": "true",
        "outSR": "4326",
        "resultRecordCount": "6000",
        "f": "geojson",
    })
    url = f"{base}/{layer}/query?{query}"
    request = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(request, timeout=TIMEOUT) as response:
        payload = json.loads(response.read().decode("utf-8"))
    if "error" in payload:
        raise RuntimeError(payload["error"].get("message", "TIGERweb error"))
    return payload.get("features", [])


def lines_of(feature: dict) -> list[list]:
    """Every ring or line in one GeoJSON feature, flattened."""
    geometry = feature.get("geometry") or {}
    kind = geometry.get("type")
    coordinates = geometry.get("coordinates") or []
    if kind == "LineString":
        return [coordinates]
    if kind == "MultiLineString":
        return coordinates
    if kind == "Polygon":
        return coordinates
    if kind == "MultiPolygon":
        return [ring for polygon in coordinates for ring in polygon]
    return []


def collect(features: list[dict], keep, tolerance: float) -> list[list]:
    """Project, clip and simplify every line of every feature `keep` accepts.

    `keep` is handed the whole feature, not just its properties, because the
    areal water filter has to ask how big something is and TIGER will not say.
    """
    runs = []
    for feature in features:
        if not keep(feature):
            continue
        for line in lines_of(feature):
            projected = [project(float(c[0]), float(c[1])) for c in line]
            for run in runs_inside(projected):
                runs.append(simplify(run, tolerance))
    return runs


def clip_east(ring: list, x0: float) -> list:
    """One closed ring cut to the part east of x = x0 (Sutherland-Hodgman
    against a single vertical edge)."""
    out = []
    for i, cur in enumerate(ring):
        prev = ring[i - 1]
        inside_cur, inside_prev = cur[0] >= x0, prev[0] >= x0
        if inside_cur != inside_prev:
            t = (x0 - prev[0]) / (cur[0] - prev[0])
            out.append((x0, prev[1] + t * (cur[1] - prev[1])))
        if inside_cur:
            out.append(cur)
    return out


def span_of(feature: dict) -> float:
    """The diagonal of a feature's projected bounding box, in SVG units."""
    points = [project(float(c[0]), float(c[1]))
              for line in lines_of(feature) for c in line]
    if not points:
        return 0.0
    xs = [x for x, _ in points]
    ys = [y for _, y in points]
    return math.hypot(max(xs) - min(xs), max(ys) - min(ys))


def loop_ring(vertices: list) -> list:
    """The 610 fragments rebuilt as one closed ring around their middle.

    TIGER hands back the Loop as seventeen overlapping pieces under five
    different names, which cannot be filled and which stack up into a lumpy
    line where the pieces double back over each other. Every point on 610 is
    visible from the middle of it, so sweeping around the centre and taking
    the outermost vertex in each angular step traces the real thing and closes
    it. `--dry-run` reports how far the result strays from the raw geometry.
    """
    centre_x = sum(x for x, _ in vertices) / len(vertices)
    centre_y = sum(y for _, y in vertices) / len(vertices)

    reach: list[float] = [0.0] * RING_STEPS
    for x, y in vertices:
        dx, dy = x - centre_x, y - centre_y
        step = int((math.atan2(dy, dx) + math.pi) / (2 * math.pi) * RING_STEPS)
        step = min(step, RING_STEPS - 1)
        reach[step] = max(reach[step], math.hypot(dx, dy))

    # A step with nothing in it would collapse the ring to its centre. Carry
    # the last real reading across the gap instead.
    if not any(reach):
        return []
    for _ in range(2):
        for i in range(RING_STEPS):
            if not reach[i]:
                reach[i] = reach[i - 1] or reach[(i + 1) % RING_STEPS]

    # One pass of neighbour averaging, to keep a single outlying vertex from
    # putting a spike in an otherwise smooth stretch of freeway.
    smoothed = [(reach[i - 1] + 2 * reach[i] + reach[(i + 1) % RING_STEPS]) / 4
                for i in range(RING_STEPS)]

    ring = []
    for i, radius in enumerate(smoothed):
        angle = (i + 0.5) / RING_STEPS * 2 * math.pi - math.pi
        ring.append((centre_x + radius * math.cos(angle),
                     centre_y + radius * math.sin(angle)))
    return ring


def ring_error(ring: list, vertices: list) -> float:
    """Worst distance from a real 610 vertex to the rebuilt ring, in units.

    Measured against the ring's segments, not its corner points: the ring is
    sampled every few units, so comparing to the nearest corner would report
    that spacing as error even for a perfect trace.
    """
    segments = list(zip(ring, ring[1:] + ring[:1]))
    worst = 0.0
    for x, y in vertices:
        near = min(point_to_segment(x, y, *a, *b) for a, b in segments)
        worst = max(worst, near)
    return worst


def point_to_segment(x: float, y: float, x1: float, y1: float,
                     x2: float, y2: float) -> float:
    dx, dy = x2 - x1, y2 - y1
    span = dx * dx + dy * dy
    if not span:
        return math.hypot(x - x1, y - y1)
    along = max(0.0, min(1.0, ((x - x1) * dx + (y - y1) * dy) / span))
    return math.hypot(x - (x1 + along * dx), y - (y1 + along * dy))


# TIGER draws one freeway many times over: a line per carriageway, and again
# for every route that shares the road (US 59, I-69 and "Southwest Fwy" are
# the same pavement). Stacked, they drew as a thick smear that split apart
# at every interchange into stubs and splayed ends. merge_parallel() keeps
# one line for each stretch of road: a line is dropped wherever it runs
# within MERGE_NEAR units of one already kept, heading the same way. A road
# crossing another is heading a different way, so it is never cut there.
MERGE_NEAR = 1.2          # about 110 m - wider than any carriageway split
MERGE_HEADING = 30.0      # degrees; closer to parallel than this is the same road
MERGE_MIN = 3.0           # a leftover shorter than this is a ramp stub
MERGE_STEP = 0.25
# A merged line can stop a little short of the road it joins - the copy it
# gave way to was the one that reached the junction. Any loose end within
# SNAP_REACH of another road is drawn on to meet it.
SNAP_REACH = 4.0


def densify(run: list) -> list:
    """The run with points every MERGE_STEP units, so coverage is checked
    along the line and not just at the vertices TIGER happened to store."""
    out = [run[0]]
    for a, b in zip(run, run[1:]):
        n = max(1, int(math.dist(a, b) / MERGE_STEP))
        out.extend((a[0] + (b[0] - a[0]) * k / n, a[1] + (b[1] - a[1]) * k / n)
                   for k in range(1, n + 1))
    return out


def run_length(run: list) -> float:
    return sum(math.dist(a, b) for a, b in zip(run, run[1:]))


class Drawn:
    """Segments already on the map, bucketed so a nearby search stays cheap."""
    CELL = 2.0

    def __init__(self):
        self.cells: dict = {}

    def add(self, run: list) -> None:
        for a, b in zip(run, run[1:]):
            for x, y in (a, b):
                key = (int(x // self.CELL), int(y // self.CELL))
                self.cells.setdefault(key, []).append((a, b))

    def covers(self, x: float, y: float, heading: float) -> bool:
        cx, cy = int(x // self.CELL), int(y // self.CELL)
        for dx in (-1, 0, 1):
            for dy in (-1, 0, 1):
                for a, b in self.cells.get((cx + dx, cy + dy), ()):
                    if point_to_segment(x, y, *a, *b) > MERGE_NEAR:
                        continue
                    other = math.atan2(b[1] - a[1], b[0] - a[0])
                    off = abs((heading - other + math.pi / 2) % math.pi - math.pi / 2)
                    if off < math.radians(MERGE_HEADING):
                        return True
        return False


def merge_parallel(runs: list[list], drawn: Drawn) -> list[list]:
    """The parts of `runs` not already drawn, longest lines first.

    A kept piece takes one point either side of where it leaves and rejoins
    the road it was running beside, so the two stay joined instead of
    leaving a gap at every merge.
    """
    kept = []
    for run in sorted((densify(r) for r in runs if len(r) > 1),
                      key=run_length, reverse=True):
        pieces, piece = [], []
        for i, (x, y) in enumerate(run):
            a, b = run[max(0, i - 2)], run[min(len(run) - 1, i + 2)]
            heading = math.atan2(b[1] - a[1], b[0] - a[0])
            if not drawn.covers(x, y, heading):
                if not piece and i > 0:
                    piece.append(run[i - 1])
                piece.append((x, y))
            elif piece:
                piece.append((x, y))
                pieces.append(piece)
                piece = []
        if piece:
            pieces.append(piece)
        for piece in pieces:
            if run_length(piece) >= MERGE_MIN:
                drawn.add(piece)
                kept.append(piece)
    return kept


def nearest_on(x: float, y: float, segments) -> tuple[float, tuple]:
    """(distance, point) of the closest spot on any of `segments`."""
    best = (math.inf, (x, y))
    for (x1, y1), (x2, y2) in segments:
        dx, dy = x2 - x1, y2 - y1
        span = dx * dx + dy * dy
        t = 0.0 if span == 0 else max(0.0, min(1.0, ((x - x1) * dx + (y - y1) * dy) / span))
        px, py = x1 + t * dx, y1 + t * dy
        d = math.hypot(x - px, y - py)
        if d < best[0]:
            best = (d, (px, py))
    return best


def join_ends(runs: list[list], others: list[list]) -> list[list]:
    """Extend each loose end of `runs` onto the nearest other road within
    SNAP_REACH, so a merged freeway meets its junction instead of stopping
    a few hundred metres short. An end already touching a road is left be,
    and a run never snaps to itself."""
    everything = runs + others
    out = []
    for index, run in enumerate(runs):
        run = list(run)
        for end in (0, -1):
            x, y = run[end]
            segments = [(a, b) for j, other in enumerate(everything) if j != index
                        for a, b in zip(other, other[1:])]
            dist, point = nearest_on(x, y, segments)
            if 0.3 < dist <= SNAP_REACH:
                if end == 0:
                    run.insert(0, point)
                else:
                    run.append(point)
        out.append(run)
    return out


def to_path(runs: list[list], close: bool = False, smooth: bool = False) -> str:
    """SVG path data. One decimal is a third of a pixel at display size.

    With `smooth`, each run is drawn as a Catmull-Rom curve through its
    points (as cubic Beziers), so a meander or an interchange ramp bends
    instead of turning a corner at every vertex the simplifier kept. The
    curve passes through every kept point, so it never strays from the line
    by more than the simplifier already allowed.
    """
    def fmt(x: float, y: float) -> str:
        return f"{x:.1f},{y:.1f}"

    def rel(x: float, y: float) -> str:
        # Relative offsets, rounded against the rounded pen position so the
        # error never accumulates along a long line. Most are a single digit
        # and a decimal, which is what keeps a curve through every vertex
        # from tripling the byte count.
        return f"{x:.1f},{y:.1f}".replace("-0.0", "0.0").replace(".0,", ",").removesuffix(".0")

    out = []
    for run in runs:
        if len(run) < 2:
            continue
        if not smooth or len(run) < 3:
            out.append("M" + " ".join(fmt(x, y) for x, y in run)
                       + ("Z" if close else ""))
            continue
        pen = (round(run[0][0], 1), round(run[0][1], 1))
        parts = ["M" + fmt(*pen) + "c"]
        for i in range(len(run) - 1):
            p0 = run[i - 1] if i > 0 else run[i]
            p1, p2 = run[i], run[i + 1]
            p3 = run[i + 2] if i + 2 < len(run) else p2
            c1 = (p1[0] + (p2[0] - p0[0]) / 6, p1[1] + (p2[1] - p0[1]) / 6)
            c2 = (p2[0] - (p3[0] - p1[0]) / 6, p2[1] - (p3[1] - p1[1]) / 6)
            end = (round(p2[0], 1), round(p2[1], 1))
            seg = " ".join(rel(px - pen[0], py - pen[1]) for px, py in (c1, c2, end))
            parts.append((" " if i else "") + seg)
            pen = end
        out.append("".join(parts) + ("Z" if close else ""))
    return "".join(out)


def overpass(query: str) -> dict:
    """One Overpass query, trying each mirror in turn."""
    last = None
    # The public mirrors refuse bursts with a busy page instead of JSON, so
    # a second lap after a pause usually gets through.
    for url in OVERPASS + OVERPASS:
        if last is not None and url == OVERPASS[0]:
            time.sleep(30)
        data = urllib.parse.urlencode({"data": query}).encode()
        request = urllib.request.Request(url, data=data,
                                         headers={"User-Agent": USER_AGENT})
        try:
            with urllib.request.urlopen(request, timeout=TIMEOUT) as response:
                return json.loads(response.read().decode("utf-8"))
        except (urllib.error.URLError, TimeoutError, json.JSONDecodeError,
                OSError) as exc:
            last = exc
    raise RuntimeError(f"Overpass unavailable: {last}")


def chain(ways: list[list]) -> list[list]:
    """Join OSM ways that meet end to end into longer lines.

    A bayou arrives as a dozen ways split wherever someone edited it. Drawn
    as they are, each join is a place the curve restarts and can kink;
    joined, the smoothing runs straight through.
    """
    lines = [list(w) for w in ways if len(w) > 1]
    joined = True
    while joined:
        joined = False
        for i in range(len(lines)):
            for j in range(len(lines)):
                if i == j or not lines[i] or not lines[j]:
                    continue
                a, b = lines[i], lines[j]
                if a[-1] == b[0]:
                    lines[i] = a + b[1:]
                elif a[-1] == b[-1]:
                    lines[i] = a + b[-2::-1]
                elif a[0] == b[-1]:
                    lines[i] = b + a[1:]
                elif a[0] == b[0]:
                    lines[i] = b[::-1] + a[1:]
                else:
                    continue
                lines[j] = []
                joined = True
        lines = [line for line in lines if line]
    return lines


def osm_bayous(saved: str | None = None) -> tuple[list[list], list[list]]:
    """(major, minor) bayou centrelines from OSM, projected, clipped and
    simplified. `saved` is an Overpass JSON answer kept from an earlier run,
    for when the public servers are down - the bayous rarely move."""
    south, west = MAP_SOUTH - 0.05, MAP_WEST - 0.05
    north, east = MAP_NORTH + 0.05, MAP_EAST + 0.05
    if saved:
        payload = json.loads(pathlib.Path(saved).read_text(encoding="utf-8"))
    else:
        payload = overpass(
            f'[out:json][timeout:90];way["waterway"~"^(river|stream|canal)$"]'
            f'["name"~"Bayou"]({south},{west},{north},{east});out geom;')
    by_name: dict = {}
    for element in payload.get("elements", []):
        name = (element.get("tags") or {}).get("name")
        if name in OSM_BAYOUS and element.get("geometry"):
            by_name.setdefault(name, []).append(
                [(round(g["lon"], 7), round(g["lat"], 7)) for g in element["geometry"]])
    major, minor = [], []
    for name, ways in by_name.items():
        for line in chain(ways):
            projected = [project(lon, lat) for lon, lat in line]
            for run in runs_inside(projected):
                (major if name in MAJOR_BAYOUS else minor).append(
                    simplify(run, WATER_SIMPLIFY))
    if not major:
        raise RuntimeError("OSM returned no major bayous")
    return major, minor


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--out", default=str(REPO_ROOT / "basemap.json"))
    parser.add_argument("--osm-json", help="build the bayous from a saved "
                        "Overpass answer instead of querying Overpass")
    parser.add_argument("--dry-run", action="store_true",
                        help="report sizes without writing the file")
    args = parser.parse_args()

    roads = fetch(ROADS, "NAME")
    print(f"TIGERweb returned {len(roads)} primary road feature(s).")
    if not roads:
        raise SystemExit("No road geometry came back; refusing to write an "
                         "empty basemap.")

    def named(feature: dict) -> str:
        return ((feature.get("properties") or {}).get("NAME") or "").lower()

    def drivable(feature: dict) -> bool:
        return not any(token in named(feature) for token in SKIP_TOKENS)

    def is_loop(feature: dict) -> bool:
        return drivable(feature) and named(feature) in LOOP_NAMES

    def is_toll(feature: dict) -> bool:
        name = named(feature)
        return (drivable(feature) and name not in LOOP_NAMES
                and any(token in name for token in TOLL_TOKENS))

    def is_freeway(feature: dict) -> bool:
        return (drivable(feature) and named(feature) not in LOOP_NAMES
                and not is_toll(feature))

    # The ring is built from unclipped, unsimplified vertices: clipping first
    # would open a gap in the ring wherever the frame cut it, and the ring has
    # to close to be fillable.
    loop_vertices = [project(float(c[0]), float(c[1]))
                     for feature in roads if is_loop(feature)
                     for line in lines_of(feature) for c in line]
    if not loop_vertices:
        raise SystemExit("No 610 geometry found; TIGER's naming has changed "
                         "and LOOP_NAMES needs updating.")
    ring = loop_ring(loop_vertices)
    if len(ring) < 3:
        raise SystemExit("The 610 ring came out degenerate.")
    print(f"  610 ring: {len(ring)} points from {len(loop_vertices)} vertices, "
          f"worst stray {ring_error(ring, loop_vertices):.2f} units")

    loops = collect(roads, is_loop, SIMPLIFY)
    # One line per stretch of road (see merge_parallel): 610 first, so a
    # freeway running alongside it gives way, then freeways, then tollways.
    # Simplified after merging, so the merge works on TIGER's own detail.
    drawn = Drawn()
    for run in loops:
        drawn.add(densify(run))
    freeways = [simplify(run, SIMPLIFY)
                for run in merge_parallel(collect(roads, is_freeway, 0), drawn)]
    tollways = [simplify(run, SIMPLIFY)
                for run in merge_parallel(collect(roads, is_toll, 0), drawn)]
    freeways = join_ends(freeways, loops + tollways)
    tollways = join_ends(tollways, loops + freeways)

    # State highways and spurs - Old Spanish Trail, Wayside, Hwy 3. Not many,
    # but they break up the empty ground between the freeways, which is most
    # of what separates a map from a diagram of one.
    try:
        arterials = collect(fetch(ARTERIALS, "NAME"), drivable, SIMPLIFY)
    except (urllib.error.URLError, TimeoutError, RuntimeError,
            json.JSONDecodeError, OSError) as exc:
        print(f"WARNING: no secondary roads ({exc}).")
        arterials = []

    # Water is a nicety, not a requirement: if the Hydro service is down the
    # map is still a map, so this does not take the build with it.
    water_lines, water_areas, water_major = [], [], []
    osm_ok = False
    try:
        water_major, water_lines = osm_bayous(args.osm_json)
        osm_ok = True
        print(f"OSM returned {len(water_major)} major and {len(water_lines)} "
              "minor bayou line(s).")
    except (RuntimeError, OSError) as exc:
        print(f"WARNING: no OSM bayous ({exc}); falling back to TIGER lines.")
    try:
        lines = fetch(WATER_LINES, "NAME,MTFCC")
        areas = fetch(WATER_AREAS, "NAME,MTFCC")
        print(f"TIGERweb returned {len(lines)} water line(s) and "
              f"{len(areas)} water area(s).")
        def is_bayou(feature: dict) -> bool:
            return named(feature) in BAYOUS

        def is_open_water(feature: dict) -> bool:
            mtfcc = (feature.get("properties") or {}).get("MTFCC")
            # With OSM's centreline for Buffalo Bayou, the unclassed lake
            # polygon TIGER uses for it is no longer needed - and its outline
            # is the sawtooth this whole change is about.
            return (mtfcc in WATER_AREA_CLASSES
                    or span_of(feature) >= WATER_AREA_MIN_SPAN)

        if not osm_ok:
            water_lines = collect(lines, is_bayou, WATER_SIMPLIFY)
        if osm_ok:
            # Classed river polygons as they are; the size-kept ones only
            # east of the Turning Basin.
            classed = [f for f in areas if is_open_water(f)
                       and (f.get("properties") or {}).get("MTFCC") in WATER_AREA_CLASSES]
            sized = [f for f in areas if is_open_water(f) and f not in classed]
            x0, _ = project(SHIP_CHANNEL_WEST, MAP_NORTH)
            water_areas = collect(classed, lambda f: True, WATER_SIMPLIFY)
            for feature in sized:
                for line in lines_of(feature):
                    cut = clip_east([project(float(c[0]), float(c[1]))
                                      for c in line], x0)
                    for run in runs_inside(cut):
                        if len(run) > 2:
                            water_areas.append(simplify(run, WATER_SIMPLIFY))
        else:
            water_areas = collect(areas, is_open_water, WATER_SIMPLIFY)

        # Worth reporting: these are the polygons kept purely because of their
        # size, so if the threshold ever starts letting ponds through, this is
        # the line that says so.
        big = sorted(
            ((span_of(f), (f.get("properties") or {}).get("NAME") or "unnamed")
             for f in areas
             if (f.get("properties") or {}).get("MTFCC") not in WATER_AREA_CLASSES
             and span_of(f) >= WATER_AREA_MIN_SPAN), reverse=True)
        listed = ", ".join(f"{name} ({span:.0f}u)" for span, name in big)
        print(f"  {len(big)} unclassed water polygon(s) kept on size"
              + (f": {listed}" if big else ""))
    except (urllib.error.URLError, TimeoutError, RuntimeError,
            json.JSONDecodeError, OSError) as exc:
        print(f"WARNING: no water geometry ({exc}); drawing roads only.")

    basemap = {
        "frame": {"west": MAP_WEST, "east": MAP_EAST,
                  "south": MAP_SOUTH, "north": MAP_NORTH},
        "viewBox": [MAP_W, MAP_H],
        "source": ("US Census Bureau TIGER/Line (public domain); bayous "
                   "\u00a9 OpenStreetMap contributors (ODbL)"),
        # The Loop twice over. The line drawn on the map is TIGER's own
        # geometry, kinks and all, because the rebuilt ring is smooth enough
        # to look sketched when you stroke it. The ring is only ever the fill
        # underneath, where a unit or two of give never shows.
        "loop": to_path(loops),
        "loopFill": to_path([ring], close=True),
        "freeways": to_path(freeways),
        "tollways": to_path(tollways),
        "arterials": to_path(arterials),
        "waterMajor": to_path(water_major, smooth=True),
        "water": to_path(water_lines, smooth=True),
        "waterArea": to_path(water_areas, close=True),
    }
    body = json.dumps(basemap, indent=2) + "\n"

    for key in ("loop", "loopFill", "freeways", "tollways", "arterials",
                "waterMajor", "water", "waterArea"):
        print(f"  {key:>10}: {len(basemap[key]):6,} bytes")
    print(f"  viewBox 0 0 {MAP_W} {MAP_H}")

    if args.dry_run:
        print("(dry run - nothing written)")
        return

    out = pathlib.Path(args.out)
    out.write_text(body, encoding="utf-8", newline="\n")
    print(f"Wrote {out.name} ({len(body):,} bytes)")


if __name__ == "__main__":
    main()
