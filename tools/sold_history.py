"""Dress the rendered sold section in every sale since 2006.

render-listings.py draws the sold map from sold.json, which only reaches back
a year or two. This adds the long history from sold-history.json on top of
that drawing, as a post-pass over the section it rendered:

- one dot per address ever sold (a white core in a black ring), drawn under
  the recent-sale circles, which stay for row hover but only show when lit;
- up to fifteen SOLD tags for the opening sequence in index.html, picked from
  the newest sales inside the opening frame (Montrose at 3.2x);
- the legend becomes the all-time count, the "outside this view" note goes
  (it counted only the rows, and next to an all-time count it misleads), the
  map's own hover discs go (hundreds of dots pile the targets up and the wrong
  one lights; rows still light their dot), and the HAR row is reworded.

The opening sequence and the dot styles live in index.html's script and CSS;
everything here is markup. Kept apart from render-listings.py so that file
still reads as "the page from the scraped data", and this as the one layer
that is not scraped.
"""
import hashlib
import json
import math
import pathlib
import re

Z0, C0 = 3.2, (156.0, 128.0)   # the opening frame; index.html uses the same
N_TAGS = 15
# The legend's second key: click it and the map shows only sales from this
# year on (older dots carry class "old"; index.html does the hiding).
RECENT_FROM = 2020
# The tag drawing, in map units before the opening's 1/sqrt(Z0) scale.
W, H, R, P, PW = 27, 10.5, 1.4, 2.8, 2.0


def load(path: pathlib.Path) -> list:
    """[(lon, lat, year), ...], or [] if the file is missing or malformed."""
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
        return [(float(lon), float(lat), int(yr)) for lon, lat, yr in data["points"]]
    except (OSError, ValueError, KeyError, TypeError) as exc:
        print(f"WARNING: {path.name} unusable ({exc}); the sold map shows recent sales only.")
        return []


def absorb(path: pathlib.Path, history: list, sales: list, geo: dict,
           geo_key, year: int) -> list:
    """Add any scraped sale the history doesn't have yet, and save the file.

    sold.json only ever holds Compass's newest sales, so a sale drops out of it
    once enough newer ones close. Folding each one into the history the first
    time it is seen keeps its dot for good. The scrape carries no closing date,
    so the year is the year it was first seen - normally the year it closed.

    Which sales are already in is kept by address, in the file's "seen" list
    (short hashes: the file holds no addresses on purpose). Distance alone
    can't tell: the house next door, or another unit in the building, can be
    as close as the few metres two geocoders disagree by. Distance only
    settles the first run, before there is a list, when a sale within ~30 m
    of a point from the last couple of years is taken to be that point.
    """
    if not history:
        return history
    text = path.read_text(encoding="utf-8")
    before = json.loads(text).get("seen")
    seen = list(before or [])
    unclaimed = [h for h in history if h[2] >= year - 2] if before is None else []
    added = []
    for sale in sales:
        key = geo_key(sale.get("url", "")) or ""
        point = geo.get(key)
        if not (isinstance(point, list) and len(point) == 2):
            continue
        mark = hashlib.sha1(key.lower().encode()).hexdigest()[:10]
        if mark in seen:
            continue
        seen.append(mark)
        lon, lat = round(float(point[0]), 5), round(float(point[1]), 5)
        near = [h for h in unclaimed if abs(lon - h[0]) < 3e-4 and abs(lat - h[1]) < 3e-4]
        if near:   # each point stands for one sale only
            unclaimed.remove(min(near, key=lambda h: math.hypot(lon - h[0], lat - h[1])))
            continue
        added.append((lon, lat, year))
    if seen == before:
        return history
    history = history + added
    head = text[:text.index('"points": [')]
    body = ",\n".join(f"    [{lon}, {lat}, {yr}]" for lon, lat, yr in history)
    path.write_text(f'{head}"points": [\n{body}\n  ],\n  "seen": {json.dumps(seen)}\n}}\n',
                    encoding="utf-8", newline="\n")
    print(f"sold-history.json: added {len(added)} new sale(s).")
    return history


def decorate(sec: str, history: list, frame) -> str:
    """The sold section with the history layered in. Returns it unchanged if
    there is no history or no map to add it to."""
    if not history or '<svg class="map"' not in sec or '<circle class="map-sold' not in sec:
        return sec
    VW, VH = frame.width, frame.height
    recent = [(h, float(x), float(y), "is-off" in c) for c, h, x, y in re.findall(
        r'<circle class="map-sold([^"]*)" data-home="([^"]+)"[^>]*? cx="([-\d.]+)" cy="([-\d.]+)"', sec)]
    row_order = re.findall(r'<a class="row" data-home="([^"]+)"', sec)

    hist = []
    for lon, lat, yr in history:
        x, y = frame.project(lon, lat)
        if 2 < x < VW - 2 and 2 < y < VH - 2:
            hist.append((x, y, yr))
    # A recent sale is already drawn; its history twin would double the dot.
    pts = [p for p in hist
           if all(math.hypot(p[0] - rx, p[1] - ry) > 0.4 for _, rx, ry, _ in recent)]
    # The recent sales get a dot too (off-map ones included, so a row's reveal
    # still finds one).
    allpts = [(x, y, ("hist", x, y), yr) for x, y, yr in pts] + [(rx, ry, h, 9999) for h, rx, ry, _ in recent]
    # Homes, not dots: condo units in one building share a dot but each count.
    total = len(hist) + sum(1 for _, rx, ry, off in recent if not off and
                            all(math.hypot(x - rx, y - ry) > 0.4 for x, y, _ in hist))
    since = min(yr for *_, yr in history)
    # The same count, for sales from RECENT_FROM on (the recent rows all are).
    recent_total = sum(1 for *_, yr in hist if yr >= RECENT_FROM) + total - len(hist)

    # The opening tags: the newest sales in view, the rows' own first, then the
    # history newest-first. They may overlap; skip only one that would bury
    # more than about half of another.
    bw, bh = VW / Z0, VH / Z0
    bx, by = C0[0] - bw / 2, C0[1] - bh / 2
    s0 = 1 / math.sqrt(Z0)
    inb = lambda x, y: bx + 10 < x < bx + bw - 10 and by + 16 < y < by + bh - 4
    on = {h: (x, y) for h, x, y, off in recent if not off and inb(x, y)}
    cands = [(h, *on[h]) for h in [h for h in row_order if h in on] + [h for h in on if h not in row_order]]
    cands += [(("hist", x, y), x, y) for x, y, yr in sorted(pts, key=lambda p: (-p[2], p[1])) if inb(x, y)]
    first = []
    for h, x, y in cands:
        if all(abs(x - p[1]) > 11 or abs(y - p[2]) > 5 for p in first):
            first.append((h, x, y))
        if len(first) == N_TAGS:
            break
    fidx = {h: i for i, (h, *_) in enumerate(first)}

    x0, x1, y1 = -W / 2, W / 2, -P
    y0 = y1 - H
    tag_d = (f"M0,0 L{-PW},{y1} L{x0 + R},{y1} Q{x0},{y1} {x0},{y1 - R} L{x0},{y0 + R} "
             f"Q{x0},{y0} {x0 + R},{y0} L{x1 - R},{y0} Q{x1},{y0} {x1},{y0 + R} L{x1},{y1 - R} "
             f"Q{x1},{y1} {x1 - R},{y1} L{PW},{y1} Z")
    allpts.sort(key=lambda p: p[1])
    dots = "".join(
        f'<g class="hd{" old" if yr < RECENT_FROM else ""}" data-x="{x:.1f}" data-y="{y:.1f}"' + (f' data-first="{fidx[h]}"' if h in fidx else "") +
        f'><path class="o" d="M{x:.1f},{y:.1f}h0"/><path class="f" d="M{x:.1f},{y:.1f}h0"/></g>'
        for x, y, h, yr in allpts)
    tags = "".join(
        f'<g class="map-tag-pos" data-i="{i}" data-x="{x:.1f}" transform="translate({x:.1f},{y:.1f}) scale({s0:.3f})"><g class="map-tag">'
        f'<path class="bx" d="{tag_d}"/><text x="0" y="{y0 + H / 2 + 0.35:.2f}">SOLD</text></g></g>'
        for i, (h, x, y) in enumerate(first))
    indent = re.search(r'\n( *)<circle class="map-sold', sec).group(1)
    layer = (f'<g class="map-history" aria-hidden="true">{dots}</g>\n'
             f'{indent}<g class="map-tags" aria-hidden="true">{tags}</g>\n{indent}')
    at = sec.index('<circle class="map-sold')
    sec = sec[:at] + layer + sec[at:]

    sec = re.sub(r'\n *<circle class="map-hit"[^>]*/>', '', sec)
    sec = re.sub(r'showing \d+ recent sales?\.', f'showing {total} sales since {since}.', sec)
    # Two keys side by side, each a button that filters the dots.
    sec = re.sub(r'<p class="map-legend"><span class="map-key"><i class="map-dot is-sold"></i>[^<]*</span>',
                 f'<p class="map-legend is-filter">'
                 f'<button type="button" class="map-key" data-since="{since}" aria-pressed="true"><i class="map-dot is-sold"></i>{total} sales since {since}</button>'
                 f'<button type="button" class="map-key" data-since="{RECENT_FROM}" aria-pressed="false"><i class="map-dot is-sold"></i>{recent_total} sales since {RECENT_FROM}</button>',
                 sec)
    sec = re.sub(r'<span class="map-off">[^<]*</span>', "", sec)
    sec = re.sub(r'<span class="row-main">and \d+ more recently sold</span>',
                 '<span class="row-main">Browse past sales</span>', sec)
    return sec
