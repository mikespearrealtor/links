"""Write a page for every current listing, at /homes/<address>/.

Each page is tools/listing-page.html filled in from listings.json:

  * the photos the scraper mirrors into listing-photos/ (the hero fades
    through all of them; the next four sit beside the facts),
  * price, beds, baths, square feet and stories,
  * the next open house and the days on market, both worked out in the
    visitor's browser so they never go stale between daily runs,
  * the details the scraper reads off the Compass profile: lot size, year
    built, garage, price per square foot, and the notable features,
  * the neighbourhood map from tools/listing-map.py (listing-maps/<slug>.html),
  * Text Mike and Compass buttons (the phone number lives in the template).

Anything the data does not have is left out rather than guessed. Pages for
listings that are no longer on the profile are removed, and the sitemap
lists the pages that exist. Stdlib only; runs after tools/listing-map.py and
before tools/render-listings.py in the daily workflow.

Usage:
    python tools/listing-pages.py
"""

import datetime
import hashlib
import html
import json
import pathlib
import re

from pageslug import page_slug, slug_of

ROOT = pathlib.Path(__file__).resolve().parent.parent
SITE = "https://links.mikespear.com"
PAGES = ROOT / "homes"
MAPS = ROOT / "listing-maps"
TEMPLATE = (ROOT / "tools" / "listing-page.html").read_text(encoding="utf-8")


def home_qr(mode: str, label: str) -> str:
    """One of the home page's QR codes ("text", "call"), so both pages always
    share the same ones."""
    home = (ROOT / "index.html").read_text(encoding="utf-8")
    m = re.search(mode + r": \{.*?viewBox: '([^']+)',\s*path: '([^']+)'", home, re.S)
    if not m:
        raise SystemExit(f"could not find the {mode} QR code in index.html")
    return (f'<svg data-qr="{mode}" viewBox="{m.group(1)}" xmlns="http://www.w3.org/2000/svg" '
            f'shape-rendering="crispEdges" role="img" aria-label="{label}"><path d="{m.group(2)}" fill="#111"/></svg>')


def later_img(src: str, alt: str) -> str:
    """A small photo that waits for the hero, so they don't compete for a slow
    connection; the template's script fills in src. Plain image without JS."""
    src, alt = html.escape(src, quote=True), html.escape(alt, quote=True)
    return (f'<noscript><img src="{src}" alt="{alt}" loading="lazy"></noscript>'
            f'<img data-src="{src}" alt="{alt}" loading="lazy">')


TEXT_QR = home_qr("text", "QR code to send a text")
CALL_QR = home_qr("call", "QR code to call 713-204-7653")

# Cities of more than one word; any other is taken to be the one word before TX.
LONG_CITIES = {"League City", "Sugar Land", "Missouri City", "Jersey Village", "Bunker Hill", "Hedwig Village",
               "Hunters Creek", "Piney Point", "Spring Valley", "Bellaire West", "Pearland West", "Webster City",
               "Deer Park", "La Porte", "Galena Park", "South Houston", "West University", "Mont Belvieu",
               "Clear Lake", "Seabrook City", "Texas City", "Fort Bend",
               "West University Place", "The Woodlands", "Bunker Hill Village", "Hunters Creek Village",
               "Piney Point Village", "Spring Valley Village", "Southside Place", "Hilshire Village",
               "Clear Lake Shores", "Clear Lake City", "Taylor Lake Village", "Nassau Bay", "El Lago",
               "Jacinto City", "Meadows Place", "Iowa Colony", "La Marque", "Santa Fe", "San Leon",
               "New Caney", "Oak Ridge North", "Brookside Village"}
OUTSIDE = {"Pool", "Corner Lot", "Alley Access", "Outdoor Kitchen", "Balcony", "Roof Deck", "Rooftop Deck",
           "Deck", "Patio", "Porch", "Private Yard", "Generator", "Gated"}

esc = lambda s: html.escape(str(s), quote=True)


def place_of(url: str) -> tuple[str, str]:
    """City and ZIP from the Compass URL slug, e.g. ...-Houston-TX-77018."""
    m = re.search(r"/homedetails/([^/]+)/", url or "")
    parts = (m.group(1) if m else "").split("-")
    if "TX" not in parts:
        return "Houston", ""
    i = len(parts) - 1 - parts[::-1].index("TX")
    zip_ = parts[i + 1] if i + 1 < len(parts) else ""
    city = parts[i - 1] if i >= 1 else "Houston"
    for n in (3, 2):   # the longest name that fits
        name = " ".join(parts[i - n:i]) if i >= n else ""
        if name in LONG_CITIES:
            return name, zip_
    return city, zip_


def num(n) -> str:
    if n is None:
        return ""
    return f"{n:,.0f}" if float(n).is_integer() else f"{n:g}"


def money(n) -> str:
    return f"${n:,.0f}"


KIND_NAMES = {"Single Family": "Single-family home", "Townhouse": "Townhouse", "Condo": "Condo",
              "Multi Family": "Apartment", "Co-op": "Co-op", "Land": "Lot", "Farm & Ranch": "Ranch"}


def kind_of(l: dict) -> str:
    """'house', 'townhouse', 'unit' (condo, co-op, apartment) or '' if unknown.
    Falls back on "Unit" in the address when Compass gives no type."""
    t = (l.get("details") or {}).get("propertyType")
    if t == "Single Family":
        return "house"
    if t == "Townhouse":
        return "townhouse"
    if t in ("Condo", "Co-op", "Multi Family"):
        return "unit"
    return "unit" if re.search(r"\bUnit\b", l.get("address") or "", re.I) else ""


def specs(l: dict, d: dict) -> list[str]:
    out = []
    if l.get("beds"):
        out.append(f"<b>{num(l['beds'])}</b> bd")
    if l.get("baths"):
        out.append(f"<b>{num(l['baths'])}</b> ba")
    if l.get("sqft"):
        out.append(f"<b>{num(l['sqft'])}</b> sq ft")
    # An apartment's "stories" is the building's height, not the unit's.
    if d.get("stories") and d.get("propertyType") != "Multi Family":
        s = d["stories"]
        out.append(f"<b>{num(s)}</b> {'story' if s == 1 else 'stories'}")
    return out


def facts(l: dict, d: dict) -> tuple[list[str], list[str]]:
    """The fact lines and whatever features are left over for the features line."""
    feats = list(d.get("features") or [])
    lines = []
    # A condo's lot is the whole complex's, so units skip the lot line and
    # the lot features with it.
    if kind_of(l) == "unit":
        feats = [f for f in feats if f not in ("Corner Lot", "Alley Access")]
    elif d.get("lotSqft"):
        corner = "Corner Lot" in feats
        acres = d["lotSqft"] / 43560
        lines.append(f"<b>{num(d['lotSqft'])} sq ft</b> {'corner lot' if corner else 'lot'}, {acres:.2f} acre")
        if corner:
            feats.remove("Corner Lot")
    if d.get("yearBuilt"):
        lines.append(f"<b>Built {d['yearBuilt']}</b>" + (", new construction" if d.get("newConstruction") else ""))
    elif d.get("newConstruction"):
        lines.append("<b>New construction</b>")
    if d.get("garage"):
        g = d["garage"]
        alley = "Alley Access" in feats
        lines.append(f"<b>{num(g)}-car garage</b>" + (" off the alley" if alley else ""))
        if alley:
            feats.remove("Alley Access")
    if d.get("pricePerSqft") and not l.get("rental"):
        lines.append(f"<b>{money(d['pricePerSqft'])}</b> per sq ft")
    return lines, feats


def features_line(feats: list[str]) -> str:
    inside = [f.lower() for f in feats if f not in OUTSIDE]
    outside = [f.lower() for f in feats if f in OUTSIDE]
    parts = []
    if inside:
        parts.append(f"<b>Inside:</b> {esc(', '.join(inside))}.")
    if outside:
        parts.append(f"<b>Outside:</b> {esc(', '.join(outside))}.")
    return f'        <p class="feat">{" ".join(parts)}</p>\n' if parts else ""


# ── Smaller map markup ──
# The neighbourhood maps are drawn in absolute coordinates ("M3238,368L3245,
# 370..."), most of a megabyte per page. Writing each line as offsets from
# the point before ("M3238 368l7 2...") draws exactly the same shape in about
# half the bytes. Every subpath keeps an absolute start, so float rounding
# can't build up along a long path. Anything but plain M/L/Z with at most one
# decimal is left exactly as it was.
_PATH_D = re.compile(r'(\sd=")([^"]*)(")')
_PATH_OK = re.compile(r"^[MLZ0-9.,\s-]*$")
_PATH_TOK = re.compile(r"[MLZ]|-?\d+(?:\.\d+)?")


def _tenths(n: str) -> int:
    neg = n.startswith("-")
    whole, _, frac = n.lstrip("-").partition(".")
    t = int(whole) * 10 + (int(frac) if frac else 0)
    return -t if neg else t


def _num(t: int) -> str:
    q, r = divmod(abs(t), 10)
    body = str(q) if not r else f"{q if q else ''}.{r}"
    return ("-" if t < 0 else "") + body


def _join(nums: list[str]) -> str:
    """Numbers with only the separators SVG needs: none before a minus
    sign, or before ".5" when the number in front already has its point."""
    out = []
    prev = ""
    for n in nums:
        if out and not n.startswith("-") and not (n.startswith(".") and "." in prev):
            out.append(" ")
        out.append(n)
        prev = n
    return "".join(out)


def compact_path(d: str) -> str:
    if not _PATH_OK.match(d) or re.search(r"\.\d\d|(?<!\d)\.", d):
        return d
    toks = _PATH_TOK.findall(d)
    out, i = [], 0
    start = cur = None
    deltas: list[str] = []

    def flush():
        # a run of steps as one "l", except that a step straight across or
        # straight down is a one-number "h" or "v"
        run: list[str] = []
        for dx, dy in zip(deltas[::2], deltas[1::2]):
            if dx == "0" or dy == "0":
                if run:
                    out.append("l" + _join(run))
                    run = []
                out.append(("v" + dy) if dx == "0" else ("h" + dx))
            else:
                run += [dx, dy]
        if run:
            out.append("l" + _join(run))
        deltas.clear()

    while i < len(toks):
        c = toks[i]
        if c == "Z":
            flush()
            out.append("z")
            cur = start
            i += 1
            continue
        if c not in ("M", "L") or i + 2 >= len(toks) or toks[i + 1] in "MLZ" or toks[i + 2] in "MLZ":
            return d
        x, y = _tenths(toks[i + 1]), _tenths(toks[i + 2])
        i += 3
        # Repeated pairs after a command (implicit repeats) are not used
        # by these maps; bail out rather than guess.
        if i < len(toks) and toks[i] not in "MLZ":
            return d
        if c == "M" or cur is None:
            flush()
            # a new shape: stepped to from the last one when that is shorter
            a = "M" + _join([_num(x), _num(y)])
            r = "m" + _join([_num(x - cur[0]), _num(y - cur[1])]) if cur is not None else a
            out.append(r if len(r) < len(a) else a)
            start = (x, y)
        else:
            deltas += [_num(x - cur[0]), _num(y - cur[1])]
        cur = (x, y)
    flush()
    return "".join(out)


def compact_paths(html: str) -> str:
    return _PATH_D.sub(lambda m: m.group(1) + compact_path(m.group(2)) + m.group(3), html)


# The gray building outlines are over half the page's download, and they sat
# in front of the hero photo in the queue. They go in a file beside the page
# that the template's script loads once the hero is in.
_BUILDINGS = re.compile(r'(<path fill="#EEEEEE" stroke="#DADADA"[^>]*?) d="([^"]+)"')


def split_buildings(page: str, slug: str) -> tuple[str, str | None]:
    """The page without its building outlines, and the outlines. The hash in
    the address keeps a cached file from being drawn on a newer map."""
    m = _BUILDINGS.search(page)
    if not m:
        return page, None
    tag = hashlib.sha256(m.group(2).encode()).hexdigest()[:8]
    ref = f'{m.group(1)} data-buildings="/homes/{slug}/buildings.txt?v={tag}"'
    return page[:m.start()] + ref + page[m.end():], m.group(2)


def site_path(src: str) -> str:
    """A photo's address on the page. Ours are root-relative; one that could
    not be downloaded yet is still a full Compass URL, and stays as it is."""
    return src if "://" in src else "/" + src.lstrip("/")


def photo_src(p: dict) -> str:
    return site_path(p["src"])


def thumb_src(p: dict) -> str:
    """The scraper's small copy where there is one: a 2048px photo shown
    at ~100px comes out jagged, and costs 20x the bytes."""
    return site_path(p.get("thumb") or p["src"])


def hero_srcset(p: dict) -> str:
    """srcset/sizes for the hero, so a phone is not sent the 2048px photo.

    On a computer the photo fills the right two thirds of a 90vh-tall band
    with cover, so it is the wider of 66vw and 135vh (3:2). On a phone it is
    62vh tall, so truly ~93vh wide - but most of that is cropped off the
    sides, and browsers take the smallest copy at least that sharp, which
    would hand every 2x phone the 2048px file again. 75vh keeps 2x phones
    on the 1280px copy (about 1.6 pixels per point, under a dark fade) and
    still gives 3x phones the full one. Listings mirrored before the mid
    size existed get no srcset."""
    if not p.get("mid") or not p.get("thumb"):
        return ""
    sizes = [(p["thumb"], 640), (p["mid"], 1280), (p["src"], 2048)]
    srcset = ", ".join(f'/{esc(u.lstrip("/"))} {w}w' for u, w in sizes)
    return (f' srcset="{srcset}"'
            ' sizes="(min-width: 900px) max(66vw, 135vh), max(100vw, 75vh)"')


def short_alt(alt: str, address: str, i: int) -> str:
    alt = (alt or "").strip()
    return alt if alt else (f"{address}" if i == 0 else f"{address}, photo {i + 1}")


def render(l: dict, slug: str, map_html: str | None, others: str = "", also: str = "") -> str:
    d = l.get("details") or {}
    address = l["address"]
    city, zip_ = place_of(l.get("url", ""))
    rental = bool(l.get("rental"))
    status = l.get("status") or "Active"
    deal = "for lease" if rental else "for sale"
    noun = KIND_NAMES.get(d.get("propertyType") or "")
    if status != "Active":
        status_text = f"{noun} · {status}" if noun else status
    else:
        status_text = f"{noun} {deal}" if noun else deal.capitalize()
    photos = l.get("photos") or []
    price = money(l["price"]) + ('<span class="per">/mo</span>' if rental else "") if l.get("price") else ""

    # One still hero photo; on phones and tablets the next four sit in the
    # grid beside the facts.
    slides = []
    if photos:
        slides.append(f'      <img class="slide" src="{esc(photo_src(photos[0]))}"{hero_srcset(photos[0])} alt="{esc(short_alt(photos[0].get("alt"), address, 0))}" fetchpriority="high">')
    elif l.get("photo"):
        slides.append(f'      <img class="slide" src="{esc(l["photo"])}" alt="{esc(address)}">')

    # Tablets show the next four (or two) in a grid beside the facts; phones
    # swipe through all eight, ending on the Compass link when it has more.
    # The cells past the grid's size are marked x and only shown on phones.
    rest = photos[1:9]
    shown = len(rest[:4])
    if shown in (2, 3):
        shown = 2
    url = l.get("url", "")
    grid = ""
    if rest:
        # Each opens the photo viewer at its own place; the Compass link is
        # the fallback when scripts are off.
        cells = "".join(f'<a class="ph{" x" if i >= shown else ""}" href="{esc(url)}" target="_blank" rel="noopener" data-i="{i + 1}">{later_img(thumb_src(p), short_alt(p.get("alt"), address, i + 1))}</a>' for i, p in enumerate(rest))
        total_all = l.get("photoCount") or len(photos)
        if total_all > 1 + len(rest):
            cells += (f'<a class="more x" href="{esc(url)}" target="_blank" rel="noopener"><span class="big">All {total_all} photos</span>'
                      f'<span class="sub">on Compass <svg viewBox="0 0 24 24" aria-hidden="true"><path d="M7 17 17 7M9 7h8v8"/></svg></span></a>')
        grid = f'      <div class="g4{" one" if shown == 1 else ""}">{cells}</div>'

    # On a computer the next eight photos run in a row under the hero instead.
    # When Compass has more than that, the last spot links to all of them;
    # a new listing with only a few gets "More photos soon" (the page script
    # drops that tile once the listing is two weeks old, unless it's still
    # Coming Soon).
    row = photos[1:9]
    total = l.get("photoCount") or len(photos)
    end = ""
    if len(row) == 8 and total > len(photos[:9]):
        row = row[:7]
        end = (f'<a class="more" href="{esc(url)}" target="_blank" rel="noopener"><span class="big">All {total} photos</span>'
               f'<span class="sub">on Compass <svg viewBox="0 0 24 24" aria-hidden="true"><path d="M7 17 17 7M9 7h8v8"/></svg></span></a>')
    elif len(row) < 8 and (photos or l.get("photo")):
        always = " data-always" if status == "Coming Soon" else ""
        end = f'<span class="more soon" data-listed="{esc(l.get("listedDate") or "")}"{always}><span class="big">More photos soon</span></span>'
    strip = ""
    n = len(row) + (1 if end else 0)
    if n:
        cells = "".join(f'<a class="ph" href="{esc(url)}" target="_blank" rel="noopener" data-i="{i + 1}">{later_img(thumb_src(p), short_alt(p.get("alt"), address, i + 1))}</a>' for i, p in enumerate(row))
        # Four or more fill the width; one to three would come out huge, so
        # they keep the size of a six-across row and sit centred.
        few = " few" if n < 4 else ""
        strip = f'  <div class="strip{few}" style="--n:{n}">{cells}{end}</div>'

    spec = specs(l, d)
    dot = '<span class="dot">·</span>'
    spec_html = f'<span class="specs">{dot.join(spec)}</span>' if spec else ""
    oh = f'<span class="oh" data-oh="{esc(l["openHouse"])}" hidden></span>' if l.get("openHouse") else ""
    lines, feats = facts(l, d)
    facts_html = ""
    if lines:
        facts_html = '        <ul class="fl">\n' + "".join(f"          <li>{x}</li>\n" for x in lines) + "        </ul>\n"
    area = ", ".join(x for x in (l.get("area"), f"{city} {zip_}".strip()) if x)
    plain_spec = " · ".join(re.sub(r"</?b>", "", s) for s in spec)
    canonical = f"{SITE}/homes/{slug}/"
    og_image = photo_src(photos[0]) if photos else l.get("photo", "")
    if og_image.startswith("/"):
        og_image = SITE + og_image
    # Every mirrored photo, for the viewer (the grid shows only some).
    gallery = [{"src": photo_src(p), "alt": short_alt(p.get("alt"), address, i)} for i, p in enumerate(photos)]
    if not gallery and l.get("photo"):
        gallery = [{"src": l["photo"], "alt": address}]
    gallery_json = json.dumps(gallery, ensure_ascii=False).replace("</", r"<\/")
    map_block = ""
    if map_html:
        # Phones swipe across the computer map now, so the separate phone
        # map (~30 KB) is left out of the page.
        map_html = re.sub(r'<svg class="lm-tall".*?</svg>', "", map_html, flags=re.S)
        map_html = compact_paths(map_html)
        # A sale and a lease of one home share a saved map, and a relisted home
        # keeps its old one, so the house marker's link is set here, per page.
        link = esc(l["url"]) if l.get("url") else None
        if link:
            map_html = re.sub(r'(<a class="lm-home" href=")[^"]*', lambda m: m.group(1) + link, map_html)
        map_block = f'\n  <section class="hood">\n{map_html}  </section>\n'

    page = TEMPLATE
    fills = {
        "title": esc(f"{address} · {l.get('area') or city} · Mike Spear"),
        "description": esc(f"{plain_spec} in {l.get('area') or city}, {city}. {status_text}, listed by Mike Spear, Compass."),
        "canonical": esc(canonical),
        "og_title": esc(f"{address} · {re.sub('<[^>]+>', '', price)}"),
        "og_description": esc(" · ".join(x for x in (plain_spec, l.get("area")) if x)),
        "og_image": esc(og_image),
        "slides": "\n".join(slides),
        "status": esc(status_text),
        "status_class": "" if status == "Active" else " is-pending",
        "address": esc(address),
        "area": esc(area),
        "solo": "" if grid else " solo",
        "price": price,
        "specs": spec_html + also,
        "open_house": oh,
        "listed": esc(l.get("listedDate") or ""),
        "facts": facts_html,
        "features": features_line(feats),
        "text_qr": TEXT_QR,
        "call_qr": CALL_QR,
        "compass": esc(url),
        "grid": grid,
        "strip": strip,
        "gallery": gallery_json,
        "map": map_block,
        "others": others,
    }
    for k, v in fills.items():
        page = page.replace("{{" + k + "}}", v)
    leftover = re.findall(r"\{\{\w+\}\}", page)
    if leftover:
        raise SystemExit(f"template placeholders left unfilled: {leftover}")
    return page


def building_of(l: dict) -> str:
    """Compass's address slug with any unit number taken out, so every unit
    in one building shares it - the same grouping render-listings.py uses for
    the homepage map and list. Two houses next door never share one."""
    m = re.search(r"/homedetails/([^/]+)/", l.get("url") or "")
    key = m.group(1) if m else (l.get("address") or "")
    return re.sub(r"-(?:Unit|Apt|Ste|Suite|No)-[A-Za-z0-9]+(?=-)", "", key, flags=re.I)


def also_line(l: dict, listings: list[dict]) -> str:
    """For a home listed both for sale and for lease: one line under the
    specs with the other price, linked to its page. Left off unless the other
    listing is Active, so nobody is sent to one they can't have."""
    for o in listings:
        if (o is not l and o.get("price") and o["address"] == l["address"]
                and building_of(o) == building_of(l)
                and bool(o.get("rental")) != bool(l.get("rental"))
                and (o.get("status") or "Active").strip().lower() == "active"):
            words, per = ("lease", "/mo") if o.get("rental") else ("sale", "")
            return (f'<span class="also">Also for {words} at '
                    f'<a href="/homes/{page_slug(o, listings)}/">{money(o["price"])}{per}</a></span>')
    return ""


def others_block(l: dict, listings: list[dict]) -> str:
    """All of Mike's other current listings, for sale and for lease together,
    priciest first, as small tiles to their own pages. Pending homes are
    included and say so in bold, so this matches the homepage's list; no
    section at all when there's nothing to show.

    Listings in one building share a tile, the same as they share a row on
    the homepage: a home for sale and for lease shows both prices, and
    several units show the building once with each unit as a small link.
    Otherwise four rentals in one building took four of the tiles."""
    # A home's other listing (its lease, on the sale page) isn't another home;
    # also_line links it by the price instead.
    pool = [o for o in listings if o is not l
            and not (o["address"] == l["address"] and building_of(o) == building_of(l))
            and o.get("price") and o.get("address")]
    if not pool:
        return ""
    pool.sort(key=lambda o: -o["price"])
    groups: dict = {}
    for o in pool:
        groups.setdefault(building_of(o), []).append(o)

    def href(o: dict) -> str:
        return f"/homes/{page_slug(o, listings)}/"

    def price(o: dict) -> str:
        return money(o["price"]) + ("/mo" if o.get("rental") else "")

    def spec_bits(o: dict, with_area: bool = True) -> list[str]:
        bits = [o.get("area") or ""] if with_area else []
        if o.get("beds"):
            bits.append(f"{num(o['beds'])} bd")
        if o.get("baths"):
            bits.append(f"{num(o['baths'])} ba")
        if o.get("sqft"):
            bits.append(f"{num(o['sqft'])} sq ft")
        return [b for b in bits if b]

    def image(o: dict) -> str:
        shots = o.get("photos") or ([{"src": o["photo"]}] if o.get("photo") else [])
        return later_img(thumb_src(shots[0]), "") if shots else ""

    def span_line(bits: list[str]) -> str:
        return " &middot; ".join(f"<span>{esc(b)}</span>" for b in bits)

    def flag(o: dict, sep: str = " &middot; ") -> str:
        """Bold status, for anything but Active - the homepage's rule."""
        status = (o.get("status") or "Active").strip()
        return "" if status.lower() == "active" else f'{sep}<span class="st">{esc(status)}</span>'

    tiles = []
    for group in groups.values():
        o = group[0]
        if len(group) == 1:
            tiles.append(f'<a href="{href(o)}">{image(o)}<div class="tx"><div class="ad">{esc(o["address"])}</div>'
                         f'<div class="pr">{price(o)}</div><div class="sp">{span_line(spec_bits(o))}{flag(o)}</div></div></a>')
            continue
        homes = {x["address"] for x in group}
        same_home = len({x["address"] for x in group}) == 1
        if same_home:
            # One home for sale and for lease: the sale leads.
            lead = next((x for x in group if not x.get("rental")), o)
            per_mo = '<span class="per">/mo</span>'
            prices = " ".join(f'<a href="{href(x)}">{"or " if i else ""}{money(x["price"])}{per_mo if x.get("rental") else ""}</a>'
                              for i, x in enumerate(sorted(group, key=lambda x: bool(x.get("rental")))))
            tiles.append(f'<div class="og is-home"><a class="im" href="{href(lead)}" tabindex="-1" aria-hidden="true">{image(lead)}</a>'
                         f'<div class="tx"><a class="ad" href="{href(lead)}">{esc(o["address"])}</a>'
                         f'<div class="pr">{prices}</div><div class="sp">{span_line(spec_bits(o))}{flag(lead)}</div></div></div>')
            continue
        street = o["address"].rsplit(", ", 1)[0]
        lo, hi = min(x["price"] for x in group), max(x["price"] for x in group)
        per = "/mo" if all(x.get("rental") for x in group) else ""
        rng = money(lo) if lo == hi else f"{money(lo)}&ndash;{money(hi)[1:]}"
        shared = [b for b in spec_bits(o, with_area=False)
                  if all(b in spec_bits(x, with_area=False) for x in group)]
        kind = "for lease" if per else "listed"
        summary = [o.get("area") or "", f"{len(homes)} units {kind}"] + shared
        units = "".join(f'<a href="{href(x)}">{esc(x["address"].rsplit(", ", 1)[-1])} <b>{price(x)}</b>{flag(x, " ")}</a>'
                        for x in group)
        tiles.append(f'<div class="og">{image(o)}<div class="tx"><div class="ad">{esc(street)}</div>'
                     f'<div class="pr">{rng}{per}</div><div class="sp">{span_line([b for b in summary if b])}</div>'
                     f'<div class="un">{units}</div></div></div>')
    return ('\n  <section class="others" aria-label="Mike Spear’s other listings">\n'
            f'    <h2>Mike&rsquo;s other listings</h2>\n    <div class="ot">{"".join(tiles)}</div>\n  </section>\n')


def update_sitemap(slugs: list[str], changed: set[str]) -> None:
    """List every page, dated the day it last changed: today for the ones
    this run wrote, the date already there for the rest."""
    path = ROOT / "sitemap.xml"
    s = path.read_text(encoding="utf-8")
    today = datetime.date.today().isoformat()
    dates = dict(re.findall(r"<loc>https://links\.mikespear\.com/homes/([^/<]+)/</loc>\s*<lastmod>([^<]+)</lastmod>", s))
    s = re.sub(r"\s*<url>\s*<loc>https://links\.mikespear\.com/homes/[^<]*</loc>.*?</url>", "", s, flags=re.S)
    entries = "".join(
        f"\n  <url>\n    <loc>{SITE}/homes/{slug}/</loc>\n"
        f"    <lastmod>{today if slug in changed else dates.get(slug, today)}</lastmod>\n"
        "    <changefreq>daily</changefreq>\n    <priority>0.8</priority>\n  </url>" for slug in slugs)
    s = s.replace("\n</urlset>", entries + "\n</urlset>")
    path.write_text(s, encoding="utf-8", newline="\n")


def main() -> None:
    listings = json.loads((ROOT / "listings.json").read_text(encoding="utf-8"))
    # Hand fixes for Compass's mistakes, keyed by the Compass address slug
    # (see render-listings.py). Only the words matter here; tools/listing-map.py
    # applies any corrected point.
    cpath = ROOT / "corrections.json"
    corrections = json.loads(cpath.read_text(encoding="utf-8")) if cpath.exists() else {}
    PAGES.mkdir(exist_ok=True)
    keep, changed = [], set()
    for l in listings:
        m = re.search(r"/homedetails/([^/]+)/", l.get("url") or "")
        fix = corrections.get(m.group(1) if m else "")
        if isinstance(fix, dict):
            for field in ("address", "area"):
                if isinstance(fix.get(field), str):
                    l[field] = fix[field]
    # Every listing gets a page in this same run, so the tiles can link to
    # each other's pages before they're written.
    listings = [l for l in listings if l.get("address")]
    for l in listings:
        slug = page_slug(l, listings)
        # The map is of the home, so a sale and a lease share one.
        mp = MAPS / f"{slug_of(l['address'])}.html"
        page = render(l, slug, mp.read_text(encoding="utf-8") if mp.exists() else None, others_block(l, listings), also_line(l, listings))
        page, buildings = split_buildings(page, slug)
        out = PAGES / slug / "index.html"
        out.parent.mkdir(exist_ok=True)
        side = out.parent / "buildings.txt"
        if buildings is None:
            side.unlink(missing_ok=True)
        elif not side.exists() or side.read_text(encoding="utf-8") != buildings:
            side.write_text(buildings, encoding="utf-8", newline="\n")
        old = out.read_text(encoding="utf-8") if out.exists() else None
        if page != old:
            out.write_text(page, encoding="utf-8", newline="\n")
            changed.add(slug)
            print(f"{slug}: page {'written' if old is None else 'updated'}" + ("" if mp.exists() else " (no map yet)"))
        keep.append(slug)
    for d in PAGES.iterdir():
        if d.is_dir() and d.name not in keep:
            for f in d.iterdir():
                f.unlink()
            d.rmdir()
            print(f"{d.name}: listing gone, page removed")
    update_sitemap(keep, changed)
    print(f"{len(keep)} listing page(s)")


if __name__ == "__main__":
    main()
