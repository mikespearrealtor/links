"""The /homes/<slug>/ name of each listing's page, shared by
listing-pages.py (which writes them) and render-listings.py (which links
to them)."""

import re


def slug_of(address: str) -> str:
    return re.sub(r"[^a-z0-9]+", "-", (address or "").lower()).strip("-")


def page_slug(listing: dict, listings: list[dict]) -> str:
    """The address, plus "-lease" for a rental whose home is also listed for
    sale, so the two don't write over each other's page."""
    slug = slug_of(listing.get("address"))
    if slug and listing.get("rental") and any(
            not o.get("rental") and slug_of(o.get("address")) == slug
            for o in listings):
        return f"{slug}-lease"
    return slug
