"""Test rows of pictures and cells in an article's HTML edition in browsers.

Build the article example with::

    lake run versoMain test-projects/article/ArticleExampleMain.lean --output _out/article

and run these tests with ``--site-dir _out/article/html``.
"""

import pytest
from playwright.sync_api import Page

CM = 96 / 2.54

# The example's three rows, in order. The seals row's natural widths are 5cm, 2.5cm and 5cm, and it
# stacks below a scale of 0.8. The stamps row's are 0.3 and 0.15 of the line width. The keeper's
# row is 2cm and 4cm, and it may scale up.
SEALS = 0
STAMPS = 1
KEEPER = 2


def measure(page: Page, index: int) -> dict:
    return page.evaluate(
        """(index) => {
          const row = document.querySelectorAll(".verso-row")[index];
          const contents = [...row.querySelectorAll(":scope > .verso-row-cell > .verso-row-content")];
          const boxes = contents.map((c) => c.getBoundingClientRect());
          return {
            row: row.clientWidth,
            gap: parseFloat(getComputedStyle(row).columnGap),
            widths: boxes.map((b) => b.width),
            tops: boxes.map((b) => b.top),
            middles: boxes.map((b) => (b.top + b.bottom) / 2),
            bottoms: boxes.map((b) => b.bottom),
            lefts: contents.map((c) => c.parentElement.getBoundingClientRect().left),
            images: [...row.querySelectorAll("img")].map((i) => i.getBoundingClientRect().width),
          };
        }""",
        index,
    )


def load(page: Page, server: str, width: int):
    page.set_viewport_size({"width": width, "height": 900})
    page.goto(f"{server}/")


def in_one_line(m: dict) -> bool:
    return m["lefts"] == sorted(set(m["lefts"]))


@pytest.mark.parametrize("width", [380, 480, 560, 640, 1400])
def test_children_share_one_scale(page: Page, server: str, width: int):
    """The children share the largest scale up to 1 that fits, or stack below the minimum scale."""
    load(page, server, width)
    m = measure(page, SEALS)
    natural = [5 * CM, 2.5 * CM, 5 * CM]
    gaps = m["gap"] * (len(natural) - 1)
    if 0.8 * sum(natural) + gaps <= m["row"]:
        assert in_one_line(m)
        scale = min(1, (m["row"] - gaps) / sum(natural))
    else:
        assert max(m["lefts"]) - min(m["lefts"]) < 1, "the children are stacked"
        scale = min(1, m["row"] / max(natural))
    assert m["widths"] == pytest.approx([scale * n for n in natural], abs=1)
    # Each picture fills its cell.
    assert m["images"] == pytest.approx(m["widths"][:2], abs=1)


def test_both_layouts_occur(page: Page, server: str):
    """The window widths in the test above include a row in one line and a stacked one."""
    layouts = set()
    for width in [380, 560]:
        load(page, server, width)
        layouts.add(in_one_line(measure(page, SEALS)))
    assert layouts == {True, False}


@pytest.mark.parametrize("width", [480, 1400])
def test_line_width_is_the_rows_width(page: Page, server: str, width: int):
    """Natural widths in line widths are fractions of the row's width."""
    load(page, server, width)
    m = measure(page, STAMPS)
    assert in_one_line(m)
    assert m["widths"] == pytest.approx([0.3 * m["row"], 0.15 * m["row"]], abs=1)


@pytest.mark.parametrize("width", [480, 1400])
def test_scaling_up_fills_the_row(page: Page, server: str, width: int):
    """A row that may scale up fills its width, at one scale above the natural widths."""
    load(page, server, width)
    m = measure(page, KEEPER)
    natural = [2 * CM, 4 * CM]
    scale = (m["row"] - m["gap"]) / sum(natural)
    assert scale > 1
    assert m["widths"] == pytest.approx([scale * n for n in natural], abs=1)


def test_alignment(page: Page, server: str):
    """Rows align their children's middles, bottoms or tops, as given."""
    load(page, server, 1400)
    seals = measure(page, SEALS)
    assert max(seals["middles"]) - min(seals["middles"]) < 1
    stamps = measure(page, STAMPS)
    assert max(stamps["bottoms"]) - min(stamps["bottoms"]) < 1
    assert max(stamps["tops"]) - min(stamps["tops"]) > 10
    keeper = measure(page, KEEPER)
    assert max(keeper["tops"]) - min(keeper["tops"]) < 1
