"""Test numbered blocks and references to them in an article's HTML edition in browsers.

Build the article example with::

    lake run versoMain test-projects/article/ArticleExampleMain.lean --output _out/article

and run these tests with ``--site-dir _out/article/html``.
"""

import re

from playwright.sync_api import Page, expect


def test_captions_have_labels(page: Page, server: str) -> None:
    page.goto(f"{server}/")
    expect(page.locator("#ledger > figcaption")).to_have_text(
        "Table 1. Lamp oil and seagulls in the ledger's last full year."
    )
    expect(page.locator("#seals > figcaption")).to_have_text(
        "Figure 1. The Society's seals, from its founding, its charter and its dissolution."
    )


def test_table_caption_is_above_and_figure_caption_below(
    page: Page, server: str
) -> None:
    page.goto(f"{server}/")
    table = page.locator("#ledger")
    expect(table.locator(":scope > figcaption")).to_be_visible()
    caption_top = table.locator(":scope > figcaption").bounding_box()["y"]
    grid_top = table.locator("table").bounding_box()["y"]
    assert caption_top < grid_top
    figure = page.locator("#seals")
    caption_top = figure.locator(":scope > figcaption").bounding_box()["y"]
    row_top = figure.locator(".verso-row").bounding_box()["y"]
    assert row_top < caption_top


def test_empty_reference_reads_as_name_and_number(page: Page, server: str) -> None:
    page.goto(f"{server}/")
    expect(page.get_by_role("link", name="Table 1", exact=True)).to_have_count(1)
    expect(page.get_by_role("link", name="Figure 1", exact=True)).to_have_count(1)


def test_reference_goes_to_its_block(page: Page, server: str) -> None:
    page.goto(f"{server}/")
    page.get_by_role("link", name="missing seal", exact=True).click()
    expect(page).to_have_url(f"{server}/#seals")
    expect(page.locator("#seals")).to_be_in_viewport()


def test_search_finds_a_figure_by_its_caption(page: Page, server: str) -> None:
    page.set_viewport_size({"width": 1400, "height": 900})
    page.goto(f"{server}/")
    page.wait_for_load_state("networkidle")
    page.locator("#article-nav #cb1-input").click()
    page.keyboard.type("seals charter")

    result = page.locator("#cb1-listbox [role=option]", has_text="Figure 1")
    result.first.click()

    expect(page).to_have_url(re.compile(r"#seals$"))
