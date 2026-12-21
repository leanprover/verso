"""Test the search box of an article's HTML edition in browsers.

Build the article example with::

    lake run versoMain test-projects/article/ArticleExampleMain.lean --output _out/article

and run these tests with ``--site-dir _out/article/html``.
"""

from playwright.sync_api import Page, expect


def open_page(page: Page, server: str, width: int) -> None:
    page.set_viewport_size({"width": width, "height": 900})
    page.goto(f"{server}/")
    page.wait_for_load_state("networkidle")


def test_choosing_a_result_goes_to_its_section(page: Page, server: str):
    open_page(page, server, 1400)
    page.locator("#article-nav #cb1-input").click()
    page.keyboard.type("seagull")

    result = page.locator("#cb1-listbox [role=option]", has_text="Literate Programming")
    result.click()

    section = "Writing-Papers-in-Verso--Background--Literate-Programming"
    expect(page).to_have_url(f"{server}/?terms=seagull#{section}")


def test_slash_opens_search_on_narrow_screens(page: Page, server: str):
    open_page(page, server, 600)
    page.keyboard.press("/")

    expect(page.locator("#article-search-popover:popover-open")).to_be_visible()
    expect(page.locator("#cb1-input")).to_be_focused()
