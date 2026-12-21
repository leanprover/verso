"""Test the theme switch of an article's HTML edition in browsers.

Build the article example with::

    lake run versoMain test-projects/article/ArticleExampleMain.lean --output _out/article

and run these tests with ``--site-dir _out/article/html``.
"""

from playwright.sync_api import Page, expect


def test_chosen_theme_lasts_across_pages(page: Page, server: str):
    page.emulate_media(color_scheme="light")
    page.set_viewport_size({"width": 1400, "height": 900})
    page.goto(f"{server}/")

    page.locator('.theme-switch label[title="Dark theme"]').click()
    page.reload()

    expect(page.locator("html")).to_have_attribute("data-theme", "dark")
    expect(page.locator('.theme-switch input[value="dark"]')).to_be_checked()
    background = page.evaluate("getComputedStyle(document.body).backgroundColor")
    assert background == "rgb(28, 26, 23)"


def test_page_starts_in_the_chosen_theme(page: Page, server: str):
    """The script in the page's head applies the chosen theme before the deferred scripts run."""
    page.emulate_media(color_scheme="light")
    page.goto(f"{server}/")
    page.evaluate("localStorage.setItem('verso-article-theme', 'dark')")
    page.route(
        "**/theme.js",
        lambda route: route.fulfill(body="", content_type="text/javascript"),
    )
    page.reload()

    expect(page.locator("html")).to_have_attribute("data-theme", "dark")
    background = page.evaluate("getComputedStyle(document.body).backgroundColor")
    assert background == "rgb(28, 26, 23)"
