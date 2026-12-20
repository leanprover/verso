"""Test an article's HTML edition on phones and without JavaScript.

Build the article example with::

    lake run versoMain test-projects/article/ArticleExampleMain.lean --output _out/article

and run these tests with ``--site-dir _out/article/html``.
"""

import pytest
from playwright.sync_api import Browser, expect


@pytest.mark.parametrize("javascript", [True, False], ids=["js", "no-js"])
def test_tapping_opens_notes_and_menu_on_phones(
    browser: Browser, server: str, javascript: bool
):
    context = browser.new_context(
        java_script_enabled=javascript,
        viewport={"width": 390, "height": 800},
        has_touch=True,
    )
    page = context.new_page()
    page.goto(f"{server}/")

    note = page.locator(".marginalia-note").first
    expect(note).to_be_hidden()
    marker = page.locator(".marginalia-marker-mobile").first
    marker.scroll_into_view_if_needed()
    marker.tap()
    expect(note).to_be_visible()

    toc = page.locator(".article-toc")
    expect(toc).to_be_hidden()
    page.locator(".article-nav-button").tap()
    expect(toc).to_be_visible()
    context.close()


def test_wide_page_without_javascript(browser: Browser, server: str):
    """The contents and margin notes show, and the controls that need scripts are hidden."""
    context = browser.new_context(
        java_script_enabled=False, viewport={"width": 1400, "height": 900}
    )
    page = context.new_page()
    page.goto(f"{server}/")

    expect(page.locator(".article-toc")).to_be_visible()
    expect(page.locator(".marginalia-note").first).to_be_visible()
    expect(page.locator(".article-search")).to_be_hidden()
    expect(page.locator(".theme-switch")).to_be_hidden()
    context.close()
