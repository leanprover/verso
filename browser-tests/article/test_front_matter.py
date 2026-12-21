"""Test the front matter of an article's HTML edition in browsers.

Build the article example with::

    lake run versoMain test-projects/article/ArticleExampleMain.lean --output _out/article

and run these tests with ``--site-dir _out/article/html``.
"""

from playwright.sync_api import Page, expect


def test_name_opens_details_that_link_to_author_information(page: Page, server: str):
    page.set_viewport_size({"width": 1400, "height": 900})
    page.goto(f"{server}/")

    page.get_by_role("button", name="Grace Example").click()
    details = page.locator("#author-2-details")
    expect(details).to_be_visible()
    expect(details).to_contain_text("grace@example.org")

    details.get_by_role("link", name="Authors").click()
    expect(page).to_have_url(f"{server}/#author-2")
    expect(page.locator("#author-2")).to_be_in_viewport()
