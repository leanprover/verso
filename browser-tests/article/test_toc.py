"""Test the table of contents of an article's HTML edition in browsers.

Build the article example with::

    lake run versoMain test-projects/article/ArticleExampleMain.lean --output _out/article

and run these tests with ``--site-dir _out/article/html``.
"""

import pytest
from playwright.sync_api import Page, expect


def open_wide(page: Page, server: str, height: int = 800) -> None:
    """Open the article in a window that's wide enough for the table of contents column."""
    page.set_viewport_size({"width": 1400, "height": height})
    page.goto(f"{server}/")
    page.wait_for_load_state("networkidle")


def entry(page: Page, title: str):
    return page.locator(".article-toc a", has_text=title)


def test_scrolling_marks_and_unfolds_the_current_section(page: Page, server: str):
    open_wide(page, server)
    notebooks = entry(page, "Notebooks")
    expect(notebooks).to_be_hidden()

    target = notebooks.get_attribute("href").removeprefix("#")
    page.evaluate(
        "id => document.getElementById(id).scrollIntoView({ behavior: 'instant' })",
        target,
    )

    expect(notebooks).to_have_attribute("aria-current", "location")
    expect(notebooks).to_be_visible()
    expect(page.locator(".article-toc [aria-current]")).to_have_count(1)
    expect(entry(page, "Contributions")).to_be_hidden()


def test_following_an_entry_marks_it(page: Page, server: str):
    # In a tall window, the page ends before the heading of Acknowledgments reaches the top, and the
    # heading of the appendix that follows it is on screen.
    open_wide(page, server, height=1200)
    acknowledgments = entry(page, "Acknowledgments")
    acknowledgments.click()

    expect(acknowledgments).to_have_attribute("aria-current", "location")
    page.wait_for_timeout(1600)
    expect(acknowledgments).to_have_attribute("aria-current", "location")


@pytest.mark.parametrize("width", [1280, 1600, 2400])
def test_section_numbers_are_beside_the_table_of_contents(
    page: Page, server: str, width: int
):
    page.set_viewport_size({"width": width, "height": 800})
    page.goto(f"{server}/")
    overlaps = page.evaluate(
        """() => {
          const nav = document.querySelector("#article-nav").getBoundingClientRect();
          return [...document.querySelectorAll("main .section-number")]
            .filter((n) => n.getBoundingClientRect().left < nav.right)
            .map((n) => n.textContent.trim());
        }"""
    )
    assert overlaps == []
