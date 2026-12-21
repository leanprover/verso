"""Test image sizes in an article's HTML edition in browsers.

Build the article example with::

    lake run versoMain test-projects/article/ArticleExampleMain.lean --output _out/article

and run these tests with ``--site-dir _out/article/html``.
"""

import pytest
from playwright.sync_api import Page


@pytest.mark.parametrize("width", [400, 800, 1400])
def test_text_width_is_the_text_columns_width(page: Page, server: str, width: int):
    """The example's small crest is 0.2 of the text width, whatever the window's width."""
    page.set_viewport_size({"width": width, "height": 900})
    page.goto(f"{server}/")
    sizes = page.evaluate(
        """() => {
          const img = document.querySelector('img[alt="The crest, small"]');
          const main = document.querySelector(".article-layout > main");
          const style = getComputedStyle(main);
          const column =
            main.clientWidth - parseFloat(style.paddingLeft) - parseFloat(style.paddingRight);
          return { image: img.getBoundingClientRect().width, column };
        }"""
    )
    assert sizes["image"] == pytest.approx(0.2 * sizes["column"], abs=0.5)
