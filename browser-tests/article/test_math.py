"""Test math in an article's HTML edition in browsers.

Build the article example with::

    lake run versoMain test-projects/article/ArticleExampleMain.lean --output _out/article

and run these tests with ``--site-dir _out/article/html``.
"""

from playwright.sync_api import Page, Route

ADD_HOVER = """async () => {
          const docs = await (await fetch("-verso-docs.json")).json();
          const doc = Object.values(docs).find((d) => d.includes("sublists"));
          const info = document.createElement("span");
          info.id = "hover-math-test";
          info.innerHTML = doc;
          // A hover's content is typeset before it's attached to the page.
          window.versoMath.render(info);
          document.body.append(info);
        }"""


def wait_for_typeset_hover(page: Page):
    page.wait_for_function(
        "() => document.querySelectorAll('#hover-math-test mjx-container').length === 2",
        timeout=10000,
    )
    assert page.locator("#hover-math-test code.math").count() == 0


def test_hover_math_uses_mathjax(page: Page, server: str):
    """Test that MathJax typesets the math in hovers, and that the page doesn't load KaTeX."""
    page.goto(f"{server}/")
    page.wait_for_load_state("networkidle")
    page.evaluate(ADD_HOVER)
    wait_for_typeset_hover(page)
    assert page.evaluate("typeof katex") == "undefined"


def test_hover_math_before_mathjax_loads(page: Page, server: str):
    """Test that a hover that opens before MathJax loads is typeset once it does."""
    held: list[Route] = []
    page.route("**/tex-chtml-nofont.js", lambda route: held.append(route))
    page.goto(f"{server}/", wait_until="commit")
    page.wait_for_function("window.versoMath !== undefined")
    page.evaluate(ADD_HOVER)
    assert page.locator("#hover-math-test code.math").count() == 2
    for route in held:
        route.continue_()
    wait_for_typeset_hover(page)
