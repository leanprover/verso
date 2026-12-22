"""Check an article's HTML edition with axe in browsers.

Build the article example with::

    lake run versoMain test-projects/article/ArticleExampleMain.lean --output _out/article

and run these tests with ``--site-dir _out/article/html``.
"""

from pathlib import Path

import pytest
from playwright.sync_api import Page

AXE = Path(__file__).parent.parent.parent / "vendored-js" / "axe-core" / "axe.min.js"


@pytest.mark.parametrize("scheme", ["light", "dark"])
@pytest.mark.parametrize("width", [1400, 1000, 390])
def test_axe_finds_no_violations(page: Page, server: str, scheme: str, width: int):
    page.emulate_media(color_scheme=scheme)
    page.set_viewport_size({"width": width, "height": 900})
    page.goto(f"{server}/")
    page.wait_for_load_state("networkidle")
    page.evaluate(AXE.read_text())

    results = page.evaluate(
        "axe.run(document, {runOnly: {type: 'tag', values: "
        "['wcag2a', 'wcag2aa', 'wcag21a', 'wcag21aa']}})"
    )

    violations = [
        f"{v['id']}: {v['help']} ({', '.join(n['html'][:80] for n in v['nodes'][:3])})"
        for v in results["violations"]
    ]
    assert violations == []


@pytest.mark.parametrize("width", [1400, 600])
def test_lean_output_is_labeled_with_its_severity(page: Page, server: str, width: int):
    page.set_viewport_size({"width": width, "height": 900})
    page.goto(f"{server}/")
    labels = page.evaluate(
        """() => [...document.querySelectorAll("main .verso-code-block:has(> .lean-output)")]
          .map((block) => {
            const output = block.querySelector(":scope > .lean-output");
            const label = getComputedStyle(block, "::before");
            const severity = ["information", "warning", "error"]
              .find((s) => output.classList.contains(s));
            return [severity, label.content, label.display, label.position];
          })"""
    )
    expected = {"information": '"info"', "warning": '"warning"', "error": '"error"'}
    assert labels
    for severity, content, display, position in labels:
        assert content == expected[severity]
        assert (display, position) == ("block", "static")
