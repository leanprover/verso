// @ts-check
/* global katex */
/// <reference path="../vendored-js/katex/katex.d.ts" />

/**
 * Typesets the math elements inside `root` with KaTeX.
 * @param {ParentNode} root
 */
function versoRenderMath(root) {
    if (typeof katex === "undefined") return;
    for (const m of /** @type {NodeListOf<HTMLElement>} */ (
        root.querySelectorAll(".math.inline")
    )) {
        katex.render(m.textContent, m, { throwOnError: false, displayMode: false });
    }
    for (const m of /** @type {NodeListOf<HTMLElement>} */ (
        root.querySelectorAll(".math.display")
    )) {
        katex.render(m.textContent, m, { throwOnError: false, displayMode: true });
    }
}

// When MathJax is also on the page, it renders the page's math, and KaTeX renders only the math in
// hovers.
document.addEventListener("DOMContentLoaded", () => {
    if (!(/** @type {{MathJax?: unknown}} */ (/** @type {unknown} */ (window)).MathJax)) {
        versoRenderMath(document);
    }
});
