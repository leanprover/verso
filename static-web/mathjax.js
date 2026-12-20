// @ts-check

// Configures MathJax and renders Verso's math elements with it. This script is loaded before MathJax
// itself, from the directory that contains MathJax's files. The font is the MathJax font that
// `window.versoMathJaxFont` gives, such as `mathjax-stix2`.

(() => {
    const script = /** @type {HTMLScriptElement} */ (document.currentScript);
    const font =
        /** @type {{versoMathJaxFont?: string}} */ (/** @type {unknown} */ (window))
            .versoMathJaxFont ?? "mathjax-newcm";

    /**
     * Replaces each math element with a span that holds its TeX between MathJax's delimiters, and
     * returns the spans. MathJax doesn't typeset inside `code` elements.
     * @returns {Element[]}
     */
    function mathSpans() {
        /** @type {Element[]} */
        const spans = [];
        for (const m of document.querySelectorAll("code.math.inline, code.math.display")) {
            const display = m.classList.contains("display");
            const span = document.createElement("span");
            span.className = m.className;
            const tex = m.textContent ?? "";
            span.textContent = display ? `\\[${tex}\\]` : `\\(${tex}\\)`;
            m.replaceWith(span);
            spans.push(span);
        }
        return spans;
    }

    /** @type {any} */ (window).MathJax = {
        // MathJax's speech worker finds its files relative to `paths.mathjax`. Without it, the
        // worker's path is `//sre`, which browsers don't resolve to this directory.
        loader: {
            paths: {
                mathjax: new URL(".", script.src).href.replace(/\/$/, ""),
                fonts: new URL("fonts", script.src).href,
            },
        },
        output: { font },
        startup: {
            typeset: false,
            pageReady() {
                const mathJax = /** @type {any} */ (window).MathJax;
                return mathJax.startup
                    .defaultPageReady()
                    .then(() => mathJax.typesetPromise(mathSpans()));
            },
        },
    };
})();
