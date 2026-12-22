// @ts-check
/// <reference path="mathjax-globals.d.ts" />

// Configures MathJax and renders Verso's math elements with it, both on the page and in content
// that is added later by scripts, such as hovers. This script is loaded before MathJax itself, from
// the directory that contains MathJax's files. The font is the MathJax font that
// `window.versoMathJaxFont` gives, such as `mathjax-stix2`.

(() => {
    const script = /** @type {HTMLScriptElement} */ (document.currentScript);
    const font = window.versoMathJaxFont ?? "mathjax-newcm";

    /**
     * Replaces each math element in `root` with a span that holds its TeX between MathJax's
     * delimiters, and returns the spans. MathJax doesn't typeset inside `code` elements.
     * @param {ParentNode} root
     * @returns {Element[]}
     */
    function mathSpans(root) {
        /** @type {Element[]} */
        const spans = [];
        for (const m of root.querySelectorAll("code.math.inline, code.math.display")) {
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

    /**
     * The content that was given to `renderMath` before MathJax started, such as hovers that were
     * opened while it loaded. It's typeset when MathJax starts. If MathJax doesn't load, its math
     * stays as TeX source.
     * @type {ParentNode[]}
     */
    let pending = [];

    /**
     * MathJax, once it has started.
     * @type {MathJaxObject | null}
     */
    let loaded = null;

    window.MathJax = {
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
                const mathJax = window.MathJax;
                if (!mathJax || !("typesetPromise" in mathJax)) return Promise.resolve();
                return mathJax.startup.defaultPageReady().then(() => {
                    loaded = mathJax;
                    const roots = [document, ...pending];
                    pending = [];
                    return mathJax.typesetPromise(roots.flatMap(mathSpans));
                });
            },
        },
    };

    /**
     * Typesets the math elements inside `root`, such as a hover's content, once MathJax has loaded.
     * @param {ParentNode} root
     */
    function renderMath(root) {
        if (!loaded) {
            pending.push(root);
            return;
        }
        const spans = mathSpans(root);
        if (spans.length > 0) loaded.typesetPromise(spans);
    }

    /**
     * Makes MathJax forget the math inside `root`, such as the content of a hover that's removed.
     * @param {Node} root
     */
    function clearMath(root) {
        if (loaded) {
            loaded.typesetClear([root]);
        } else {
            pending = pending.filter((p) => !(p instanceof Node && root.contains(p)));
        }
    }

    window.versoMath = { render: renderMath, clear: clearMath };
})();
