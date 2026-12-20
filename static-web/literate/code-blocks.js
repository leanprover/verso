/*
 * Copyright (c) 2026 Lean FRO LLC. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 * Author: David Thrane Christiansen
 */

// @ts-check

/*
 * Registers the `literate` kind of code block: a box of module code with its output messages.
 * Its text leaves out proof states, messages and output, and blank lines at both ends. Docstrings
 * that are shown as prose become doc comments with their rendered text. Copying with output
 * includes each output message as line comments after its command, and each message that the code
 * shows inline as line comments after its line.
 */
(() => {
    /**
     * Removes blank lines at the start of a text and whitespace at its end, keeping the first
     * line's indentation.
     * @param {string} text
     */
    const trimLines = (text) => text.replace(/^\s*\n/, "").trimEnd();

    const windowAny = /** @type {any} */ (window);
    (windowAny.versoCodeBlockActions ??= []).push((/** @type {any} */ api) => {
        /**
         * Whether an element is neither source nor output: proof states and hovers.
         * @param {Element} element
         */
        const isNotSourceOrOutput = (element) =>
            element.matches(".tactic-state, .tactic-toggle, .hover-container");

        /**
         * Writes a docstring's math as source, in the docstring's syntax. Math that KaTeX has
         * rendered gives its TeX annotation, and other math gives its text.
         * @param {Element} math
         * @param {boolean} verso Whether the docstring is a Verso docstring, rather than Markdown.
         */
        const mathSource = (math, verso) => {
            const annotation = math.querySelector('annotation[encoding="application/x-tex"]');
            const tex = (annotation ?? math).textContent ?? "";
            const delimiter = math.classList.contains("display") ? "$$" : "$";
            return verso ? `${delimiter}\`${tex}\`` : `${delimiter}${tex}${delimiter}`;
        };

        /**
         * Surrounds code with enough backticks that none of its own backticks end it.
         * @param {string} code
         * @param {boolean} block Whether the code is a fenced block, rather than inline code.
         */
        const backticked = (code, block) => {
            const longest = Math.max(0, ...(code.match(/`+/g) ?? []).map((run) => run.length));
            const fence = "`".repeat(Math.max(block ? 3 : 1, longest + 1));
            if (block) return `${fence}\n${code.replace(/\n$/, "")}\n${fence}`;
            const padding = code.startsWith("`") || code.endsWith("`") ? " " : "";
            return `${fence}${padding}${code}${padding}${fence}`;
        };

        /** The characters that Verso markup gives a meaning to in prose. */
        const versoSpecial = /[\\*_`[\]{}$!]/g;

        /**
         * Writes a docstring's code and math as source, in the docstring's syntax, and escapes
         * the markup characters of a Verso docstring's prose.
         * @param {HTMLElement} docstring A copy of the docstring, which is changed.
         * @param {boolean} verso Whether the docstring is a Verso docstring, rather than Markdown.
         */
        const restoreSource = (docstring, verso) => {
            const sourceText = (/** @type {Element} */ element) =>
                api.skipping(isNotSourceOrOutput).source(element);
            if (verso) {
                const walker = document.createTreeWalker(docstring, NodeFilter.SHOW_TEXT);
                /** @type {Text[]} */
                const texts = [];
                while (walker.nextNode()) texts.push(/** @type {Text} */ (walker.currentNode));
                for (const text of texts) {
                    if (text.parentElement?.closest("code, pre, .math")) continue;
                    text.data = text.data.replace(versoSpecial, "\\$&");
                }
            }
            for (const math of docstring.querySelectorAll(".math.inline, .math.display")) {
                math.replaceWith(mathSource(math, verso));
            }
            for (const block of docstring.querySelectorAll("pre, code.block")) {
                if (block.parentElement?.closest("pre, code.block")) continue;
                const fenced = document.createElement("div");
                fenced.textContent = backticked(sourceText(block), true);
                block.replaceWith(fenced);
            }
            for (const code of docstring.querySelectorAll("code")) {
                code.replaceWith(backticked(sourceText(code), false));
            }
        };

        /**
         * The doc comment for a docstring that is shown as prose, at the docstring's indentation.
         * Code and math are written as their source. The delimiters of a docstring with several
         * lines are on lines of their own. A space separates the characters of any comment
         * delimiter in the text, so the comment ends where it should.
         * @param {Element} element
         * @returns {string | null}
         */
        const docComment = (element) => {
            const isDocstring = element.matches(".code-box > .verso-text, .code-box > .md-text");
            if (!isDocstring || !(element instanceof HTMLElement)) {
                return null;
            }
            const indent = " ".repeat(Number(element.style.getPropertyValue("--indent")) || 0);
            const verso = element.classList.contains("verso-text");
            const docstring = element.cloneNode(true);
            if (!(docstring instanceof HTMLElement)) return null;
            restoreSource(docstring, verso);
            /** @type {string} */
            const text = api.skipping(isNotSourceOrOutput).source(docstring);
            const lines = text
                .trim()
                .split("\n")
                .map((line) => line.replaceAll("-/", "- /").replaceAll("/-", "/ -"));
            if (lines.length === 1) return `${indent}/-- ${lines[0]} -/`;
            const body = lines.map((line) => (line === "" ? line : indent + line));
            return `${indent}/--\n${body.join("\n")}\n${indent}-/`;
        };

        const handlers = api.skipping(
            (/** @type {Element} */ element) =>
                element.matches(
                    ".tactic-state, .tactic-toggle, .hover-container, .lean-output, .verso-message",
                ),
            docComment,
        );
        const withOutputText = api.skipping(
            isNotSourceOrOutput,
            (/** @type {Element} */ element) =>
                element.matches("pre.lean-output")
                    ? api.outputComment(element)
                    : docComment(element),
            api.pointMessages,
        );
        const withOutputHtml = api.skipping(isNotSourceOrOutput, docComment, api.pointMessages);
        api.registerKind("literate", {
            source: (/** @type {HTMLElement} */ element) => trimLines(handlers.source(element)),
            html: handlers.html,
            withOutput: {
                hasOutput: (/** @type {HTMLElement} */ element) =>
                    element.querySelector("pre.lean-output") !== null ||
                    [...element.querySelectorAll(".verso-message")].some(
                        (message) => api.pointMessages(message) !== null,
                    ),
                source: (/** @type {HTMLElement} */ element) =>
                    trimLines(withOutputText.source(element)),
                html: withOutputHtml.html,
            },
        });
    });
})();
