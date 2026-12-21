/*
 * Copyright (c) 2026 Lean FRO LLC. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 * Author: David Thrane Christiansen
 */

// @ts-check

/*
 * Code block actions: buttons at the top right of each code block, such as Copy.
 *
 * Code blocks are elements with the class `verso-code-block`, and their kind is in
 * `data-verso-code-block-kind`. The built-in kinds are `lean` (highlighted Lean code),
 * `lean-output` (a message from Lean) and `code` (code without further structure). Copy applies
 * to the built-in kinds and to every kind that a script registers.
 *
 * Scripts register actions and kinds through `window.versoCodeBlockActions`. Page scripts may run
 * in any order, so registration goes through `push`, which works before and after this script has
 * loaded:
 *
 *     (window.versoCodeBlockActions ??= []).push((api) => api.register({ ... }));
 */

/**
 * @typedef {object} CodeBlock
 * @property {HTMLElement} element  The block's `.verso-code-block` element.
 * @property {string} kind          The block's kind.
 * @property {() => string} source  Extracts the block's text, following the page's current state.
 * @property {() => HTMLElement} html  Makes a styled copy of the block for pasting as rich text.
 * @property {{source: () => string, html: () => HTMLElement} | null} withOutput
 *     Copies the block together with its output, when the block has output.
 */

/**
 * @typedef {object} ActionFeedback
 * @property {(text: string) => void} flash  Shows `text` beside the button for two seconds.
 */

/**
 * @typedef {object} CodeBlockAction
 * @property {string} name   Identifies the action. Registering a name again replaces the action.
 * @property {string} label  The button's tooltip and accessible label.
 * @property {SVGElement | string} icon  The button's icon: an element, or a short text glyph.
 * @property {string[]} kinds  The kinds of block that get the button.
 * @property {(block: CodeBlock) => boolean} [appliesTo]  Decides from the block's contents.
 * @property {number} [order]  Buttons appear in ascending order. Defaults to 0.
 * @property {(block: CodeBlock, feedback: ActionFeedback) => void | Promise<void>} run
 *     Performs the action. An exception makes the button show "Failed".
 */

/**
 * @typedef {object} CodeBlockKindHandlers
 * @property {(element: HTMLElement) => string} source  Extracts the block's text.
 * @property {(element: HTMLElement) => HTMLElement} [html]  Makes a copy for pasting as rich text.
 * @property {OutputHandlers} [withOutput]  Copies the block together with its output.
 */

/**
 * Copies a block together with its output. In text, each message is a comment that gives its
 * severity. In rich text, messages keep their styles.
 * @typedef {object} OutputHandlers
 * @property {(element: HTMLElement) => boolean} hasOutput  Whether the block has output.
 * @property {(element: HTMLElement) => string} source  Extracts the text with output comments.
 * @property {(element: HTMLElement) => HTMLElement} html  Makes a styled copy with the output.
 */

/**
 * Gives the messages that belong after the line that an element is on, or `null` when the element
 * isn't a message. The element itself is left out of the copy.
 * @typedef {(element: Element) => Element[] | null} Attachment
 */

/**
 * Gives the text that stands for an element in a copy, or `null` to keep the element. The text is
 * on lines of its own.
 * @typedef {(element: Element) => string | null} Replacement
 */

/**
 * @typedef {object} CodeBlockActionsApi
 * @property {(action: CodeBlockAction) => void} register  Adds or replaces an action.
 * @property {(kind: string, handlers: CodeBlockKindHandlers) => void} registerKind
 *     Adds or replaces a kind of code block.
 * @property {(skip: (element: Element) => boolean, replace?: Replacement, attach?: Attachment) => CodeBlockKindHandlers} skipping
 *     Makes handlers that leave out the elements that `skip` accepts, that replace elements as
 *     `replace` says, and that put messages after their lines as `attach` says.
 * @property {Attachment} pointMessages
 *     Attaches the messages that Lean code shows inline at a single position.
 * @property {(message: Element) => string} outputComment
 *     Writes a message as line comments that give its severity, such as `-- info: 15`.
 * @property {(fn: (api: CodeBlockActionsApi) => void) => void} push
 *     Calls a function with the API, for scripts that run after this one.
 */

(() => {
    "use strict";

    const windowAny = /** @type {any} */ (window);
    /** @type {unknown} */
    const existing = windowAny.versoCodeBlockActions;
    if (existing && !Array.isArray(existing)) return;
    /** @type {Array<(api: CodeBlockActionsApi) => void>} */
    const queued = Array.isArray(existing) ? existing : [];

    const toolbarClass = "verso-code-block-toolbar";

    /**
     * Elements that are never part of a block's text: the toolbar, form controls, scripts,
     * elements that renderers mark as not being source, and output that the page hides.
     * @param {Element} element
     */
    const alwaysSkipped = (element) =>
        element.classList.contains(toolbarClass) ||
        element.matches("input, script, style, [data-verso-not-source]") ||
        isHiddenOutput(element);

    /**
     * Keeps every element.
     * @type {Replacement}
     */
    const keep = () => null;

    /**
     * Attaches nothing.
     * @type {Attachment}
     */
    const attachNothing = () => null;

    /**
     * Whether an element starts on a line of its own in a block's text.
     * @param {Element} element
     */
    const isBlockElement = (element) =>
        element.matches(
            "div, p, pre, li, ul, ol, code.block, h1, h2, h3, h4, h5, h6, blockquote, table, tr, dl, dt, dd",
        );

    /**
     * The text of a text node, without soft hyphens, which mark places to break long names.
     * @param {Node} node
     * @returns {string}
     */
    const nodeText = (node) => (node.textContent ?? "").replaceAll("\u00ad", "");

    /**
     * The leading whitespace of the last line of a text.
     * @param {string} text
     */
    const lastLineIndent = (text) => {
        const line = text.slice(text.lastIndexOf("\n") + 1);
        return line.slice(0, line.length - line.trimStart().length);
    };

    /**
     * Extracts text from a node, leaving out skipped elements. A `<br>` is a line break. Block
     * elements start on new lines, and a replaced element's text goes on lines of its own. The
     * messages of an attached element follow the line that it is on, as comments.
     * @param {Node} root
     * @param {(element: Element) => boolean} skip
     * @param {Replacement} [replace]
     * @param {Attachment} [attach]
     * @returns {string}
     */
    const textOf = (root, skip, replace = keep, attach = attachNothing) => {
        let text = "";
        /** @type {string[]} */
        let pending = [];
        const flush = () => {
            const indent = lastLineIndent(text.endsWith("\n") ? text.slice(0, -1) : text);
            if (text !== "" && !text.endsWith("\n")) text += "\n";
            for (const comment of pending) text += `${indentLines(comment, indent)}\n`;
            pending = [];
        };
        /** Ends the current line, followed by the pending messages. */
        const endLine = () => {
            if (pending.length > 0) flush();
            else if (text !== "" && !text.endsWith("\n")) text += "\n";
        };
        /** @param {string} chunk */
        const appendText = (chunk) => {
            const newline = chunk.indexOf("\n");
            if (pending.length === 0 || newline < 0) {
                text += chunk;
                return;
            }
            text += chunk.slice(0, newline);
            flush();
            text += chunk.slice(newline + 1);
        };
        /** @param {Node} node */
        const walk = (node) => {
            if (node.nodeType === Node.TEXT_NODE) {
                appendText(nodeText(node));
                return;
            }
            if (!(node instanceof Element)) return;
            const messages = attach(node);
            if (messages !== null) {
                pending.push(...messages.map(outputComment));
                return;
            }
            if (alwaysSkipped(node) || skip(node)) return;
            if (node.tagName === "BR") {
                appendText("\n");
                return;
            }
            const replacement = replace(node);
            if (replacement !== null) {
                endLine();
                text += `${replacement}\n`;
                return;
            }
            if (isBlockElement(node)) endLine();
            if (node.matches("td, th") && node.previousElementSibling) appendText(" | ");
            for (const child of node.childNodes) walk(child);
        };
        for (const child of root.childNodes) walk(child);
        if (pending.length > 0) flush();
        return text;
    };

    /** A non-breaking space, which keeps its width when pasted. */
    const nbsp = "\u00a0";

    /**
     * The disclosure triangle for a trace: pointing down when the trace is expanded, and right
     * when it is collapsed.
     * @param {HTMLDetailsElement} trace
     */
    const traceTriangle = (trace) => (trace.open ? "\u25be" : "\u25b8");

    /**
     * The text that starts a trace line in a pasted copy. A child of a trace is indented by its
     * depth. A trace's summary starts with a triangle that shows whether it is expanded, and a child
     * without children of its own lines up with the triangles beside it.
     * @param {Element} element
     */
    const tracePrefix = (element) => {
        /** The number of trace child lists that contain an element. */
        const depth = () => {
            let n = 0;
            for (let e = element.parentElement; e; e = e.parentElement) {
                if (e.matches("ul.trace-children")) n++;
            }
            return n;
        };
        const parent = element.parentElement;
        if (element.tagName === "SUMMARY" && parent instanceof HTMLDetailsElement) {
            if (!parent.classList.contains("trace")) return "";
            return nbsp.repeat(2 * depth()) + traceTriangle(parent) + nbsp;
        }
        if (element.matches("ul.trace-children > li:not(:has(> details.trace))")) {
            return nbsp.repeat(2 * depth());
        }
        return "";
    };

    /**
     * The text that the page shows with CSS before an element's contents: a case's disclosure
     * triangle, followed by `space`, and the word "case" before a case's name.
     * @param {Element} element
     * @param {string} space
     */
    const shownPrefix = (element, space) => {
        if (element.matches(".case-label")) {
            const box = element.parentElement && caseCheckbox(element.parentElement);
            return box ? (box.checked ? "\u25be" : "\u25b8") + space : "";
        }
        if (element.matches(".goal-name")) return "case ";
        return "";
    };

    /**
     * The text that a copy has in place of an element's contents, where the page shows the
     * contents with spacing from CSS: the colon between a hypothesis's names and its type.
     * @param {Element} element
     * @returns {string | null}
     */
    const shownText = (element) => (element.matches(".hypothesis > .colon") ? " : " : null);

    /** The displays that start a new line in a pasted copy. Other elements stay in their line. */
    const blockDisplays = ["block", "list-item", "flow-root", "table", "table-row", "flex", "grid"];

    /**
     * Whether an element starts a new line in a pasted copy. The items of an inline grid or flex
     * container, such as an expanded proof state's tactic, stay in their line.
     * @param {Element} element
     * @param {CSSStyleDeclaration} computed
     */
    const startsLine = (element, computed) => {
        if (!blockDisplays.includes(computed.display)) return false;
        const parent = element.parentElement;
        if (!parent) return true;
        const parentDisplay = getComputedStyle(parent).display;
        return parentDisplay !== "inline-grid" && parentDisplay !== "inline-flex";
    };

    /** The computed properties that a pasted copy keeps. */
    const copiedStyles = [
        "color",
        "background-color",
        "font-weight",
        "font-style",
        "text-decoration-line",
    ];

    /**
     * Makes a copy of an element for pasting, leaving out skipped elements. Each element keeps the
     * computed styles that differ from its parent's. Block-level elements become `div`s and others
     * become `span`s, except links, which keep their absolute targets. Traces get disclosure
     * triangles and indentation as text. A replaced element becomes a `div` with its text and
     * color.
     * The messages of an attached element follow the line that it is on.
     * @param {Element} root
     * @param {(element: Element) => boolean} skip
     * @param {Replacement} [replace]
     * @param {Attachment} [attach]
     * @returns {HTMLElement | null}
     */
    const styledCopy = (root, skip, replace = keep, attach = attachNothing) => {
        /** @type {HTMLElement[]} */
        let pending = [];
        /**
         * @param {Element} element
         * @param {CSSStyleDeclaration | null} parentStyle
         * @returns {HTMLElement | null}
         */
        const copyOf = (element, parentStyle) => {
            if (alwaysSkipped(element) || skip(element)) return null;
            const computed = getComputedStyle(element);
            const replacement = replace(element);
            if (replacement !== null) {
                const copy = document.createElement("div");
                copy.style.setProperty("color", computed.getPropertyValue("color"));
                copy.style.setProperty("white-space", "pre-wrap");
                copy.append(replacement);
                return copy;
            }
            const isLink = element instanceof HTMLAnchorElement && element.href !== "";
            const isBlock = startsLine(element, computed);
            const copy = document.createElement(isLink ? "a" : isBlock ? "div" : "span");
            if (isLink) copy.setAttribute("href", /** @type {HTMLAnchorElement} */ (element).href);
            for (const property of copiedStyles) {
                const value = computed.getPropertyValue(property);
                if (parentStyle && parentStyle.getPropertyValue(property) === value) continue;
                if (property === "background-color" && value === "rgba(0, 0, 0, 0)") continue;
                copy.style.setProperty(property, value);
            }
            const prefix = tracePrefix(element) + shownPrefix(element, nbsp);
            if (prefix !== "") copy.append(prefix);
            const shown = shownText(element);
            if (shown !== null) {
                copy.append(shown);
                return copy;
            }
            for (const child of element.childNodes) {
                if (child.nodeType === Node.TEXT_NODE) {
                    const chunk = nodeText(child);
                    const newline = chunk.indexOf("\n");
                    if (pending.length === 0 || newline < 0) {
                        copy.append(chunk);
                    } else {
                        copy.append(
                            chunk.slice(0, newline + 1),
                            ...pending,
                            chunk.slice(newline + 1),
                        );
                        pending = [];
                    }
                } else if (child instanceof Element) {
                    const messages = attach(child);
                    if (messages !== null) {
                        pending.push(...messages.map(styledMessage));
                        continue;
                    }
                    if (child.tagName === "BR") {
                        copy.append("\n", ...pending);
                        pending = [];
                        continue;
                    }
                    // A block element starts a new line, so the pending messages come before it.
                    if (pending.length > 0 && (isBlockElement(child) || replace(child) !== null)) {
                        copy.append(...pending);
                        pending = [];
                    }
                    const childCopy = copyOf(child, computed);
                    if (childCopy) copy.append(childCopy);
                }
            }
            return copy;
        };
        const copy = copyOf(root, null);
        if (copy && pending.length > 0) copy.append(...pending);
        return copy;
    };

    /**
     * Wraps a styled copy in a monospace `pre`.
     * @param {HTMLElement | null} content
     */
    const asPre = (content) => {
        const pre = document.createElement("pre");
        pre.style.setProperty("font-family", "monospace");
        if (content) pre.append(content);
        return pre;
    };

    /**
     * Makes handlers that leave out the elements that `skip` accepts, that replace elements as
     * `replace` says, and that put messages after their lines as `attach` says.
     * @param {(element: Element) => boolean} skip
     * @param {Replacement} [replace]
     * @param {Attachment} [attach]
     * @returns {CodeBlockKindHandlers}
     */
    const skipping = (skip, replace = keep, attach = attachNothing) => ({
        source: (element) => textOf(element, skip, replace, attach),
        html: (element) => asPre(styledCopy(element, skip, replace, attach)),
    });

    /**
     * Whether an element is a message that Lean code shows inline at a single position. Other
     * messages are in hovers or are separate output.
     * @param {Element} element
     */
    const isPointMessage = (element) =>
        element.matches(".verso-message") && !element.closest(".hover-container, .lean-output");

    /**
     * Attaches the messages that Lean code shows inline at a single position.
     * @type {Attachment}
     */
    const pointMessages = (element) => (isPointMessage(element) ? [element] : null);

    /**
     * Whether an element in Lean code is not part of the code's text: a proof state, the control
     * that shows it, or a message.
     * @param {Element} element
     */
    const isNotLeanSource = (element) =>
        element.matches(".tactic-state, .tactic-toggle, .hover-container") ||
        isPointMessage(element);

    /**
     * Whether an element is hidden in Lean output: the children of a collapsed trace, the
     * contents of a collapsed case, and the "Expand..." label of summarized output.
     * @param {Element} element
     */
    function isHiddenOutput(element) {
        const parent = element.parentElement;
        if (parent instanceof HTMLDetailsElement && parent.classList.contains("trace")) {
            return !parent.open && element.tagName !== "SUMMARY";
        }
        if (parent instanceof HTMLDetailsElement && parent.classList.contains("lean-output")) {
            return element.tagName === "SUMMARY";
        }
        if (parent?.matches(".labeled-case") && !element.matches(".case-label")) {
            return caseCheckbox(parent)?.checked === false;
        }
        return false;
    }

    /**
     * The checkbox that expands and collapses a case of a goal, if the case has one.
     * @param {Element} labeledCase
     * @returns {HTMLInputElement | null}
     */
    function caseCheckbox(labeledCase) {
        return labeledCase.querySelector(":scope > .case-label > input[type=checkbox]");
    }

    /**
     * Indents every line of a text.
     * @param {string} text
     * @param {string} indent
     */
    const indentLines = (text, indent) =>
        text
            .split("\n")
            .map((line) => indent + line)
            .join("\n");

    /** The parts of a goal that start their own lines. */
    const goalLines = ".goal, .case-label, .hypotheses, .hypothesis, .conclusion";

    /**
     * Extracts the text of Lean output. A trace's summary starts with its disclosure triangle.
     * Each child of an expanded trace is on its own line, indented two spaces more than the trace.
     * A goal is in Lean's form, with a disclosure triangle before its case: the case, each
     * hypothesis and the conclusion are on their own lines, and a blank line separates goals.
     * @param {Node} node
     * @returns {string}
     */
    const outputText = (node) => {
        if (node.nodeType === Node.TEXT_NODE) {
            const text = nodeText(node);
            // Lean separates the names of hypotheses that share a type with ordinary spaces.
            return node.parentElement?.closest(".hypothesis > .name")
                ? text.replaceAll(nbsp, " ")
                : text;
        }
        if (!(node instanceof Element)) return "";
        if (alwaysSkipped(node)) return "";
        if (node.tagName === "BR") return "\n";
        const parent = node.parentElement;
        if (node.tagName === "SUMMARY" && parent instanceof HTMLDetailsElement) {
            if (parent.classList.contains("trace")) {
                let text = `${traceTriangle(parent)} `;
                for (const child of node.childNodes) text += outputText(child);
                return text;
            }
        }
        if (node.matches("ul.trace-children")) {
            let text = "";
            for (const item of node.children) text += `\n${indentLines(outputText(item), "  ")}`;
            return text;
        }
        const shown = shownText(node);
        if (shown !== null) return shown;
        let text = shownPrefix(node, " ");
        for (const child of node.childNodes) {
            const childText = outputText(child);
            if (childText === "") continue;
            if (child instanceof Element && child.matches(goalLines) && text !== "") {
                if (!text.endsWith("\n")) text += "\n";
                if (child.matches(".goal") && child.previousElementSibling?.matches(".goal")) {
                    text += "\n";
                }
            }
            text += childText;
        }
        return text;
    };

    /** Lean's names for message severities, by the classes that mark them. */
    const severityLabels = [
        ["error", "error"],
        ["warning", "warning"],
        ["information", "info"],
    ];

    /**
     * Writes a message as line comments that give its severity, such as `-- info: 15`. Each line
     * of the message is its own comment.
     * @param {Element} message
     */
    const outputComment = (message) => {
        const marked = message.closest(".error, .warning, .information");
        const label =
            severityLabels.find(([cls]) => marked?.classList.contains(cls ?? ""))?.[1] ?? "info";
        const lines = `${label}: ${outputText(message).replace(/^\n+/, "").trimEnd()}`.split("\n");
        return lines.map((line) => (line === "" ? "--" : `-- ${line}`)).join("\n");
    };

    /**
     * Makes a styled copy of a message for pasting after its line.
     * @param {Element} message
     */
    const styledMessage = (message) => {
        const line = document.createElement("div");
        const copy = styledCopy(message, () => false);
        if (copy) line.append(copy);
        return line;
    };

    /**
     * Copies Lean code with the messages that it shows inline. Messages in hovers aren't visible
     * in the code, so they aren't copied.
     * @type {OutputHandlers}
     */
    const leanWithOutput = {
        hasOutput: (element) =>
            [...element.querySelectorAll(".verso-message")].some(isPointMessage),
        source: (element) => textOf(element, isNotLeanSource, keep, pointMessages),
        html: (element) => asPre(styledCopy(element, isNotLeanSource, keep, pointMessages)),
    };

    /** @type {Map<string, CodeBlockKindHandlers>} */
    const kinds = new Map([
        ["lean", { ...skipping(isNotLeanSource), withOutput: leanWithOutput }],
        [
            "lean-output",
            {
                source: (element) => outputText(element),
                html: (element) => asPre(styledCopy(element, () => false)),
            },
        ],
        ["code", skipping(() => false)],
    ]);

    /** The handlers for kinds that nothing registered. */
    const defaultHandlers = skipping(() => false);

    /** @type {Map<string, {action: CodeBlockAction, sequence: number}>} */
    const actions = new Map();
    let sequence = 0;
    let ready = false;

    /**
     * Describes a block for actions.
     * @param {HTMLElement} element
     * @returns {CodeBlock}
     */
    const describe = (element) => {
        const kind = element.dataset["versoCodeBlockKind"] ?? "";
        const handlers = () => kinds.get(kind) ?? defaultHandlers;
        return {
            element,
            kind,
            source: () => handlers().source(element),
            html: () => {
                const { html, source } = handlers();
                if (html) return html(element);
                // A kind without a rich text copy pastes its text unstyled.
                const pre = asPre(null);
                pre.textContent = source(element);
                return pre;
            },
            get withOutput() {
                const output = handlers().withOutput;
                if (!output || !output.hasOutput(element)) return null;
                return { source: () => output.source(element), html: () => output.html(element) };
            },
        };
    };

    /**
     * Finds or makes a block's toolbar.
     * @param {HTMLElement} element
     */
    const toolbarOf = (element) => {
        for (const child of element.children) {
            if (child.classList.contains(toolbarClass)) return /** @type {HTMLElement} */ (child);
        }
        const toolbar = document.createElement("div");
        toolbar.className = toolbarClass;
        element.prepend(toolbar);
        return toolbar;
    };

    /**
     * Makes the button for an action on a block.
     * @param {CodeBlockAction} action
     * @param {number} actionSequence
     * @param {CodeBlock} block
     */
    const makeButton = (action, actionSequence, block) => {
        const button = document.createElement("button");
        button.type = "button";
        button.className = "verso-code-block-action";
        button.dataset["versoAction"] = action.name;
        button.dataset["versoOrder"] = String(action.order ?? 0);
        button.dataset["versoSequence"] = String(actionSequence);
        button.title = action.label;
        button.setAttribute("aria-label", action.label);
        const icon = document.createElement("span");
        icon.className = "verso-code-block-action-icon";
        icon.setAttribute("aria-hidden", "true");
        if (typeof action.icon === "string") icon.textContent = action.icon;
        else icon.append(action.icon.cloneNode(true));
        const feedbackText = document.createElement("span");
        feedbackText.className = "verso-code-block-action-feedback";
        feedbackText.setAttribute("aria-hidden", "true");
        button.append(icon, feedbackText);

        /** @type {ReturnType<typeof setTimeout> | undefined} */
        let timer;
        /**
         * Shows a short message on the button, in the failure color if the action failed.
         * @param {string} text
         * @param {boolean} [failed]
         */
        const flash = (text, failed = false) => {
            feedbackText.textContent = text;
            feedbackText.toggleAttribute("data-verso-failed", failed);
            announce(text);
            clearTimeout(timer);
            timer = setTimeout(() => {
                feedbackText.textContent = "";
            }, 2000);
        };
        /** @type {ActionFeedback} */
        const feedback = { flash: (text) => flash(text) };
        let running = false;
        button.addEventListener("click", async () => {
            if (running) return;
            running = true;
            button.setAttribute("aria-disabled", "true");
            try {
                await action.run(block, feedback);
            } catch (err) {
                console.error(`Code block action ${action.name} failed:`, err);
                flash("Failed", true);
            } finally {
                running = false;
                button.removeAttribute("aria-disabled");
            }
        });
        return button;
    };

    /**
     * Inserts a button among a toolbar's buttons, in order.
     * @param {HTMLElement} toolbar
     * @param {HTMLButtonElement} button
     */
    const insertInOrder = (toolbar, button) => {
        /** @param {HTMLElement} b */
        const key = (b) => ({
            order: Number(b.dataset["versoOrder"]),
            seq: Number(b.dataset["versoSequence"]),
        });
        const { order, seq } = key(button);
        for (const other of toolbar.children) {
            const theirs = key(/** @type {HTMLElement} */ (other));
            if (theirs.order > order || (theirs.order === order && theirs.seq > seq)) {
                toolbar.insertBefore(button, other);
                return;
            }
        }
        toolbar.append(button);
    };

    /**
     * Adds an action's button to every block that it applies to. A block inside another block
     * doesn't get buttons, because the outer block's actions include it.
     * @param {CodeBlockAction} action
     * @param {number} actionSequence
     */
    const addButtons = (action, actionSequence) => {
        for (const element of document.querySelectorAll(".verso-code-block")) {
            if (!(element instanceof HTMLElement)) continue;
            if (element.parentElement?.closest(".verso-code-block")) continue;
            const block = describe(element);
            if (!action.kinds.includes(block.kind)) continue;
            if (hasButton(element, action.name)) continue;
            if (action.appliesTo) {
                let applies = false;
                try {
                    applies = action.appliesTo(block);
                } catch (err) {
                    console.error(`Code block action ${action.name} failed to check a block:`, err);
                }
                if (!applies) continue;
            }
            insertInOrder(toolbarOf(element), makeButton(action, actionSequence, block));
        }
    };

    /** Adds every action's buttons to the blocks that they apply to. */
    const addAllButtons = () => {
        const ordered = [...actions.values()].sort((a, b) => a.sequence - b.sequence);
        for (const { action, sequence: actionSequence } of ordered) {
            try {
                addButtons(action, actionSequence);
            } catch (err) {
                console.error(`Code block action ${action.name} failed to add its buttons:`, err);
            }
        }
        updateToolbarRoom();
    };

    /**
     * Adds room for each block's toolbar at the end of the block's content that scrolls sideways,
     * so that a line scrolled all the way can move its last characters clear of the toolbar. The
     * room is end padding beyond the content's own. All sizes are read before any is written.
     */
    const updateToolbarRoom = () => {
        /** @type {[HTMLElement, number][]} */
        const changes = [];
        for (const toolbar of document.querySelectorAll(`.verso-code-block > .${toolbarClass}`)) {
            if (!(toolbar instanceof HTMLElement)) continue;
            const toolbarLeft = toolbar.getBoundingClientRect().left;
            for (const content of toolbar.parentElement?.children ?? []) {
                if (content === toolbar || !(content instanceof HTMLElement)) continue;
                const style = getComputedStyle(content);
                if (style.overflowX !== "auto" && style.overflowX !== "scroll") continue;
                content.dataset["versoBasePadding"] ??= style.paddingInlineEnd;
                const base = parseFloat(content.dataset["versoBasePadding"] ?? "0") || 0;
                const room = Math.max(0, content.getBoundingClientRect().right - toolbarLeft);
                changes.push([content, base + room]);
            }
        }
        for (const [content, padding] of changes) {
            content.style.paddingInlineEnd = `${padding}px`;
        }
    };

    /**
     * Whether a block's toolbar already has an action's button.
     * @param {HTMLElement} element
     * @param {string} name
     */
    const hasButton = (element, name) =>
        element.querySelector(
            `:scope > .${toolbarClass} > [data-verso-action="${CSS.escape(name)}"]`,
        ) !== null;

    /**
     * Removes an action's buttons.
     * @param {string} name
     */
    const removeButtons = (name) => {
        for (const button of document.querySelectorAll(
            `.${toolbarClass} > [data-verso-action="${CSS.escape(name)}"]`,
        )) {
            button.remove();
        }
    };

    /**
     * Removes every button from the blocks of a kind.
     * @param {string} kind
     */
    const removeKindButtons = (kind) => {
        for (const block of document.querySelectorAll(
            `.verso-code-block[data-verso-code-block-kind="${CSS.escape(kind)}"]`,
        )) {
            for (const child of block.children) {
                if (child.classList.contains(toolbarClass)) child.replaceChildren();
            }
        }
    };

    /** The kinds that Copy applies to, which grow as scripts register kinds. */
    const copyKinds = ["lean", "lean-output", "code"];

    /** @type {CodeBlockActionsApi} */
    const api = {
        register: (action) => {
            const entry = { action, sequence: sequence++ };
            if (ready && actions.has(action.name)) removeButtons(action.name);
            actions.set(action.name, entry);
            if (!ready) return;
            addButtons(action, entry.sequence);
            updateToolbarRoom();
        },
        registerKind: (kind, handlers) => {
            kinds.set(kind, handlers);
            if (!copyKinds.includes(kind)) copyKinds.push(kind);
            if (!ready) return;
            // Registering a kind can change which actions apply to its blocks, so their buttons
            // are made again.
            removeKindButtons(kind);
            addAllButtons();
        },
        skipping,
        pointMessages,
        outputComment,
        push: (fn) => {
            try {
                fn(api);
            } catch (err) {
                console.error("Code block action registration failed:", err);
            }
        },
    };

    const copyIcon = () => {
        const ns = "http://www.w3.org/2000/svg";
        const svg = document.createElementNS(ns, "svg");
        svg.setAttribute("viewBox", "0 0 16 16");
        svg.setAttribute("fill", "none");
        svg.setAttribute("stroke", "currentColor");
        svg.setAttribute("stroke-width", "1.5");
        for (const [x, y] of [
            [5, 5],
            [2, 2],
        ]) {
            const rect = document.createElementNS(ns, "rect");
            rect.setAttribute("x", String(x));
            rect.setAttribute("y", String(y));
            rect.setAttribute("width", "9");
            rect.setAttribute("height", "9");
            rect.setAttribute("rx", "1.5");
            svg.append(rect);
        }
        return svg;
    };

    /** @type {HTMLElement | null} */
    let announcer = null;

    /**
     * Tells screen readers what an action did, through a status region that the page shares. The
     * region is emptied first so that the same message is announced again.
     * @param {string} text
     */
    const announce = (text) => {
        if (!announcer) {
            announcer = document.createElement("div");
            announcer.className = "verso-code-block-action-status";
            announcer.setAttribute("role", "status");
            document.body.append(announcer);
        }
        const region = announcer;
        region.textContent = "";
        setTimeout(() => {
            region.textContent = text;
        }, 100);
    };

    /**
     * Copies text and rich text with the browser's copy command, which works outside secure
     * contexts. It selects a hidden text area for the command and then returns focus.
     * @param {string} text
     * @param {string} markup
     * @returns {boolean} Whether the browser copied.
     */
    const copyCommand = (text, markup) => {
        const area = document.createElement("textarea");
        area.value = text;
        area.readOnly = true;
        area.style.position = "fixed";
        area.style.top = "0";
        area.style.left = "0";
        area.style.opacity = "0";
        area.style.pointerEvents = "none";
        document.body.append(area);
        const focused = document.activeElement;
        area.focus({ preventScroll: true });
        area.select();
        /** @param {ClipboardEvent} event */
        const onCopy = (event) => {
            event.clipboardData?.setData("text/plain", text);
            event.clipboardData?.setData("text/html", markup);
            event.preventDefault();
        };
        document.addEventListener("copy", onCopy);
        try {
            return document.execCommand("copy");
        } finally {
            document.removeEventListener("copy", onCopy);
            area.remove();
            if (focused instanceof HTMLElement) focused.focus();
        }
    };

    /**
     * Writes text and rich text to the clipboard. When the clipboard API is missing or refuses,
     * it uses the browser's copy command, and then plain text through the clipboard API.
     * @param {string} text
     * @param {() => HTMLElement} html
     */
    const writeClipboard = async (text, html) => {
        const markup = html().outerHTML;
        if (typeof ClipboardItem !== "undefined" && navigator.clipboard?.write) {
            try {
                await navigator.clipboard.write([
                    new ClipboardItem({
                        "text/plain": new Blob([text], { type: "text/plain" }),
                        "text/html": new Blob([markup], { type: "text/html" }),
                    }),
                ]);
                return;
            } catch (err) {
                console.warn("Writing rich text to the clipboard failed:", err);
            }
        }
        if (copyCommand(text, markup)) return;
        if (navigator.clipboard?.writeText) {
            await navigator.clipboard.writeText(text);
            return;
        }
        throw new Error("The browser refused to copy");
    };

    /** An icon of a page with lines of text below it, for copying with output. */
    const copyWithOutputIcon = () => {
        const ns = "http://www.w3.org/2000/svg";
        const svg = document.createElementNS(ns, "svg");
        svg.setAttribute("viewBox", "0 0 16 16");
        svg.setAttribute("fill", "none");
        svg.setAttribute("stroke", "currentColor");
        svg.setAttribute("stroke-width", "1.5");
        const rect = document.createElementNS(ns, "rect");
        for (const [attr, value] of [
            ["x", "2"],
            ["y", "2"],
            ["width", "12"],
            ["height", "7"],
            ["rx", "1.5"],
        ]) {
            rect.setAttribute(attr ?? "", value ?? "");
        }
        svg.append(rect);
        for (const y of [12, 14.5]) {
            const line = document.createElementNS(ns, "line");
            line.setAttribute("x1", "2");
            line.setAttribute("x2", y === 12 ? "14" : "10");
            line.setAttribute("y1", String(y));
            line.setAttribute("y2", String(y));
            svg.append(line);
        }
        return svg;
    };

    api.register({
        name: "copy",
        label: "Copy",
        icon: copyIcon(),
        kinds: copyKinds,
        run: async (block, feedback) => {
            await writeClipboard(block.source(), block.html);
            feedback.flash("Copied");
        },
    });

    api.register({
        name: "copy-with-output",
        label: "Copy with output",
        icon: copyWithOutputIcon(),
        kinds: copyKinds,
        appliesTo: (block) => block.withOutput !== null,
        run: async (block, feedback) => {
            const output = block.withOutput;
            if (!output) return;
            await writeClipboard(output.source(), output.html);
            feedback.flash("Copied");
        },
    });

    windowAny.versoCodeBlockActions = api;
    for (const fn of queued) api.push(fn);

    /**
     * Marks the block that was tapped last, so that devices without hover can show its toolbar.
     * A tap outside every block clears the mark.
     * @param {Event} event
     */
    const markTappedBlock = (event) => {
        const target = event.target instanceof Element ? event.target : null;
        let tapped = null;
        for (
            let e = target?.closest(".verso-code-block");
            e;
            e = e.parentElement?.closest(".verso-code-block")
        ) {
            tapped = e;
        }
        for (const block of document.querySelectorAll("[data-verso-toolbar-shown]")) {
            if (block !== tapped) block.removeAttribute("data-verso-toolbar-shown");
        }
        tapped?.setAttribute("data-verso-toolbar-shown", "");
    };

    const start = () => {
        ready = true;
        addAllButtons();
        document.addEventListener("click", markTappedBlock);
    };
    if (document.readyState === "loading") {
        document.addEventListener("DOMContentLoaded", start);
    } else {
        start();
    }
})();
