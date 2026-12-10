/*
 * Copyright (c) 2026 Lean FRO LLC. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 */
const fs = require("node:fs");
const katex = require("./katex.cjs");

const textTags = new Set(["mi", "mn", "mo", "ms", "mtext", "annotation"]);

// Record the DOM calls from KaTeX as Lean.Html JSON.
function element(tag) {
    const tree = { t: tag, a: [], c: [] };
    return {
        tree,
        style: {},
        setAttribute(name, value) {
            tree.a.push([name, String(value)]);
        },
        appendChild(node) {
            // KaTeX can insert a spacing character where MathML requires an element.
            if (typeof node === "string" && !textTags.has(tag)) {
                tree.c.push({ t: "mtext", a: [], c: node });
            } else {
                tree.c.push(node.tree ?? node);
            }
        },
    };
}

globalThis.document = {
    createElement: element,
    createElementNS: (_namespace, tag) => element(tag),
    createTextNode: (text) => text,
    createDocumentFragment() {
        const tree = [];
        return { tree, appendChild: (node) => tree.push(node.tree ?? node) };
    },
};

const formulas = JSON.parse(fs.readFileSync(0, "utf8"));
const trees = formulas.map(([tex, displayMode]) => {
    const root = element("span");
    katex.render(tex, root, { output: "mathml", displayMode, trust: false });
    return root.tree.c;
});

process.stdout.write(JSON.stringify(trees));
