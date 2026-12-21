/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
*/

// Code blocks that are wider than the text column scroll sideways. This script makes each one that
// overflows focusable, so keyboard users can scroll it with the arrow keys. A block that fits isn't
// a tab stop.
(() => {
    const blocks = document.querySelectorAll("main .verso-code-block > :is(code, pre), main pre");

    /** @param {Element} block */
    const update = (block) => {
        if (block.scrollWidth > block.clientWidth) {
            block.setAttribute("tabindex", "0");
        } else {
            block.removeAttribute("tabindex");
        }
    };

    const updateAll = () => {
        for (const block of blocks) update(block);
    };
    updateAll();
    window.addEventListener("resize", updateAll);
})();
