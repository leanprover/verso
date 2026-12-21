/*
 * Copyright (c) 2026 Lean FRO LLC. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 * Author: David Thrane Christiansen
 */

// Marks the table of contents entry of the section that the reader is in, and opens that entry and
// the entries that contain it. The stylesheet draws the mark and folds the entries that aren't
// open.

(() => {
    const nav = document.getElementById("article-nav");
    const toc = nav?.querySelector(".article-toc");
    if (!nav || !toc) return;

    /** @type {{ heading: HTMLElement, link: HTMLAnchorElement }[]} */
    const targets = [];
    for (const link of toc.querySelectorAll("a")) {
        if (!link.hash) continue;
        const heading = document.getElementById(decodeURIComponent(link.hash.slice(1)));
        if (heading) targets.push({ heading, link });
    }

    /** @type {HTMLAnchorElement | null} */
    let current = null;

    /** @param {HTMLAnchorElement | null} link */
    const mark = (link) => {
        if (link === current) return;
        current?.removeAttribute("aria-current");
        for (const open of toc.querySelectorAll("li.open")) open.classList.remove("open");
        current = link;
        if (!link) return;
        link.setAttribute("aria-current", "location");
        for (
            let item = link.closest("li");
            item;
            item = item.parentElement?.closest("li") ?? null
        ) {
            item.classList.add("open");
        }
    };

    // The current section is the last one whose heading is above a line a quarter of the way down
    // the window. At the end of the page, short final sections can't reach that line, so the line
    // moves to the bottom of the window.
    const update = () => {
        const root = document.scrollingElement ?? document.documentElement;
        const atEnd = window.scrollY + window.innerHeight >= root.scrollHeight - 2;
        const line = atEnd ? window.innerHeight : window.innerHeight / 4;
        let found = null;
        for (const target of targets) {
            if (target.heading.getBoundingClientRect().top > line) break;
            found = target.link;
        }
        mark(found);
    };

    // While the page scrolls to an entry that the reader chose, that entry stays marked, even if
    // the page ends before its heading reaches the line.
    let following = false;
    /** @type {number | undefined} */
    let followTimer;
    const stopFollowing = () => {
        following = false;
        clearTimeout(followTimer);
    };
    window.addEventListener("scrollend", stopFollowing);

    let pending = false;
    const schedule = () => {
        if (pending || following) return;
        pending = true;
        requestAnimationFrame(() => {
            pending = false;
            update();
        });
    };

    window.addEventListener("scroll", schedule, { passive: true });
    window.addEventListener("resize", schedule);
    update();

    // The search box is at the top of the column on wide screens. On narrower ones it's in a popover
    // at the top of the window, which a button in the panel opens.
    const wide = window.matchMedia("(width >= 1280px)");
    const columnMount = nav.querySelector(".article-search");
    const searchPopover = document.getElementById("article-search-popover");
    const opener = nav.querySelector(".article-search-opener");

    const focusSearch = () => document.getElementById("cb1-input")?.focus();

    const openSearch = () => {
        if (!searchPopover) return;
        if (nav.matches(":popover-open")) nav.hidePopover();
        searchPopover.showPopover();
        focusSearch();
    };

    // Moves the search box to where the layout shows it. A reader who is typing in it keeps
    // typing, so a focused box stays focused, in the popover on narrower screens.
    const placeSearch = () => {
        const box = document.getElementById("search-wrapper");
        if (!box || !columnMount || !searchPopover) return;
        const target = wide.matches ? columnMount : searchPopover;
        if (box.parentElement === target) return;
        const focused = box.contains(document.activeElement);
        target.append(box);
        if (wide.matches) {
            if (searchPopover.matches(":popover-open")) searchPopover.hidePopover();
            if (focused) focusSearch();
        } else if (focused) {
            openSearch();
        }
    };

    // The search box is added when the page finishes loading, after this script's own handlers.
    window.addEventListener("load", () => setTimeout(placeSearch));
    wide.addEventListener("change", placeSearch);
    opener?.addEventListener("click", openSearch);

    // A slash opens the search popover on narrower screens, before the search box's own handler
    // focuses the box. Typing in a text field is left alone.
    window.addEventListener(
        "keydown",
        (event) => {
            if (event.key !== "/" || event.ctrlKey || event.altKey || event.metaKey) return;
            const target = event.target;
            if (
                target instanceof HTMLElement &&
                (target.isContentEditable || target.closest("input, textarea, select"))
            ) {
                return;
            }
            if (!wide.matches && searchPopover && !searchPopover.matches(":popover-open")) {
                if (nav.matches(":popover-open")) nav.hidePopover();
                searchPopover.showPopover();
            }
        },
        { capture: true },
    );

    // The search box uses Escape to close its results. Once they're closed, Escape closes the
    // search popover.
    window.addEventListener(
        "keydown",
        (event) => {
            if (event.key !== "Escape" || !searchPopover?.matches(":popover-open")) return;
            const input = document.getElementById("cb1-input");
            if (input?.getAttribute("aria-expanded") === "true") return;
            event.stopPropagation();
            searchPopover.hidePopover();
        },
        { capture: true },
    );

    // Following a search result within the page closes the search popover.
    window.addEventListener("hashchange", () => {
        if (searchPopover?.matches(":popover-open")) searchPopover.hidePopover();
    });

    // Following a link marks its entry and closes the panel.
    toc.addEventListener("click", (event) => {
        const link = event.target instanceof Element ? event.target.closest("a") : null;
        if (!link) return;
        mark(link);
        following = true;
        clearTimeout(followTimer);
        // Browsers without `scrollend`, and links whose target is already in place, stop here.
        followTimer = setTimeout(stopFollowing, 1500);
        if (nav.matches(":popover-open")) nav.hidePopover();
    });
})();
