/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
*/

/*
The theme switch in an article's navigation. The reader's choice is kept in local storage, and the
page's early script applies it before the page is drawn.
*/

(() => {
    const key = "verso-article-theme";
    const root = document.documentElement;

    const current = root.dataset["theme"] ?? "auto";
    for (const input of document.querySelectorAll('.theme-switch input[name="theme"]')) {
        if (!(input instanceof HTMLInputElement)) continue;
        input.checked = input.value === current;
        input.addEventListener("change", () => {
            const theme = input.value;
            if (theme === "light" || theme === "dark") {
                root.dataset["theme"] = theme;
            } else {
                delete root.dataset["theme"];
            }
            try {
                if (theme === "light" || theme === "dark") {
                    localStorage.setItem(key, theme);
                } else {
                    localStorage.removeItem(key);
                }
            } catch {
                // Without storage, the choice lasts until the page is closed.
            }
        });
    }
})();
