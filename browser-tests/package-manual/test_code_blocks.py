"""Test code block actions in browsers.

Build the package-manual example with::

    lake run versoMain test-projects/package-manual/PackageManualMain.lean \
      --output _out/package-manual

and run these tests with
``--site-dir _out/package-manual/html-multi``.
"""

import html as html_module
import re

import pytest
from playwright.sync_api import Locator, Page, expect

PAGE = "/Code-Blocks/"

PROOF = (
    "theorem add_zero' (n : Nat) : n + 0 = n := by\n"
    "  induction n with\n"
    "  | zero => rfl\n"
    "  | succ n ih => rfl\n"
)

BROKEN = "def broken : Nat := (1 +\n  ) 2\n"

TRACE_SUMMARY = "▸ [Meta.synthInstance] ✅️ Inhabited (Nat × Bool)"


def blocks(page: Page, kind: str) -> Locator:
    return page.locator(f'.verso-code-block[data-verso-code-block-kind="{kind}"]')


def can_hover(page: Page) -> bool:
    """Whether the browser reports a pointer that can hover. Headless Firefox on Linux doesn't."""
    return page.evaluate("matchMedia('(hover: hover)').matches")


def show_toolbar(block: Locator) -> None:
    """Shows a block's toolbar by hovering over the block, or by tapping it when the browser
    can't hover."""
    if can_hover(block.page):
        block.hover()
    else:
        block.click(position={"x": 2, "y": 2})


@pytest.fixture
def clipboard_page(page: Page) -> Page:
    """A page that can read the clipboard, which only Chromium grants to tests."""
    if page.context.browser.browser_type.name != "chromium":
        pytest.skip("Only Chromium grants clipboard permissions to tests")
    page.context.grant_permissions(["clipboard-read", "clipboard-write"])
    return page


def copy(page: Page, block: Locator, label: str = "Copy") -> tuple[str, str]:
    """Presses one of a block's copy buttons and returns the plain text and HTML on the
    clipboard."""
    page.evaluate("navigator.clipboard.writeText('')")
    block.hover()
    button = block.get_by_role("button", name=label, exact=True)
    button.click()
    # The button can still show "Copied" from an earlier copy, so the clipboard's text is what
    # shows that this copy has finished. The page polls for it, because `wait_for_function`
    # doesn't await an async predicate.
    contents = page.evaluate(
        """async () => {
            const deadline = Date.now() + 5000;
            while ((await navigator.clipboard.readText()) === '') {
                if (Date.now() > deadline) throw new Error('Nothing was copied');
                await new Promise((resolve) => setTimeout(resolve, 50));
            }
            const [item] = await navigator.clipboard.read();
            const text = await (await item.getType('text/plain')).text();
            const html = await (await item.getType('text/html')).text();
            return [text, html];
        }"""
    )
    expect(button).to_contain_text("Copied")
    return contents


GOALS = (
    "unsolved goals\n"
    "▾ case left\n"
    "a b : Nat\n"
    "h : a = b\n"
    "⊢ a + b = b + a\n"
    "\n"
    "▾ case right\n"
    "a b : Nat\n"
    "h : a = b\n"
    "⊢ True\n"
)


def add_blocks(page: Page, blocks_html: dict[str, tuple[str, str]]) -> None:
    """Adds code blocks to the page, each given by its ID, kind and HTML, and has the actions
    script add their buttons."""
    expect(page.get_by_role("button", name="Copy", exact=True).first).to_be_attached()
    page.evaluate(
        """(blocks) => {
            for (const [id, [kind, html]] of Object.entries(blocks)) {
                const block = document.createElement("div");
                block.className = "verso-code-block";
                block.id = id;
                block.dataset.versoCodeBlockKind = kind;
                block.innerHTML = html;
                document.querySelector("main").append(block);
            }
            // Registering a kind adds buttons to blocks that don't have them yet.
            window.versoCodeBlockActions.push((api) =>
                api.registerKind("unused", api.skipping(() => false)));
        }""",
        blocks_html,
    )


def plain(html: str) -> str:
    """The text of some HTML, without its tags."""
    return re.sub(r"<[^>]*>", "", html)


class TestToolbar:
    def test_toolbar_on_hover_and_focus(self, server: str, page: Page):
        """Test that a block's toolbar shows on hover and on keyboard focus within the block."""
        page.goto(server + PAGE)
        if not can_hover(page):
            pytest.skip("The browser reports a device without hover")
        block = blocks(page, "lean").first
        toolbar = block.locator(".verso-code-block-toolbar")
        expect(toolbar).to_have_css("opacity", "0")
        block.hover()
        expect(toolbar).to_have_css("opacity", "1")
        page.mouse.move(0, 0)
        expect(toolbar).to_have_css("opacity", "0")
        block.get_by_role("button", name="Copy", exact=True).focus()
        expect(toolbar).to_have_css("opacity", "1")

    def test_toolbar_on_tap_without_hover(self, server: str, page: Page):
        """Test that on devices without hover, a block's toolbar shows after the block is
        tapped, and hides after a tap outside it."""
        browser = page.context.browser
        if browser.browser_type.name != "chromium":
            pytest.skip("Only Chromium reports touch contexts as devices without hover")
        context = browser.new_context(has_touch=True)
        try:
            page = context.new_page()
            page.goto(server + PAGE)
            assert page.evaluate("matchMedia('(hover: none)').matches")
            block = blocks(page, "code").first
            toolbar = block.locator(":scope > .verso-code-block-toolbar")
            expect(toolbar).to_have_css("opacity", "0")
            expect(toolbar).to_have_css("pointer-events", "none")
            block.locator("pre").tap()
            expect(toolbar).to_have_css("opacity", "1")
            expect(toolbar).to_have_css("pointer-events", "auto")
            page.locator("main p").first.tap()
            expect(toolbar).to_have_css("opacity", "0")
        finally:
            context.close()

    def test_scrolls_clear_of_toolbar(self, server: str, page: Page):
        """Test that a long line scrolled all the way moves its end clear of the toolbar."""
        page.set_viewport_size({"width": 360, "height": 800})
        page.goto(server + PAGE)
        block = blocks(page, "lean").first
        expect(block.get_by_role("button", name="Copy", exact=True)).to_be_attached()
        code = block.locator(":scope > code.hl.lean.block")
        assert code.evaluate("(c) => c.scrollWidth > c.clientWidth")
        code.evaluate("(c) => { c.scrollLeft = c.scrollWidth; }")
        block.hover()
        toolbar = block.locator(":scope > .verso-code-block-toolbar").bounding_box()
        last = code.locator(".token", has_text="by").first.bounding_box()
        assert toolbar is not None and last is not None
        assert last["x"] + last["width"] <= toolbar["x"]


class TestCopy:
    def test_copy_page_blocks(self, server: str, clipboard_page: Page):
        """Test copying each kind of block on the page: code, output, traces, goals and code
        that shows a message."""
        page = clipboard_page
        page.goto(server + PAGE)
        lean = blocks(page, "lean")
        output = blocks(page, "lean-output")

        # A proof copies as its exact text, without proof states, and with styles in rich text.
        proof = lean.nth(0)
        text, html = copy(page, proof)
        assert text == PROOF
        assert "⊢" not in html
        assert "font-weight: 700" in html, "Expected keywords in bold in the rich text"

        # Expanded proof states don't split the proof's lines in the rich text.
        proof.locator(".tactic-toggle").evaluate_all(
            "(boxes) => { for (const box of boxes) box.checked = true; }"
        )
        _, html = copy(page, proof)
        lines = html_module.unescape(plain(re.sub(r"</div>|<br>", "\n", html)))
        stripped = [line.strip() for line in lines.split("\n")]
        for line in PROOF.strip().split("\n"):
            assert line.strip() in stripped

        # Code leaves out messages in hovers, and output copies as the message.
        assert copy(page, lean.nth(1))[0] == "#eval [1, 2, 3].map (· * 2)\n"
        assert copy(page, output.nth(0))[0] == "[2, 4, 6]"
        assert (
            copy(page, blocks(page, "code").nth(0))[0] == "first line\n  second line\n"
        )

        # Only code that shows a message inline gets Copy with output. Copy leaves the message
        # out, and Copy with output puts it after its line as a comment.
        with_output = page.get_by_role("button", name="Copy with output", exact=True)
        expect(with_output).to_have_count(1)
        expect(
            lean.nth(3).get_by_role("button", name="Copy with output")
        ).to_have_count(1)
        assert copy(page, lean.nth(3))[0] == BROKEN
        text, html = copy(page, lean.nth(3), "Copy with output")
        assert text == BROKEN + "  -- error: unexpected token ')'; expected term\n"
        assert "-- error" not in html
        assert "unexpected token" in plain(html)

        # Goals copy as Lean writes them, and a collapsed case as its name alone.
        goals = output.last
        text, html = copy(page, goals)
        assert text.strip() == GOALS.strip()
        assert "<span> : </span>" in html
        goals.locator(".case-label").last.click()
        text, html = copy(page, goals)
        assert text.strip().endswith("⊢ a + b = b + a\n\n▸ case right")
        assert "True" not in plain(html)

        # A trace includes only the children of expanded nodes.
        trace = output.nth(1)
        assert copy(page, trace)[0] == TRACE_SUMMARY
        trace.locator("details.trace").first.locator(":scope > summary").click()
        expanded, html = copy(page, trace)
        lines = expanded.split("\n")
        assert lines[0] == TRACE_SUMMARY.replace("▸", "▾")
        assert len(lines) > 1
        assert all(line.startswith(("  ▸ [", "  [")) for line in lines[1:]), expanded
        assert "▾&nbsp;" in html, (
            "Expected an open disclosure triangle in the rich text"
        )
        assert "&nbsp;&nbsp;▸&nbsp;" in html or "&nbsp;&nbsp;▾&nbsp;" in html, (
            "Expected indented child traces in the rich text"
        )

    def test_copy_added_blocks(self, server: str, clipboard_page: Page):
        """Test copying blocks that the page's fixture doesn't have: messages at the ends of
        commands, messages with comment delimiters, and nested blocks."""
        page = clipboard_page
        page.goto(server + PAGE)
        add_blocks(
            page,
            {
                "two-commands": (
                    "lean",
                    (
                        '<code class="hl lean block">def f := (1 +'
                        '<span class="verso-message error">oops</span></code>'
                        '<code class="hl lean block">#eval 3</code>'
                    ),
                ),
                "delimiter": (
                    "lean",
                    (
                        '<code class="hl lean block">def f := (1 +'
                        '<span class="verso-message error">a -/ b\n\nc</span></code>'
                    ),
                ),
                "outer": (
                    "code",
                    (
                        "<pre>before</pre>"
                        '<div class="verso-code-block" data-verso-code-block-kind="code">'
                        "<pre>inside</pre></div>"
                    ),
                ),
            },
        )

        # A message at the end of a command's last line comes before the next command.
        two = page.locator("#two-commands")
        text, html = copy(page, two, "Copy with output")
        assert text == "def f := (1 +\n-- error: oops\n#eval 3"
        assert plain(html).index("oops") < plain(html).index("#eval 3")
        assert copy(page, two)[0] == "def f := (1 +\n#eval 3"

        # Each line of a message is its own line comment.
        text, _ = copy(page, page.locator("#delimiter"), "Copy with output")
        assert text == "def f := (1 +\n-- error: a -/ b\n--\n-- c\n"

        # An output comment keeps the indentation of the message's first line.
        comment = page.evaluate(
            """() => new Promise((resolve) => window.versoCodeBlockActions.push((api) => {
                const pre = document.createElement("pre");
                pre.className = "hl lean lean-output information";
                pre.textContent = "  a\\n    b\\n";
                resolve(api.outputComment(pre));
            }))"""
        )
        assert comment == "-- info:   a\n--     b"

        # Only the outermost of nested blocks has a toolbar.
        outer = page.locator("#outer")
        expect(outer.locator(".verso-code-block-toolbar")).to_have_count(1)
        expect(outer.locator(":scope > .verso-code-block-toolbar")).to_have_count(1)

    def test_keyboard_copy_without_clipboard_api(
        self, server: str, clipboard_page: Page
    ):
        """Test that Copy works from the keyboard on pages that lack the clipboard API, as pages
        that aren't in a secure context do, and keeps focus so its feedback stays visible."""
        page = clipboard_page
        page.add_init_script(
            "Object.defineProperty(navigator, 'clipboard', { value: undefined, configurable: true })"
        )
        page.goto(server + PAGE)
        block = blocks(page, "code").first
        button = block.get_by_role("button", name="Copy", exact=True)
        button.focus()
        page.keyboard.press("Enter")
        expect(button).to_contain_text("Copied")
        expect(button).to_be_focused()
        expect(block.locator(".verso-code-block-toolbar")).to_have_css("opacity", "1")
        # Removing the page's own property brings back the clipboard API for reading.
        text = page.evaluate(
            "delete navigator.clipboard && navigator.clipboard.readText()"
        )
        assert text == "first line\n  second line\n"


class TestRegistration:
    def test_actions_registered_before_load(self, server: str, page: Page):
        """Test actions that are registered before the script loads: their order, their buttons,
        a malformed action, and the feedback of a failed action."""
        page.add_init_script(
            """(window.versoCodeBlockActions ??= []).push((api) => {
                api.register({
                    name: "shout",
                    label: "Shout",
                    icon: "!",
                    kinds: ["lean"],
                    order: -1,
                    appliesTo: (block) => block.source().startsWith("theorem"),
                    run: (block, feedback) => {
                        window.shouted = block.source();
                        feedback.flash("Shouted");
                    },
                });
                api.register({ name: "broken", label: "Broken", icon: "x", run: () => {} });
                api.register({
                    name: "fail", label: "Fail", icon: "!", kinds: ["code"],
                    run: () => { throw new Error("no"); },
                });
            });"""
        )
        page.goto(server + PAGE)

        expect(page.get_by_role("button", name="Shout")).to_have_count(1)
        proof = blocks(page, "lean").nth(0)
        buttons = proof.locator(".verso-code-block-action")
        expect(buttons.nth(0)).to_have_attribute("data-verso-action", "shout")
        expect(buttons.nth(1)).to_have_attribute("data-verso-action", "copy")
        show_toolbar(proof)
        shout = proof.get_by_role("button", name="Shout")
        shout.click()
        expect(shout).to_contain_text("Shouted")
        assert page.evaluate("window.shouted") == PROOF

        # The action without kinds doesn't stop the later one from getting buttons.
        expect(page.get_by_role("button", name="Fail", exact=True)).to_have_count(
            blocks(page, "code").count()
        )

        block = blocks(page, "code").first
        show_toolbar(block)
        fail_button = block.get_by_role("button", name="Fail", exact=True)
        fail_button.click()
        failed = fail_button.locator(".verso-code-block-action-feedback")
        expect(failed).to_have_text("Failed")
        expect(page.locator(".verso-code-block-action-status")).to_have_text("Failed")
        expect(failed).to_have_css("color", "rgb(203, 36, 49)")
        copy_button = block.get_by_role("button", name="Copy", exact=True)
        copy_button.click()
        copied = copy_button.locator(".verso-code-block-action-feedback")
        expect(copied).to_have_text("Copied")
        expect(copied).not_to_have_css("color", "rgb(203, 36, 49)")

    def test_registration_after_load(self, server: str, clipboard_page: Page):
        """Test registering actions and kinds after the page loads: replacing an action, and
        kinds that change which actions apply and how blocks copy."""
        page = clipboard_page
        page.goto(server + PAGE)
        expect(
            page.get_by_role("button", name="Copy", exact=True).first
        ).to_be_attached()
        code_count = blocks(page, "code").count()

        # Replacing an action doesn't duplicate its buttons.
        register = """(label) => window.versoCodeBlockActions.push((api) => api.register({
            name: "count",
            label,
            icon: "#",
            kinds: ["code"],
            run: () => {},
        }))"""
        page.evaluate(register, "Count")
        expect(page.get_by_role("button", name="Count", exact=True)).to_have_count(
            code_count
        )
        page.evaluate(register, "Count again")
        expect(page.get_by_role("button", name="Count", exact=True)).to_have_count(0)
        expect(
            page.get_by_role("button", name="Count again", exact=True)
        ).to_have_count(code_count)

        # Registering a block's kind for the first time rechecks which actions apply to it.
        add_blocks(page, {"fresh": ("fresh", "<pre>default text</pre>")})
        page.evaluate(
            """() => window.versoCodeBlockActions.push((api) => api.register({
                name: "only-default",
                label: "Only default",
                icon: "d",
                kinds: ["fresh"],
                appliesTo: (b) => b.source().includes("default"),
                run: () => {},
            }))"""
        )
        only_default = page.locator("#fresh").get_by_role(
            "button", name="Only default", exact=True
        )
        expect(only_default).to_have_count(1)
        page.evaluate(
            """() => window.versoCodeBlockActions.push((api) =>
                api.registerKind("fresh", { source: () => "custom" }))"""
        )
        expect(only_default).to_have_count(0)

        # A kind with only a text handler pastes that text as rich text too.
        page.evaluate(
            """() => window.versoCodeBlockActions.push((api) =>
                api.registerKind("code", { source: () => "extracted" }))"""
        )
        text, html = copy(page, blocks(page, "code").first)
        assert text == "extracted"
        assert plain(html) == "extracted"

        # Replacing a kind removes the buttons of actions that no longer apply.
        with_output = page.get_by_role("button", name="Copy with output", exact=True)
        expect(with_output).to_have_count(1)
        page.evaluate(
            """() => window.versoCodeBlockActions.push((api) =>
                api.registerKind("lean", api.skipping(() => false)))"""
        )
        expect(with_output).to_have_count(0)
        expect(
            blocks(page, "lean").first.get_by_role("button", name="Copy", exact=True)
        ).to_have_count(1)
