from playwright.sync_api import expect, Page


class TestPermalink:
    def test_section_permalink(self, server: str, page: Page):
        """Test that a section's permalink has a short label and leads to the section."""
        page.goto(f"{server}/Output-Formats/")
        heading = page.locator("h1#outputs")
        expect(heading).to_have_accessible_name(
            "5. Output Formats Permalink to this section"
        )
        link = heading.get_by_role("link", name="Permalink to this section", exact=True)
        expect(link).to_have_attribute(
            "href", "find/?domain=Verso.Genre.Manual.section&name=outputs"
        )
        link.click()
        page.wait_for_url(lambda url: "/find/" not in url and url.endswith("#outputs"))
        expect(page.locator("h1#outputs")).to_contain_text("Output Formats")

    def test_docstring_permalink(self, server: str, page: Page):
        """Test that a documented name's permalink is labeled with the name."""
        page.goto(f"{server}/Output-Formats/")
        link = page.get_by_role("link", name="Permalink to Verso.dataDir", exact=True)
        expect(link).to_have_attribute(
            "href", "find/?domain=Verso.Genre.Manual.doc&name=Verso.dataDir"
        )
