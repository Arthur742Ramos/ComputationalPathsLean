#!/usr/bin/env python3
"""Regression tests for the deterministic registry-to-index generator."""
from pathlib import Path
import re
import tempfile
import unittest

from generate_main_results import (
    OUTPUT, REGISTRY, ROOT, heading_anchor, parse_registry, registry_ref,
    render_index, source_ref,
)


def registry(body: str) -> str:
    return (
        "namespace ComputationalPaths.MainResults\n"
        "/-! ## Example scope\n\nThe scope description. -/\n\n"
        + body
        + "\nend ComputationalPaths.MainResults\n"
    )


class RegistryTests(unittest.TestCase):
    def test_grouped_claims_and_multiline_result(self):
        sections = parse_registry(registry(
            "-- One claim covering both\n"
            "-- declarations (even when split over multiple lines).\n"
            "main_result Namespace.one uses []\n"
            "main_result Namespace.two\n"
            "    uses [propext, Classical.choice]\n\n"
            "-- The next claim.\n"
            "main_result Namespace.three uses [Quot.sound]\n"
        ))
        self.assertEqual(len(sections), 1)
        self.assertEqual(sections[0].scope, "The scope description.")
        self.assertEqual(len(sections[0].claims), 2)
        first = sections[0].claims[0]
        self.assertEqual(first.text, "One claim covering both declarations (even when split over multiple lines).")
        self.assertEqual([r.name for r in first.results], ["Namespace.one", "Namespace.two"])
        self.assertEqual(first.results[0].axioms, ())
        self.assertEqual(first.results[1].axioms, ("propext", "Classical.choice"))
        self.assertEqual((first.results[1].first_line, first.results[1].last_line), (9, 10))
        self.assertTrue(registry_ref(first.results[1]).endswith("#L9-L10)"))

    def test_comment_text_is_not_a_command(self):
        result = parse_registry(registry(
            "-- main_result Fake.name uses [madeUpAxiom] is only an example.\n"
            "main_result Real.name uses []\n"
        ))
        self.assertEqual([r.name for c in result[0].claims for r in c.results], ["Real.name"])

    def test_inline_scope_heading(self):
        sections = parse_registry(registry(
            "-- Claim 1.\nmain_result A uses []\n"
            "/-! ## Higher structure -/\n"
            "-- Claim 2.\nmain_result B uses [propext]\n"
        ))
        self.assertEqual([s.title for s in sections], ["Example scope", "Higher structure"])
        self.assertEqual(sections[1].scope, "")

    def test_missing_or_bad_entries_fail_closed(self):
        for body in (
            "main_result Unclaimed uses []",
            "-- Unpaired comment.",
            "-- Claim.\nmain_result A uses [mysteryAxiom]",
            "-- Claim.\nmain_result A uses [propext, propext]",
            "-- Claim.\nmain_result A uses []\nmain_result A uses []",
            "-- Claim.\nmain_result A\n",
            "-- Claim.\nmain_result A uses []\n#check A",
            "-- Claim.\nmain_result A uses []\n-- Another claim with no result.",
            "-- Claim.\nmain_result A uses []\n/-! ## Example scope -/",
        ):
            with self.subTest(body=body), self.assertRaises(ValueError):
                parse_registry(registry(body))

    def test_no_unchecked_trailing_content(self):
        with self.assertRaises(ValueError):
            parse_registry(registry("-- Claim.\nmain_result A uses []") + "main_result B uses []")

    def test_scope_source_link_requires_unique_real_spelling(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "Test.lean"
            source.write_text("-- theorem control is a comment\nnoncomputable def control := ()\n")
            self.assertEqual(source_ref(root, "Test.lean", "control"), "[`control`](../Test.lean#L2)")
            with self.assertRaises(ValueError):
                source_ref(root, "Test.lean", "missing")
            source.write_text("theorem control : True := trivial\nlemma control : True := trivial\n")
            with self.assertRaises(ValueError):
                source_ref(root, "Test.lean", "control")

    def test_supported_heading_slugs(self):
        self.assertEqual(heading_anchor("Paths between paths in a 2-complex"), "paths-between-paths-in-a-2-complex")
        with self.assertRaises(ValueError):
            heading_anchor("Not a plain heading?")


class CurrentIndexTests(unittest.TestCase):
    def test_every_result_in_current_index_is_registered_once(self):
        source = (ROOT / REGISTRY).read_text(encoding="utf-8")
        sections = parse_registry(source)
        results = [r for s in sections for c in s.claims for r in c.results]
        generated = render_index(ROOT, sections)
        # Each selection has its own bullet. Scope guide references are inline.
        bullets = re.findall(r"^- \[`([^`]+)`\]\(\.\./ComputationalPaths/MainResults\.lean#L[0-9]+(?:-L[0-9]+)?\) — ", generated, re.M)
        self.assertEqual(bullets, [r.name for r in results])
        self.assertEqual(len(results), len(set(bullets)))
        for r in results:
            source_line = source.splitlines()[r.first_line - 1]
            self.assertTrue(source_line.startswith("main_result " + r.name))
        self.assertEqual((ROOT / OUTPUT).read_text(encoding="utf-8"), generated)


if __name__ == "__main__":
    unittest.main()
