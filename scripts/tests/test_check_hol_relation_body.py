"""Tests for body-only carrier reachability in the finite-map relation qualifier."""

import runpy
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CHECKER = runpy.run_path(str(ROOT / "scripts/check-hol-refs.py"))
CHECK = CHECKER["fmap_as_finite_support_relation_errors"]
ALLOWED = CHECKER["fmap_relation_body_only_allowed"]
SITES = CHECKER["hol_attribute_sites"]
LEAN_PATH = "Flapjack/Compiler/Backend/ClosInterp/Proofs/Simulation.lean"
SOURCE = (ROOT / LEAN_PATH).read_text()
LINES = SOURCE.splitlines()


def interp_site(lines):
    sites = [
        site for site in SITES(lines)
        if site[1] == "cakeml/compiler/backend/proofs/clos_interpProofScript.sml"
        and site[2] == "interp_assum_def"
    ]
    if len(sites) != 1:
        raise AssertionError(f"expected one interp_assum_def site, got {len(sites)}")
    return sites[0]


class RelationBodyOnlyTest(unittest.TestCase):
    def test_actual_definition_passes_with_body(self):
        site = interp_site(LINES)
        self.assertEqual(
            site[9], (("ClosSem.State", "refs"), ("ClosSem.State", "code")))
        text = CHECKER["tagged_declaration_text"](LINES, site[0])
        body = CHECKER["tagged_declaration_source"](LINES, site[0])
        self.assertEqual(
            CHECK(LINES, site[9], LEAN_PATH, text, body_text=body), [])

    def test_actual_definition_requires_body_text(self):
        site = interp_site(LINES)
        text = CHECKER["tagged_declaration_text"](LINES, site[0])
        self.assertTrue(CHECK(LINES, site[9], LEAN_PATH, text))

    def test_theorem_body_only_rejected(self):
        lines = [
            line.replace("def InterpAssum", "theorem InterpAssum", 1)
            for line in LINES
        ]
        site = interp_site(lines)
        text = CHECKER["tagged_declaration_text"](lines, site[0])
        body = CHECKER["tagged_declaration_source"](lines, site[0])
        self.assertTrue(CHECK(lines, site[9], LEAN_PATH, text, body_text=body))

    def test_body_only_allowlist_rejects_other_declaration(self):
        lines = [
            line.replace("def InterpAssum", "def OtherAssum", 1)
            for line in LINES
        ]
        site = interp_site(lines)
        text = CHECKER["tagged_declaration_text"](lines, site[0])
        body = CHECKER["tagged_declaration_source"](lines, site[0])
        errors = CHECK(lines, site[9], LEAN_PATH, text, body_text=body)
        self.assertTrue(any("not named in the tagged declaration" in e for e in errors))

    def test_body_only_allowlist_keys_on_module_and_name(self):
        self.assertTrue(ALLOWED(LEAN_PATH, "InterpAssum"))
        self.assertFalse(ALLOWED(LEAN_PATH, "OtherAssum"))
        self.assertFalse(ALLOWED(
            "Flapjack/Compiler/Backend/ClosInterp/Proofs/Other.lean", "InterpAssum"))


if __name__ == "__main__":
    unittest.main()
