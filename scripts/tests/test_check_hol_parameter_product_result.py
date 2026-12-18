"""Fail-closed tests for the map-parameter plus product-component qualifier."""

import runpy
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CHECKER = runpy.run_path(str(ROOT / "scripts/check-hol-refs.py"))
CHECK = CHECKER["fmap_parameter_product_result_errors"]
SITES = CHECKER["hol_attribute_sites"]
LEAN_PATH = "Flapjack/Compiler/Backend/Semantics/BvlSem/Build.lean"
SOURCE = (ROOT / LEAN_PATH).read_text()
LINES = SOURCE.splitlines()

EXPECTED = {
    "doPart": ("do_part_def", ("refs", "component_2")),
    "doBuild": ("do_build_def", ("refs", "component_2")),
    "doBuildConst": ("do_build_const_def", ("refs", "component_2")),
}


def declaration_text(name):
    for site in SITES(LINES, include_fmap_parameter_product_result=True):
        if CHECKER["find_lean_decl"](LINES, site[0] - 1) == name:
            return CHECKER["tagged_declaration_text"](LINES, site[0])
    raise AssertionError(f"missing tagged declaration {name}")


class ParameterProductResultTest(unittest.TestCase):
    def test_actual_declarations_pass(self):
        for name, (hol_name, positions) in EXPECTED.items():
            with self.subTest(name=name):
                sites = [
                    site for site in SITES(LINES, include_fmap_parameter_product_result=True)
                    if CHECKER["find_lean_decl"](LINES, site[0] - 1) == name
                ]
                self.assertEqual(len(sites), 1)
                self.assertEqual(sites[0][1], "cakeml/compiler/backend/semantics/bvlSemScript.sml")
                self.assertEqual(sites[0][2], hol_name)
                self.assertEqual(sites[0][-1], positions)
                self.assertEqual(
                    CHECK(LINES, LEAN_PATH, declaration_text(name), name, positions), [])

    def test_malformed_positions_fail_closed(self):
        text = declaration_text("doPart")
        for positions in ((), ("refs",), ("refs", ""), ("", "component_2"),
                          ("refs", "component_0"), ("refs", "second"), ("refs", "component_2", "component_3")):
            with self.subTest(positions=positions):
                self.assertTrue(CHECK(LINES, LEAN_PATH, text, "doPart", positions))

    def test_wrong_result_component_fails(self):
        text = declaration_text("doPart")
        self.assertTrue(CHECK(LINES, LEAN_PATH, text, "doPart", ("refs", "component_1")))

    def test_raw_function_parameter_fails(self):
        text = declaration_text("doPart").replace(
            "refs : HolFiniteMapExact Nat (Ref Value)", "refs : Nat \u2192 Option (Ref Value)")
        self.assertTrue(CHECK(LINES, LEAN_PATH, text, "doPart", ("refs", "component_2")))

    def test_raw_function_result_fails(self):
        text = declaration_text("doPart").replace(
            "Value \u00d7 HolFiniteMapExact Nat (Ref Value)", "Value \u00d7 (Nat \u2192 Option (Ref Value))")
        self.assertTrue(CHECK(LINES, LEAN_PATH, text, "doPart", ("refs", "component_2")))

    def test_missing_parameter_witness_fails(self):
        lines = [
            line.replace("holFmapAsFiniteSupportParamWitness_doPart_refs",
                         "holFmapAsFiniteSupportParamWitness_doPart_other")
            for line in LINES
        ]
        self.assertTrue(CHECK(lines, LEAN_PATH, declaration_text("doPart"), "doPart",
                              ("refs", "component_2")))

    def test_missing_result_witness_fails(self):
        lines = [
            line.replace("holFmapAsFiniteSupportResultWitness_doPart",
                         "holFmapAsFiniteSupportResultWitness_other")
            for line in LINES
        ]
        self.assertTrue(CHECK(lines, LEAN_PATH, declaration_text("doPart"), "doPart",
                              ("refs", "component_2")))

    def test_missing_do_build_witnesses_fail(self):
        lines = [
            line.replace("holFmapAsFiniteSupportParamWitness_doBuild_refs",
                         "holFmapAsFiniteSupportParamWitness_doBuild_other")
            for line in LINES
        ]
        text = declaration_text("doBuild")
        self.assertTrue(CHECK(lines, LEAN_PATH, text, "doBuild", ("refs", "component_2")))
        self.assertTrue(CHECK(LINES, LEAN_PATH, text, "doBuild", ("other", "component_2")))

    def test_self_equality_result_witness_fails(self):
        lines = list(LINES)
        for index, line in enumerate(lines):
            if "theorem holFmapAsFiniteSupportResultWitness_doBuild " in line:
                lines[index + 2] = "    (doBuild m i parts refs).2.lookup key = (doBuild m i parts refs).2.lookup key := by"
                lines[index + 3] = "  rfl"
                break
        self.assertTrue(CHECK(lines, LEAN_PATH, declaration_text("doBuild"), "doBuild",
                              ("refs", "component_2")))

    def test_theorem_map_status_is_known(self):
        THEOREM_MAP = runpy.run_path(str(ROOT / "scripts/check_hol_theorem_map.py"))
        self.assertIn(
            "reviewed_fmap_as_finite_support_parameter_product_result",
            THEOREM_MAP["VALID_STATUSES"])


if __name__ == "__main__":
    unittest.main()
