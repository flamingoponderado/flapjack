"""Fail-closed tests for the map-parameter plus state-result qualifier."""

import runpy
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CHECKER = runpy.run_path(str(ROOT / "scripts/check-hol-refs.py"))
CHECK = CHECKER["fmap_parameter_state_errors"]
SITES = CHECKER["hol_attribute_sites"]

EXPECTED = {
    "initialState": (
        "Flapjack/Compiler/Backend/Semantics/ClosSem/State.lean",
        "cakeml/compiler/backend/semantics/closSemScript.sml",
        "initial_state_def",
        ("code",),
    ),
    "initialStateProofSide": (
        "Flapjack/Compiler/Backend/FlatToClos/Proofs/StateRelation.lean",
        "cakeml/compiler/backend/proofs/flat_to_closProofScript.sml",
        "initial_state'_def",
        ("code",),
    ),
}


def module_data(lean_path):
    source = (ROOT / lean_path).read_text()
    return source, source.splitlines()


def declaration_text(lean_path, name):
    _source, lines = module_data(lean_path)
    for site in SITES(lines, include_fmap_parameter_state=True):
        if CHECKER["find_lean_decl"](lines, site[0] - 1) == name:
            return CHECKER["tagged_declaration_text"](lines, site[0])
    raise AssertionError(f"missing tagged declaration {name}")


class ParameterStateTest(unittest.TestCase):
    def test_actual_declarations_pass(self):
        for name, (lean_path, hol_path, hol_name, parameters) in EXPECTED.items():
            with self.subTest(name=name):
                _source, lines = module_data(lean_path)
                sites = [
                    site for site in SITES(lines, include_fmap_parameter_state=True)
                    if CHECKER["find_lean_decl"](lines, site[0] - 1) == name
                ]
                self.assertEqual(len(sites), 1)
                self.assertEqual(sites[0][1], hol_path)
                self.assertEqual(sites[0][2], hol_name)
                self.assertEqual(sites[0][-1], parameters)
                text = declaration_text(lean_path, name)
                self.assertEqual(CHECK(lines, lean_path, text, name, parameters), [])

    def test_malformed_parameters_fail_closed(self):
        lean_path, _hol_path, _hol_name, _parameters = EXPECTED["initialState"]
        _source, lines = module_data(lean_path)
        text = declaration_text(lean_path, "initialState")
        for parameters in ((), ("",), ("code", "code"), ("code", "other")):
            with self.subTest(parameters=parameters):
                self.assertTrue(CHECK(lines, lean_path, text, "initialState", parameters))

    def test_raw_function_parameter_fails(self):
        lean_path, _hol_path, _hol_name, _parameters = EXPECTED["initialState"]
        _source, lines = module_data(lean_path)
        text = declaration_text(lean_path, "initialState").replace(
            "code : HolFiniteMapExact Nat (Nat \u00d7 ClosLang.Exp)",
            "code : Nat \u2192 Option (Nat \u00d7 ClosLang.Exp)")
        self.assertTrue(CHECK(lines, lean_path, text, "initialState", ("code",)))

    def test_missing_parameter_witness_fails(self):
        lean_path, _hol_path, _hol_name, _parameters = EXPECTED["initialState"]
        _source, lines = module_data(lean_path)
        lines = [
            line.replace("holFmapAsFiniteSupportParamWitness_initialState_code",
                         "holFmapAsFiniteSupportParamWitness_initialState_other")
            for line in lines
        ]
        self.assertTrue(CHECK(lines, lean_path, declaration_text(lean_path, "initialState"),
                              "initialState", ("code",)))

    def test_missing_local_carrier_witness_fails(self):
        lean_path, _hol_path, _hol_name, _parameters = EXPECTED["initialState"]
        _source, lines = module_data(lean_path)
        lines = [
            line.replace("theorem holFmapAsFiniteSupportWitness ",
                         "theorem otherFmapWitness ")
            for line in lines
        ]
        self.assertTrue(CHECK(lines, lean_path, declaration_text(lean_path, "initialState"),
                              "initialState", ("code",)))

    def test_missing_imported_carrier_witness_fails(self):
        lean_path, _hol_path, _hol_name, _parameters = EXPECTED["initialStateProofSide"]
        _source, lines = module_data(lean_path)
        lines = [
            line.replace("theorem holFmapAsFiniteSupportWitness ",
                         "theorem otherFmapWitness ")
                .replace("holFmapAsFiniteSupportRelationWitness_State",
                         "holFmapAsFiniteSupportRelationWitness_Other")
            for line in lines
        ]
        self.assertTrue(CHECK(lines, lean_path,
                              declaration_text(lean_path, "initialStateProofSide"),
                              "initialStateProofSide", ("code",)))

    def test_theorem_map_status_is_known(self):
        THEOREM_MAP = runpy.run_path(str(ROOT / "scripts/check_hol_theorem_map.py"))
        self.assertIn(
            "reviewed_fmap_as_finite_support_parameter_state",
            THEOREM_MAP["VALID_STATUSES"])


if __name__ == "__main__":
    unittest.main()
