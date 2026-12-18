"""Fail-closed coverage of the canonical finite-set enumeration qualifier."""
import runpy
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]
EXPORT = runpy.run_path(str(SCRIPTS / "check_hol_ref_export.py"))

BASE_QUALIFIERS = {
    "list_as_array": [],
    "names_as_string": [],
    "names_as_string_boundary": [],
    "fmap_as_finite_support": [],
}


def manifest_row(**overrides):
    record = {
        "hol_path": "cakeml/compiler/backend/proofs/word_elimProofScript.sml",
        "hol_name": "get_store_def",
        "lean_path": "Flapjack/Compiler/Backend/WordElim/Proofs/Store.lean",
        "lean_name": "getStore",
        "statement_status": "reviewed_set_as_list_canonical",
        "reviewer": "source comparison naming set_as_list_canonical",
    }
    record.update(overrides)
    return record


def exported_row(qualifiers=None):
    return {
        "lean_name": "Flapjack.Compiler.Backend.WordElim.Proofs.Store.getStore",
        "hol_path": "cakeml/compiler/backend/proofs/word_elimProofScript.sml",
        "hol_name": "get_store_def",
        "qualifiers": dict(BASE_QUALIFIERS, **(qualifiers or {})),
    }


class SetAsListCanonicalTest(unittest.TestCase):
    def test_qualifier_is_a_boolean_marker(self):
        self.assertIn("set_as_list_canonical", EXPORT["BOOLEAN_QUALIFIERS"])

    def test_manifest_field_maps_to_the_qualifier(self):
        marked = EXPORT["manifest_qualifiers"](manifest_row(set_as_list_canonical=True))
        self.assertTrue(marked.get("set_as_list_canonical"))
        unmarked = EXPORT["manifest_qualifiers"](manifest_row())
        self.assertFalse(unmarked.get("set_as_list_canonical", False))

    def test_matching_rows_pass(self):
        checked = EXPORT["check_records"](
            [manifest_row(set_as_list_canonical=True)],
            [exported_row({"set_as_list_canonical": True})],
        )
        self.assertEqual(checked, 1)
        self.assertEqual(EXPORT["check_records"]([manifest_row()], [exported_row()]), 1)

    def test_elaborated_only_field_is_rejected(self):
        with self.assertRaises(ValueError):
            EXPORT["check_records"](
                [manifest_row()], [exported_row({"set_as_list_canonical": True})]
            )

    def test_manifest_only_field_is_rejected(self):
        with self.assertRaises(ValueError):
            EXPORT["check_records"](
                [manifest_row(set_as_list_canonical=True)], [exported_row()]
            )

    def test_exporter_rejects_malformed_field(self):
        with self.assertRaises(ValueError):
            EXPORT["validate_export_record"](
                exported_row({"set_as_list_canonical": ["not", "a", "bool"]}), 1
            )

    def test_combines_with_finite_map_parameters(self):
        record = manifest_row(
            statement_status="reviewed_fmap_as_finite_support_parameters_words_as_type_indexed_bitvec",
            fmap_as_finite_support_parameters=["store"],
            words_as_type_indexed_bitvec=True,
            set_as_list_canonical=True,
        )
        export = exported_row(
            {
                "fmap_as_finite_support_parameters": ["store"],
                "words_as_type_indexed_bitvec": True,
                "set_as_list_canonical": True,
            }
        )
        self.assertEqual(EXPORT["check_records"]([record], [export]), 1)

    def test_combines_with_finite_map_fields(self):
        record = manifest_row(
            statement_status="reviewed_fmap_as_finite_support_words_as_type_indexed_bitvec",
            fmap_as_finite_support=["fpRegs", "store"],
            words_as_type_indexed_bitvec=True,
            set_as_list_canonical=True,
        )
        export = exported_row(
            {
                "fmap_as_finite_support": ["fpRegs", "store"],
                "words_as_type_indexed_bitvec": True,
                "set_as_list_canonical": True,
            }
        )
        self.assertEqual(EXPORT["check_records"]([record], [export]), 1)

    def test_combines_with_finite_map_relation(self):
        record = manifest_row(
            statement_status="reviewed_fmap_as_finite_support_relation_words_as_type_indexed_bitvec",
            fmap_as_finite_support_relation=[
                "WordSemStateFiniteExact.fpRegs",
                "WordSemStateFiniteExact.store",
            ],
            words_as_type_indexed_bitvec=True,
            set_as_list_canonical=True,
        )
        export = exported_row(
            {
                "fmap_as_finite_support_relation": [
                    "WordSemStateFiniteExact.fpRegs",
                    "WordSemStateFiniteExact.store",
                ],
                "words_as_type_indexed_bitvec": True,
                "set_as_list_canonical": True,
            }
        )
        self.assertEqual(EXPORT["check_records"]([record], [export]), 1)

    def test_combines_with_finite_map_function(self):
        record = manifest_row(
            statement_status="reviewed_fmap_as_finite_support_function_words_as_type_indexed_bitvec",
            fmap_as_finite_support_function=["argument_4", "result_3"],
            words_as_type_indexed_bitvec=True,
            set_as_list_canonical=True,
        )
        export = exported_row(
            {
                "fmap_as_finite_support_function": ["argument_4", "result_3"],
                "words_as_type_indexed_bitvec": True,
                "set_as_list_canonical": True,
            }
        )
        self.assertEqual(EXPORT["check_records"]([record], [export]), 1)


if __name__ == "__main__":
    unittest.main()
