"""Fail-closed coverage of the reviewed CakeDisplayWord display qualifier."""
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
        "hol_path": "cakeml/compiler/backend/presLangScript.sml",
        "hol_name": "word_to_display_def",
        "lean_path": "Flapjack/Display.lean",
        "lean_name": "wordToDisplay",
        "statement_status": "reviewed_cake_display_word",
        "reviewer": "source comparison naming cake_display_word binder α",
        "cake_display_word": ["α"],
    }
    record.update(overrides)
    return record


def exported_row(qualifiers=None):
    return {
        "lean_name": "Flapjack.wordToDisplay",
        "hol_path": "cakeml/compiler/backend/presLangScript.sml",
        "hol_name": "word_to_display_def",
        "qualifiers": dict(BASE_QUALIFIERS, **(qualifiers or {})),
    }


class CakeDisplayWordTest(unittest.TestCase):
    def test_qualifier_is_allowed(self):
        self.assertIn("cake_display_word", EXPORT["ALLOWED_QUALIFIERS"])

    def test_manifest_field_maps_to_the_qualifier(self):
        marked = EXPORT["manifest_qualifiers"](manifest_row())
        self.assertEqual(marked.get("cake_display_word"), ["α"])
        unmarked = EXPORT["manifest_qualifiers"](manifest_row(cake_display_word=[]))
        self.assertFalse(unmarked.get("cake_display_word"))

    def test_matching_rows_pass(self):
        checked = EXPORT["check_records"](
            [manifest_row()], [exported_row({"cake_display_word": ["α"]})]
        )
        self.assertEqual(checked, 1)
        self.assertEqual(
            EXPORT["check_records"](
                [manifest_row(cake_display_word=[])],
                [exported_row()],
            ),
            1,
        )

    def test_elaborated_only_field_is_rejected(self):
        with self.assertRaises(ValueError):
            EXPORT["check_records"](
                [manifest_row(cake_display_word=[])],
                [exported_row({"cake_display_word": ["α"]})],
            )

    def test_manifest_only_field_is_rejected(self):
        with self.assertRaises(ValueError):
            EXPORT["check_records"](
                [manifest_row()], [exported_row()]
            )

    def test_exporter_rejects_malformed_field(self):
        with self.assertRaises(ValueError):
            EXPORT["validate_export_record"](
                exported_row({"cake_display_word": "α"}), 1
            )

    def test_combines_with_names_as_string(self):
        record = manifest_row(
            statement_status="reviewed_names_as_string",
            names_as_string=["name"],
            names_as_string_boundary=["name"],
            cake_display_word=["α"],
        )
        checked = EXPORT["check_records"](
            [record],
            [exported_row({
                "names_as_string": ["name"],
                "names_as_string_boundary": ["name"],
                "cake_display_word": ["α"],
            })],
        )
        self.assertEqual(checked, 1)


if __name__ == "__main__":
    unittest.main()
