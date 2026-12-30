"""Fail-closed coverage of the well-formed-substitution domain qualifier."""
import re
import runpy
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]
EXPORT = runpy.run_path(str(SCRIPTS / "check_hol_ref_export.py"))
MAP = runpy.run_path(str(SCRIPTS / "check_hol_theorem_map.py"))
QUALIFIER = "equal_on_wfs_substitutions"
HOL = ("cakeml/compiler/inference/inferScript.sml", "apply_subst_def")
PATH = "Flapjack/Compiler/Inference/Infer/Operations.lean"


def row(**overrides):
    record = {
        "hol_path": HOL[0], "hol_name": HOL[1], "lean_path": PATH, "lean_name": "applySubst",
        "statement_status": "reviewed_fmap_as_finite_support",
        "fmap_as_finite_support": ["subst"], QUALIFIER: True,
        "reviewer": "source comparison; equal_on_wfs_substitutions: equal under t_wfs only",
    }
    record.update(overrides)
    return {key: value for key, value in record.items() if value is not None}


def export(qualified=True, reaches=True, lean_name="Flapjack.X.applySubst"):
    item = {"lean_name": lean_name, "hol_path": HOL[0], "hol_name": HOL[1],
            "qualifiers": {"fmap_as_finite_support": ["subst"]}}
    if qualified:
        item["qualifiers"][QUALIFIER] = True
    if reaches:
        item["reaches_wfs_only_rendering"] = True
    return item


class ExportTest(unittest.TestCase):
    def check(self, record, item):
        EXPORT["validate_export_record"](item, 1)
        return EXPORT["check_records"]([record], [item])

    def test_accepts_matching_qualifier(self):
        self.assertEqual(self.check(row(), export()), 1)

    def test_accepts_unrelated_definition(self):
        self.assertEqual(self.check(row(**{QUALIFIER: None}), export(False, False)), 1)

    def test_rejects_tag_and_manifest_disagreement(self):
        for record, item in ((row(), export(qualified=False)),
                             (row(**{QUALIFIER: None}), export())):
            with self.assertRaisesRegex(ValueError, "differs? from elaborated"):
                self.check(record, item)

    def test_requires_qualifier_when_the_closure_reaches_a_rendering(self):
        with self.assertRaisesRegex(ValueError, "must carry"):
            self.check(row(**{QUALIFIER: None}), export(qualified=False))

    def test_rejects_qualifier_without_a_rendering(self):
        # Also the case of a theorem: the exporter never marks one as reaching.
        with self.assertRaisesRegex(ValueError, "only for definitions that reach"):
            self.check(row(), export(reaches=False))

    def test_unconditional_definitions_are_exempt_and_never_stale(self):
        for path, name in EXPORT["WFS_UNCONDITIONAL_DEFINITIONS"]:
            exempt = row(lean_path=path, lean_name=name, **{QUALIFIER: None})
            lean_name = f"Flapjack.X.{name}"
            self.assertEqual(self.check(exempt, export(False, True, lean_name)), 1)
            with self.assertRaisesRegex(ValueError, "stale entry"):
                self.check(exempt, export(False, False, lean_name))
            with self.assertRaisesRegex(ValueError, "stale entry"):
                self.check(row(lean_path=path, lean_name=name), export(True, True, lean_name))

    def test_rejects_malformed_closure_field(self):
        with self.assertRaisesRegex(ValueError, "non-boolean reaches_wfs_only_rendering"):
            EXPORT["validate_export_record"](dict(export(), reaches_wfs_only_rendering="yes"), 1)


class ExporterNamesTest(unittest.TestCase):
    """The exporter skips names a batch does not import, so check that they exist."""

    def test_renderings_and_regressions_are_declared(self):
        exporter = (SCRIPTS / "HolRefExport.lean").read_text(encoding="utf-8")
        names = []
        for definition in ("wfsOnlyRenderings", "wfsClosureRegressions"):
            body = re.search(rf"def {definition} : List Name :=\s*\[(.*?)\]", exporter, re.S)
            names += re.findall(r"`([\w.]+)", body.group(1))
        self.assertEqual(len(names), 6)
        sources = [path.read_text(encoding="utf-8") for directory in
                   ("Flapjack/HOL/Unification", "Flapjack/Compiler/Inference/Unify")
                   for path in (SCRIPTS.parent / directory).rglob("*.lean")]
        for name in names:
            namespace, _, short = name.rpartition(".")
            declaration = re.compile(rf"^(noncomputable )?(def|inductive) {short}\b", re.M)
            self.assertTrue(any(f"namespace {namespace}\n" in source and declaration.search(source)
                                for source in sources), name)


class ManifestTest(unittest.TestCase):
    def errors(self, record):
        key = (record["lean_path"], record["lean_name"])
        tag = (*HOL, (), (), (), ("subst",), False, (), False, False, (), (), None, ())
        return [error for error in MAP["validate_inventory"]([record], {key}, {key: tag}, set())
                if QUALIFIER in error]

    def test_accepts_reviewed_row(self):
        self.assertEqual(self.errors(row()), [])

    def test_rejects_other_status_value_and_missing_note(self):
        self.assertTrue(self.errors(row(statement_status="reviewed_exact")))
        self.assertTrue(self.errors(
            row(statement_status="reviewed_fmap_as_finite_support_parameters")))
        self.assertTrue(self.errors(row(fmap_as_finite_support_parameters=["s"])))
        self.assertTrue(self.errors(row(**{QUALIFIER: False})))
        self.assertTrue(self.errors(row(reviewer="source comparison")))


if __name__ == "__main__":
    unittest.main()
