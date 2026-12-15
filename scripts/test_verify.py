"""Tests for axiom reports and Lean source scanning."""
import unittest
from verify import check_claims, check_inspection, compare_dependencies, parse_axioms, scrub_lean


class TraceabilityTests(unittest.TestCase):
    def test_paired_queries(self):
        check_inspection("#check T\n/- nested /- #check U -/ -/\n#print  axioms T", ["T"])

    def test_missing_signature(self):
        with self.assertRaisesRegex(ValueError, "Signature checks"):
            check_inspection("-- #check T\n#print axioms T", ["T"])

    def test_swapped_reports(self):
        with self.assertRaisesRegex(ValueError, "own axiom query"):
            check_inspection("#check T\n#print axioms U\n#check U\n#print axioms T", ["T", "U"])


class ClaimTests(unittest.TestCase):
    def setUp(self):
        self.item = {"declaration": "A.t", "path": "Lean/A/B.lean",
                     "selected_axioms": ["propext", "Quot.sound"]}
        self.claims = [{"id": "result", "evidence": [self.item]}]

    def check_map(self):
        return check_claims(self.claims, {"A.t": "A.B"}, {"A.t": ["Quot.sound", "propext"]})

    def test_compiled_module_and_unordered_axioms(self):
        self.assertEqual(self.check_map(), 1)

    def test_wrong_module(self):
        self.item["path"] = "Lean/A.lean"
        with self.assertRaisesRegex(ValueError, "Wrong source"):
            self.check_map()

    def test_stale_axioms(self):
        self.item["selected_axioms"] = ["propext"]
        with self.assertRaisesRegex(ValueError, "Stale axiom"):
            self.check_map()

    def test_unknown_declaration(self):
        self.item["declaration"] = "A.u"
        with self.assertRaisesRegex(ValueError, "Unverified"):
            self.check_map()

    def test_missing_evidence(self):
        self.claims[0]["evidence"] = []
        with self.assertRaisesRegex(ValueError, "Missing evidence"):
            self.check_map()


class EvidenceTests(unittest.TestCase):

    def test_graph_detects_omitted_dependency(self):
        omitted = compare_dependencies({"T": []}, {"T": ["Classical.choice"]})
        self.assertEqual(omitted, ["T"])

    def test_graph_rejects_unreported_axiom(self):
        with self.assertRaisesRegex(ValueError, "Unapproved graph"):
            compare_dependencies({"T": []}, {"T": ["Project.assumeCorrect"]})

    def test_missing_graph_result(self):
        with self.assertRaisesRegex(ValueError, "coverage"):
            compare_dependencies({"T": []}, {})

    def test_incomplete_graph(self):
        with self.assertRaisesRegex(ValueError, "omits reported"):
            compare_dependencies({"T": ["propext"]}, {"T": []})

    def test_empty_axioms(self):
        self.assertEqual(parse_axioms("'T' does not depend on any axioms", ["T"]), {"T": []})

    def test_standard_axioms(self):
        x = parse_axioms("'T' depends on axioms: [propext, Classical.choice, Quot.sound]", ["T"])
        self.assertEqual(len(x["T"]), 3)

    def test_multiline(self):
        self.assertEqual(parse_axioms("'T' depends on axioms: [\npropext,\nQuot.sound\n]", ["T"]),
                         {"T": ["Quot.sound", "propext"]})

    def test_missing_report(self):
        with self.assertRaises(ValueError): parse_axioms("", ["T"])

    def test_duplicate_report(self):
        with self.assertRaises(ValueError):
            parse_axioms("'T' does not depend on any axioms\n'T' does not depend on any axioms", ["T"])

    def test_reject_hole_axiom(self):
        with self.assertRaises(ValueError): parse_axioms("'T' depends on axioms: [sorryAx]", ["T"])

    def test_reject_custom_axiom(self):
        with self.assertRaises(ValueError): parse_axioms("'T' depends on axioms: [project_assumption]", ["T"])

    def test_nested_comments(self):
        self.assertNotIn("sorry", scrub_lean("/- /- sorry -/ nested -/ theorem T : True := by trivial"))

    def test_code_survives(self):
        self.assertIn("sorry", scrub_lean("theorem T : True := by sorry"))

    def test_strings_and_line_comments(self):
        self.assertNotIn("axiom", scrub_lean('-- axiom\n#eval "axiom"'))

    def test_unclosed_comment(self):
        with self.assertRaises(ValueError): scrub_lean("/- unclosed")

    def test_unclosed_string(self):
        with self.assertRaises(ValueError): scrub_lean('"unclosed')


if __name__ == "__main__":
    unittest.main()
