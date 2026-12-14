"""Tests for axiom reports and Lean source scanning."""
import unittest
from verify import compare_dependencies, parse_axioms, scrub_lean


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
