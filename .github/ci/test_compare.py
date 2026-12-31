#!/usr/bin/env python3
import unittest

import compare
from compare import Answer


class Differences(unittest.TestCase):
    def test_equal_answers(self):
        answer = Answer(2, b"a.ts(1,1): error\n", b"", (("a.js", "1"),))
        self.assertIsNone(compare.difference(answer, answer))

    def test_every_part_of_an_answer_counts(self):
        base = Answer(2, b"one\ntwo\n", b"", (("a.js", "1"), ("b.js", "2")))
        self.assertIn("exit code 2 -> 1", compare.difference(base, Answer(1, base.stdout, b"", base.files)))
        self.assertIn("stdout line 2", compare.difference(base, Answer(2, b"one\n2\n", b"", base.files)))
        self.assertIn("2 -> 1 lines", compare.difference(base, Answer(2, b"one\n", b"", base.files)))
        self.assertIn("stderr", compare.difference(base, Answer(2, base.stdout, b"x\n", base.files)))
        self.assertIn("first b.js", compare.difference(base, Answer(2, base.stdout, b"", (("a.js", "1"),))))

    def test_a_change_of_line_ends_counts(self):
        self.assertIsNotNone(compare.difference(Answer(0, b"one\n", b""), Answer(0, b"one\r\n", b"")))

    def test_the_preset_needs_one_common_answer_and_one_output(self):
        a, b, c = (Answer(2, text, b"", (("a.js", "1"),)) for text in (b"a", b"b", b"c"))
        self.assertIsNone(compare.preset_difference([a, b], [b, c]))
        self.assertIn("no common answer", compare.preset_difference([a, a], [b, c]))
        other = Answer(2, b"a", b"", (("a.js", "2"),))
        self.assertIn("emitted files", compare.preset_difference([a, a], [a, other]))

    def test_the_preset_runs_again_while_no_answer_is_common(self):
        a, b, c = (Answer(2, text, b"") for text in (b"a", b"b", b"c"))
        base, head = compare.preset_runs(lambda: a, iter([b] * 6 + [a, b]).__next__)
        self.assertEqual((len(base), len(head)), (7, 7))
        self.assertIsNone(compare.preset_difference(base, head))
        base, head = compare.preset_runs(lambda: a, lambda: a)
        self.assertEqual((len(base), len(head)), (compare.PRESET_RUNS,) * 2)
        base, head = compare.preset_runs(lambda: a, lambda: c)
        self.assertEqual((len(base), len(head)), (compare.PRESET_RUNS_WITHOUT_A_COMMON_ANSWER,) * 2)
        self.assertIn("no common answer in 20 and 20 runs", compare.preset_difference(base, head))


class Checkers(unittest.TestCase):
    def test_reads_the_listed_configurations(self):
        printed = ("diagnostics: 2\n  compiler/a | full (1 expected, 1 actual) | text\n  conformance/b | x | y\n"
                   "10 configurations identical, 2 differ (7.1)\n")
        self.assertEqual(compare.checker_differences(printed), {"compiler/a", "conformance/b"})

    def test_an_unfinished_comparison_fails(self):
        with self.assertRaises(SystemExit):
            compare.checker_differences("")


class Projects(unittest.TestCase):
    def test_revisions_are_pinned(self):
        self.assertEqual(len(compare.PROJECTS), 8)
        for project in compare.PROJECTS.values():
            self.assertRegex(project.revision, r"^[0-9a-f]{40}$")
            self.assertTrue(compare.configuration(project, project.no_emit)["compilerOptions"]["noEmit"])
            self.assertFalse(compare.configuration(project, project.emit)["compilerOptions"]["noEmit"])

    def test_a_package_left_out_of_the_install(self):
        workspace = "packages:\n  - a/*\n\nallowBuilds:\n  x: false\n"
        lockfile = ("importers:\n\n  a/bun:\n    x: 1\n\n  a/deno:\n    dependencies:\n      '@std/path':\n"
                    "        version: '@jsr/std__path@1.1.6'\n\npackages:\n\n  '@jsr/std__path@1.1.6':\n"
                    "    resolution: {}\n\n  '@types/node@1.0.0':\n    resolution: {}\n\nsnapshots:\n\n"
                    "  '@jsr/std__path@1.1.6': {}\n\n  '@types/node@1.0.0': {}\n")
        self.assertEqual(compare.leave_out(workspace, lockfile, "a/deno", "@jsr/"), (
            "packages:\n  - a/*\n  - '!a/deno'\n\nallowBuilds:\n  x: false\n",
            "importers:\n\n  a/bun:\n    x: 1\n\npackages:\n\n  '@types/node@1.0.0':\n"
            "    resolution: {}\n\nsnapshots:\n\n  '@types/node@1.0.0': {}\n"))
        with self.assertRaises(SystemExit):
            compare.leave_out(workspace, "importers:\n", "a/deno", "@jsr/")

    def test_counters(self):
        answer = Answer(0, b"Files:              249\nSymbols:       214,891\n", b"")
        self.assertEqual(compare.counters(answer), {"Files": 249, "Symbols": 214891})


if __name__ == "__main__":
    unittest.main()
