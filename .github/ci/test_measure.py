#!/usr/bin/env python3
import contextlib
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import compare
import measure


def rounds(*walls):
    """One row for each run of the rounds (base, head, again)."""
    return [{"side": side, "mode": "--noEmit", "setting": measure.ONE_THREAD, "number": number,
             "wall_seconds": wall, "cpu_seconds": wall, "rss_kib": 1024}
            for number, values in enumerate(walls, 1) for side, wall in zip(measure.SIDES, values)]


class Chance(unittest.TestCase):
    def test_small_cases_by_hand(self):
        # One round: lower than none, one or both, a third each.
        self.assertAlmostEqual(measure.chance(1, 1), 1)
        self.assertAlmostEqual(measure.chance(2, 1), 2 / 3)
        # Two rounds: 1, 2, 3, 2, 1 of 9.
        self.assertAlmostEqual(measure.chance(0, 2), 2 / 9)
        self.assertAlmostEqual(measure.chance(3, 2), 6 / 9)

    def test_both_directions_are_equally_rare(self):
        for lower in range(31):
            self.assertAlmostEqual(measure.chance(lower, 15), measure.chance(30 - lower, 15))
        self.assertLess(measure.chance(30, 15), 1e-6)


class Differences(unittest.TestCase):
    def test_a_faster_change_beside_an_equal_control(self):
        found = measure.differ(rounds(*[(1.0, 0.9, 1.0)] * 9), "wall_seconds")
        self.assertAlmostEqual(found.change, 0.9)
        self.assertAlmostEqual(found.control, 1)
        self.assertEqual((found.base, found.lower, found.rounds), (1.0, 18, 9))
        self.assertTrue(found.resolved)
        self.assertEqual(measure.cell(found), "**-10.00 %** (+0.00 %, 18/18)")

    def test_a_runner_that_slows_down_does_not_look_like_a_change(self):
        found = measure.differ(rounds(*[(speed, speed * 0.99, speed) for speed in (1, 2, 3, 4)]), "wall_seconds")
        self.assertAlmostEqual(found.change, 0.99)

    def test_noise_is_not_resolved(self):
        found = measure.differ(rounds(*[(1.0, 0.9, 1.1), (1.0, 1.2, 1.1), (1.1, 1.05, 1.0)] * 3), "wall_seconds")
        self.assertFalse(found.resolved)
        self.assertNotIn("**", measure.cell(found))


class Project(unittest.TestCase):
    def measure(self, sample):
        """Three rounds and two counts of hono with a stand-in for the compilers."""
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for side in ("base", "head"):
                (root / side).mkdir()
                (root / side / "tsc-rs").write_bytes(side.encode())
                (root / side / "revision").write_text(side + "\n")
            size = compare.Answer(0, b"Files: 362\n", b"")
            with patch.object(compare, "compile_project", return_value=size), \
                 patch.object(measure.pgo_measure, "sample", side_effect=sample), \
                 patch.object(measure.subprocess, "check_output", return_value="valgrind\n"), \
                 contextlib.redirect_stdout(io.StringIO()):
                measure.measure_project("hono", root, root / "base", root / "head", root / "out", 3, 2)
            return json.loads((root / "out/measurement.json").read_text())

    @staticmethod
    def sample(command, prefix, directory, env, count=False, timeout=0):
        if "--outDir" in command:
            Path(command[command.index("--outDir") + 1]).mkdir()
        wall = 1 if Path(command[0]).parent.name == "base" else 0.5
        row = {"ir": int(wall * 1e9)} if count else {"cpu_seconds": wall, "rss_kib": 2048}
        return {"exit": 0, "wall_seconds": wall, **row}, (0, b"", b"")

    def test_every_side_takes_every_place_and_the_warm_up_is_dropped(self):
        found = self.measure(self.sample)
        self.assertEqual(len(found["runs"]), 3 * 3 * len(measure.MODES) * len(measure.SETTINGS))
        for mode in measure.MODES:
            for setting in measure.SETTINGS:
                sides = [row["side"] for row in found["runs"] if (row["mode"], row["setting"]) == (mode, setting)]
                for place in range(3):
                    self.assertEqual(set(sides[place::3]), set(measure.SIDES))
        self.assertEqual({row["number"] for row in found["runs"]}, {1, 2, 3})
        self.assertEqual(len(found["counts"]), 2 * 2 * len(measure.MODES))

        text = measure.report([found])
        self.assertIn("Base `base`, change `head`", text)
        self.assertIn("| hono | 1,000 ms | -50.00 % (+0.00 %, 6/6)", text)
        self.assertIn("| hono | emit | 1.000 G | **-50.00 %** | +0.00 %, +0.00 % |", text)
        self.assertIn("| hono | 3 of 3 |", text)

    def test_changed_output_is_not_measured(self):
        def sample(command, prefix, directory, env, count=False, timeout=0):
            row, answer = self.sample(command, prefix, directory, env, count)
            return row, answer if row["wall_seconds"] == 1 else (0, b"other", b"")
        with self.assertRaisesRegex(SystemExit, "printed something else"):
            self.measure(sample)

    def test_the_preset_may_print_another_answer(self):
        def sample(command, prefix, directory, env, count=False, timeout=0):
            row, answer = self.sample(command, prefix, directory, env, count)
            return row, (0, prefix.name.encode(), b"") if "TSRS_FAST" in env else answer
        self.assertEqual(len(self.measure(sample)["counts"]), 8)

    def test_two_comparisons_are_not_put_in_one_report(self):
        found = self.measure(self.sample)
        with self.assertRaisesRegex(SystemExit, "2 different comparisons"):
            measure.report([found, {**found, "revisions": {"base": "a", "head": "b"}}])


if __name__ == "__main__":
    unittest.main()
