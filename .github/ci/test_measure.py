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
    """The rows of the rounds (base, head, again)."""
    return [{"side": side, "number": number, "wall_seconds": wall}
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


# How long a stand-in for each compiler takes.
SECONDS = {"base": 1, "head": 0.5, "tsrs": 0.625, "tsgo": 2}


def compiler(command):
    side = Path(command[0]).parent.name.removeprefix("compiler-")
    return "base" if side == "again" else side


class Project(unittest.TestCase):
    def setUp(self):
        self.commands, self.files = [], []

    def measure(self, part, amount, sample=None, built=measure.BUILT, **more):
        """Measure hono with stand-ins for the compilers."""
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for side in built:
                (root / f"compiler-{side}").mkdir()
                (root / f"compiler-{side}/compiler").write_bytes(side.encode())
                (root / f"compiler-{side}/revision").write_text(f"{side}-revision\n")
            size = compare.Answer(0, b"Files: 362\n", b"")
            with patch.object(compare, "compile_project", return_value=size), \
                 patch.object(measure.pgo_measure, "sample", side_effect=sample or self.sample), \
                 patch.object(measure.subprocess, "check_output", return_value="Version 7\n"), \
                 contextlib.redirect_stdout(io.StringIO()):
                measure.measure_project(part, "hono", root, root, root / "out", amount, **more)
            return json.loads((root / "out/measurement.json").read_text())

    def sample(self, command, prefix, directory, env, count=False, timeout=0):
        self.commands.append((compiler(command), command[5:], {name for name in env if name.startswith(compare.PREFIXES)}))
        self.files.append((prefix.name, command[0], Path(command[0]).read_bytes()))
        if "--outDir" in command:
            (Path(command[-1]) / "a.js").touch()
        seconds = SECONDS[compiler(command)]
        row = {"ir": int(seconds * 1e9)} if count else {"cpu_seconds": seconds, "rss_kib": 2048}
        # The other compilers may print something else.
        return {"exit": 0, "wall_seconds": seconds, **row}, (0, b"tsgo" if seconds == 2 else b"", b"")

    def test_every_compiler_takes_every_place_and_the_warm_up_is_dropped(self):
        found = self.measure("time", 20)
        for setting, sides in ((measure.ONE_THREAD, 4), (measure.DEFAULT, 5), (measure.PRESET, 4)):
            for mode in measure.MODES:
                order = [row["side"] for row in found["rows"] if (row["mode"], row["setting"]) == (mode, setting)]
                self.assertEqual(len(order), 20 * sides)
                for place in range(sides):
                    self.assertEqual(sorted(order[place::sides]),
                                     sorted([*measure.SIDES, *measure.others_with(setting)] * (20 // sides)))
        self.assertEqual({row["number"] for row in found["rows"]}, set(range(1, 21)))

    def test_every_round_runs_new_copies(self):
        self.measure("time", 2)
        rounds = {}
        for label, file, content in self.files:
            number, side = label.split("-")[0], label.rsplit("-", 1)[1]
            rounds.setdefault(number, {})[side] = file
            self.assertEqual(content, b"base" if side == "again" else side.encode())
        self.assertEqual({number: len(set(files.values())) for number, files in rounds.items()}, {"0": 5, "1": 5, "2": 5})
        self.assertEqual(len({file for files in rounds.values() for file in files.values()}), 15)

    def test_only_the_cells_asked_for(self):
        found = self.measure("time", 2, cells=["emit, preset", "--noEmit, one thread"])
        self.assertEqual({(row["mode"], row["setting"]) for row in found["rows"]},
                         {("emit", measure.PRESET), ("--noEmit", measure.ONE_THREAD)})
        self.assertEqual(len(found["rows"]), 2 * 2 * 4)

    def test_a_compiler_that_is_not_there_is_not_measured(self):
        found = self.measure("time", 1, built=("base", "head", "tsrs"))
        self.assertEqual({row["side"] for row in found["rows"]}, {*measure.SIDES, "tsrs"})
        self.assertIn("| Project | tsrs | ts-sabi |", measure.report([found]))
        found = self.measure("time", 1, built=("base", "head"))
        self.assertEqual({row["side"] for row in found["rows"]}, {*measure.SIDES})
        self.assertNotIn("Wall against tsrs", measure.report([found]))

    def test_no_round_begins_after_the_time_is_over(self):
        def rounds_in(minutes):
            # Every look at the clock is a minute later.
            clock = iter(range(0, 60 * 1000, 60))
            with patch.object(measure.time, "monotonic", side_effect=lambda: next(clock)):
                return len({row["number"] for row in self.measure("time", 20, minutes=minutes)["rows"]})
        self.assertEqual(rounds_in(0.5), measure.FEWEST)
        self.assertEqual(rounds_in(3), measure.FEWEST + 3)
        self.assertEqual(rounds_in(1000), 20)

    def test_each_compiler_gets_the_setting_in_its_own_way(self):
        self.measure("time", 1)
        settings = {(side, tuple(argument for argument in arguments if argument in ("--singleThreaded", "--fast")),
                     tuple(sorted(variables))) for side, arguments, variables in self.commands}
        ours = {((), ("TS_SABI_CHECKERS", "TS_SABI_WORKERS", "TS_SABI_CHECKERS", "TS_SABI_WORKERS")), ((), ()),
                ((), ("TS_SABI_FAST", "TS_SABI_FAST"))}
        self.assertEqual(settings, {("base", *way) for way in ours} | {("head", *way) for way in ours}
                         | {("tsgo", (), ()), ("tsrs", (), ()), ("tsrs", ("--singleThreaded",), ()),
                            ("tsrs", ("--fast",), ())})

    def test_the_report_of_both_measurements(self):
        time, count = self.measure("time", 3), self.measure("count", 2)
        self.assertEqual(len(count["rows"]), 2 * len(measure.COUNTED) * len(measure.MODES))
        text = measure.report([time, count])
        self.assertIn("Base `base-revision`, change `head-revision`", text)
        self.assertIn("| hono | 1,000 ms | -50.00 % (+0.00 %, 6/6)", text)
        self.assertIn("| Project | tsgo | tsrs | ts-sabi |", text)
        self.assertIn("| hono | 2,000 ms · 2 MiB | 625 ms · 2 MiB | 500 ms · 2 MiB | -20.00 % (3/3) "
                      "| -20.00 % (3/3) | +0.00 % (0/3) |", text)
        self.assertIn("| mean of 1 | | | | -20.00 % | -20.00 % | +0.00 % |", text)
        self.assertIn("| Project | tsrs --fast | ts-sabi |", text)
        self.assertIn("| hono | emit | 1.000 G | **-50.00 %** | +0.00 %, +0.00 % | 0.625 G | -20.00 % |", text)
        self.assertIn("| hono | time, 3 of 3 |", text)
        # One of the two is enough for a report.
        self.assertNotIn("Instructions", measure.report([time]))
        self.assertNotIn("Base wall", measure.report([count]))

    def test_changed_output_is_not_measured(self):
        def sample(command, prefix, directory, env, count=False, timeout=0):
            row, answer = self.sample(command, prefix, directory, env, count)
            return row, (0, b"other", b"") if compiler(command) == "head" else answer
        for part in ("time", "count"):
            with self.assertRaisesRegex(SystemExit, "printed something else"):
                self.measure(part, 1, sample)

    def test_the_preset_may_print_another_answer(self):
        def sample(command, prefix, directory, env, count=False, timeout=0):
            row, answer = self.sample(command, prefix, directory, env, count)
            return row, (0, prefix.name.encode(), b"") if "TS_SABI_FAST" in env else answer
        self.assertEqual(len(self.measure("time", 1, sample)["rows"]), 2 * (4 + 5 + 4))

    def test_two_comparisons_are_not_put_in_one_report(self):
        found = self.measure("time", 1)
        with self.assertRaisesRegex(SystemExit, "different comparisons"):
            measure.report([found, {**found, "revisions": {**found["revisions"], "tsrs": "another"}}])


if __name__ == "__main__":
    unittest.main()
