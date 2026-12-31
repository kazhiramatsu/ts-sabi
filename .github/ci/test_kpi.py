#!/usr/bin/env python3
import contextlib
import io
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import compare
import kpi
import measure

ONE = "--noEmit, one thread"
# The runner is faster in some rounds than in others, for every compiler alike.
SPEEDS = (1.0, 1.1, 0.9, 1.05, 0.95, 1.2, 0.8, 1.0, 1.1, 0.9)


def measurement(project="hono", head=1.0, tsrs=1.2, peak=1.0, cells=(ONE,), part="time"):
    """Ten rounds in which the change takes `head` times and tsrs `tsrs` times as long as the base."""
    rows = []
    for name in cells:
        mode, setting = measure.CELLS[name]
        for number, speed in enumerate(SPEEDS, 1):
            # The two runs of the base differ a little, now one way and now the other.
            again = 1.002 if number % 2 else 0.998
            for side, factor, size in (("base", 1, 1), ("again", again, 1), ("head", head, peak), ("tsrs", tsrs, 0.9)):
                rows.append({"side": side, "mode": mode, "setting": setting, "number": number,
                             "wall_seconds": speed * factor, "rss_kib": 102400 * size})
    return {"project": project, "part": part, "rows": rows, "amount": 10,
            "revisions": {"base": "b" * 40, "head": "a" * 40, "tsrs": "c" * 40}, "versions": {"tsrs": "7.1"}}


def everywhere(head, **more):
    return [measurement(project, head=head, **more) for project in compare.PROJECTS]


def findings(first, second=()):
    return kpi.judge(kpi.cells_of(first), kpi.cells_of(second))


class Suspects(unittest.TestCase):
    def test_equal_faster_and_hardly_slower_cells_are_none(self):
        for head in (1.0, 0.9, 1.003):
            self.assertEqual(kpi.suspects(kpi.cells_of([measurement(head=head)])), {})

    def test_slower_and_heavier_cells_go_to_another_machine(self):
        found = kpi.suspects(kpi.cells_of([measurement("zod", head=1.02, cells=(ONE, "emit, preset")),
                                           measurement("vue", peak=1.06), measurement("hono")]))
        self.assertEqual(found, {("zod", ONE): ["time"], ("zod", "emit, preset"): ["time"], ("vue", ONE): ["memory"]})
        self.assertEqual(kpi.matrix(found), [{"project": "zod", "cells": f"{ONE}\nemit, preset"},
                                             {"project": "vue", "cells": ONE}])
        # The matrix names cells that measure.py knows.
        self.assertTrue(all(name in measure.CELLS for job in kpi.matrix(found) for name in job["cells"].split("\n")))

    def test_the_noise_of_a_runner_is_no_suspect(self):
        rows = measurement()
        for row in rows["rows"]:
            if row["side"] == "head":
                row["wall_seconds"] *= 1.05 if row["number"] % 2 else 0.97
        self.assertEqual(kpi.suspects(kpi.cells_of([rows])), {})


class Verdict(unittest.TestCase):
    def test_a_slowdown_fails_only_when_another_machine_shows_it_too(self):
        slower = [measurement(head=1.02)]
        self.assertEqual([finding.fails for finding in findings(slower, slower)], [True])
        found = findings(slower, [measurement(head=0.999)])
        self.assertEqual([finding.fails for finding in found], [False])
        self.assertIn("did not repeat", found[0].text)

    def test_a_suspect_that_was_not_measured_again_fails(self):
        self.assertEqual([finding.fails for finding in findings([measurement(head=1.02)])], [True])

    def test_a_small_slowdown_is_reported_and_fails_when_it_costs_the_lead(self):
        for tsrs, fails in ((1.2, False), (0.997, True)):
            small = [measurement(head=1.0085, tsrs=tsrs)]
            self.assertEqual([finding.fails for finding in findings(small, small)], [fails])

    def test_a_higher_peak(self):
        heavy = [measurement(peak=1.06)]
        self.assertEqual([finding.fails for finding in findings(heavy, heavy)], [True])
        self.assertEqual([finding.fails for finding in findings(heavy, [measurement(peak=1.01)])], [False])
        self.assertEqual(findings([measurement(peak=1.04)]), [])

    def test_a_mean_over_all_the_projects(self):
        # Too little for any cell, but in every project.
        found = findings(everywhere(1.0049) + [], [])
        self.assertEqual(found, [])
        found = findings(everywhere(1.006), everywhere(1.006))
        self.assertEqual([finding.fails for finding in found], [True] + [False] * 8)
        self.assertIn("on average over all the projects (+0.60 %)", found[0].text)
        self.assertIn("a higher peak on average", findings(everywhere(1.0, peak=1.03))[0].text)
        # One project is no average.
        self.assertEqual(findings([measurement(peak=1.03)]), [])

    def test_the_owner_may_accept(self):
        slower = [measurement(head=1.02)]
        text, result, failed = kpi.judged(slower, slower, accepted=False)
        self.assertTrue(failed)
        self.assertIn("## KPIs NOT met", text)
        self.assertIn("| **not met** |", text)
        self.assertIn("- **FAILS** hono", text)
        text, result, failed = kpi.judged(slower, slower, accepted=True)
        self.assertFalse(failed)
        self.assertEqual(result["verdict"], "accepted by the owner")


class Scoreboard(unittest.TestCase):
    def test_won_tied_and_lost(self):
        self.assertEqual([kpi.state(ratio) for ratio in (0.98, 0.995, 1.0, 1.005, 1.02)],
                         ["won", "tied", "tied", "tied", "lost"])
        text, result, failed = kpi.judged([measurement("hono", tsrs=1.25), measurement("zod", tsrs=0.8)], [], False)
        self.assertFalse(failed)
        self.assertIn("| Time against tsrs | every cell won | 1 won, 0 tied, 1 lost; mean +0.00 % | open |", text)
        self.assertIn("| hono | 1,000 ms · 100 MiB |", text)
        self.assertIn("-20.00 % won", text)
        self.assertEqual(result["cells"][0]["tsrs"], [0.8, 1.1111])

    def test_without_tsrs(self):
        alone = measurement()
        alone["rows"] = [row for row in alone["rows"] if row["side"] != "tsrs"]
        text, _, failed = kpi.judged([alone], [], False)
        self.assertFalse(failed)
        self.assertNotIn("against tsrs |", text)


class Commands(unittest.TestCase):
    def test_from_measurements_to_the_history(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for place, found in (("first/hono", measurement(head=1.02)), ("second/hono", measurement(head=1.0))):
                (root / place).mkdir(parents=True)
                (root / place / "measurement.json").write_text(json.dumps(found))
            output = io.StringIO()
            with contextlib.redirect_stdout(output):
                kpi.main(["suspects", str(root / "first")])
            self.assertEqual(json.loads(output.getvalue()), [{"project": "hono", "cells": ONE}])
            with contextlib.redirect_stdout(io.StringIO()), \
                 patch.dict(os.environ, {"DATE": "2027-01-01", "GITHUB_STEP_SUMMARY": str(root / "summary")}):
                kpi.main(["judge", str(root / "first"), str(root / "second"), str(root / "result.json")])
                kpi.main(["record", str(root / "result.json"), str(root)])
                kpi.main(["record", str(root / "result.json"), str(root)])
            self.assertIn("## KPIs met", (root / "summary").read_text())
            page = (root / "README.md").read_text()
            self.assertEqual(len((root / "history.jsonl").read_text().splitlines()), 2)
            self.assertEqual(page.count("| `aaaaaaaaa` | 2027-01-01 | 1, 0, 0 |"), 2)
            self.assertIn("| hono | -15.00 % won |", page)

    def test_measurements_of_two_comparisons_are_refused(self):
        with tempfile.TemporaryDirectory() as temporary:
            for name in ("hono", "zod"):
                (Path(temporary) / name).mkdir()
                other = measurement(name)
                other["revisions"]["head"] = name
                (Path(temporary) / name / "measurement.json").write_text(json.dumps(other))
            with self.assertRaisesRegex(SystemExit, "different comparisons"):
                kpi.measurements_in(temporary)


if __name__ == "__main__":
    unittest.main()
