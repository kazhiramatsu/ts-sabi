"""Selection and gate contracts of .github/ci/replay.py; no build."""
import importlib.util
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location("replay", ROOT / ".github/ci/replay.py")
replay = importlib.util.module_from_spec(spec)
spec.loader.exec_module(replay)


class SelectionTests(unittest.TestCase):
    def test_documentation_only_changes_select_nothing(self):
        plan = replay.selection(["docs/design/README.md", "README.md", "CONTRIBUTING.md", "LICENSE"])
        self.assertEqual((plan["rust"], plan["conformance_ts71"]), (False, False))

    def test_any_other_change_selects_both_groups(self):
        for path in ("crates/checker/src/engine.rs", "CLAUDE.md", ".github/workflows/ci.yml",
                     "scripts/conformance_ts71.py", "vendor/typescript-native/x/manifest.json",
                     "ratchets/ts71/7.1.0-dev-aa814927.tsv", "docs-not-a-directory.md"):
            plan = replay.selection(["docs/design/README.md", path])
            self.assertEqual((plan["rust"], plan["conformance_ts71"]), (True, True), path)

    def test_an_unknown_change_range_selects_both_groups(self):
        plan = replay.selection(None)
        self.assertEqual((plan["rust"], plan["conformance_ts71"]), (True, True))
        self.assertEqual(replay.changed_paths("workflow_dispatch", {}), None)
        self.assertEqual(replay.changed_paths("push", {"before": "0" * 40}), None)


class GateTests(unittest.TestCase):
    def needs(self, rust, conformance, selected):
        return {
            "plan": {"result": "success",
                     "outputs": {"has_rust": selected, "has_conformance_ts71": selected}},
            "rust": {"result": rust, "outputs": {"corpus_tests": '["a","b"]'}},
            "verify": {"result": rust},
            "conformance-ts71": {"result": conformance},
            "corpus": {"result": conformance, "outputs": {"corpus_tests": '["a","b"]'}},
        }

    def test_selected_jobs_must_succeed(self):
        replay.verify_gate(self.needs("success", "success", "true"))
        with self.assertRaises(ValueError):
            replay.verify_gate(self.needs("failure", "success", "true"))
        with self.assertRaises(ValueError):
            replay.verify_gate(self.needs("success", "skipped", "true"))

    def test_selected_checks_must_run_and_finish(self):
        for job in ("verify", "corpus"):
            for result in ("failure", "cancelled", "skipped"):
                needs = self.needs("success", "success", "true")
                needs[job]["result"] = result
                with self.assertRaises(ValueError):
                    replay.verify_gate(needs)
            needs = self.needs("success", "success", "true")
            del needs[job]
            with self.assertRaises(ValueError):
                replay.verify_gate(needs)

    def test_ignored_cases_must_be_covered_once_by_name(self):
        for job in ("rust", "corpus"):
            for inventory in ('["a"]', '["b","c"]', '["a","b","c"]', '["a","a","b"]',
                              '["b","a"]', '["", "b"]', '["a",1]', "null", "[]", "invalid"):
                with self.subTest(job=job, inventory=inventory):
                    needs = self.needs("success", "success", "true")
                    needs[job]["outputs"]["corpus_tests"] = inventory
                    with self.assertRaises(ValueError):
                        replay.verify_gate(needs)
            needs = self.needs("success", "success", "true")
            del needs[job]["outputs"]
            with self.assertRaises(ValueError):
                replay.verify_gate(needs)

    def test_empty_reports_cannot_certify_each_other(self):
        needs = self.needs("success", "success", "true")
        for job in ("rust", "corpus"):
            needs[job]["outputs"]["corpus_tests"] = "[]"
        with self.assertRaises(ValueError):
            replay.verify_gate(needs)

    def test_unselected_jobs_must_be_skipped(self):
        replay.verify_gate(self.needs("skipped", "skipped", "false"))
        with self.assertRaises(ValueError):
            replay.verify_gate(self.needs("success", "skipped", "false"))

    def test_the_plan_must_succeed_and_name_every_job(self):
        needs = self.needs("success", "success", "true")
        needs["plan"]["result"] = "failure"
        with self.assertRaises(ValueError):
            replay.verify_gate(needs)
        with self.assertRaises(ValueError):
            replay.verify_gate({"plan": {"result": "success", "outputs": {}}})


if __name__ == "__main__":
    unittest.main()
