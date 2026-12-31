#!/usr/bin/env python3
import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import compare
import editor

# A language server that knows no TypeScript: it answers with what it was asked, late if told so.
SERVER = """
import json, sys, time
log, late, other = open(sys.argv[1], "a"), float(sys.argv[2]), sys.argv[3]
def send(message):
    body = json.dumps({"jsonrpc": "2.0", **message}).encode()
    sys.stdout.buffer.write(b"Content-Length: %d\\r\\n\\r\\n" % len(body) + body)
    sys.stdout.buffer.flush()
while True:
    length = 0
    while (line := sys.stdin.buffer.readline().strip()):
        length = int(line.split(b":")[1])
    if not length:
        break
    message = json.loads(sys.stdin.buffer.read(length))
    method = message.get("method", "answer")
    print(method, file=log, flush=True)
    if method == "exit":
        break
    if method == "initialized":
        send({"id": 1, "method": "workspace/configuration", "params": {"items": [{}, {}]}})
    if "id" in message and method != "answer":
        time.sleep(late if method == "textDocument/hover" else 0)
        send({"id": message["id"], "result": [method, other if method == "textDocument/foldingRange" else ""]})
"""
SOURCE = """export function twice(value: number) {
  const text = "not.a.member";
  return Math.max(value, value * 2, text.length);
}
"""


class Places(unittest.TestCase):
    def test_strings_and_comments_have_none(self):
        text = "call(a.b, 'x.y(z)') // c.d()"
        names, members, calls = editor.places(text)
        self.assertEqual([text[offset] for offset in names], ["c", "a", "b"])
        self.assertEqual([text[offset] for offset in members], ["b"])
        self.assertEqual(calls, [5])

    def test_positions_count_utf_16(self):
        self.assertEqual(editor.Text("a\\n\U0001f600b".replace("\\n", "\n")).at(3), {"line": 1, "character": 2})


class Cells(unittest.TestCase):
    def test_every_kind_of_request_counts_alike(self):
        times = {(editor.OPENING, "diagnostic"): [5], (editor.OPENING, editor.FIRST): [90],
                 (editor.TYPING, "completion"): [1, 2, 60], (editor.TYPING, "hover"): [3, 3, 3],
                 (editor.AT_ONCE, "completion"): [9], (editor.AT_ONCE, editor.KEYSTROKE): [10, 30, 20],
                 (editor.BROWSING, "hover"): [1] * 100, (editor.BROWSING, "references"): [100]}
        found = editor.felt(times)
        self.assertEqual({setting: round(value, 6) for setting, value in found.items()},
                         {editor.OPENING: 90, editor.TYPING: 5, editor.AT_ONCE: 20, editor.BROWSING: 10})


class Project(unittest.TestCase):
    def measure(self, late=0.0, other="", rounds=2, minutes=10):
        """Measure a small project with stand-ins for the servers; `late` and `other` are the change's."""
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary).resolve()
            (root / "project").mkdir()
            for name in ("a", "b", "c"):
                (root / f"project/{name}.ts").write_text(SOURCE + f"export const {name} = twice(1);\n" * 9)
            (root / "server.py").write_text(SERVER)
            for side in ("base", "head", "tsrs"):
                (root / f"compiler-{side}").mkdir()
                (root / f"compiler-{side}/compiler").write_text(
                    f"#!/bin/sh\nexec {sys.executable} {root}/server.py {root}/log-{side} "
                    + (f"{late} '{other}'\n" if side == "head" else "0 ''\n"))
                (root / f"compiler-{side}/revision").write_text(side)
            files = sorted((root / "project").glob("*.ts"))
            real = tempfile.TemporaryDirectory
            with patch.object(editor, "choose_files", return_value=(files, files[0])), \
                 patch.object(editor.measure, "described", return_value={"project": "hono", "part": "editor", "processor": "one"}), \
                 patch.object(editor.Server, "peak", return_value=2048), \
                 patch.object(editor.tempfile, "TemporaryDirectory", side_effect=lambda dir=None: real(
                     dir=None if dir == "/dev/shm" else dir)), \
                 patch.dict(compare.PROJECTS, {"hono": compare.Project("", "", (), 1)}), \
                 contextlib.redirect_stdout(io.StringIO()):
                editor.measure_project("hono", root / "project", root, root / "out", rounds, minutes)
            self.log = (root / "log-head").read_text().split()
            return json.loads((root / "out/measurement.json").read_text())

    def test_a_session_and_its_cells(self):
        found = self.measure()
        self.assertEqual(len(found["rows"]), 2 * 4 * len(editor.CELLS))
        self.assertEqual({row["number"] for row in found["rows"]}, {1, 2})
        self.assertEqual({row["side"] for row in found["rows"]}, {"base", "head", "again", "tsrs"})
        self.assertTrue(all(row["wall_seconds"] > 0 and row["rss_kib"] == 2048 for row in found["rows"]))
        # Three sessions of the change; every keystroke is a change of the document.
        self.assertEqual(self.log.count("initialize"), 3)
        self.assertEqual(self.log.count("textDocument/didChange"), 3 * 2 * editor.EDITS)
        self.assertEqual(self.log.count("answer"), 3)
        self.assertEqual(self.log.count("shutdown"), 3)
        self.assertEqual(editor.changed_answers(found)[0], [])
        self.assertIn("| typing: hover |", editor.report([found]))

    def test_a_slower_hover_and_another_answer(self):
        found = self.measure(late=0.02, other="something else", rounds=1)
        cells = {(row["side"], row["setting"]): row["wall_seconds"] for row in found["rows"]}
        self.assertGreater(cells["head", editor.TYPING], cells["base", editor.TYPING] + 0.015)
        changed, asked = editor.changed_answers(found)
        self.assertGreater(asked, len(changed))
        self.assertEqual({question.rstrip("'").split()[-1] for question in changed}, {"foldingRange"})
        self.assertIn(f"Answers of the change unlike the base's: {len(changed)} of {asked}.", editor.report([found]))


if __name__ == "__main__":
    unittest.main()
