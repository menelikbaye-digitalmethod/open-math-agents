#!/usr/bin/env python3
"""Exercise tools/check.sh with real lint and deterministic compiler output."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
ACCEPTED = "kernel accepted; axioms within propext, Classical.choice, Quot.sound"
STATEMENT_ACCEPTED = "the statement compiles; it now needs a human review of the translation"
NO_AXIOMS = "'OMA.solution' does not depend on any axioms\n"
ALLOWED_AXIOMS = "'OMA.solution' depends on axioms: [propext,\n Classical.choice, Quot.sound]\n"
LONG_WARNINGS = "Fixture.lean:1:1: warning: λ from fake Lean\n" * 5120
# check.sh prints a random marker right before the axiom report and reads only what follows it. The fake Lean prints
# that marker where a log says @NONCE@, or as its first line.
NONCE = "@NONCE@"

# The fake Lean answers `lean --json` like the real one: one JSON message per line on stdout. A log line
# `<file>:<line>:<col>: warning|error: <text>` is that diagnostic; any other line is an information message (a line
# starting with a space continues the previous one), placed on the marker's line for the marker, on the last line of
# the file after it, and on line 1 before it. A diagnostic of file @SUB@ is one of the compiled file. Lines starting with @RAW@ go to stdout as they are, @ERR@ to stderr.
FAKE_LEAN_JSON = r"""
import json, re, sys
src, log = sys.argv[1], open(sys.argv[2], encoding="utf-8").read()
nonce = re.findall(r"OMA_AUDIT_[0-9a-f]*", open(src, encoding="utf-8").read())[-1]
last = open(src, encoding="utf-8").read().count("\n")
if "@NONCE@" not in log:
    log = nonce + "\n" + log
log = log.replace("@NONCE@", nonce)
seen, msgs, err = False, [], []
for line in log.split("\n")[:-1] if log.endswith("\n") else log.split("\n"):
    if line.startswith("@RAW@"):
        msgs.append(line[5:]); continue
    if line.startswith("@ERR@"):
        err.append(line[5:]); continue
    if line.startswith(" ") and msgs and isinstance(msgs[-1], dict):
        msgs[-1]["data"] += "\n" + line; continue
    d = re.fullmatch(r"(\S+?):(\d+):(\d+): (warning|error): (.*)", line)
    if d:
        file, row, col, sev, text = d.group(1), int(d.group(2)), int(d.group(3)), d.group(4), d.group(5)
        file = src if file == "@SUB@" else file
    else:
        file, col, sev, text = src, 0, "information", line
        row = last - 1 if line == nonce else last if seen else 1
        seen = seen or line == nonce
    msgs.append({"caption": "", "data": text, "fileName": file, "pos": {"line": row, "column": col},
                 "severity": sev})
for m in msgs:
    print(m if isinstance(m, str) else json.dumps(m, ensure_ascii=False))
for line in err:
    print(line, file=sys.stderr)
"""

FAKE_LAKE = """#!/usr/bin/env bash
if [[ $1 == build ]]; then exit 0; fi
src="${@: -1}"
[[ $1 == env && $2 == lean && $3 == --json && -s $src ]] || exit 97
printf '%s\\n' "${*:4:$#-4}" > "$OMA_TEST_COMPILED.flags"
if [[ -n "$OMA_TEST_AUDIT_LINE" ]]; then
  [[ $(tail -n 1 "$src") == "$OMA_TEST_AUDIT_LINE" ]] || exit 98
fi
: > "$OMA_TEST_COMPILED"
cp "$src" "$OMA_TEST_COMPILED.src"
"$OMA_TEST_PYTHON" -I "$OMA_TEST_FAKE_LEAN" "$src" "$OMA_TEST_LOG"
exit "$OMA_TEST_COMPILER_EXIT"
"""

PYTHON_LAUNCHER = """#!/usr/bin/env bash
if [[ $1 == -I ]] && { [[ $2 == - ]] || [[ $2 == -c && $3 == *"does not depend on any axioms"* ]]; }; then
  case "$OMA_TEST_AUDIT_RESULT" in
    failed) printf '%s\\n' OK; exit 7 ;;
    empty) exit 0 ;;
    unrecognized) printf '%s\\n' 'unexpected audit result'; exit 0 ;;
  esac
fi
exec "$OMA_TEST_PYTHON" "$@"
"""

GREP_LAUNCHER = """#!/usr/bin/env bash
if [[ "$OMA_TEST_SCAN_FAILS" == 1 && "$*" == *": error"* ]]; then
  cat > /dev/null
  exit 2
fi
exec "$OMA_TEST_GREP" "$@"
"""


class CheckTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        scratch = tempfile.TemporaryDirectory()
        cls.addClassCleanup(scratch.cleanup)
        temp = Path(scratch.name)
        cls.root, cls.fc, cls.bin = (temp / name for name in ("repo", "fc", "bin"))
        for directory in ("data", "tools", "proofs", "statements"):
            (cls.root / directory).mkdir(parents=True)
        cls.bin.mkdir()
        subprocess.run(["git", "init", "-q", "--template=", cls.fc], check=True)
        git_fc = ["git", "-C", cls.fc]
        subprocess.run(
            git_fc + [
                "-c", "user.name=Checker Fixture", "-c", "user.email=fixture@example.invalid",
                "commit", "--allow-empty", "--no-gpg-sign", "-qm", "checker fixture",
            ],
            check=True,
        )
        pin = subprocess.check_output(git_fc + ["rev-parse", "HEAD"], text=True).strip()
        (cls.fc / "lakefile.toml").touch()

        for path in ("tools/check.sh", "tools/lint.py", "tools/oma_audit.lean",
                     "data/extra.json", "data/placeholders.json"):
            shutil.copy2(ROOT / path, cls.root / path)
        catalog = json.loads((ROOT / "data/catalog.json").read_text(encoding="utf-8"))
        catalog["meta"]["upstreamCommit"] = pin
        (cls.root / "data/catalog.json").write_text(json.dumps(catalog), encoding="utf-8")
        problems = {p["id"]: p for p in catalog["problems"]}
        proof = problems["Erdos3.erdos_3.variants.gowers"]
        cls.proof = f"proofs/{proof['id']}.lean"
        (cls.root / cls.proof).write_text(
            f"import {proof['module']}\n\n"
            f"theorem OMA.solution : type_of% @{proof['decl']} := by\n  exact?\n",
            encoding="utf-8",
        )
        value = problems["BusyBeaver.BB_6"]
        cls.value = f"proofs/{value['id']}.lean"
        cls.placeholder = "BusyBeaver.BB_6.answer"
        (cls.root / cls.value).write_text(
            f"import {value['module']}\n\ndef OMA.answer : ℕ := 0\n\n"
            f"theorem OMA.solution : {cls.placeholder} = OMA.answer → type_of% @{value['decl']} := by\n  exact?\n",
            encoding="utf-8",
        )
        statement = json.loads((cls.root / "data/extra.json").read_text(encoding="utf-8"))["problems"][0]["id"]
        namespace = "OMA.S_" + "".join(c if c.isalnum() else "_" for c in statement)
        cls.statement = f"statements/{statement}.lean"
        (cls.root / cls.statement).write_text(
            f"import Mathlib\n\nnamespace {namespace}\n\n"
            f"theorem main : ∀ n : ℕ, n + 0 = n := by\n  sorry\n\nend {namespace}\n",
            encoding="utf-8",
        )
        for command, body in (("lake", FAKE_LAKE), ("python3", PYTHON_LAUNCHER), ("grep", GREP_LAUNCHER)):
            (cls.bin / command).write_text(body, encoding="utf-8")
            (cls.bin / command).chmod(0o755)
        (cls.bin / "fake_lean.py").write_text(FAKE_LEAN_JSON, encoding="utf-8")

    def check(
        self, log, status, verdict, reason, *,
        submission=None, audit_line="", compiler_exit=0, audit_result="", scan_fails=False, stdout=False,
        fc=None, template=None, shared_sources=False, shown_log=None,
    ):
        submission = submission or self.proof
        with tempfile.TemporaryDirectory(dir=self.root) as tmp:
            work = Path(tmp)
            log_file = work / "compiler.log"
            log_file.write_text(log, encoding="utf-8")
            compiled = work / "compiled"
            verdict_file = work / "verdict.json"
            env = dict(
                os.environ,
                PATH=str(self.bin) + os.pathsep + os.environ["PATH"],
                LC_ALL="C.UTF-8",
                OMA_FC=str(fc or self.fc),
                OMA_TEST_COMPILED=str(compiled),
                OMA_TEST_LOG=str(log_file),
                OMA_TEST_COMPILER_EXIT=str(compiler_exit),
                OMA_TEST_AUDIT_LINE=audit_line,
                OMA_TEST_AUDIT_RESULT=audit_result,
                OMA_TEST_SCAN_FAILS=str(int(scan_fails)),
                OMA_TEST_PYTHON=sys.executable,
                OMA_TEST_GREP=shutil.which("grep"),
                OMA_TEST_FAKE_LEAN=str(self.bin / "fake_lean.py"),
            )
            if template is not None:
                env["OMA_FC_TEMPLATE"] = str(template)
            if shared_sources:
                env["OMA_FC_SHARED_SOURCES"] = "1"
            command = ["bash", "tools/check.sh", submission]
            if not stdout:
                command.append(str(verdict_file.relative_to(self.root)))
            result = subprocess.run(
                command, cwd=self.root, env=env, capture_output=True, text=True, encoding="utf-8", timeout=20,
            )
            output = result.stdout if stdout else verdict_file.read_text(encoding="utf-8")
            data = json.loads(output)
            context = f"{data['verdict']} ({data['reason']!r}), stderr: {result.stderr!r}"
            self.assertTrue(data["ok"], context)
            self.assertTrue(compiled.is_file(), context)
            self.assertEqual(data["file"], submission)
            self.assertEqual(data["errors"], [])
            self.assertEqual(result.returncode, status, context)
            self.assertEqual(data["verdict"], verdict, context)
            self.assertEqual(data["reason"], reason)
            expected = log if shown_log is None else shown_log
            nonce = re.findall(r"OMA_AUDIT_[0-9a-f]+", (work / "compiled.src").read_text(encoding="utf-8"))[-1]
            if NONCE not in log:
                expected = NONCE + "\n" + expected
            shown = re.sub(r"OMASubmission_[0-9]+\.lean", "@SUB@", data["log"])
            self.assertEqual(shown, expected.replace(NONCE, nonce).rstrip("\n")[-6000:])
            if not stdout:
                self.assertEqual(result.stdout, "")
            data["_flags"] = (work / "compiled.flags").read_text(encoding="utf-8").strip()
            data["_src"] = (work / "compiled.src").read_text(encoding="utf-8")
            return data

    def test_lint_failure_skips_batch_project_setup(self):
        with tempfile.TemporaryDirectory() as tmp:
            scratch = Path(tmp)
            output = scratch / "verdict.json"
            submission = self.root / "proofs" / "Unknown.proof.lean"
            submission.write_text("import Mathlib\n", encoding="utf-8")
            self.addCleanup(submission.unlink)
            result = subprocess.run(
                ["bash", "tools/check.sh", str(submission.relative_to(self.root)), str(output)],
                cwd=self.root, env=dict(os.environ, OMA_FC=str(scratch / "private"),
                                        OMA_FC_TEMPLATE=str(scratch / "missing-template")),
                capture_output=True, text=True, timeout=20,
            )
            data = json.loads(output.read_text(encoding="utf-8"))
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertEqual(data["verdict"], "rejected")
            self.assertTrue(data["reason"].startswith("lint:"), data)
            self.assertFalse((scratch / "private").exists())

    def test_batch_project_copies_trusted_build_and_writes_privately(self):
        for shared in (False, True) if sys.platform == "linux" else (False,):
            with self.subTest(shared=shared), tempfile.TemporaryDirectory() as tmp:
                scratch = Path(tmp)
                template, private = scratch / "template", scratch / "private"
                shutil.copytree(self.fc, template)
                (template / "lakefile.toml").write_text("[package]\n", encoding="utf-8")
                (template / "FormalConjectures").mkdir()
                (template / ".lake" / "build").mkdir(parents=True)
                (template / ".lake" / "build" / "marker").write_bytes(b"pinned build")
                (private / ".lake" / "packages").mkdir(parents=True)
                if shared:
                    # Stand-ins for the bind mounts made by Bubblewrap.
                    for name in (".git", "FormalConjectures"):
                        (private / name).symlink_to(template / name)
                self.check(NO_AXIOMS, 0, "accepted", ACCEPTED, fc=private, template=template, shared_sources=shared)
                self.assertEqual((private / ".lake" / "build" / "marker").read_bytes(), b"pinned build")
                self.assertEqual((private / "FormalConjectures").is_symlink(), shared)
                self.assertIn("OMAStatements", (private / "lakefile.toml").read_text(encoding="utf-8"))
                self.assertEqual((template / "lakefile.toml").read_text(encoding="utf-8"), "[package]\n")

    def test_long_clean_log(self):
        self.check(LONG_WARNINGS + NONCE + "\n" + ALLOWED_AXIOMS, 0, "accepted", ACCEPTED)

    def test_value_question_report_before_tail(self):
        data = self.check(
            ALLOWED_AXIOMS + LONG_WARNINGS, 0, "accepted", ACCEPTED, submission=self.value,
            audit_line=f"#oma_axioms _root_.OMA.solution skipping _root_.{self.placeholder}",
        )
        self.assertEqual(data["skipAxiomsOf"], [self.placeholder])

    def test_value_audit_is_elaborated_before_the_submission(self):
        # tools/oma_audit.lean goes between the imports and the first declaration; only its command is at the end.
        audit = (ROOT / "tools/oma_audit.lean").read_text(encoding="utf-8")
        original = (self.root / self.value).read_text(encoding="utf-8")
        head, body = original.split("\n", 1)
        variants = {
            "plain": original,
            "comments around the import": f"/- a header /- nested -/ comment -/\n{head} -- trailing\n-- line\n{body}",
            "doc comment after the import": f"{head}\n/-- the answer -/\n{body.lstrip()}",
        }
        try:
            for name, text in variants.items():
                with self.subTest(name=name):
                    (self.root / self.value).write_text(text, encoding="utf-8")
                    src = self.check(
                        ALLOWED_AXIOMS, 0, "accepted", ACCEPTED, submission=self.value,
                        audit_line=f"#oma_axioms _root_.OMA.solution skipping _root_.{self.placeholder}",
                    )["_src"]
                    at = src.index(audit)
                    before, after = src[:at], src[at + len(audit):]
                    self.assertEqual(before.rstrip("\n"), text[: text.index(head) + len(head)])
                    self.assertTrue(after.lstrip("\n").startswith(text[text.index(head) + len(head):].lstrip("\n")))
                    self.assertNotIn("def OMA.answer", before)
                    last = [line for line in after.splitlines() if line.strip()][-3:]
                    self.assertTrue(last[0].startswith("example : _root_."), last)
                    self.assertRegex(last[1], r'^#print "OMA_AUDIT_[0-9a-f]{32}"$')
                    self.assertEqual(last[2], f"#oma_axioms _root_.OMA.solution skipping _root_.{self.placeholder}")
        finally:
            (self.root / self.value).write_text(original, encoding="utf-8")

    def test_log_shows_submitted_line_numbers(self):
        # The audit inserted after the imports of a value proof does not move the line numbers shown in the log.
        added = (ROOT / "tools/oma_audit.lean").read_text(encoding="utf-8").count("\n") + 2
        line = 3  # the line of OMA.answer in the fixture, below the import on line 1
        diagnostic = "@SUB@:%d:4: error: boom\n"
        data = self.check(diagnostic % (line + added), 1, "rejected", "compiler reported errors", submission=self.value,
                          shown_log=diagnostic % line)
        self.assertEqual(data["_src"].splitlines()[line + added - 1], "def OMA.answer : ℕ := 0")
        # without an inserted audit, positions are shown as Lean reports them
        self.check(diagnostic % line, 1, "rejected", "compiler reported errors")

    def test_forbidden_axiom(self):
        self.check(
            LONG_WARNINGS + NONCE + "\n'OMA.solution' depends on axioms: [Classical.choice, sorryAx]\n",
            1, "rejected", "uses forbidden axioms: sorryAx",
        )

    def test_missing_report(self):
        self.check(
            "'OMAxsolution' does not depend on any axioms\n", 1, "rejected", "no axiom report for OMA.solution",
        )

    def test_early_compiler_error(self):
        diagnostic = "Fixture.lean:2:3: error: an error even though Lean exited zero\n"
        for submission, report in ((self.proof, ALLOWED_AXIOMS), (self.statement, "")):
            with self.subTest(submission=submission):
                self.check(
                    diagnostic + LONG_WARNINGS + report, 1, "rejected", "compiler reported errors",
                    submission=submission,
                )

    def test_audit_process_failure(self):
        for output, reason in (
            ("failed", "axiom audit failed"),
            ("empty", "axiom audit returned an unexpected result"),
            ("unrecognized", "axiom audit returned an unexpected result"),
        ):
            with self.subTest(output=output):
                self.check(NO_AXIOMS, 2, "fault", reason, audit_result=output)

    def test_diagnostic_scan_failure(self):
        self.check(NO_AXIOMS, 2, "fault", "compiler diagnostic scan failed", scan_fails=True)

    def test_no_axioms(self):
        self.check(NO_AXIOMS, 0, "accepted", ACCEPTED, audit_line="#print axioms _root_.OMA.solution")

    def test_report_on_another_declaration(self):
        # Only a whole line starting with the exact name is the report on OMA.solution.
        for line in ("'b'OMA.solution' does not depend on any axioms\n",
                     "'b'OMA.solution' depends on axioms: [propext]\n",
                     "info: 'OMA.solution' does not depend on any axioms\n",
                     "'OMA.solution' does not depend on any axioms, really\n"):
            with self.subTest(line=line):
                self.check(line, 1, "rejected", "no axiom report for OMA.solution")
        # Two report-shaped lines after the marker: no report is trusted.
        self.check("'b'OMA.solution' does not depend on any axioms\n'OMA.solution' depends on axioms: [sorryAx]\n",
                   1, "rejected", "no axiom report for OMA.solution")

    def test_report_is_the_message_of_the_audit_command(self):
        # Only Lean's own message from the last line of the file is the report, and it must be the only report-shaped
        # line after the marker.
        def msg(line, text):
            return json.dumps({"caption": "", "data": text, "fileName": "@SUB@", "pos": {"line": line, "column": 0},
                               "severity": "information"})
        report = NO_AXIOMS.rstrip("\n")
        cases = {
            # printed on stderr by code running during the compilation
            "stderr only": ("@ERR@" + report + "\n", "no axiom report for OMA.solution"),
            "stderr and a real report": ("@ERR@" + report + "\n'OMA.solution' depends on axioms: [sorryAx]\n",
                                         "uses forbidden axioms: sorryAx"),
            # written straight to stdout, next to the real report
            "raw line before the report": ("@RAW@" + report + "\n" + "'OMA.solution' depends on axioms: [sorryAx]\n",
                                           "no axiom report for OMA.solution"),
            "raw line after the report": ("'OMA.solution' depends on axioms: [sorryAx]\n@RAW@" + report + "\n",
                                          "no axiom report for OMA.solution"),
            "message on another line": ("@RAW@" + msg(3, report) + "\n", "no axiom report for OMA.solution", report),
            "report-shaped message in between": ("'OMA.solution' depends on axioms: [sorryAx]\n" + report + "\n",
                                                 "no axiom report for OMA.solution"),
            # a linter can still report on the last commands
            "warning in between": ("x.lean:9:0: warning: no module docstring\n" + report + "\n", ACCEPTED),
            "garbage in between": ("@RAW@garbage\n" + report + "\n", ACCEPTED),
        }
        for name, (log, reason, *shown) in cases.items():
            with self.subTest(name=name):
                lines = log.rstrip("\n").split("\n")
                shown = shown[0] if shown else "\n".join(
                    [line.removeprefix("@RAW@") for line in lines if not line.startswith("@ERR@")] +
                    [line[5:] for line in lines if line.startswith("@ERR@")]).strip("\n")
                verdict, status = ("accepted", 0) if reason == ACCEPTED else ("rejected", 1)
                self.check(log.replace("@SUB@", "x"), status, verdict, reason, shown_log=shown.replace("@SUB@", "x"))
        # stderr output is shown after the messages
        self.check("@ERR@note\n" + NO_AXIOMS, 0, "accepted", ACCEPTED, shown_log=NO_AXIOMS + "note\n")

    def test_report_before_marker_is_ignored(self):
        self.check(NO_AXIOMS + NONCE + "\n", 1, "rejected", "no axiom report for OMA.solution")

    @unittest.skipUnless(sys.platform == "linux", "verify stdout redirection on the Linux runner")
    def test_stdout_verdict(self):
        self.check(NO_AXIOMS, 0, "accepted", ACCEPTED, stdout=True)

    def test_statement(self):
        data = self.check("warning: declaration uses sorry\n", 0, "accepted", STATEMENT_ACCEPTED, submission=self.statement)
        # built later as a library with formal-conjectures' leanOptions: compiled here with the same (#126030)
        self.assertEqual(data["_flags"], "-DautoImplicit=false -DrelaxedAutoImplicit=false")

    def test_merged_libraries_keep_submission_options(self):
        # merged files were checked with autoImplicit on: their library build must not be stricter (#44017)
        self.check(NO_AXIOMS, 0, "accepted", ACCEPTED)
        lakefile = (self.fc / "lakefile.toml").read_text(encoding="utf-8")
        self.assertIn('[[lean_lib]]\nname = "OMAStatements"\nglobs = ["OMAStatements.+"]\n'
                      'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n', lakefile)
        # a checkout prepared by the previous check.sh (library without options) is upgraded, once
        (self.fc / "lakefile.toml").write_text('[package]\n\n[[lean_lib]]\nname = "OMAStatements"\nglobs = ["OMAStatements.+"]\n',
                                               encoding="utf-8")
        self.check(NO_AXIOMS, 0, "accepted", ACCEPTED)
        self.check(NO_AXIOMS, 0, "accepted", ACCEPTED)
        lakefile = (self.fc / "lakefile.toml").read_text(encoding="utf-8")
        self.assertEqual(lakefile.count("leanOptions"), 1, lakefile)
        self.assertIn('globs = ["OMAStatements.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n', lakefile)

    def test_proof_keeps_default_options(self):
        self.assertEqual(self.check(NO_AXIOMS, 0, "accepted", ACCEPTED)["_flags"], "")

    def test_compiler_exit(self):
        for code, reason in ((1, "does not compile"), (124, "timeout: over 30 minutes")):
            with self.subTest(code=code):
                self.check("compiler output\n", 1, "rejected", reason, compiler_exit=code)


if __name__ == "__main__":
    unittest.main()
