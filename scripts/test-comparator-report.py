#!/usr/bin/env python3
"""Synthetic positive/negative controls for the report gate, not proof evidence."""
import copy
import importlib.util
import json
import unittest
import tempfile
from pathlib import Path

root = Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location("gate", root / "scripts/check-comparator-report.py")
gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)


class ReportTests(unittest.TestCase):
    def setUp(self):
        self.config = json.loads((root / "comparator.json").read_text())
        report = {step: {"judgement": "success"} for step in gate.STEPS}
        report["kernel_reports"] = {name: {"judgement": "success"} for name in gate.KERNELS}
        report["config"] = gate.effective_config(self.config)
        self.result = {"report": report, "version": "0.1.0", "sandboxed": True,
                       "judgement": "accepted"}

    def test_sandbox_override_rejected_without_execution(self):
        with tempfile.TemporaryDirectory() as directory:
            env = {"GITHUB_ACTIONS": "true", "RUNNER_ENVIRONMENT": "github-hosted",
                   "RUNNER_TEMP": directory, "COMPARATOR_BWRAP": "/tmp/not-the-pinned-binary"}
            with self.assertRaisesRegex(ValueError, "ambient"):
                gate.sandbox_path(env)

    def test_profile_syntax_rejected_without_execution(self):
        env = {"GITHUB_ACTIONS": "true", "RUNNER_ENVIRONMENT": "github-hosted",
               "RUNNER_TEMP": "/tmp/a{b}"}
        with self.assertRaisesRegex(ValueError, "unsupported"):
            gate.sandbox_path(env)

    def test_sandbox_path_symlink_rejected_without_execution(self):
        with tempfile.TemporaryDirectory() as directory:
            folder = Path(directory) / "cpaths-bwrap"
            folder.mkdir()
            (folder / "bwrap").symlink_to("/bin/true")
            env = {"GITHUB_ACTIONS": "true", "RUNNER_ENVIRONMENT": "github-hosted",
                   "RUNNER_TEMP": directory}
            with self.assertRaisesRegex(ValueError, "symlinked"):
                gate.sandbox_path(env)

    def test_accept(self):
        gate.verify(self.config, self.result)

    def test_fail_closed(self):
        cases = [
            (("sandboxed",), False),
            (("version",), "0.2.0"),
            (("judgement",), "failure"),
            (("report", "compare_statements", "judgement"), "skipped"),
            (("report", "check_axioms", "judgement"), "failure"),
            (("report", "kernel_reports", "nanoda", "judgement"), "skipped"),
            (("report", "kernel_reports", "Lean default", "judgement"), "failure"),
            (("report", "config", "theorem_names"), ["bad"]),
            (("report", "config", "permitted_axioms"), ["sorryAx"]),
        ]
        for path, value in cases:
            with self.subTest(path=path, value=value):
                altered = copy.deepcopy(self.result)
                leaf = altered
                for key in path[:-1]:
                    leaf = leaf[key]
                leaf[path[-1]] = value
                with self.assertRaises(ValueError):
                    gate.verify(self.config, altered)

    def test_missing_kernel(self):
        del self.result["report"]["kernel_reports"]["nanoda"]
        with self.assertRaises(ValueError):
            gate.verify(self.config, self.result)

    def test_legacy_nanoda_required(self):
        self.config["enable_nanoda"] = False
        with self.assertRaises(ValueError):
            gate.verify(self.config, self.result)

    def test_external_kernel_not_accepted(self):
        self.result["report"]["config"]["external_kernels"] = {"nanoda": ["fake"]}
        with self.assertRaises(ValueError):
            gate.verify(self.config, self.result)


if __name__ == "__main__":
    unittest.main()
