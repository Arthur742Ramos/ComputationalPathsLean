#!/usr/bin/env python3
"""Validate Lake 4.37.1's sandboxed Comparator report against the original config."""
import json
import sys
from pathlib import Path

STEPS = (
    "resolve_dependencies", "build_challenge", "export_challenge",
    "build_solution", "export_solution", "compare_statements", "check_axioms",
)
KERNELS = frozenset(("Lean default", "Lean paranoid", "lean4lean", "nanoda", "con-leche", "con-ron"))


def effective_config(config):
    # Legacy registry config explicitly requires NanoDa. Lake --paranoid
    # already invokes its bundled NanoDa, and rejects a duplicate external one.
    if set(config) != {
        "challenge_module", "solution_module", "theorem_names",
        "definition_names", "permitted_axioms", "enable_nanoda",
    } or config["enable_nanoda"] is not True:
        raise ValueError("unexpected Comparator config or missing NanoDa requirement")
    if config["challenge_module"] != "Challenge" or config["solution_module"] != "Solution":
        raise ValueError("unexpected challenge or solution module")
    names = config["theorem_names"]
    if len(names) != 8 or len(set(names)) != 8 or not all(isinstance(n, str) and n for n in names):
        raise ValueError("expected eight unique theorem names")
    if config["definition_names"] != [] or config["permitted_axioms"] != [
        "propext", "Quot.sound", "Classical.choice",
    ]:
        raise ValueError("unexpected declaration/axiom scope")
    return {key: value for key, value in config.items() if key != "enable_nanoda"}


def verify(config, result):
    expected = effective_config(config)
    if result["version"] != "0.1.0" or result["judgement"] != "accepted" or result["sandboxed"] is not True:
        raise ValueError("Comparator did not accept in the expected sandbox/report format")
    report = result["report"]
    actual = report["config"]
    if actual.get("enable_nanoda") not in (None, False) or actual.get("external_kernels") not in (None, {}):
        raise ValueError("unexpected external kernel configuration")
    if {k: v for k, v in actual.items() if k not in ("enable_nanoda", "external_kernels")} != expected:
        raise ValueError("Comparator report does not describe the original declaration/axiom scope")
    for step in STEPS:
        if report[step]["judgement"] != "success":
            raise ValueError(f"Comparator step did not succeed: {step}")
    kernels = report["kernel_reports"]
    if set(kernels) != KERNELS:
        raise ValueError(f"unexpected kernel set: {sorted(kernels)}")
    for kernel in sorted(KERNELS):
        if kernels[kernel]["judgement"] != "success":
            raise ValueError(f"kernel did not succeed: {kernel}")
    print(f"Accepted sandboxed Comparator replay: {len(expected['theorem_names'])} theorems; "
          f"{', '.join(sorted(KERNELS))} all succeeded")


def main():
    try:
        mode, config_path, output_path = sys.argv[1:]
        config = json.loads(Path(config_path).read_text(encoding="utf-8"))
        if mode == "prepare":
            Path(output_path).write_text(json.dumps(effective_config(config)), encoding="utf-8")
        elif mode == "verify":
            verify(config, json.loads(Path(output_path).read_text(encoding="utf-8")))
        else:
            raise ValueError("mode must be prepare or verify")
    except (OSError, ValueError, KeyError, TypeError) as exc:
        sys.exit(f"Comparator report gate failed: {exc}")


if __name__ == "__main__":
    main()
