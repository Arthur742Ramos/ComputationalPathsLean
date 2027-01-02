#!/usr/bin/env python3
"""Partition every tracked library module into dependency-first CI batches.

The weights are scheduling estimates, not a proof or runtime bound. Source
size gets a small base cost; the slow dependent-path proof family is weighted
four times higher. The third weighted batch is further split at the
witness-universe and corner stages so that those two heavy proof branches
get independent runner checkpoints. All selected modules are compiled, and
the unrestricted default Lake build still runs after all batches succeed.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import subprocess
import sys

from check_library_coverage import IMPORT, strip_comments

ROOT = Path(__file__).resolve().parent.parent
WEIGHTED_BATCH_COUNT = 5
BATCH_COUNT = 7
WITNESS_START = "ComputationalPaths.Path.TypeTheory.DependentPath.WitnessUniverse"
CORNER_START = "ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Stages"
Graph = dict[str, list[str]]


def library_graph(root: Path) -> tuple[Graph, dict[str, int]]:
    tracked = subprocess.check_output(
        ["git", "-C", str(root), "ls-files", "-z", "--", "ComputationalPaths.lean", "ComputationalPaths"]
    ).decode().split("\0")
    tracked_lean = {Path(p) for p in tracked if p.endswith(".lean")}
    on_disk = {p.relative_to(root) for p in (root / "ComputationalPaths").rglob("*.lean")}
    on_disk.add(Path("ComputationalPaths.lean"))
    if tracked_lean != on_disk:
        raise ValueError("tracked and on-disk library module inventories differ")

    raw_imports: Graph = {}
    weights: dict[str, int] = {}
    for rel in sorted(tracked_lean):
        path = root / rel
        name = ".".join(rel.with_suffix("").parts)
        if not re.fullmatch(r"[A-Za-z0-9_.]+", name) or not path.is_file() or path.is_symlink():
            raise ValueError(f"invalid module source: {rel}")
        raw = path.read_text(encoding="utf-8")
        raw_imports[name] = IMPORT.findall(strip_comments(raw))
        weights[name] = (len(raw.encode("utf-8")) // 4096 + 1) * (
            4 if ".DependentPath." in name else 1
        )

    graph: Graph = {}
    for name, dependencies in raw_imports.items():
        missing = [dep for dep in dependencies if
                   (dep == "ComputationalPaths" or dep.startswith("ComputationalPaths."))
                   and dep not in raw_imports]
        if missing:
            raise ValueError(f"{name}: missing library imports: {missing}")
        graph[name] = sorted({dep for dep in dependencies if dep in raw_imports})
    return graph, weights


def validate_plan(graph: Graph, batches: list[list[str]], count: int) -> None:
    if len(batches) != count or any(not batch for batch in batches):
        raise ValueError("incorrect number of nonempty batches")
    ordered = [name for batch in batches for name in batch]
    if len(ordered) != len(set(ordered)):
        raise ValueError("duplicate module in build plan")
    if set(ordered) != set(graph):
        raise ValueError("build plan omits or adds modules")
    positions = {name: i for i, name in enumerate(ordered)}
    for name, dependencies in graph.items():
        for dep in dependencies:
            if dep not in positions or positions[dep] >= positions[name]:
                raise ValueError(f"dependency not scheduled before {name}: {dep}")


def plan_batches(graph: Graph, weights: dict[str, int], count: int) -> list[list[str]]:
    if count < 1 or set(weights) != set(graph) or any(w < 1 for w in weights.values()):
        raise ValueError("invalid batch weights")
    seen: set[str] = set()
    active: set[str] = set()
    ordered: list[str] = []

    def visit(name: str) -> None:
        if name in seen:
            return
        if name in active:
            raise ValueError(f"cyclic library imports at {name}")
        if name not in graph:
            raise ValueError(f"unknown library dependency: {name}")
        active.add(name)
        for dep in sorted(graph[name]):
            visit(dep)
        active.remove(name)
        seen.add(name)
        ordered.append(name)

    for name in sorted(graph):
        visit(name)

    total = sum(weights.values())
    batches: list[list[str]] = [[] for _ in range(count)]
    running = 0
    for name in ordered:
        index = min(count - 1, running * count // total)
        batches[index].append(name)
        running += weights[name]

    validate_plan(graph, batches, count)
    return batches


def plan_library_batches(graph: Graph, weights: dict[str, int]) -> list[list[str]]:
    weighted = plan_batches(graph, weights, WEIGHTED_BATCH_COUNT)
    # The third batch repeatedly stopped after WitnessFunction and EvalUnique
    # had compiled but before the two remaining proof branches finished.
    # Retain the same dependency order and all other weighted batches.
    heavy = weighted[2]
    if WITNESS_START not in heavy or CORNER_START not in heavy:
        raise ValueError("heavy proof anchors moved outside the third weighted batch; review scheduling")
    witness = heavy.index(WITNESS_START)
    corner = heavy.index(CORNER_START)
    if not 0 < witness < corner < len(heavy):
        raise ValueError("heavy proof anchors no longer give three nonempty ordered batches")
    batches = weighted[:2] + [heavy[:witness], heavy[witness:corner], heavy[corner:]] + weighted[3:]
    validate_plan(graph, batches, BATCH_COUNT)
    return batches


def self_test() -> None:
    graph = {"A": [], "B": ["A"], "C": ["B"], "D": []}
    plan = plan_batches(graph, dict.fromkeys(graph, 1), 2)
    validate_plan(graph, plan, 2)
    controls = [
        ([["A"], ["B", "C"]], "missing"),
        ([["A", "B"], ["C", "D", "E"]], "extra"),
        ([["A", "B"], ["C", "D", "A"]], "duplicate"),
        ([["B", "A"], ["C", "D"]], "bad dependency order"),
        ([["A", "B", "C", "D"], []], "empty"),
    ]
    for batches, label in controls:
        try:
            validate_plan(graph, batches, 2)
        except ValueError:
            continue
        raise AssertionError(f"invalid {label} plan accepted")
    try:
        plan_batches({"A": ["B"], "B": ["A"]}, {"A": 1, "B": 1}, 1)
    except ValueError:
        pass
    else:
        raise AssertionError("cycle accepted")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    selector = parser.add_mutually_exclusive_group(required=True)
    selector.add_argument("--check", action="store_true", help="check complete build plan")
    selector.add_argument("--stage", type=int, choices=range(1, BATCH_COUNT + 1))
    args = parser.parse_args()

    self_test()
    graph, weights = library_graph(ROOT)
    batches = plan_library_batches(graph, weights)
    print(f"Dependency plan: {len(graph)} exact library modules in "
          f"{[len(batch) for batch in batches]} dependency-first batches.", file=sys.stderr)
    if args.stage is not None:
        for name in batches[args.stage - 1]:
            print("+" + name)
    else:
        print("Full coverage, no duplicates, dependency order and negative controls passed.")


if __name__ == "__main__":
    main()
