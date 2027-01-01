#!/usr/bin/env python3
"""Generate the human-readable index from the checked MainResults registry.

The registry is intentionally restricted to its existing line-oriented
`main_result Name uses [axiom, ...]` format. Lean checks name resolution and
the exact axiom sets; this generator neither infers types nor proves anything.
The Markdown file records those spellings and links to the actual registry
lines. Curated scope controls link to uniquely located declarations in their
source files, not to speculative API-documentation anchors.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass, field
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
REGISTRY = Path("ComputationalPaths/MainResults.lean")
OUTPUT = Path("docs/MAIN_RESULTS.md")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ENTRY = re.compile(r"main_result\s+([^\s\[\],`]+)\s+uses\s+\[([^\]]*)\]\s*$")


@dataclass(frozen=True)
class Result:
    name: str
    axioms: tuple[str, ...]
    first_line: int
    last_line: int


@dataclass
class Claim:
    text: str
    results: list[Result] = field(default_factory=list)


@dataclass
class Section:
    title: str
    scope: str
    claims: list[Claim] = field(default_factory=list)


def parse_registry(text: str) -> list[Section]:
    """Parse the registry, rejecting unrecognized content rather than dropping rows."""
    lines = text.splitlines()
    start = next((i for i, line in enumerate(lines) if line.startswith("/-! ## ")), None)
    if start is None:
        raise ValueError("no registry sections")
    if any(line.startswith("main_result ") for line in lines[:start]):
        raise ValueError("main_result outside a scope section")

    sections: list[Section] = []
    names: set[str] = set()
    titles: set[str] = set()
    i = start
    finished = False
    while i < len(lines):
        line = lines[i]
        if not line.strip():
            i += 1
            continue
        if line == "end ComputationalPaths.MainResults":
            if any(rest.strip() for rest in lines[i + 1:]):
                raise ValueError(f"line {i + 1}: content after registry end")
            finished = True
            break
        if line.startswith("/-! ## "):
            title = line.removeprefix("/-! ## ").strip()
            scope_lines: list[str] = []
            if title.endswith("-/"):
                title = title.removesuffix("-/").rstrip()
                i += 1
            else:
                i += 1
                while i < len(lines) and "-/" not in lines[i]:
                    scope_lines.append(lines[i])
                    i += 1
                if i == len(lines) or not lines[i].rstrip().endswith("-/"):
                    raise ValueError(f"unterminated scope section: {title}")
                scope_lines.append(lines[i].rstrip().removesuffix("-/").rstrip())
                i += 1
            if not title or title in titles:
                raise ValueError(f"empty or repeated section title: {title!r}")
            titles.add(title)
            sections.append(Section(title, "\n".join(scope_lines).strip()))
            continue
        if line.startswith("--"):
            if not sections:
                raise ValueError(f"line {i + 1}: claim before any scope")
            claim_lines = []
            while i < len(lines) and lines[i].startswith("--"):
                claim_lines.append(lines[i][2:].strip())
                i += 1
            claim = " ".join(claim_lines).strip()
            if not claim:
                raise ValueError(f"line {i}: empty claim")
            sections[-1].claims.append(Claim(claim))
            continue
        if line.startswith("main_result "):
            first = i + 1
            entry = line
            while "]" not in entry:
                i += 1
                if i >= len(lines) or not lines[i].startswith((" ", "\t")):
                    raise ValueError(f"line {first}: incomplete main_result")
                entry += "\n" + lines[i]
            if not sections or not sections[-1].claims:
                raise ValueError(f"line {first}: unscoped or uncommented main_result")
            match = ENTRY.fullmatch(entry)
            if not match:
                raise ValueError(f"line {first}: malformed main_result")
            name, axiom_text = match.groups()
            axioms = tuple(a.strip() for a in axiom_text.split(",")) if axiom_text.strip() else ()
            if any(a not in AXIOMS for a in axioms) or len(set(axioms)) != len(axioms):
                raise ValueError(f"line {first}: invalid/repeated axiom in {axioms}")
            if name in names:
                raise ValueError(f"line {first}: duplicate main_result {name}")
            names.add(name)
            sections[-1].claims[-1].results.append(Result(name, axioms, first, i + 1))
            i += 1
            continue
        raise ValueError(f"line {i + 1}: unrecognized registry content: {line!r}")

    if not finished:
        raise ValueError("missing registry end")
    if any(not s.claims or any(not c.results for c in s.claims) for s in sections):
        raise ValueError("section/claim without results")
    return sections


def registry_ref(result: Result) -> str:
    span = f"L{result.first_line}"
    if result.last_line != result.first_line:
        span += f"-L{result.last_line}"
    return f"[`{result.name}`](../{REGISTRY.as_posix()}#{span})"


def source_ref(root: Path, path: str, name: str) -> str:
    """Link a curated related declaration only if its exact source line is unique."""
    pattern = re.compile(
        r"^\s*(?:(?:protected|private|noncomputable)\s+)*"
        r"(?:def|theorem|lemma|abbrev)\s+" + re.escape(name) + r"(?=\s|[:({\[])"
    )
    hits = [
        i for i, line in enumerate((root / path).read_text(encoding="utf-8").splitlines(), 1)
        if pattern.match(line)
    ]
    if len(hits) != 1:
        raise ValueError(f"expected one declaration of {name} in {path}, found {len(hits)}")
    return f"[`{name}`](../{path}#L{hits[0]})"


def heading_anchor(title: str) -> str:
    """GitHub's Markdown heading slug for the registry's plain ASCII headings."""
    if not re.fullmatch(r"[A-Za-z0-9 -]+", title):
        raise ValueError(f"unsupported index heading: {title!r}")
    return title.lower().replace(" ", "-")


def render_index(root: Path, sections: list[Section]) -> str:
    entries = [r for s in sections for c in s.claims for r in c.results]
    names = {r.name: r for r in entries}

    def reg(name: str) -> str:
        if name not in names:
            raise ValueError(f"scope control is not in the registry: {name}")
        return registry_ref(names[name])

    def src(path: str, name: str) -> str:
        return source_ref(root, path, name)

    raw = src("ComputationalPaths/Path/Homotopy/HigherHomotopy.lean",
              "rawPathPiN_no_equiv_of_nontrivial")
    parity = src("ComputationalPaths/Path/CompPath/ProjectivePlaneStep.lean",
                 "rp2StepParity_not_descend")
    omega = "ComputationalPaths/Path/OmegaGroupoid/NativeWeakOmegaGroupoid.lean"
    higher = src(omega, "higher_cells_determined_by_boundary")
    distinct = src(omega, "raw_rewrites_still_distinct")
    antipode = src("ComputationalPaths/Path/Topology/TopologicalRealProjective.lean",
                   "antipode_ne")

    out = [
        "<!-- Generated by scripts/generate_main_results.py; do not edit by hand. -->",
        "",
        "# Main results index",
        "",
        f"**{len(entries)} registered declarations in {len(sections)} scopes.**",
        "",
        "This index is generated from the single [MainResults registry](../ComputationalPaths/MainResults.lean).",
        "The Lean build resolves each declaration and checks its **exact transitive axiom set**.",
        "The claim text and scope come from the registry comments; they are navigation aids, not",
        "substitutes for the elaborated theorem statements. Declaration links point to the registration",
        "lines (names are spelled as in the registry); in Lean, go to the definition from that line.",
        "An empty axiom set is shown as **none**.",
        "",
        "## Choose the mathematical scope first",
        "",
        "- **Raw computational paths:** "
        + reg("Path.QuotientPathInduction.rweqAny")
        + " collapses parallel paths under unrestricted rewrite equality; "
        + raw + " rules out equivalence of a raw group with a non-subsingleton type.",
        "- **Typed paths:** "
        + reg("TypedPath.pair_triangle_independent")
        + " checks independence of a typed coherence rule; "
        + reg("TypedPath.presentedEquivTyped")
        + " classifies closed typed paths in the separate typed calculus.",
        "- **Presented groups:** "
        + reg("Path.CompPath.rpnPiOneEquivZ2")
        + " computes the presented group, while "
        + parity
        + " rules out transferring the restricted RP² parity invariant through unrestricted rewrite equality.",
        "- **Geometric paths:** "
        + reg("Path.CompPath.CircleTopologicalRealization.presentedCircleTopologicalPiOneGroupEquiv")
        + " supplies a specific comparison with the topological circle; it is not a blanket equivalence between these models.",
        "- **Topological projective spaces:** "
        + reg("Path.Topology.TopologicalRealProjective.sphereProject_eq_iff_point")
        + " and " + antipode + " identify exactly the two distinct unit representatives of a projective point. "
        + reg("Path.Topology.TopologicalRealProjective.sphereProject_descends_iff")
        + " states the continuous quotient property, without computing a fundamental group.",
        "- **Native weak omega-groupoid:** "
        + reg("Path.OmegaFoundations.NativeWeakOmega.fullWeakOmegaGroupoid")
        + " is a structural operadic result. "
        + higher + " and " + distinct
        + " distinguish the boundary-determined higher extension from still-distinct raw two-cells."
        + " See the [semantic scope audit](FULL_OMEGA_COMPLETION_AUDIT.md).",
        "",
        "The related control links above point directly to specific source declarations when they are",
        "not registered headline results; no additional exact axiom sets are asserted for them.",
        "",
        "## Contents",
        "",
    ]
    for section in sections:
        count = sum(len(c.results) for c in section.claims)
        out.append(f"- [{section.title}](#{heading_anchor(section.title)}) ({count})")

    for section in sections:
        out.extend(["", f"## {section.title}", ""])
        if section.scope:
            out.extend([section.scope, ""])
        for claim in section.claims:
            out.append(claim.text)
            out.append("")
            for r in claim.results:
                axioms = ", ".join(f"`{a}`" for a in r.axioms) or "**none**"
                out.append(f"- {registry_ref(r)} — {axioms}")
            out.append("")

    out.extend([
        "## Regenerate and check",
        "",
        "After editing the registry, regenerate the index and check it for drift:",
        "",
        "```sh",
        "python3 scripts/generate_main_results.py",
        "python3 scripts/generate_main_results.py --check",
        "lake build ComputationalPaths.MainResults",
        "```",
        "",
        "The Python check verifies navigation and deterministic output, not the Lean proofs or",
        "their axiom sets. The pinned Lean build is the authority for those.",
    ])
    return "\n".join(out).rstrip() + "\n"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if the committed index would change")
    args = parser.parse_args()
    try:
        generated = render_index(ROOT, parse_registry((ROOT / REGISTRY).read_text(encoding="utf-8")))
        output = ROOT / OUTPUT
        if args.check:
            if not output.exists() or output.read_text(encoding="utf-8") != generated:
                print(f"{OUTPUT} is out of date; run python3 scripts/generate_main_results.py", file=sys.stderr)
                return 1
            print(f"{OUTPUT} matches the registry")
        else:
            output.write_text(generated, encoding="utf-8")
            print(f"Generated {OUTPUT}")
    except (OSError, ValueError) as err:
        print(f"Cannot generate main-results index: {err}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
