#!/usr/bin/env python3
"""Check that every public definition in the library has a docstring.

This covers `def`, `abbrev`, `structure`, `inductive` and `class`. Theorems and
instances are left out, because their statement says what they are, and so are
private and local declarations. The rule is the one that Mathlib's linter
`docBlame` applies.

It also reports a docstring that no declaration follows, which Lean rejects.
"""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIBRARY = ROOT / "ComputationalPaths"

# Stands for a docstring once the comments are removed.
DOCSTRING = "\x01"
DECLARATION = re.compile(
    rf"^[ \t]*(?P<docstring>{DOCSTRING}?)\s*"
    r"(?P<prefix>(?:@\[[^\]]*\]\s*|set_option\s+\S+\s+\S+\s+in\s+"
    r"|(?:private|protected|public|noncomputable|unsafe|partial|nonrec|local|scoped)\s+)*)"
    r"(?P<kind>def|abbrev|structure|inductive|class(?!\s+inductive)|class\s+inductive)\s+"
    r"(?P<name>[^\s:({\[]+)",
    re.M,
)

# A docstring followed by another one, by a command that takes none, or by nothing.
STRAY = re.compile(
    rf"{DOCSTRING}(?=\s*(?:{DOCSTRING}|\Z"
    r"|(?:end|namespace|section|open|variable|universe|omit|include)(?![\w'.])))"
)


def mark_docstrings(source: str) -> str:
    """Remove the comments, keep the line breaks, and leave a mark for each docstring."""
    kept = []
    depth = position = 0
    while position < len(source):
        pair = source[position : position + 2]
        if pair == "/-":
            if not depth and source.startswith("/--", position):
                kept.append(DOCSTRING)
            depth += 1
            position += 2
        elif depth and pair == "-/":
            depth -= 1
            position += 2
        elif not depth and pair == "--":
            end = source.find("\n", position)
            position = len(source) if end == -1 else end
        else:
            if source[position] == "\n" or not depth:
                kept.append(source[position])
            position += 1
    return "".join(kept)


def undocumented(source: str) -> list[tuple[int, str]]:
    """The line and name of each public definition without a docstring."""
    code = mark_docstrings(source)
    return [
        (code.count("\n", 0, match.start("kind")) + 1, match["name"])
        for match in DECLARATION.finditer(code)
        if not match["docstring"] and not re.search(r"\b(?:private|local)\b", match["prefix"])
    ]


def stray(source: str) -> list[int]:
    """The line on which each docstring without a declaration ends."""
    code = mark_docstrings(source)
    return [code.count("\n", 0, match.end()) + 1 for match in STRAY.finditer(code)]


def main() -> int:
    missing, unattached = [], []
    for path in sorted([*LIBRARY.rglob("*.lean"), LIBRARY.with_suffix(".lean")]):
        source, name = path.read_text(encoding="utf-8"), path.relative_to(ROOT)
        missing += [f"{name}:{line}: {definition}" for line, definition in undocumented(source)]
        unattached += [f"{name}:{line}" for line in stray(source)]
    for title, entries in (
        ("public definition(s) without a docstring", missing),
        ("docstring(s) that no declaration follows", unattached),
    ):
        if entries:
            print(f"{len(entries)} {title}:")
            for entry in entries:
                print(f"  {entry}")
    if missing or unattached:
        return 1
    print("Every public definition has a docstring.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
