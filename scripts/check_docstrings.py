#!/usr/bin/env python3
"""Check that every public definition in the library has a docstring.

This covers `def`, `abbrev`, `structure`, `inductive` and `class`. Theorems and
instances are left out, because their statement says what they are, and so are
private and local declarations. The rule is the one that Mathlib's linter
`docBlame` applies.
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


def main() -> int:
    missing = [
        f"{path.relative_to(ROOT)}:{line}: {name}"
        for path in sorted([*LIBRARY.rglob("*.lean"), LIBRARY.with_suffix(".lean")])
        for line, name in undocumented(path.read_text(encoding="utf-8"))
    ]
    if missing:
        print(f"{len(missing)} public definition(s) without a docstring:")
        for entry in missing:
            print(f"  {entry}")
        return 1
    print("Every public definition has a docstring.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
