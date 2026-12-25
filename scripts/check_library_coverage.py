#!/usr/bin/env python3
"""Check that `lake build ComputationalPaths` builds every library module.

The library lists its roots explicitly, so a module that no root imports is
silently left out of the build. This script follows the imports from the roots
in `lakefile.lean` and fails if a file under `ComputationalPaths/` is missed,
or if the library is not a default target.

It also checks the opening of each module: the copyright header, then the
imports, then a `/-! # Title ... -/` description.
"""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIBRARY = "ComputationalPaths"
IMPORT = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)", re.M)


OPENING = re.compile(
    r"/-\nCopyright \(c\) .*?\nReleased under .*?\nAuthors: .*?\n-/\n"
    r"(?:(?:public\s+)?(?:meta\s+)?import [^\n]*\n)*\n/-!\n# \S"
)


def module_path(module: str) -> Path:
    return ROOT / (module.replace(".", "/") + ".lean")


def strip_comments(source: str) -> str:
    """Remove Lean line comments and (possibly nested) block comments."""
    kept = []
    depth = position = 0
    while position < len(source):
        pair = source[position : position + 2]
        if pair == "/-":
            depth += 1
            position += 2
        elif depth and pair == "-/":
            depth -= 1
            position += 2
        elif not depth and pair == "--":
            end = source.find("\n", position)
            position = len(source) if end == -1 else end
        else:
            if not depth:
                kept.append(source[position])
            position += 1
    return "".join(kept)


def main() -> int:
    lakefile = (ROOT / "lakefile.lean").read_text(encoding="utf-8")
    library = re.search(
        rf"(@\[default_target\]\s*)?lean_lib {LIBRARY} where\s+roots := #\[(.*?)\]",
        lakefile,
        re.S,
    )
    if library is None:
        print(f"lakefile.lean has no `lean_lib {LIBRARY}` with explicit roots")
        return 1
    failed = False
    if library[1] is None:
        print(f"`{LIBRARY}` is not marked @[default_target] in lakefile.lean")
        failed = True

    pending = re.findall(r"`([\w.]+)", library[2])
    reached = set()
    while pending:
        module = pending.pop()
        if module in reached or not module_path(module).is_file():
            continue
        reached.add(module)
        source = module_path(module).read_text(encoding="utf-8")
        pending += IMPORT.findall(strip_comments(source))

    modules = {
        ".".join(path.relative_to(ROOT).with_suffix("").parts)
        for path in (ROOT / LIBRARY).rglob("*.lean")
    } | {LIBRARY}
    missed = sorted(modules - reached)
    if missed:
        failed = True
        print(f"{len(missed)} module(s) not reachable from the roots of `{LIBRARY}`:")
        for module in missed:
            print(f"  {module}")
    unopened = sorted(
        module
        for module in modules
        if not OPENING.match(module_path(module).read_text(encoding="utf-8"))
    )
    if unopened:
        failed = True
        print(f"{len(unopened)} module(s) without a copyright header and a `/-! # Title` description:")
        for module in unopened:
            print(f"  {module}")
    if failed:
        return 1
    print(f"All {len(modules)} modules are built by the default target `{LIBRARY}`.")
    print("Each opens with the copyright header and a module description.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
