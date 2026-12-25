#!/usr/bin/env python3
"""Check that the documentation names only things that exist.

For the README, the other guides in the root folder and `docs/`, this checks

  * relative links: the target exists;
  * file names in backticks: a tracked file has that path, or a path ending in it;
  * folder names in backticks, with a slash at the end: a tracked file is in such a folder;
  * Lean names in backticks: the last component occurs in the code.

Text in backticks counts as a Lean name if it contains a dot or an underscore, or
mixes lower and upper case. `docs/archive/` is historical and is not checked.
"""
from __future__ import annotations

import fnmatch
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

DOCUMENTS = ["README.md", "AGENTS.md", "CONTRIBUTING.md", "ERRATA.md", "docs/*.md"]

# Placeholders, names that a document says are absent, and Lean attributes.
EXCEPTIONS = {"FooCertificate", "Pushout.pi1_equiv_amalg", "implemented_by"}

LINK = re.compile(r"\]\(([^)\s]+)\)")
FENCE = re.compile(r"^(```|~~~).*?^\1", re.M | re.S)
CODE = re.compile(r"`([^`\n]+)`")
FILE = re.compile(r"[\w.*/-]+\.(?:lean|md|py|sh|yml|yaml|tex|toml|json|cff|bib)")
FOLDER = re.compile(r"\.?\w[\w./-]*/")
NAME = re.compile(r"[^\W\d][\w'.₀-₉¹²³]*", re.U)
WORD = re.compile(r"[^\W\d][\w'₀-₉¹²³]*", re.U)


def tracked_files() -> list[str]:
    output = subprocess.run(
        ["git", "ls-files", "--cached", "--others", "--exclude-standard"],
        cwd=ROOT, check=True, capture_output=True, text=True,
    ).stdout
    return [name for name in output.splitlines() if (ROOT / name).is_file()]


def looks_like_lean_name(text: str) -> bool:
    return bool(NAME.fullmatch(text)) and (
        "." in text or "_" in text or re.search(r"[a-z][A-Z]", text) is not None
    )


def main() -> int:
    files = tracked_files()
    words: set[str] = set()
    for name in files:
        if name.endswith((".lean", ".py", ".sh", ".yml", ".json", ".yaml")):
            words.update(WORD.findall((ROOT / name).read_text(encoding="utf-8")))

    problems = []
    for name in sorted(f for d in DOCUMENTS for f in ROOT.glob(d)):
        name = name.relative_to(ROOT).as_posix()
        text = (ROOT / name).read_text(encoding="utf-8")
        text = FENCE.sub(lambda block: "\n" * block[0].count("\n"), text)
        for number, line in enumerate(text.splitlines(), 1):
            for target in LINK.findall(line):
                path = target.split("#")[0]
                if path and ":" not in path and not ((ROOT / name).parent / path).exists():
                    problems.append(f"{name}:{number}: broken link {target}")
            for code in CODE.findall(line):
                if FILE.fullmatch(code):
                    if not any(
                        fnmatch.fnmatch(f, code) or fnmatch.fnmatch(f, "*/" + code)
                        for f in files
                    ):
                        problems.append(f"{name}:{number}: no file {code}")
                elif FOLDER.fullmatch(code):
                    if not any("/" + code in "/" + f for f in files):
                        problems.append(f"{name}:{number}: no folder {code}")
                elif (
                    looks_like_lean_name(code)
                    and code not in EXCEPTIONS
                    and code.split(".")[-1] not in words
                ):
                    problems.append(f"{name}:{number}: no declaration {code}")
    for problem in problems:
        print(problem)
    if problems:
        return 1
    print("Every file, folder and Lean name in the documentation exists.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
