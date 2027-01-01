#!/usr/bin/env python3
"""Check the optional doc-gen4 project against the library's pinned dependencies."""

from __future__ import annotations

import argparse
import copy
import json
from pathlib import Path
import re
import subprocess
import tomllib

from check_library_coverage import IMPORT, strip_comments

ROOT = Path(__file__).resolve().parent.parent
DOCBUILD = ROOT / "docbuild"
GENERATOR_REV = "86f2462bb9e6c2033861adecd18314e8e7ecd485"  # v4.37.1
GENERATOR_TOOLCHAIN = "leanprover/lean4:v4.37.1"
GENERATOR_MANIFEST_VERSION = "1.3.0"
GENERATOR_DEPENDENCIES = {
    "leansqlite": ("https://github.com/leanprover/leansqlite", "fe21fb8a3baa933605fbf827719237b7ab8191dc"),
    "Cli": ("https://github.com/leanprover/lean4-cli", "34f029c3662d55f9d83b8231c636030769aaa555"),
    "UnicodeBasic": ("https://github.com/fgdorais/lean4-unicode-basic", "101d02cd841273aa3eb0103e9507813a7c99a0ab"),
    "BibtexQuery": ("https://github.com/dupuisf/BibtexQuery", "f58251eee72364516c2aaae837beefced1efd360"),
    "MD4Lean": ("https://github.com/acmepjz/md4lean", "1651a1ae9f51979811c934203503a2c383c79d3e"),
}
GIT_IDENTITY = ("type", "url", "rev", "inputRev", "subDir", "scope", "configFile", "manifestFile")


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def packages(manifest: dict) -> dict:
    entries = manifest["packages"]
    # The manifest serializes Lean Names, not arbitrary package-name strings.
    # A hyphenated component is escaped in the manifest but not in TOML or
    # the on-disk package directory.
    result = {"doc-gen4" if entry["name"] == "«doc-gen4»" else entry["name"]: entry
              for entry in entries}
    require(len(entries) == len(result), "duplicate package name")
    require(all(re.fullmatch(r"[a-zA-Z0-9_-]+", name) for name in result), "invalid package name")
    return result


def check_static(root: dict, nested: dict, config: dict, toolchain: str) -> dict:
    require(toolchain == GENERATOR_TOOLCHAIN, "doc-gen4 and library toolchains differ")
    require(root["version"] == nested["version"] == GENERATOR_MANIFEST_VERSION,
            "docs and root manifest versions must match the pinned generator")
    require(config["name"] == nested["name"] == "docbuild", "unexpected docs project")
    require(config["reservoir"] is False, "docs package must not be published through Reservoir")
    require(root["packagesDir"] == ".lake/packages", "unexpected library package directory")
    require(config["packagesDir"] == nested["packagesDir"] == "../.lake/packages", "docs must use the same package directory")

    requirements = {entry["name"]: entry for entry in config["require"]}
    require(len(config["require"]) == len(requirements) == 2, "unexpected docs dependency")
    require(requirements["computational_paths"] == {"name": "computational_paths", "path": ".."}, "library must be the parent checkout")
    require(requirements["doc-gen4"] == {
        "name": "doc-gen4",
        "git": "https://github.com/leanprover/doc-gen4.git",
        "rev": GENERATOR_REV,
    }, "doc-gen4 config is not the reviewed immutable revision")

    root_packages, docs_packages = packages(root), packages(nested)
    expected = set(root_packages) | set(GENERATOR_DEPENDENCIES) | {"doc-gen4", "computational_paths"}
    require(set(docs_packages) == expected, "docs manifest package inventory differs")
    parent = docs_packages["computational_paths"]
    require(parent["type"] == "path" and parent["dir"] == ".." and parent["inherited"] is False,
            "docs manifest does not point to the parent checkout")
    require(parent["configFile"] == "lakefile.lean" and parent["manifestFile"] == "lake-manifest.json",
            "unexpected parent Lake files")
    generator = docs_packages["doc-gen4"]
    require(generator["name"] == "«doc-gen4»" and generator["type"] == "git"
            and generator["rev"] == generator["inputRev"] == GENERATOR_REV
            and generator["url"] == requirements["doc-gen4"]["git"] and generator["inherited"] is False
            and generator["subDir"] is None and generator["scope"] == ""
            and generator["configFile"] == "lakefile.lean" and generator["manifestFile"] == "lake-manifest.json",
            "doc-gen4 manifest does not match its reviewed config")

    for name, entry in root_packages.items():
        candidate = docs_packages[name]
        require(candidate["inherited"] is True and all(candidate[key] == entry[key] for key in GIT_IDENTITY),
                f"docs manifest differs from the library: {name}")
    for name, (url, rev) in GENERATOR_DEPENDENCIES.items():
        entry = docs_packages[name]
        require(entry["type"] == "git" and entry["url"] == url and entry["rev"] == rev
                and entry["subDir"] is None and entry["inherited"] is True,
                f"docs manifest differs from the pinned generator: {name}")
    for name, entry in docs_packages.items():
        if entry["type"] == "git":
            require(re.fullmatch(r"[0-9a-f]{40}", entry["rev"]) is not None,
                    f"unpinned Git dependency: {name}")
    return docs_packages


def negative_controls(root: dict, nested: dict, config: dict, toolchain: str) -> None:
    controls = [
        ("manifest schema drift", lambda r, n, c: n.update(version="1.2.0")),
        ("Mathlib revision", lambda r, n, c: packages(n)["mathlib"].update(rev="0" * 40)),
        ("generator revision", lambda r, n, c: packages(n)["doc-gen4"].update(rev="0" * 40)),
        ("unescaped Lean package name", lambda r, n, c: packages(n)["doc-gen4"].update(name="doc-gen4")),
        ("generator dependency source", lambda r, n, c: packages(n)["MD4Lean"].update(url="https://example.invalid/MD4Lean")),
        ("shared Cli revision", lambda r, n, c: [packages(m)["Cli"].update(rev="0" * 40) for m in (r, n)]),
        ("missing dependency", lambda r, n, c: n["packages"].remove(packages(n)["mathlib"])),
        ("local parent substitution", lambda r, n, c: packages(n)["computational_paths"].update(dir="../other")),
        ("package directory substitution", lambda r, n, c: n.update(packagesDir=".lake/packages")),
    ]
    for label, mutate in controls:
        a, b, c = map(copy.deepcopy, (root, nested, config))
        mutate(a, b, c)
        try:
            check_static(a, b, c, toolchain)
        except (ValueError, KeyError):
            continue
        raise ValueError(f"negative control passed incorrectly: {label}")
    try:
        check_static(root, nested, config, "leanprover/lean4:other")
    except ValueError:
        pass
    else:
        raise ValueError("toolchain mismatch control passed incorrectly")
    print(f"All {len(controls) + 1} negative controls rejected.")


def check_materialized(entries: dict) -> None:
    for name, entry in entries.items():
        if entry["type"] != "git":
            continue
        path = ROOT / ".lake" / "packages" / name
        actual = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
        require(actual == entry["rev"], f"materialized revision differs: {name}")
    actual_toolchain = (ROOT / ".lake" / "packages" / "doc-gen4" / "lean-toolchain").read_text().strip()
    require(actual_toolchain == GENERATOR_TOOLCHAIN, "materialized generator toolchain differs")
    print("Every materialized Git dependency and the generator toolchain match the docs lock.")


def core_modules() -> set[Path]:
    pending = ["ComputationalPaths.Basic"]
    seen = set()
    paths = set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        path = ROOT / (name.replace(".", "/") + ".lean")
        if path.is_file():
            paths.add(path)
            pending.extend(IMPORT.findall(strip_comments(path.read_text(encoding="utf-8"))))
    return paths


def check_site(scope: str) -> None:
    site = DOCBUILD / ".lake" / "build" / "doc"
    if scope == "core":
        expected = core_modules()
    else:
        expected = {ROOT / "ComputationalPaths.lean", *ROOT.glob("ComputationalPaths/**/*.lean")}
    require(bool(expected), "no expected documentation modules")
    pages = [site / path.relative_to(ROOT).with_suffix(".html") for path in expected]
    missing = [page for page in [site / "index.html", *pages] if not page.is_file() or page.stat().st_size == 0]
    require(not missing, f"missing {len(missing)} generated pages: {missing[:5]}")
    basic = (site / "ComputationalPaths" / "Basic.html").read_text(encoding="utf-8")
    revision = subprocess.check_output(["git", "-C", str(ROOT), "rev-parse", "HEAD"], text=True).strip()
    require(f"/blob/{revision}/ComputationalPaths/Basic.lean" in basic, "Basic source links are not pinned to the checkout")
    require("libraryVersion" in basic, "Basic declarations missing")
    print(f"Verified the index, {len(pages)} local module pages and pinned Basic source links.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--materialized", action="store_true")
    parser.add_argument("--site", choices=("core", "library"))
    args = parser.parse_args()
    root = json.loads((ROOT / "lake-manifest.json").read_text())
    nested = json.loads((DOCBUILD / "lake-manifest.json").read_text())
    config = tomllib.loads((DOCBUILD / "lakefile.toml").read_text())
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    entries = check_static(root, nested, config, toolchain)
    print(f"Docs lock matches all {len(root['packages'])} library dependencies and pinned doc-gen4 {GENERATOR_TOOLCHAIN.rsplit(':', 1)[-1]}.")
    if args.self_test:
        negative_controls(root, nested, config, toolchain)
    if args.materialized:
        check_materialized(entries)
    if args.site:
        check_site(args.site)


if __name__ == "__main__":
    main()
