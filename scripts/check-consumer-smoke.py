#!/usr/bin/env python3
"""Build small downstream Lake consumers without duplicating the package cache."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from unittest.mock import patch

PUBLIC_REPO = "https://github.com/Arthur742Ramos/ComputationalPathsLean.git"
ROOT_FILES = ("lean-toolchain", "lakefile.lean", "lake-manifest.json")

CORE = """import ComputationalPaths.Basic

namespace ComputationalPaths
noncomputable section

example (m n : Nat) : Path (m + n) (n + m) :=
  Path.ofEq (Nat.add_comm m n)

end
end ComputationalPaths
"""

CALCULI = """import ComputationalPaths.Path.CompPath.CirclePresented
import ComputationalPaths.Path.TypeTheory.TypedPath.Faithful
import ComputationalPaths.Path.TypeTheory.DependentPath.Examples

namespace ComputationalPaths
noncomputable section

section
open Path.CompPath.CirclePresented.OneGenerator
example : encode (loopPow 3) = 3 := encode_loopPow 3
end

section
open TypedPath
example : ¬ PathEq (embed (Γ := []) (circlePow 1)) (embed (circlePow 0)) := by
  intro h
  have e : (1 : Nat) = 0 := circlePow_injective h
  exact (by decide : (1 : Nat) ≠ 0) e
end

section
open TypedPath DependentPath
example : Connected (.none circle) [] sheetTy (carried circleLoop true) (sheet false) :=
  transport_loop
example : ¬ Connected (.none circle) [] sheetTy (carried circleLoop true) (sheet true) :=
  not_transport_loop
end

end
end ComputationalPaths
"""

GEOMETRY = """import ComputationalPaths.Path.Topology.FiniteTorusWinding.Classification
import ComputationalPaths.Path.Topology.TopologicalRealProjective

namespace ComputationalPaths
noncomputable section

section
open Path.GeometricTopology.FiniteTorusWinding
attribute [local instance] _root_.Path.Homotopic.setoid
attribute [local instance] functorialLoopQuotGroup

example : ContinuousMulEquiv (LoopQuot 2) (Multiplicative (Fin 2 → Int)) :=
  loopQuotContinuousMulEquivIntVector 2
end

section
open Path.Topology.TopologicalRealProjective
example : sphereProject (axis (n := 2) 0) ≠ sphereProject (axis (n := 2) 1) :=
  rp2_distinct_axes
end

end
end ComputationalPaths
"""

UMBRELLA = """import ComputationalPaths

#check ComputationalPaths.Path.QuotientPathInduction.rweqAny
#check ComputationalPaths.Path.CompPath.CirclePresented.OneGenerator.piOneGroupEquivInt
#check ComputationalPaths.DependentPath.transport_loop
#check ComputationalPaths.Path.GeometricTopology.RoseFundamentalGroup.freeGroupEquiv
#check ComputationalPaths.Path.Topology.TopologicalRealProjective.rp2_distinct_axes
"""

MODULES = {
    "Core": CORE,
    "Calculi": CALCULI,
    "Geometry": GEOMETRY,
    "Umbrella": UMBRELLA,
}


def need(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def git(path: Path, *args: str) -> str:
    return subprocess.check_output(
        ["git", "-C", str(path), *args], text=True, env=build_environment()
    ).strip()


def root_hashes(root: Path) -> dict[str, str]:
    return {name: hashlib.sha256((root / name).read_bytes()).hexdigest() for name in ROOT_FILES}


def require_clean(path: Path) -> None:
    need(not git(path, "status", "--porcelain", "--untracked-files=no"),
         f"tracked files changed: {path}")


def pinned_packages(root: Path, manifest: dict) -> dict[str, Path]:
    need(manifest["name"] == "computational_paths", "unexpected library package")
    need(manifest["packagesDir"] == ".lake/packages", "unexpected library package directory")
    package_dir = root / ".lake/packages"
    need(not (root / ".lake").is_symlink() and not package_dir.is_symlink(),
         "refuse to use a project-wide symlinked package directory")
    paths = {}
    for entry in manifest["packages"]:
        name = entry["name"]
        need(re.fullmatch(r"[A-Za-z0-9_-]+", name) is not None, f"unsupported package name: {name}")
        need(name not in paths and name != "computational_paths", f"duplicate or recursive dependency: {name}")
        need(entry["type"] == "git" and re.fullmatch(r"[0-9a-f]{40}", entry["rev"]) is not None,
             f"unsupported or unpinned dependency: {name}")
        path = package_dir / name
        need(path.is_dir() and not path.is_symlink(),
             f"already-built, project-local package is missing: {name}")
        need(git(path, "rev-parse", "HEAD") == entry["rev"], f"wrong materialized dependency revision: {name}")
        require_clean(path)
        paths[name] = path
    return paths


def write_consumer(root: Path, consumer: Path, root_manifest: dict, mode: str, revision: str) -> None:
    # Keep all ordinary dependency checkouts in the original project. The
    # temporary project owns its symlinks, not the targets; its own cloned
    # computational_paths Git package (if requested) is cleaned up with it.
    package_dir = consumer / ".lake/packages"
    package_dir.mkdir(parents=True)
    for name, path in pinned_packages(root, root_manifest).items():
        (package_dir / name).symlink_to(path, target_is_directory=True)

    if mode == "local":
        relative = os.path.relpath(root, consumer)
        requirement = f'path = {json.dumps(relative)}'
        source = {"type": "path", "dir": relative}
    else:
        need(re.fullmatch(r"[0-9a-f]{40}", revision) is not None, "Git dependency requires an exact commit")
        requirement = f'git = "{PUBLIC_REPO}"\nrev = "{revision}"'
        source = {"type": "git", "url": PUBLIC_REPO, "rev": revision, "inputRev": revision, "subDir": None}

    roots = ", ".join(json.dumps(f"Smoke.{name}") for name in MODULES)
    (consumer / "lakefile.toml").write_text(
        f'''name = "consumer_smoke"
version = "0.1.0"
packagesDir = ".lake/packages"

[[require]]
name = "computational_paths"
{requirement}

[[lean_lib]]
name = "Smoke"
roots = [{roots}]
''', encoding="utf-8")
    parent_entry = {
        **source, "name": "computational_paths", "scope": "",
        "manifestFile": "lake-manifest.json", "configFile": "lakefile.lean",
        "inherited": False,
    }
    nested = {
        "version": root_manifest["version"], "name": "consumer_smoke", "lakeDir": ".lake",
        "fixedToolchain": False, "packagesDir": ".lake/packages",
        "packages": [parent_entry, *({**entry, "inherited": True} for entry in root_manifest["packages"])],
    }
    (consumer / "lake-manifest.json").write_text(json.dumps(nested, indent=2) + "\n", encoding="utf-8")
    (consumer / "lean-toolchain").write_bytes((root / "lean-toolchain").read_bytes())
    (consumer / "Smoke").mkdir()
    for name, source_text in MODULES.items():
        (consumer / "Smoke" / f"{name}.lean").write_text(source_text, encoding="utf-8")


# Lake's package URL map can replace a locked upstream URL at clone time.
# Remove it and inherited Git/Lean path overrides for both consumer modes.
# Lake itself sets its own legitimate module search paths during the build.
SOURCE_OVERRIDES = {
    "LAKE_PKG_URL_MAP", "LEAN_PATH", "LEAN_SRC_PATH", "LAKE_OVERRIDE_LEAN",
    "LEAN_SYSROOT", "ELAN_TOOLCHAIN",
    "GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_OBJECT_DIRECTORY",
    "GIT_ALTERNATE_OBJECT_DIRECTORIES", "GIT_INDEX_FILE", "GIT_NAMESPACE",
    "GIT_CEILING_DIRECTORIES", "GIT_DISCOVERY_ACROSS_FILESYSTEM",
    "GIT_REPLACE_REF_BASE", "GIT_SHALLOW_FILE",
}


def build_environment() -> dict[str, str]:
    env = {**os.environ, "GIT_TERMINAL_PROMPT": "0", "GIT_NO_REPLACE_OBJECTS": "1"}
    # Fetch the public Git URL anonymously. Do not inherit credential
    # helpers, GitHub tokens, askpass programs, or cached auth headers.
    for key in list(env):
        if key.startswith(("GIT_CONFIG_", "GH_TOKEN", "GITHUB_TOKEN", "GH_ENTERPRISE_TOKEN",
                           "GITHUB_APP_TOKEN")) or key in SOURCE_OVERRIDES | {
            "GIT_ASKPASS", "SSH_ASKPASS", "GIT_SSH_COMMAND", "SSH_AUTH_SOCK",
            "GIT_SSL_NO_VERIFY", "GIT_CONFIG",
        }:
            env.pop(key)
    env.update({
        "GIT_CONFIG_NOSYSTEM": "1",
        "GIT_CONFIG_GLOBAL": os.devnull,
        "GIT_CONFIG_SYSTEM": os.devnull,
        "GIT_CONFIG_COUNT": "4",
        "GIT_CONFIG_KEY_0": "credential.helper",
        "GIT_CONFIG_VALUE_0": "",
        "GIT_CONFIG_KEY_1": "http.extraHeader",
        "GIT_CONFIG_VALUE_1": "",
        "GIT_CONFIG_KEY_2": "http.https://github.com/.extraHeader",
        "GIT_CONFIG_VALUE_2": "",
        "GIT_CONFIG_KEY_3": "http.sslVerify",
        "GIT_CONFIG_VALUE_3": "true",
    })
    return env


def check_git_clone(clone: Path, revision: str, original: dict[str, str]) -> None:
    need(clone.is_dir() and not clone.is_symlink() and (clone / ".git").is_dir()
         and not (clone / ".git").is_symlink(), "Git dependency is not a real clone")
    need(git(clone, "config", "--local", "--get-all", "remote.origin.url") == PUBLIC_REPO,
         "Git consumer origin is not the public repository")
    need(git(clone, "rev-parse", "HEAD") == revision, "Git consumer resolved the wrong commit")
    need(root_hashes(clone) == original, "Git consumer resolved different toolchain or dependencies")
    require_clean(clone)


def test_environment_controls() -> None:
    injected = dict.fromkeys(SOURCE_OVERRIDES | {
        "GH_TOKEN", "GITHUB_TOKEN", "GH_ENTERPRISE_TOKEN", "GITHUB_APP_TOKEN",
        "GIT_ASKPASS", "SSH_ASKPASS", "GIT_SSL_NO_VERIFY", "GIT_CONFIG_PARAMETERS",
        "GIT_CONFIG_KEY_99", "GIT_CONFIG_VALUE_99",
    }, "untrusted-test-value")
    with patch.dict(os.environ, injected):
        clean = build_environment()
        need(not set(injected).intersection(clean), "consumer inherited a source or credential override")
        need(clean["GIT_CONFIG_GLOBAL"] == os.devnull
             and clean["GIT_CONFIG_SYSTEM"] == os.devnull
             and clean["GIT_CONFIG_COUNT"] == "4"
             and clean["GIT_CONFIG_VALUE_0"] == ""
             and clean["GIT_CONFIG_VALUE_1"] == ""
             and clean["GIT_CONFIG_VALUE_2"] == ""
             and clean["GIT_CONFIG_VALUE_3"] == "true"
             and clean["GIT_TERMINAL_PROMPT"] == "0", "consumer Git policy changed")
    print("PASS: source, toolchain and anonymous Git environment controls.", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path.cwd(), help="clean, already-built library checkout")
    parser.add_argument("--mode", choices=("local", "git"), default="local")
    args = parser.parse_args()
    test_environment_controls()
    root = args.root.resolve()
    manifest = json.loads((root / "lake-manifest.json").read_text())
    revision = git(root, "rev-parse", "HEAD")
    require_clean(root)
    original = root_hashes(root)
    paths = pinned_packages(root, manifest)
    print(f"Consumer mode={args.mode}; source={revision}; {len(paths)} existing exact dependency checkouts", flush=True)
    with tempfile.TemporaryDirectory(prefix="consumer-smoke-", dir=root / ".lake") as temp:
        consumer = Path(temp)
        write_consumer(root, consumer, manifest, args.mode, revision)
        try:
            # The local dependency uses the original already-built library artifacts;
            # the public Git dependency intentionally exercises only the core import.
            target = "Smoke" if args.mode == "local" else "+Smoke.Core"
            expected_toolchain = (consumer / "lean-toolchain").read_text().strip()
            need(expected_toolchain.startswith("leanprover/lean4:v"), "unexpected toolchain format")
            expected_version = expected_toolchain.removeprefix("leanprover/lean4:v")
            actual = subprocess.check_output(["lean", "--version"], cwd=consumer, text=True,
                                             env=build_environment()).strip()
            print(actual, flush=True)
            need(f"Lean (version {expected_version}," in actual, "consumer Lean is not the pinned toolchain")
            lock = (consumer / "lake-manifest.json").read_bytes()
            subprocess.run(["lake", "build", target], cwd=consumer, check=True,
                           env=build_environment())
            need((consumer / "lake-manifest.json").read_bytes() == lock,
                 "Lake rewrote the consumer lock")
            if args.mode == "git":
                clone = consumer / ".lake/packages/computational_paths"
                check_git_clone(clone, revision, original)
            nested = json.loads((consumer / "lake-manifest.json").read_text())
            nested_dependencies = {entry["name"]: entry for entry in nested["packages"] if entry["inherited"]}
            need(nested_dependencies == {entry["name"]: {**entry, "inherited": True} for entry in manifest["packages"]},
                 "Lake changed the consumer dependency lock")
        finally:
            require_clean(root)
            need(root_hashes(root) == original, "root configuration or lock changed")
            pinned_packages(root, manifest)
    print(f"PASS: downstream {args.mode} consumer at {revision}; source and all dependency revisions unchanged.")


if __name__ == "__main__":
    main()
