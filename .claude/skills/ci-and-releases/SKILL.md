---
name: ci-and-releases
description: Upgrade Lean and Mathlib, repair the library after an upgrade, change the CI workflows, or bump the ComputationalPaths library version.
---

# CI, upgrades and releases

## CI

The workflows in `.github/workflows/` are the source of truth:

- `lean_action_ci.yml` builds the whole library and runs the invariant and coverage checks.
- `palomar-readiness.yml` runs the audits and the Comparator replay.
- The `squad-*.yml` workflows belong to the squad tooling and check no Lean code.

The `lean-build` skill lists the same checks to run locally.

## Lean and Mathlib upgrade

1. Record what must not change. On the old version, print the type and axioms of
   the main theorems so you can compare them afterwards.
2. Move `lean-toolchain` and the Mathlib tag in `lakefile.lean` to the same
   version, then run `lake update mathlib` and `lake exe cache get`.
3. Build everything with `lake build`. Lake keeps going after a failure but skips
   modules that depend on a broken one, so repeat until it exits with 0.
   The number of failures in the first run is not the total.
4. Group the errors by cause before editing. One changed default can break
   hundreds of files the same way, and one consistent fix is easier to review.
5. Compare statements and axioms with step 1. If a theorem can't be repaired
   without weakening it, leave it and report it.
6. Update the version in `README.md` (badges and prerequisites). Search for the
   old version number elsewhere.
7. Run every check in the `lean-build` table. The commits pinned in
   `scripts/verify-comparator.sh` follow Palomar's official verifier, so change
   them only to match it.

## Library version

Keep `libraryVersion` in `ComputationalPaths/Basic.lean` and `version` in
`lakefile.lean` equal. `lake exe computational_paths` prints the first.
