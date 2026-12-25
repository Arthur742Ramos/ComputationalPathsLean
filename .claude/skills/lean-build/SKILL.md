---
name: lean-build
description: Build, check, audit and profile the ComputationalPaths Lean library. Use when building modules, fixing compile errors, adding a module, deciding which checks a change needs, or finding out why a build is slow.
---

# Build, check, profile

## Building

```bash
lake exe cache get            # prebuilt Mathlib; run once per checkout, before the first build
lake build ComputationalPaths.Path.CompPath.CircleStep   # one module and its imports
lake build                    # default targets: the whole library, Challenge, Solution
```

Build the modules you touched while working, then run a full `lake build` before
opening a PR. A change to a core module such as `Path/Basic` or `Path/Rewrite`
can break a module far away.

To rebuild from scratch, run `lake clean computational_paths`. Without the
package name, `lake clean` also deletes the Mathlib build.

## Adding a module

`lake build` only reaches modules imported from the `roots` in `lakefile.lean`.
Import a new file from its area's hub (for example `ComputationalPaths/Path/Algebra.lean`),
or it is never compiled. `scripts/check_library_coverage.py` fails on a file no
root reaches.

## Which checks to run

| Change | Check |
|---|---|
| Any Lean file | `lake build`, `python3 scripts/check_invariants.py`, `python3 scripts/check_docstrings.py`, `git diff --check` |
| New, moved or deleted module | `python3 scripts/check_library_coverage.py` |
| `Path/OmegaGroupoid/` | `lake env lean scripts/FullOmegaAudit.lean` and `lake env lean scripts/AssocHigherAudit.lean`, after building the modules they import |
| `Challenge.lean`, `Solution.lean`, `comparator.json` or the Palomar modules | `scripts/check-palomar-associativity.sh` |
| Certified torus preimages | `scripts/check-torus-preimage.sh` (needs `rg` and the packages in `scripts/requirements-torus-preimage.txt`) |

`scripts/verify-comparator.sh` replays the Palomar proofs in an independent
checker. It needs Go and Cargo, so CI usually runs it.

The eight `sorry`s in `Challenge.lean` are deliberate: the file states the
theorems that `Solution.lean` proves, and the Palomar script checks the count.

To see which axioms a result uses, `#print axioms name`. Expect only `propext`,
`Quot.sound` and `Classical.choice`.

## Compile errors

Repair the proof and keep the statement. Do not replace a conclusion with
`True`, a reflexive path or a weaker claim to get a module compiling. If the
statement can't be proved as it stands, leave it and report why.

- Most path operations are noncomputable, so definitions that use them need
  `noncomputable`.
- `RwEq p q` lives in `Type`, not `Prop`. State it with `noncomputable def`, or
  wrap it as `Nonempty (RwEq p q)` in a `theorem`.
- Give structures and inductives explicit universes. Inferred ones can change
  between Lean versions.

## Slow builds

`lake build` prints a time for each module it compiles. To see where one goes:

```bash
lake env lean -Dprofiler=true ComputationalPaths/Path/CompPath/PushoutPaths.lean
```

Look first for `@[simp]` on a lemma whose conclusion is a bare `x = y` between
variables. `simp` tries it on every equation of that type. Next, look for
`import Mathlib` where a few specific modules would do.
