---
name: "lean-module-compile-recovery"
description: "Recover a broken Lean module with minimal edits that keep every statement as strong as it was."
domain: "lean-proof-maintenance"
confidence: "high"
source: "earned"
---

## Context
Use this when a single Lean module has many local type-mismatch failures and the goal is to restore compilation safely.

## Patterns
- Keep namespace, declaration names and statements stable. Repair the proof, not the claim.
- If a statement is not derivable from the available assumptions, leave it and report which one and why. Do not replace it with `True`, a reflexive witness or a weaker codomain.
- Rebuild only the target module first (`lake build <Module>`) to confirm the fix is scoped.
- For OmegaGroupoid-derived cells, mirror source universes exactly (`Derivation₂`/`Derivation₃` live in `Type (u + 2)`), or wrappers/structures will fail with universe and missing-field cascades.
- Apply higher-cell constructors with explicit endpoints when required (e.g., `MetaStepHigh.diamond_filler (n := n) c₁ c₂`), not as unapplied constants.
- In HoTT modules using `Equivalences.Equiv`, prefer `≃ₚ` with `toFun`/`isEquiv.inv`/`sect`/`retr`; avoid unavailable core identifiers like `_root_.Equiv` and `Function.Bijective`.
- `theorem` declarations must be proposition-valued: when available evidence is `Path ...`, convert witnesses via `.toEq` at theorem boundaries.

## Examples
- `ComputationalPaths/Path/OmegaGroupoid/TruncationProof.lean`:
  - changed local `Type u` wrappers over `Derivation₂`/`Derivation₃` to `Type (u + 2)`;
  - instantiated `MetaStepHigh.diamond_filler` with explicit `n`, `c₁`, `c₂`;
  - validated with `& "$env:USERPROFILE\.elan\bin\lake.exe" build ComputationalPaths.Path.OmegaGroupoid.TruncationProof`.
- `ComputationalPaths/Path/HoTT/Descent.lean`:
  - replaced brittle equivalence notation/identifiers with `≃ₚ`-compatible usage;
  - converted theorem-facing path witnesses to proposition-level equalities via `.toEq`;
  - replaced unavailable circle loop reference with `Pushouts.Circle.loop`;
  - validated with `& "$env:USERPROFILE\.elan\bin\lake.exe" build ComputationalPaths.Path.HoTT.Descent`.

## Anti-Patterns
- Do not introduce axioms or `sorry` to silence failures.
- Do not weaken a statement to make a module compile.
- Do not change import-hub wiring or unrelated files during targeted module rescue.
