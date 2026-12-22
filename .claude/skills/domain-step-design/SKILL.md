---
name: domain-step-design
description: Design domain-specific Step types and rewrite certificates in ComputationalPaths modules without confusing them with core Path.Step rewrite rules.
---

# Domain Step Design

Use this skill when adding or reviewing domain-specific rewrite systems such as
`TQFTStep`, `KnotStep`, `SurfaceStep`, or topology/algebra operation steps.

## Core Distinction

There are two common notions of step:

- `ComputationalPaths.Step A`: base equality steps used by `Path`.
- `ComputationalPaths.Path.Step p q`: rewrite steps between computational paths.

When names may collide, qualify the base-level step as
`ComputationalPaths.Step` or `_root_.ComputationalPaths.Step`.

## Domain Step Pattern

Use a domain-specific inductive type when the file models named mathematical
operations:

```lean
inductive WordStep : List Int → List Int → Type
  | cancel (u v : List Int) (x : Int) : WordStep (u ++ [x, -x] ++ v) (u ++ v)
```

Then prove what each move preserves, as a path between computed values:

```lean
noncomputable def WordStep.sum_preserved {u v : List Int} :
    WordStep u v → Path u.sum v.sum
  | .cancel u v x => Path.ofEq (by simp; omega)
```

## Guidelines

- Use domain steps to name mathematical moves, not to hide missing proofs.
- Include at least one concrete value-level `Path`, not only `Path X.carrier X.carrier`.
- If a file also imports `ComputationalPaths.Path.Rewrite.Step`, avoid unqualified
  `Step` in ambiguous contexts.
- Keep certificates small and composable; downstream modules can combine them
  with `Path.trans` and `RwEq.trans`.

## Review Checklist

- Does the domain step encode a real operation from the module narrative?
- Does the certificate carry concrete data (`Nat`, `Int`, lists, words, counts)?
- Would the certificate fail for wrong data? An `RwEq` between two paths never
  does (see the `rweq-proofs` skill).
- Does the module still build independently with `lake build <module>`?
