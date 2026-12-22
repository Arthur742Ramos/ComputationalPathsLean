---
name: rweq-proofs
description: Prove RwEq (rewrite equivalence) goals between computational paths, with the core lemmas, calc blocks and path tactics. Use when writing or repairing an RwEq proof, or judging what an RwEq result shows.
---

# RwEq proofs

`Step p q` is one rewrite, `Rw p q` is many, and `RwEq p q` also allows
symmetry. `RwEq` is in `Type`, so state results with `noncomputable def`.

## What an `RwEq` shows

`QuotientPathInduction.rweqAny p q` in `Path/Rewrite/TraceCollapse.lean` proves
`RwEq p q` for any two paths with the same endpoints. An `RwEq` between raw
paths is therefore never evidence that something holds. A specific derivation
can still be worth showing, but put the mathematical claim in the endpoints or
in a separate theorem. `ERRATA.md` gives the consequences for `π₁`.

## Lemmas

From `ComputationalPaths.Path.Rewrite.RwEq`. The path arguments are explicit.

| Lemma | Result |
|---|---|
| `rweq_refl p`, `rweq_symm h`, `rweq_trans h₁ h₂` | equivalence |
| `rweq_of_step s` | from one `Step` |
| `rweq_cmpA_refl_left p` | `trans (refl a) p ≈ p` |
| `rweq_cmpA_refl_right p` | `trans p (refl b) ≈ p` |
| `rweq_cmpA_inv_left p` | `trans (symm p) p ≈ refl b` |
| `rweq_cmpA_inv_right p` | `trans p (symm p) ≈ refl a` |
| `rweq_ss p` | `symm (symm p) ≈ p` |
| `rweq_tt p q r` | `trans (trans p q) r ≈ trans p (trans q r)` |
| `rweq_symm_congr h` | `symm p ≈ symm p'` |
| `rweq_trans_congr_left q h` | `trans p q ≈ trans p' q` (rewrites the left factor) |
| `rweq_trans_congr_right p h` | `trans p q ≈ trans p q'` (rewrites the right factor) |
| `rweq_trans_congr h₁ h₂` | `trans p q ≈ trans p' q'` |

## Writing the proof

Import `ComputationalPaths.Path.Rewrite.PathTactic` for `calc` and the tactics:

```lean
noncomputable def drop_middle_refl (p : Path a b) (q : Path b c) :
    RwEq (trans (trans p (refl b)) q) (trans p q) := by
  calc trans (trans p (refl b)) q
    _ ≈ trans p (trans (refl b) q) := rweq_tt p (refl b) q
    _ ≈ trans p q := rweq_trans_congr_right p (rweq_cmpA_refl_left q)
```

## Tactics

These work: `path_rfl` (definitional equality, which includes a left unit),
`path_cancel_left`, `path_cancel_right`, `path_inv_inv`, `path_inv_distr`,
`path_congr_left h`, `path_congr_right h` and `path_congr h₁, h₂` (with the comma).

`path_simp`, `path_auto` and `path_normalize` do less than their docstrings say.
`simp` can't rewrite with `RwEq` lemmas, because they aren't propositions.
`path_simp` closes only what `path_rfl` does, `path_auto` can also use a matching
hypothesis, and `path_normalize` fails even on a single associativity step. For
right units and associativity, use the lemmas above.
