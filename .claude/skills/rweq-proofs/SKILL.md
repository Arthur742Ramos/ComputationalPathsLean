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

| Tactic | Use |
|---|---|
| `path_simp` | Normalize both sides: associativity, units, inverses, `symm` and `congrArg` pushed inwards. Leaves the simplified goal if it can't close it |
| `path_normalize` | The same without cancelling `p` against `symm p` |
| `path_auto` | Close the goal or fail: `path_simp` plus beta and eta rules, congruence, and hypotheses in either direction |
| `path_simp_all`, `path_auto!` | Also rewrite with hypotheses `h : RwEq p q`, from `p` to `q` |
| `path_beta`, `path_eta` | Only the beta or eta rules |
| `path_congr_left h`, `path_congr_right h`, `path_congr h₁, h₂` | One congruence step (note the comma) |
| `path_assoc`, `path_unit_left`, `path_unit_right`, `path_cancel_left`, `path_cancel_right` | One rewrite at the root of the left side |

The example above is closed by `path_simp`. Write the `calc` out when the
derivation is the point.

The tactics use only the listed rules and never `rweqAny`, so they fail on
unrelated parallel paths. Some `congrArg` rules need the domain and codomain in
the same universe. `simp` can't prove `RwEq` goals, because `RwEq` is not a
proposition.
