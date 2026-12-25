/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Inverse laws for computational paths

A path composed with its inverse is related to the reflexive path by `RwEq`, on either side.  As
an equality of raw paths this holds only if the path records no steps.

## Main results

- `symm_weak_inverse_left`, `symm_weak_inverse_right`: the two cancellations up to `RwEq`
- `zig_eq_iff`, `zag_eq_iff`: they are equalities of raw paths exactly if the trace is empty
- `ofEq_trans_symm_ne`: a path of one step does not cancel as a raw path
-/

namespace ComputationalPaths.Coherence

open ComputationalPaths
open ComputationalPaths.Path

universe u

variable {A : Type u}
variable {a b c : A}

/-- The inverse of a path is a left inverse up to `RwEq`. -/
noncomputable def symm_weak_inverse_left (p : Path a b) :
    RwEq (Path.trans (Path.symm p) p) (Path.refl b) :=
  rweq_cmpA_inv_left p

/-- The inverse of a path is a right inverse up to `RwEq`. -/
noncomputable def symm_weak_inverse_right (p : Path a b) :
    RwEq (Path.trans p (Path.symm p)) (Path.refl a) :=
  rweq_cmpA_inv_right p

/-- A path and its inverse cancel in front of another path. -/
noncomputable def zig_identity (p : Path a b) (q : Path a c) :
    RwEq (Path.trans (Path.trans p (Path.symm p)) q) q :=
  rweq_trans
    (rweq_trans_congr_left q (symm_weak_inverse_right p))
    (rweq_cmpA_refl_left q)

/-- The inverse of a path and the path cancel after another path. -/
noncomputable def zag_identity {d : A} (p : Path a b) (q : Path d b) :
    RwEq (Path.trans q (Path.trans (Path.symm p) p)) q :=
  rweq_trans
    (rweq_trans_congr_right q (symm_weak_inverse_left p))
    (rweq_cmpA_refl_right q)

/-- Coherence: both cancellation routes agree at the `toEq` level (UIP). -/
theorem inverse_associativity_coherence_toEq (p : Path a b) :
    rweq_toEq (rweq_trans
      (rweq_tt p (Path.symm p) p)
      (rweq_trans
        (rweq_trans_congr_right p (symm_weak_inverse_left p))
        (rweq_cmpA_refl_right p))) =
    rweq_toEq (rweq_trans
      (rweq_trans_congr_left p (symm_weak_inverse_right p))
      (rweq_cmpA_refl_left p)) := by
  rfl

/-! ## The same laws for raw paths

Each cancellation above changes the trace, unless the cancelled path has no
steps. -/

/-- The zig cancellation is an equality of raw paths exactly when `p` has no
steps, whatever `q` is. -/
theorem zig_eq_iff (p : Path a b) (q : Path a c) :
    Path.trans (Path.trans p (Path.symm p)) q = q ↔ p.steps = [] := by
  rw [Path.trans_eq_right_iff, Path.trans_symm_eq_refl_iff]

/-- The zag cancellation is an equality of raw paths exactly when `p` has no
steps, whatever `q` is. -/
theorem zag_eq_iff {d : A} (p : Path a b) (q : Path d b) :
    Path.trans q (Path.trans (Path.symm p) p) = q ↔ p.steps = [] := by
  rw [Path.trans_eq_left_iff, Path.symm_trans_eq_refl_iff]

/-- A path that records an equality does not cancel strictly against its inverse. -/
theorem ofEq_trans_symm_ne (h : a = b) :
    Path.trans (Path.ofEq h) (Path.symm (Path.ofEq h)) ≠ Path.refl a := by
  rw [Ne, Path.trans_symm_eq_refl_iff]
  exact List.cons_ne_nil _ _

end ComputationalPaths.Coherence
