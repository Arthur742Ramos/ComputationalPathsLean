/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Unit laws for computational paths

Composition with a reflexive path does not change a path, on either side or in the middle of a
composite.  The laws are given as `RwEq`; for raw paths they are equalities, and they determine
the unit.

## Main results

- `trans_refl_left`, `trans_refl_right`, `triangle_identity`: the unit laws up to `RwEq`
- `trans_middle_eq_iff`: a loop in the middle of a composite can be left out exactly if it is
  the reflexive path
- `unit_of_left_unit`: a loop that is a left unit for one path is a unit for all
- `stepChain_rfl_not_unit`: a loop of one step is not a unit
-/

namespace ComputationalPaths.Coherence

open ComputationalPaths
open ComputationalPaths.Path

universe u

variable {A : Type u}
variable {a b c : A}

/-- The reflexive path is a left unit up to `RwEq`. -/
noncomputable def trans_refl_left (p : Path a b) :
    RwEq (Path.trans (Path.refl a) p) p :=
  rweq_cmpA_refl_left p

/-- The reflexive path is a right unit up to `RwEq`. -/
noncomputable def trans_refl_right (p : Path a b) :
    RwEq (Path.trans p (Path.refl b)) p :=
  rweq_cmpA_refl_right p

/-- The two ways to bracket `p · refl · q` agree up to `RwEq`. -/
noncomputable def triangle_identity (p : Path a b) (q : Path b c) :
    RwEq (Path.trans (Path.trans p (Path.refl b)) q)
      (Path.trans p (Path.trans (Path.refl b) q)) :=
  rweq_tt p (Path.refl b) q

/-- The reflexive path in the middle of a composite can be removed. -/
noncomputable def triangle_identity_unit (p : Path a b) (q : Path b c) :
    RwEq (Path.trans (Path.trans p (Path.refl b)) q) (Path.trans p q) := by
  exact RwEq.trans (triangle_identity p q)
    (rweq_trans_congr_right p (trans_refl_left q))

/-! ## Uniqueness of the unit

For raw paths the unit laws are equalities, and they determine the unit. -/

/-- Inserting a loop `e` between `p` and `q` changes the raw path unless `e` is
the reflexive path. -/
theorem trans_middle_eq_iff (p : Path a b) (e : Path b b) (q : Path b c) :
    Path.trans (Path.trans p e) q = Path.trans p q ↔ e = Path.refl b := by
  constructor
  · intro h
    exact (Path.trans_eq_left_iff p e).mp (Path.trans_right_cancel _ _ q h)
  · rintro rfl
    rw [Path.trans_refl_right]

/-- A loop that is a left unit for one path is a left and right unit for all. -/
theorem unit_of_left_unit (e : Path a a) (p : Path a b)
    (h : Path.trans e p = p) :
    (∀ {x : A} (q : Path a x), Path.trans e q = q) ∧
      (∀ {x : A} (q : Path x a), Path.trans q e = q) := by
  obtain rfl := (Path.trans_eq_right_iff e p).mp h
  exact ⟨fun q => Path.trans_refl_left q, fun q => Path.trans_refl_right q⟩

/-- The path that records one reflexive step is not a unit. -/
theorem stepChain_rfl_not_unit (p : Path a b) :
    Path.trans (Path.stepChain (rfl : a = a)) p ≠ p := by
  rw [Ne, Path.trans_eq_right_iff]
  exact fun h => Path.refl_ne_ofEq a h.symm

end ComputationalPaths.Coherence
