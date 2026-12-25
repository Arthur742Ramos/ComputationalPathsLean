/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Bicategory

/-!
# Derived Coherence Lemmas

This module derives higher coherence statements for computational paths from the
primitive rewrite system, including pentagon, triangle, and unit variants.
-/

namespace ComputationalPaths
namespace Path
namespace CoherenceDerived

universe u

variable {A : Type u}
variable {a b c d e f' : A}

/-! ## Pentagon and triangle -/

/-- Triangle identity: `(p · refl) · q` reduces to `p · q`. -/
noncomputable def rweq_triangle_full (p : Path a b) (q : Path b c) :
    RwEq (trans (trans p (refl b)) q) (trans p q) :=
  TwoCell.triangle (A := A) (a := a) (b := b) (c := c) p q

/-- Pentagon coherence for four composable paths. -/
noncomputable def rweq_pentagon_full (p : Path a b) (q : Path b c)
    (r : Path c d) (s : Path d e) :
    RwEq (trans (trans (trans p q) r) s)
      (trans p (trans q (trans r s))) :=
  TwoCell.pentagon (A := A) (a := a) (b := b) (c := c) (d := d) (e := e)
    p q r s

/-- Alternative pentagon proof (proof-irrelevance equivalent to the full one). -/
noncomputable def rweq_pentagon_alt (p : Path a b) (q : Path b c)
    (r : Path c d) (s : Path d e) :
    RwEq (trans (trans (trans p q) r) s)
      (trans p (trans q (trans r s))) :=
  rweq_pentagon_full p q r s

/-! ## Unit coherence -/

/-- Left unit inside a two-step concatenation. -/
noncomputable def rweq_left_unit_coherence (p : Path a b) (q : Path b c) :
    RwEq (trans (trans (refl a) p) q) (trans p q) :=
  rweq_trans_congr_left q (rweq_cmpA_refl_left (p := p))

/-- Right unit inside a two-step concatenation. -/
noncomputable def rweq_right_unit_coherence (p : Path a b) (q : Path b c) :
    RwEq (trans (trans p (refl b)) q) (trans p q) :=
  rweq_triangle_full p q

/-- Inner unit: `p · (refl · q)` reduces to `p · q`. -/
noncomputable def rweq_inner_unit_coherence (p : Path a b) (q : Path b c) :
    RwEq (trans p (trans (refl b) q)) (trans p q) :=
  rweq_trans_congr_right p (rweq_cmpA_refl_left (p := q))

/-! ## Higher associativity -/

/-- Five-fold associativity for path concatenation. -/
noncomputable def rweq_trans_five_assoc (p : Path a b) (q : Path b c)
    (r : Path c d) (s : Path d e) (t : Path e f') :
    RwEq (trans (trans (trans (trans p q) r) s) t)
      (trans p (trans q (trans r (trans s t)))) := by
  have h1 :
      RwEq (trans (trans (trans (trans p q) r) s) t)
        (trans (trans (trans p q) r) (trans s t)) :=
    rweq_tt (trans (trans p q) r) s t
  have h2 :
      RwEq (trans (trans (trans p q) r) (trans s t))
        (trans (trans p q) (trans r (trans s t))) :=
    rweq_tt (trans p q) r (trans s t)
  have h3 :
      RwEq (trans (trans p q) (trans r (trans s t)))
        (trans p (trans q (trans r (trans s t)))) :=
    rweq_tt p q (trans r (trans s t))
  exact RwEq.trans h1 (RwEq.trans h2 h3)

/-! ## Symmetry and associativity -/

/-- Symmetry distributes over a triple concatenation. -/
noncomputable def rweq_symm_trans_assoc (p : Path a b) (q : Path b c) (r : Path c d) :
    RwEq (symm (trans (trans p q) r))
      (trans (symm r) (trans (symm q) (symm p))) := by
  have h1 :
      RwEq (symm (trans (trans p q) r))
        (trans (symm r) (symm (trans p q))) :=
    rweq_symm_trans_congr (p := trans p q) (q := r)
  have h2 :
      RwEq (symm (trans p q))
        (trans (symm q) (symm p)) :=
    rweq_symm_trans_congr (p := p) (q := q)
  have h3 :
      RwEq (trans (symm r) (symm (trans p q)))
        (trans (symm r) (trans (symm q) (symm p))) :=
    rweq_trans_congr_right (symm r) h2
  exact RwEq.trans h1 h3

/-! ## What holds for raw paths

An `RwEq` exists between any two parallel paths, so the results above say
nothing about which law is the right one.  Equality of raw paths compares
traces: there the associativity and reversal laws still hold, reversal without
exchanging the factors fails, and so does cancellation. -/

/-- Fivefold associativity is an equality of raw paths. -/
theorem trans_five_assoc (p : Path a b) (q : Path b c)
    (r : Path c d) (s : Path d e) (t : Path e f') :
    trans (trans (trans (trans p q) r) s) t =
      trans p (trans q (trans r (trans s t))) := by
  simp only [trans_assoc]

/-- Reversing a triple composite reverses the order of the factors. -/
theorem symm_trans_three (p : Path a b) (q : Path b c) (r : Path c d) :
    symm (trans (trans p q) r) = trans (symm r) (trans (symm q) (symm p)) := by
  simp only [symm_trans]

/-- For loops, `symm` keeps the order of the factors exactly when they commute. -/
theorem symm_trans_same_order_iff (p q : Path a a) :
    symm (trans p q) = trans (symm p) (symm q) ↔ trans p q = trans q p := by
  rw [← symm_trans q p]
  exact ⟨fun h => symm_injective _ _ h, fun h => _root_.congrArg symm h⟩

/-- Two loops at `true` whose traces record different steps do not commute, so
`symm` cannot keep the order of the factors in general. -/
theorem symm_trans_same_order_fails :
    ∃ p q : Path true true, symm (trans p q) ≠ trans (symm p) (symm q) := by
  refine ⟨Path.mk [ComputationalPaths.Step.mk true true rfl] rfl,
    Path.mk [ComputationalPaths.Step.mk false false rfl] rfl, fun h => ?_⟩
  have h' := (symm_trans_same_order_iff _ _).mp h
  simp [ext_steps, trans] at h'

/-- Cancelling `q` against its inverse is strict only when `q` has no steps. -/
theorem trans_cancel_right_iff (p : Path a b) (q : Path b c) :
    trans (trans p q) (symm q) = p ↔ q.steps = [] := by
  rw [trans_assoc, trans_eq_left_iff, trans_symm_eq_refl_iff]

end CoherenceDerived
end Path
end ComputationalPaths
