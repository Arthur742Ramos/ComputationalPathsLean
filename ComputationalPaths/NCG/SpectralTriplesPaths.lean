/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Hom
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Spectral triples

An even spectral triple is an algebra that acts on a space with an operator `D` and a
grading `γ` such that `γ² = 1`, `γ` commutes with the algebra and anticommutes with `D`.
The commutators `[D, a]` play the part of the differentials `da`. Norms and spectra aren't
part of the data.

The example is a space of two points, on which `D` exchanges the two coordinates.

## Key Results

- `commutatorMulPath`: the commutator with `D` is a derivation
- `gradingCommutatorPath`: the commutators are odd
- `RealStructure.squarePath`: the charge conjugation commutes with `D²`
- `twoPoints`: the example, and `twoPoints_commutator`: its differentials are differences
- `twoPoints_commutator_eq_zero_iff`: only constants have the differential zero
- `identity_not_dirac`: the identity is no operator `D` unless `2 v = 0` for all `v`

## References

- Connes, "Noncommutative Geometry", Chapter 6
-/

namespace ComputationalPaths
namespace NCG
namespace SpectralTriplesPaths

open Path

universe u v

/-- An even spectral triple, without its analytic part. -/
structure SpectralTriplePathData (H : Type u) (A : Type v) [AddCommGroup H] [Ring A]
    [Module A H] where
  /-- The operator `D`. -/
  dirac : H →+ H
  /-- The grading. -/
  grading : H →+ H
  gradingSquarePath : ∀ v, Path (grading (grading v)) v
  gradingSmulPath : ∀ (a : A) v, Path (grading (a • v)) (a • grading v)
  gradingDiracPath : ∀ v, Path (grading (dirac v)) (-dirac (grading v))

namespace SpectralTriplePathData

variable {H : Type u} {A : Type v} [AddCommGroup H] [Ring A] [Module A H]
  (S : SpectralTriplePathData H A)

/-- The commutator `[D, a]`. -/
def commutator (a : A) (v : H) : H := S.dirac (a • v) - a • S.dirac v

/-- The commutator with a product: `[D, a b] = [D, a] b + a [D, b]`. -/
noncomputable def commutatorMulPath (a b : A) (v : H) :
    Path (S.commutator (a * b) v) (S.commutator a (b • v) + a • S.commutator b v) :=
  Path.stepChain (by
    unfold commutator
    rw [smul_sub, mul_smul, mul_smul]
    abel)

/-- The commutator with 1 is zero. -/
noncomputable def commutatorOnePath (v : H) : Path (S.commutator 1 v) 0 :=
  Path.stepChain (by rw [commutator, one_smul, one_smul, sub_self])

/-- The commutators anticommute with the grading. -/
noncomputable def gradingCommutatorPath (a : A) (v : H) :
    Path (S.grading (S.commutator a v)) (-S.commutator a (S.grading v)) :=
  Path.stepChain (by
    unfold commutator
    rw [map_sub, (S.gradingDiracPath _).toEq, (S.gradingSmulPath _ _).toEq,
      (S.gradingSmulPath _ _).toEq, (S.gradingDiracPath _).toEq, smul_neg]
    abel)

/-- If `D` is the identity, twice every vector is zero. -/
theorem identity_not_dirac (h : ∀ v, S.dirac v = v) (v : H) : v + v = 0 := by
  have h1 := (S.gradingDiracPath (S.grading v)).toEq
  rw [h, h, (S.gradingSquarePath v).toEq] at h1
  exact eq_neg_iff_add_eq_zero.1 h1

/-- A charge conjugation with the signs `e₁`, `e₂` and `e₃`, which depend on the dimension modulo
8. -/
structure RealStructure (e₁ e₂ e₃ : Intˣ) where
  chargeConj : H →+ H
  chargeConjSquarePath : ∀ v, Path (chargeConj (chargeConj v)) ((e₁ : Int) • v)
  chargeConjDiracPath : ∀ v, Path (chargeConj (S.dirac v)) ((e₂ : Int) • S.dirac (chargeConj v))
  realityPath : ∀ v, Path (chargeConj (S.grading v)) ((e₃ : Int) • S.grading (chargeConj v))

private theorem units_mul_self (e : Intˣ) : e * e = 1 := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> rfl

/-- The charge conjugation commutes with the square of `D`, for all signs. -/
noncomputable def RealStructure.squarePath {S : SpectralTriplePathData H A} {e₁ e₂ e₃ : Intˣ}
    (J : S.RealStructure e₁ e₂ e₃) (v : H) :
    Path (J.chargeConj (S.dirac (S.dirac v))) (S.dirac (S.dirac (J.chargeConj v))) :=
  Path.stepChain (by
    rw [(J.chargeConjDiracPath _).toEq, (J.chargeConjDiracPath _).toEq, map_zsmul, smul_smul,
      ← Units.val_mul, units_mul_self, Units.val_one, one_smul])

end SpectralTriplePathData

/-! ## Two points -/

/-- Functions on two points act on pairs of numbers, and `D` exchanges the pair. -/
noncomputable def twoPoints : SpectralTriplePathData (Int × Int) (Int × Int) where
  dirac := AddMonoidHom.mk' Prod.swap fun _ _ => rfl
  grading := AddMonoidHom.mk' (fun v => (v.1, -v.2)) fun v w =>
    Prod.ext rfl (neg_add v.2 w.2)
  gradingSquarePath := fun v => Path.stepChain (Prod.ext rfl (neg_neg v.2))
  gradingSmulPath := fun a v => Path.stepChain (Prod.ext rfl (mul_neg a.2 v.2).symm)
  gradingDiracPath := fun v => Path.stepChain (Prod.ext (neg_neg v.2).symm rfl)

/-- The differential of a function on two points consists of the differences of its values. -/
theorem twoPoints_commutator (a v : Int × Int) :
    twoPoints.commutator a v = ((a.2 - a.1) * v.2, (a.1 - a.2) * v.1) := by
  refine Prod.ext ?_ ?_
  · show a.2 * v.2 - a.1 * v.2 = _
    ring
  · show a.1 * v.1 - a.2 * v.1 = _
    ring

/-- The differential of a function is zero exactly if the function is constant. -/
theorem twoPoints_commutator_eq_zero_iff (a : Int × Int) :
    (∀ v, twoPoints.commutator a v = 0) ↔ a.1 = a.2 := by
  simp only [twoPoints_commutator]
  constructor
  · intro h
    have h1 := _root_.congrArg Prod.fst (h (1, 1))
    have h2 : (a.2 - a.1) * 1 = 0 := h1
    omega
  · intro h v
    rw [h, sub_self, zero_mul, zero_mul]
    rfl

end SpectralTriplesPaths
end NCG
end ComputationalPaths
