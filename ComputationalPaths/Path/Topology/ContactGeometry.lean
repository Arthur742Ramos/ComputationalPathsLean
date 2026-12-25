/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.RepresentationTheory.NilpotentSolvable

/-!
# Contact forms on Lie algebras

A left-invariant contact form on a Lie group is given by linear data on its Lie
algebra: a functional `α` whose derivative `dα(v, w) = -α [v, w]` is
non-degenerate on `ker α`. This file has only this linear algebra, with integer
coefficients; no manifolds or groups are constructed.

## Key results

- `ContactForm`: an additive `α` with the contact condition, over `LieBracketData`
- `ContactForm.dAlpha_skew`: `dα` is skew-symmetric
- `contactSpace` (the Heisenberg algebra) and `sphereForm` (the cross product)
  are contact forms
- `affine_not_contact`: on the affine algebra the first coordinate is not contact;
  `affineContact`: the sum of the other two coordinates is, so the form matters
  and not only the algebra
- `ReebVector.unique`: a contact form has at most one Reeb vector, with the Reeb
  vectors of the three examples
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace ContactGeometry

open ComputationalPaths.Path.LieAlgebra

universe u

variable {A : Type u} {L : LieBracketData A}

/-! ## Contact forms -/

/-- The derivative of a left-invariant 1-form: `dα(v, w) = -α [v, w]`. -/
def dAlpha (L : LieBracketData A) (alpha : A → Int) (v w : A) : Int :=
  -alpha (L.bracket v w)

/-- `dα` is non-degenerate on `ker α`: every nonzero vector of the kernel pairs
nontrivially with some vector of the kernel. -/
def IsContact (L : LieBracketData A) (alpha : A → Int) : Prop :=
  ∀ v, v ≠ L.zero → alpha v = 0 → ∃ w, alpha w = 0 ∧ dAlpha L alpha v w ≠ 0

/-- A contact form on a Lie algebra. -/
structure ContactForm (L : LieBracketData A) where
  alpha : A → Int
  alphaAdd : ∀ x y, Path (alpha (L.add x y)) (alpha x + alpha y)
  contactCondition : IsContact L alpha
  /-- The form is not zero; without this the zero algebra would qualify. -/
  nonzero : ∃ v, alpha v ≠ 0

namespace ContactForm

variable (c : ContactForm L)

theorem alpha_zero : c.alpha L.zero = 0 := by
  have h := (c.alphaAdd L.zero L.zero).toEq
  rw [(L.addZeroLeft L.zero).toEq] at h
  omega

theorem alpha_neg (x : A) : c.alpha (L.neg x) = -c.alpha x := by
  have h := (c.alphaAdd x (L.neg x)).toEq
  rw [(L.negInv x).toEq, c.alpha_zero] at h
  omega

theorem dAlpha_skew (v w : A) : dAlpha L c.alpha v w = -dAlpha L c.alpha w v := by
  unfold dAlpha
  rw [(L.antisymPath v w).toEq, c.alpha_neg]

end ContactForm

/-! ## Reeb vectors -/

/-- A Reeb vector of a contact form: `α(R) = 1` and `dα(R, ·) = 0`. -/
structure ReebVector (c : ContactForm L) where
  vec : A
  normalized : Path (c.alpha vec) 1
  annihilates : ∀ v, dAlpha L c.alpha vec v = 0

/-- Two Reeb vectors of a contact form are equal: their difference lies in `ker α`
and pairs to zero with everything. -/
theorem ReebVector.unique {c : ContactForm L} (R S : ReebVector c) : R.vec = S.vec := by
  have hd : L.add R.vec (L.neg S.vec) = L.zero := by
    apply Classical.byContradiction
    intro hne
    have hker : c.alpha (L.add R.vec (L.neg S.vec)) = 0 := by
      rw [(c.alphaAdd _ _).toEq, c.alpha_neg, R.normalized.toEq, S.normalized.toEq]
      decide
    obtain ⟨w, _, hw⟩ := c.contactCondition _ hne hker
    apply hw
    have hneg : c.alpha (L.bracket (L.neg S.vec) w) + c.alpha (L.bracket S.vec w) = 0 := by
      rw [← (c.alphaAdd _ _).toEq, ← (L.bracketAddLeft _ _ _).toEq,
        (L.addComm _ _).toEq, (L.negInv _).toEq, (L.bracketZeroLeft _).toEq, c.alpha_zero]
    have hR := R.annihilates w
    have hS := S.annihilates w
    unfold dAlpha at hR hS ⊢
    rw [(L.bracketAddLeft _ _ _).toEq, (c.alphaAdd _ _).toEq]
    omega
  calc R.vec = L.add R.vec L.zero := (L.addZeroRight _).toEq.symm
    _ = L.add R.vec (L.add (L.neg S.vec) S.vec) := by
        rw [(L.addComm (L.neg S.vec) S.vec).toEq, (L.negInv _).toEq]
    _ = L.add (L.add R.vec (L.neg S.vec)) S.vec := (L.addAssoc _ _ _).toEq.symm
    _ = S.vec := by rw [hd, (L.addZeroLeft _).toEq]

/-- Uniqueness of the Reeb vector as a path. -/
noncomputable def ReebVector.uniquePath {c : ContactForm L} (R S : ReebVector c) :
    Path R.vec S.vec :=
  Path.stepChain (R.unique S)

/-! ## Examples -/

private theorem sq_add_sq_ne_zero {x y : Int} (h : ¬(x = 0 ∧ y = 0)) : x * x + y * y ≠ 0 := by
  intro e
  have hx := mul_self_nonneg x
  have hy := mul_self_nonneg y
  exact h ⟨mul_self_eq_zero.mp (by omega), mul_self_eq_zero.mp (by omega)⟩

/-- The third coordinate on the Heisenberg algebra. -/
noncomputable def contactSpace : ContactForm heisenberg where
  alpha v := v.2.2
  nonzero := ⟨(0, 0, 1), one_ne_zero⟩
  alphaAdd _ _ := Path.refl _
  contactCondition := by
    rintro ⟨x, y, z⟩ hv (hz : z = 0)
    have hxy : ¬(x = 0 ∧ y = 0) := fun ⟨hx, hy⟩ => hv (by subst hx hy hz; rfl)
    refine ⟨(-y, x, 0), rfl, fun h => sq_add_sq_ne_zero hxy ?_⟩
    have h' : -(x * x - y * -y) = 0 := h
    rw [Int.mul_neg] at h'
    omega

/-- The first coordinate on the algebra of the cross product, the contact form of
the 3-sphere. -/
noncomputable def sphereForm : ContactForm cross where
  alpha v := v.1
  nonzero := ⟨(1, 0, 0), one_ne_zero⟩
  alphaAdd _ _ := Path.refl _
  contactCondition := by
    rintro ⟨x, y, z⟩ hv (hx : x = 0)
    have hyz : ¬(y = 0 ∧ z = 0) := fun ⟨hy, hz⟩ => hv (by subst hx hy hz; rfl)
    refine ⟨(0, -z, y), rfl, fun h => sq_add_sq_ne_zero hyz ?_⟩
    have h' : -(y * y - z * -z) = 0 := h
    rw [Int.mul_neg] at h'
    omega

/-- All brackets of the affine algebra have first coordinate zero, so `dα = 0`
for the first coordinate, and it is not a contact form. -/
theorem affine_not_contact : ¬ IsContact affine (fun v => v.1) := by
  intro h
  obtain ⟨w, _, hw⟩ := h (0, 1, 0)
    (show ((0, 1, 0) : Int × Int × Int) ≠ 0 by decide) rfl
  exact hw rfl

/-- The sum of the second and third coordinates is a contact form on the affine
algebra. -/
noncomputable def affineContact : ContactForm affine where
  alpha v := v.2.1 + v.2.2
  nonzero := ⟨(0, 0, 1), one_ne_zero⟩
  alphaAdd v w := Path.stepChain (show
    v.2.1 + w.2.1 + (v.2.2 + w.2.2) = v.2.1 + v.2.2 + (w.2.1 + w.2.2) by omega)
  contactCondition := by
    rintro ⟨x, y, z⟩ hv (hz : y + z = 0)
    have hxy : ¬(x = 0 ∧ y = 0) := fun ⟨hx, hy⟩ => hv (by
      have hz' : z = 0 := by omega
      subst hx hy hz'; rfl)
    refine ⟨(-y, x, -x), show x + -x = 0 by omega, fun h => sq_add_sq_ne_zero hxy ?_⟩
    have h' : -(x * x - y * -y + 0) = 0 := h
    rw [Int.mul_neg] at h'
    omega

/-- The Reeb vector of the standard contact form. -/
noncomputable def contactSpaceReeb : ReebVector contactSpace where
  vec := (0, 0, 1)
  normalized := Path.refl _
  annihilates v := show -(0 * v.2.1 - 0 * v.1) = 0 by simp

/-- The Reeb vector of the form for the sphere. -/
noncomputable def sphereReeb : ReebVector sphereForm where
  vec := (1, 0, 0)
  normalized := Path.refl _
  annihilates v := show -(0 * v.2.2 - 0 * v.2.1) = 0 by simp

/-- The Reeb vector of the affine contact form. -/
noncomputable def affineReeb : ReebVector affineContact where
  vec := (0, 0, 1)
  normalized := Path.stepChain (show (0 : Int) + 1 = 1 by decide)
  annihilates v := show -(0 * v.2.1 - 0 * v.1 + 0) = 0 by simp

end ContactGeometry
end Topology
end Path
end ComputationalPaths
