/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.Loops
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Loop Space Algebra

This module records the group laws for the loop space Omega(A, a) in the
computational paths setting.  The laws are phrased using `RwEq`, so they
capture the rewrite equivalence that underlies path composition.

## Key Results

- `comp_assoc_rweq`, `id_comp_rweq`, `comp_id_rweq`: group laws for loops
- `inv_comp_rweq`, `comp_inv_rweq`: inverse laws for loops
- `comp_congr_left/right`, `inv_congr`: compatibility with `RwEq`
- `loopSpaceGroup`: loop space group structure (up to `RwEq`)

## References

- de Queiroz et al., "Propositional equality, identity types, and direct computational paths"
- HoTT Book, Chapter 2
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace LoopSpaceAlgebra

universe u

variable {A : Type u} {a : A}

/-- Loop space Omega(A, a) is the type of loops `Path a a`. -/
abbrev Omega (A : Type u) (a : A) : Type u :=
  LoopSpace A a

/-! ## Group Laws Up to RwEq -/

/-- The constant loop is a left unit up to `RwEq`. -/
noncomputable def id_comp_rweq (p : Omega A a) :
    RwEq (LoopSpace.comp (LoopSpace.id (A := A) (a := a)) p) p :=
  rweq_cmpA_refl_left (p := p)

/-- The constant loop is a right unit up to `RwEq`. -/
noncomputable def comp_id_rweq (p : Omega A a) :
    RwEq (LoopSpace.comp p (LoopSpace.id (A := A) (a := a))) p :=
  rweq_cmpA_refl_right (p := p)

/-- Composition of loops is associative up to `RwEq`. -/
noncomputable def comp_assoc_rweq (p q r : Omega A a) :
    RwEq (LoopSpace.comp (LoopSpace.comp p q) r)
      (LoopSpace.comp p (LoopSpace.comp q r)) :=
  rweq_of_step (Path.Step.trans_assoc p q r)

/-- The inverse of a loop is a left inverse up to `RwEq`. -/
noncomputable def inv_comp_rweq (p : Omega A a) :
    RwEq (LoopSpace.comp (LoopSpace.inv p) p)
      (LoopSpace.id (A := A) (a := a)) := by
  simpa [LoopSpace.inv, LoopSpace.comp, LoopSpace.id] using
    (rweq_cmpA_inv_left (p := p))

/-- The inverse of a loop is a right inverse up to `RwEq`. -/
noncomputable def comp_inv_rweq (p : Omega A a) :
    RwEq (LoopSpace.comp p (LoopSpace.inv p))
      (LoopSpace.id (A := A) (a := a)) := by
  simpa [LoopSpace.inv, LoopSpace.comp, LoopSpace.id] using
    (rweq_cmpA_inv_right (p := p))

/-! ## Compatibility with RwEq -/

/-- Composition of loops respects `RwEq` in the first argument. -/
noncomputable def comp_congr_left {p p' q : Omega A a} (h : RwEq p p') :
    RwEq (LoopSpace.comp p q) (LoopSpace.comp p' q) := by
  simpa [LoopSpace.comp] using
    (rweq_trans_congr_left q h)

/-- Composition of loops respects `RwEq` in the second argument. -/
noncomputable def comp_congr_right {p q q' : Omega A a} (h : RwEq q q') :
    RwEq (LoopSpace.comp p q) (LoopSpace.comp p q') := by
  simpa [LoopSpace.comp] using
    (rweq_trans_congr_right p h)

/-- Composition of loops respects `RwEq` in both arguments. -/
noncomputable def comp_congr {p p' q q' : Omega A a} (hp : RwEq p p') (hq : RwEq q q') :
    RwEq (LoopSpace.comp p q) (LoopSpace.comp p' q') := by
  simpa [LoopSpace.comp] using
    (rweq_trans_congr hp hq)

/-- The inverse of a loop respects `RwEq`. -/
noncomputable def inv_congr {p q : Omega A a} (h : RwEq p q) :
    RwEq (LoopSpace.inv p) (LoopSpace.inv q) := by
  simpa [LoopSpace.inv] using
    (rweq_symm_congr h)

/-! ## Loop Space Group Structure -/

/-- A loop space group structure where the laws are witnessed by `RwEq`. -/
structure LoopSpaceGroup (A : Type u) (a : A) where
  /-- Multiplication from path concatenation. -/
  mul : Omega A a → Omega A a → Omega A a
  /-- Identity element (reflexivity path). -/
  one : Omega A a
  /-- Inversion via path symmetry. -/
  inv : Omega A a → Omega A a
  /-- Associativity law. -/
  mul_assoc : ∀ x y z, RwEq (mul (mul x y) z) (mul x (mul y z))
  /-- Left identity law. -/
  one_mul : ∀ x, RwEq (mul one x) x
  /-- Right identity law. -/
  mul_one : ∀ x, RwEq (mul x one) x
  /-- Left inverse law. -/
  mul_left_inv : ∀ x, RwEq (mul (inv x) x) one
  /-- Right inverse law. -/
  mul_right_inv : ∀ x, RwEq (mul x (inv x)) one

/-- Canonical loop space group induced by path composition. -/
noncomputable def loopSpaceGroup (A : Type u) (a : A) : LoopSpaceGroup A a where
  mul := LoopSpace.comp
  one := LoopSpace.id
  inv := LoopSpace.inv
  mul_assoc := by
    intro x y z
    exact comp_assoc_rweq (A := A) (a := a) x y z
  one_mul := by
    intro x
    exact id_comp_rweq (A := A) (a := a) x
  mul_one := by
    intro x
    exact comp_id_rweq (A := A) (a := a) x
  mul_left_inv := by
    intro x
    exact inv_comp_rweq (A := A) (a := a) x
  mul_right_inv := by
    intro x
    exact comp_inv_rweq (A := A) (a := a) x

/-! ## Why the group laws are stated up to `RwEq`

Raw loops form a monoid under composition, with associativity and units as
equalities.  They do not form a group: only the empty loop has an inverse. -/

/-- Composition of raw loops is strictly associative and unital. -/
theorem comp_monoid_laws :
    (∀ p q r : Omega A a, LoopSpace.comp (LoopSpace.comp p q) r =
      LoopSpace.comp p (LoopSpace.comp q r)) ∧
    (∀ p : Omega A a, LoopSpace.comp LoopSpace.id p = p) ∧
    (∀ p : Omega A a, LoopSpace.comp p LoopSpace.id = p) :=
  ⟨LoopSpace.comp_assoc, LoopSpace.id_comp, LoopSpace.comp_id⟩

/-- A raw loop has a strict right inverse only if it is the identity loop. -/
theorem exists_strict_inverse_iff (p : Omega A a) :
    (∃ q : Omega A a, LoopSpace.comp p q = LoopSpace.id) ↔ p = LoopSpace.id := by
  constructor
  · rintro ⟨q, h⟩
    exact (eq_refl_iff p).mpr ((trans_eq_refl_iff p q).mp h).1
  · rintro rfl
    exact ⟨LoopSpace.id, LoopSpace.id_comp _⟩

/-- No inverse operation makes raw loops into a group at any basepoint. -/
theorem no_strict_inverse (a : A) :
    ¬ ∃ inv : Omega A a → Omega A a,
      ∀ p, LoopSpace.comp p (inv p) = LoopSpace.id := by
  rintro ⟨inv, h⟩
  have := (exists_strict_inverse_iff (Path.stepChain (rfl : a = a))).mp ⟨_, h _⟩
  exact refl_ne_ofEq a this.symm

end LoopSpaceAlgebra
end Homotopy
end Path
end ComputationalPaths
