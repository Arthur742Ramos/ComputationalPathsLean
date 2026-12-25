/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core

/-!
# Closed and exact forms

This module has the algebraic start of Hodge theory: a graded family of forms with a
derivative, the law `d ∘ d = 0` as a path between forms, and closed and exact forms.

The Hodge star, the Laplacian and harmonic forms are not defined here, and no Hodge
decomposition, Hodge–de Rham isomorphism or Kähler identity is stated or proved.

## Key Results

- `DifferentialComplex.square_zero`: the law `d (d ω) = 0`, between actual forms
- `exact_is_closed`, `isExactForm_isClosedForm`: exact forms are closed
- `boolZeroDifferential`, `boolIdentity_not_differentialComplex`: the law can hold and can
  fail for the same family of forms

## References

- Griffiths-Harris, "Principles of Algebraic Geometry"
- Voisin, "Hodge Theory and Complex Algebraic Geometry"
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace HodgeTheory

universe u

/-! ## Differential forms -/

/-- An abstract graded family of form spaces with a degree-raising operation.  Vector-space
    and analytic structure are not part of this interface, and `d ∘ d = 0` is the extra
    condition `DifferentialComplex.square_zero`. -/
structure DifferentialForms where
  /-- The space of p-forms. -/
  forms : Nat → Type u
  /-- Exterior derivative d : Ωᵖ → Ωᵖ⁺¹. -/
  extDeriv : (p : Nat) → forms p → forms (p + 1)

/-- Zero forms and the laws `d 0 = 0` and `d (d ω) = 0`, as paths between forms.  The laws
    are hypotheses; no analytic differential is constructed here. -/
structure DifferentialComplex (Ω : DifferentialForms) where
  zero : (p : Nat) → Ω.forms p
  d_zero : ∀ p, Path (Ω.extDeriv p (zero p)) (zero (p + 1))
  square_zero : ∀ p (ω : Ω.forms p),
    Path (Ω.extDeriv (p + 1) (Ω.extDeriv p ω)) (zero (p + 1 + 1))

/-- A form is closed when `d` sends it to zero. -/
def IsClosedForm (Ω : DifferentialForms) (C : DifferentialComplex Ω)
    (p : Nat) (ω : Ω.forms p) : Prop :=
  Nonempty (Path (Ω.extDeriv p ω) (C.zero (p + 1)))

/-- A form in degree `p + 1` is exact when it is in the image of `d`.
    The preceding degree is explicit, so this does not assert exactness in
    degree zero under truncated natural-number subtraction. -/
def IsExactForm (Ω : DifferentialForms) (p : Nat) (ω : Ω.forms (p + 1)) : Prop :=
  ∃ η : Ω.forms p, Nonempty (Path (Ω.extDeriv p η) ω)

/-- Every exact form in the image of the differential is closed. -/
theorem exact_is_closed (Ω : DifferentialForms) (C : DifferentialComplex Ω)
    (p : Nat) (ω : Ω.forms p) :
    IsClosedForm Ω C (p + 1) (Ω.extDeriv p ω) :=
  ⟨C.square_zero p ω⟩

/-- A path-certified exact form is closed, including when the image is
    presented by a separately specified, equal form. -/
theorem isExactForm_isClosedForm (Ω : DifferentialForms) (C : DifferentialComplex Ω)
    (p : Nat) (ω : Ω.forms (p + 1)) (h : IsExactForm Ω p ω) :
    IsClosedForm Ω C (p + 1) ω := by
  obtain ⟨η, ⟨e⟩⟩ := h
  exact ⟨Path.trans (Path.symm (Path.congrArg (Ω.extDeriv (p + 1)) e))
    (C.square_zero p η)⟩

/-- The specified zero form is closed. -/
theorem zero_isClosedForm (Ω : DifferentialForms) (C : DifferentialComplex Ω)
    (p : Nat) : IsClosedForm Ω C p (C.zero p) :=
  ⟨C.d_zero p⟩

/-! ## Two examples on the Booleans

These are abstract models, not geometric spaces of forms.  Both have the same forms.  With
the zero map as derivative they satisfy the law, and with the identity they don't, for any
choice of zero forms. -/

/-- The Booleans in every degree, with the same map as derivative in every degree. -/
noncomputable def boolForms (d : Bool → Bool) : DifferentialForms where
  forms := fun _ => Bool
  extDeriv := fun _ => d

/-- The constant map `false` is a differential. -/
noncomputable def boolZeroDifferential : DifferentialComplex (boolForms (fun _ => false)) where
  zero := fun _ => false
  d_zero := fun _ => Path.refl false
  square_zero := fun _ _ => Path.refl false

/-- The identity is not a differential, whatever the zero forms are. -/
theorem boolIdentity_not_differentialComplex :
    ¬ Nonempty (DifferentialComplex (boolForms id)) := by
  rintro ⟨C⟩
  have ht : true = C.zero 2 := (C.square_zero 0 true).proof
  have hf : false = C.zero 2 := (C.square_zero 0 false).proof
  exact Bool.noConfusion (ht.trans hf.symm)

end HodgeTheory
end Topology
end Path
end ComputationalPaths
