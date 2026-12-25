/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.FundamentalGroupoid
import ComputationalPaths.Path.Homotopy.FundamentalGroupoidFunctor
import ComputationalPaths.Path.Homotopy.Fibration

/-!
# Grothendieck Construction for the Fundamental Groupoid

This module packages the Grothendieck construction for the fundamental groupoid.
Type-valued functors on Π₁(A) correspond to fibrations over A, and their
category of elements is the total space with its induced fundamental groupoid.

## Key Results

- `GrothendieckTotal`: the type of elements (total space) of a functor
- `grothendieckProjection`: the projection functor to the base groupoid
- `functorFibrationEquiv`: equivalence between type-valued functors and fibrations

## Scope

Here `Π₁(A)` consists of raw paths up to `RwEq`, and `RwEq` relates any two raw paths with the same
endpoints (`rweqAny`).  So there is at most one morphism between two points, and one exists
exactly if the points are equal.  Groupoids with nontrivial loops come from presentations: see
`PresentedFundamentalGroup.lean`.

## References

- HoTT Book, Chapter 2 (groupoids of paths)
- Brown, "Topology and Groupoids"
-/

namespace ComputationalPaths
namespace Path

universe u v

/-! ## Functors to types -/

/-- Type-valued functors out of the fundamental groupoid. -/
abbrev FundamentalGroupoidTypeFunctor (A : Type u) : Type (u + 1) :=
  EqFunctor (A := A) (B := Type u)

/-- A fibration over A is a type family in the same universe. -/
abbrev FibrationFamily (A : Type u) : Type (u + 1) :=
  A → Type u

/-! ## Fiber transport -/

/-- Transport along base paths in a fibration family. -/
noncomputable def transportFiber {A : Type u} (P : FibrationFamily A) {a b : A}
    (p : Path a b) (x : P a) : P b :=
  Path.transport p x

/-- Transport along reflexive paths is the identity. -/
@[simp] theorem transportFiber_refl {A : Type u} (P : FibrationFamily A)
    (a : A) (x : P a) :
    transportFiber P (Path.refl a) x = x := by
  rfl

/-- Transport is functorial with respect to path composition. -/
@[simp] theorem transportFiber_trans {A : Type u} (P : FibrationFamily A)
    {a b c : A} (p : Path a b) (q : Path b c) (x : P a) :
    transportFiber P (Path.trans p q) x =
      transportFiber P q (transportFiber P p x) := by
  unfold transportFiber
  simpa using (Path.transport_trans (D := P) p q x)

/-! ## Category of elements -/

/-- The total space (category of elements) of a type-valued functor. -/
abbrev GrothendieckTotal {A : Type u} (F : FundamentalGroupoidTypeFunctor A) : Type u :=
  Fibration.Total (P := F.obj)

/-- The Grothendieck construction as the fundamental groupoid of the total space. -/
noncomputable abbrev GrothendieckConstruction {A : Type u} (F : FundamentalGroupoidTypeFunctor A) :
    StrictGroupoid (GrothendieckTotal F) :=
  FundamentalGroupoid (GrothendieckTotal F)

/-- Projection functor from the Grothendieck construction to the base groupoid. -/
noncomputable def grothendieckProjection {A : Type u} (F : FundamentalGroupoidTypeFunctor A) :
    FundamentalGroupoidFunctor (GrothendieckTotal F) A :=
  fundamentalGroupoidFunctor (A := GrothendieckTotal F) (B := A)
    (Fibration.Total.proj (P := F.obj))

/-- The projection functor acts on objects by the first projection. -/
@[simp] theorem grothendieckProjection_obj {A : Type u}
    (F : FundamentalGroupoidTypeFunctor A) (x : GrothendieckTotal F) :
    (grothendieckProjection F).obj x = x.1 := rfl

/-! ## Functor–fibration equivalence -/

namespace EqFunctor

/-- Extensionality for equality-valued functors. -/
@[ext] theorem ext {A : Type u} {B : Type v} {F G : EqFunctor A B}
    (h_obj : ∀ a, F.obj a = G.obj a) : F = G := by
  cases F with
  | mk objF mapF map_reflF map_transF map_symmF =>
    cases G with
    | mk objG mapG map_reflG map_transG map_symmG =>
      have h_obj' : objF = objG := funext h_obj
      subst h_obj'
      have h_map' : @mapF = @mapG := by
        funext a b p
        apply Subsingleton.elim
      cases h_map'
      have h_refl : @map_reflF = @map_reflG := by
        funext a
        apply Subsingleton.elim
      have h_trans : @map_transF = @map_transG := by
        funext a b c p q
        apply Subsingleton.elim
      have h_symm : @map_symmF = @map_symmG := by
        funext a b p
        apply Subsingleton.elim
      cases h_refl
      cases h_trans
      cases h_symm
      rfl

end EqFunctor

/-- Forgetful map from type-valued functors to fibrations. -/
noncomputable def functorToFibration {A : Type u} (F : FundamentalGroupoidTypeFunctor A) :
    FibrationFamily A :=
  F.obj

/-- The canonical functor associated to a fibration. -/
noncomputable def fibrationToFunctor {A : Type u} (P : FibrationFamily A) :
    FundamentalGroupoidTypeFunctor A :=
  EqFunctor.ofFunction (A := A) (B := Type u) P

/-- Functor-to-fibration round-trip is the identity. -/
theorem functorToFibration_left_inv {A : Type u} (F : FundamentalGroupoidTypeFunctor A) :
    fibrationToFunctor (functorToFibration F) = F := by
  apply EqFunctor.ext
  · intro a
    rfl

/-- Fibration-to-functor round-trip is the identity. -/
theorem functorToFibration_right_inv {A : Type u} (P : FibrationFamily A) :
    functorToFibration (fibrationToFunctor P) = P := rfl

/-- Type-valued functors on Π₁(A) are equivalent to fibrations over A. -/
noncomputable def functorFibrationEquiv (A : Type u) :
    SimpleEquiv (FundamentalGroupoidTypeFunctor A) (FibrationFamily A) where
  toFun := functorToFibration
  invFun := fibrationToFunctor
  left_inv := functorToFibration_left_inv
  right_inv := functorToFibration_right_inv

/-! ## Summary

1. The Grothendieck construction is the fundamental groupoid of the total space.
2. The projection to the base is a fundamental groupoid functor.
3. Type-valued functors on Π₁(A) are equivalent to fibrations over A.
-/

/-! ## RwEq interchange for fiber transport -/

/-- Transport along RwEq-equivalent paths yields equal results. -/
theorem transportFiber_rweq {A : Type u} (P : FibrationFamily A)
    {a b : A} {p q : Path a b} (h : RwEq p q) (x : P a) :
    transportFiber P p x = transportFiber P q x := by
  unfold transportFiber
  exact Path.transport_of_toEq_eq (rweq_toEq h) x

/-- Fiber transport respects symmetry: transport along `symm p` inverts
transport along `p`. -/
theorem transportFiber_symm_left {A : Type u} (P : FibrationFamily A)
    {a b : A} (p : Path a b) (x : P a) :
    transportFiber P (Path.symm p) (transportFiber P p x) = x := by
  unfold transportFiber
  exact Path.transport_symm_left (D := P) p x

/-- Fiber transport respects symmetry (right inverse). -/
theorem transportFiber_symm_right {A : Type u} (P : FibrationFamily A)
    {a b : A} (p : Path a b) (y : P b) :
    transportFiber P p (transportFiber P (Path.symm p) y) = y := by
  unfold transportFiber
  exact Path.transport_symm_right (D := P) p y

/-- The Grothendieck projection is compatible with path transport.  The lift of `p`
that starts at `x` ends at the transported element (`Fibration.liftPath`); this
endpoint projects to `b`, and the class of the lift projects to the class of `p`.

The first part holds by definition.  The second is an equation between path classes and says
nothing about traces: any two parallel paths are `RwEq`, so every morphism from `a` to `b` is the
class of `p`.  The raw lift has a trace of one step, and its projection is the one-step path from
`a` to `b`, whatever the trace of `p` is (`CoveringSpace.proj_pathLift_step`). -/
theorem grothendieckProjection_transport {A : Type u}
    (F : FundamentalGroupoidTypeFunctor A)
    {a b : A} (p : Path a b) (x : F.obj a) :
    (grothendieckProjection F).obj ⟨b, transportFiber F.obj p x⟩ = b ∧
    (grothendieckProjection F).map
        (Quot.mk _ (Fibration.liftPath (P := F.obj) p x)) =
      (Quot.mk _ p : FundamentalGroupoid.Hom A a b) := by
  refine ⟨rfl, Quot.sound (rweqProp_of_rweq ?_)⟩
  exact QuotientPathInduction.rweqAny _ _

/-- RwEq interchange for fiber transport: composing transports along two
paths that are both RwEq-equivalent yields equal results. -/
theorem transportFiber_rweq_trans {A : Type u} (P : FibrationFamily A)
    {a b c : A} {p₁ p₂ : Path a b} {q₁ q₂ : Path b c}
    (hp : RwEq p₁ p₂) (hq : RwEq q₁ q₂) (x : P a) :
    transportFiber P (Path.trans p₁ q₁) x =
      transportFiber P (Path.trans p₂ q₂) x := by
  exact transportFiber_rweq P (rweq_trans_congr hp hq) x

end Path
end ComputationalPaths
