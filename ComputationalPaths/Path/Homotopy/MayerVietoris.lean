/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.CompPath.PushoutPaths
import ComputationalPaths.Path.Homotopy.FundamentalGroup

/-!
# Mayer-Vietoris Sequence for Fundamental Groups

This module packages a Mayer-Vietoris style sequence for a pushout cover:

  C --g--> B
  |        |
  f        inr
  v        v
  A --inl-> Pushout A B C f g

We define the connecting map π₁(C) → π₁(A) × π₁(B), the folding map to
π₁(Pushout), and show that the composite is trivial (image ⊆ kernel).

These π₁ groups are genuine loop quotients, which have one element each, so that
statement holds for any choice of maps.  The part of the sequence that sees the
shape of the cover is in degree zero.  An integer-valued function on the pushout
is a pair of functions on `A` and `B` that agree on `C`, and the functions on `C`
that are not such a difference form the next term.  For two points glued along
two points, the circle, that term is a copy of ℤ.

## Key Results

- `mvConnecting`: the diagonal map induced by f and g
- `mvFold`: the map to π₁(Pushout) using the two inclusions
- `mvExactAtPieces`: exactness at the middle term (composite is trivial)
- `mvRestrict_injective`, `mvDifference_eq_zero_iff`: exactness of
  `0 → ℤ^P → ℤ^A × ℤ^B → ℤ^C` for the pushout `P`
- `circleClass_eq_zero_iff`: the cokernel of the last map is ℤ for the circle

## References

- HoTT Book, Chapter 8.7 (Seifert-van Kampen and Mayer-Vietoris)
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy

open CompPath

universe u

/-! ## Mayer-Vietoris maps -/

variable {A : Type u} {B : Type u} {C : Type u}
variable {f : C → A} {g : C → B}

/-- The induced map π₁(C) → π₁(A) from the left leg of the cover. -/
noncomputable abbrev mvLeft (c₀ : C) : π₁(C, c₀) → π₁(A, f c₀) :=
  CompPath.piOneFmap (f := f) (c₀ := c₀)

/-- The induced map π₁(C) → π₁(B) from the right leg of the cover. -/
noncomputable abbrev mvRight (c₀ : C) : π₁(C, c₀) → π₁(B, g c₀) :=
  CompPath.piOneGmap (g := g) (c₀ := c₀)

/-- Connecting map π₁(C) → π₁(A) × π₁(B). -/
noncomputable def mvConnecting (c₀ : C) :
    π₁(C, c₀) → π₁(A, f c₀) × π₁(B, g c₀) :=
  fun γ => (mvLeft (f := f) c₀ γ, mvRight (g := g) c₀ γ)

/-- Fold map π₁(A) × π₁(B) → π₁(Pushout). -/
noncomputable def mvFold (c₀ : C) :
    π₁(A, f c₀) × π₁(B, g c₀) →
      π₁(Pushout A B C f g, Pushout.inl (f c₀)) :=
  fun p =>
    PiOne.mul
      (CompPath.pushoutPiOneInl (A := A) (B := B) (C := C) (f := f) (g := g) c₀ p.1)
      (PiOne.inv
        (CompPath.pushoutPiOneInr (A := A) (B := B) (C := C) (f := f) (g := g) c₀ p.2))

/-! ## Amalgamation in π₁(Pushout) -/

/-- The two induced maps from π₁(C) agree in π₁(Pushout). -/
theorem mv_amalgamate
    (c₀ : C)
    [Pushout.HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    (γ : π₁(C, c₀)) :
    CompPath.pushoutPiOneInl (A := A) (B := B) (C := C) (f := f) (g := g) c₀
        (mvLeft (f := f) c₀ γ) =
      CompPath.pushoutPiOneInr (A := A) (B := B) (C := C) (f := f) (g := g) c₀
        (mvRight (g := g) c₀ γ) := by
  have h :=
    CompPath.pushoutDecode_respects_amalg (A := A) (B := B) (C := C)
      (f := f) (g := g) c₀ γ (FreeProductWord.nil)
  have h' :
      CompPath.piOneMul
          (CompPath.pushoutPiOneInl (A := A) (B := B) (C := C) (f := f) (g := g) c₀
            (mvLeft (f := f) c₀ γ))
          (Quot.mk _ (Path.refl (Pushout.inl (f c₀)))) =
        CompPath.piOneMul
          (CompPath.pushoutPiOneInr (A := A) (B := B) (C := C) (f := f) (g := g) c₀
            (mvRight (g := g) c₀ γ))
          (Quot.mk _ (Path.refl (Pushout.inl (f c₀)))) := by
    simpa [mvLeft, mvRight, CompPath.piOneFmap, CompPath.piOneGmap,
      CompPath.pushoutPiOneInl, CompPath.pushoutPiOneInr,
      CompPath.pushoutDecode_consLeft, CompPath.pushoutDecode_consRight,
      CompPath.pushoutDecode] using h
  have hleft :
      CompPath.piOneMul
          (CompPath.pushoutPiOneInl (A := A) (B := B) (C := C) (f := f) (g := g) c₀
            (mvLeft (f := f) c₀ γ))
          (Quot.mk _ (Path.refl (Pushout.inl (f c₀)))) =
        CompPath.pushoutPiOneInl (A := A) (B := B) (C := C) (f := f) (g := g) c₀
          (mvLeft (f := f) c₀ γ) :=
    CompPath.piOneMul_refl_right
      (X := Pushout A B C f g)
      (x₀ := Pushout.inl (f c₀))
      (α := CompPath.pushoutPiOneInl (A := A) (B := B) (C := C) (f := f) (g := g) c₀
        (mvLeft (f := f) c₀ γ))
  have hright :
      CompPath.piOneMul
          (CompPath.pushoutPiOneInr (A := A) (B := B) (C := C) (f := f) (g := g) c₀
            (mvRight (g := g) c₀ γ))
          (Quot.mk _ (Path.refl (Pushout.inl (f c₀)))) =
        CompPath.pushoutPiOneInr (A := A) (B := B) (C := C) (f := f) (g := g) c₀
          (mvRight (g := g) c₀ γ) :=
    CompPath.piOneMul_refl_right
      (X := Pushout A B C f g)
      (x₀ := Pushout.inl (f c₀))
      (α := CompPath.pushoutPiOneInr (A := A) (B := B) (C := C) (f := f) (g := g) c₀
        (mvRight (g := g) c₀ γ))
  calc
    CompPath.pushoutPiOneInl (A := A) (B := B) (C := C) (f := f) (g := g) c₀
        (mvLeft (f := f) c₀ γ) =
      CompPath.piOneMul
          (CompPath.pushoutPiOneInl (A := A) (B := B) (C := C) (f := f) (g := g) c₀
            (mvLeft (f := f) c₀ γ))
          (Quot.mk _ (Path.refl (Pushout.inl (f c₀)))) := hleft.symm
    _ =
      CompPath.piOneMul
          (CompPath.pushoutPiOneInr (A := A) (B := B) (C := C) (f := f) (g := g) c₀
            (mvRight (g := g) c₀ γ))
          (Quot.mk _ (Path.refl (Pushout.inl (f c₀)))) := h'
    _ =
      CompPath.pushoutPiOneInr (A := A) (B := B) (C := C) (f := f) (g := g) c₀
        (mvRight (g := g) c₀ γ) := hright

/-! ## Exactness (image ⊆ kernel) -/

/-- Mayer-Vietoris exactness at the middle term: the composite is trivial. -/
theorem mvExactAtPieces
    (c₀ : C)
    [Pushout.HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    (γ : π₁(C, c₀)) :
    mvFold (A := A) (B := B) (C := C) (f := f) (g := g) c₀
        (mvConnecting (A := A) (B := B) (C := C) (f := f) (g := g) c₀ γ) =
      PiOne.id := by
  have h :=
    mv_amalgamate (A := A) (B := B) (C := C) (f := f) (g := g) c₀ γ
  simp [mvFold, mvConnecting, h]

/-! ## The sequence in degree zero -/

section DegreeZero

/-- Restrict an integer-valued function on the pushout to the two pieces. -/
noncomputable def mvRestrict (w : Pushout A B C f g → Int) : (A → Int) × (B → Int) :=
  (fun a => w (Pushout.inl a), fun b => w (Pushout.inr b))

/-- The difference of two functions along the overlap `C`. -/
def mvDifference (f : C → A) (g : C → B) (p : (A → Int) × (B → Int)) : C → Int :=
  fun c => p.1 (f c) - p.2 (g c)

/-- Exactness on the left: a function on the pushout is determined by its
restrictions to the two pieces. -/
theorem mvRestrict_injective {w w' : Pushout A B C f g → Int}
    (h : mvRestrict w = mvRestrict w') : w = w' := by
  funext x
  induction x using Quot.ind with
  | _ s =>
    cases s with
    | inl a => exact congrFun (_root_.congrArg Prod.fst h) a
    | inr b => exact congrFun (_root_.congrArg Prod.snd h) b

/-- Exactness in the middle: a pair of functions comes from the pushout exactly
when its difference along the overlap vanishes. -/
theorem mvDifference_eq_zero_iff (p : (A → Int) × (B → Int)) :
    (∀ c, mvDifference f g p c = 0) ↔
      ∃ w : Pushout A B C f g → Int, mvRestrict w = p := by
  constructor
  · intro h
    refine ⟨Quot.lift (fun s => Sum.elim p.1 p.2 s) ?_, rfl⟩
    intro x y r
    cases r with
    | glue c => exact Int.sub_eq_zero.mp (h c)
  · rintro ⟨w, rfl⟩ c
    exact Int.sub_eq_zero.mpr
      (_root_.congrArg w (Pushout.glue (A := A) (B := B) (f := f) (g := g) c).toEq)

/-- The glue path of the pushout, seen by a function on it: the two restrictions
agree along the overlap. -/
noncomputable def mvRestrict_gluePath (w : Pushout A B C f g → Int) (c : C) :
    Path ((mvRestrict w).1 (f c)) ((mvRestrict w).2 (g c)) :=
  Path.congrArg w (Pushout.glue c)

/-- The value of a function on the overlap of the circle, two points glued at two
points: its class in the cokernel of `mvDifference`. -/
def circleClass (h : Bool → Int) : Int :=
  h true - h false

/-- The class vanishes exactly on the differences, so the cokernel for the circle
embeds in ℤ. -/
theorem circleClass_eq_zero_iff (h : Bool → Int) :
    circleClass h = 0 ↔
      ∃ p : (Unit → Int) × (Unit → Int),
        mvDifference (fun _ : Bool => ()) (fun _ : Bool => ()) p = h := by
  constructor
  · intro h0
    refine ⟨(fun _ => h true, fun _ => 0), ?_⟩
    funext c
    cases c <;> simp only [circleClass, mvDifference] at * <;> omega
  · rintro ⟨p, rfl⟩
    simp [circleClass, mvDifference]

/-- Every integer is the class of some function, so that cokernel is all of ℤ. -/
noncomputable def circleClass_indicator (n : Int) :
    Path (circleClass (fun b => if b then n else 0)) n :=
  Path.stepChain (by simp [circleClass])

/-- The last map of the sequence is not surjective for the circle. -/
theorem mvDifference_circle_not_surjective :
    ¬ ∀ h : Bool → Int, ∃ p : (Unit → Int) × (Unit → Int),
        mvDifference (fun _ : Bool => ()) (fun _ : Bool => ()) p = h := by
  intro hs
  have h := (circleClass_eq_zero_iff _).2 (hs (fun b => if b then 1 else 0))
  simp [circleClass] at h

end DegreeZero

/-! ## Summary

We define the Mayer-Vietoris connecting and folding maps for a pushout cover
and show the standard exactness property that the composite is trivial.  In degree
zero we prove exactness for every pushout and compute the cokernel for the circle.
-/

end Homotopy
end Path
end ComputationalPaths
