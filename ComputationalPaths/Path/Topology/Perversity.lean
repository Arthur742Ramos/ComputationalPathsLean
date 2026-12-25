/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core

/-!
# The perversities of Goresky and MacPherson

Goresky and MacPherson ("Intersection homology theory", 1980) call a function `p` of the
codimension `k ≥ 2` a perversity if `p 2 = 0` and `p k ≤ p (k + 1) ≤ p k + 1`.  Here a
perversity is a function `Nat → Int` of `n = k - 2`.

## Key Results

- `IsGMPerversity`: the conditions; the zero, top and two middle perversities satisfy them
- `IsGMPerversity.bounds`: a perversity lies between the zero and the top perversity
- `gmDual_isGMPerversity_iff`: the complement of a function satisfies the conditions exactly
  if the function does
- `gmDual_gmMiddle`, `gmDual_gmMiddle_eq_iff`: the complement of the lower middle perversity
  is the upper one, and they agree exactly in the even codimensions

Stratified spaces and intersection homology are not defined here.
-/

namespace ComputationalPaths.Path.Topology.Perversity

/-- The zero perversity. -/
def zeroPerversity : Nat → Int := fun _ => 0

/-- The conditions of Goresky and MacPherson, for a function of the codimension minus 2. -/
structure IsGMPerversity (p : Nat → Int) : Prop where
  /-- The value in codimension 2 is zero. -/
  zero : p 0 = 0
  /-- The function doesn't decrease. -/
  mono : ∀ n, p n ≤ p (n + 1)
  /-- It grows by at most 1. -/
  step : ∀ n, p (n + 1) ≤ p n + 1

/-- Such a function lies between the zero perversity and the top perversity `n`. -/
theorem IsGMPerversity.bounds {p : Nat → Int} (h : IsGMPerversity p) (n : Nat) :
    0 ≤ p n ∧ p n ≤ (n : Int) := by
  induction n with
  | zero => rw [h.zero]; exact ⟨Int.le_refl 0, Int.le_refl 0⟩
  | succ n ih =>
    have h1 := h.mono n
    have h2 := h.step n
    omega

/-- The top perversity `k - 2` in codimension `k`. -/
def gmTop : Nat → Int := fun n => (n : Int)

/-- The lower middle perversity, `(k - 2) / 2` rounded down in codimension `k`. -/
def gmMiddle : Nat → Int := fun n => (n : Int) / 2

/-- The upper middle perversity, `(k - 2) / 2` rounded up in codimension `k`. -/
def gmUpperMiddle : Nat → Int := fun n => ((n : Int) + 1) / 2

/-- The complementary perversity: the top perversity minus `p`. -/
def gmDual (p : Nat → Int) : Nat → Int := fun n => gmTop n - p n

theorem zeroPerversity_isGMPerversity : IsGMPerversity zeroPerversity where
  zero := rfl
  mono := fun _ => Int.le_refl 0
  step := fun _ => Int.le_of_lt Int.zero_lt_one

theorem gmMiddle_isGMPerversity : IsGMPerversity gmMiddle where
  zero := rfl
  mono := fun n => by unfold gmMiddle; omega
  step := fun n => by unfold gmMiddle; omega

/-- Taking the complement twice gives the perversity back. -/
noncomputable def gmDual_gmDual (p : Nat → Int) : Path (gmDual (gmDual p)) p :=
  Path.stepChain (funext fun n => by unfold gmDual; omega)

/-- The complement of a perversity in the sense of Goresky and MacPherson is one. -/
theorem IsGMPerversity.gmDual {p : Nat → Int} (h : IsGMPerversity p) :
    IsGMPerversity (gmDual p) where
  zero := by
    show (0 : Int) - p 0 = 0
    rw [h.zero]; rfl
  mono := fun n => by
    have h1 := h.step n
    show (n : Int) - p n ≤ ((n + 1 : Nat) : Int) - p (n + 1)
    omega
  step := fun n => by
    have h1 := h.mono n
    show ((n + 1 : Nat) : Int) - p (n + 1) ≤ (n : Int) - p n + 1
    omega

/-- And only of such a perversity. -/
theorem gmDual_isGMPerversity_iff (p : Nat → Int) :
    IsGMPerversity (gmDual p) ↔ IsGMPerversity p := by
  refine ⟨fun h => ?_, IsGMPerversity.gmDual⟩
  have h1 := h.gmDual
  rwa [(gmDual_gmDual p).toEq] at h1

/-- The complement of the zero perversity is the top perversity. -/
noncomputable def gmDual_zero : Path (gmDual zeroPerversity) gmTop :=
  Path.stepChain (funext fun n => Int.sub_zero (n : Int))

theorem gmTop_isGMPerversity : IsGMPerversity gmTop :=
  gmDual_zero.toEq ▸ zeroPerversity_isGMPerversity.gmDual

/-- The complement of the lower middle perversity is the upper middle perversity. -/
noncomputable def gmDual_gmMiddle : Path (gmDual gmMiddle) gmUpperMiddle :=
  Path.stepChain (funext fun n => by unfold gmDual gmTop gmMiddle gmUpperMiddle; omega)

theorem gmUpperMiddle_isGMPerversity : IsGMPerversity gmUpperMiddle :=
  gmDual_gmMiddle.toEq ▸ gmMiddle_isGMPerversity.gmDual

/-- The lower middle perversity is its own complement in the even codimensions and in no
other. -/
theorem gmDual_gmMiddle_eq_iff (n : Nat) : gmDual gmMiddle n = gmMiddle n ↔ n % 2 = 0 := by
  unfold gmDual gmTop gmMiddle
  omega

end ComputationalPaths.Path.Topology.Perversity
