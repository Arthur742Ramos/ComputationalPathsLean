/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.PUnit
import Mathlib.Data.ZMod.Basic

/-!
# Spectral sequences

A spectral sequence has a page of groups `E r p q` for each `r`, with a differential of
degree `(r, 1 - r)`, and the next page is the cohomology of this one.

## Key Results

- `vanish_later`: if a page is zero for `p > d`, all later pages are zero there
- `next_bijective`: where the differentials in and out are zero, the next page is the same
- `Morphism.bijective_next`: a morphism that is bijective on a page is bijective on the next one
- `mod4`: an example whose differential multiplies by 2 on the integers modulo 4, with the next
  page zero
- `mod8_not_acyclic`: with multiplication by 4 on the integers modulo 8 the next page isn't zero

Convergence isn't part of the data.

## References

- McCleary, "A User's Guide to Spectral Sequences", Chapters 2 and 3
-/

namespace ComputationalPaths
namespace Path
namespace SheafCohomology

universe u v

/-- Pages with their differentials, and the next page as the cohomology of a page. -/
structure SpectralSeqData (E : Nat → Int → Int → Type u) [∀ r p q, AddCommGroup (E r p q)] where
  diff : ∀ r p q, E r p q →+ E r (p + r) (q - r + 1)
  diffSquareZero : ∀ r p q (x : E r p q),
    Path (diff r (p + r) (q - r + 1) (diff r p q x)) 0
  /-- The class of a cycle on the next page. -/
  toNext : ∀ r p q, (diff r (p + r) (q - r + 1)).ker →+ E (r + 1) (p + r) (q - r + 1)
  toNext_surjective : ∀ r p q, Function.Surjective (toNext r p q)
  /-- The class is zero exactly for boundaries. -/
  toNext_eq_zero_iff : ∀ r p q y, toNext r p q y = 0 ↔ ∃ x, diff r p q x = y.1

namespace SpectralSeqData

variable {E : Nat → Int → Int → Type u} [∀ r p q, AddCommGroup (E r p q)] (S : SpectralSeqData E)

/-- The class of a boundary on the next page is zero. -/
noncomputable def boundaryPath (r : Nat) (p q : Int) (x : E r p q) :
    Path (S.toNext r p q ⟨S.diff r p q x, (S.diffSquareZero r p q x).toEq⟩) 0 :=
  Path.stepChain ((S.toNext_eq_zero_iff r p q _).2 ⟨x, rfl⟩)

include S in
/-- Where a page is zero, the next one is too. -/
theorem vanish_next {r : Nat} {p q : Int} (h : ∀ x : E r p q, x = 0) (z : E (r + 1) p q) :
    z = 0 := by
  obtain ⟨a, rfl⟩ : ∃ a, p = a + r := ⟨p - r, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = b - r + 1 := ⟨q + r - 1, by omega⟩
  obtain ⟨y, rfl⟩ := S.toNext_surjective r a b z
  exact (S.toNext_eq_zero_iff r a b y).2 ⟨0, by rw [map_zero, h y.1]⟩

include S in
/-- If a page is zero for `p > d`, all later pages are zero for `p > d`. -/
theorem vanish_later {r : Nat} {d : Int} (h : ∀ p q, d < p → ∀ x : E r p q, x = 0) (n : Nat) :
    ∀ p q, d < p → ∀ x : E (r + n) p q, x = 0 := by
  induction n with
  | zero => exact h
  | succ n ih => exact fun p q hp => S.vanish_next (ih p q hp)

/-- Where the differentials in and out are zero, the next page is the same group. -/
theorem next_bijective {r : Nat} {p q : Int} (hout : ∀ y, S.diff r (p + r) (q - r + 1) y = 0)
    (hin : ∀ x, S.diff r p q x = 0) :
    Function.Bijective fun y => S.toNext r p q ⟨y, hout y⟩ := by
  constructor
  · intro y y' h
    have h1 : S.toNext r p q (⟨y, hout y⟩ - ⟨y', hout y'⟩) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.2 h
    obtain ⟨x, hx⟩ := (S.toNext_eq_zero_iff r p q _).1 h1
    rw [hin] at hx
    exact sub_eq_zero.1 hx.symm
  · intro z
    obtain ⟨y, rfl⟩ := S.toNext_surjective r p q z
    exact ⟨y.1, rfl⟩

/-! ## Morphisms -/

/-- A morphism of spectral sequences. -/
structure Morphism {E' : Nat → Int → Int → Type v} [∀ r p q, AddCommGroup (E' r p q)]
    (S : SpectralSeqData E) (T : SpectralSeqData E') where
  map : ∀ r p q, E r p q →+ E' r p q
  diffPath : ∀ r p q x, Path (map r _ _ (S.diff r p q x)) (T.diff r p q (map r p q x))
  /-- The map on the next page is the map on classes. -/
  nextPath : ∀ r p q y y', y'.1 = map r _ _ y.1 →
    Path (map (r + 1) _ _ (S.toNext r p q y)) (T.toNext r p q y')

/-- A morphism that is bijective on a page is bijective on the next one. -/
theorem Morphism.bijective_next {E' : Nat → Int → Int → Type v}
    [∀ r p q, AddCommGroup (E' r p q)] {S : SpectralSeqData E} {T : SpectralSeqData E'}
    (f : Morphism S T) {r : Nat} (h : ∀ p q, Function.Bijective (f.map r p q)) (p q : Int) :
    Function.Bijective (f.map (r + 1) p q) := by
  obtain ⟨a, rfl⟩ : ∃ a, p = a + r := ⟨p - r, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = b - r + 1 := ⟨q + r - 1, by omega⟩
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨y, rfl⟩ := S.toNext_surjective r a b z
    have hy : T.diff r (a + r) (b - r + 1) (f.map r _ _ y.1) = 0 := by
      rw [← (f.diffPath r _ _ y.1).toEq, show S.diff r _ _ y.1 = 0 from y.2, map_zero]
    rw [(f.nextPath r a b y ⟨_, hy⟩ rfl).toEq] at hz
    obtain ⟨x', hx'⟩ := (T.toNext_eq_zero_iff r a b _).1 hz
    obtain ⟨x, rfl⟩ := (h a b).2 x'
    refine (S.toNext_eq_zero_iff r a b y).2 ⟨x, (h _ _).1 ?_⟩
    rw [(f.diffPath r a b x).toEq]
    exact hx'
  · intro z
    obtain ⟨y', rfl⟩ := T.toNext_surjective r a b z
    obtain ⟨y, hy⟩ := (h _ _).2 y'.1
    have hc : S.diff r (a + r) (b - r + 1) y = 0 := by
      refine (h _ _).1 ?_
      rw [(f.diffPath r _ _ y).toEq, hy, map_zero]
      exact y'.2
    exact ⟨_, (f.nextPath r a b ⟨y, hc⟩ y' hy.symm).toEq⟩

end SpectralSeqData

/-! ## Examples -/

/-- The group `G` everywhere on page 0, and zero on all later pages. -/
def FirstPage (G : Type) : Nat → Type
  | 0 => G
  | _ + 1 => PUnit

instance (G : Type) [AddCommGroup G] : (r : Nat) → AddCommGroup (FirstPage G r)
  | 0 => inferInstanceAs (AddCommGroup G)
  | _ + 1 => inferInstanceAs (AddCommGroup PUnit)

/-- The differential on page 0 multiplies by `c`. -/
def firstDiff (n c : Nat) : (r : Nat) → FirstPage (ZMod n) r →+ FirstPage (ZMod n) r
  | 0 => AddMonoidHom.mulLeft (c : ZMod n)
  | _ + 1 => 0

/-- Multiplication by 2 on the integers modulo 4. Every cycle is a boundary, so the next page is
zero. -/
noncomputable def mod4 : SpectralSeqData fun r _ _ => FirstPage (ZMod 4) r where
  diff := fun r _ _ => firstDiff 4 2 r
  diffSquareZero := fun r _ _ => match r with
    | 0 => fun x => Path.stepChain (by
        have h : ∀ x : ZMod 4, ((2 : Nat) : ZMod 4) * (((2 : Nat) : ZMod 4) * x) = 0 := by decide
        exact h x)
    | _ + 1 => fun _ => Path.stepChain rfl
  toNext := fun _ _ _ => 0
  toNext_surjective := fun _ _ _ _ => ⟨0, rfl⟩
  toNext_eq_zero_iff := fun r _ _ => match r with
    | 0 => fun y => ⟨fun _ => by
        have h : ∀ y : ZMod 4, ((2 : Nat) : ZMod 4) * y = 0 →
          ∃ x, ((2 : Nat) : ZMod 4) * x = y := by decide
        exact h y.1 y.2, fun _ => rfl⟩
    | _ + 1 => fun _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩

/-- Multiplication by 4 on the integers modulo 8 squares to zero, but 2 is a cycle and no boundary.
So there is no spectral sequence with this differential whose next page is zero. -/
theorem mod8_not_acyclic : ¬ ∃ S : SpectralSeqData fun r _ _ => FirstPage (ZMod 8) r,
    ∀ p q, S.diff 0 p q = firstDiff 8 4 0 := by
  rintro ⟨S, h⟩
  have h2 : S.diff 0 (0 + ((0 : Nat) : Int)) (0 - ((0 : Nat) : Int) + 1) (2 : ZMod 8) = 0 := by
    rw [h]
    show ((4 : Nat) : ZMod 8) * 2 = 0
    decide
  obtain ⟨x, hx⟩ := (S.toNext_eq_zero_iff 0 0 0 ⟨(2 : ZMod 8), h2⟩).1 rfl
  rw [h] at hx
  have h3 : ∀ x : ZMod 8, ((4 : Nat) : ZMod 8) * x ≠ 2 := by decide
  exact h3 x hx

end SheafCohomology
end Path
end ComputationalPaths
