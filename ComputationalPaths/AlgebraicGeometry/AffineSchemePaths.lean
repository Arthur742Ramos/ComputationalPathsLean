/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Affine schemes

The spectrum of a commutative ring, its basic open sets and its structure sheaf, with
the laws stated as computational paths. A point is given by the elements that vanish
at it.

## Key Results

- `SpecPoint`: the points of the spectrum
- `basicOpenMulPath`, `basicOpenIdempotentPath`: basic open sets of products and idempotents
- `pullback`: a ring homomorphism gives a map of spectra in the other direction
- `basicOpen_empty_iff`: `D(f)` is empty exactly if `f` is nilpotent
- `locality`, `gluing`: the sheaf condition for a cover by two basic open sets
- `primePoint`: the points of the spectrum of the integers, and `four_not_point`
- `no_gluing_without_cover`: the sheaf condition fails for open sets that don't cover

## References

- Hartshorne, "Algebraic Geometry", Chapter II
-/

namespace ComputationalPaths
namespace AlgebraicGeometry

open Path

universe u v w

/-- A point of the spectrum of a ring, given by the elements that vanish at it: they are a prime
ideal. -/
structure SpecPoint (R : Type u) [CommRing R] where
  /-- The elements that vanish. -/
  vanishes : R → Prop
  /-- 0 vanishes. -/
  zero : vanishes 0
  /-- 1 doesn't vanish. -/
  one : ¬ vanishes 1
  /-- The sum of two elements that vanish does. -/
  add : ∀ {f g}, vanishes f → vanishes g → vanishes (f + g)
  /-- A product vanishes exactly if a factor does. -/
  mul : ∀ {f g}, vanishes (f * g) ↔ vanishes f ∨ vanishes g

namespace SpecPoint

variable {R : Type u} {S : Type v} {T : Type w} [CommRing R] [CommRing S] [CommRing T]

/-- Two points with the same vanishing elements are equal. -/
theorem ext {p q : SpecPoint R} (h : ∀ f, p.vanishes f ↔ q.vanishes f) : p = q := by
  cases p
  cases q
  congr
  exact funext fun f => propext (h f)

/-- The basic open set `D(f)`: the points at which `f` doesn't vanish. -/
def basicOpen (f : R) (p : SpecPoint R) : Prop := ¬ p.vanishes f

/-- `D(1)` is the whole spectrum. -/
noncomputable def basicOpenOnePath (p : SpecPoint R) : Path (basicOpen 1 p) True :=
  Path.stepChain (eq_true p.one)

/-- `D(0)` is empty. -/
noncomputable def basicOpenZeroPath (p : SpecPoint R) : Path (basicOpen 0 p) False :=
  Path.stepChain (eq_false (not_not.2 p.zero))

/-- `D(f g)` is the intersection of `D(f)` and `D(g)`. -/
noncomputable def basicOpenMulPath (f g : R) (p : SpecPoint R) :
    Path (basicOpen (f * g) p) (basicOpen f p ∧ basicOpen g p) :=
  Path.stepChain (propext ((not_congr p.mul).trans not_or))

/-- If a sum doesn't vanish at a point, one of the summands doesn't. -/
theorem basicOpen_add {f g : R} {p : SpecPoint R} (h : basicOpen (f + g) p) :
    basicOpen f p ∨ basicOpen g p :=
  Classical.byContradiction fun h' =>
    h (p.add (not_not.1 (not_or.1 h').1) (not_not.1 (not_or.1 h').2))

/-- An idempotent `e` divides the spectrum into the two parts `D(e)` and `D(1 - e)`. -/
noncomputable def basicOpenIdempotentPath {e : R} (he : e * e = e) (p : SpecPoint R) :
    Path (basicOpen (1 - e) p) (¬ basicOpen e p) :=
  Path.stepChain (propext (by
    constructor
    · intro h h'
      have h1 : p.vanishes (e * (1 - e)) := by
        rw [mul_sub, mul_one, he, sub_self]
        exact p.zero
      exact (p.mul.1 h1).elim h' h
    · intro h h'
      refine p.one ?_
      have h1 := p.add h' (not_not.1 h)
      rwa [sub_add_cancel] at h1))

/-- The basic open set of a nilpotent element is empty, and only of these. -/
theorem basicOpen_empty_iff (f : R) : (∀ p : SpecPoint R, ¬ basicOpen f p) ↔ IsNilpotent f := by
  rw [nilpotent_iff_mem_prime]
  constructor
  · intro h J hJ
    exact not_not.1 (h ⟨(· ∈ J), J.zero_mem, fun h1 => hJ.ne_top ((Ideal.eq_top_iff_one J).2 h1),
      J.add_mem, hJ.mul_mem_iff_mem_or_mem⟩)
  · intro h p hp
    let J : Ideal R :=
      { carrier := {g | p.vanishes g}
        add_mem' := p.add
        zero_mem' := p.zero
        smul_mem' := fun _ _ hg => p.mul.2 (Or.inr hg) }
    refine hp (h J ?_)
    exact Ideal.isPrime_iff.2 ⟨fun h1 => p.one ((Ideal.eq_top_iff_one _).1 h1), p.mul.1⟩

/-! ## Functoriality -/

/-- The point of the first ring that belongs to a point of the second ring. -/
def pullback (φ : R →+* S) (q : SpecPoint S) : SpecPoint R where
  vanishes := fun f => q.vanishes (φ f)
  zero := by
    rw [map_zero]
    exact q.zero
  one := by
    rw [map_one]
    exact q.one
  add := fun hf hg => by
    rw [map_add]
    exact q.add hf hg
  mul := by
    intro f g
    rw [map_mul]
    exact q.mul

/-- The preimage of `D(f)` is `D(φ f)`. -/
noncomputable def pullbackOpenPath (φ : R →+* S) (f : R) (q : SpecPoint S) :
    Path (basicOpen f (pullback φ q)) (basicOpen (φ f) q) :=
  Path.refl _

/-- The identity gives the identity. -/
noncomputable def pullbackIdPath (p : SpecPoint R) : Path (pullback (RingHom.id R) p) p :=
  Path.stepChain (ext fun _ => Iff.rfl)

/-- A composite gives the composite in the other order. -/
noncomputable def pullbackCompPath (ψ : S →+* T) (φ : R →+* S) (q : SpecPoint T) :
    Path (pullback (ψ.comp φ) q) (pullback φ (pullback ψ q)) :=
  Path.stepChain (ext fun _ => Iff.rfl)

end SpecPoint

/-! ## The structure sheaf -/

section Sheaf

variable {R : Type u} [CommRing R]

/-- `D(f)` and `D(g)` cover the spectrum if 1 is a combination of `f` and `g`. -/
theorem cover {f g : R} (h : IsCoprime f g) (p : SpecPoint R) :
    SpecPoint.basicOpen f p ∨ SpecPoint.basicOpen g p := by
  obtain ⟨a, b, h⟩ := h
  have h1 : SpecPoint.basicOpen (a * f + b * g) p := h ▸ p.one
  exact (SpecPoint.basicOpen_add h1).imp (fun h' h2 => h' (p.mul.2 (Or.inr h2)))
    (fun h' h2 => h' (p.mul.2 (Or.inr h2)))

/-- Locality: an element that is zero on both sets of a cover is zero.  It is zero on `D(f)` if
a power of `f` annihilates it. -/
noncomputable def locality {f g x : R} (h : IsCoprime f g) {m n : Nat} (hf : f ^ m * x = 0)
    (hg : g ^ n * x = 0) : Path x 0 :=
  Path.stepChain (by
    obtain ⟨a, b, h1⟩ := h.pow (m := m) (n := n)
    linear_combination a * hf + b * hg - x * h1)

/-- Gluing: fractions `a / f` and `b / g` that agree on the intersection come from one element,
if `D(f)` and `D(g)` cover. -/
theorem gluing {f g a b : R} (h : IsCoprime f g) (hab : a * g = b * f) :
    ∃ s, f * s = a ∧ g * s = b := by
  obtain ⟨u, v, h1⟩ := h
  exact ⟨u * a + v * b, by linear_combination a * h1 - v * hab,
    by linear_combination b * h1 + u * hab⟩

end Sheaf

/-! ## The integers -/

/-- The point of the integers that belongs to a prime number. -/
def primePoint (p : Nat) (hp : p.Prime) : SpecPoint Int where
  vanishes := fun n => (p : Int) ∣ n
  zero := dvd_zero _
  one := fun h => hp.one_lt.ne' (Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 h))
  add := fun h h' => dvd_add h h'
  mul := (Nat.prime_iff_prime_int.1 hp).dvd_mul

/-- Different primes give different points. -/
theorem primePoint_injective {p q : Nat} (hp : p.Prime) (hq : q.Prime)
    (h : primePoint p hp = primePoint q hq) : p = q := by
  have h1 : (primePoint q hq).vanishes p := h ▸ dvd_refl (p : Int)
  exact ((Nat.prime_dvd_prime_iff_eq hq hp).1 (Int.natCast_dvd_natCast.1 h1)).symm

/-- The multiples of 4 are the vanishing elements of no point. -/
theorem four_not_point : ¬ ∃ p : SpecPoint Int, ∀ n, p.vanishes n ↔ (4 : Int) ∣ n := by
  rintro ⟨p, h⟩
  have h1 : p.vanishes (2 * 2) := (h _).2 (by decide)
  have h2 : ¬ p.vanishes 2 := fun h' => absurd ((h 2).1 h') (by decide)
  exact (p.mul.1 h1).elim h2 h2

/-- The sets `D(2)` and `D(4)` don't cover, and the fractions 1/2 and 2/4 agree on the
intersection, but come from no integer. -/
theorem no_gluing_without_cover : (1 : Int) * 4 = 2 * 2 ∧ ¬ ∃ s : Int, 2 * s = 1 ∧ 4 * s = 2 := by
  refine ⟨rfl, ?_⟩
  rintro ⟨s, h, -⟩
  omega

end AlgebraicGeometry
end ComputationalPaths
