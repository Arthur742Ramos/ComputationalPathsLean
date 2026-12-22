/-
# Hopkins-Smith Periodicity Theorem

This module records the numerical part of the Hopkins-Smith periodicity theorem,
of the thick subcategory theorem for finite p-local spectra, and of the Bousfield
classes of the Morava K-theories.

The spectra themselves are only names here.  What is formalized is what the
theorems say about degrees and types:

- a `v_n`-self-map has a degree divisible by `|v_n| = 2(p^n - 1)`, and two of them
  have iterates of equal degree;
- a thick subcategory is determined by the types of the complexes in it, and a
  set of types that is closed upwards is `{k | n ≤ k}` for one `n`, or empty;
- `K(n)` vanishes exactly on the complexes of type greater than `n`, so different
  heights give different classes.

## Key Results

- `vnDegree_strictMono`: the degrees `|v_n|` grow with `n`
- `VnSelfMap.commonIterate`: two `v_n`-self-maps have iterates of equal degree
- `no_v1_self_map_of_degree_three`: at the prime 2 no `v_1`-self-map has degree 3
- `moravaK_periodicity_lt`: `K(n)` and `K(m)` have different periods
- `ThickTypes.classification`: the numerical part of the thick subcategory theorem
- `moravaKBousfieldClass_ne`: `K(n)` and `K(m)` have different Bousfield classes

## References

- Hopkins-Smith, "Nilpotence and Stable Homotopy Theory II"
- Ravenel, "Nilpotence and Periodicity in Stable Homotopy Theory"
- Hovey-Palmieri-Strickland, "Axiomatic stable homotopy theory"
-/

import ComputationalPaths.Path.Homotopy.ChromaticHomotopy
import Mathlib.Data.Nat.Find

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace PeriodicityTheorem

open ChromaticHomotopy

universe u

/-! ## The degree of v_n -/

/-- The degree `|v_n| = 2(p^n - 1)`. -/
def vnDegree (p : Prime) (n : Nat) : Nat :=
  2 * (p.val ^ n - 1)

/-- The degrees of the `v_n` grow with `n`. -/
theorem vnDegree_strictMono (p : Prime) {n m : Nat} (h : n < m) :
    vnDegree p n < vnDegree p m := by
  have h1 : p.val ^ n < p.val ^ m := Nat.pow_lt_pow_right p.gt_one h
  have h2 : 0 < p.val ^ n := Nat.pow_pos p.val_pos
  unfold vnDegree
  omega

/-- For `n ≥ 1` the degree of `v_n` is positive. -/
theorem vnDegree_pos (p : Prime) {n : Nat} (hn : 0 < n) : 0 < vnDegree p n :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (vnDegree_strictMono p hn)

/-- The prime 2. -/
def primeTwo : Prime := ⟨2, by decide⟩

/-- At the prime 2 the first three degrees are 2, 6 and 14. -/
noncomputable def vnDegree_two_values :
    Path [vnDegree primeTwo 1, vnDegree primeTwo 2, vnDegree primeTwo 3] [2, 6, 14] :=
  Path.stepChain (by decide)

/-! ## v_n self-maps -/

/-- A `v_n`-self-map on a type-`n` finite p-local spectrum.  For `n ≥ 1` its degree
is positive, and it is a multiple of `|v_n|` because the map acts on `K(n)` as a
power of `v_n`.  A `v_0`-self-map is multiplication by a power of `p` and has degree
zero. -/
structure VnSelfMap (p : Prime) (n : Nat) (X : TypeNComplex p n) where
  /-- The underlying self-map. -/
  selfMap : X.carrier → X.carrier
  /-- The degree of the map. -/
  period : Nat
  /-- Above height zero the degree is positive. -/
  period_pos : 0 < n → 0 < period
  /-- The degree is a multiple of `|v_n|`. -/
  period_dvd : vnDegree p n ∣ period

namespace VnSelfMap

variable {p : Prime} {n : Nat} {X : TypeNComplex p n}

/-- A positive iterate of a `v_n`-self-map is a `v_n`-self-map. -/
def iterate (v : VnSelfMap p n X) (k : Nat) (hk : 0 < k) : VnSelfMap p n X where
  selfMap := iterateSelfMap v.selfMap k
  period := k * v.period
  period_pos := fun hn => Nat.mul_pos hk (v.period_pos hn)
  period_dvd := Nat.dvd_trans v.period_dvd (Nat.dvd_mul_left _ _)

/-- Uniqueness up to iteration, in degrees: two `v_n`-self-maps of the same complex
have positive iterates of equal degree. -/
noncomputable def commonIterate (v w : VnSelfMap p n X) (hn : 0 < n) :
    Path (v.iterate w.period (w.period_pos hn)).period
      (w.iterate v.period (v.period_pos hn)).period :=
  Path.stepChain (Nat.mul_comm w.period v.period)

/-- The degree of a `v_n`-self-map is at least `|v_n|` above height zero. -/
theorem vnDegree_le_period (v : VnSelfMap p n X) (hn : 0 < n) :
    vnDegree p n ≤ v.period :=
  Nat.le_of_dvd (v.period_pos hn) v.period_dvd

/-- At height zero the degree is zero. -/
theorem period_of_height_zero {X : TypeNComplex p 0} (v : VnSelfMap p 0 X) :
    v.period = 0 := by
  have h := v.period_dvd
  simpa [vnDegree] using h

end VnSelfMap

/-- At the prime 2 there is no `v_1`-self-map of degree 3. -/
theorem no_v1_self_map_of_degree_three (X : TypeNComplex.{u} primeTwo 1) :
    ¬ ∃ v : VnSelfMap primeTwo 1 X, v.period = 3 := by
  rintro ⟨v, hv⟩
  have h := v.period_dvd
  rw [hv] at h
  revert h
  decide

/-- Degree 8, the degree of Adams' self-map of the mod 2 Moore spectrum, is
allowed. -/
theorem adams_degree_allowed : vnDegree primeTwo 1 ∣ 8 := by
  decide

/-- The existence part of the Hopkins-Smith periodicity theorem: a choice of a
`v_n`-self-map on every type-`n` complex.  This is a hypothesis for the results
below, not something proved here. -/
structure HopkinsSmithPeriodicity.{u_1} (p : Prime) (n : Nat) where
  /-- A chosen `v_n`-self-map for every type-`n` complex. -/
  vnSelfMap : (X : TypeNComplex.{u_1} p n) → VnSelfMap p n X

/-- Two choices of self-maps agree in degree after iteration. -/
noncomputable def HopkinsSmithPeriodicity.choice_unique {p : Prime} {n : Nat}
    (H H' : HopkinsSmithPeriodicity.{u} p n) (hn : 0 < n) (X : TypeNComplex.{u} p n) :
    Path ((H.vnSelfMap X).iterate (H'.vnSelfMap X).period
        ((H'.vnSelfMap X).period_pos hn)).period
      ((H'.vnSelfMap X).iterate (H.vnSelfMap X).period
        ((H.vnSelfMap X).period_pos hn)).period :=
  (H.vnSelfMap X).commonIterate (H'.vnSelfMap X) hn

/-! ## Periods of the Morava K-theories -/

/-- Above height zero the period of `K(n)` is `|v_n|`. -/
noncomputable def moravaK_periodicity {p : Prime} {n : Nat} (K : MoravaKTheory p n)
    (hn : 0 < n) : Path K.periodicity (vnDegree p n) :=
  Path.stepChain (K.period_formula.resolve_right (Nat.pos_iff_ne_zero.mp hn))

/-- Different positive heights give different periods. -/
theorem moravaK_periodicity_lt {p : Prime} {n m : Nat} (K : MoravaKTheory p n)
    (K' : MoravaKTheory p m) (hn : 0 < n) (h : n < m) :
    K.periodicity < K'.periodicity := by
  rw [(moravaK_periodicity K hn).toEq,
    (moravaK_periodicity K' (Nat.lt_trans hn h)).toEq]
  exact vnDegree_strictMono p h

/-! ## The thick subcategory theorem, in types -/

/-- The types of the finite complexes in a thick subcategory.  If a thick
subcategory contains a complex of type `k`, it contains every complex of type
`m ≥ k`: that is the content of the nilpotence theorem, taken as a hypothesis. -/
structure ThickTypes where
  /-- The types that occur. -/
  mem : Nat → Prop
  /-- Closed upwards. -/
  up_closed : ∀ {k m : Nat}, mem k → k ≤ m → mem m

namespace ThickTypes

/-- The types of the complexes in `C_n`. -/
def atLeast (n : Nat) : ThickTypes where
  mem := fun k => n ≤ k
  up_closed := fun h h' => Nat.le_trans h h'

/-- A thick subcategory with a nonzero object is `C_n` for some `n`. -/
theorem classification (S : ThickTypes) :
    (∀ k, ¬ S.mem k) ∨ ∃ n, ∀ k, S.mem k ↔ (atLeast n).mem k := by
  classical
  by_cases h : ∃ k, S.mem k
  · refine Or.inr ⟨Nat.find h, fun k => ⟨fun hk => Nat.find_min' h hk, fun hk => ?_⟩⟩
    exact S.up_closed (Nat.find_spec h) hk
  · exact Or.inl (fun k hk => h ⟨k, hk⟩)

/-- The height is determined: `C_n = C_m` only if `n = m`. -/
theorem height_unique {n m : Nat}
    (h : ∀ k, (atLeast n).mem k ↔ (atLeast m).mem k) : n = m :=
  Nat.le_antisymm ((h m).2 (Nat.le_refl m)) ((h n).1 (Nat.le_refl n))

/-- `height_unique` as a computational path. -/
noncomputable def heightPath {n m : Nat}
    (h : ∀ k, (atLeast n).mem k ↔ (atLeast m).mem k) : Path n m :=
  Path.stepChain (height_unique h)

/-- The subcategories `C_n` are nested, and each inclusion is strict. -/
theorem atLeast_strict (n : Nat) :
    (∀ k, (atLeast (n + 1)).mem k → (atLeast n).mem k) ∧
      (atLeast n).mem n ∧ ¬ (atLeast (n + 1)).mem n :=
  ⟨fun _ hk => Nat.le_of_succ_le hk, Nat.le_refl n, Nat.not_succ_le_self n⟩

end ThickTypes

/-! ## Bousfield classes of K(n) -/

/-- A Bousfield class, seen on finite p-local complexes: which types it makes
acyclic. -/
structure BousfieldClass where
  /-- The types of the acyclic complexes. -/
  acyclic : Nat → Prop

/-- The Bousfield class of a Morava K-theory. -/
structure MoravaKBousfieldClass.{u_1, u_2} (p : Prime) (n : Nat) where
  /-- The Morava K-theory. -/
  theory : MoravaKTheory.{u_1, u_2} p n
  /-- The associated Bousfield class. -/
  bousfield : BousfieldClass
  /-- `K(n)` vanishes on a finite complex exactly when its type is greater than
  `n`. -/
  detects_acyclics : ∀ k, bousfield.acyclic k ↔ n < k

/-- The Bousfield class of a given Morava K-theory. -/
def moravaKBousfieldClass {p : Prime} {n : Nat} (K : MoravaKTheory p n) :
    MoravaKBousfieldClass p n where
  theory := K
  bousfield := ⟨fun k => n < k⟩
  detects_acyclics := fun _ => Iff.rfl

/-- Different heights give different Bousfield classes. -/
theorem moravaKBousfieldClass_ne {p : Prime} {n m : Nat}
    (M : MoravaKBousfieldClass p n) (M' : MoravaKBousfieldClass p m) (h : n < m) :
    M.bousfield ≠ M'.bousfield := by
  intro he
  have h1 : M.bousfield.acyclic m := (M.detects_acyclics m).2 h
  rw [he] at h1
  exact Nat.lt_irrefl m ((M'.detects_acyclics m).1 h1)

/-- The Bousfield classes of all the Morava K-theories at a prime. -/
structure BousfieldClassFiltration.{u_1, u_2} (p : Prime) where
  /-- The `K(n)` Bousfield class at each height. -/
  classOf : (n : Nat) → MoravaKBousfieldClass.{u_1, u_2} p n

namespace BousfieldClassFiltration

variable {p : Prime} (B : BousfieldClassFiltration p)

/-- `K(n + 1)`-acyclic finite complexes are `K(n)`-acyclic. -/
theorem nested (n k : Nat) (h : (B.classOf (n + 1)).bousfield.acyclic k) :
    (B.classOf n).bousfield.acyclic k :=
  ((B.classOf n).detects_acyclics k).2
    (Nat.lt_trans (Nat.lt_succ_self n) (((B.classOf (n + 1)).detects_acyclics k).1 h))

/-- No finite complex of finite type is acyclic for every `K(n)`. -/
theorem conservative (k : Nat) :
    ¬ ∀ n, (B.classOf n).bousfield.acyclic k :=
  fun h => Nat.lt_irrefl k (((B.classOf k).detects_acyclics k).1 (h k))

end BousfieldClassFiltration

end PeriodicityTheorem
end Homotopy
end Path
end ComputationalPaths
