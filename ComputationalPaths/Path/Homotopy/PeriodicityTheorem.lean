/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.ChromaticHomotopy
import Mathlib.Data.Nat.Find

/-!
# Hopkins-Smith Periodicity Theorem

This module records the numerical part of the Hopkins-Smith periodicity theorem,
of the thick subcategory theorem for finite p-local spectra, and of the Bousfield
classes of the Morava K-theories.

Finite spectra are not constructed here.  The complexes and their maps come from a given
category of spectra (`SpectraWithMaps` in `ChromaticHomotopy`), where the condition on a
`v_n`-self-map to be an isomorphism on `K(n)` and nilpotent on the other `K(m)` is `IsVnSelfMap`.
What is proved in this file is what the theorems say about degrees and types:

- some iterate of a `v_n`-self-map acts on `K(n)` as a power of `v_n`, so the degree
  of that iterate is divisible by `|v_n| = 2(p^n - 1)`; the degree of the map itself
  need not be;
- a thick subcategory is determined by the types of the complexes in it, and a
  set of types that is closed upwards is `{k | n ≤ k}` for one `n`, or empty;
- `K(n)` vanishes exactly on the complexes of type greater than `n`, so different
  heights give different classes.

## Key Results

- `vnDegree_strictMono`: the degrees `|v_n|` grow with `n`
- `VnSelfMap.vnDegree_dvd_scalarIterate`: a chosen iterate has degree divisible by
  `|v_n|`
- `VnSelfMap.commonIterate`: two positive degrees have a common multiple.  This is
  arithmetic; that the iterated maps agree, as Hopkins and Smith prove, is not shown
  here
- `no_v1_self_map_of_degree_three`: at the prime 2 no map of degree 3 acts on `K(1)`
  as a power of `v_1`
- `degreeThreeSelfMap`: a `v_1`-self-map may have degree 3 when only its eighth
  iterate acts as a power of `v_1`
- `typeHopkinsSmith`: `v_n`-self-maps in the model `typeMaps`
- `identity_not_vnSelfMap`: the identity is not a `v_n`-self-map
- `moravaK_periodicity_lt`: `K(n)` and `K(m)` have different periods
- `ThickTypes.classification`: the numerical part of the thick subcategory theorem
- `moravaKBousfieldClass_ne`: `K(n)` and `K(m)` have different Bousfield classes

## References

- Hopkins-Smith, "Nilpotence and Stable Homotopy Theory II"
- Ravenel, "Nilpotence and Periodicity in Stable Homotopy Theory"
- Hovey-Palmieri-Strickland, "Axiomatic stable homotopy theory"
-/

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
def primeTwo : Prime := ⟨2, Nat.prime_two⟩

/-- At the prime 2 the first three degrees are 2, 6 and 14. -/
noncomputable def vnDegree_two_values :
    Path [vnDegree primeTwo 1, vnDegree primeTwo 2, vnDegree primeTwo 3] [2, 6, 14] :=
  Path.stepChain (by decide)

/-! ## v_n self-maps -/

/-- The recorded data of a `v_n`-self-map on a type-`n` finite p-local spectrum: a
map, its degree, and an iterate that acts on `K(n)` as a power of `v_n`.

A `v_n`-self-map induces an isomorphism on `K(n)`, and only some iterate of it has to
act as a power of `v_n`.  So `|v_n|` divides the degree of that iterate, not always
the degree of the map.  For `n ≥ 1` the degree is positive; a `v_0`-self-map, such as
multiplication by `p`, has degree zero, and of its action only the degree is recorded.  The
category of spectra sets `v_n = 1`, so there a power of `v_n` acts as the identity matrix.  That
`|v_n|` divides the degree of the iterate comes from the grading of `K(n)_*`, which the category
does not have, and is a field. -/
structure VnSelfMap (p : Prime) (n : Nat) (X : TypeNComplex p n) where
  /-- The underlying self-map. -/
  selfMap : X.spectra.Hom X.spectrum X.spectrum
  /-- The degree of the map. -/
  period : Nat
  /-- It is the degree in the category of spectra. -/
  period_eq : X.spectra.degree selfMap = period
  /-- Above height zero the map is a `v_n`-self-map: an isomorphism on `K(n)`, and nilpotent on
  the other Morava K-theories. -/
  isVn : 0 < n → IsVnSelfMap X.spectra n selfMap
  /-- The number of iterations after which the map acts as a power of `v_n`. -/
  scalarPower : Nat
  /-- At least one iteration is taken. -/
  scalarPower_pos : 0 < scalarPower
  /-- Above height zero that iterate acts as the identity, where `v_n = 1`. -/
  scalar_act : 0 < n → X.spectra.act n selfMap ^ scalarPower = 1
  /-- The degree of that iterate is a multiple of `|v_n|`. -/
  period_dvd : vnDegree p n ∣ scalarPower * period

namespace VnSelfMap

variable {p : Prime} {n : Nat} {X : TypeNComplex p n}

/-- Above height zero the degree is positive. -/
theorem period_pos (v : VnSelfMap p n X) (hn : 0 < n) : 0 < v.period :=
  v.period_eq ▸ (v.isVn hn).degree_pos

/-- A positive iterate of a `v_n`-self-map is an isomorphism on `K(n)` and nilpotent on the
others. -/
theorem isVn_iterate {S : SpectraWithMaps p} {Y : S.Obj} {f : S.Hom Y Y} (h : IsVnSelfMap S n f)
    (k : Nat) (hk : 0 < k) : IsVnSelfMap S n (S.iterate f k) where
  degree_pos := by
    rw [S.degree_iterate]
    exact Nat.mul_pos hk h.degree_pos
  iso := by
    rw [S.act_iterate]
    exact h.iso.pow k
  nilpotent := fun m hm => by
    obtain ⟨j, hj⟩ := h.nilpotent m hm
    refine ⟨j, ?_⟩
    rw [S.act_iterate, ← pow_mul, Nat.mul_comm, pow_mul, hj, zero_pow (Nat.pos_iff_ne_zero.1 hk)]

/-- A positive iterate of a `v_n`-self-map is a `v_n`-self-map. -/
def iterate (v : VnSelfMap p n X) (k : Nat) (hk : 0 < k) : VnSelfMap p n X where
  selfMap := X.spectra.iterate v.selfMap k
  period := k * v.period
  period_eq := by rw [X.spectra.degree_iterate, v.period_eq]
  isVn := fun hn => isVn_iterate (v.isVn hn) k hk
  scalarPower := v.scalarPower
  scalarPower_pos := v.scalarPower_pos
  scalar_act := fun hn => by
    rw [X.spectra.act_iterate, ← pow_mul, Nat.mul_comm, pow_mul, v.scalar_act hn, one_pow]
  period_dvd := by
    rw [Nat.mul_left_comm]
    exact Nat.dvd_trans v.period_dvd (Nat.dvd_mul_left _ _)

/-- The iterate that acts on `K(n)` as a power of `v_n`. -/
def scalarIterate (v : VnSelfMap p n X) : VnSelfMap p n X where
  selfMap := X.spectra.iterate v.selfMap v.scalarPower
  period := v.scalarPower * v.period
  period_eq := by rw [X.spectra.degree_iterate, v.period_eq]
  isVn := fun hn => isVn_iterate (v.isVn hn) v.scalarPower v.scalarPower_pos
  scalarPower := 1
  scalarPower_pos := Nat.zero_lt_one
  scalar_act := fun hn => by rw [pow_one, X.spectra.act_iterate, v.scalar_act hn]
  period_dvd := by
    rw [Nat.one_mul]
    exact v.period_dvd

/-- The degree of a map that itself acts as a power of `v_n` is a multiple of
`|v_n|`. -/
theorem vnDegree_dvd_period (v : VnSelfMap p n X) (hv : v.scalarPower = 1) :
    vnDegree p n ∣ v.period := by
  have h := v.period_dvd
  rwa [hv, Nat.one_mul] at h

/-- So `|v_n|` divides the degree of the chosen iterate of any `v_n`-self-map. -/
theorem vnDegree_dvd_scalarIterate (v : VnSelfMap p n X) :
    vnDegree p n ∣ v.scalarIterate.period :=
  v.scalarIterate.vnDegree_dvd_period rfl

/-- Iterating each of two `v_n`-self-maps as often as the degree of the other gives
equal degrees.  This is only commutativity of multiplication: it does not say that
the iterated maps agree, which is the uniqueness part of the Hopkins-Smith theorem. -/
noncomputable def commonIterate (v w : VnSelfMap p n X) (hn : 0 < n) :
    Path (v.iterate w.period (w.period_pos hn)).period
      (w.iterate v.period (v.period_pos hn)).period :=
  Path.stepChain (Nat.mul_comm w.period v.period)

/-- Above height zero, a map that itself acts as a power of `v_n` has degree at least
`|v_n|`. -/
theorem vnDegree_le_period (v : VnSelfMap p n X) (hv : v.scalarPower = 1)
    (hn : 0 < n) : vnDegree p n ≤ v.period :=
  Nat.le_of_dvd (v.period_pos hn) (v.vnDegree_dvd_period hv)

/-- At height zero the degree is zero. -/
theorem period_of_height_zero {X : TypeNComplex p 0} (v : VnSelfMap p 0 X) :
    v.period = 0 := by
  have h0 : vnDegree p 0 = 0 := by simp [vnDegree]
  have h := v.period_dvd
  rw [h0] at h
  rcases Nat.mul_eq_zero.mp (Nat.eq_zero_of_zero_dvd h) with h1 | h1
  · exact absurd h1 (Nat.pos_iff_ne_zero.mp v.scalarPower_pos)
  · exact h1

end VnSelfMap

/-- At the prime 2 there is no self-map of degree 3 that itself acts on `K(1)` as a
power of `v_1`. -/
theorem no_v1_self_map_of_degree_three (X : TypeNComplex.{u} primeTwo 1) :
    ¬ ∃ v : VnSelfMap primeTwo 1 X, v.scalarPower = 1 ∧ v.period = 3 := by
  rintro ⟨v, hs, hv⟩
  have h := v.vnDegree_dvd_period hs
  rw [hv] at h
  revert h
  decide

/-- Without that condition degree 3 is allowed.  On the wedge of the suspensions
`Σ^(3i) M` of the mod 2 Moore spectrum `M`, for `0 ≤ i < 8`, the cyclic shift, with the
cube of Adams' map of degree 8 where it wraps around, is a `v_1`-self-map of degree 3.
Its eighth iterate has degree 24 and acts as a power of `v_1`.  This is for a given map with
these properties; the wedge is not constructed. -/
def degreeThreeSelfMap (X : TypeNComplex.{u} primeTwo 1)
    (f : X.spectra.Hom X.spectrum X.spectrum) (hf : IsVnSelfMap X.spectra 1 f)
    (hd : X.spectra.degree f = 3) (h8 : X.spectra.act 1 f ^ 8 = 1) :
    VnSelfMap primeTwo 1 X where
  selfMap := f
  period := 3
  period_eq := hd
  isVn := fun _ => hf
  scalarPower := 8
  scalarPower_pos := by decide
  scalar_act := fun _ => h8
  period_dvd := by decide

/-- Degree 8, the degree of Adams' self-map of the mod 2 Moore spectrum, is
allowed. -/
theorem adams_degree_allowed : vnDegree primeTwo 1 ∣ 8 := by
  decide

/-- The self-map of the object of type `n` in the model `typeMaps`, of degree `|v_n|`. -/
noncomputable def typeVnSelfMap (p : Prime) (n : Nat) (hn : 0 < n) :
    VnSelfMap p n (typeComplex p n) where
  selfMap := (typePeriodicity p n hn).vnMap
  period := vnDegree p n
  period_eq := rfl
  isVn := fun _ => (typePeriodicity p n hn).induces_iso
  scalarPower := 1
  scalarPower_pos := Nat.zero_lt_one
  scalar_act := fun _ => by
    rw [pow_one]
    exact if_pos rfl
  period_dvd := ⟨1, by rw [Nat.one_mul, Nat.mul_one]⟩

/-- The identity is not a `v_n`-self-map, because its degree is zero. -/
theorem identity_not_vnSelfMap (X : TypeNComplex.{u} p n) (hn : 0 < n) :
    ¬ ∃ v : VnSelfMap p n X, v.selfMap = X.spectra.id X.spectrum := by
  rintro ⟨v, hv⟩
  have h := v.period_pos hn
  rw [← v.period_eq, hv, X.spectra.degree_id] at h
  exact Nat.lt_irrefl 0 h

/-- The data that the existence part of the Hopkins-Smith periodicity theorem
provides: a category of finite spectra, and a choice of a `v_n`-self-map on every type-`n`
complex in it.  The theorem itself is not proved here. -/
structure HopkinsSmithPeriodicity.{u_1} (p : Prime) (n : Nat) where
  /-- The category of finite spectra. -/
  spectra : SpectraWithMaps.{u_1} p
  /-- A chosen `v_n`-self-map for every type-`n` complex. -/
  vnSelfMap : (X : TypeNComplex.{u_1} p n) → X.spectra = spectra → VnSelfMap p n X

/-- For two choices of self-maps, the iterates in `VnSelfMap.commonIterate` have equal
degree.  Like that statement this is arithmetic of degrees: it does not say that the
iterated maps agree. -/
noncomputable def HopkinsSmithPeriodicity.choice_unique {p : Prime} {n : Nat}
    (H H' : HopkinsSmithPeriodicity.{u} p n) (hn : 0 < n) (X : TypeNComplex.{u} p n)
    (h : X.spectra = H.spectra) (h' : X.spectra = H'.spectra) :
    Path ((H.vnSelfMap X h).iterate (H'.vnSelfMap X h').period
        ((H'.vnSelfMap X h').period_pos hn)).period
      ((H'.vnSelfMap X h').iterate (H.vnSelfMap X h).period
        ((H.vnSelfMap X h).period_pos hn)).period :=
  (H.vnSelfMap X h).commonIterate (H'.vnSelfMap X h') hn

/-- In the model `typeMaps` there is a `v_n`-self-map on every complex of type `n > 0`. -/
noncomputable def typeHopkinsSmith (p : Prime) (n : Nat) (hn : 0 < n) :
    HopkinsSmithPeriodicity.{0} p n where
  spectra := typeMaps p
  vnSelfMap := fun X hX => by
    have h : X = typeComplex p n := by
      obtain ⟨S, x, h1, h2⟩ := X
      subst hX
      have hx : x = (some n : Option Nat) := by
        have h3 : Topology.ChromaticHomotopyPaths.typeDim n x ≠ 0 := h2
        cases x with
        | none => exact absurd rfl h3
        | some t =>
            have ht : t ≤ n := by
              by_contra h4
              exact h3 (if_neg h4)
            rcases Nat.lt_or_eq_of_le ht with h5 | h5
            · have h6 : (if t ≤ t then 1 else 0) = 0 := h1 t h5
              rw [if_pos (Nat.le_refl t)] at h6
              exact absurd h6 (by decide)
            · rw [h5]
      subst hx
      rfl
    exact h ▸ typeVnSelfMap p n hn

/-! ## Periods of the Morava K-theories -/

/-- Above height zero the period of `K(n)` is `|v_n|`. -/
noncomputable def moravaK_periodicity {p : Prime} {n : Nat} (K : MoravaKTheory p n)
    (_hn : 0 < n) : Path K.periodicity (vnDegree p n) :=
  Path.stepChain (K.period_formula)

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

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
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

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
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
