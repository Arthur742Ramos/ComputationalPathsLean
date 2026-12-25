/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.HomologicalAlgebra
import ComputationalPaths.Path.Homotopy.StableHomotopy
import ComputationalPaths.Path.Homotopy.GeneralizedCohomology
import ComputationalPaths.Path.Topology.ChromaticHomotopy
import Mathlib.Data.Matrix.Mul
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Field.Rat

/-!
# Chromatic Homotopy Theory

Morava K-theories, chromatic height, thick subcategories, nilpotent and periodic self-maps, and
towers of localizations.

Finite spectra are not constructed here.  The notions are stated for a given category of finite
`p`-local spectra with the dimensions of its Morava K-theories (`FiniteSpectra`, from
`Topology.ChromaticHomotopy`) and, where maps are needed, with maps and their action on
`K(n)`-homology (`SpectraWithMaps`).  The theorems of Hopkins and Smith are stated as conditions
on such a category.  They are proved for one small category, `typeMaps`, in which an object is a
type `t ≤ ∞` and a map is a degree with its action on K-theory, and not for finite spectra.

## Key Results

| Definition | Description |
|------------|-------------|
| `MoravaKTheory` | a cohomology theory with the coefficient groups of K(n) |
| `moravaCell` | K(n) on wedges of spheres |
| `ChromaticHeight`, `TypeNComplex` | the first height at which `K(n)`-homology is not zero |
| `ChromaticFiltration`, `typeFiltration` | the filtration by type |
| `ThickSubcategory`, `thickCN` | thick subcategories, and `C_n` as an example |
| `ThickSubcategoryClassification` | statement of the thick subcategory theorem |
| `NilpotenceData`, `NilpotenceTheorem` | nilpotent self-maps, and detection by all `K(n)` |
| `PeriodicityData` | a `v_n`-self-map, unique up to iteration |
| `ChromaticConvergence` | a tower whose limit is the given object |
| `MonochromaticLayer` | the fibre of `L_n X → L_{n-1} X` |

## References

- Ravenel, "Nilpotence and Periodicity in Stable Homotopy Theory"
- Hopkins–Smith, "Nilpotence and Stable Homotopy Theory II"
- Lurie, "Chromatic Homotopy Theory" (lecture notes)
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace ChromaticHomotopy

open SuspensionLoop
open GeneralizedCohomology
open Topology.ChromaticHomotopyPaths (FiniteSpectra typeModel typeDim)

universe u v

/-! ## Reusable computational certificates -/

/-- A path from an object to itself with a rewrite of its composite with the constant path. It
exists for every `x`, so it is evidence for nothing about `x`. -/
structure SelfPathCertificate {A : Type u} (x : A) where
  witness : Path x x
  coherence : RwEq (Path.trans witness (Path.refl x)) witness

/-- Canonical self-path certificate with a non-empty step trace. -/
noncomputable def selfPathCertificate {A : Type u} (x : A) : SelfPathCertificate x where
  witness := Path.ofEq (rfl : x = x)
  coherence := rweq_cmpA_refl_right (Path.ofEq (rfl : x = x))

/-- Iterate a self-map a specified number of times. -/
def iterateSelfMap {A : Type u} (f : A → A) : Nat → A → A
  | 0 => fun x => x
  | Nat.succ k => fun x => iterateSelfMap f k (f x)

/-! ## Primes and residue fields -/

/-- A prime number. -/
structure Prime where
  /-- The number. -/
  val : Nat
  /-- It is prime. -/
  isPrime : Nat.Prime val

/-- A prime is greater than one. -/
theorem Prime.gt_one (p : Prime) : p.val > 1 :=
  p.isPrime.one_lt

instance (p : Prime) : Fact (Nat.Prime p.val) := ⟨p.isPrime⟩

/-- Four is not a prime. -/
theorem four_not_prime : ¬ ∃ p : Prime, p.val = 4 := by
  rintro ⟨⟨_, h⟩, rfl⟩
  exact absurd h (by decide)

/-- The field over which `K(n)`-homology is a vector space once its grading is forgotten:
`K(n)_* / (v_n - 1) = 𝔽_p` for `n > 0`, and `K(0)_* = ℚ`. -/
def residueField (p : Prime) : Nat → Type
  | 0 => ℚ
  | _ + 1 => ZMod p.val

noncomputable instance (p : Prime) : (n : Nat) → Field (residueField p n)
  | 0 => inferInstanceAs (Field ℚ)
  | _ + 1 => inferInstanceAs (Field (ZMod p.val))

/-! ## Morava K-theories -/

/-- The coefficients of `E` are `A` in the degrees divisible by `d`, and zero in the others.  The
coefficients are the values on the zero sphere `S0`. -/
structure PeriodicCoefficients {C : SpaceModel.{u}} (E : ReducedCohomologyTheory.{v, u} C)
    (S0 : C.Obj) (A : Type) [AddCommGroup A] (d : Nat) where
  /-- The value of a class in a degree divisible by `d`. -/
  value : ∀ k, d ∣ k → E.cohomology k S0 → A
  /-- Values are additive. -/
  value_add : ∀ k h x y, Path (value k h (E.add k S0 x y)) (value k h x + value k h y)
  /-- A class is determined by its value. -/
  value_injective : ∀ k h x y, value k h x = value k h y → x = y
  /-- All values occur. -/
  value_surjective : ∀ k h a, ∃ x, value k h x = a
  /-- The other degrees are zero. -/
  vanish : ∀ k, ¬ d ∣ k → ∀ x, x = E.zero k S0

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- Morava K-theory K(n) at a prime p: a cohomology theory with the coefficient groups of
`K(n)`, where `K(n)_* = 𝔽_p[v_n, v_n⁻¹]` for `n > 0` and `K(0)_* = ℚ`.

The products are not recorded.  Nothing here says that a theory with these coefficients is unique.
The theory lives on a given model of spaces, because on bare pointed types every theory is
zero. -/
structure MoravaKTheory.{u_1, u_2} (p : Prime) (n : Nat) where
  /-- The model of spaces. -/
  space : SpaceModel.{u_1}
  /-- K(n) as a reduced cohomology theory. -/
  theory : ReducedCohomologyTheory.{u_2, u_1} space
  /-- The zero sphere. -/
  sphereZero : space.Obj
  /-- The degree of `v_n`. -/
  periodicity : Nat
  /-- It is `2(p^n - 1)`, which is 0 for `n = 0`. -/
  period_formula : periodicity = 2 * (p.val ^ n - 1)
  /-- The coefficients are one-dimensional over the residue field in each degree divisible by
  that of `v_n`, and zero otherwise. -/
  coefficients : PeriodicCoefficients theory sphereZero (residueField p n) periodicity

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- K(0) is rational cohomology: the coefficients are `ℚ` in degree 0. -/
structure MoravaKZero.{u_1, u_2} (p : Prime) where
  /-- The model of spaces. -/
  space : SpaceModel.{u_1}
  /-- The theory. -/
  theory : ReducedCohomologyTheory.{u_2, u_1} space
  /-- The zero sphere. -/
  sphereZero : space.Obj
  /-- The dimension axiom with coefficients `ℚ`. -/
  isRational : PeriodicCoefficients theory sphereZero ℚ 0

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- K(∞) is mod-p cohomology: the coefficients are `𝔽_p` in degree 0. -/
structure MoravaKInfinity.{u_1, u_2} (p : Prime) where
  /-- The model of spaces. -/
  space : SpaceModel.{u_1}
  /-- The theory. -/
  theory : ReducedCohomologyTheory.{u_2, u_1} space
  /-- The zero sphere. -/
  sphereZero : space.Obj
  /-- The dimension axiom with coefficients `𝔽_p`. -/
  isModP : PeriodicCoefficients theory sphereZero (ZMod p.val) 0

/-- Congruence of degrees is stable under suspension. -/
theorem modEq_succ (d n m : Nat) : (n + 1) % d = (m + 1) % d ↔ n % d = m % d := by
  constructor
  · intro h
    exact Nat.ModEq.add_right_cancel' 1 h
  · intro h
    exact Nat.ModEq.add_right 1 h

/-- The `d`-periodic theory on wedges of spheres with coefficients `A`. -/
noncomputable abbrev periodicCell (A : Type) [AddCommGroup A] (d : Nat) :
    ReducedCohomologyTheory.{0, 0} cellWedges.{0} :=
  cellCohomology A (fun n m => n % d = m % d) (modEq_succ d)

/-- Its coefficients. -/
noncomputable def periodicCell_coefficients (A : Type) [AddCommGroup A] (d : Nat) :
    PeriodicCoefficients (periodicCell A d) (sphereCells 0) A d where
  value := fun _ _ φ => φ.1 0 ⟨true, fun _ => rfl⟩
  value_add := fun _ _ _ _ => Path.refl _
  value_injective := fun k h x y hxy => by
    have hk : k % d = 0 % d := (Nat.mod_eq_zero_of_dvd h).trans (Nat.zero_mod d).symm
    let e := cellCohomology_sphere A (fun n m => n % d = m % d) (modEq_succ d) k 0 hk
    have he : e.toFun x = e.toFun y := _root_.congrArg ULift.up hxy
    exact (e.left_inv x).toEq.symm.trans
      ((_root_.congrArg e.invFun he).trans (e.left_inv y).toEq)
  value_surjective := fun k h a =>
    ⟨sphereClass A (fun n m => n % d = m % d) k 0
      ((Nat.mod_eq_zero_of_dvd h).trans (Nat.zero_mod d).symm) a, rfl⟩
  vanish := fun k h x => cellCohomology_sphere_zero A _ (modEq_succ d) k 0
    (fun h' => h (Nat.dvd_of_mod_eq_zero (h'.trans (Nat.zero_mod d)))) x

/-- `K(n)` on wedges of spheres. -/
noncomputable def moravaCell (p : Prime) (n : Nat) : MoravaKTheory.{0, 0} p n where
  space := cellWedges
  theory := periodicCell (residueField p n) (2 * (p.val ^ n - 1))
  sphereZero := sphereCells 0
  periodicity := 2 * (p.val ^ n - 1)
  period_formula := rfl
  coefficients := periodicCell_coefficients _ _

/-- Rational cohomology on wedges of spheres. -/
noncomputable def rationalCell (p : Prime) : MoravaKZero.{0, 0} p where
  space := cellWedges
  theory := periodicCell ℚ 0
  sphereZero := sphereCells 0
  isRational := periodicCell_coefficients _ _

/-- Mod `p` cohomology on wedges of spheres. -/
noncomputable def modPCell (p : Prime) : MoravaKInfinity.{0, 0} p where
  space := cellWedges
  theory := periodicCell (ZMod p.val) 0
  sphereZero := sphereCells 0
  isModP := periodicCell_coefficients _ _

/-- A Morava K-theory is not zero.  In particular its model of spaces is not that of bare pointed
types, where all theories are zero. -/
theorem MoravaKTheory.sphere_ne_zero {p : Prime} {n : Nat} (K : MoravaKTheory.{u, v} p n) :
    ∃ x : K.theory.cohomology 0 K.sphereZero, x ≠ K.theory.zero 0 K.sphereZero := by
  obtain ⟨x, hx⟩ := K.coefficients.value_surjective 0 (Nat.dvd_zero _) 1
  refine ⟨x, fun h => ?_⟩
  have h1 := (K.coefficients.value_add 0 (Nat.dvd_zero _) x x).toEq
  rw [h, (K.theory.zero_add _ _ _).toEq, ← h, hx] at h1
  exact one_ne_zero (left_eq_add.1 h1)

/-! ## Chromatic height -/

/-- An object of a category of finite `p`-local spectra, with its chromatic height (or type): the
smallest `n` with `K(n)_* X ≠ 0`.

The prime is only a label: `FiniteSpectra` has the numbers `dim K(n)_* X` and no primes. -/
structure ChromaticHeight (p : Prime) where
  /-- The category of finite spectra. -/
  spectra : FiniteSpectra.{u}
  /-- A finite spectrum. -/
  spectrum : spectra.Obj
  /-- The height. -/
  height : Nat
  /-- `K(height)_* X ≠ 0`. -/
  nontrivial : spectra.dim height spectrum ≠ 0
  /-- `K(m)_* X = 0` for `m < height`. -/
  vanishing_below : ∀ m, m < height → spectra.dim m spectrum = 0

/-- The height is determined by the spectrum. -/
theorem ChromaticHeight.height_unique {p : Prime} (X Y : ChromaticHeight.{u} p)
    (hS : X.spectra = Y.spectra) (hX : HEq X.spectrum Y.spectrum) : X.height = Y.height := by
  obtain ⟨S, x, n, h1, h2⟩ := X
  obtain ⟨T, y, m, h3, h4⟩ := Y
  cases hS
  cases hX
  show n = m
  rcases Nat.lt_trichotomy n m with h | h | h
  · exact absurd (h4 n h) h1
  · exact h
  · exact absurd (h2 m h) h3

/-- In `typeModel` the object of type `n` has height `n`. -/
def heightOfType (p : Prime) (n : Nat) : ChromaticHeight.{0} p where
  spectra := typeModel
  spectrum := some n
  height := n
  nontrivial := by
    show (if n ≤ n then 1 else 0) ≠ 0
    rw [if_pos (Nat.le_refl n)]
    decide
  vanishing_below := fun _ hm => if_neg (Nat.not_le_of_lt hm)

/-- Height 0: an object with nonzero rational homology. -/
def heightZero (p : Prime) : ChromaticHeight.{0} p :=
  heightOfType p 0

/-! ## Chromatic filtration -/

/-- The chromatic filtration of a category of finite `p`-local spectra: layer `n` consists of
the objects of type at least `n`, those with `K(m)_* X = 0` for all `m < n`. -/
structure ChromaticFiltration (p : Prime) where
  /-- The category of finite spectra. -/
  spectra : FiniteSpectra.{u}
  /-- The filtration layers. -/
  layer : Nat → spectra.Obj → Prop
  /-- Layer `n` consists of the objects of type at least `n`. -/
  layer_iff : ∀ n X, layer n X ↔ ∀ m, m < n → spectra.dim m X = 0

namespace ChromaticFiltration

variable {p : Prime} (F : ChromaticFiltration.{u} p)

/-- Layer 0 is everything. -/
theorem layer_zero_all (X : F.spectra.Obj) : F.layer 0 X :=
  (F.layer_iff 0 X).2 fun _ h => absurd h (Nat.not_lt_zero _)

/-- The layers decrease. -/
theorem inclusion (n : Nat) (X : F.spectra.Obj) (h : F.layer (n + 1) X) : F.layer n X :=
  (F.layer_iff n X).2 fun m hm => (F.layer_iff (n + 1) X).1 h m (Nat.lt_succ_of_lt hm)

/-- The objects in all layers have no homology at any height.  By the nilpotence theorem these
are the contractible finite spectra. -/
theorem intersection_trivial (X : F.spectra.Obj) (h : ∀ n, F.layer n X) (n : Nat) :
    F.spectra.dim n X = 0 :=
  (F.layer_iff (n + 1) X).1 (h (n + 1)) n (Nat.lt_succ_self n)

end ChromaticFiltration

/-- The filtration by type of any category of finite spectra. -/
def typeFiltration (p : Prime) (S : FiniteSpectra.{u}) : ChromaticFiltration.{u} p where
  spectra := S
  layer := fun n X => ∀ m, m < n → S.dim m X = 0
  layer_iff := fun _ _ => Iff.rfl

/-- The filtration of `typeModel`, whose objects are given by their type. -/
def trivialFiltration (p : Prime) : ChromaticFiltration.{0} p :=
  typeFiltration p typeModel

/-! ## Thick subcategories -/

/-- A thick subcategory of a category of finite `p`-local spectra: it contains the zero object, is
closed under retracts, and contains the third term of a cofibre sequence if it contains two. -/
abbrev ThickSubcategory (_p : Prime) (S : FiniteSpectra.{u}) :=
  Topology.ChromaticHomotopyPaths.ThickSubcategory S

/-- The thick subcategory C_n of spectra of type ≥ n. -/
def thickCN (p : Prime) (S : FiniteSpectra.{u}) (n : Nat) : ThickSubcategory p S where
  mem := fun X => ∀ m, m < n → S.dim m X = 0
  mem_zero := fun m _ => S.dim_zero m
  closed_cofib := fun h => ⟨
    fun h1 h2 m hm => by have := S.dim_cofib m h; have := h1 m hm; have := h2 m hm; omega,
    fun h1 h2 m hm => by have := S.dim_cofib m h; have := h1 m hm; have := h2 m hm; omega,
    fun h1 h2 m hm => by have := S.dim_cofib m h; have := h1 m hm; have := h2 m hm; omega⟩
  closed_retract := fun h hY m hm => by
    have := S.dim_retract m h
    have := hY m hm
    omega

/-- Membership in `C_n`, where `none` stands for `n = ∞`. -/
def InCN (S : FiniteSpectra.{u}) : Option Nat → S.Obj → Prop
  | some n, X => ∀ m, m < n → S.dim m X = 0
  | none, X => ∀ m, S.dim m X = 0

/-- Hopkins–Smith thick subcategory theorem, as a statement about a category of finite `p`-local
spectra: every thick subcategory is `C_n` for some `n ≤ ∞`.  It is not proved for finite spectra
here; `typeModelThickClassification` is the case of a small model. -/
structure ThickSubcategoryClassification (p : Prime) (S : FiniteSpectra.{u}) where
  /-- The number `n` of each thick subcategory. -/
  classify : ThickSubcategory p S → Option Nat
  /-- The subcategory is `C_n`. -/
  wellDefined : ∀ C X, C.mem X ↔ InCN S (classify C) X

/-- In `typeModel` every thick subcategory is some `C_n`. -/
theorem typeModel_thick (p : Prime) (C : ThickSubcategory p typeModel) :
    ∃ o, ∀ X, C.mem X ↔ InCN typeModel o X := by
  classical
  by_cases h : ∃ X, ¬ C.mem X
  · obtain ⟨o, ho⟩ := Topology.ChromaticHomotopyPaths.typeModel_classified C h
    cases o with
    | none => exact ⟨none, ho⟩
    | some n =>
        refine ⟨some (n + 1), fun X => (ho X).trans ⟨fun hX m hm => ?_, fun hX => ?_⟩⟩
        · cases X with
          | none => rfl
          | some t =>
              have h1 : (if t ≤ n then 1 else 0) = 0 := hX
              show (if t ≤ m then 1 else 0) = 0
              by_cases ht : t ≤ n
              · rw [if_pos ht] at h1
                exact absurd h1 (by decide)
              · exact if_neg (by omega)
        · exact hX n (Nat.lt_succ_self n)
  · refine ⟨some 0, fun X => ⟨fun _ m hm => absurd hm (Nat.not_lt_zero m), fun _ => ?_⟩⟩
    by_contra hX
    exact h ⟨X, hX⟩

/-- The thick subcategory theorem for `typeModel`. -/
noncomputable def typeModelThickClassification (p : Prime) :
    ThickSubcategoryClassification p typeModel where
  classify := fun C => Classical.choose (typeModel_thick p C)
  wellDefined := fun C => Classical.choose_spec (typeModel_thick p C)

/-! ## Spectra with maps -/

/-- A category of finite `p`-local spectra with maps of all degrees `k ≥ 0` and their action on
Morava K-theory.

A map of degree `k` from `X` to `Y` is a map `Σᵏ X → Y`.  Setting `v_n = 1` turns `K(n)_* X` into a
vector space over `residueField p n` of dimension `dim n X`, and `act n f` is the matrix of `f`
for chosen bases. -/
structure SpectraWithMaps (p : Prime) extends FiniteSpectra.{u} where
  /-- Homotopy classes of maps of any degree. -/
  Hom : Obj → Obj → Type u
  /-- The degree of a map. -/
  degree : {X Y : Obj} → Hom X Y → Nat
  /-- The identity. -/
  id : (X : Obj) → Hom X X
  /-- Composition: `comp g f` is `f` followed by `g`. -/
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  /-- The identity has degree 0. -/
  degree_id : ∀ X, degree (id X) = 0
  /-- The identity is neutral on the left. -/
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  /-- The identity is neutral on the right. -/
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  /-- Composition is associative. -/
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  /-- Degrees add. -/
  degree_comp : ∀ {X Y Z : Obj} (g : Hom Y Z) (f : Hom X Y),
    degree (comp g f) = degree g + degree f
  /-- The null maps. -/
  IsNull : {X Y : Obj} → Hom X Y → Prop
  /-- A null map followed by any map is null. -/
  null_comp : ∀ {X Y Z : Obj} (g : Hom Y Z) (f : Hom X Y), IsNull f → IsNull (comp g f)
  /-- Any map followed by a null map is null. -/
  comp_null : ∀ {X Y Z : Obj} (g : Hom Y Z) (f : Hom X Y), IsNull g → IsNull (comp g f)
  /-- The action on `K(n)`-homology. -/
  act : (n : Nat) → {X Y : Obj} → Hom X Y →
    Matrix (Fin (dim n Y)) (Fin (dim n X)) (residueField p n)
  /-- The identity acts as the identity. -/
  act_id : ∀ n X, act n (id X) = 1
  /-- The action respects composition. -/
  act_comp : ∀ n {X Y Z : Obj} (g : Hom Y Z) (f : Hom X Y), act n (comp g f) = act n g * act n f
  /-- Null maps act as zero. -/
  act_null : ∀ n {X Y : Obj} (f : Hom X Y), IsNull f → act n f = 0

namespace SpectraWithMaps

variable {p : Prime} (S : SpectraWithMaps.{u} p)

/-- The iterates of a self-map. -/
def iterate {X : S.Obj} (f : S.Hom X X) : Nat → S.Hom X X
  | 0 => S.id X
  | k + 1 => S.comp (iterate f k) f

/-- The `k`th iterate of a map of degree `d` has degree `k d`. -/
theorem degree_iterate {X : S.Obj} (f : S.Hom X X) (k : Nat) :
    S.degree (S.iterate f k) = k * S.degree f := by
  induction k with
  | zero => rw [iterate, S.degree_id, Nat.zero_mul]
  | succ k ih => rw [iterate, S.degree_comp, ih, Nat.succ_mul]

/-- All later iterates of a map with a null iterate are null. -/
theorem isNull_iterate_add {X : S.Obj} (f : S.Hom X X) (k j : Nat)
    (h : S.IsNull (S.iterate f k)) : S.IsNull (S.iterate f (k + j)) := by
  induction j with
  | zero => exact h
  | succ j ih => exact S.comp_null _ f ih

/-- Iterates act by powers. -/
theorem act_iterate (n : Nat) {X : S.Obj} (f : S.Hom X X) (k : Nat) :
    S.act n (S.iterate f k) = S.act n f ^ k := by
  induction k with
  | zero => rw [iterate, S.act_id, pow_zero]
  | succ k ih => rw [iterate, S.act_comp, ih, pow_succ]

end SpectraWithMaps

/-- A type-n complex: a finite p-local spectrum with `K(m)_* X = 0` for `m < n` and
`K(n)_* X ≠ 0`. -/
structure TypeNComplex (p : Prime) (n : Nat) where
  /-- The category of finite spectra. -/
  spectra : SpectraWithMaps.{u} p
  /-- The complex. -/
  spectrum : spectra.Obj
  /-- `K(m)_* X = 0` for `m < n`. -/
  vanishing_below : ∀ m, m < n → spectra.dim m spectrum = 0
  /-- `K(n)_* X ≠ 0`. -/
  isTypeN : spectra.dim n spectrum ≠ 0

/-- A complex has at most one type. -/
theorem TypeNComplex.type_unique {p : Prime} {n m : Nat} (X : TypeNComplex.{u} p n)
    (Y : TypeNComplex.{u} p m) (hS : X.spectra = Y.spectra) (hX : HEq X.spectrum Y.spectrum) :
    n = m := by
  obtain ⟨S, x, h1, h2⟩ := X
  obtain ⟨T, y, h3, h4⟩ := Y
  cases hS
  cases hX
  rcases Nat.lt_trichotomy n m with h | h | h
  · exact absurd (h3 n h) h2
  · exact h
  · exact absurd (h1 m h) h4

/-! ## Nilpotence theorem -/

/-- A nilpotent self-map `f : Σ^k X → X`: some iterate is null. -/
structure NilpotenceData (p : Prime) where
  /-- The category of finite spectra. -/
  spectra : SpectraWithMaps.{u} p
  /-- The spectrum. -/
  spectrum : spectra.Obj
  /-- The self-map. -/
  selfMap : spectra.Hom spectrum spectrum
  /-- The exponent. -/
  exponent : Nat
  /-- Nilpotence condition: this iterate is null. -/
  nilpotent : spectra.IsNull (spectra.iterate selfMap exponent)

/-- The degree of the self-map. -/
def NilpotenceData.degree {p : Prime} (N : NilpotenceData.{u} p) : Nat :=
  N.spectra.degree N.selfMap

/-- A nilpotent map acts nilpotently on all `K(n)`.  This is the easy half of the nilpotence
theorem. -/
theorem NilpotenceData.detected {p : Prime} (N : NilpotenceData.{u} p) (n : Nat) :
    N.spectra.act n N.selfMap ^ N.exponent = 0 := by
  rw [← N.spectra.act_iterate, N.spectra.act_null _ _ N.nilpotent]

/-- The nilpotence theorem of Hopkins and Smith, as a statement about a category of finite
spectra: a self-map that acts nilpotently on `K(n)`-homology for all `n` is nilpotent. -/
def NilpotenceTheorem {p : Prime} (S : SpectraWithMaps.{u} p) : Prop :=
  ∀ (X : S.Obj) (f : S.Hom X X), (∀ n, ∃ k, S.act n f ^ k = 0) → ∃ k, S.IsNull (S.iterate f k)

/-! ## Periodicity theorem -/

/-- A `v_n`-self-map, for `n > 0`: it acts on `K(n)` as an isomorphism and on the other `K(m)`
nilpotently. -/
structure IsVnSelfMap {p : Prime} (S : SpectraWithMaps.{u} p) (n : Nat) {X : S.Obj}
    (f : S.Hom X X) : Prop where
  /-- The degree is positive. -/
  degree_pos : 0 < S.degree f
  /-- An isomorphism on `K(n)`. -/
  iso : IsUnit (S.act n f)
  /-- Nilpotent on the others. -/
  nilpotent : ∀ m, m ≠ n → ∃ k, S.act m f ^ k = 0

/-- What the periodicity theorem of Hopkins and Smith gives for one complex of type `n > 0`: a
`v_n`-self-map, unique up to iteration. -/
structure PeriodicityData (p : Prime) (n : Nat) where
  /-- The type n complex. -/
  complex : TypeNComplex.{u} p n
  /-- The v_n-self-map. -/
  vnMap : complex.spectra.Hom complex.spectrum complex.spectrum
  /-- It is one. -/
  induces_iso : IsVnSelfMap complex.spectra n vnMap
  /-- Any other `v_n`-self-map agrees with it after iteration of both. -/
  essentially_unique : ∀ w, IsVnSelfMap complex.spectra n w →
    ∃ i j, 0 < i ∧ 0 < j ∧ complex.spectra.iterate vnMap i = complex.spectra.iterate w j

/-- A `v_n`-self-map is not nilpotent. -/
theorem PeriodicityData.not_nilpotent {p : Prime} {n : Nat} (P : PeriodicityData.{u} p n)
    (k : Nat) : ¬ P.complex.spectra.IsNull (P.complex.spectra.iterate P.vnMap k) := by
  intro h
  have h1 := P.complex.spectra.act_null n _ h
  rw [P.complex.spectra.act_iterate] at h1
  have h2 : IsUnit (0 : Matrix _ _ (residueField p n)) := h1 ▸ P.induces_iso.iso.pow k
  have h3 := isUnit_zero_iff.1 h2
  have h4 := congrFun (congrFun h3 ⟨0, Nat.pos_of_ne_zero P.complex.isTypeN⟩)
    ⟨0, Nat.pos_of_ne_zero P.complex.isTypeN⟩
  rw [Matrix.zero_apply, Matrix.one_apply_eq] at h4
  exact zero_ne_one h4

/-! ## A model with maps -/

/-- A map of `typeMaps`: a degree and an action on each K-theory. -/
@[ext] structure TypeMap (p : Prime) (X Y : Option Nat) where
  /-- The degree. -/
  degree : Nat
  /-- The action. -/
  act : (n : Nat) → Matrix (Fin (typeDim n Y)) (Fin (typeDim n X)) (residueField p n)

/-- The category in which an object is a type `t ≤ ∞`, with one-dimensional `K(n)`-homology for
`n ≥ t`, and a map is a degree together with an action on each K-theory. -/
noncomputable def typeMaps (p : Prime) : SpectraWithMaps.{0} p where
  toFiniteSpectra := typeModel
  Hom := TypeMap p
  degree := TypeMap.degree
  id := fun _ => ⟨0, fun _ => 1⟩
  comp := fun g f => ⟨g.degree + f.degree, fun n => g.act n * f.act n⟩
  degree_id := fun _ => rfl
  id_comp := fun f => TypeMap.ext (Nat.zero_add _) (funext fun n => Matrix.one_mul (f.act n))
  comp_id := fun f => TypeMap.ext (Nat.add_zero _) (funext fun n => Matrix.mul_one (f.act n))
  assoc := fun h g f => TypeMap.ext (Nat.add_assoc _ _ _)
    (funext fun n => Matrix.mul_assoc (h.act n) (g.act n) (f.act n))
  degree_comp := fun _ _ => rfl
  IsNull := fun f => ∀ n, f.act n = 0
  null_comp := fun g f h n => by
    show g.act n * f.act n = 0
    rw [h n, Matrix.mul_zero]
  comp_null := fun g f h n => by
    show g.act n * f.act n = 0
    rw [h n, Matrix.zero_mul]
  act := fun n {_ _} f => f.act n
  act_id := fun _ _ => rfl
  act_comp := fun _ {_ _ _} _ _ => rfl
  act_null := fun n {_ _} _ h => h n

theorem typeDim_le_one (n : Nat) (X : Option Nat) : typeDim n X ≤ 1 := by
  cases X with
  | none => exact Nat.zero_le 1
  | some t =>
      show (if t ≤ n then 1 else 0) ≤ 1
      split <;> decide

/-- For matrices with at most one row, powers are powers of the entry. -/
theorem pow_entry {K : Type} [Field K] {d : Nat} (hd : d ≤ 1) (M : Matrix (Fin d) (Fin d) K)
    (k : Nat) (i j : Fin d) : (M ^ k) i j = M i j ^ k := by
  have : Subsingleton (Fin d) := ⟨fun a b => Fin.ext (by omega)⟩
  obtain rfl := Subsingleton.elim i j
  induction k with
  | zero => rw [pow_zero, pow_zero, Matrix.one_apply_eq]
  | succ k ih =>
      rw [pow_succ, Matrix.mul_apply, Fintype.sum_subsingleton _ i, ih, pow_succ]

/-- A nilpotent matrix with at most one row is zero. -/
theorem eq_zero_of_pow {K : Type} [Field K] {d : Nat} (hd : d ≤ 1) (M : Matrix (Fin d) (Fin d) K)
    (k : Nat) (h : M ^ k = 0) : M = 0 := by
  ext i j
  have h1 := pow_entry hd M k i j
  rw [h, Matrix.zero_apply] at h1
  by_contra hx
  exact pow_ne_zero k hx h1.symm

/-- The nilpotence theorem holds in `typeMaps`. -/
theorem typeMaps_nilpotence (p : Prime) : NilpotenceTheorem (typeMaps p) := by
  intro X f h
  refine ⟨1, fun n => ?_⟩
  obtain ⟨k, hk⟩ := h n
  have h0 : (typeMaps p).act n f = 0 := eq_zero_of_pow (typeDim_le_one n X) _ k hk
  show (typeMaps p).act n ((typeMaps p).iterate f 1) = 0
  rw [(typeMaps p).act_iterate, pow_one, h0]

/-- The object of type `n`. -/
noncomputable def typeComplex (p : Prime) (n : Nat) : TypeNComplex.{0} p n where
  spectra := typeMaps p
  spectrum := (some n : Option Nat)
  vanishing_below := (heightOfType p n).vanishing_below
  isTypeN := (heightOfType p n).nontrivial

/-- The zero self-map of the object of type 0 is nilpotent. -/
noncomputable def trivialNilpotence (p : Prime) : NilpotenceData.{0} p where
  spectra := typeMaps p
  spectrum := (some 0 : Option Nat)
  selfMap := (⟨0, fun _ => 0⟩ : TypeMap p (some 0) (some 0))
  exponent := 1
  nilpotent := fun n => by
    exact ((typeMaps p).act_iterate n (X := (some 0 : Option Nat)) _ 1).trans (pow_one _)

/-- The identity of the object of type 0 is not nilpotent. -/
theorem identity_not_nilpotent (p : Prime) :
    ¬ ∃ N : NilpotenceData.{0} p, N.spectra = typeMaps p ∧
      HEq N.spectrum (some 0 : Option Nat) ∧
      ∀ n, N.spectra.act n N.selfMap = 1 := by
  rintro ⟨N, h1, h2, h3⟩
  have h := N.detected 0
  rw [h3 0, one_pow] at h
  have hd : 0 < N.spectra.dim 0 N.spectrum := by
    obtain ⟨S, X, f, k, hk⟩ := N
    cases h1
    cases h2
    exact Nat.zero_lt_one
  have h4 := congrFun (congrFun h ⟨0, hd⟩) ⟨0, hd⟩
  rw [Matrix.zero_apply, Matrix.one_apply_eq] at h4
  exact one_ne_zero h4

/-- Over `𝔽_p` the powers with exponent divisible by `p - 1` of an invertible matrix with one row
are the identity. -/
theorem unit_pow_eq_one (p : Prime) {n : Nat} (hn : 0 < n) {d : Nat} (hd : d ≤ 1)
    (M : Matrix (Fin d) (Fin d) (residueField p n)) (hM : IsUnit M) (k : Nat) :
    M ^ ((p.val - 1) * k) = 1 := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : Subsingleton (Fin d) := ⟨fun a b => Fin.ext (by omega)⟩
  ext i j
  obtain rfl := Subsingleton.elim i j
  rw [pow_entry hd, Matrix.one_apply_eq]
  have h0 : M i i ≠ 0 := by
    intro h
    obtain ⟨N, hN⟩ := hM.exists_right_inv
    have h1 := congrFun (congrFun hN i) i
    rw [Matrix.mul_apply, Fintype.sum_subsingleton _ i, h, zero_mul, Matrix.one_apply_eq] at h1
    exact zero_ne_one h1
  rw [pow_mul]
  have h2 : (M i i) ^ (p.val - 1) = 1 := ZMod.pow_card_sub_one_eq_one (p := p.val) h0
  rw [h2, one_pow]

/-- The periodicity theorem for the object of type `n > 0` of `typeMaps`.  The `v_n`-self-map
has degree `2(pⁿ - 1)` and acts on `K(n)` as the identity. -/
noncomputable def typePeriodicity (p : Prime) (n : Nat) (hn : 0 < n) :
    PeriodicityData.{0} p n where
  complex := typeComplex p n
  vnMap := (⟨2 * (p.val ^ n - 1), fun m => if m = n then 1 else 0⟩ :
    TypeMap p (some n) (some n))
  induces_iso :=
    { degree_pos := by
        show 0 < 2 * (p.val ^ n - 1)
        have := Nat.one_lt_pow (Nat.pos_iff_ne_zero.1 hn) p.gt_one
        omega
      iso := by
        show IsUnit (if n = n then (1 : Matrix _ _ (residueField p n)) else 0)
        rw [if_pos rfl]
        exact isUnit_one
      nilpotent := fun m hm => ⟨1, by
        show (if m = n then (1 : Matrix _ _ (residueField p m)) else 0) ^ 1 = 0
        rw [if_neg hm, pow_one]⟩ }
  essentially_unique := by
    intro w hw
    have hp : 0 < p.val - 1 := Nat.sub_pos_of_lt p.gt_one
    have hv : 0 < 2 * (p.val ^ n - 1) := by
      have := Nat.one_lt_pow (Nat.pos_iff_ne_zero.1 hn) p.gt_one
      omega
    refine ⟨(p.val - 1) * (typeMaps p).degree w, (p.val - 1) * (2 * (p.val ^ n - 1)),
      Nat.mul_pos hp hw.degree_pos, Nat.mul_pos hp hv, ?_⟩
    refine TypeMap.ext ?_ (funext fun m => ?_)
    · refine ((typeMaps p).degree_iterate _ _).trans
        (Eq.trans ?_ ((typeMaps p).degree_iterate _ _).symm)
      show (p.val - 1) * (typeMaps p).degree w * (2 * (p.val ^ n - 1)) =
        (p.val - 1) * (2 * (p.val ^ n - 1)) * (typeMaps p).degree w
      exact Nat.mul_right_comm _ _ _
    · refine ((typeMaps p).act_iterate m _ _).trans
        (Eq.trans ?_ ((typeMaps p).act_iterate m _ _).symm)
      show (if m = n then (1 : Matrix _ _ (residueField p m)) else 0) ^ _ = _
      by_cases hm : m = n
      · subst hm
        rw [if_pos rfl]
        exact (one_pow _).trans (unit_pow_eq_one p hn (typeDim_le_one m _) _ hw.iso _).symm
      · obtain ⟨k, hk⟩ := hw.nilpotent m hm
        have h0 : (typeMaps p).act m w = 0 := eq_zero_of_pow (typeDim_le_one m _) _ k hk
        rw [if_neg hm]
        exact (zero_pow (Nat.mul_pos hp hw.degree_pos).ne').trans
          ((_root_.congrArg (· ^ _) h0).trans (zero_pow (Nat.mul_pos hp hv).ne')).symm

/-! ## Chromatic convergence -/

/-- Chromatic convergence for one object `X`: the localizations `L_n X` form a tower and `X` is its
limit.  Objects are types without a topology, so the limit is the set of compatible families.
That the tower of a finite `p`-local spectrum converges is a theorem of Hopkins and Ravenel; the
localizations themselves are given and not constructed. -/
structure ChromaticConvergence (p : Prime) where
  /-- The object `X`. -/
  spectrum : Type u
  /-- Chromatic localizations L_n X. -/
  chromaticLocalization : Nat → Type u
  /-- The localization maps X → L_n X. -/
  locMap : ∀ (n : Nat), spectrum → chromaticLocalization n
  /-- The transition maps L_{n+1} X → L_n X. -/
  transition : ∀ (n : Nat), chromaticLocalization (n + 1) → chromaticLocalization n
  /-- Compatibility: transition ∘ locMap_{n+1} = locMap_n. -/
  compatible : ∀ (n : Nat) (x : spectrum),
    Path (transition n (locMap (n + 1) x)) (locMap n x)
  /-- Convergence: every compatible family comes from exactly one element of `X`. -/
  convergence : ∀ y : (n : Nat) → chromaticLocalization n,
    (∀ n, transition n (y (n + 1)) = y n) → ∃! x, ∀ n, locMap n x = y n

/-- The constant tower converges. -/
noncomputable def constantConvergence (p : Prime) (X : Type u) : ChromaticConvergence.{u} p where
  spectrum := X
  chromaticLocalization := fun _ => X
  locMap := fun _ x => x
  transition := fun _ x => x
  compatible := fun _ _ => Path.refl _
  convergence := fun y hy => ⟨y 0, fun n => by
      induction n with
      | zero => rfl
      | succ n ih => exact ih.trans (hy n).symm,
    fun x hx => hx 0⟩

/-- The tower of points. -/
noncomputable def trivialConvergence (p : Prime) : ChromaticConvergence.{u} p :=
  constantConvergence p PUnit

/-- Two points can't be the limit of a tower of points: the localization maps have to separate
them. -/
theorem no_convergence_to_bool (p : Prime) :
    ¬ ∃ C : ChromaticConvergence.{0} p, C.spectrum = Bool ∧
      ∀ n (x y : C.chromaticLocalization n), x = y := by
  rintro ⟨C, hB, hC⟩
  have key : ∀ x y : C.spectrum, x = y := by
    intro x y
    have h := C.convergence (fun n => C.locMap n x) (fun n => (C.compatible n x).toEq)
    exact h.unique (fun _ => rfl) (fun n => hC n _ _)
  rw [hB] at key
  exact absurd (key true false) (by decide)

/-! ## Monochromatic layers -/

/-- The n-th monochromatic layer M_n X: the fibre of L_n X → L_{n-1} X over the basepoint.  That it
is `K(n)`-local is a theorem and is not recorded; the numbers `p` and `n` are labels. -/
structure MonochromaticLayer (p : Prime) (n : Nat) where
  /-- The localization L_n X. -/
  spectrum : Type u
  /-- The localization L_{n-1} X. -/
  previous : Pointed.{u}
  /-- The map between them. -/
  transition : spectrum → previous.carrier
  /-- The monochromatic layer. -/
  layer : Type u
  /-- Inclusion into L_n X. -/
  inclusion : layer → spectrum
  /-- The inclusion is injective. -/
  inclusion_injective : ∀ x y, inclusion x = inclusion y → x = y
  /-- Its image is the fibre. -/
  isFibre : ∀ y, (∃ x, inclusion x = y) ↔ transition y = previous.pt

/-- The layers of a chromatic tower at a point of the object. -/
noncomputable def ChromaticConvergence.layer {p : Prime} (C : ChromaticConvergence.{u} p)
    (x : C.spectrum) (n : Nat) : MonochromaticLayer.{u} p (n + 1) where
  spectrum := C.chromaticLocalization (n + 1)
  previous := ⟨C.chromaticLocalization n, C.locMap n x⟩
  transition := C.transition n
  layer := { y // C.transition n y = C.locMap n x }
  inclusion := Subtype.val
  inclusion_injective := fun _ _ => Subtype.ext
  isFibre := fun y => ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun h => ⟨⟨y, h⟩, rfl⟩⟩

/-! ## Structural theorems -/

/-- The prime value is strictly positive. -/
theorem Prime.val_pos (p : Prime) : p.val > 0 :=
  Nat.lt_trans Nat.zero_lt_one p.gt_one

/-- The prime value is at least 2. -/
theorem Prime.val_ge_two (p : Prime) : p.val ≥ 2 :=
  p.gt_one

/-- The spectrum of `heightZero` is the object of type 0. -/
theorem heightZero_spectrum (p : Prime) : (heightZero p).spectrum = (some 0 : Option Nat) :=
  rfl

/-- Height zero has height 0. -/
theorem heightZero_height (p : Prime) : (heightZero p).height = 0 :=
  rfl

/-- The object of type `t` lies in layer `n` exactly if `n ≤ t`. -/
theorem trivialFiltration_layer (p : Prime) (n t : Nat) :
    (trivialFiltration p).layer n (some t : Option Nat) ↔ n ≤ t := by
  constructor
  · intro h
    by_contra hn
    have h1 : (if t ≤ t then 1 else 0) = 0 := h t (by omega)
    rw [if_pos (Nat.le_refl t)] at h1
    exact absurd h1 (by decide)
  · intro h m hm
    show (if t ≤ m then 1 else 0) = 0
    exact if_neg (by omega)

/-- Each inclusion of layers is strict. -/
theorem trivialFiltration_inclusion (p : Prime) (n : Nat) :
    (∀ X, (trivialFiltration p).layer (n + 1) X → (trivialFiltration p).layer n X) ∧
      ∃ X, (trivialFiltration p).layer n X ∧ ¬ (trivialFiltration p).layer (n + 1) X :=
  ⟨(trivialFiltration p).inclusion n, (some n : Option Nat),
    (trivialFiltration_layer p n n).2 (Nat.le_refl n),
    fun h => Nat.not_succ_le_self n ((trivialFiltration_layer p (n + 1) n).1 h)⟩

/-- The thick subcategory C_0 contains all objects. -/
theorem thickCN_objects_all (p : Prime) (S : FiniteSpectra.{u}) (X : S.Obj) :
    (thickCN p S 0).mem X :=
  fun m hm => absurd hm (Nat.not_lt_zero m)

/-- `C_1` of `typeModel` does not contain the object of type 0. -/
theorem thickCN_one_proper (p : Prime) :
    ¬ (thickCN p typeModel 1).mem (some 0 : Option Nat) := by
  intro h
  exact absurd ((trivialFiltration_layer p 1 0).1 h) (by decide)

/-- The spectrum of `trivialNilpotence` is the object of type 0. -/
theorem trivialNilpotence_carrier (p : Prime) :
    (trivialNilpotence p).spectrum = (some 0 : Option Nat) :=
  rfl

/-- Trivial nilpotence has degree 0. -/
theorem trivialNilpotence_degree (p : Prime) : (trivialNilpotence p).degree = 0 :=
  rfl

/-- The self-map of `trivialNilpotence` acts as zero on every K-theory. -/
theorem trivialNilpotence_selfMap (p : Prime) (n : Nat) :
    (trivialNilpotence p).spectra.act n (trivialNilpotence p).selfMap = 0 :=
  rfl

/-- Trivial convergence has PUnit as spectrum. -/
theorem trivialConvergence_spectrum (p : Prime) :
    (trivialConvergence p).spectrum = PUnit :=
  rfl

/-- Trivial convergence localizations are PUnit. -/
theorem trivialConvergence_localization (p : Prime) (n : Nat) :
    (trivialConvergence p).chromaticLocalization n = PUnit :=
  rfl

/-- Trivial convergence compatibility is reflexive. -/
theorem trivialConvergence_compatible (p : Prime) (n : Nat) (x : PUnit) :
    (trivialConvergence p).transition n ((trivialConvergence p).locMap (n + 1) x) =
    (trivialConvergence p).locMap n x :=
  ((trivialConvergence p).compatible n x).toEq

/-- Path witnessing the compatibility of trivial convergence. -/
noncomputable def trivialConvergence_compatible_path (p : Prime) (n : Nat) (x : PUnit) :
    Path
      ((trivialConvergence p).transition n ((trivialConvergence p).locMap (n + 1) x))
      ((trivialConvergence p).locMap n x) :=
  (trivialConvergence p).compatible n x

/-- The recorded period of `K(0)` is 0: its coefficients live in degree 0 only. -/
theorem moravaKTheory_period_zero (p : Prime) (K : MoravaKTheory p 0) : K.periodicity = 0 := by
  rw [K.period_formula, pow_zero, Nat.sub_self, Nat.mul_zero]

/-- Two successive inclusions: an object in layer `n + 2` is in layer `n`. -/
noncomputable def trivialFiltration_compose_path (p : Prime) (n : Nat) (X : Option Nat) :
    Path ((trivialFiltration p).layer (n + 2) X ∧ (trivialFiltration p).layer n X)
      ((trivialFiltration p).layer (n + 2) X) :=
  Path.stepChain (propext ⟨And.left, fun h => ⟨h,
    (trivialFiltration p).inclusion n X ((trivialFiltration p).inclusion (n + 1) X h)⟩⟩)

end ChromaticHomotopy
end Homotopy
end Path
end ComputationalPaths
