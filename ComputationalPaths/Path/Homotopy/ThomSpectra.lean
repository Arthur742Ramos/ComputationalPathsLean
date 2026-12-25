/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.VectorBundle
import ComputationalPaths.Path.Homotopy.GeneralizedCohomology
import ComputationalPaths.Path.Homotopy.StableHomotopy
import ComputationalPaths.Path.Homotopy.BordismTheory
import ComputationalPaths.Path.Homotopy.CobordismTheory
import ComputationalPaths.Path.Algebra.CharacteristicClasses
import ComputationalPaths.Path.Algebra.SteenrodOperations
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Thom Spectra and Thom Isomorphism

This module defines Thom spaces of vector bundles, Thom classes,
the Thom isomorphism, Thom spectra (MO/MU), the Pontryagin-Thom construction,
and the Wu formula relating Steenrod squares to Stiefel-Whitney classes.

The bundles here have no topology.  Their Thom space is the total space with one
point added, and a cohomology theory on such spaces is zero (`thom_eq_zero`).  So the
definitions of Thom classes and Thom isomorphisms are the usual ones, but on pointed
types they have only the zero case.

## Key Results

- `ThomSpace`: the total space and a point at infinity; `ThomSpace.ofBundle`
- `ThomClass`: a class that generates the cohomology of each fibre
- `ThomIsomorphism`: the product with the Thom class, from the cohomology of the base with a
  disjoint basepoint
- `ThomSpectrumMO`, `ThomSpectrumMU`: recorded data; for MO, level `n` is the Thom space of
  a bundle of rank `n`, and for MU, level `2n` is the recorded Thom space of a bundle of real
  rank `2n`
- `PontryaginThomConstruction`
- `WuFormula`: the Stiefel-Whitney classes are the Steenrod squares of the Wu
  classes, which represent the squares into the top degree
- `WuFormula.wuClass_vanish`: `v_i = 0` for `i` above half the dimension
- `WuFormula.sw_one`: `w₁ = v₁`
- `projectiveWu`: the Wu formula for real projective space of dimension at most 8
- `no_wuFormula_with_v_one_zero`: on the projective plane `v₁` can't be zero
- `projectiveCup`: the squares of real projective space satisfy the Cartan formula

## References

- Thom, "Quelques proprietes globales des varietes differentiables"
- Milnor-Stasheff, "Characteristic Classes"
- Switzer, "Algebraic Topology - Homotopy and Homology"
- May, "A Concise Course in Algebraic Topology"
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace ThomSpectra

open SuspensionLoop
open GeneralizedCohomology
open VectorBundle
open StableHomotopy

universe u v

/-! ## Thom spaces -/

/-- Turn a base type with a chosen basepoint into a pointed type. -/
noncomputable def basePointed (B : Type u) (b : B) : Pointed :=
  { carrier := B, pt := b }

/-- A type with a disjoint basepoint, `B₊`. -/
def plusPointed (B : Type u) : Pointed.{u} :=
  { carrier := Option B, pt := none }

/-- The Thom space of a vector bundle: the total space and one more point, the basepoint.

For a bundle over a compact base the Thom space is the one-point compactification of the total
space.  There is no topology here, so this is only its set of points. -/
structure ThomSpace.{u_1} {K B Total V : Type u} (bundle : VectorBundleData K B Total V) where
  /-- The pointed Thom space. -/
  space : Pointed.{u_1}
  /-- The inclusion of the total space. -/
  fromTotal : Total → space.carrier
  /-- It is injective. -/
  fromTotal_injective : ∀ e e', fromTotal e = fromTotal e' → e = e'
  /-- It misses the basepoint. -/
  fromTotal_ne_pt : ∀ e, fromTotal e ≠ space.pt
  /-- There are no other points. -/
  cover : ∀ x, x = space.pt ∨ ∃ e, fromTotal e = x

notation "Th(" bundle ")" => ThomSpace bundle

namespace ThomSpace

variable {K B Total V : Type u} {bundle : VectorBundleData K B Total V}

/-- The basepoint of the Thom space. -/
noncomputable def basepoint (Th : ThomSpace bundle) : Th.space.carrier :=
  Th.space.pt

/-- The zero section map into the Thom space. -/
noncomputable def zeroMap (Th : ThomSpace bundle) (b : B) : Th.space.carrier :=
  Th.fromTotal ((zeroSection bundle).toFun b)

/-- The zero section is injective and misses the basepoint. -/
theorem zeroMap_injective (Th : ThomSpace bundle) (b b' : B) (h : Th.zeroMap b = Th.zeroMap b') :
    b = b' := by
  have h1 := _root_.congrArg bundle.bundle.proj (Th.fromTotal_injective _ _ h)
  rwa [(zeroSection bundle).section_proj, (zeroSection bundle).section_proj] at h1

/-- The Thom space of a bundle, constructed. -/
def ofBundle (bundle : VectorBundleData K B Total V) : ThomSpace.{u, u} bundle where
  space := plusPointed Total
  fromTotal := some
  fromTotal_injective := fun _ _ h => Option.some.inj h
  fromTotal_ne_pt := fun _ h => nomatch h
  cover := fun x => match x with
    | none => Or.inl rfl
    | some e => Or.inr ⟨e, rfl⟩

/-- One point is not the Thom space of a bundle over a type with a point. -/
theorem not_onePoint (Th : ThomSpace.{u, v} bundle) (b : B) :
    ¬ ∀ x : Th.space.carrier, x = Th.space.pt :=
  fun h => Th.fromTotal_ne_pt _ (h (Th.zeroMap b))

/-- The inclusion of the Thom space of one fibre, that is of the fibre with a point at
infinity. -/
noncomputable def fibreMap (Th : ThomSpace.{u, u} bundle) (b : B) :
    PointedMap (plusPointed V) Th.space where
  toFun := fun x => match x with
    | none => Th.space.pt
    | some v => Th.fromTotal (bundle.modelToFiber b v).1
  map_pt := rfl

end ThomSpace

/-! ## Thom class and Thom isomorphism -/

/-- The sum of `n` copies of a class. -/
def cohomologyMultiple (H : ReducedCohomologyTheory.{v, u}) (d : Nat) (X : Pointed.{u})
    (x : H.cohomology d X) : Nat → H.cohomology d X
  | 0 => H.zero d X
  | n + 1 => H.add d X (cohomologyMultiple H d X x n) x

/-- A Thom class for a Thom space in a reduced cohomology theory: a class in the degree of the
rank that restricts to a generator on each fibre.

A generator is a class of which every class is an integral multiple.  That is the right
condition for ordinary cohomology with integral or cyclic coefficients.  For a general
multiplicative theory a generator over the coefficient ring is meant, and products are not part
of `ReducedCohomologyTheory`. -/
structure ThomClass (H : ReducedCohomologyTheory.{v, u}) {K B Total V : Type u}
    (bundle : VectorBundleData K B Total V) (Th : ThomSpace.{u, u} bundle) where
  /-- Degree shift. -/
  degree : Nat
  /-- The Thom class element. -/
  thom : H.cohomology degree Th.space
  /-- Normalization: the Thom class lives in the degree matching the bundle
      rank. -/
  normalized : Path degree bundle.rank
  /-- The restriction to each fibre is a generator. -/
  generates : ∀ (b : B) (y : H.cohomology degree (plusPointed V)), ∃ n,
    y = cohomologyMultiple H degree _ (H.map degree (Th.fibreMap b) thom) n ∨
      y = H.neg degree _ (cohomologyMultiple H degree _ (H.map degree (Th.fibreMap b) thom) n)

/-- The zero class is a Thom class only if the fibres have no cohomology in that degree. -/
theorem ThomClass.fibre_eq_zero {H : ReducedCohomologyTheory.{v, u}} {K B Total V : Type u}
    {bundle : VectorBundleData K B Total V} {Th : ThomSpace.{u, u} bundle}
    (T : ThomClass H bundle Th) (h : T.thom = H.zero _ _) (b : B)
    (y : H.cohomology T.degree (plusPointed V)) : y = H.zero _ _ := by
  have h1 : H.map T.degree (Th.fibreMap b) T.thom = H.zero _ _ := by rw [h, H.map_zero]
  have h2 : ∀ n, cohomologyMultiple H T.degree (plusPointed V)
      (H.map T.degree (Th.fibreMap b) T.thom) n = H.zero _ _ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [cohomologyMultiple, ih, h1, H.add_zero]
  obtain ⟨n, hn | hn⟩ := T.generates b y
  · rw [hn, h2]
  · rw [hn, h2]
    exact (H.add_zero _ _ _).symm.trans (H.neg_add _ _ _).toEq

/-- On pointed types without a topology all classes are zero, so the Thom class is. -/
theorem thom_eq_zero {H : ReducedCohomologyTheory.{v, u}} {K B Total V : Type u}
    {bundle : VectorBundleData K B Total V} {Th : ThomSpace.{u, u} bundle}
    (T : ThomClass H bundle Th) : T.thom = H.zero _ _ :=
  H.eq_zero _ _ _

/-- Thom isomorphism data for a Thom space: the product with the Thom class is an isomorphism
`Hⁿ(B₊) ≅ Hⁿ⁺ʳ(Th)`, where `r` is the rank.

The left side is the unreduced cohomology of `B`.  With the reduced cohomology of `B` the
statement fails for a point and the bundle `ℝʳ`, where `Hʳ(Sʳ) = ℤ`. -/
structure ThomIsomorphism (H : ReducedCohomologyTheory.{v, u}) {K B Total V : Type u}
    (bundle : VectorBundleData K B Total V) (Th : ThomSpace.{u, u} bundle) where
  /-- Degree shift. -/
  degree : Nat
  /-- The Thom class. -/
  thomClass : H.cohomology degree Th.space
  /-- The product of a class of the base with a class of the Thom space in the degree of the Thom
  class. -/
  cup : ∀ n, H.cohomology n (plusPointed B) → H.cohomology degree Th.space →
    H.cohomology (n + degree) Th.space
  /-- The product is additive in the class of the base. -/
  cup_add : ∀ n x y u, Path (cup n (H.add _ _ x y) u) (H.add _ _ (cup n x u) (cup n y u))
  /-- The unit of `H⁰(B₊)`. -/
  unit : H.cohomology 0 (plusPointed B)
  /-- It is a unit for the product. -/
  cup_unit : ∀ u, Path (cup 0 unit u)
    (_root_.cast (_root_.congrArg (fun k => H.cohomology k Th.space) (Nat.zero_add degree).symm) u)
  /-- Cohomology isomorphism H^n(B₊) ~ H^{n+degree}(Th). -/
  iso : (n : Nat) →
    PathSimpleEquiv (H.cohomology n (plusPointed B))
      (H.cohomology (n + degree) Th.space)
  /-- It is the product with the Thom class. -/
  iso_eq : ∀ n x, Path ((iso n).toFun x) (cup n x thomClass)
  /-- The degree shift is the rank of the bundle. -/
  degree_eq : Path degree bundle.rank

namespace ThomIsomorphism

variable {H : ReducedCohomologyTheory.{v, u}} {K B Total V : Type u}
    {bundle : VectorBundleData K B Total V} {Th : ThomSpace.{u, u} bundle}

/-- Left inverse path for the Thom isomorphism. -/
noncomputable def left_inv_path (T : ThomIsomorphism H bundle Th) (n : Nat)
    (x : H.cohomology n (plusPointed B)) :
    Path ((T.iso n).invFun ((T.iso n).toFun x)) x :=
  (T.iso n).left_inv x

/-- Right inverse path for the Thom isomorphism. -/
noncomputable def right_inv_path (T : ThomIsomorphism H bundle Th) (n : Nat)
    (y : H.cohomology (n + T.degree) Th.space) :
    Path ((T.iso n).toFun ((T.iso n).invFun y)) y :=
  (T.iso n).right_inv y

/-- The Thom isomorphism is a homomorphism. -/
noncomputable def iso_add (T : ThomIsomorphism H bundle Th) (n : Nat)
    (x y : H.cohomology n (plusPointed B)) :
    Path ((T.iso n).toFun (H.add _ _ x y))
      (H.add _ _ ((T.iso n).toFun x) ((T.iso n).toFun y)) :=
  Path.trans (T.iso_eq n _) (Path.trans (T.cup_add n x y _)
    (Path.stepChain (by rw [(T.iso_eq n x).toEq, (T.iso_eq n y).toEq])))

/-- It sends the unit to the Thom class. -/
noncomputable def iso_unit (T : ThomIsomorphism H bundle Th) :
    Path ((T.iso 0).toFun T.unit)
      (_root_.cast (_root_.congrArg (fun k => H.cohomology k Th.space)
        (Nat.zero_add T.degree).symm) T.thomClass) :=
  Path.trans (T.iso_eq 0 _) (T.cup_unit _)

/-- Two Thom isomorphisms for the same bundle shift degrees by the same amount. -/
noncomputable def degree_unique (T T' : ThomIsomorphism H bundle Th) :
    Path T.degree T'.degree :=
  Path.trans T.degree_eq (Path.symm T'.degree_eq)

/-- The Thom class of a Thom isomorphism, as a `ThomClass`, if it restricts to generators. -/
noncomputable def toThomClass (T : ThomIsomorphism H bundle Th)
    (h : ∀ (b : B) (y : H.cohomology T.degree (plusPointed V)), ∃ n,
      y = cohomologyMultiple H T.degree _ (H.map T.degree (Th.fibreMap b) T.thomClass) n ∨
        y = H.neg T.degree _
          (cohomologyMultiple H T.degree _ (H.map T.degree (Th.fibreMap b) T.thomClass) n)) :
    ThomClass H bundle Th where
  degree := T.degree
  thom := T.thomClass
  normalized := T.degree_eq
  generates := h

end ThomIsomorphism

/-! ## Thom spectra -/

/-- Data for the Thom spectrum MO (unoriented cobordism), from `CobordismTheory`. -/
abbrev ThomSpectrumMO := CobordismTheory.ThomSpectrumMO

/-- Data for the Thom spectrum MU (complex cobordism): a spectrum whose level `2n` is
the recorded Thom space of a bundle of real rank `2n`.

This does not characterize MU.  The Thom spaces have no topology, and nothing here says that the
bundle is the universal one over `BU(n)` or how the structure maps act on Thom spaces. -/
structure ThomSpectrumMU.{u_1} where
  /-- The underlying spectrum. -/
  spectrum : Spectrum.{u_1}
  /-- The scalars of the bundles, standing for the real numbers. -/
  scalars : Type u_1
  /-- The base of the `n`th bundle, standing for `BU(n)`. -/
  base : Nat → Type u_1
  /-- Its total space. -/
  total : Nat → Type u_1
  /-- Its model fibre, standing for `ℂⁿ`. -/
  fibre : Nat → Type u_1
  /-- The `n`th bundle, seen as a real vector bundle. -/
  bundle : (n : Nat) → VectorBundleData scalars (base n) (total n) (fibre n)
  /-- The `n`th bundle has real rank `2n`. -/
  rank_eq : (n : Nat) → Path (bundle n).rank (2 * n)
  /-- The Thom space of the `n`th bundle. -/
  thom : (n : Nat) → ThomSpace.{u_1, u_1} (bundle n)
  /-- Level `2n` of the spectrum is that Thom space. -/
  level_is_thom : (n : Nat) → Path (spectrum.level (2 * n)) (thom n).space

/-- The Thom isomorphism of the `n`th bundle of MU shifts degrees by `2n`. -/
noncomputable def ThomSpectrumMU.thomIsomorphism_degree (M : ThomSpectrumMU.{u})
    {H : ReducedCohomologyTheory.{v, u}} (n : Nat)
    (T : ThomIsomorphism H (M.bundle n) (M.thom n)) : Path T.degree (2 * n) :=
  Path.trans T.degree_eq (M.rank_eq n)

/-- Alias for MO. -/
abbrev MO := ThomSpectrumMO

/-- Alias for MU. -/
abbrev MU := ThomSpectrumMU

/-! ## Pontryagin-Thom construction -/

/-- Pontryagin-Thom construction data for bordism in a class of manifolds. -/
abbrev PontryaginThomConstruction (𝒢 : BordismTheory.ManifoldClass) (n : Nat) :=
  BordismTheory.PontrjaginThom 𝒢 n

/-! ## Wu formula -/

section Wu

open SteenrodOperations

/-- The part of the total Steenrod square of the classes `v` that lands in degree
`i`, summed over the squares `Sq^k` with `k < m`:  `Σ_{k < m, k ≤ i} Sq^k v_{i-k}`. -/
noncomputable def wuSum {M : GradedF2Module.{u}} (S : SteenrodData M)
    (v : (n : Nat) → M.carrier n) (i : Nat) : Nat → M.carrier i
  | 0 => M.zero i
  | m + 1 =>
      M.add i (wuSum S v i m)
        (if h : m ≤ i then
          _root_.cast (_root_.congrArg M.carrier (Nat.sub_add_cancel h))
            (S.sq m (i - m) (v (i - m)))
         else M.zero i)

/-- The first Wu sum: `Sq¹` vanishes on degree 0, and `Sq⁰` is the identity. -/
theorem wuSum_one {M : GradedF2Module.{u}} (S : SteenrodData M) (v : (n : Nat) → M.carrier n) :
    wuSum S v 1 2 = v 1 := by
  have hs1 : S.sq 1 0 (v 0) = M.zero 1 := S.sq_above 1 0 Nat.zero_lt_one _
  have hs0 : S.sq 0 1 (v 1) = v 1 := S.sq_zero_id 1 (v 1)
  show M.add 1 (M.add 1 (M.zero 1) (S.sq 0 1 (v 1))) (S.sq 1 0 (v 0)) = v 1
  rw [hs1, hs0, M.zero_add, M.add_comm, M.zero_add]

/-- Move a class to an equal degree. -/
def castDegree (M : GradedF2Module.{u}) {m n : Nat} (h : m = n) (x : M.carrier m) : M.carrier n :=
  _root_.cast (_root_.congrArg M.carrier h) x

theorem castDegree_eq_zero {M : GradedF2Module.{u}} {l m n : Nat} (h : l = n) (h' : m = n)
    {x : M.carrier l} (hx : castDegree M h x = castDegree M h' (M.zero m)) : x = M.zero l := by
  subst h'
  subst h
  exact hx

/-- The Wu formula on a closed manifold of dimension `dim`, with mod 2 cohomology that satisfies
Poincaré duality.  The Wu class `v_i` represents `Sq^i` into the top degree, that is
`v_i · x = Sq^i x` for `x` of degree `dim - i`, and the Stiefel-Whitney
classes are the total Steenrod square of the Wu classes, `w_i = Σ_k Sq^k v_{i-k}`. -/
structure WuFormula where
  /-- The dimension of the manifold. -/
  dim : Nat
  /-- Mod 2 cohomology. -/
  cohomology : GradedF2Module.{u}
  /-- Steenrod square operations. -/
  steenrod : SteenrodData cohomology
  /-- The cup product. -/
  cup : ∀ p q, cohomology.carrier p → cohomology.carrier q → cohomology.carrier (p + q)
  /-- It is additive in the first factor. -/
  cup_add_left : ∀ p q x y z, cup p q (cohomology.add p x y) z =
    cohomology.add _ (cup p q x z) (cup p q y z)
  /-- It is additive in the second factor. -/
  cup_add_right : ∀ p q x y z, cup p q x (cohomology.add q y z) =
    cohomology.add _ (cup p q x y) (cup p q x z)
  /-- Poincaré duality: a class whose products with all classes of the complementary degree are
  zero is zero. -/
  duality : ∀ i, i ≤ dim → ∀ a : cohomology.carrier i,
    (∀ x, cup i (dim - i) a x = cohomology.zero _) → a = cohomology.zero i
  /-- Stiefel-Whitney classes of the tangent bundle. -/
  swClass : (n : Nat) → cohomology.carrier n
  /-- Wu classes v_i. -/
  wuClass : (n : Nat) → cohomology.carrier n
  /-- `v_i · x = Sq^i x` in the top degree. -/
  wu_represents : ∀ i (h : i ≤ dim) (x : cohomology.carrier (dim - i)),
    Path (castDegree cohomology (Nat.add_sub_cancel' h) (cup i (dim - i) (wuClass i) x))
      (castDegree cohomology (Nat.sub_add_cancel h) (steenrod.sq i (dim - i) x))
  /-- The Wu formula, up to the top dimension. -/
  wu_formula : ∀ i, i ≤ dim → Path (wuSum steenrod wuClass i (i + 1)) (swClass i)

namespace WuFormula

variable (W : WuFormula.{u})

/-- In degree zero the Wu class is the Stiefel-Whitney class. -/
theorem sw_zero : W.swClass 0 = W.wuClass 0 := by
  have h := (W.wu_formula 0 (Nat.zero_le _)).toEq
  rw [← h]
  simp only [wuSum, Nat.le_refl, dite_true, W.cohomology.zero_add]
  have h0 := W.steenrod.sq_zero_id 0 (W.wuClass 0)
  exact h0

/-- In degree one too. -/
theorem sw_one (h1 : 1 ≤ W.dim) : W.swClass 1 = W.wuClass 1 :=
  (W.wu_formula 1 h1).toEq.symm.trans (wuSum_one W.steenrod W.wuClass)

/-- The Wu classes vanish above half the dimension, because `Sq^i` vanishes on degrees below
`i`. -/
theorem wuClass_vanish (i : Nat) (hi : i ≤ W.dim) (h : W.dim < 2 * i) :
    W.wuClass i = W.cohomology.zero i := by
  refine W.duality i hi _ fun x => ?_
  have h1 := (W.wu_represents i hi x).toEq
  rw [W.steenrod.sq_above i (W.dim - i) (by omega) x] at h1
  exact castDegree_eq_zero _ _ h1

/-- The Wu classes are determined by the squares and the product. -/
theorem wuClass_unique (i : Nat) (hi : i ≤ W.dim) (v : W.cohomology.carrier i)
    (hv : ∀ x, castDegree W.cohomology (Nat.add_sub_cancel' hi) (W.cup i (W.dim - i) v x) =
      castDegree W.cohomology (Nat.sub_add_cancel hi) (W.steenrod.sq i (W.dim - i) x)) :
    v = W.wuClass i := by
  have hc : ∀ {m n : Nat} (h : m = n) (x y : W.cohomology.carrier m),
      castDegree W.cohomology h x = castDegree W.cohomology h y → x = y := by
    intro m n h x y hxy
    subst h
    exact hxy
  have h0 : W.cohomology.add i v (W.wuClass i) = W.cohomology.zero i := by
    refine W.duality i hi _ fun x => ?_
    rw [W.cup_add_left, hc _ _ _ ((hv x).trans (W.wu_represents i hi x).toEq.symm),
      W.cohomology.add_self]
  calc v = W.cohomology.add i v (W.cohomology.zero i) := (W.cohomology.add_zero i v).symm
    _ = W.cohomology.add i (W.cohomology.add i v (W.wuClass i)) (W.wuClass i) := by
        rw [W.cohomology.add_assoc, W.cohomology.add_self]
    _ = W.wuClass i := by rw [h0, W.cohomology.zero_add]

/-- `sw_one` as a computational path. -/
noncomputable def sw_one_path (h1 : 1 ≤ W.dim) : Path (W.swClass 1) (W.wuClass 1) :=
  Path.stepChain (W.sw_one h1)

end WuFormula

/-! ### Real projective space -/

/-- The parity of a natural number, in ℤ/2. -/
def parity (n : Nat) : F2 :=
  n % 2 == 1

/-- The cohomology of infinite real projective space, ℤ/2 in each degree.  Up to
degree `n` it is the cohomology of `RPⁿ`. -/
def projectiveModule : GradedF2Module.{0} where
  carrier := fun _ => F2
  zero := fun _ => false
  add := fun _ x y => xor x y
  smul := fun _ c x => c && x
  add_comm := fun _ x y => by cases x <;> cases y <;> rfl
  add_assoc := fun _ x y z => by cases x <;> cases y <;> cases z <;> rfl
  zero_add := fun _ x => by cases x <;> rfl
  add_self := fun _ x => by cases x <;> rfl
  smul_zero_val := fun _ x => by cases x <;> rfl
  smul_one := fun _ x => by cases x <;> rfl

/-- The Steenrod squares there: `Sq^i (a^n) = C(n, i) a^(n+i)`. -/
def projectiveSteenrod : SteenrodData projectiveModule where
  sq := fun i n x => parity (n.choose i) && x
  sq_map_zero := fun i n => by
    show (parity (n.choose i) && false) = false
    cases parity (n.choose i) <;> rfl
  sq_map_add := fun i n x y => by
    show (parity (n.choose i) && xor x y) =
      xor (parity (n.choose i) && x) (parity (n.choose i) && y)
    cases parity (n.choose i) <;> cases x <;> cases y <;> rfl
  sq_zero_id := fun n x => by
    show (parity (n.choose 0) && x) = x
    rw [Nat.choose_zero_right]
    cases x <;> rfl
  sq_above := fun i n h x => by
    show (parity (n.choose i) && x) = false
    rw [Nat.choose_eq_zero_of_lt h]
    rfl

/-- Parity of a sum. -/
theorem parity_add (m n : Nat) : parity (m + n) = xor (parity m) (parity n) := by
  unfold parity
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one n with h' | h' <;> rw [Nat.add_mod, h, h'] <;> rfl

/-- Parity of a product. -/
theorem parity_mul (m n : Nat) : parity (m * n) = (parity m && parity n) := by
  unfold parity
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one n with h' | h' <;> rw [Nat.mul_mod, h, h'] <;> rfl

/-- The partial sums of the Cartan formula for projective space are partial Vandermonde sums. -/
theorem projective_cartanPartial (k p q : Nat) (x y : F2) (m : Nat) (hm : m ≤ k + 1) :
    @Eq F2 (cartanPartial projectiveSteenrod (fun _ _ (x y : F2) => x && y) k p q x y m)
      (parity (∑ i ∈ Finset.range m, p.choose i * q.choose (k - i)) && (x && y)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have h : m ≤ k := Nat.le_of_succ_le_succ hm
      have h1 : @Eq F2
          (cartanPartial projectiveSteenrod (fun _ _ (x y : F2) => x && y) k p q x y (m + 1))
          (xor (cartanPartial projectiveSteenrod (fun _ _ (x y : F2) => x && y) k p q x y m : F2)
            ((parity (p.choose m) && x) && (parity (q.choose (k - m)) && y))) :=
        _root_.congrArg (xor (cartanPartial projectiveSteenrod
          (fun _ _ (x y : F2) => x && y) k p q x y m : F2)) (dif_pos h)
      rw [h1, ih (Nat.le_of_succ_le hm), Finset.sum_range_succ, parity_add, parity_mul]
      cases parity (∑ i ∈ Finset.range m, p.choose i * q.choose (k - i)) <;>
        cases parity (p.choose m) <;> cases parity (q.choose (k - m)) <;> cases x <;> cases y <;>
        rfl

/-- The cohomology of infinite projective space with its products `aᵖ aᵠ = aᵖ⁺ᵠ`.  The Cartan
formula is Vandermonde's identity modulo 2. -/
noncomputable def projectiveCup : CupSteenrodData projectiveModule where
  toSteenrodData := projectiveSteenrod
  cup := fun _ _ (x y : F2) => (x && y : F2)
  cup_add_left := fun _ _ (x x' y : F2) => by
    show (xor x x' && y) = xor (x && y) (x' && y)
    cases x <;> cases x' <;> cases y <;> rfl
  cup_add_right := fun _ _ (x y y' : F2) => by
    show (x && xor y y') = xor (x && y) (x && y')
    cases x <;> cases y <;> cases y' <;> rfl
  one := (true : F2)
  cup_one := fun _ (x : F2) => by
    show (x && true) = x
    cases x <;> rfl
  cup_comm := fun _ _ (x y : F2) => heq_of_eq (by
    show (x && y) = (y && x)
    cases x <;> cases y <;> rfl)
  cup_assoc := fun _ _ _ (x y z : F2) => heq_of_eq (by
    show ((x && y) && z) = (x && (y && z))
    cases x <;> cases y <;> cases z <;> rfl)
  cartan := fun k p q x y => Path.stepChain (by
    refine Eq.trans ?_ (projective_cartanPartial k p q x y (k + 1) (Nat.le_refl _)).symm
    show (parity ((p + q).choose k) && _) = _
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk])
  sq_top := fun n x => Path.stepChain (by
    show (parity (n.choose n) && x : F2) = (x && x)
    rw [Nat.choose_self]
    cases x <;> rfl)

/-- The Wu classes of `RPⁿ`: `v_i = C(n - i, i) a^i`. -/
def projectiveWuClass (n i : Nat) : F2 :=
  parity ((n - i).choose i)

/-- The Stiefel-Whitney classes of `RPⁿ`: `w_i = C(n + 1, i) a^i`. -/
def projectiveSwClass (n i : Nat) : F2 :=
  parity ((n + 1).choose i)

/-- The Wu class represents the top Steenrod square: `Sq^i` of the generator in
degree `n - i` is `v_i` times it. -/
theorem projectiveWuClass_represents (n i : Nat) :
    projectiveSteenrod.sq i (n - i) (true : F2) = projectiveWuClass n i := by
  show (parity ((n - i).choose i) && true) = parity ((n - i).choose i)
  cases parity ((n - i).choose i) <;> rfl

/-- Whether the Wu sum of `RPⁿ` in degree `i` is its Stiefel-Whitney class. -/
noncomputable def projectiveWuCheck (n i : Nat) : Bool :=
  Bool.xor (wuSum projectiveSteenrod (projectiveWuClass n) i (i + 1))
    (projectiveSwClass n i)

/-- The Wu sums of `RPⁿ` are its Stiefel-Whitney classes, checked for `n ≤ 8`. -/
theorem projective_wuSum (n : Nat) (hn : n ≤ 8) (i : Nat) (hi : i ≤ n) :
    @Eq F2 (wuSum projectiveSteenrod (projectiveWuClass n) i (i + 1))
      (projectiveSwClass n i) := by
  have key : ∀ n : Fin 9, ∀ i : Fin 9, i.1 ≤ n.1 →
      projectiveWuCheck n.1 i.1 = false := by
    decide +kernel
  have h := key ⟨n, Nat.lt_succ_of_le hn⟩ ⟨i, Nat.lt_succ_of_le (Nat.le_trans hi hn)⟩ hi
  have hx : ∀ x y : Bool, Bool.xor x y = false → x = y := by decide
  exact hx _ _ h

/-- The Wu formula for real projective space of dimension at most 8. -/
noncomputable def projectiveWu (n : Nat) (hn : n ≤ 8) : WuFormula.{0} where
  dim := n
  cohomology := projectiveModule
  steenrod := projectiveSteenrod
  cup := fun _ _ (x y : F2) => (x && y : F2)
  cup_add_left := fun p q => projectiveCup.cup_add_left p q
  cup_add_right := fun p q => projectiveCup.cup_add_right p q
  duality := fun i _ (a : F2) h => by
    have h1 : (a && true) = false := h (true : F2)
    show a = false
    cases a
    · rfl
    · exact h1
  swClass := projectiveSwClass n
  wuClass := projectiveWuClass n
  wu_represents := fun i hi (x : F2) => Path.stepChain rfl
  wu_formula := fun i hi => Path.stepChain (projective_wuSum n hn i hi)

/-- On the projective plane `w₁` is not zero, so no choice of Wu classes with
`v₁ = 0` satisfies the Wu formula. -/
theorem no_wuFormula_with_v_one_zero (v : Nat → F2) (hv : v 1 = false) :
    ¬ ∀ i ≤ 2, wuSum projectiveSteenrod v i (i + 1) = (projectiveSwClass 2 i : F2) := by
  intro h
  have h1 : projectiveSwClass 2 1 = v 1 :=
    (h 1 (Nat.le_succ 1)).symm.trans (wuSum_one projectiveSteenrod v)
  rw [hv] at h1
  revert h1
  decide

end Wu

/-! ## Summary

We define Thom spaces, Thom classes and Thom isomorphisms, record Thom spectra (MO/MU) and
Pontryagin-Thom data, and state the Wu formula for Steenrod squares and
Stiefel-Whitney classes, with real projective spaces as examples.
-/

end ThomSpectra
end Homotopy
end Path
end ComputationalPaths
