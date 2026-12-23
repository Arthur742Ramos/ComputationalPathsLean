/-
# Thom Spectra and Thom Isomorphism

This module provides lightweight data structures for Thom spaces, Thom classes,
the Thom isomorphism, Thom spectra (MO/MU), the Pontryagin-Thom construction,
and the Wu formula relating Steenrod squares to Stiefel-Whitney classes.

## Key Results

- `ThomSpace`, `ThomClass`, `ThomIsomorphism`
- `ThomSpectrumMO`, `ThomSpectrumMU`: recorded data; for MO, level `n` is the Thom space of
  a bundle of rank `n`, and for MU, level `2n` is the recorded Thom space of a bundle of real
  rank `2n`
- `PontryaginThomConstruction`
- `WuFormula`: the Stiefel-Whitney classes are the Steenrod squares of the Wu
  classes
- `WuFormula.sw_one`: `w₁ = v₁`
- `projectiveWu`: the Wu formula for real projective space of dimension at most 8
- `no_wuFormula_with_v_one_zero`: on the projective plane `v₁` can't be zero

## References

- Thom, "Quelques proprietes globales des varietes differentiables"
- Milnor-Stasheff, "Characteristic Classes"
- Switzer, "Algebraic Topology - Homotopy and Homology"
- May, "A Concise Course in Algebraic Topology"
-/

import ComputationalPaths.Path.Homotopy.VectorBundle
import ComputationalPaths.Path.Homotopy.GeneralizedCohomology
import ComputationalPaths.Path.Homotopy.StableHomotopy
import ComputationalPaths.Path.Homotopy.BordismTheory
import ComputationalPaths.Path.Homotopy.CobordismTheory
import ComputationalPaths.Path.Algebra.CharacteristicClasses
import ComputationalPaths.Path.Algebra.SteenrodOperations
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Data.Nat.Choose.Basic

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

/-- Thom space data for a vector bundle. -/
structure ThomSpace.{u_1} {K B Total V : Type u} (bundle : VectorBundleData K B Total V) where
  /-- The pointed Thom space. -/
  space : Pointed.{u_1}
  /-- The zero section map into the Thom space. -/
  zeroMap : B → space.carrier

notation "Th(" bundle ")" => ThomSpace bundle

namespace ThomSpace

variable {K B Total V : Type u} {bundle : VectorBundleData K B Total V}

/-- The basepoint of the Thom space. -/
noncomputable def basepoint (Th : ThomSpace bundle) : Th.space.carrier :=
  Th.space.pt

end ThomSpace

/-! ## Thom class and Thom isomorphism -/

/-- A Thom class for a Thom space in a reduced cohomology theory. -/
structure ThomClass (H : ReducedCohomologyTheory) {K B Total V : Type u}
    (bundle : VectorBundleData K B Total V) (Th : ThomSpace bundle) where
  /-- Degree shift. -/
  degree : Nat
  /-- The Thom class element. -/
  thom : H.cohomology degree Th.space
  /-- Normalization: the Thom class lives in the degree matching the bundle
      rank. -/
  normalized : Path degree bundle.rank

/-- Thom isomorphism data for a Thom space. -/
structure ThomIsomorphism (H : ReducedCohomologyTheory) {K B Total V : Type u}
    (bundle : VectorBundleData K B Total V) (Th : ThomSpace bundle) (b0 : B) where
  /-- Degree shift. -/
  degree : Nat
  /-- The Thom class. -/
  thomClass : H.cohomology degree Th.space
  /-- Cohomology isomorphism H^n(B) ~ H^{n+degree}(Th). -/
  iso : (n : Nat) →
    PathSimpleEquiv (H.cohomology n (basePointed B b0))
      (H.cohomology (n + degree) Th.space)
  /-- The degree shift is the rank of the bundle. -/
  degree_eq : Path degree bundle.rank

namespace ThomIsomorphism

variable {H : ReducedCohomologyTheory} {K B Total V : Type u}
    {bundle : VectorBundleData K B Total V} {Th : ThomSpace bundle} {b0 : B}

/-- Left inverse path for the Thom isomorphism. -/
noncomputable def left_inv_path (T : ThomIsomorphism H bundle Th b0) (n : Nat)
    (x : H.cohomology n (basePointed B b0)) :
    Path ((T.iso n).invFun ((T.iso n).toFun x)) x :=
  (T.iso n).left_inv x

/-- Right inverse path for the Thom isomorphism. -/
noncomputable def right_inv_path (T : ThomIsomorphism H bundle Th b0) (n : Nat)
    (y : H.cohomology (n + T.degree) Th.space) :
    Path ((T.iso n).toFun ((T.iso n).invFun y)) y :=
  (T.iso n).right_inv y

/-- Two Thom isomorphisms for the same bundle shift degrees by the same amount. -/
noncomputable def degree_unique (T T' : ThomIsomorphism H bundle Th b0) :
    Path T.degree T'.degree :=
  Path.trans T.degree_eq (Path.symm T'.degree_eq)

/-- The Thom class of a Thom isomorphism, as a `ThomClass`. -/
noncomputable def toThomClass (T : ThomIsomorphism H bundle Th b0) :
    ThomClass H bundle Th where
  degree := T.degree
  thom := T.thomClass
  normalized := T.degree_eq

end ThomIsomorphism

/-! ## Thom spectra -/

/-- Data for the Thom spectrum MO (unoriented cobordism), from `CobordismTheory`. -/
abbrev ThomSpectrumMO := CobordismTheory.ThomSpectrumMO

/-- Data for the Thom spectrum MU (complex cobordism): a spectrum whose level `2n` is
the recorded Thom space of a bundle of real rank `2n`.

This does not characterize MU.  `ThomSpace` records a pointed type with a zero section,
not the one-point compactification of the fibres, and nothing here says that the bundle
is the universal one over `BU(n)` or how the structure maps act on Thom spaces. -/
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
    {H : ReducedCohomologyTheory} (n : Nat) {b0 : M.base n}
    (T : ThomIsomorphism H (M.bundle n) (M.thom n) b0) : Path T.degree (2 * n) :=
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
          _root_.cast (_root_.congrArg M.carrier (Nat.sub_add_cancel h)) (S.sq m (i - m) (v (i - m)))
         else M.zero i)

/-- The Wu formula on a closed manifold of dimension `dim`: the Stiefel-Whitney
classes are the total Steenrod square of the Wu classes, `w_i = Σ_k Sq^k v_{i-k}`. -/
structure WuFormula where
  /-- The dimension of the manifold. -/
  dim : Nat
  /-- Mod 2 cohomology. -/
  cohomology : GradedF2Module.{u}
  /-- Steenrod square operations. -/
  steenrod : SteenrodData cohomology
  /-- Stiefel-Whitney classes of the tangent bundle. -/
  swClass : (n : Nat) → cohomology.carrier n
  /-- Wu classes v_i. -/
  wuClass : (n : Nat) → cohomology.carrier n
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

/-- In degree one too: `Sq¹` vanishes on degree 0, and `Sq⁰` is the identity. -/
theorem sw_one (h1 : 1 ≤ W.dim) : W.swClass 1 = W.wuClass 1 := by
  have h := (W.wu_formula 1 h1).toEq
  rw [← h]
  have hs1 : W.steenrod.sq 1 0 (W.wuClass 0) = W.cohomology.zero 1 :=
    W.steenrod.sq_above 1 0 Nat.zero_lt_one _
  have hs0 : W.steenrod.sq 0 1 (W.wuClass 1) = W.wuClass 1 :=
    W.steenrod.sq_zero_id 1 (W.wuClass 1)
  show W.cohomology.add 1
      (W.cohomology.add 1 (W.cohomology.zero 1) (W.steenrod.sq 0 1 (W.wuClass 1)))
      (W.steenrod.sq 1 0 (W.wuClass 0)) = W.wuClass 1
  rw [hs1, hs0, W.cohomology.zero_add, W.cohomology.add_comm, W.cohomology.zero_add]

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
  swClass := projectiveSwClass n
  wuClass := projectiveWuClass n
  wu_formula := fun i hi => Path.stepChain (projective_wuSum n hn i hi)

/-- On the projective plane `w₁` is not zero, so no choice of Wu classes with
`v₁ = 0` satisfies the Wu formula. -/
theorem no_wuFormula_with_v_one_zero (v : Nat → F2) (hv : v 1 = false) :
    ¬ ∀ i ≤ 2, wuSum projectiveSteenrod v i (i + 1) = (projectiveSwClass 2 i : F2) := by
  intro h
  let W : WuFormula.{0} :=
    { dim := 2
      cohomology := projectiveModule
      steenrod := projectiveSteenrod
      swClass := projectiveSwClass 2
      wuClass := v
      wu_formula := fun i hi => Path.stepChain (h i hi) }
  have h1 : projectiveSwClass 2 1 = v 1 := W.sw_one (Nat.le_succ 1)
  rw [hv] at h1
  revert h1
  decide

end Wu

/-! ## Summary

We record Thom spaces, Thom classes, Thom isomorphisms, Thom spectra (MO/MU) and
Pontryagin-Thom data, and state the Wu formula for Steenrod squares and
Stiefel-Whitney classes, with real projective spaces as examples.
-/

end ThomSpectra
end Homotopy
end Path
end ComputationalPaths
