/-
# Characteristic Numbers via Computational Paths

This module formalizes characteristic numbers — numerical invariants obtained
by evaluating characteristic classes on the fundamental class. We define
Stiefel-Whitney numbers, Pontryagin numbers, Chern numbers, and formalize
the Hirzebruch signature theorem, the Todd genus, and genera as ring
homomorphisms from the cobordism ring.

## Mathematical Background

For a closed oriented n-manifold M with fundamental class [M] ∈ H_n(M; ℤ):
- **Stiefel-Whitney numbers**: ⟨w_{i₁} ⋯ w_{iₖ}, [M]⟩ ∈ ℤ/2
- **Pontryagin numbers**: ⟨p_{i₁} ⋯ p_{iₖ}, [M]⟩ ∈ ℤ (for 4k-manifolds)
- **Chern numbers**: ⟨c_{i₁} ⋯ c_{iₖ}, [M]⟩ ∈ ℤ (for complex manifolds)
- **Hirzebruch signature theorem**: σ(M) = ⟨L(p₁,…,pₖ), [M]⟩
- **Todd genus**: Td(M) = ⟨td(c₁,…,cₖ), [M]⟩
- **Genera**: ring homomorphisms Ω_* → R from the cobordism ring

## Main results

- `SurfaceIndexTheorem.unique`: the Chern numbers of a complex surface determine its
  Todd genus and its signature
- `projectivePlaneIndex`, `productOfCurvesIndex`: the values for `CP²` and for
  products of curves
- `no_surface_nine_four`: some pairs of numbers are excluded by Noether's formula
- `curveGenus`: a genus on products of curves

## References

- Milnor-Stasheff, "Characteristic Classes"
- Hirzebruch, "Topological Methods in Algebraic Geometry"
- Stong, "Notes on Cobordism Theory"
-/

import ComputationalPaths.Path.Basic.Core
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace ComputationalPaths
namespace Path
namespace Topology
namespace CharacteristicNumbers

universe u

/-! ## Manifold with Fundamental Class -/

/-- A closed manifold equipped with a fundamental class. -/
structure ManifoldWithFundClass (n : Nat) where
  /-- Carrier type. -/
  carrier : Type u
  /-- Cohomology ring carrier. -/
  cohomology : Nat → Type u
  /-- Cup product. -/
  cup : {p q : Nat} → cohomology p → cohomology q → cohomology (p + q)
  /-- The fundamental class [M] ∈ H_n. -/
  fundClass : cohomology n
  /-- Evaluation pairing ⟨α, [M]⟩. -/
  eval : cohomology n → Int

/-- An orientation on a manifold with fundamental class. -/
structure OrientedManifold.{u_1} (n : Nat) extends ManifoldWithFundClass.{u_1} n where
  /-- Evaluation against the orientation-reversed fundamental class `-[M]`. -/
  revEval : cohomology n → Int
  /-- Reversing the orientation changes the sign of every characteristic number. -/
  orient_eval : ∀ α : cohomology n, Path (revEval α) (-(eval α))

/-- The two evaluations cancel. -/
theorem OrientedManifold.eval_add_revEval {n : Nat} (M : OrientedManifold.{u} n)
    (α : M.cohomology n) : M.eval α + M.revEval α = 0 := by
  have h := (M.orient_eval α).toEq
  omega

/-! ## Stiefel-Whitney Numbers -/

/-- Stiefel-Whitney classes for a manifold. -/
structure SWClasses (n : Nat) (M : ManifoldWithFundClass n) where
  /-- The i-th Stiefel-Whitney class w_i ∈ H^i(M; ℤ/2). -/
  sw : (i : Nat) → M.cohomology i
  /-- Numeric shadow of the `i`-th Stiefel–Whitney class evaluation. -/
  swEval : Nat → Int
  /-- `w₀ = 1`: the zeroth class is the unit — a genuine value-level `Int` path
      `swEval 0 ⤳ 1`, replacing the old `True` placeholder. -/
  sw_zero_is_unit : Path (swEval 0) 1
  /-- `wᵢ = 0` for `i > n`: above the dimension the class vanishes — a genuine
      value-level `Int` path `swEval i ⤳ 0`. -/
  sw_vanish : ∀ i, i > n → Path (swEval i) 0

/-- A partition of n (for specifying which characteristic numbers to evaluate). -/
structure Partition (n : Nat) where
  /-- Parts. -/
  parts : List Nat
  /-- Parts sum to n. -/
  sum_eq : parts.sum = n

/-- Stiefel-Whitney numbers of a manifold. -/
structure SWNumbers (n : Nat) (M : ManifoldWithFundClass n) where
  /-- SW class data. -/
  classes : SWClasses n M
  /-- The SW number for a partition I of n: ⟨w_{i₁}⋯w_{iₖ}, [M]⟩ mod 2. -/
  swNumber : Partition n → Fin 2

/-- Cobordism invariance of SW numbers: cobordant manifolds have
    the same Stiefel-Whitney numbers (Thom's theorem). -/
structure SWCobordismInvariance.{u_1, u_2} (n : Nat) where
  /-- Two manifolds with SW numbers. -/
  m1 : ManifoldWithFundClass.{u_1} n
  m2 : ManifoldWithFundClass.{u_2} n
  sw1 : SWNumbers n m1
  sw2 : SWNumbers n m2
  /-- If cobordant, all SW numbers agree. -/
  invariance : ∀ p : Partition n, sw1.swNumber p = sw2.swNumber p

/-! ## Pontryagin Numbers -/

/-- Pontryagin classes for a 4k-manifold. -/
structure PontryaginClasses (k : Nat) (M : OrientedManifold (4 * k)) where
  /-- The i-th Pontryagin class p_i ∈ H^{4i}(M; ℤ). -/
  pont : (i : Nat) → M.cohomology (4 * i)
  /-- Numeric shadow of the `i`-th Pontryagin class evaluation. -/
  pontEval : Nat → Int
  /-- `p₀ = 1`: a genuine value-level `Int` path `pontEval 0 ⤳ 1`. -/
  pont_zero_is_unit : Path (pontEval 0) 1
  /-- `pᵢ = 0` for `4i > 4k`: a genuine value-level `Int` vanishing path. -/
  pont_vanish : ∀ i, 4 * i > 4 * k → Path (pontEval i) 0

/-- Pontryagin numbers of an oriented 4k-manifold. -/
structure PontryaginNumbers (k : Nat) (M : OrientedManifold (4 * k)) where
  /-- Pontryagin class data. -/
  classes : PontryaginClasses k M
  /-- The Pontryagin number for a partition I of k: ⟨p_{i₁}⋯p_{iₖ}, [M]⟩ ∈ ℤ. -/
  pontNumber : Partition k → Int

/-- Cobordism invariance of Pontryagin numbers. -/
structure PontCobordismInvariance.{u_1, u_2} (k : Nat) where
  /-- Two oriented manifolds. -/
  m1 : OrientedManifold.{u_1} (4 * k)
  m2 : OrientedManifold.{u_2} (4 * k)
  pn1 : PontryaginNumbers k m1
  pn2 : PontryaginNumbers k m2
  /-- All Pontryagin numbers agree. -/
  invariance : ∀ p : Partition k, pn1.pontNumber p = pn2.pontNumber p

/-! ## Chern Numbers -/

/-- A complex manifold of complex dimension n. -/
structure ComplexManifold.{u_1} (n : Nat) extends OrientedManifold.{u_1} (2 * n)

/-- Chern classes for a complex manifold. -/
structure ChernClasses (n : Nat) (M : ComplexManifold n) where
  /-- The i-th Chern class c_i ∈ H^{2i}(M; ℤ). -/
  chern : (i : Nat) → M.cohomology (2 * i)
  /-- Numeric shadow of the `i`-th Chern class evaluation. -/
  chernEval : Nat → Int
  /-- `c₀ = 1`: a genuine value-level `Int` path `chernEval 0 ⤳ 1`. -/
  chern_zero_is_unit : Path (chernEval 0) 1
  /-- `cᵢ = 0` for `i > n`: a genuine value-level `Int` vanishing path. -/
  chern_vanish : ∀ i, i > n → Path (chernEval i) 0

/-- Chern numbers of a complex manifold. -/
structure ChernNumbers (n : Nat) (M : ComplexManifold n) where
  /-- Chern class data. -/
  classes : ChernClasses n M
  /-- The Chern number for a partition I of n: ⟨c_{i₁}⋯c_{iₖ}, [M]⟩ ∈ ℤ. -/
  chernNumber : Partition n → Int

/-! ## Hirzebruch Signature Theorem -/

/-- The signature of a 4k-manifold: σ(M) = #positive - #negative eigenvalues
    of the intersection form on H^{2k}. -/
structure SignatureData (k : Nat) (M : OrientedManifold (4 * k)) where
  /-- The signature value. -/
  signature : Int
  /-- Positive eigenvalue count. -/
  positive : Nat
  /-- Negative eigenvalue count. -/
  negative : Nat
  /-- Signature = positive - negative. -/
  sig_eq : signature = Int.ofNat positive - Int.ofNat negative

/-- The L-polynomial evaluated on Pontryagin classes. -/
structure LPolynomial (k : Nat) (M : OrientedManifold (4 * k)) where
  /-- Pontryagin class data. -/
  pontClasses : PontryaginClasses k M
  /-- The L-genus: ⟨L(p₁,…,pₖ), [M]⟩. -/
  lGenus : Int

/-- Hirzebruch signature theorem: σ(M) = L-genus of M. -/
structure HirzebruchSignature (k : Nat) (M : OrientedManifold (4 * k)) where
  /-- Signature data. -/
  sigData : SignatureData k M
  /-- L-polynomial data. -/
  lPoly : LPolynomial k M
  /-- The theorem: σ(M) = ⟨L(p₁,…,pₖ), [M]⟩. -/
  theorem_eq : Path sigData.signature lPoly.lGenus

/-- The Hirzebruch signature theorem holds. -/
noncomputable def hirzebruch_signature_eq (k : Nat) (M : OrientedManifold (4 * k))
    (H : HirzebruchSignature k M) :
    Path H.sigData.signature H.lPoly.lGenus :=
  H.theorem_eq

/-! ## Todd Genus and Hirzebruch-Riemann-Roch -/

/-- The Todd class evaluated on a complex manifold. -/
structure ToddGenus (n : Nat) (M : ComplexManifold n) where
  /-- Chern class data. -/
  chernData : ChernClasses n M
  /-- The Todd genus: Td(M) = ⟨td(c₁,…,cₙ), [M]⟩. -/
  toddValue : Int

/-- Hirzebruch-Riemann-Roch structure: χ(M, E) = ⟨ch(E)·td(M), [M]⟩. -/
structure HirzebruchRiemannRoch (n : Nat) (M : ComplexManifold n) where
  /-- Todd genus data. -/
  todd : ToddGenus n M
  /-- Euler characteristic of a holomorphic vector bundle. -/
  eulerChar : Int
  /-- Chern character contribution. -/
  chernChar : Int
  /-- The HRR formula. -/
  hrr_eq : Path eulerChar chernChar

/-! ## Chern numbers of complex surfaces -/

/-- The Chern numbers of a complex surface. -/
@[ext] structure SurfaceChernNumbers where
  /-- The number `c₁²`. -/
  c1sq : Int
  /-- The number `c₂`, the Euler characteristic. -/
  c2 : Int

/-- The first Pontryagin number `p₁ = c₁² - 2 c₂`. -/
def SurfaceChernNumbers.p1 (S : SurfaceChernNumbers) : Int :=
  S.c1sq - 2 * S.c2

/-- Riemann-Roch for a complex surface: Noether's formula and the signature theorem. -/
structure SurfaceIndexTheorem (S : SurfaceChernNumbers) where
  /-- The Todd genus, the holomorphic Euler characteristic. -/
  todd : Int
  /-- The signature. -/
  signature : Int
  /-- Noether's formula `12 χ = c₁² + c₂`. -/
  noether : Path (12 * todd) (S.c1sq + S.c2)
  /-- The signature theorem `3 σ = p₁`. -/
  hirzebruch : Path (3 * signature) S.p1

/-- The Todd genus and the signature are determined by the Chern numbers. -/
theorem SurfaceIndexTheorem.unique {S : SurfaceChernNumbers}
    (I J : SurfaceIndexTheorem S) : I.todd = J.todd ∧ I.signature = J.signature := by
  have h1 := I.noether.toEq
  have h2 := J.noether.toEq
  have h3 := I.hirzebruch.toEq
  have h4 := J.hirzebruch.toEq
  constructor <;> omega

/-- The relation `4 χ = σ + e` between the Todd genus, the signature and the Euler
characteristic. -/
theorem SurfaceIndexTheorem.four_todd {S : SurfaceChernNumbers}
    (I : SurfaceIndexTheorem S) : 4 * I.todd = I.signature + S.c2 := by
  have h1 := I.noether.toEq
  have h3 := I.hirzebruch.toEq
  unfold SurfaceChernNumbers.p1 at h3
  omega

/-- The Chern number of `CPⁿ` for a partition, up to the sign that is always positive:
the total Chern class is `(1 + x)^(n + 1)`, so `c_i = C(n + 1, i) x^i`. -/
def cpChern (n : Nat) (p : Partition n) : Int :=
  ((p.parts.map (fun i => (n + 1).choose i)).prod : Nat)

/-- The Chern numbers of the projective plane. -/
def projectivePlane : SurfaceChernNumbers where
  c1sq := cpChern 2 ⟨[1, 1], rfl⟩
  c2 := cpChern 2 ⟨[2], rfl⟩

/-- They are 9 and 3. -/
theorem projectivePlane_values : projectivePlane = ⟨9, 3⟩ := by
  have h1 : cpChern 2 ⟨[1, 1], rfl⟩ = 9 := by decide
  have h2 : cpChern 2 ⟨[2], rfl⟩ = 3 := by decide
  unfold projectivePlane
  rw [h1, h2]

/-- The projective plane has Todd genus 1 and signature 1. -/
noncomputable def projectivePlaneIndex : SurfaceIndexTheorem projectivePlane where
  todd := 1
  signature := 1
  noether := Path.stepChain (by rw [projectivePlane_values]; decide)
  hirzebruch := Path.stepChain (by rw [projectivePlane_values]; decide)

/-- The Chern numbers of a product of two curves of genus `g` and `h`. -/
def productOfCurves (g h : Nat) : SurfaceChernNumbers where
  c1sq := 8 * (1 - (g : Int)) * (1 - (h : Int))
  c2 := (2 - 2 * (g : Int)) * (2 - 2 * (h : Int))

/-- A product of curves has signature 0, and its Todd genus is the product of the Todd
genera `1 - g` and `1 - h`. -/
noncomputable def productOfCurvesIndex (g h : Nat) :
    SurfaceIndexTheorem (productOfCurves g h) where
  todd := (1 - (g : Int)) * (1 - (h : Int))
  signature := 0
  noether := Path.stepChain (by unfold productOfCurves; ring)
  hirzebruch := Path.stepChain (by unfold productOfCurves SurfaceChernNumbers.p1; ring)

/-- The projective plane doesn't have the Chern numbers of a product of curves. -/
theorem projectivePlane_ne_product (g h : Nat) :
    projectivePlane ≠ productOfCurves g h := by
  intro he
  have h2 : ∀ S : SurfaceChernNumbers, S = productOfCurves g h →
      ∀ I : SurfaceIndexTheorem S, I.signature = 0 := by
    rintro S rfl I
    exact (I.unique (productOfCurvesIndex g h)).2
  have h3 : projectivePlaneIndex.signature = 0 := h2 _ he _
  exact absurd (show (1 : Int) = 0 from h3) (by decide)

/-- No complex surface has Chern numbers 9 and 4: Noether's formula would give a
fractional Todd genus. -/
theorem no_surface_nine_four : ¬ Nonempty (SurfaceIndexTheorem ⟨9, 4⟩) := by
  rintro ⟨I⟩
  have h : 12 * I.todd = 13 := I.noether.toEq
  omega

/-! ## Genera as Ring Homomorphisms -/

/-- A genus on a class of manifolds that is closed under products. -/
structure Genus where
  /-- The manifolds of each dimension. -/
  manifold : Nat → Type u
  /-- The product. -/
  prod : {m n : Nat} → manifold m → manifold n → manifold (m + n)
  /-- Target ring. -/
  target : Type u
  /-- Its multiplication. -/
  targetMul : target → target → target
  /-- The genus of a manifold. -/
  genusValue : {n : Nat} → manifold n → target
  /-- Multiplicativity: φ(M × N) = φ(M) · φ(N). -/
  multiplicative : ∀ {m n : Nat} (M : manifold m) (N : manifold n),
    Path (genusValue (prod M N)) (targetMul (genusValue M) (genusValue N))

/-- Products of `n` curves, given by the list of genera. -/
def CurveProduct (n : Nat) : Type :=
  {l : List Nat // l.length = n}

/-- The product of two such products. -/
def CurveProduct.prod {m n : Nat} (M : CurveProduct m) (N : CurveProduct n) :
    CurveProduct (m + n) :=
  ⟨M.1 ++ N.1, by rw [List.length_append, M.2, N.2]⟩

/-- A multiplicative invariant of curves gives a genus on products of curves. -/
noncomputable def curveGenus (φ : Nat → Int) : Genus.{0} where
  manifold := CurveProduct
  prod := CurveProduct.prod
  target := Int
  targetMul := fun x y => x * y
  genusValue := fun M => (M.1.map φ).prod
  multiplicative := fun M N => Path.stepChain (by
    show ((M.1 ++ N.1).map φ).prod = _
    rw [List.map_append, List.prod_append])

/-- The Todd genus on products of curves. -/
noncomputable def toddCurveGenus : Genus.{0} :=
  curveGenus (fun g => 1 - (g : Int))

/-- On a product of two curves it agrees with Noether's formula. -/
noncomputable def toddCurveGenus_eq (g h : Nat) :
    Path (toddCurveGenus.genusValue (n := 2) (⟨[g, h], rfl⟩ : CurveProduct 2))
      (productOfCurvesIndex g h).todd :=
  Path.stepChain (by
    show (([g, h] : List Nat).map (fun x : Nat => 1 - (x : Int))).prod = _
    simp [productOfCurvesIndex])

/-- The sum of the genera of the factors is not multiplicative, so it isn't a genus. -/
theorem sum_of_genera_not_multiplicative :
    ¬ ∀ (M N : CurveProduct 1), ((M.prod N).1.sum : Nat) = M.1.sum * N.1.sum := by
  intro h
  have h1 : (([1] ++ [1] : List Nat)).sum = [1].sum * [1].sum := h ⟨[1], rfl⟩ ⟨[1], rfl⟩
  exact absurd h1 (by decide)

/-! ## Cobordism invariance

The structures above record these theorems of topology as data. -/

/-- Stiefel-Whitney numbers are cobordism invariants. -/
theorem sw_numbers_cobordism_invariant_theorem (n : Nat)
    (S : SWCobordismInvariance.{u} n) (p : Partition n) :
    S.sw1.swNumber p = S.sw2.swNumber p :=
  S.invariance p

/-- Pontryagin numbers are cobordism invariants. -/
theorem pontryagin_numbers_cobordism_invariant_theorem (k : Nat)
    (P : PontCobordismInvariance.{u} k) (p : Partition k) :
    P.pn1.pontNumber p = P.pn2.pontNumber p :=
  P.invariance p

/-- The class `c₀` is 1. -/
noncomputable def chern_numbers_zero_is_unit (n : Nat)
    (M : ComplexManifold.{u} n) (C : ChernNumbers n M) :
    Path (C.classes.chernEval 0) 1 :=
  C.classes.chern_zero_is_unit

/-- The Hirzebruch-Riemann-Roch formula that the data records. -/
noncomputable def todd_genus_hrr_theorem_statement (n : Nat)
    (M : ComplexManifold.{u} n) (H : HirzebruchRiemannRoch n M) :
    Path H.eulerChar H.chernChar :=
  H.hrr_eq

end CharacteristicNumbers
end Topology
end Path
end ComputationalPaths
