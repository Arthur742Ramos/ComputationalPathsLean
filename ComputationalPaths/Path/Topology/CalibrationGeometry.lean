/-
# Calibration Geometry via Computational Paths

This module formalizes calibrated geometry: calibrations and calibrated
submanifolds, special Lagrangian geometry, associative and coassociative
submanifolds in G₂ geometry, Cayley submanifolds in Spin(7) geometry,
McLean's deformation theory, and the Harvey-Lawson foundational results.

## Mathematical Background

- **Calibrations**: a closed p-form φ with φ|_ξ ≤ vol_ξ for all oriented
  tangent p-planes ξ; equality defines calibrated submanifolds
- **Special Lagrangian**: calibrated by Re(Ω) in a Calabi-Yau manifold
- **Associative**: 3-folds calibrated by the G₂ 3-form φ
- **Coassociative**: 4-folds calibrated by *φ in G₂ geometry
- **Cayley**: 4-folds calibrated by the Spin(7) 4-form Φ
- **McLean deformation**: deformations of calibrated submanifolds
  controlled by a Dirac-type operator
- **Harvey-Lawson**: foundational existence and regularity results

## Main results

- `CalibratedChain.volume_le`: a calibrated chain has the least volume in its class
- `kahler_sq_le_areaSq`: Wirtinger's inequality for planes in ℂ²
- `kahler_calibrated_iff`: equality holds exactly for complex lines
- `real_plane_not_calibrated`: the real plane isn't calibrated by the Kähler form

The manifolds with special holonomy are only recorded data.

## References

- Harvey-Lawson, "Calibrated Geometries"
- McLean, "Deformations of Calibrated Submanifolds"
- Joyce, "Compact Manifolds with Special Holonomy"
- Hitchin, "The geometry of three-forms in six dimensions"
-/

import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ComputationalPaths
namespace Path
namespace Topology
namespace CalibrationGeometry

universe u

/-! ## The calibration argument

A submanifold is cut into pieces.  Each piece has the integral of the calibration over
it and a volume. -/

/-- The integral of the calibration over the pieces. -/
def chainForm (c : List (Int × Int)) : Int :=
  (c.map Prod.fst).sum

/-- The volume of the pieces. -/
def chainVolume (c : List (Int × Int)) : Int :=
  (c.map Prod.snd).sum

/-- If the calibration is at most the volume on each piece, it is so in total. -/
theorem chainForm_le_chainVolume (c : List (Int × Int)) (h : ∀ x ∈ c, x.1 ≤ x.2) :
    chainForm c ≤ chainVolume c := by
  induction c with
  | nil => exact le_refl _
  | cons a c ih =>
      have h1 := h a (List.mem_cons_self ..)
      have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [chainForm, chainVolume, List.map_cons, List.sum_cons] at *
      omega

/-- If the calibration is the volume on each piece, it is so in total. -/
theorem chainForm_eq_chainVolume (c : List (Int × Int)) (h : ∀ x ∈ c, x.1 = x.2) :
    chainForm c = chainVolume c := by
  induction c with
  | nil => rfl
  | cons a c ih =>
      have h1 := h a (List.mem_cons_self ..)
      have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [chainForm, chainVolume, List.map_cons, List.sum_cons] at *
      omega

/-- A calibrated chain: the calibration restricts to the volume form on each piece. -/
structure CalibratedChain where
  /-- The integral of the calibration and the volume, for each piece. -/
  pieces : List (Int × Int)
  /-- They agree. -/
  calibrated : ∀ x ∈ pieces, Path x.1 x.2

/-- A competitor of a calibrated chain. -/
structure Competitor (C : CalibratedChain) where
  /-- The integral of the calibration and the volume, for each piece. -/
  pieces : List (Int × Int)
  /-- The calibration has comass at most 1. -/
  comass_le_one : ∀ x ∈ pieces, x.1 ≤ x.2
  /-- The competitor is homologous, so the closed form has the same integral. -/
  homologous : Path (chainForm pieces) (chainForm C.pieces)

/-- The theorem of Harvey and Lawson: a calibrated chain has the least volume among
its competitors. -/
theorem CalibratedChain.volume_le (C : CalibratedChain) (T : Competitor C) :
    chainVolume C.pieces ≤ chainVolume T.pieces := by
  have h1 := chainForm_eq_chainVolume C.pieces (fun x hx => (C.calibrated x hx).toEq)
  have h2 := chainForm_le_chainVolume T.pieces T.comass_le_one
  have h3 := T.homologous.toEq
  omega

/-- A competitor with the same volume is calibrated too. -/
theorem CalibratedChain.calibrated_of_volume_eq (C : CalibratedChain) (T : Competitor C)
    (h : chainVolume T.pieces = chainVolume C.pieces) : ∀ x ∈ T.pieces, x.1 = x.2 := by
  have h1 := chainForm_eq_chainVolume C.pieces (fun x hx => (C.calibrated x hx).toEq)
  have h3 := T.homologous.toEq
  have h4 : chainForm T.pieces = chainVolume T.pieces := by omega
  have key : ∀ c : List (Int × Int), (∀ x ∈ c, x.1 ≤ x.2) →
      chainForm c = chainVolume c → ∀ x ∈ c, x.1 = x.2 := by
    intro c
    induction c with
    | nil => exact fun _ _ x hx => absurd hx (List.not_mem_nil)
    | cons a c ih =>
        intro hc he x hx
        have ha := hc a (List.mem_cons_self ..)
        have hc' : ∀ x ∈ c, x.1 ≤ x.2 := fun x hx => hc x (List.mem_cons_of_mem _ hx)
        have hle := chainForm_le_chainVolume c hc'
        simp only [chainForm, chainVolume, List.map_cons, List.sum_cons] at he hle
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · exact ih hc' (by simp only [chainForm, chainVolume]; omega) x hx
  exact key T.pieces T.comass_le_one h4

/-! ## Wirtinger's inequality in dimension four

The Kähler form of ℂ² is a calibration.  The planes are spanned by two integer
vectors. -/

/-- A vector of ℂ² with integer coordinates `(x₁ + i y₁, x₂ + i y₂)`. -/
@[ext] structure Vec4 where
  /-- Real part of the first coordinate. -/
  x1 : Int
  /-- Imaginary part of the first coordinate. -/
  y1 : Int
  /-- Real part of the second coordinate. -/
  x2 : Int
  /-- Imaginary part of the second coordinate. -/
  y2 : Int

/-- The inner product. -/
def inner4 (u v : Vec4) : Int :=
  u.x1 * v.x1 + u.y1 * v.y1 + u.x2 * v.x2 + u.y2 * v.y2

/-- Multiplication by `i`. -/
def rotate (u : Vec4) : Vec4 :=
  ⟨-u.y1, u.x1, -u.y2, u.x2⟩

/-- The Kähler form `ω`. -/
def kahler (u v : Vec4) : Int :=
  u.x1 * v.y1 - u.y1 * v.x1 + (u.x2 * v.y2 - u.y2 * v.x2)

/-- The real part of the holomorphic volume form `dz₁ ∧ dz₂`. -/
def reVolume (u v : Vec4) : Int :=
  u.x1 * v.x2 - u.x2 * v.x1 - (u.y1 * v.y2 - u.y2 * v.y1)

/-- Its imaginary part. -/
def imVolume (u v : Vec4) : Int :=
  u.x1 * v.y2 - u.y2 * v.x1 + (u.y1 * v.x2 - u.x2 * v.y1)

/-- The square of the area of the parallelogram spanned by two vectors. -/
def areaSq (u v : Vec4) : Int :=
  inner4 u u * inner4 v v - inner4 u v ^ 2

/-- The squared area is the sum of the squares of the three forms. -/
theorem areaSq_eq (u v : Vec4) :
    areaSq u v = kahler u v ^ 2 + reVolume u v ^ 2 + imVolume u v ^ 2 := by
  unfold areaSq kahler reVolume imVolume inner4
  ring

/-- Wirtinger's inequality: the Kähler form is at most the area. -/
theorem kahler_sq_le_areaSq (u v : Vec4) : kahler u v ^ 2 ≤ areaSq u v := by
  rw [areaSq_eq]
  nlinarith [sq_nonneg (reVolume u v), sq_nonneg (imVolume u v)]

/-- Equality holds exactly when `dz₁ ∧ dz₂` vanishes on the plane, so that the plane is
a complex line. -/
theorem kahler_calibrated_iff (u v : Vec4) :
    kahler u v ^ 2 = areaSq u v ↔ reVolume u v = 0 ∧ imVolume u v = 0 := by
  rw [areaSq_eq]
  constructor
  · intro h
    constructor
    · exact pow_eq_zero_iff (two_ne_zero) |>.1
        (by nlinarith [sq_nonneg (reVolume u v), sq_nonneg (imVolume u v)])
    · exact pow_eq_zero_iff (two_ne_zero) |>.1
        (by nlinarith [sq_nonneg (reVolume u v), sq_nonneg (imVolume u v)])
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    ring

/-- The plane of `u` and `i u` is calibrated by the Kähler form. -/
noncomputable def kahler_complex_line (u : Vec4) :
    Path (kahler u (rotate u) ^ 2) (areaSq u (rotate u)) :=
  Path.stepChain (by
    unfold kahler areaSq rotate inner4
    ring)

/-- A Lagrangian plane on which the imaginary part vanishes is calibrated by the real
part of `dz₁ ∧ dz₂`: it is special Lagrangian. -/
noncomputable def special_lagrangian_plane (u v : Vec4) (hL : Path (kahler u v) 0)
    (hIm : Path (imVolume u v) 0) : Path (reVolume u v ^ 2) (areaSq u v) :=
  Path.stepChain (by
    rw [areaSq_eq, hL.toEq, hIm.toEq]
    ring)

/-- The real plane has area 1 and Kähler form 0.  So it is not calibrated by the Kähler
form, and Wirtinger's inequality is strict there. -/
theorem real_plane_not_calibrated :
    kahler ⟨1, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ ^ 2 < areaSq ⟨1, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ := by
  decide

/-- It is special Lagrangian. -/
theorem real_plane_special :
    kahler ⟨1, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ = 0 ∧ imVolume ⟨1, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ = 0 ∧
      reVolume ⟨1, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ = 1 := by
  decide

/-! ## Calibrations -/

/-- A Riemannian manifold with metric data. -/
structure RiemannianData where
  /-- Manifold type. -/
  manifold : Type u
  /-- Dimension. -/
  dim : Nat
  /-- Tangent type. -/
  tangent : Type u
  /-- Metric evaluation. -/
  metric : tangent → tangent → Int

/-- A differential form on a Riemannian manifold. -/
structure DifferentialForm (M : RiemannianData) where
  /-- Degree of the form. -/
  degree : Nat
  /-- degree ≤ dim. -/
  degree_le_dim : degree ≤ M.dim
  /-- Form evaluation (abstract). -/
  eval : Nat → Int
  /-- Closedness: dφ = 0. -/
  closed : Bool

/-- A calibration: a closed p-form with comass ≤ 1. -/
structure Calibration (M : RiemannianData) extends DifferentialForm M where
  /-- Comass value on tangent p-planes (numeric handle). -/
  comass : Nat
  /-- Comass condition: φ|_ξ ≤ vol_ξ for all tangent p-planes, i.e. `comass ≤ 1`. -/
  comass_le_one : comass ≤ 1
  /-- The form is closed. -/
  is_closed : closed = true

/-- A calibrated submanifold: a submanifold where the calibration
    restricts to the volume form. -/
structure CalibratedSubmanifold (M : RiemannianData) where
  /-- The calibration. -/
  calibration : Calibration M
  /-- Submanifold dimension = degree of calibration. -/
  subDim : Nat
  /-- Dimension matches. -/
  dim_match : Path subDim calibration.degree
  /-- Submanifold type. -/
  submanifold : Type u
  /-- The calibration and the volume on its pieces. -/
  chain : CalibratedChain

/-- Harvey-Lawson's fundamental theorem: calibrated submanifolds are
    absolutely volume minimizing in their homology class. -/
structure HarveyLawsonMinimizing.{u_1, u_2} (M : RiemannianData.{u_1}) where
  /-- The calibrated submanifold. -/
  calibSub : CalibratedSubmanifold.{u_2, _} M
  /-- A homologous submanifold. -/
  competitor : Competitor calibSub.chain

/-! ## Special Holonomy -/

/-- Holonomy groups: abstract classification. -/
inductive HolonomyType where
  | su_n (n : Nat)     -- SU(n), Calabi-Yau
  | sp_n (n : Nat)     -- Sp(n), hyperkähler
  | g2                  -- G₂, exceptional
  | spin7              -- Spin(7), exceptional
  | generic             -- SO(n)

/-- A manifold with special holonomy. -/
structure SpecialHolonomyManifold.{u_1} extends RiemannianData.{u_1} where
  /-- Holonomy type. -/
  holonomy : HolonomyType
  /-- Ricci scalar curvature (numeric handle). -/
  ricciScalar : Nat
  /-- Ricci-flat: the Ricci scalar vanishes. -/
  ricci_flat : Path ricciScalar 0
  /-- Number of parallel spinors (canonically one for CY/G₂/Spin(7)). -/
  parallelSpinorCount : Nat
  /-- A parallel spinor exists. -/
  parallel_spinor : Path parallelSpinorCount 1

/-! ## Calabi-Yau and Special Lagrangian -/

/-- A Calabi-Yau manifold: Kähler with SU(n) holonomy. -/
structure CalabiYauManifold.{u_1} extends SpecialHolonomyManifold.{u_1} where
  /-- Complex dimension. -/
  complexDim : Nat
  /-- Real dimension = 2n. -/
  real_dim_eq : Path dim (2 * complexDim)
  /-- Kähler form ω. -/
  kahlerForm : DifferentialForm toRiemannianData
  /-- Holomorphic volume form Ω. -/
  holVolForm : DifferentialForm toRiemannianData
  /-- Holonomy is SU(n). -/
  hol_su : holonomy = HolonomyType.su_n complexDim

/-- A Lagrangian submanifold: ω|_L = 0. -/
structure LagrangianSubmanifold (cy : CalabiYauManifold) where
  /-- Submanifold type. -/
  submanifold : Type u
  /-- Dimension = n. -/
  lagDim : Nat
  /-- dim = complex dim. -/
  dim_eq : Path lagDim cy.complexDim
  /-- Value of ω restricted to L (numeric handle). -/
  omegaValue : Nat
  /-- ω restricts to zero. -/
  omega_zero : Path omegaValue 0

/-- A special Lagrangian submanifold: calibrated by Re(Ω), with Im(Ω)|_L = 0. -/
structure SpecialLagrangian.{u_1, u_2} (cy : CalabiYauManifold.{u_1}) extends
    LagrangianSubmanifold.{u_2, _} cy where
  /-- The values of Re(Ω) and of the volume form on its pieces. -/
  chain : CalibratedChain
  /-- Value of Im(Ω) restricted to L. -/
  imOmegaValue : Nat
  /-- Im(Ω) vanishes on L. -/
  imOmega_zero : Path imOmegaValue 0

/-- The phase of a Lagrangian: θ where Ω|_L = e^{iθ} vol_L. -/
structure LagrangianPhase.{u_1, u_2} (cy : CalabiYauManifold.{u_1}) where
  /-- The Lagrangian. -/
  lagrangian : LagrangianSubmanifold.{u_2, _} cy
  /-- Phase value (modelled as integer for simplicity). -/
  phase : Int
  /-- Derivative of the phase along L (numeric handle). -/
  phaseDeriv : Nat
  /-- Special Lagrangian iff phase is constant: `dθ = 0`. -/
  sLag_iff_const : Path phaseDeriv 0

/-- Thomas-Yau conjecture: existence of special Lagrangians related to
    stability conditions. -/
structure ThomasYauConjecture.{u_1, u_2} (cy : CalabiYauManifold.{u_1}) where
  /-- Lagrangian. -/
  lagrangian : LagrangianSubmanifold.{u_2, _} cy
  /-- Stability condition (Bridgeland-type). -/
  stable : Bool
  /-- Whether a special Lagrangian exists in the Hamiltonian isotopy class. -/
  slExists : Bool
  /-- Stable ↔ special Lagrangian exists (the conjectural equivalence, recorded
      honestly as a `Bool` equality rather than a bare `True`). -/
  conjecture : stable = slExists

/-! ## G₂ Geometry -/

/-- A G₂ manifold: 7-dimensional with G₂ holonomy. -/
structure G2Manifold.{u_1} extends SpecialHolonomyManifold.{u_1} where
  /-- Dimension is 7. -/
  dim_eq_7 : Path dim 7
  /-- The G₂ 3-form φ. -/
  phi3Form : DifferentialForm toRiemannianData
  /-- The dual 4-form *φ. -/
  psi4Form : DifferentialForm toRiemannianData
  /-- Norm of ∇φ (numeric handle). -/
  nablaPhiNorm : Nat
  /-- φ is parallel: `∇φ = 0`. -/
  phi_parallel : Path nablaPhiNorm 0
  /-- Holonomy is G₂. -/
  hol_g2 : holonomy = HolonomyType.g2

/-- An associative 3-fold: calibrated by the G₂ 3-form φ. -/
structure AssociativeSubmanifold (g : G2Manifold) where
  /-- Submanifold type. -/
  submanifold : Type u
  /-- 3-dimensional. -/
  assocDim : Nat
  /-- dim = 3. -/
  dim_eq_3 : Path assocDim 3
  /-- The values of φ and of the volume form on its pieces. -/
  chain : CalibratedChain

/-- A coassociative 4-fold: calibrated by the G₂ dual 4-form *φ. -/
structure CoassociativeSubmanifold (g : G2Manifold) where
  /-- Submanifold type. -/
  submanifold : Type u
  /-- 4-dimensional. -/
  coassocDim : Nat
  /-- dim = 4. -/
  dim_eq_4 : Path coassocDim 4
  /-- The values of *φ and of the volume form on its pieces. -/
  chain : CalibratedChain
  /-- Value of φ restricted to the 4-fold. -/
  phiRestrict : Nat
  /-- φ restricts to zero. -/
  phi_zero : Path phiRestrict 0

/-- Compact G₂ manifolds: Joyce's construction via resolution of orbifolds. -/
structure JoyceG2Construction.{u_1} where
  /-- The resulting G₂ manifold. -/
  g2Manifold : G2Manifold.{u_1}
  /-- Betti numbers. -/
  b2 : Nat
  b3 : Nat

/-! ## Spin(7) Geometry -/

/-- A Spin(7) manifold: 8-dimensional with Spin(7) holonomy. -/
structure Spin7Manifold.{u_1} extends SpecialHolonomyManifold.{u_1} where
  /-- Dimension is 8. -/
  dim_eq_8 : Path dim 8
  /-- The Cayley 4-form Φ. -/
  cayley4Form : DifferentialForm toRiemannianData
  /-- Norm of ∇Φ (numeric handle). -/
  nablaCayleyNorm : Nat
  /-- Φ is parallel: `∇Φ = 0`. -/
  cayley_parallel : Path nablaCayleyNorm 0
  /-- Holonomy is Spin(7). -/
  hol_spin7 : holonomy = HolonomyType.spin7

/-- A Cayley submanifold: 4-fold calibrated by the Cayley 4-form Φ. -/
structure CayleySubmanifold (s : Spin7Manifold) where
  /-- Submanifold type. -/
  submanifold : Type u
  /-- 4-dimensional. -/
  cayleyDim : Nat
  /-- dim = 4. -/
  dim_eq_4 : Path cayleyDim 4
  /-- The values of Φ and of the volume form on its pieces. -/
  chain : CalibratedChain

/-- Compact Spin(7) manifolds: Joyce's construction. -/
structure JoyceSpin7Construction.{u_1} where
  /-- The resulting Spin(7) manifold. -/
  spin7Manifold : Spin7Manifold.{u_1}
  /-- Betti numbers. -/
  b2 : Nat
  b3 : Nat
  b4plus : Nat
  b4minus : Nat
  /-- A compact manifold with holonomy Spin(7) has Â-genus 1, which gives this
  relation. -/
  a_hat_one : Path (b3 + b4plus) (b2 + 2 * b4minus + 25)

/-! ## McLean Deformation Theory -/

/-- McLean's deformation theory: deformations of calibrated submanifolds
    are controlled by an elliptic operator. -/
structure McLeanDeformation.{u_1, u_2} where
  /-- Ambient manifold. -/
  ambient : RiemannianData.{u_1}
  /-- Calibrated submanifold. -/
  calibSub : CalibratedSubmanifold.{u_2, _} ambient
  /-- Deformation operator (linearization). -/
  deformationOperatorIndex : Int
  /-- Cokernel dimension of the linearization (numeric handle). -/
  cokerDim : Nat
  /-- Deformation space is smooth if the operator is surjective: `coker = 0`. -/
  smooth_if_surjective : Path cokerDim 0

/-- McLean's theorem for associative 3-folds: deformations controlled by
    a Dirac operator; expected dimension = 0 generically. -/
structure McLeanAssociative.{u_1, u_2} (g : G2Manifold.{u_1}) where
  /-- The associative submanifold. -/
  assoc : AssociativeSubmanifold.{u_2, _} g
  /-- Index of the Dirac operator. -/
  deformIndex : Int
  /-- Expected moduli dimension. -/
  expectedDim : Nat
  /-- Deformation operator is Dirac-type: its index gives the expected dimension. -/
  dirac_index_eq : Path (Int.toNat deformIndex) expectedDim

/-- McLean's theorem for coassociative 4-folds: unobstructed deformations
    parametrized by H²₊(L). -/
structure McLeanCoassociative.{u_1, u_2} (g : G2Manifold.{u_1}) where
  /-- The coassociative submanifold. -/
  coassoc : CoassociativeSubmanifold.{u_2, _} g
  /-- Cokernel dimension of the deformation operator (numeric handle). -/
  cokerDim : Nat
  /-- Deformations are unobstructed: `coker = 0`. -/
  unobstructed : Path cokerDim 0
  /-- Moduli space dimension = b²₊(L). -/
  moduliDim : Nat
  /-- Second self-dual Betti number b²₊(L). -/
  b2plus : Nat
  /-- Smooth moduli space of dimension `b²₊(L)`. -/
  smooth_moduli : Path moduliDim b2plus

/-- McLean's theorem for special Lagrangians: unobstructed, moduli is
    smooth of dimension b¹(L). -/
structure McLeanSpecialLagrangian.{u_1, u_2} (cy : CalabiYauManifold.{u_1}) where
  /-- The special Lagrangian. -/
  sLag : SpecialLagrangian.{_, u_2} cy
  /-- Cokernel dimension of the deformation operator (numeric handle). -/
  cokerDim : Nat
  /-- Deformations unobstructed: `coker = 0`. -/
  unobstructed : Path cokerDim 0
  /-- Moduli dimension = b¹(L). -/
  moduliDim : Nat
  /-- First Betti number b¹(L). -/
  b1 : Nat
  /-- Smooth moduli space of dimension `b¹(L)`. -/
  smooth_moduli : Path moduliDim b1

/-- McLean's theorem for Cayley submanifolds: expected dimension from
    index of a twisted Dirac operator. -/
structure McLeanCayley.{u_1, u_2} (s : Spin7Manifold.{u_1}) where
  /-- The Cayley submanifold. -/
  cayley : CayleySubmanifold.{u_2, _} s
  /-- Twisted Dirac operator index. -/
  twistedDiracIndex : Int
  /-- Expected moduli dimension. -/
  expectedDim : Nat
  /-- Can be obstructed: the twisted Dirac index gives the expected dimension. -/
  possibly_obstructed : Path (Int.toNat twistedDiracIndex) expectedDim

/-! ## Theorems -/

/-- Calibrated submanifolds are volume minimizing (Harvey-Lawson). -/
theorem calibrated_volume_minimizing (M : RiemannianData)
    (hl : HarveyLawsonMinimizing M) :
    chainVolume hl.calibSub.chain.pieces ≤ chainVolume hl.competitor.pieces :=
  hl.calibSub.chain.volume_le hl.competitor

/-- Dimension of calibrated submanifold equals degree of calibration. -/
noncomputable def calibrated_dim_eq_degree (M : RiemannianData) (cs : CalibratedSubmanifold M) :
    Path cs.subDim cs.calibration.degree := cs.dim_match

/-- Special Lagrangians are volume minimizing. -/
theorem sLag_minimal (cy : CalabiYauManifold) (sl : SpecialLagrangian cy)
    (T : Competitor sl.chain) : chainVolume sl.chain.pieces ≤ chainVolume T.pieces :=
  sl.chain.volume_le T

/-- Special Lagrangian dimension equals complex dimension. -/
noncomputable def sLag_dim (cy : CalabiYauManifold) (sl : SpecialLagrangian cy) :
    Path sl.lagDim cy.complexDim := sl.dim_eq

/-- Associative submanifolds are 3-dimensional. -/
noncomputable def associative_dim (g : G2Manifold) (a : AssociativeSubmanifold g) :
    Path a.assocDim 3 := a.dim_eq_3

/-- Coassociative submanifolds are 4-dimensional. -/
noncomputable def coassociative_dim (g : G2Manifold) (c : CoassociativeSubmanifold g) :
    Path c.coassocDim 4 := c.dim_eq_4

/-- G₂ manifolds are 7-dimensional. -/
noncomputable def g2_dim (g : G2Manifold) : Path g.dim 7 := g.dim_eq_7

/-- Spin(7) manifolds are 8-dimensional. -/
noncomputable def spin7_dim (s : Spin7Manifold) : Path s.dim 8 := s.dim_eq_8

/-- Cayley submanifolds are 4-dimensional. -/
noncomputable def cayley_dim (s : Spin7Manifold) (c : CayleySubmanifold s) :
    Path c.cayleyDim 4 := c.dim_eq_4

/-- G₂ manifolds are Ricci-flat. -/
noncomputable def g2_ricci_flat (g : G2Manifold) : Path g.ricciScalar 0 :=
  g.ricci_flat

/-- Spin(7) manifolds are Ricci-flat. -/
noncomputable def spin7_ricci_flat (s : Spin7Manifold) : Path s.ricciScalar 0 :=
  s.ricci_flat

/-- Calabi-Yau real dimension = 2 × complex dimension. -/
noncomputable def cy_real_dim (cy : CalabiYauManifold) : Path cy.dim (2 * cy.complexDim) :=
  cy.real_dim_eq

/-- McLean: coassociative deformations are unobstructed (`coker = 0`). -/
noncomputable def mclean_coassoc_unobstructed (g : G2Manifold) (mc : McLeanCoassociative g)
    : Path mc.cokerDim 0 :=
  mc.unobstructed

/-- McLean: special Lagrangian deformations are unobstructed (`coker = 0`). -/
noncomputable def mclean_sLag_unobstructed (cy : CalabiYauManifold)
    (msl : McLeanSpecialLagrangian cy) :
    Path msl.cokerDim 0 :=
  msl.unobstructed

/-- In Joyce's construction of Spin(7) manifolds the self-dual Betti number is
determined by the others. -/
theorem joyce_spin7_b4plus (js : JoyceSpin7Construction) :
    js.b4plus = js.b2 + 2 * js.b4minus + 25 - js.b3 := by
  have h := js.a_hat_one.toEq
  omega

/-- Associative submanifolds in G₂ are volume minimizing. -/
theorem associative_volume_min (g : G2Manifold) (a : AssociativeSubmanifold g)
    (T : Competitor a.chain) : chainVolume a.chain.pieces ≤ chainVolume T.pieces :=
  a.chain.volume_le T

/-- Coassociative submanifolds in G₂ are volume minimizing. -/
theorem coassociative_volume_min (g : G2Manifold) (c : CoassociativeSubmanifold g)
    (T : Competitor c.chain) : chainVolume c.chain.pieces ≤ chainVolume T.pieces :=
  c.chain.volume_le T

/-- Cayley submanifolds in Spin(7) are volume minimizing. -/
theorem cayley_volume_min (s : Spin7Manifold) (c : CayleySubmanifold s)
    (T : Competitor c.chain) : chainVolume c.chain.pieces ≤ chainVolume T.pieces :=
  c.chain.volume_le T

end CalibrationGeometry
end Topology
end Path
end ComputationalPaths
