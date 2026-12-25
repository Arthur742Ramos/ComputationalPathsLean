/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Topology.FiniteTorusWinding.MatrixCokernel

/-!
# Torus maps of integer matrices

The continuous map of tori given by a matrix, and its action on classes of loops.
-/

namespace ComputationalPaths
namespace Path
namespace GeometricTopology

open Set Topology
open scoped ContinuousMap Topology BigOperators

noncomputable section

namespace FiniteTorusWinding

open ConcreteCircleWinding
attribute [local instance] _root_.Path.Homotopic.setoid
attribute [local instance] functorialLoopQuotGroup

/-! The adjugate-based nonsingular inverse is named explicitly at the
function level so that square matrices can be passed through the same
row-by-column API as the rectangular maps above. -/

/-- The canonical nonsingular inverse of a square integer matrix. -/
noncomputable def matrixNonsingInv {n : ℕ} (A : Fin n → Fin n → ℤ) :
    Fin n → Fin n → ℤ :=
  let M : Matrix (Fin n) (Fin n) ℤ := A
  let B : Matrix (Fin n) (Fin n) ℤ := M⁻¹
  B

/-- The inverse matrix followed by `A` is the identity in the
`matrixCompose` convention. -/
theorem matrixCompose_nonsingInv_mul_of_det_unit {n : ℕ}
    (A : Fin n → Fin n → ℤ) (hA : IsUnit (Matrix.det A)) :
    matrixCompose A (matrixNonsingInv A) = matrixIdentity n := by
  let M : Matrix (Fin n) (Fin n) ℤ := A
  let B : Matrix (Fin n) (Fin n) ℤ := M⁻¹
  have hM : IsUnit (Matrix.det M) := by simpa [M] using hA
  ext i j
  change (B * M) i j = (1 : Matrix (Fin n) (Fin n) ℤ) i j
  rw [show B = M⁻¹ by rfl, Matrix.nonsing_inv_mul M hM]

/-- `A` followed by its nonsingular inverse is the identity in the
`matrixCompose` convention. -/
theorem matrixCompose_mul_nonsingInv_of_det_unit {n : ℕ}
    (A : Fin n → Fin n → ℤ) (hA : IsUnit (Matrix.det A)) :
    matrixCompose (matrixNonsingInv A) A = matrixIdentity n := by
  let M : Matrix (Fin n) (Fin n) ℤ := A
  let B : Matrix (Fin n) (Fin n) ℤ := M⁻¹
  have hM : IsUnit (Matrix.det M) := by simpa [M] using hA
  ext i j
  change (M * B) i j = (1 : Matrix (Fin n) (Fin n) ℤ) i j
  rw [show B = M⁻¹ by rfl, Matrix.mul_nonsing_inv M hM]

/-! A matrix with an explicit two-sided integer inverse acts by equivalences at
every level of the construction.  Keeping the inverse equations as hypotheses
avoids importing determinant machinery and works uniformly for rectangular
types that happen to be isomorphic. -/

/-- An explicit two-sided matrix inverse yields an additive equivalence of
winding lattices. -/
noncomputable def matrixActionEquivOfInverse {n m : ℕ}
    (A : Fin m → Fin n → ℤ) (B : Fin n → Fin m → ℤ)
    (hAB : matrixCompose A B = matrixIdentity n)
    (hBA : matrixCompose B A = matrixIdentity m) :
    (Fin n → ℤ) ≃+ (Fin m → ℤ) where
  toFun := matrixAction A
  invFun := matrixAction B
  left_inv := by
    intro z
    have hcomp := congrArg (fun F : (Fin n → ℤ) →+ (Fin n → ℤ) => F z)
      (matrixAction_comp_hom A B)
    rw [hAB, matrixAction_id_hom] at hcomp
    exact hcomp.symm
  right_inv := by
    intro z
    have hcomp := congrArg (fun F : (Fin m → ℤ) →+ (Fin m → ℤ) => F z)
      (matrixAction_comp_hom B A)
    rw [hBA, matrixAction_id_hom] at hcomp
    exact hcomp.symm
  map_add' := (matrixAction A).map_add

/-- The inverse matrix action is continuous for the product topologies. -/
noncomputable def matrixActionContinuousEquivOfInverse {n m : ℕ}
    (A : Fin m → Fin n → ℤ) (B : Fin n → Fin m → ℤ)
    (hAB : matrixCompose A B = matrixIdentity n)
    (hBA : matrixCompose B A = matrixIdentity m) :
    (Fin n → ℤ) ≃ₜ+ (Fin m → ℤ) where
  toEquiv := matrixActionEquivOfInverse A B hAB hBA
  map_add' := (matrixAction A).map_add
  continuous_toFun := (matrixActionContinuous A).continuous_toFun
  continuous_invFun := (matrixActionContinuous B).continuous_toFun

/-- An explicit two-sided matrix inverse yields a homeomorphism of finite
tori. -/
noncomputable def matrixMapHomeomorphOfInverse {n m : ℕ}
    (A : Fin m → Fin n → ℤ) (B : Fin n → Fin m → ℤ)
    (hAB : matrixCompose A B = matrixIdentity n)
    (hBA : matrixCompose B A = matrixIdentity m) :
    Carrier n ≃ₜ Carrier m where
  toFun := matrixMap A
  invFun := matrixMap B
  left_inv := by
    intro x
    have hcomp := congrArg (fun F : C(Carrier n, Carrier n) => F x)
      (matrixMap_comp A B)
    rw [ContinuousMap.comp_apply, hAB, matrixMap_id] at hcomp
    exact hcomp
  right_inv := by
    intro x
    have hcomp := congrArg (fun F : C(Carrier m, Carrier m) => F x)
      (matrixMap_comp B A)
    rw [ContinuousMap.comp_apply, hBA, matrixMap_id] at hcomp
    exact hcomp
  continuous_toFun := (matrixMap A).continuous_toFun
  continuous_invFun := (matrixMap B).continuous_toFun

/-- A unimodular square matrix yields an additive equivalence of winding
lattices using its canonical nonsingular inverse. -/
noncomputable def matrixActionEquivOfDetUnit {n : ℕ}
    (A : Fin n → Fin n → ℤ) (hA : IsUnit (Matrix.det A)) :
    (Fin n → ℤ) ≃+ (Fin n → ℤ) :=
  matrixActionEquivOfInverse A (matrixNonsingInv A)
    (matrixCompose_nonsingInv_mul_of_det_unit A hA)
    (matrixCompose_mul_nonsingInv_of_det_unit A hA)

/-- The determinant-level lattice equivalence is continuous for the product
topologies on the discrete winding lattices. -/
noncomputable def matrixActionContinuousEquivOfDetUnit {n : ℕ}
    (A : Fin n → Fin n → ℤ) (hA : IsUnit (Matrix.det A)) :
    (Fin n → ℤ) ≃ₜ+ (Fin n → ℤ) :=
  matrixActionContinuousEquivOfInverse A (matrixNonsingInv A)
    (matrixCompose_nonsingInv_mul_of_det_unit A hA)
    (matrixCompose_mul_nonsingInv_of_det_unit A hA)

/-- A unimodular square matrix acts as a homeomorphism of the finite torus. -/
noncomputable def matrixMapHomeomorphOfDetUnit {n : ℕ}
    (A : Fin n → Fin n → ℤ) (hA : IsUnit (Matrix.det A)) :
    Carrier n ≃ₜ Carrier n :=
  matrixMapHomeomorphOfInverse A (matrixNonsingInv A)
    (matrixCompose_nonsingInv_mul_of_det_unit A hA)
    (matrixCompose_mul_nonsingInv_of_det_unit A hA)

/-- Basepoint transport is stable under changing the endpoint types by an
explicit equality.  The quotient cast on the loop class records the same
change of basepoint on the source side. -/
theorem basepointChangeContinuousMulEquiv_pathCast
    {X : Type*} [TopologicalSpace X]
    {x₀ x₁ x₀' x₁' : X}
    (p : _root_.Path x₀ x₁) (hx : x₀' = x₀) (hy : x₁' = x₁)
    (q : QuotientFundamentalGroup.LoopQuot X x₀') :
    QuotientFundamentalGroup.basepointChangeContinuousMulEquiv
        (p.cast hx hy) q =
      (QuotientFundamentalGroup.basepointChangeContinuousMulEquiv p
        (_root_.Path.Homotopic.Quotient.cast q hx.symm hx.symm)).cast hy hy := by
  cases hx
  cases hy
  rw [_root_.Path.cast_rfl_rfl]
  simp only [_root_.Path.Homotopic.Quotient.cast_rfl_rfl]

/-- Two successive endpoint casts cancel. -/
lemma quotientCast_roundtrip
    {X : Type*} [TopologicalSpace X]
    {x y : X} (h : x = y)
    (q : QuotientFundamentalGroup.LoopQuot X x) :
    (q.cast h.symm h.symm).cast h h = q := by
  cases h
  simp only [_root_.Path.Homotopic.Quotient.cast_rfl_rfl]

/-- Equality of continuous maps transports the induced quotient map across
the corresponding endpoint equality. -/
lemma quotientMap_cast_of_continuousMap_eq
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (hfg : f = g) (x : X)
    (q : QuotientFundamentalGroup.LoopQuot X x) :
    ((_root_.Path.Homotopic.Quotient.map q f).cast
      (congrArg (fun F : C(X, Y) => F x) hfg.symm)
      (congrArg (fun F : C(X, Y) => F x) hfg.symm)) =
      _root_.Path.Homotopic.Quotient.map q g := by
  cases hfg
  simp only [_root_.Path.Homotopic.Quotient.cast_rfl_rfl]

/-- An integer matrix induces a continuous multiplicative homomorphism on
the quotient fundamental groups at every chosen torus basepoint. -/
noncomputable def matrixMapQuotientContinuousMulHomAt {n m : ℕ}
    (A : Fin m → Fin n → ℤ) (x : Carrier n) :
    QuotientFundamentalGroup.LoopQuot (Carrier n) x →ₜ*
      QuotientFundamentalGroup.LoopQuot (Carrier m) (matrixMap A x) :=
  QuotientFundamentalGroup.inducedContinuousMonoidHom (matrixMap A) x

@[simp] theorem matrixMapQuotientContinuousMulHomAt_apply {n m : ℕ}
    (A : Fin m → Fin n → ℤ) (x : Carrier n)
    (q : QuotientFundamentalGroup.LoopQuot (Carrier n) x) :
    matrixMapQuotientContinuousMulHomAt A x q =
      _root_.Path.Homotopic.Quotient.map q (matrixMap A) :=
  rfl

/-- An explicit two-sided matrix inverse upgrades the arbitrary-basepoint
quotient homomorphism to a continuous multiplicative equivalence.  The inverse
uses the matrix inverse on loops and the endpoint cast supplied by the torus
homeomorphism. -/
noncomputable def matrixMapQuotientContinuousMulEquivAtOfInverse {n m : ℕ}
    (A : Fin m → Fin n → ℤ) (B : Fin n → Fin m → ℤ)
    (hAB : matrixCompose A B = matrixIdentity n)
    (hBA : matrixCompose B A = matrixIdentity m)
    (x : Carrier n) :
    QuotientFundamentalGroup.LoopQuot (Carrier n) x ≃ₜ*
      QuotientFundamentalGroup.LoopQuot (Carrier m) (matrixMap A x) :=
  QuotientFundamentalGroup.homeomorphInducedContinuousMulEquiv
    (matrixMapHomeomorphOfInverse A B hAB hBA) x

/-- A unimodular square matrix upgrades the quotient homomorphism at every
basepoint to a continuous multiplicative equivalence using its canonical
nonsingular inverse. -/
noncomputable def matrixMapQuotientContinuousMulEquivAtOfDetUnit {n : ℕ}
    (A : Fin n → Fin n → ℤ) (hA : IsUnit (Matrix.det A))
    (x : Carrier n) :
    QuotientFundamentalGroup.LoopQuot (Carrier n) x ≃ₜ*
      QuotientFundamentalGroup.LoopQuot (Carrier n) (matrixMap A x) :=
  matrixMapQuotientContinuousMulEquivAtOfInverse A (matrixNonsingInv A)
    (matrixCompose_nonsingInv_mul_of_det_unit A hA)
    (matrixCompose_mul_nonsingInv_of_det_unit A hA) x

@[simp] theorem matrixMapQuotientContinuousMulEquivAtOfInverse_apply
    {n m : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin n → Fin m → ℤ)
    (hAB : matrixCompose A B = matrixIdentity n)
    (hBA : matrixCompose B A = matrixIdentity m)
    (x : Carrier n)
    (q : QuotientFundamentalGroup.LoopQuot (Carrier n) x) :
    matrixMapQuotientContinuousMulEquivAtOfInverse A B hAB hBA x q =
      matrixMapQuotientContinuousMulHomAt A x q := by
  rfl

theorem matrixMapQuotientContinuousMulEquivAtOfInverse_injective
    {n m : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin n → Fin m → ℤ)
    (hAB : matrixCompose A B = matrixIdentity n)
    (hBA : matrixCompose B A = matrixIdentity m)
    (x : Carrier n) :
    Function.Injective (matrixMapQuotientContinuousMulHomAt A x) := by
  intro p q h
  exact (matrixMapQuotientContinuousMulEquivAtOfInverse A B hAB hBA x).injective h

theorem matrixMapQuotientContinuousMulEquivAtOfInverse_surjective
    {n m : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin n → Fin m → ℤ)
    (hAB : matrixCompose A B = matrixIdentity n)
    (hBA : matrixCompose B A = matrixIdentity m)
    (x : Carrier n) :
    Function.Surjective (matrixMapQuotientContinuousMulHomAt A x) := by
  intro q
  obtain ⟨p, hp⟩ :=
    (matrixMapQuotientContinuousMulEquivAtOfInverse A B hAB hBA x).surjective q
  exact ⟨p, hp⟩

@[simp] theorem matrixMapQuotientContinuousMulEquivAtOfDetUnit_apply
    {n : ℕ} (A : Fin n → Fin n → ℤ) (hA : IsUnit (Matrix.det A))
    (x : Carrier n)
    (q : QuotientFundamentalGroup.LoopQuot (Carrier n) x) :
    matrixMapQuotientContinuousMulEquivAtOfDetUnit A hA x q =
      matrixMapQuotientContinuousMulHomAt A x q := by
  change matrixMapQuotientContinuousMulEquivAtOfInverse A
      (matrixNonsingInv A)
      (matrixCompose_nonsingInv_mul_of_det_unit A hA)
      (matrixCompose_mul_nonsingInv_of_det_unit A hA) x q = _
  exact matrixMapQuotientContinuousMulEquivAtOfInverse_apply A
    (matrixNonsingInv A)
    (matrixCompose_nonsingInv_mul_of_det_unit A hA)
    (matrixCompose_mul_nonsingInv_of_det_unit A hA) x q

/-- The determinant-level arbitrary-basepoint equivalence is injective. -/
theorem matrixMapQuotientContinuousMulEquivAtOfDetUnit_injective
    {n : ℕ} (A : Fin n → Fin n → ℤ) (hA : IsUnit (Matrix.det A))
    (x : Carrier n) :
    Function.Injective (matrixMapQuotientContinuousMulHomAt A x) := by
  exact matrixMapQuotientContinuousMulEquivAtOfInverse_injective A
    (matrixNonsingInv A)
    (matrixCompose_nonsingInv_mul_of_det_unit A hA)
    (matrixCompose_mul_nonsingInv_of_det_unit A hA) x

/-- The determinant-level arbitrary-basepoint equivalence is surjective. -/
theorem matrixMapQuotientContinuousMulEquivAtOfDetUnit_surjective
    {n : ℕ} (A : Fin n → Fin n → ℤ) (hA : IsUnit (Matrix.det A))
    (x : Carrier n) :
    Function.Surjective (matrixMapQuotientContinuousMulHomAt A x) := by
  exact matrixMapQuotientContinuousMulEquivAtOfInverse_surjective A
    (matrixNonsingInv A)
    (matrixCompose_nonsingInv_mul_of_det_unit A hA)
    (matrixCompose_mul_nonsingInv_of_det_unit A hA) x

/-- Matrix maps commute with basepoint transport along every explicit path
from the canonical torus basepoint. -/
theorem matrixMapQuotientContinuousMulHomAt_basepointChange
    {n m : ℕ} (A : Fin m → Fin n → ℤ) (x : Carrier n)
    (p : _root_.Path (base n) x) (q : LoopQuot n) :
    matrixMapQuotientContinuousMulHomAt A x
        (QuotientFundamentalGroup.basepointChangeContinuousMulEquiv p q) =
      QuotientFundamentalGroup.basepointChangeContinuousMulEquiv
        (p.map (matrixMap A).continuous)
        (matrixMapQuotientContinuousMulHomAt A (base n) q) := by
  change _root_.Path.Homotopic.Quotient.map
      (QuotientFundamentalGroup.basepointChangeContinuousMulEquiv p q)
        (matrixMap A) =
    QuotientFundamentalGroup.basepointChangeContinuousMulEquiv
      (p.map (matrixMap A).continuous)
      (_root_.Path.Homotopic.Quotient.map q (matrixMap A))
  exact QuotientFundamentalGroup.basepointChange_quotientMap_naturality
    p (matrixMap A) q

/-- Arbitrary-basepoint matrix homomorphisms compose contravariantly, with
the endpoint equality induced by matrix-map composition made explicit. -/
theorem matrixMapQuotientContinuousMulHomAt_comp_cast_apply
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (x : Carrier n) (q : QuotientFundamentalGroup.LoopQuot (Carrier n) x) :
    (((matrixMapQuotientContinuousMulHomAt B (matrixMap A x)).comp
        (matrixMapQuotientContinuousMulHomAt A x)) q).cast
      (congrArg (fun F : C(Carrier n, Carrier k) => F x)
        (matrixMap_comp A B).symm)
      (congrArg (fun F : C(Carrier n, Carrier k) => F x)
        (matrixMap_comp A B).symm) =
      matrixMapQuotientContinuousMulHomAt (matrixCompose A B) x q := by
  dsimp
  rw [QuotientFundamentalGroup.quotientMap_comp]
  exact quotientMap_cast_of_continuousMap_eq (matrixMap_comp A B) x q

/-- The identity matrix induces the identity arbitrary-basepoint quotient
homomorphism, with the endpoint equality induced by `matrixMap_id` explicit. -/
theorem matrixMapQuotientContinuousMulHomAt_id_cast_apply
    (n : ℕ) (x : Carrier n)
    (q : QuotientFundamentalGroup.LoopQuot (Carrier n) x) :
    ((matrixMapQuotientContinuousMulHomAt (matrixIdentity n) x) q).cast
      (congrArg (fun F : C(Carrier n, Carrier n) => F x)
        (matrixMap_id n).symm)
      (congrArg (fun F : C(Carrier n, Carrier n) => F x)
        (matrixMap_id n).symm) = q := by
  dsimp
  have hcast := quotientMap_cast_of_continuousMap_eq (matrixMap_id n) x q
  have hid := QuotientFundamentalGroup.quotientMap_id x q
  exact hcast.trans hid

lemma zsmul_circleCover (a : ℤ) (r : ℝ) :
    a • circleCover r = circleCover (a • r) := by
  change a • (r : AddCircle (1 : ℝ)) = ((a • r : ℝ) : AddCircle (1 : ℝ))
  exact (AddCircle.coe_zsmul (p := (1 : ℝ))).symm

lemma sum_circleCover (s : Finset (Fin n)) (u : Fin n → ℝ) :
    (∑ i ∈ s, circleCover (u i)) = circleCover (∑ i ∈ s, u i) := by
  induction s using Finset.induction_on with
  | empty => simp [circleCover]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, ih]
      change ((u i : ℝ) : AddCircle (1 : ℝ)) +
        ((∑ i ∈ s, u i : ℝ) : AddCircle (1 : ℝ)) =
        ((∑ i ∈ insert i s, u i : ℝ) : AddCircle (1 : ℝ))
      rw [Finset.sum_insert hi, ← AddCircle.coe_add]

/-- Standard winding representatives are natural for arbitrary integer
matrix maps. -/
theorem matrixMap_standardLoop {n m : ℕ} (A : Fin m → Fin n → ℤ)
    (z : Fin n → ℤ) :
    ((standardLoop z).map (matrixMap A).continuous).cast
      (matrixMap_base A).symm (matrixMap_base A).symm =
      standardLoop (matrixAction A z) := by
  apply _root_.Path.ext
  funext t
  funext j
  change (∑ i : Fin n, A j i • circleCover (t * (z i : ℝ))) =
    circleCover (t * ∑ i : Fin n, A j i * z i)
  rw [show (∑ i : Fin n, A j i • circleCover (t * (z i : ℝ))) =
      ∑ i : Fin n, circleCover (A j i • (t * (z i : ℝ))) by
        apply Finset.sum_congr rfl
        intro i _
        exact zsmul_circleCover _ _]
  rw [sum_circleCover]
  congr 1
  simp only [Int.cast_sum, Int.cast_mul]
  rw [(Finset.mul_sum (Finset.univ : Finset (Fin n))
    (fun i => (A j i : ℝ) * (z i : ℝ)) (t : ℝ))]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The quotient map induced by an integer matrix, with its endpoint cast to
the canonical target basepoint made explicit. -/
noncomputable def matrixMapQuotientMap {n m : ℕ}
    (A : Fin m → Fin n → ℤ) : LoopQuot n → LoopQuot m :=
  fun q =>
    (_root_.Path.Homotopic.Quotient.map q (matrixMap A)).cast
      (matrixMap_base A).symm (matrixMap_base A).symm

/-- Matrix maps send explicit standard quotient representatives to explicit
standard representatives. -/
lemma matrixMapQuotientMap_decode {n m : ℕ}
    (A : Fin m → Fin n → ℤ) (z : Fin n → ℤ) :
    matrixMapQuotientMap A (decode z) =
      decode (matrixAction A z) := by
  change Quotient.mk'
      (((standardLoop z).map (matrixMap A).continuous).cast
        (matrixMap_base A).symm (matrixMap_base A).symm) =
    Quotient.mk' (standardLoop (matrixAction A z))
  rw [matrixMap_standardLoop]

/-- The quotient winding classifier intertwines an integer matrix map with
the corresponding lattice action. -/
theorem encode_matrixMapQuotientMap {n m : ℕ}
    (A : Fin m → Fin n → ℤ) (q : LoopQuot n) :
    encode (matrixMapQuotientMap A q) = matrixAction A (encode q) := by
  induction q using _root_.Path.Homotopic.Quotient.ind with
  | mk γ =>
    change encode (matrixMapQuotientMap A (Quotient.mk' γ)) =
      matrixAction A (encode (Quotient.mk' γ))
    rw [← decode_encode (Quotient.mk' γ)]
    rw [matrixMapQuotientMap_decode]
    simp only [encode_decode]

/-- The path-based winding classifier is natural for arbitrary integer
matrix maps, including the explicit endpoint cast from the mapped source
basepoint to the canonical target basepoint. -/
theorem loopQuotContinuousMulEquivIntVector_at_path_matrixMap
    {n m : ℕ} (A : Fin m → Fin n → ℤ) (x : Carrier n)
    (p : _root_.Path (base n) x)
    (q : QuotientFundamentalGroup.LoopQuot (Carrier n) x) :
    (loopQuotContinuousMulEquivIntVector_at_path m
      (matrixMap A x)
      ((p.map (matrixMap A).continuous).cast
        (matrixMap_base A).symm rfl))
        (matrixMapQuotientContinuousMulHomAt A x q) =
      Multiplicative.ofAdd
        (matrixAction A
          (Multiplicative.toAdd
            (loopQuotContinuousMulEquivIntVector_at_path n x p q))) := by
  let r : LoopQuot n :=
    (QuotientFundamentalGroup.basepointChangeContinuousMulEquiv p).symm q
  have hr :
      _root_.Path.Homotopic.Quotient.map q (matrixMap A) =
        QuotientFundamentalGroup.basepointChangeContinuousMulEquiv
          (p.map (matrixMap A).continuous)
          (_root_.Path.Homotopic.Quotient.map r (matrixMap A)) := by
    have hnat :=
      QuotientFundamentalGroup.basepointChange_quotientMap_naturality
        p (matrixMap A) r
    have hpr :
        QuotientFundamentalGroup.basepointChangeContinuousMulEquiv p
            ((QuotientFundamentalGroup.basepointChangeContinuousMulEquiv p).symm q) = q :=
      (QuotientFundamentalGroup.basepointChangeContinuousMulEquiv p).apply_symm_apply q
    rw [hpr] at hnat
    exact hnat
  have hcast :
      QuotientFundamentalGroup.basepointChangeContinuousMulEquiv
          ((p.map (matrixMap A).continuous).cast
            (matrixMap_base A).symm rfl)
          ((_root_.Path.Homotopic.Quotient.map r (matrixMap A)).cast
            (matrixMap_base A).symm (matrixMap_base A).symm) =
        QuotientFundamentalGroup.basepointChangeContinuousMulEquiv
          (p.map (matrixMap A).continuous)
          (_root_.Path.Homotopic.Quotient.map r (matrixMap A)) := by
    have htest := basepointChangeContinuousMulEquiv_pathCast
      (p.map (matrixMap A).continuous)
      (matrixMap_base A).symm rfl
      ((_root_.Path.Homotopic.Quotient.map r (matrixMap A)).cast
        (matrixMap_base A).symm (matrixMap_base A).symm)
    have hround := quotientCast_roundtrip
      (X := Carrier m) (matrixMap_base A)
      (_root_.Path.Homotopic.Quotient.map r (matrixMap A))
    rw [hround] at htest
    simpa only [_root_.Path.Homotopic.Quotient.cast_rfl_rfl] using htest
  rw [loopQuotContinuousMulEquivIntVector_at_path,
    matrixMapQuotientContinuousMulHomAt_apply]
  change
    (loopQuotContinuousMulEquivIntVector m)
      ((QuotientFundamentalGroup.basepointChangeContinuousMulEquiv
        ((p.map (matrixMap A).continuous).cast
          (matrixMap_base A).symm rfl)).symm
        (_root_.Path.Homotopic.Quotient.map q (matrixMap A))) =
      Multiplicative.ofAdd
        (matrixAction A
          (Multiplicative.toAdd
            (((QuotientFundamentalGroup.basepointChangeContinuousMulEquiv p).symm.trans
              (loopQuotContinuousMulEquivIntVector n)) q)))
  rw [hr]
  have hinv :
      (QuotientFundamentalGroup.basepointChangeContinuousMulEquiv
        ((p.map (matrixMap A).continuous).cast
          (matrixMap_base A).symm rfl)).symm
          (QuotientFundamentalGroup.basepointChangeContinuousMulEquiv
            (p.map (matrixMap A).continuous)
            (_root_.Path.Homotopic.Quotient.map r (matrixMap A))) =
        (_root_.Path.Homotopic.Quotient.map r (matrixMap A)).cast
          (matrixMap_base A).symm (matrixMap_base A).symm := by
    rw [← hcast]
    exact (QuotientFundamentalGroup.basepointChangeContinuousMulEquiv
      ((p.map (matrixMap A).continuous).cast
        (matrixMap_base A).symm rfl)).symm_apply_apply _
  rw [hinv]
  apply Multiplicative.ext
  change encode ((_root_.Path.Homotopic.Quotient.map r (matrixMap A)).cast
      (matrixMap_base A).symm (matrixMap_base A).symm) =
    matrixAction A (encode r)
  simpa [matrixMapQuotientMap] using
    (encode_matrixMapQuotientMap A r)

/-- The canonical arbitrary-basepoint winding classifier is natural for
integer matrix maps, by path-independence of the abelian target transport. -/
theorem loopQuotContinuousMulEquivIntVector_at_matrixMap
    {n m : ℕ} (A : Fin m → Fin n → ℤ) (x : Carrier n)
    (q : QuotientFundamentalGroup.LoopQuot (Carrier n) x) :
    (loopQuotContinuousMulEquivIntVector_at m
      (matrixMap A x))
        (matrixMapQuotientContinuousMulHomAt A x q) =
      Multiplicative.ofAdd
        (matrixAction A
          (Multiplicative.toAdd
            (loopQuotContinuousMulEquivIntVector_at n x q))) := by
  let p : _root_.Path (base n) x := PathConnectedSpace.somePath (base n) x
  let p' : _root_.Path (base m) (matrixMap A x) :=
    PathConnectedSpace.somePath (base m) (matrixMap A x)
  have h := loopQuotContinuousMulEquivIntVector_at_path_matrixMap
    A x p q
  have ht := loopQuotContinuousMulEquivIntVector_at_path_eq m
    (matrixMap A x)
    ((p.map (matrixMap A).continuous).cast (matrixMap_base A).symm rfl) p'
  have htq := congrArg
    (fun E => E (matrixMapQuotientContinuousMulHomAt A x q)) ht
  rw [htq] at h
  have hs := loopQuotContinuousMulEquivIntVector_at_path_eq n x p
    (PathConnectedSpace.somePath (base n) x)
  have hsq := congrArg (fun E => E q) hs
  rw [← hsq] at h
  simpa [p, p', loopQuotContinuousMulEquivIntVector_at_path,
    loopQuotContinuousMulEquivIntVector_at,
    QuotientFundamentalGroup.pathConnectedBasepointContinuousMulEquiv] using h

/-- At arbitrary basepoints, the image of the matrix-induced quotient
homomorphism is exactly the image of the corresponding lattice action. -/
theorem matrixMapQuotientContinuousMulHomAt_mem_range_iff
    {n m : ℕ} (A : Fin m → Fin n → ℤ) (x : Carrier n)
    (q : QuotientFundamentalGroup.LoopQuot (Carrier m) (matrixMap A x)) :
    q ∈ Set.range (matrixMapQuotientContinuousMulHomAt A x) ↔
      Multiplicative.toAdd
          ((loopQuotContinuousMulEquivIntVector_at m (matrixMap A x)) q) ∈
        Set.range (matrixAction A) := by
  let eₙ := loopQuotContinuousMulEquivIntVector_at n x
  let eₘ := loopQuotContinuousMulEquivIntVector_at m (matrixMap A x)
  constructor
  · rintro ⟨p, rfl⟩
    have hnat := loopQuotContinuousMulEquivIntVector_at_matrixMap A x p
    have hvec :
        Multiplicative.toAdd (eₘ
            (matrixMapQuotientContinuousMulHomAt A x p)) =
          matrixAction A (Multiplicative.toAdd (eₙ p)) := by
      rw [hnat]
      rfl
    rw [hvec]
    exact ⟨Multiplicative.toAdd (eₙ p), rfl⟩
  · rintro ⟨z, hz⟩
    refine ⟨eₙ.symm (Multiplicative.ofAdd z), ?_⟩
    apply eₘ.injective
    have hnat := loopQuotContinuousMulEquivIntVector_at_matrixMap A x
      (eₙ.symm (Multiplicative.ofAdd z))
    rw [hnat]
    apply Multiplicative.ext
    change matrixAction A
        (Multiplicative.toAdd (eₙ (eₙ.symm (Multiplicative.ofAdd z)))) =
      Multiplicative.toAdd (eₘ q)
    rw [eₙ.apply_symm_apply]
    exact hz

/-- At arbitrary basepoints, the kernel of the matrix-induced quotient
homomorphism is exactly the kernel of the integer matrix action. -/
theorem matrixMapQuotientContinuousMulHomAt_eq_one_iff
    {n m : ℕ} (A : Fin m → Fin n → ℤ) (x : Carrier n)
    (q : QuotientFundamentalGroup.LoopQuot (Carrier n) x) :
    matrixMapQuotientContinuousMulHomAt A x q = 1 ↔
      matrixAction A
          (Multiplicative.toAdd
            ((loopQuotContinuousMulEquivIntVector_at n x) q)) = 0 := by
  let eₙ := loopQuotContinuousMulEquivIntVector_at n x
  let eₘ := loopQuotContinuousMulEquivIntVector_at m (matrixMap A x)
  constructor
  · intro h
    have hq := congrArg (fun r => eₘ r)
      (show matrixMapQuotientContinuousMulHomAt A x q = 1 from h)
    have hnat := loopQuotContinuousMulEquivIntVector_at_matrixMap A x q
    rw [hnat] at hq
    have h_one : eₘ (1 : QuotientFundamentalGroup.LoopQuot
        (Carrier m) (matrixMap A x)) = 1 := eₘ.map_one
    rw [h_one] at hq
    apply Multiplicative.ofAdd.injective
    exact hq
  · intro h
    apply eₘ.injective
    have hnat := loopQuotContinuousMulEquivIntVector_at_matrixMap A x q
    rw [hnat]
    have h_one : eₘ (1 : QuotientFundamentalGroup.LoopQuot
        (Carrier m) (matrixMap A x)) = 1 := eₘ.map_one
    rw [h_one]
    apply Multiplicative.ext
    change matrixAction A (Multiplicative.toAdd (eₙ q)) = 0
    exact h

/-- Injectivity of the arbitrary-basepoint matrix quotient homomorphism is
exactly injectivity of the induced integer matrix action. -/
theorem matrixMapQuotientContinuousMulHomAt_injective_iff
    {n m : ℕ} (A : Fin m → Fin n → ℤ) (x : Carrier n) :
    Function.Injective (matrixMapQuotientContinuousMulHomAt A x) ↔
      Function.Injective (matrixAction A) := by
  let eₙ := loopQuotContinuousMulEquivIntVector_at n x
  let eₘ := loopQuotContinuousMulEquivIntVector_at m (matrixMap A x)
  constructor
  · intro hinj z w hzw
    let p := eₙ.symm (Multiplicative.ofAdd z)
    let q := eₙ.symm (Multiplicative.ofAdd w)
    have hmap :
        matrixMapQuotientContinuousMulHomAt A x p =
          matrixMapQuotientContinuousMulHomAt A x q := by
      apply eₘ.injective
      have hp := loopQuotContinuousMulEquivIntVector_at_matrixMap A x p
      have hq := loopQuotContinuousMulEquivIntVector_at_matrixMap A x q
      rw [hp, hq]
      apply Multiplicative.ext
      change matrixAction A (Multiplicative.toAdd (eₙ p)) =
        matrixAction A (Multiplicative.toAdd (eₙ q))
      simp [p, q, hzw]
    have hpq := hinj hmap
    have heq := congrArg (fun r => eₙ r) hpq
    have hvec := congrArg (fun r => Multiplicative.toAdd r) heq
    simpa [p, q] using hvec
  · intro hinj p q hmap
    apply eₙ.injective
    apply Multiplicative.ext
    apply hinj
    have hmap' := congrArg (fun r => eₘ r) hmap
    have hp := loopQuotContinuousMulEquivIntVector_at_matrixMap A x p
    have hq := loopQuotContinuousMulEquivIntVector_at_matrixMap A x q
    rw [hp, hq] at hmap'
    exact Multiplicative.ofAdd.injective hmap'

/-- Surjectivity of the arbitrary-basepoint matrix quotient homomorphism is
exactly surjectivity of the induced integer matrix action. -/
theorem matrixMapQuotientContinuousMulHomAt_surjective_iff
    {n m : ℕ} (A : Fin m → Fin n → ℤ) (x : Carrier n) :
    Function.Surjective (matrixMapQuotientContinuousMulHomAt A x) ↔
      Function.Surjective (matrixAction A) := by
  let eₙ := loopQuotContinuousMulEquivIntVector_at n x
  let eₘ := loopQuotContinuousMulEquivIntVector_at m (matrixMap A x)
  constructor
  · intro hsurj w
    obtain ⟨q, hq⟩ := hsurj (eₘ.symm (Multiplicative.ofAdd w))
    have hq' := congrArg (fun r => eₘ r) hq
    have hnat := loopQuotContinuousMulEquivIntVector_at_matrixMap A x q
    rw [hnat] at hq'
    rw [eₘ.apply_symm_apply] at hq'
    refine ⟨Multiplicative.toAdd (eₙ q), ?_⟩
    exact Multiplicative.ofAdd.injective hq'
  · intro hsurj q
    obtain ⟨z, hz⟩ := hsurj (Multiplicative.toAdd (eₘ q))
    refine ⟨eₙ.symm (Multiplicative.ofAdd z), ?_⟩
    apply eₘ.injective
    have hnat := loopQuotContinuousMulEquivIntVector_at_matrixMap A x
      (eₙ.symm (Multiplicative.ofAdd z))
    rw [hnat]
    apply Multiplicative.ext
    change matrixAction A
        (Multiplicative.toAdd (eₙ (eₙ.symm (Multiplicative.ofAdd z)))) =
      Multiplicative.toAdd (eₘ q)
    rw [eₙ.apply_symm_apply]
    exact hz

/-- At every basepoint, a square matrix induces an injective quotient
homomorphism exactly when its determinant is nonzero. -/
theorem matrixMapQuotientContinuousMulHomAt_injective_iff_det_ne_zero
    {n : ℕ} (A : Fin n → Fin n → ℤ) (x : Carrier n) :
    Function.Injective (matrixMapQuotientContinuousMulHomAt A x) ↔
      Matrix.det A ≠ 0 := by
  rw [matrixMapQuotientContinuousMulHomAt_injective_iff,
    matrixAction_injective_iff_det_ne_zero]

/-- At every basepoint, a square matrix induces a surjective quotient
homomorphism exactly when its determinant is a unit in `ℤ`. -/
theorem matrixMapQuotientContinuousMulHomAt_surjective_iff_isUnit_det
    {n : ℕ} (A : Fin n → Fin n → ℤ) (x : Carrier n) :
    Function.Surjective (matrixMapQuotientContinuousMulHomAt A x) ↔
      IsUnit (Matrix.det A) := by
  rw [matrixMapQuotientContinuousMulHomAt_surjective_iff,
    matrixAction_surjective_iff_isUnit_det]

/-- Matrix quotient maps compose contravariantly. -/
theorem matrixMapQuotientMap_comp {n m k : ℕ}
    (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (q : LoopQuot n) :
    matrixMapQuotientMap B (matrixMapQuotientMap A q) =
      matrixMapQuotientMap (matrixCompose A B) q := by
  apply (equivIntVector k).injective
  change encode (matrixMapQuotientMap B (matrixMapQuotientMap A q)) =
    encode (matrixMapQuotientMap (matrixCompose A B) q)
  rw [encode_matrixMapQuotientMap, encode_matrixMapQuotientMap,
    encode_matrixMapQuotientMap]
  exact matrixAction_comp A B (encode q)

/-- The identity matrix induces the identity quotient map. -/
theorem matrixMapQuotientMap_id {n : ℕ} (q : LoopQuot n) :
    matrixMapQuotientMap (matrixIdentity n) q = q := by
  apply (equivIntVector n).injective
  change encode (matrixMapQuotientMap (matrixIdentity n) q) = encode q
  rw [encode_matrixMapQuotientMap]
  exact matrixAction_id n (encode q)

/-- The image of a matrix quotient map is exactly the preimage of the lattice
image under the winding equivalence. -/
theorem matrixMapQuotientMap_mem_range_iff {n m : ℕ}
    (A : Fin m → Fin n → ℤ) (q : LoopQuot m) :
    q ∈ Set.range (matrixMapQuotientMap A) ↔
      encode q ∈ Set.range (matrixAction A) := by
  constructor
  · rintro ⟨p, rfl⟩
    rw [encode_matrixMapQuotientMap]
    exact ⟨encode p, rfl⟩
  · rintro ⟨z, hz⟩
    refine ⟨decode z, ?_⟩
    apply (equivIntVector m).injective
    change encode (matrixMapQuotientMap A (decode z)) = encode q
    rw [encode_matrixMapQuotientMap, encode_decode]
    exact hz

/-- The kernel of a matrix quotient map is the kernel of its winding-lattice
action. -/
theorem matrixMapQuotientMap_eq_zero_iff {n m : ℕ}
    (A : Fin m → Fin n → ℤ) (q : LoopQuot n) :
    matrixMapQuotientMap A q = (0 : LoopQuot m) ↔
      matrixAction A (encode q) = 0 := by
  constructor
  · intro h
    have h' := congrArg (fun r => encode r) h
    rw [encode_matrixMapQuotientMap] at h'
    have hm : encode (0 : LoopQuot m) = 0 :=
      (loopQuotAddEquivIntVector m).map_zero
    rw [hm] at h'
    exact h'
  · intro h
    apply (equivIntVector m).injective
    change encode (matrixMapQuotientMap A q) = encode (0 : LoopQuot m)
    rw [encode_matrixMapQuotientMap]
    have hm : encode (0 : LoopQuot m) = 0 :=
      (loopQuotAddEquivIntVector m).map_zero
    rw [hm]
    exact h

/-- Injectivity of a matrix quotient map is exactly injectivity of its integer
matrix action. -/
theorem matrixMapQuotientMap_injective_iff {n m : ℕ}
    (A : Fin m → Fin n → ℤ) :
    Function.Injective (matrixMapQuotientMap A) ↔
      Function.Injective (matrixAction A) := by
  constructor
  · intro hinj z w hzw
    let p : LoopQuot n := decode z
    let q : LoopQuot n := decode w
    have hmap : matrixMapQuotientMap A p = matrixMapQuotientMap A q := by
      apply (equivIntVector m).injective
      change encode (matrixMapQuotientMap A p) =
        encode (matrixMapQuotientMap A q)
      rw [encode_matrixMapQuotientMap, encode_matrixMapQuotientMap]
      simpa [p, q] using hzw
    have hpq := hinj hmap
    have hvec := congrArg (fun r => encode r) hpq
    simpa [p, q] using hvec
  · intro hinj p q hmap
    apply (equivIntVector n).injective
    change encode p = encode q
    apply hinj
    have hmap' := congrArg (fun r => encode r) hmap
    rw [encode_matrixMapQuotientMap, encode_matrixMapQuotientMap] at hmap'
    exact hmap'

/-- Surjectivity of a matrix quotient map is exactly surjectivity of its
integer matrix action. -/
theorem matrixMapQuotientMap_surjective_iff {n m : ℕ}
    (A : Fin m → Fin n → ℤ) :
    Function.Surjective (matrixMapQuotientMap A) ↔
      Function.Surjective (matrixAction A) := by
  constructor
  · intro hsurj w
    obtain ⟨q, hq⟩ := hsurj (decode w)
    have hq' := congrArg (fun r => encode r) hq
    rw [encode_matrixMapQuotientMap, encode_decode] at hq'
    exact ⟨encode q, hq'⟩
  · intro hsurj q
    obtain ⟨z, hz⟩ := hsurj (encode q)
    refine ⟨decode z, ?_⟩
    apply (equivIntVector m).injective
    change encode (matrixMapQuotientMap A (decode z)) = encode q
    rw [encode_matrixMapQuotientMap, encode_decode]
    exact hz

/-- For a square matrix, the canonical quotient action is injective exactly
when the matrix determinant is nonzero. -/
theorem matrixMapQuotientMap_injective_iff_det_ne_zero {n : ℕ}
    (A : Fin n → Fin n → ℤ) :
    Function.Injective (matrixMapQuotientMap A) ↔ Matrix.det A ≠ 0 := by
  rw [matrixMapQuotientMap_injective_iff,
    matrixAction_injective_iff_det_ne_zero]

/-- For a square matrix, the canonical quotient action is surjective exactly
when the determinant is a unit in `ℤ`. -/
theorem matrixMapQuotientMap_surjective_iff_isUnit_det {n : ℕ}
    (A : Fin n → Fin n → ℤ) :
    Function.Surjective (matrixMapQuotientMap A) ↔ IsUnit (Matrix.det A) := by
  rw [matrixMapQuotientMap_surjective_iff,
    matrixAction_surjective_iff_isUnit_det]

/-- Matrix quotient maps preserve the transported additive group law. -/
lemma matrixMapQuotientMap_map_zero {n m : ℕ}
    (A : Fin m → Fin n → ℤ) :
    matrixMapQuotientMap A (0 : LoopQuot n) = (0 : LoopQuot m) := by
  apply (equivIntVector m).injective
  change encode (matrixMapQuotientMap A (0 : LoopQuot n)) =
    encode (0 : LoopQuot m)
  rw [encode_matrixMapQuotientMap]
  have hn : encode (0 : LoopQuot n) = 0 :=
    (loopQuotAddEquivIntVector n).map_zero
  have hm : encode (0 : LoopQuot m) = 0 :=
    (loopQuotAddEquivIntVector m).map_zero
  rw [hn, hm]
  exact (matrixAction A).map_zero

lemma matrixMapQuotientMap_map_add {n m : ℕ}
    (A : Fin m → Fin n → ℤ) (x y : LoopQuot n) :
    matrixMapQuotientMap A (x + y) =
      matrixMapQuotientMap A x + matrixMapQuotientMap A y := by
  apply (equivIntVector m).injective
  change encode (matrixMapQuotientMap A (x + y)) =
    encode (matrixMapQuotientMap A x + matrixMapQuotientMap A y)
  rw [encode_matrixMapQuotientMap]
  have hxy : encode (x + y) = encode x + encode y :=
    (loopQuotAddEquivIntVector n).map_add x y
  have hmap :
      encode (matrixMapQuotientMap A x + matrixMapQuotientMap A y) =
        encode (matrixMapQuotientMap A x) +
          encode (matrixMapQuotientMap A y) :=
    (loopQuotAddEquivIntVector m).map_add _ _
  rw [hxy, hmap, encode_matrixMapQuotientMap,
    encode_matrixMapQuotientMap]
  exact (matrixAction A).map_add _ _

/-- The quotient action of an explicit two-sided matrix inverse is an
equivalence of based finite-torus loop classes. -/
noncomputable def matrixMapQuotientEquivOfInverse {n m : ℕ}
    (A : Fin m → Fin n → ℤ) (B : Fin n → Fin m → ℤ)
    (hAB : matrixCompose A B = matrixIdentity n)
    (hBA : matrixCompose B A = matrixIdentity m) :
    LoopQuot n ≃ LoopQuot m where
  toFun := matrixMapQuotientMap A
  invFun := matrixMapQuotientMap B
  left_inv := by
    intro q
    have hcomp := matrixMapQuotientMap_comp A B q
    rw [hAB, matrixMapQuotientMap_id] at hcomp
    exact hcomp
  right_inv := by
    intro q
    have hcomp := matrixMapQuotientMap_comp B A q
    rw [hBA, matrixMapQuotientMap_id] at hcomp
    exact hcomp

/-- The quotient equivalence from an explicit matrix inverse is a
homeomorphism for the discrete quotient topologies. -/
noncomputable def matrixMapQuotientHomeomorphOfInverse {n m : ℕ}
    (A : Fin m → Fin n → ℤ) (B : Fin n → Fin m → ℤ)
    (hAB : matrixCompose A B = matrixIdentity n)
    (hBA : matrixCompose B A = matrixIdentity m) :
    LoopQuot n ≃ₜ LoopQuot m where
  toEquiv := matrixMapQuotientEquivOfInverse A B hAB hBA
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- The inverse quotient action is a continuous additive equivalence for the
transported winding-group structures. -/
noncomputable def matrixMapQuotientContinuousAddEquivOfInverse {n m : ℕ}
    (A : Fin m → Fin n → ℤ) (B : Fin n → Fin m → ℤ)
    (hAB : matrixCompose A B = matrixIdentity n)
    (hBA : matrixCompose B A = matrixIdentity m) :
    LoopQuot n ≃ₜ+ LoopQuot m where
  toEquiv := matrixMapQuotientEquivOfInverse A B hAB hBA
  map_add' := matrixMapQuotientMap_map_add A
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- The canonical quotient equivalence induced by a unimodular square
matrix. -/
noncomputable def matrixMapQuotientEquivOfDetUnit {n : ℕ}
    (A : Fin n → Fin n → ℤ) (hA : IsUnit (Matrix.det A)) :
    LoopQuot n ≃ LoopQuot n :=
  matrixMapQuotientEquivOfInverse A (matrixNonsingInv A)
    (matrixCompose_nonsingInv_mul_of_det_unit A hA)
    (matrixCompose_mul_nonsingInv_of_det_unit A hA)

/-- A unimodular square matrix induces a homeomorphism of the discrete
finite-torus loop-class quotient. -/
noncomputable def matrixMapQuotientHomeomorphOfDetUnit {n : ℕ}
    (A : Fin n → Fin n → ℤ) (hA : IsUnit (Matrix.det A)) :
    LoopQuot n ≃ₜ LoopQuot n :=
  matrixMapQuotientHomeomorphOfInverse A (matrixNonsingInv A)
    (matrixCompose_nonsingInv_mul_of_det_unit A hA)
    (matrixCompose_mul_nonsingInv_of_det_unit A hA)

/-- The unimodular quotient action is a continuous additive equivalence for
the transported winding-group structure. -/
noncomputable def matrixMapQuotientContinuousAddEquivOfDetUnit {n : ℕ}
    (A : Fin n → Fin n → ℤ) (hA : IsUnit (Matrix.det A)) :
    LoopQuot n ≃ₜ+ LoopQuot n :=
  matrixMapQuotientContinuousAddEquivOfInverse A (matrixNonsingInv A)
    (matrixCompose_nonsingInv_mul_of_det_unit A hA)
    (matrixCompose_mul_nonsingInv_of_det_unit A hA)

/-- The map of loop quotients induced by an integer matrix, as an additive homomorphism. -/
noncomputable def matrixMapQuotientAddHom {n m : ℕ}
    (A : Fin m → Fin n → ℤ) : LoopQuot n →+ LoopQuot m where
  toFun := matrixMapQuotientMap A
  map_zero' := matrixMapQuotientMap_map_zero A
  map_add' := matrixMapQuotientMap_map_add A

@[simp] theorem matrixMapQuotientAddHom_apply {n m : ℕ}
    (A : Fin m → Fin n → ℤ) (q : LoopQuot n) :
    matrixMapQuotientAddHom A q = matrixMapQuotientMap A q :=
  rfl

/-- The rectangular finite-torus quotient maps inherit the additive cokernel
sequence for arbitrary composable dimensions.  Injectivity of the second
quotient action is the exact hypothesis needed for the first map. -/
theorem matrixMapQuotientAddHom_rectangular_cokernel_shortExact_of_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixMapQuotientAddHom B)) :
    ∃ f : LoopQuot m ⧸ (matrixMapQuotientAddHom A).range →+
          LoopQuot k ⧸
            ((matrixMapQuotientAddHom B).comp
              (matrixMapQuotientAddHom A)).range,
    ∃ g : LoopQuot k ⧸
          ((matrixMapQuotientAddHom B).comp
            (matrixMapQuotientAddHom A)).range →+
          LoopQuot k ⧸ (matrixMapQuotientAddHom B).range,
    ∃ _e : ((LoopQuot k ⧸
          ((matrixMapQuotientAddHom B).comp
            (matrixMapQuotientAddHom A)).range) ⧸ g.ker) ≃+
          LoopQuot k ⧸ (matrixMapQuotientAddHom B).range,
      Function.Injective f ∧ g.ker = f.range ∧ Function.Surjective g := by
  refine ⟨addCokernelCompMap (matrixMapQuotientAddHom A)
      (matrixMapQuotientAddHom B),
    addCokernelCompProjection (matrixMapQuotientAddHom A)
      (matrixMapQuotientAddHom B),
    addCokernelCompProjection_quotientKerEquiv
      (matrixMapQuotientAddHom A) (matrixMapQuotientAddHom B), ?_⟩
  exact addCokernelComp_shortExact_of_injective
    (matrixMapQuotientAddHom A) (matrixMapQuotientAddHom B) hB

/-- Rectangular finite-torus quotient maps inherit the product exponent bound
for their additive cokernel sequence. -/
theorem matrixMapQuotientAddHom_rectangular_cokernel_exponent_dvd_mul
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ) :
    AddMonoid.exponent
        (LoopQuot k ⧸ ((matrixMapQuotientAddHom B).comp
          (matrixMapQuotientAddHom A)).range) ∣
      AddMonoid.exponent (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) *
        AddMonoid.exponent (LoopQuot k ⧸ (matrixMapQuotientAddHom B).range) := by
  exact addCokernelComp_exponent_dvd_mul
    (matrixMapQuotientAddHom A) (matrixMapQuotientAddHom B)

/-- Injective rectangular finite-torus sequences have a sharp lcm lower bound
on the composite cokernel exponent. -/
theorem matrixMapQuotientAddHom_rectangular_cokernel_exponent_lcm_dvd_of_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixMapQuotientAddHom B)) :
    Nat.lcm
        (AddMonoid.exponent (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range))
        (AddMonoid.exponent (LoopQuot k ⧸ (matrixMapQuotientAddHom B).range)) ∣
      AddMonoid.exponent
        (LoopQuot k ⧸ ((matrixMapQuotientAddHom B).comp
          (matrixMapQuotientAddHom A)).range) := by
  exact addCokernelComp_exponent_lcm_dvd_of_injective
    (matrixMapQuotientAddHom A) (matrixMapQuotientAddHom B) hB

/-- The finite-torus lcm lower bound also follows from injectivity of the
underlying rectangular lattice action. -/
theorem matrixMapQuotientAddHom_rectangular_cokernel_exponent_lcm_dvd_of_matrixAction_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixAction B)) :
    Nat.lcm
        (AddMonoid.exponent (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range))
        (AddMonoid.exponent (LoopQuot k ⧸ (matrixMapQuotientAddHom B).range)) ∣
      AddMonoid.exponent
        (LoopQuot k ⧸ ((matrixMapQuotientAddHom B).comp
          (matrixMapQuotientAddHom A)).range) := by
  apply matrixMapQuotientAddHom_rectangular_cokernel_exponent_lcm_dvd_of_injective
    A B
  change Function.Injective (matrixMapQuotientMap B)
  exact (matrixMapQuotientMap_injective_iff B).mpr hB

/-- Rectangular finite-torus cokernels have the exact prime-support law for
their composite exponent. -/
theorem matrixMapQuotientAddHom_rectangular_cokernel_exponent_prime_dvd_iff_of_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixMapQuotientAddHom B)) (p : ℕ)
    (hp : Nat.Prime p) :
    p ∣ AddMonoid.exponent
        (LoopQuot k ⧸ ((matrixMapQuotientAddHom B).comp
          (matrixMapQuotientAddHom A)).range) ↔
      p ∣ AddMonoid.exponent
          (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) ∨
        p ∣ AddMonoid.exponent
          (LoopQuot k ⧸ (matrixMapQuotientAddHom B).range) := by
  exact addCokernelComp_exponent_prime_dvd_iff_of_injective
    (matrixMapQuotientAddHom A) (matrixMapQuotientAddHom B) hB p hp

/-- The finite-torus prime-support law also follows from injectivity of the
underlying rectangular lattice action. -/
theorem matrixMapQuotientAddHom_rectangular_cokernel_exponent_prime_dvd_iff_of_matrixAction_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixAction B)) (p : ℕ) (hp : Nat.Prime p) :
    p ∣ AddMonoid.exponent
        (LoopQuot k ⧸ ((matrixMapQuotientAddHom B).comp
          (matrixMapQuotientAddHom A)).range) ↔
      p ∣ AddMonoid.exponent
          (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) ∨
        p ∣ AddMonoid.exponent
          (LoopQuot k ⧸ (matrixMapQuotientAddHom B).range) := by
  apply matrixMapQuotientAddHom_rectangular_cokernel_exponent_prime_dvd_iff_of_injective
    A B ?_ p hp
  change Function.Injective (matrixMapQuotientMap B)
  exact (matrixMapQuotientMap_injective_iff B).mpr hB

/-- For coprime successive finite-torus exponents, the rectangular composite
cokernel exponent is their product. -/
theorem matrixMapQuotientAddHom_rectangular_cokernel_exponent_eq_mul_of_coprime_of_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixMapQuotientAddHom B))
    (hcop : Nat.Coprime
      (AddMonoid.exponent (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range))
      (AddMonoid.exponent (LoopQuot k ⧸ (matrixMapQuotientAddHom B).range))) :
    AddMonoid.exponent
        (LoopQuot k ⧸ ((matrixMapQuotientAddHom B).comp
          (matrixMapQuotientAddHom A)).range) =
      AddMonoid.exponent (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) *
        AddMonoid.exponent (LoopQuot k ⧸ (matrixMapQuotientAddHom B).range) := by
  exact addCokernelComp_exponent_eq_mul_of_coprime_of_injective
    (matrixMapQuotientAddHom A) (matrixMapQuotientAddHom B) hB hcop

/-- The finite-torus coprime exponent product follows from injectivity of the
underlying rectangular lattice action. -/
theorem matrixMapQuotientAddHom_rectangular_cokernel_exponent_eq_mul_of_matrixAction_coprime_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixAction B))
    (hcop : Nat.Coprime
      (AddMonoid.exponent (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range))
      (AddMonoid.exponent (LoopQuot k ⧸ (matrixMapQuotientAddHom B).range))) :
    AddMonoid.exponent
        (LoopQuot k ⧸ ((matrixMapQuotientAddHom B).comp
          (matrixMapQuotientAddHom A)).range) =
      AddMonoid.exponent (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) *
        AddMonoid.exponent (LoopQuot k ⧸ (matrixMapQuotientAddHom B).range) := by
  apply matrixMapQuotientAddHom_rectangular_cokernel_exponent_eq_mul_of_coprime_of_injective
    A B
  · change Function.Injective (matrixMapQuotientMap B)
    exact (matrixMapQuotientMap_injective_iff B).mpr hB
  · exact hcop

/-- Injective rectangular finite-torus sequences multiply cokernel
cardinalities. -/
theorem matrixMapQuotientAddHom_rectangular_cokernel_card_mul_of_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixMapQuotientAddHom B)) :
    Nat.card (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) *
        Nat.card (LoopQuot k ⧸ (matrixMapQuotientAddHom B).range) =
      Nat.card
        (LoopQuot k ⧸ ((matrixMapQuotientAddHom B).comp
          (matrixMapQuotientAddHom A)).range) := by
  exact addCokernelComp_card_mul_of_injective
    (matrixMapQuotientAddHom A) (matrixMapQuotientAddHom B) hB

/-- The finite-torus cardinality product follows from injectivity of the
underlying rectangular lattice action as well. -/
theorem matrixMapQuotientAddHom_rectangular_cokernel_card_mul_of_matrixAction_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixAction B)) :
    Nat.card (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) *
        Nat.card (LoopQuot k ⧸ (matrixMapQuotientAddHom B).range) =
      Nat.card
        (LoopQuot k ⧸ ((matrixMapQuotientAddHom B).comp
          (matrixMapQuotientAddHom A)).range) := by
  apply matrixMapQuotientAddHom_rectangular_cokernel_card_mul_of_injective A B
  change Function.Injective (matrixMapQuotientMap B)
  exact (matrixMapQuotientMap_injective_iff B).mpr hB

/-- Injective rectangular finite-torus sequences have a finite composite
cokernel exactly when both successive finite-torus cokernels are finite. -/
theorem matrixMapQuotientAddHom_rectangular_cokernel_finite_iff_of_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixMapQuotientAddHom B)) :
    (Finite (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) ∧
      Finite (LoopQuot k ⧸ (matrixMapQuotientAddHom B).range)) ↔
      Finite
        (LoopQuot k ⧸ ((matrixMapQuotientAddHom B).comp
          (matrixMapQuotientAddHom A)).range) := by
  exact addCokernelComp_finite_iff_of_injective
    (matrixMapQuotientAddHom A) (matrixMapQuotientAddHom B) hB

/-- The finite-torus finiteness equivalence follows from injectivity of the
underlying rectangular lattice action as well. -/
theorem matrixMapQuotientAddHom_rectangular_cokernel_finite_iff_of_matrixAction_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixAction B)) :
    (Finite (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) ∧
      Finite (LoopQuot k ⧸ (matrixMapQuotientAddHom B).range)) ↔
      Finite
        (LoopQuot k ⧸ ((matrixMapQuotientAddHom B).comp
          (matrixMapQuotientAddHom A)).range) := by
  apply matrixMapQuotientAddHom_rectangular_cokernel_finite_iff_of_injective A B
  change Function.Injective (matrixMapQuotientMap B)
  exact (matrixMapQuotientMap_injective_iff B).mpr hB

/-- Injectivity of the rectangular winding action is transported directly to
the corresponding finite-torus quotient cokernel sequence. -/
theorem matrixMapQuotientAddHom_rectangular_cokernel_shortExact_of_matrixAction_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixAction B)) :
    ∃ f : LoopQuot m ⧸ (matrixMapQuotientAddHom A).range →+
          LoopQuot k ⧸
            ((matrixMapQuotientAddHom B).comp
              (matrixMapQuotientAddHom A)).range,
    ∃ g : LoopQuot k ⧸
          ((matrixMapQuotientAddHom B).comp
            (matrixMapQuotientAddHom A)).range →+
          LoopQuot k ⧸ (matrixMapQuotientAddHom B).range,
    ∃ _e : ((LoopQuot k ⧸
          ((matrixMapQuotientAddHom B).comp
            (matrixMapQuotientAddHom A)).range) ⧸ g.ker) ≃+
          LoopQuot k ⧸ (matrixMapQuotientAddHom B).range,
      Function.Injective f ∧ g.ker = f.range ∧ Function.Surjective g := by
  apply matrixMapQuotientAddHom_rectangular_cokernel_shortExact_of_injective
    A B
  change Function.Injective (matrixMapQuotientMap B)
  exact (matrixMapQuotientMap_injective_iff B).mpr hB

/-- The rectangular topological cokernel embedding has the same exact
preimage-of-image injectivity criterion. -/
theorem matrixMapQuotientAddHom_rectangular_cokernel_compMap_injective_iff
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ) :
    Function.Injective
        (addCokernelCompMap (matrixMapQuotientAddHom A)
          (matrixMapQuotientAddHom B)) ↔
      AddSubgroup.comap (matrixMapQuotientAddHom B)
          ((matrixMapQuotientAddHom B).comp
            (matrixMapQuotientAddHom A)).range =
        (matrixMapQuotientAddHom A).range := by
  exact addCokernelCompMap_injective_iff
    (matrixMapQuotientAddHom A) (matrixMapQuotientAddHom B)

/-- The winding equivalence identifies the image of every integer-matrix
quotient map with the corresponding lattice image, as additive subgroups.
Unlike the determinant-index corollary below, this transport does not require
the matrix to be square or nonsingular. -/
theorem matrixMapQuotientAddHom_range_map {n m : ℕ}
    (A : Fin m → Fin n → ℤ) :
    (matrixMapQuotientAddHom A).range.map
        (loopQuotAddEquivIntVector m : LoopQuot m →+ (Fin m → ℤ)) =
      (matrixAction A).range := by
  ext z
  constructor
  · intro hz
    rw [AddSubgroup.mem_map] at hz
    rcases hz with ⟨p, hp, hpeq⟩
    rcases hp with ⟨q, hq⟩
    refine ⟨loopQuotAddEquivIntVector n q, ?_⟩
    rw [← hpeq, ← hq]
    change matrixAction A (loopQuotAddEquivIntVector n q) =
      loopQuotAddEquivIntVector m (matrixMapQuotientAddHom A q)
    rw [matrixMapQuotientAddHom_apply]
    exact (encode_matrixMapQuotientMap A q).symm
  · intro hz
    rcases hz with ⟨v, rfl⟩
    refine ⟨matrixMapQuotientAddHom A
        ((loopQuotAddEquivIntVector n).symm v),
      ⟨(loopQuotAddEquivIntVector n).symm v, rfl⟩, ?_⟩
    have hnat := encode_matrixMapQuotientMap A
      ((loopQuotAddEquivIntVector n).symm v)
    have hev : loopQuotAddEquivIntVector n
        ((loopQuotAddEquivIntVector n).symm v) = v :=
      (loopQuotAddEquivIntVector n).apply_symm_apply v
    calc
      loopQuotAddEquivIntVector m
          (matrixMapQuotientAddHom A
            ((loopQuotAddEquivIntVector n).symm v)) =
          matrixAction A
            (loopQuotAddEquivIntVector n
              ((loopQuotAddEquivIntVector n).symm v)) := by
        change encode (matrixMapQuotientMap A
            ((loopQuotAddEquivIntVector n).symm v)) =
          matrixAction A (encode
            ((loopQuotAddEquivIntVector n).symm v))
        exact hnat
      _ = matrixAction A v := by rw [hev]

end FiniteTorusWinding

end

end GeometricTopology
end Path
end ComputationalPaths
