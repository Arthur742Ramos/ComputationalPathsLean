/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Topology.FiniteTorusWinding.MatrixMap

/-!
# Cokernels on classes of loops

The results on lattice cokernels, transported to the classes of loops of the torus.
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

/-! The square adjugate certificate transports through the winding
equivalence to the finite-torus quotient cokernel. -/

/-- Every determinant multiple belongs to the square finite-torus matrix
image; the winding equivalence transports the lattice adjugate witness. -/
theorem matrixMapQuotientAddHom_det_smul_mem_range {n : ℕ}
    (A : Fin n → Fin n → ℤ) (x : LoopQuot n) :
    Matrix.det A • x ∈ (matrixMapQuotientAddHom A).range := by
  let e := loopQuotAddEquivIntVector n
  let v := e x
  have hLat : Matrix.det A • v ∈ (matrixAction A).range :=
    matrixAction_det_smul_mem_range A v
  rcases AddMonoidHom.mem_range.mp hLat with ⟨y, hy⟩
  refine AddMonoidHom.mem_range.mpr ⟨e.symm y, ?_⟩
  apply e.injective
  change encode (matrixMapQuotientAddHom A (e.symm y)) =
    encode (Matrix.det A • x)
  rw [matrixMapQuotientAddHom_apply, encode_matrixMapQuotientMap]
  change matrixAction A (e (e.symm y)) = encode (Matrix.det A • x)
  rw [e.apply_symm_apply]
  have hsmul : encode (Matrix.det A • x) = Matrix.det A • v := by
    change e (Matrix.det A • x) = Matrix.det A • v
    simp [v]
  rw [hsmul]
  exact hy

/-- The determinant annihilates every class in the square finite-torus
cokernel of the induced quotient homomorphism. -/
theorem matrixMapQuotientAddHom_cokernel_det_smul_eq_zero {n : ℕ}
    (A : Fin n → Fin n → ℤ) (x : LoopQuot n) :
    Matrix.det A • QuotientAddGroup.mk'
        (matrixMapQuotientAddHom A).range x = 0 := by
  rw [← (QuotientAddGroup.mk' (matrixMapQuotientAddHom A).range).map_zsmul]
  apply (QuotientAddGroup.eq_iff_sub_mem).2
  simpa using matrixMapQuotientAddHom_det_smul_mem_range A x

/-! The subgroup-level range calculation lifts to a quotient equivalence for
every rectangular matrix.  This is the structural winding transport used by
the square Smith-normal-form corollaries below, but it does not require a
determinant or a dimension equality. -/

/-- The winding equivalence transports the finite-torus cokernel of every
rectangular matrix to the corresponding integer-lattice cokernel. -/
noncomputable def matrixMapQuotientAddHom_cokernel_windingEquiv
    {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) ≃+
      ((Fin m → ℤ) ⧸ (matrixAction A).range) := by
  exact QuotientAddGroup.congr
    (matrixMapQuotientAddHom A).range (matrixAction A).range
    (loopQuotAddEquivIntVector m)
    (matrixMapQuotientAddHom_range_map A)

@[simp] theorem matrixMapQuotientAddHom_cokernel_windingEquiv_apply_mk
    {n m : ℕ} (A : Fin m → Fin n → ℤ) (q : LoopQuot m) :
    matrixMapQuotientAddHom_cokernel_windingEquiv A
        (QuotientAddGroup.mk'
          (matrixMapQuotientAddHom A).range q) =
      QuotientAddGroup.mk' (matrixAction A).range
        (loopQuotAddEquivIntVector m q) := by
  rfl

/-- The rectangular finite-torus and lattice cokernels have the same
cardinality, including the infinite case. -/
theorem matrixMapQuotientAddHom_cokernel_card_eq_matrixAction_cokernel
    {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    Nat.card (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) =
      Nat.card ((Fin m → ℤ) ⧸ (matrixAction A).range) := by
  exact Nat.card_congr
    (matrixMapQuotientAddHom_cokernel_windingEquiv A).toEquiv

/-- Finiteness of a rectangular finite-torus cokernel is equivalent to
finiteness of its lattice cokernel. -/
theorem matrixMapQuotientAddHom_cokernel_finite_iff_matrixAction_cokernel
    {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    Finite (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) ↔
      Finite ((Fin m → ℤ) ⧸ (matrixAction A).range) := by
  exact Equiv.finite_iff
    (matrixMapQuotientAddHom_cokernel_windingEquiv A).toEquiv

/-- The image of a square matrix on quotient loop classes has the same finite
index as its winding-lattice image. -/
theorem matrixMapQuotientAddHom_range_index_eq_natAbs_det {n : ℕ}
    (A : Fin n → Fin n → ℤ) (hA : Matrix.det A ≠ 0) :
    (matrixMapQuotientAddHom A).range.index = Int.natAbs (Matrix.det A) := by
  let e := loopQuotAddEquivIntVector n
  have hmap :
      (matrixMapQuotientAddHom A).range.map (e : LoopQuot n →+ (Fin n → ℤ)) =
        (matrixAction A).range := by
    exact matrixMapQuotientAddHom_range_map A
  have hi := AddSubgroup.index_map_equiv
      (matrixMapQuotientAddHom A).range e
  rw [hmap] at hi
  rw [← hi]
  rw [AddSubgroup.index_eq_card]
  let N : Submodule ℤ (Fin n → ℤ) := AddSubgroup.toIntSubmodule (matrixAction A).range
  let eQ : ((Fin n → ℤ) ⧸ (matrixAction A).range) ≃
      ((Fin n → ℤ) ⧸ N) :=
    Quotient.congr (Equiv.refl _) (by
      intro x y
      simp only [Equiv.refl_apply, QuotientAddGroup.leftRel_apply,
        Submodule.quotientRel_def]
      change -x + y ∈ (matrixAction A).range ↔ x - y ∈ (matrixAction A).range
      constructor
      · rintro ⟨z, hz⟩
        refine ⟨-z, ?_⟩
        rw [(matrixAction A).map_neg]
        simpa [sub_eq_add_neg, add_comm] using congrArg Neg.neg hz
      · rintro ⟨z, hz⟩
        refine ⟨-z, ?_⟩
        rw [(matrixAction A).map_neg]
        simpa [sub_eq_add_neg, add_comm] using congrArg Neg.neg hz)
  rw [Nat.card_congr eQ]
  simpa [N] using (matrixAction_cokernel_card_eq_natAbs_det A hA)

/-- The quotient of the finite-torus loop group by a non-singular matrix image
has cardinality `natAbs (det A)`. -/
theorem matrixMapQuotientAddHom_cokernel_card_eq_natAbs_det {n : ℕ}
    (A : Fin n → Fin n → ℤ) (hA : Matrix.det A ≠ 0) :
    Nat.card (LoopQuot n ⧸ (matrixMapQuotientAddHom A).range) =
      Int.natAbs (Matrix.det A) := by
  calc
    Nat.card (LoopQuot n ⧸ (matrixMapQuotientAddHom A).range) =
        (matrixMapQuotientAddHom A).range.index :=
      (AddSubgroup.index_eq_card _).symm
    _ = Int.natAbs (Matrix.det A) :=
      matrixMapQuotientAddHom_range_index_eq_natAbs_det A hA

/-- The topological quotient obstruction has the same multiplicative index
law under composition of non-singular square matrix maps. -/
theorem matrixMapQuotientAddHom_cokernel_card_comp {n : ℕ}
    (A B : Fin n → Fin n → ℤ)
    (hA : Matrix.det A ≠ 0) (hB : Matrix.det B ≠ 0) :
    Nat.card (LoopQuot n ⧸
        (matrixMapQuotientAddHom (matrixCompose A B)).range) =
      Int.natAbs (Matrix.det A) * Int.natAbs (Matrix.det B) := by
  rw [matrixMapQuotientAddHom_cokernel_card_eq_natAbs_det (matrixCompose A B)]
  · rw [matrixCompose_det, Int.natAbs_mul]
    exact Nat.mul_comm _ _
  · rw [matrixCompose_det]
    exact mul_ne_zero hB hA

/-- Composition induces the canonical additive map from the topological
quotient cokernel of `A` into that of `B ∘ A`. -/
noncomputable def matrixMapQuotientAddHom_cokernel_compMap {n : ℕ}
    (A B : Fin n → Fin n → ℤ) :
    LoopQuot n ⧸ (matrixMapQuotientAddHom A).range →+
      LoopQuot n ⧸ (matrixMapQuotientAddHom (matrixCompose A B)).range := by
  let N : AddSubgroup (LoopQuot n) := (matrixMapQuotientAddHom A).range
  let M : AddSubgroup (LoopQuot n) :=
    (matrixMapQuotientAddHom (matrixCompose A B)).range
  have hNM : N ≤ AddSubgroup.comap (matrixMapQuotientAddHom B) M := by
    intro q hq
    rw [AddSubgroup.mem_comap]
    rcases (AddMonoidHom.mem_range).mp hq with ⟨w, hw⟩
    rw [AddMonoidHom.mem_range]
    refine ⟨w, ?_⟩
    rw [← hw]
    have hcomp : matrixMapQuotientAddHom (matrixCompose A B) w =
        matrixMapQuotientAddHom B (matrixMapQuotientAddHom A w) := by
      change matrixMapQuotientMap (matrixCompose A B) w =
        matrixMapQuotientMap B (matrixMapQuotientMap A w)
      exact (matrixMapQuotientMap_comp A B w).symm
    exact hcomp
  exact QuotientAddGroup.map N M (matrixMapQuotientAddHom B) hNM

/-- If `B` has nonzero determinant, the topological quotient cokernel map
induced by composition is injective. -/
theorem matrixMapQuotientAddHom_cokernel_compMap_injective_of_det_ne_zero
    {n : ℕ} (A B : Fin n → Fin n → ℤ) (hB : Matrix.det B ≠ 0) :
    Function.Injective (matrixMapQuotientAddHom_cokernel_compMap A B) := by
  let N : AddSubgroup (LoopQuot n) := (matrixMapQuotientAddHom A).range
  let M : AddSubgroup (LoopQuot n) :=
    (matrixMapQuotientAddHom (matrixCompose A B)).range
  have hNM : N ≤ AddSubgroup.comap (matrixMapQuotientAddHom B) M := by
    intro q hq
    rw [AddSubgroup.mem_comap]
    rcases (AddMonoidHom.mem_range).mp hq with ⟨w, hw⟩
    rw [AddMonoidHom.mem_range]
    refine ⟨w, ?_⟩
    rw [← hw]
    have hcomp : matrixMapQuotientAddHom (matrixCompose A B) w =
        matrixMapQuotientAddHom B (matrixMapQuotientAddHom A w) := by
      change matrixMapQuotientMap (matrixCompose A B) w =
        matrixMapQuotientMap B (matrixMapQuotientMap A w)
      exact (matrixMapQuotientMap_comp A B w).symm
    exact hcomp
  intro x y hxy
  obtain ⟨x', rfl⟩ := QuotientAddGroup.mk'_surjective N x
  obtain ⟨y', rfl⟩ := QuotientAddGroup.mk'_surjective N y
  change (QuotientAddGroup.map N M (matrixMapQuotientAddHom B) hNM)
      ((QuotientAddGroup.mk' N) x') =
    (QuotientAddGroup.map N M (matrixMapQuotientAddHom B) hNM)
      ((QuotientAddGroup.mk' N) y') at hxy
  rw [QuotientAddGroup.map_mk' N M (matrixMapQuotientAddHom B) hNM x',
    QuotientAddGroup.map_mk' N M (matrixMapQuotientAddHom B) hNM y'] at hxy
  change (x' : LoopQuot n ⧸ N) = (y' : LoopQuot n ⧸ N)
  rw [QuotientAddGroup.eq_iff_sub_mem] at hxy ⊢
  rcases hxy with ⟨z, hz⟩
  rw [AddMonoidHom.mem_range]
  refine ⟨z, ?_⟩
  have hB_inj : Function.Injective (matrixMapQuotientAddHom B) :=
    (matrixMapQuotientMap_injective_iff_det_ne_zero B).mpr hB
  have hzero : matrixMapQuotientAddHom B
      (x' - y' - matrixMapQuotientAddHom A z) = 0 := by
    rw [map_sub, map_sub]
    have hcomp : matrixMapQuotientAddHom (matrixCompose A B) z =
        matrixMapQuotientAddHom B (matrixMapQuotientAddHom A z) :=
      by
        change matrixMapQuotientMap (matrixCompose A B) z =
          matrixMapQuotientMap B (matrixMapQuotientMap A z)
        exact (matrixMapQuotientMap_comp A B z).symm
    rw [← hcomp, hz]
    simp
  have hEq : x' - y' - matrixMapQuotientAddHom A z = 0 := by
    apply hB_inj
    simpa only [map_zero] using hzero
  have hrel : x' - y' = matrixMapQuotientAddHom A z := by
    exact sub_eq_zero.mp hEq
  rw [hrel]

/-- The composition cokernel map onto the cokernel of `B` is induced by the
identity on the topological loop-class quotient. -/
noncomputable def matrixMapQuotientAddHom_cokernel_compProjection {n : ℕ}
    (A B : Fin n → Fin n → ℤ) :
    LoopQuot n ⧸
        (matrixMapQuotientAddHom (matrixCompose A B)).range →+
      LoopQuot n ⧸ (matrixMapQuotientAddHom B).range := by
  let N : AddSubgroup (LoopQuot n) :=
    (matrixMapQuotientAddHom (matrixCompose A B)).range
  let M : AddSubgroup (LoopQuot n) := (matrixMapQuotientAddHom B).range
  have hNM : N ≤ AddSubgroup.comap (AddMonoidHom.id (LoopQuot n)) M := by
    intro q hq
    rw [AddSubgroup.mem_comap]
    rcases (AddMonoidHom.mem_range).mp hq with ⟨w, hw⟩
    rw [AddMonoidHom.mem_range]
    refine ⟨matrixMapQuotientAddHom A w, ?_⟩
    have hcomp : matrixMapQuotientAddHom (matrixCompose A B) w =
        matrixMapQuotientAddHom B (matrixMapQuotientAddHom A w) := by
      change matrixMapQuotientMap (matrixCompose A B) w =
        matrixMapQuotientMap B (matrixMapQuotientMap A w)
      exact (matrixMapQuotientMap_comp A B w).symm
    simpa only [AddMonoidHom.id_apply] using hcomp.symm.trans hw
  exact QuotientAddGroup.map N M (AddMonoidHom.id (LoopQuot n)) hNM

/-- The projection from the topological cokernel of `B ∘ A` to the cokernel
of `B` is surjective. -/
theorem matrixMapQuotientAddHom_cokernel_compProjection_surjective
    {n : ℕ} (A B : Fin n → Fin n → ℤ) :
    Function.Surjective
      (matrixMapQuotientAddHom_cokernel_compProjection A B) := by
  let N : AddSubgroup (LoopQuot n) :=
    (matrixMapQuotientAddHom (matrixCompose A B)).range
  let M : AddSubgroup (LoopQuot n) := (matrixMapQuotientAddHom B).range
  have hNM : N ≤ AddSubgroup.comap (AddMonoidHom.id (LoopQuot n)) M := by
    intro q hq
    rw [AddSubgroup.mem_comap]
    rcases (AddMonoidHom.mem_range).mp hq with ⟨w, hw⟩
    rw [AddMonoidHom.mem_range]
    refine ⟨matrixMapQuotientAddHom A w, ?_⟩
    have hcomp : matrixMapQuotientAddHom (matrixCompose A B) w =
        matrixMapQuotientAddHom B (matrixMapQuotientAddHom A w) := by
      change matrixMapQuotientMap (matrixCompose A B) w =
        matrixMapQuotientMap B (matrixMapQuotientMap A w)
      exact (matrixMapQuotientMap_comp A B w).symm
    simpa only [AddMonoidHom.id_apply] using hcomp.symm.trans hw
  intro y
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective M y
  refine ⟨(QuotientAddGroup.mk' N) v, ?_⟩
  change (QuotientAddGroup.map N M (AddMonoidHom.id (LoopQuot n)) hNM)
      ((QuotientAddGroup.mk' N) v) = (QuotientAddGroup.mk' M) v
  rw [QuotientAddGroup.map_mk' N M (AddMonoidHom.id (LoopQuot n)) hNM v]
  rfl

/-- The kernel of the topological projection onto the cokernel of `B` is
exactly the image of the composition map from the cokernel of `A`. -/
theorem matrixMapQuotientAddHom_cokernel_compProjection_ker_eq_range
    {n : ℕ} (A B : Fin n → Fin n → ℤ) :
    (matrixMapQuotientAddHom_cokernel_compProjection A B).ker =
      (matrixMapQuotientAddHom_cokernel_compMap A B).range := by
  let NA : AddSubgroup (LoopQuot n) := (matrixMapQuotientAddHom A).range
  let N : AddSubgroup (LoopQuot n) :=
    (matrixMapQuotientAddHom (matrixCompose A B)).range
  let M : AddSubgroup (LoopQuot n) := (matrixMapQuotientAddHom B).range
  have hNM : NA ≤ AddSubgroup.comap (matrixMapQuotientAddHom B) N := by
    intro q hq
    rw [AddSubgroup.mem_comap]
    rcases (AddMonoidHom.mem_range).mp hq with ⟨w, hw⟩
    rw [AddMonoidHom.mem_range]
    refine ⟨w, ?_⟩
    rw [← hw]
    have hcomp : matrixMapQuotientAddHom (matrixCompose A B) w =
        matrixMapQuotientAddHom B (matrixMapQuotientAddHom A w) := by
      change matrixMapQuotientMap (matrixCompose A B) w =
        matrixMapQuotientMap B (matrixMapQuotientMap A w)
      exact (matrixMapQuotientMap_comp A B w).symm
    exact hcomp
  have hNP : N ≤ AddSubgroup.comap (AddMonoidHom.id (LoopQuot n)) M := by
    intro q hq
    rw [AddSubgroup.mem_comap]
    rcases (AddMonoidHom.mem_range).mp hq with ⟨w, hw⟩
    rw [AddMonoidHom.mem_range]
    refine ⟨matrixMapQuotientAddHom A w, ?_⟩
    have hcomp : matrixMapQuotientAddHom (matrixCompose A B) w =
        matrixMapQuotientAddHom B (matrixMapQuotientAddHom A w) := by
      change matrixMapQuotientMap (matrixCompose A B) w =
        matrixMapQuotientMap B (matrixMapQuotientMap A w)
      exact (matrixMapQuotientMap_comp A B w).symm
    simpa only [AddMonoidHom.id_apply] using hcomp.symm.trans hw
  have hcomp :
      (matrixMapQuotientAddHom_cokernel_compProjection A B).comp
          (matrixMapQuotientAddHom_cokernel_compMap A B) = 0 := by
    apply AddMonoidHom.ext
    intro q
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective NA q
    change (QuotientAddGroup.map N M (AddMonoidHom.id (LoopQuot n)) hNP)
        ((QuotientAddGroup.map NA N (matrixMapQuotientAddHom B) hNM)
          ((QuotientAddGroup.mk' NA) z)) = 0
    rw [QuotientAddGroup.map_mk' NA N (matrixMapQuotientAddHom B) hNM z]
    change (QuotientAddGroup.map N M (AddMonoidHom.id (LoopQuot n)) hNP)
      ((QuotientAddGroup.mk' N) (matrixMapQuotientAddHom B z)) = 0
    rw [QuotientAddGroup.map_mk' N M (AddMonoidHom.id (LoopQuot n)) hNP]
    change (QuotientAddGroup.mk' M) (matrixMapQuotientAddHom B z) = 0
    change ((matrixMapQuotientAddHom B z : LoopQuot n) :
      LoopQuot n ⧸ M) = ((0 : LoopQuot n) : LoopQuot n ⧸ M)
    rw [QuotientAddGroup.eq_iff_sub_mem]
    simp only [sub_zero]
    exact (AddMonoidHom.mem_range).mpr ⟨z, rfl⟩
  ext q
  constructor
  · intro hq
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective N q
    change (QuotientAddGroup.map N M (AddMonoidHom.id (LoopQuot n)) hNP)
        ((QuotientAddGroup.mk' N) x) = 0 at hq
    rw [QuotientAddGroup.map_mk' N M (AddMonoidHom.id (LoopQuot n)) hNP] at hq
    change (x : LoopQuot n ⧸ M) = 0 at hq
    have hx : x ∈ M := by
      have := (QuotientAddGroup.eq_iff_sub_mem).mp hq
      simpa only [sub_zero] using this
    rcases (AddMonoidHom.mem_range).mp hx with ⟨z, hz⟩
    refine ⟨(QuotientAddGroup.mk' NA) z, ?_⟩
    change (QuotientAddGroup.map NA N (matrixMapQuotientAddHom B) hNM)
        ((QuotientAddGroup.mk' NA) z) = (QuotientAddGroup.mk' N) x
    rw [QuotientAddGroup.map_mk' NA N (matrixMapQuotientAddHom B) hNM z]
    exact congrArg (QuotientAddGroup.mk' N) hz
  · intro hq
    rcases hq with ⟨qA, rfl⟩
    change (matrixMapQuotientAddHom_cokernel_compProjection A B)
        ((matrixMapQuotientAddHom_cokernel_compMap A B) qA) = 0
    have hcomp_q := congrArg
      (fun F : (LoopQuot n ⧸ NA) →+ (LoopQuot n ⧸ M) => F qA) hcomp
    simpa only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply] using hcomp_q

/-- The topological cokernels of a composable pair form a short exact
sequence: the composition embedding is injective when `det B ≠ 0`, its image
is the projection kernel, and the projection is surjective. -/
theorem matrixMapQuotientAddHom_cokernel_comp_shortExact_of_det_ne_zero
    {n : ℕ} (A B : Fin n → Fin n → ℤ) (hB : Matrix.det B ≠ 0) :
    Function.Injective (matrixMapQuotientAddHom_cokernel_compMap A B) ∧
      (matrixMapQuotientAddHom_cokernel_compProjection A B).ker =
        (matrixMapQuotientAddHom_cokernel_compMap A B).range ∧
      Function.Surjective
        (matrixMapQuotientAddHom_cokernel_compProjection A B) :=
  ⟨matrixMapQuotientAddHom_cokernel_compMap_injective_of_det_ne_zero A B hB,
    matrixMapQuotientAddHom_cokernel_compProjection_ker_eq_range A B,
    matrixMapQuotientAddHom_cokernel_compProjection_surjective A B⟩

/-- The first-isomorphism quotient of the topological composition cokernel
sequence is canonically the topological quotient cokernel of `B`. -/
noncomputable def matrixMapQuotientAddHom_cokernel_compProjection_quotientKerEquiv
    {n : ℕ} (A B : Fin n → Fin n → ℤ) :
    (LoopQuot n ⧸
        (matrixMapQuotientAddHom (matrixCompose A B)).range) ⧸
        (matrixMapQuotientAddHom_cokernel_compProjection A B).ker ≃+
      LoopQuot n ⧸ (matrixMapQuotientAddHom B).range :=
  QuotientAddGroup.quotientKerEquivOfSurjective
    (matrixMapQuotientAddHom_cokernel_compProjection A B)
    (matrixMapQuotientAddHom_cokernel_compProjection_surjective A B)

@[simp] theorem matrixMapQuotientAddHom_cokernel_compProjection_quotientKerEquiv_apply_mk
    {n : ℕ} (A B : Fin n → Fin n → ℤ)
    (q : LoopQuot n ⧸
        (matrixMapQuotientAddHom (matrixCompose A B)).range) :
    matrixMapQuotientAddHom_cokernel_compProjection_quotientKerEquiv A B
        (QuotientAddGroup.mk'
          (matrixMapQuotientAddHom_cokernel_compProjection A B).ker q) =
      matrixMapQuotientAddHom_cokernel_compProjection A B q := by
  exact QuotientAddGroup.kerLift_mk
    (matrixMapQuotientAddHom_cokernel_compProjection A B) q

/-- The canonical topological quotient cokernel is an abelian group with the
same Smith-normal-form decomposition as the winding-lattice cokernel. -/
noncomputable def matrixMapQuotientAddHom_cokernel_smithAddEquivOfDetNeZero
    {n : ℕ} (A : Fin n → Fin n → ℤ) (hA : Matrix.det A ≠ 0) :
    (LoopQuot n ⧸ (matrixMapQuotientAddHom A).range) ≃+
      (∀ i : Fin n, ZMod ((Submodule.smithNormalFormCoeffs
        (Pi.basisFun ℤ (Fin n)) (matrixAction_cokernel_full_rank A hA) i).natAbs)) := by
  let H := (matrixMapQuotientAddHom A).range
  have hmap :
      H.map (loopQuotAddEquivIntVector n : LoopQuot n →+ (Fin n → ℤ)) =
        (matrixAction A).range :=
    matrixMapQuotientAddHom_range_map A
  let qAddEquiv :
      (LoopQuot n ⧸ H) ≃+
        ((Fin n → ℤ) ⧸ (matrixAction A).range) := by
    exact QuotientAddGroup.congr H (matrixAction A).range
      (loopQuotAddEquivIntVector n) hmap
  exact qAddEquiv.trans (matrixAction_cokernel_smithEquivOfDetNeZero A hA)

/-- The rectangular finite-torus cokernel inherits the Smith-normal-form
product whenever the matrix image has full target rank. -/
noncomputable def matrixMapQuotientAddHom_cokernel_smithAddEquivOfFullRank
    {n m : ℕ} (A : Fin m → Fin n → ℤ)
    (hA : Module.finrank ℤ ((matrixAction A).range.toIntSubmodule) =
      Module.finrank ℤ (Fin m → ℤ)) :
    (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) ≃+
      (∀ i : Fin m, ZMod ((Submodule.smithNormalFormCoeffs
        (Pi.basisFun ℤ (Fin m)) hA i).natAbs)) := by
  let H := (matrixMapQuotientAddHom A).range
  have hmap :
      H.map (loopQuotAddEquivIntVector m : LoopQuot m →+ (Fin m → ℤ)) =
        (matrixAction A).range :=
    matrixMapQuotientAddHom_range_map A
  let qAddEquiv :
      (LoopQuot m ⧸ H) ≃+
        ((Fin m → ℤ) ⧸ (matrixAction A).range) := by
    exact QuotientAddGroup.congr H (matrixAction A).range
      (loopQuotAddEquivIntVector m) hmap
  exact qAddEquiv.trans (matrixAction_cokernel_smithEquivOfFullRank A hA)

/-- The rectangular finite-torus cokernel has the same arbitrary-rank Smith
normal form as the winding-lattice cokernel.  Zero factors retain the free
part, while nonzero factors describe the finite torsion obstruction. -/
noncomputable def matrixMapQuotientAddHom_cokernel_smithAddEquiv
    {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) ≃+
      (∀ i : Fin m, ZMod (smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i).natAbs) := by
  let H := (matrixMapQuotientAddHom A).range
  have hmap :
      H.map (loopQuotAddEquivIntVector m : LoopQuot m →+ (Fin m → ℤ)) =
        (matrixAction A).range :=
    matrixMapQuotientAddHom_range_map A
  let qAddEquiv :
      (LoopQuot m ⧸ H) ≃+
        ((Fin m → ℤ) ⧸ (matrixAction A).range) := by
    exact QuotientAddGroup.congr H (matrixAction A).range
      (loopQuotAddEquivIntVector m) hmap
  exact qAddEquiv.trans (matrixAction_cokernel_smithEquiv A)

@[simp] theorem matrixMapQuotientAddHom_cokernel_smithAddEquiv_apply_mk
    {n m : ℕ} (A : Fin m → Fin n → ℤ) (x : LoopQuot m) :
    matrixMapQuotientAddHom_cokernel_smithAddEquiv A
        (QuotientAddGroup.mk' (matrixMapQuotientAddHom A).range x) =
      submoduleCokernelSmithEquiv
          (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
            (matrixAction A).range.toIntSubmodule).2
        (Submodule.Quotient.mk (loopQuotAddEquivIntVector m x)) := by
  rfl

/-- The finite-torus cokernel class order is the lcm of the additive orders of
its Smith-decoded cyclic coordinates. -/
theorem matrixMapQuotientAddHom_cokernel_addOrderOf_mk_eq_smithCoordinateLcm
    {n m : ℕ} (A : Fin m → Fin n → ℤ) (x : LoopQuot m) :
    addOrderOf (QuotientAddGroup.mk' (matrixMapQuotientAddHom A).range x) =
      Finset.univ.lcm (fun i : Fin m =>
        addOrderOf ((matrixMapQuotientAddHom_cokernel_smithAddEquiv A)
          (QuotientAddGroup.mk' (matrixMapQuotientAddHom A).range x) i)) := by
  rw [← (matrixMapQuotientAddHom_cokernel_smithAddEquiv A).addOrderOf_eq]
  rw [Pi.addOrderOf]

/-- The exponent of an arbitrary-rank finite-torus cokernel is the lcm of its
Smith-factor moduli, including exponent zero when a free factor remains. -/
theorem matrixMapQuotientAddHom_cokernel_exponent_eq_smithFactorLcm
    {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    AddMonoid.exponent (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) =
      Finset.univ.lcm (fun i : Fin m =>
        (smithNormalFormFactor
          (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
            (matrixAction A).range.toIntSubmodule).2 i).natAbs) := by
  rw [AddMonoid.exponent_eq_of_addEquiv
    (matrixMapQuotientAddHom_cokernel_smithAddEquiv A)]
  rw [AddMonoid.exponent_pi]
  simp only [ZMod.exponent]

/-! The same lcm factorization records the full prime-adic valuation profile
    after transport to the finite-torus quotient cokernel. -/
theorem matrixMapQuotientAddHom_cokernel_exponent_factorization_eq_smithFactor_sup
    {n m : ℕ} (A : Fin m → Fin n → ℤ)
    (h : ∀ i : Fin m, smithNormalFormFactor
      (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
        (matrixAction A).range.toIntSubmodule).2 i ≠ 0)
    (p : ℕ) :
    (AddMonoid.exponent (LoopQuot m ⧸
      (matrixMapQuotientAddHom A).range)).factorization p =
      Finset.univ.sup (fun i : Fin m =>
        (smithNormalFormFactor
          (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
            (matrixAction A).range.toIntSubmodule).2 i).natAbs.factorization p) := by
  rw [matrixMapQuotientAddHom_cokernel_exponent_eq_smithFactorLcm A]
  exact finsetLcm_factorization_eq_sup_of_ne_zero
    (fun i : Fin m =>
      (smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i).natAbs)
    (fun i => Int.natAbs_ne_zero.mpr (h i)) p

/-! The finite-torus class-order formula inherits the same Smith-coordinate
    p-adic profile through the winding-lattice additive equivalence. -/
theorem matrixMapQuotientAddHom_cokernel_addOrderOf_mk_factorization_eq_smithCoordinate_sup
    {n m : ℕ} (A : Fin m → Fin n → ℤ)
    (h : ∀ i : Fin m, smithNormalFormFactor
      (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
        (matrixAction A).range.toIntSubmodule).2 i ≠ 0)
    (x : LoopQuot m) (p : ℕ) :
    (addOrderOf (QuotientAddGroup.mk' (matrixMapQuotientAddHom A).range x)).factorization p =
      Finset.univ.sup (fun i : Fin m =>
        (addOrderOf (Int.quotientSpanEquivZMod
          (smithNormalFormFactor
            (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
              (matrixAction A).range.toIntSubmodule).2 i)
          (Submodule.Quotient.mk
            (((Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
              (matrixAction A).range.toIntSubmodule).2.bM.equivFun
                (loopQuotAddEquivIntVector m x)) i)))).factorization p) := by
  rw [← (matrixMapQuotientAddHom_cokernel_smithAddEquiv A).addOrderOf_eq]
  rw [matrixMapQuotientAddHom_cokernel_smithAddEquiv_apply_mk]
  rw [(submoduleCokernelSmithEquiv
    (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
      (matrixAction A).range.toIntSubmodule).2).addOrderOf_eq]
  exact submoduleCokernel_addOrderOf_mk_factorization_eq_smithCoordinate_sup
    (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
      (matrixAction A).range.toIntSubmodule).2 h
    (loopQuotAddEquivIntVector m x) p

/-- A prime divides a rectangular finite-torus cokernel exponent exactly when
it divides at least one Smith-factor modulus. -/
theorem matrixMapQuotientAddHom_cokernel_exponent_prime_dvd_iff_smithFactor
    {n m : ℕ} (A : Fin m → Fin n → ℤ) (p : ℕ) (hp : Nat.Prime p) :
    p ∣ AddMonoid.exponent
        (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) ↔
      ∃ i : Fin m, p ∣ (smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i).natAbs := by
  rw [matrixMapQuotientAddHom_cokernel_exponent_eq_smithFactorLcm A]
  have hlcm (s : Finset (Fin m)) :
      p ∣ s.lcm (fun i : Fin m =>
        (smithNormalFormFactor
          (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
            (matrixAction A).range.toIntSubmodule).2 i).natAbs) ↔
        ∃ i ∈ s, p ∣ (smithNormalFormFactor
          (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
            (matrixAction A).range.toIntSubmodule).2 i).natAbs := by
    induction s using Finset.induction_on with
    | empty => simp [hp.ne_one]
    | @insert a s ha ih =>
        rw [Finset.lcm_insert]
        change p ∣ Nat.lcm
            (smithNormalFormFactor
              (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
                (matrixAction A).range.toIntSubmodule).2 a).natAbs
            (s.lcm (fun i : Fin m =>
              (smithNormalFormFactor
                (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
                  (matrixAction A).range.toIntSubmodule).2 i).natAbs)) ↔ _
        rw [Nat.Prime.dvd_lcm hp]
        simp only [Finset.mem_insert, exists_eq_or_imp, ih]
  simpa using hlcm (Finset.univ : Finset (Fin m))

/-- The adjugate annihilator gives a determinant bound on the finite-torus
cokernel exponent, valid even for singular square matrices. -/
theorem matrixMapQuotientAddHom_cokernel_exponent_dvd_natAbs_det {n : ℕ}
    (A : Fin n → Fin n → ℤ) :
    AddMonoid.exponent (LoopQuot n ⧸ (matrixMapQuotientAddHom A).range) ∣
      (Matrix.det A).natAbs := by
  apply AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero
  intro q
  refine QuotientAddGroup.induction_on q ?_
  intro x
  apply natAbs_nsmul_eq_zero.mpr
  exact matrixMapQuotientAddHom_cokernel_det_smul_eq_zero A x

/-- Coprime determinant bounds force the exact product exponent in the
square finite-torus cokernel sequence. -/
theorem matrixMapQuotientAddHom_cokernel_comp_exponent_eq_mul_of_det_coprime
    {n : ℕ} (A B : Fin n → Fin n → ℤ) (hB : Matrix.det B ≠ 0)
    (hcop : Nat.Coprime (Matrix.det A).natAbs (Matrix.det B).natAbs) :
    AddMonoid.exponent
        (LoopQuot n ⧸ ((matrixMapQuotientAddHom B).comp
          (matrixMapQuotientAddHom A)).range) =
      AddMonoid.exponent (LoopQuot n ⧸ (matrixMapQuotientAddHom A).range) *
        AddMonoid.exponent (LoopQuot n ⧸ (matrixMapQuotientAddHom B).range) := by
  have hEA : AddMonoid.exponent (LoopQuot n ⧸
      (matrixMapQuotientAddHom A).range) ∣ (Matrix.det A).natAbs :=
    matrixMapQuotientAddHom_cokernel_exponent_dvd_natAbs_det A
  have hEB : AddMonoid.exponent (LoopQuot n ⧸
      (matrixMapQuotientAddHom B).range) ∣ (Matrix.det B).natAbs :=
    matrixMapQuotientAddHom_cokernel_exponent_dvd_natAbs_det B
  have hcopExp : Nat.Coprime
      (AddMonoid.exponent (LoopQuot n ⧸ (matrixMapQuotientAddHom A).range))
      (AddMonoid.exponent (LoopQuot n ⧸ (matrixMapQuotientAddHom B).range)) := by
    exact Nat.Coprime.of_dvd hEA hEB hcop
  exact matrixMapQuotientAddHom_rectangular_cokernel_exponent_eq_mul_of_coprime_of_injective
    A B ((matrixMapQuotientMap_injective_iff_det_ne_zero B).mpr hB) hcopExp

/-- A proposed global finite-torus-cokernel annihilator is a multiple of its
Smith exponent exactly when every Smith-factor modulus divides it. -/
theorem matrixMapQuotientAddHom_cokernel_exponent_dvd_iff_smithFactor_dvd
    {n m : ℕ} (A : Fin m → Fin n → ℤ) (k : ℕ) :
    AddMonoid.exponent (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) ∣ k ↔
      ∀ i : Fin m, (smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i).natAbs ∣ k := by
  rw [matrixMapQuotientAddHom_cokernel_exponent_eq_smithFactorLcm]
  rw [Finset.lcm_dvd_iff]
  simp only [Finset.mem_univ, true_implies]

/-- The finite-torus cokernel has exponent one exactly when every Smith factor
has unit absolute value. -/
theorem matrixMapQuotientAddHom_cokernel_exponent_eq_one_iff_smithFactor_natAbs_eq_one
    {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    AddMonoid.exponent (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) = 1 ↔
      ∀ i : Fin m, (smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i).natAbs = 1 := by
  rw [matrixMapQuotientAddHom_cokernel_exponent_eq_smithFactorLcm]
  constructor
  · intro h i
    have hi : (smithNormalFormFactor
          (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
            (matrixAction A).range.toIntSubmodule).2 i).natAbs ∣
        Finset.univ.lcm (fun j : Fin m =>
          (smithNormalFormFactor
            (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
              (matrixAction A).range.toIntSubmodule).2 j).natAbs) :=
      Finset.dvd_lcm (Finset.mem_univ i)
    rw [h] at hi
    exact Nat.dvd_one.mp hi
  · intro h
    apply Nat.dvd_antisymm
    · apply Finset.lcm_dvd
      intro i hi
      rw [h i]
    · exact Nat.one_dvd _

/-- A rectangular finite-torus quotient action is surjective exactly when all
of its Smith factors have unit absolute value. -/
theorem matrixMapQuotientAddHom_surjective_iff_smithFactor_natAbs_eq_one
    {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    Function.Surjective (matrixMapQuotientAddHom A) ↔
      ∀ i : Fin m, (smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i).natAbs = 1 := by
  rw [← matrixMapQuotientAddHom_cokernel_exponent_eq_one_iff_smithFactor_natAbs_eq_one]
  constructor
  · intro hs
    apply AddMonoid.exp_eq_one_iff.mpr
    apply QuotientAddGroup.subsingleton_iff.mpr
    exact AddMonoidHom.range_eq_top.mpr hs
  · intro he
    have hs : Subsingleton (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) :=
      AddMonoid.exp_eq_one_iff.mp he
    apply AddMonoidHom.range_eq_top.mp
    exact QuotientAddGroup.subsingleton_iff.mp hs

/-- The finite-torus cokernel has exponent zero exactly when a zero Smith
factor survives. -/
theorem matrixMapQuotientAddHom_cokernel_exponent_eq_zero_iff_smithFreeFactor
    {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    AddMonoid.exponent (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) = 0 ↔
      ∃ i : Fin m, smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i = 0 := by
  rw [matrixMapQuotientAddHom_cokernel_exponent_eq_smithFactorLcm]
  rw [Finset.lcm_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, Int.natAbs_eq_zero]

/-- For a finite-torus cokernel, the class order is the lcm of the explicit
Smith modulus/gcd orders of the decoded winding coordinates. -/
theorem matrixMapQuotientAddHom_cokernel_addOrderOf_mk_eq_smithFactorGcdLcm
    {n m : ℕ} (A : Fin m → Fin n → ℤ)
    (h : ∀ i : Fin m, smithNormalFormFactor
      (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
        (matrixAction A).range.toIntSubmodule).2 i ≠ 0)
    (x : LoopQuot m) :
    addOrderOf (QuotientAddGroup.mk' (matrixMapQuotientAddHom A).range x) =
      Finset.univ.lcm (fun i : Fin m =>
        (smithNormalFormFactor
          (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
            (matrixAction A).range.toIntSubmodule).2 i).natAbs /
          Nat.gcd (smithNormalFormFactor
            (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
              (matrixAction A).range.toIntSubmodule).2 i).natAbs
            ((Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
              (matrixAction A).range.toIntSubmodule).2.bM.equivFun
                (loopQuotAddEquivIntVector m x) i).natAbs) := by
  rw [matrixMapQuotientAddHom_cokernel_addOrderOf_mk_eq_smithCoordinateLcm]
  refine Finset.lcm_congr rfl ?_
  intro i _
  have hi :
      addOrderOf (Int.quotientSpanEquivZMod
        (smithNormalFormFactor
          (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
            (matrixAction A).range.toIntSubmodule).2 i)
        (Submodule.Quotient.mk
          ((Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
            (matrixAction A).range.toIntSubmodule).2.bM.equivFun
              (loopQuotAddEquivIntVector m x) i))) =
      (smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i).natAbs /
        Nat.gcd (smithNormalFormFactor
          (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
            (matrixAction A).range.toIntSubmodule).2 i).natAbs
          ((Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
            (matrixAction A).range.toIntSubmodule).2.bM.equivFun
              (loopQuotAddEquivIntVector m x) i).natAbs := by
    apply intQuotientSpan_addOrderOf_eq_natAbs_div_gcd
    exact Int.natAbs_ne_zero.mpr (h i)
  exact hi

/-- A finite-torus cokernel class has infinite additive order exactly when
some free Smith coordinate of its winding vector is nonzero. -/
theorem matrixMapQuotientAddHom_cokernel_addOrderOf_mk_eq_zero_iff_smithFreeCoordinate
    {n m : ℕ} (A : Fin m → Fin n → ℤ) (x : LoopQuot m) :
    addOrderOf (QuotientAddGroup.mk' (matrixMapQuotientAddHom A).range x) = 0 ↔
      ∃ i : Fin m, smithNormalFormFactor
          (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
            (matrixAction A).range.toIntSubmodule).2 i = 0 ∧
        ((Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2.bM.equivFun
            (loopQuotAddEquivIntVector m x)) i ≠ 0 := by
  rw [← (matrixMapQuotientAddHom_cokernel_smithAddEquiv A).addOrderOf_eq]
  rw [matrixMapQuotientAddHom_cokernel_smithAddEquiv_apply_mk]
  rw [(submoduleCokernelSmithEquiv
    (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
      (matrixAction A).range.toIntSubmodule).2).addOrderOf_eq]
  exact submoduleCokernel_addOrderOf_mk_eq_zero_iff_smithFreeCoordinate
    (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
      (matrixAction A).range.toIntSubmodule).2
    (loopQuotAddEquivIntVector m x)

/-- A finite-torus cokernel class has finite additive order exactly when every
free Smith coordinate of its winding vector is zero. -/
theorem matrixMapQuotientAddHom_cokernel_isOfFinAddOrder_iff_smithFreeCoordinate
    {n m : ℕ} (A : Fin m → Fin n → ℤ) (x : LoopQuot m) :
    IsOfFinAddOrder (QuotientAddGroup.mk' (matrixMapQuotientAddHom A).range x) ↔
      ∀ i : Fin m, smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i = 0 →
        ((Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2.bM.equivFun
            (loopQuotAddEquivIntVector m x)) i = 0 := by
  rw [← addOrderOf_pos_iff]
  rw [← (matrixMapQuotientAddHom_cokernel_smithAddEquiv A).addOrderOf_eq]
  rw [matrixMapQuotientAddHom_cokernel_smithAddEquiv_apply_mk]
  rw [(submoduleCokernelSmithEquiv
    (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
      (matrixAction A).range.toIntSubmodule).2).addOrderOf_eq]
  rw [addOrderOf_pos_iff]
  exact submoduleCokernel_isOfFinAddOrder_iff_smithFreeCoordinate
    (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
      (matrixAction A).range.toIntSubmodule).2
    (loopQuotAddEquivIntVector m x)

/-- Refine a finite rectangular finite-torus cokernel into prime-power cyclic
factors whenever all of its arbitrary-rank Smith moduli are nonzero. -/
noncomputable def matrixMapQuotientAddHom_cokernel_smithPrimePowerEquiv
    {n m : ℕ} (A : Fin m → Fin n → ℤ)
    (h : ∀ i : Fin m, smithNormalFormFactor
      (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
        (matrixAction A).range.toIntSubmodule).2 i ≠ 0) :
    (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) ≃+
      (∀ i : Fin m, ∀ p : (smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i).natAbs.primeFactors,
        ZMod (p ^ ((smithNormalFormFactor
          (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
            (matrixAction A).range.toIntSubmodule).2 i).natAbs.factorization p))) := by
  let snf := (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
    (matrixAction A).range.toIntSubmodule).2
  let a : Fin m → ℕ := fun i => (smithNormalFormFactor snf i).natAbs
  have ha : ∀ i, a i ≠ 0 := fun i => Int.natAbs_ne_zero.mpr (h i)
  exact (matrixMapQuotientAddHom_cokernel_smithAddEquiv A).trans
    (zmodPiPrimePowerAddEquiv a ha)

@[simp] theorem matrixMapQuotientAddHom_cokernel_smithPrimePowerEquiv_apply_mk
    {n m : ℕ} (A : Fin m → Fin n → ℤ)
    (h : ∀ i : Fin m, smithNormalFormFactor
      (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
        (matrixAction A).range.toIntSubmodule).2 i ≠ 0)
    (x : LoopQuot m) :
    matrixMapQuotientAddHom_cokernel_smithPrimePowerEquiv A h
        (QuotientAddGroup.mk' (matrixMapQuotientAddHom A).range x) =
      fun i => zmodPrimePowerAddEquiv
        (smithNormalFormFactor
          (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
            (matrixAction A).range.toIntSubmodule).2 i).natAbs
        (Int.natAbs_ne_zero.mpr (h i))
        ((submoduleCokernelSmithEquiv
          (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
            (matrixAction A).range.toIntSubmodule).2
          (Submodule.Quotient.mk
            (loopQuotAddEquivIntVector m x))) i) := by
  rfl

theorem matrixMapQuotientAddHom_cokernel_smithPrimePowerEquiv_card_eq_primePowerProduct
    {n m : ℕ} (A : Fin m → Fin n → ℤ)
    (h : ∀ i : Fin m, smithNormalFormFactor
      (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
        (matrixAction A).range.toIntSubmodule).2 i ≠ 0) :
    Nat.card (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) =
      ∏ i : Fin m, ∏ p : (smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i).natAbs.primeFactors,
        (p : ℕ) ^ ((smithNormalFormFactor
          (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
            (matrixAction A).range.toIntSubmodule).2 i).natAbs.factorization p) := by
  rw [Nat.card_congr
    (matrixMapQuotientAddHom_cokernel_smithPrimePowerEquiv A h).toEquiv]
  simp only [Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [Nat.card_zmod]

theorem matrixMapQuotientAddHom_cokernel_smithPrimePowerEquiv_exponent_eq_smithFactorLcm
    {n m : ℕ} (A : Fin m → Fin n → ℤ)
    (h : ∀ i : Fin m, smithNormalFormFactor
      (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
        (matrixAction A).range.toIntSubmodule).2 i ≠ 0) :
    AddMonoid.exponent (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) =
      Finset.univ.lcm (fun i : Fin m => (smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i).natAbs) := by
  let snf := (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
    (matrixAction A).range.toIntSubmodule).2
  let a : Fin m → ℕ := fun i => (smithNormalFormFactor snf i).natAbs
  have ha : ∀ i, a i ≠ 0 := fun i => Int.natAbs_ne_zero.mpr (h i)
  rw [AddMonoid.exponent_eq_of_addEquiv
    (matrixMapQuotientAddHom_cokernel_smithPrimePowerEquiv A h)]
  change AddMonoid.exponent (∀ i, ∀ p : (a i).primeFactors,
      ZMod (p ^ ((a i).factorization p))) = Finset.univ.lcm a
  exact zmodPiPrimePowerAddEquiv_exponent_eq_lcm a ha

/-- Membership in a rectangular finite-torus matrix image is detected by
coordinatewise Smith divisibility after decoding the loop class to its winding
vector. -/
theorem matrixMapQuotientAddHom_mem_range_iff_smithNormalFormFactor_dvd
    {n m : ℕ} (A : Fin m → Fin n → ℤ) (x : LoopQuot m) :
    x ∈ (matrixMapQuotientAddHom A).range ↔
      ∀ i : Fin m, smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i ∣
        ((Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2.bM.equivFun
            (loopQuotAddEquivIntVector m x)) i := by
  let e := loopQuotAddEquivIntVector m
  let H := (matrixMapQuotientAddHom A).range
  have hmap : H.map (e : LoopQuot m →+ (Fin m → ℤ)) =
      (matrixAction A).range := matrixMapQuotientAddHom_range_map A
  constructor
  · intro hx
    have hex : e x ∈ (matrixAction A).range := by
      rw [← hmap]
      exact AddSubgroup.mem_map_of_mem (e : LoopQuot m →+ (Fin m → ℤ)) hx
    exact (matrixAction_mem_range_iff_smithNormalFormFactor_dvd A (e x)).mp hex
  · intro hx
    have hLat : e x ∈ (matrixAction A).range :=
      (matrixAction_mem_range_iff_smithNormalFormFactor_dvd A (e x)).mpr hx
    have hex : e x ∈ H.map (e : LoopQuot m →+ (Fin m → ℤ)) := by
      rw [hmap]
      exact hLat
    apply (AddSubgroup.mem_map_iff_mem
      (show Function.Injective (e : LoopQuot m →+ (Fin m → ℤ)) from ?_)).mp hex
    intro a b hab
    exact e.injective hab

/-- A multiple of a finite-torus cokernel class vanishes exactly when the
corresponding winding vector satisfies the Smith-coordinate divisibility
equations. -/
theorem matrixMapQuotientAddHom_cokernel_nsmul_mk_eq_zero_iff_smithNormalFormFactor_dvd
    {n m : ℕ} (A : Fin m → Fin n → ℤ) (x : LoopQuot m) (k : ℕ) :
    k • (QuotientAddGroup.mk' (matrixMapQuotientAddHom A).range x) = 0 ↔
      ∀ i : Fin m, smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i ∣
        (k : ℤ) * ((Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2.bM.equivFun
          (loopQuotAddEquivIntVector m x)) i := by
  let e := loopQuotAddEquivIntVector m
  let H := (matrixMapQuotientAddHom A).range
  have hmap : H.map (e : LoopQuot m →+ (Fin m → ℤ)) =
      (matrixAction A).range := matrixMapQuotientAddHom_range_map A
  change k • (x : LoopQuot m ⧸ H) = 0 ↔ _
  rw [← QuotientAddGroup.mk_nsmul H x k, QuotientAddGroup.eq_zero_iff]
  have hmem : k • x ∈ H ↔ e (k • x) ∈ H.map (e : LoopQuot m →+ (Fin m → ℤ)) := by
    exact (AddSubgroup.mem_map_iff_mem
      (show Function.Injective (e : LoopQuot m →+ (Fin m → ℤ)) from e.injective)).symm
  rw [hmem, hmap]
  change e (k • x) ∈ (matrixAction A).range.toIntSubmodule ↔ _
  rw [matrixAction_mem_range_iff_smithNormalFormFactor_dvd A]
  rw [map_nsmul]
  rw [map_nsmul]
  let snf := (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
    (matrixAction A).range.toIntSubmodule).2
  change (∀ i : Fin m, smithNormalFormFactor snf i ∣
      (k • (snf.bM.equivFun (e x))) i) ↔
    ∀ i : Fin m, smithNormalFormFactor snf i ∣
      (k : ℤ) * (snf.bM.equivFun (e x)) i
  simp only [Pi.smul_apply]
  have hNatSmul (y : ℤ) : k • y = (k : ℤ) * y := by
    rw [← Nat.cast_smul_eq_nsmul ℤ k]
    exact smul_eq_mul _ _
  simp_rw [hNatSmul]

/-- A proposed period `k` is divisible by the additive order of a
finite-torus cokernel class exactly when its decoded Smith-coordinate
annihilation equations hold. -/
theorem matrixMapQuotientAddHom_cokernel_addOrderOf_dvd_iff_smithNormalFormFactor_dvd
    {n m : ℕ} (A : Fin m → Fin n → ℤ) (x : LoopQuot m) (k : ℕ) :
    addOrderOf (QuotientAddGroup.mk' (matrixMapQuotientAddHom A).range x) ∣ k ↔
      ∀ i : Fin m, smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i ∣
        (k : ℤ) * ((Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2.bM.equivFun
          (loopQuotAddEquivIntVector m x)) i := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero]
  exact matrixMapQuotientAddHom_cokernel_nsmul_mk_eq_zero_iff_smithNormalFormFactor_dvd A x k

/-- The topological rectangular cokernel has the same exact arbitrary-rank
Smith-factor cardinality formula as the lattice quotient, including infinite
quotients through the `ZMod 0` factors. -/
theorem matrixMapQuotientAddHom_cokernel_card_eq_smithNormalFormFactorProduct
    {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    Nat.card (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) =
      ∏ i : Fin m, (smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i).natAbs := by
  rw [Nat.card_congr
    (matrixMapQuotientAddHom_cokernel_smithAddEquiv A).toEquiv]
  simp [Nat.card_pi, Nat.card_zmod]

/-- The finite-torus cokernel is finite exactly when the corresponding lattice
cokernel has full target rank. -/
theorem matrixMapQuotientAddHom_cokernel_finite_iff_full_rank
    {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    Finite (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) ↔
      Module.finrank ℤ ((matrixAction A).range.toIntSubmodule) =
        Module.finrank ℤ (Fin m → ℤ) :=
  (matrixMapQuotientAddHom_cokernel_finite_iff_matrixAction_cokernel A).trans
    (matrixAction_cokernel_finite_iff_full_rank A)

/-- The arbitrary-rank topological Smith presentation detects finiteness
exactly: there is no finite quotient precisely when a complementary `ZMod 0`
factor remains. -/
theorem matrixMapQuotientAddHom_cokernel_finite_iff_smithNormalFormFactor_ne_zero
    {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    Finite (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) ↔
      ∀ i : Fin m, smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i ≠ 0 := by
  refine (Equiv.finite_iff
      (matrixMapQuotientAddHom_cokernel_smithAddEquiv A).toEquiv).trans ?_
  simpa only [Int.natAbs_ne_zero] using
    (finite_zmod_pi_iff (fun i =>
      (smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i).natAbs))

/-- The canonical finite-torus cokernel is full-rank exactly when all of its
Smith coordinates are torsion coordinates (nonzero moduli). -/
theorem matrixMapQuotientAddHom_cokernel_full_rank_iff_smithNormalFormFactor_ne_zero
    {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    Module.finrank ℤ ((matrixAction A).range.toIntSubmodule) =
        Module.finrank ℤ (Fin m → ℤ) ↔
      ∀ i : Fin m, smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i ≠ 0 := by
  exact (matrixMapQuotientAddHom_cokernel_finite_iff_full_rank A).symm.trans
    (matrixMapQuotientAddHom_cokernel_finite_iff_smithNormalFormFactor_ne_zero A)

/-- The finite-torus cokernel has exponent zero exactly when the winding-lattice
image is not full rank. -/
theorem matrixMapQuotientAddHom_cokernel_exponent_eq_zero_iff_not_full_rank
    {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    AddMonoid.exponent (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) = 0 ↔
      Module.finrank ℤ ((matrixAction A).range.toIntSubmodule) ≠
        Module.finrank ℤ (Fin m → ℤ) := by
  rw [matrixMapQuotientAddHom_cokernel_exponent_eq_zero_iff_smithFreeFactor]
  constructor
  · rintro ⟨i, hi⟩ hfull
    exact ((matrixMapQuotientAddHom_cokernel_full_rank_iff_smithNormalFormFactor_ne_zero A).mp
      hfull i) hi
  · intro hnot
    by_contra hno
    apply hnot
    exact (matrixMapQuotientAddHom_cokernel_full_rank_iff_smithNormalFormFactor_ne_zero A).mpr
      (fun i hi => hno ⟨i, hi⟩)

/-- The finite-torus cokernel is finite exactly when its arbitrary-rank Smith
exponent is nonzero. -/
theorem matrixMapQuotientAddHom_cokernel_finite_iff_exponent_ne_zero
    {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    Finite (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) ↔
      AddMonoid.exponent (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) ≠ 0 := by
  rw [Equiv.finite_iff
    (matrixMapQuotientAddHom_cokernel_smithAddEquiv A).toEquiv]
  rw [AddMonoid.exponent_eq_of_addEquiv
    (matrixMapQuotientAddHom_cokernel_smithAddEquiv A)]
  rw [AddMonoid.exponent_pi]
  simp only [ZMod.exponent]
  rw [Finset.lcm_ne_zero_iff]
  simpa only [Finset.mem_univ, true_implies] using
    (finite_zmod_pi_iff (fun j : Fin m =>
      (smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 j).natAbs))

/-- The finite-torus cokernel has the same exact Smith-factor cardinality as
the lattice cokernel whenever the matrix has full target rank. -/
theorem matrixMapQuotientAddHom_cokernel_card_eq_smithNormalFormProduct
    {n m : ℕ} (A : Fin m → Fin n → ℤ)
    (hA : Module.finrank ℤ ((matrixAction A).range.toIntSubmodule) =
      Module.finrank ℤ (Fin m → ℤ)) :
    Nat.card (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) =
      ∏ i : Fin m, (Submodule.smithNormalFormCoeffs
        (Pi.basisFun ℤ (Fin m)) hA i).natAbs := by
  rw [Nat.card_congr
    (matrixMapQuotientAddHom_cokernel_smithAddEquivOfFullRank A hA).toEquiv]
  simp [Nat.card_pi, Nat.card_zmod]

/-- The topological square cokernel carries the same determinant-index
identity: its Smith-modulus product is exactly `Int.natAbs (Matrix.det A)`. -/
theorem matrixMapQuotientAddHom_smithNormalFormProduct_eq_natAbs_det {n : ℕ}
    (A : Fin n → Fin n → ℤ) (hA : Matrix.det A ≠ 0) :
    ∏ i : Fin n, (Submodule.smithNormalFormCoeffs
      (Pi.basisFun ℤ (Fin n)) (matrixAction_cokernel_full_rank A hA) i).natAbs =
      Int.natAbs (Matrix.det A) := by
  calc
    _ = Nat.card (LoopQuot n ⧸ (matrixMapQuotientAddHom A).range) :=
      (matrixMapQuotientAddHom_cokernel_card_eq_smithNormalFormProduct A
        (matrixAction_cokernel_full_rank A hA)).symm
    _ = _ := matrixMapQuotientAddHom_cokernel_card_eq_natAbs_det A hA

/-- The finite-torus quotient cokernel is finite whenever the matrix
determinant is nonzero. -/
theorem matrixMapQuotientAddHom_cokernel_finite {n : ℕ}
    (A : Fin n → Fin n → ℤ) (hA : Matrix.det A ≠ 0) :
    Finite (LoopQuot n ⧸ (matrixMapQuotientAddHom A).range) := by
  apply Nat.finite_of_card_ne_zero
  rw [matrixMapQuotientAddHom_cokernel_card_eq_natAbs_det A hA]
  exact Int.natAbs_ne_zero.mpr hA

/-! The determinant count has a structural refinement: the topological
quotient obstruction itself, not only its cardinality, inherits the Smith
normal-form cyclic factors of the winding lattice. -/

/-- The canonical finite-torus quotient cokernel is explicitly equivalent to
the product of cyclic `ZMod` factors supplied by Smith normal form. -/
noncomputable def matrixMapQuotientAddHom_cokernel_smithEquivOfDetNeZero
    {n : ℕ} (A : Fin n → Fin n → ℤ) (hA : Matrix.det A ≠ 0) :
    (LoopQuot n ⧸ (matrixMapQuotientAddHom A).range) ≃
      (∀ i : Fin n, ZMod ((Submodule.smithNormalFormCoeffs
        (Pi.basisFun ℤ (Fin n)) (matrixAction_cokernel_full_rank A hA) i).natAbs)) := by
  let e := loopQuotAddEquivIntVector n
  let H := (matrixMapQuotientAddHom A).range
  let N : Submodule ℤ (Fin n → ℤ) :=
    (H.map (e : LoopQuot n →+ (Fin n → ℤ))).toIntSubmodule
  have hadd_comm : ∀ x y : LoopQuot n, x + y = y + x := by
    intro x y
    rw [← quotientTrans_eq_add, ← quotientTrans_eq_add]
    exact quotientTrans_comm x y
  have hmap :
      H.map (e : LoopQuot n →+ (Fin n → ℤ)) = (matrixAction A).range := by
    exact matrixMapQuotientAddHom_range_map A
  let qEquiv :
      Quotient (QuotientAddGroup.leftRel H) ≃
        Quotient (Submodule.quotientRel N) :=
    Quotient.congr e.toEquiv (by
      intro x y
      simp only [QuotientAddGroup.leftRel_apply, Submodule.quotientRel_def]
      change -x + y ∈ H ↔ e x - e y ∈ N
      constructor
      · intro hxy
        change e x - e y ∈ H.map (e : LoopQuot n →+ (Fin n → ℤ))
        have hsub : x - y ∈ H := by
          have hEq : x - y = -(-x + y) := by
            simpa [sub_eq_add_neg, neg_add, neg_neg] using hadd_comm x (-y)
          rw [hEq]
          exact H.neg_mem hxy
        have hmem : e (x - y) ∈
            H.map (e : LoopQuot n →+ (Fin n → ℤ)) :=
          ⟨x - y, hsub, rfl⟩
        simpa [map_sub] using hmem
      · intro hxy
        change e x - e y ∈ H.map (e : LoopQuot n →+ (Fin n → ℤ)) at hxy
        rcases (AddSubgroup.mem_map).mp hxy with ⟨q, hq, hEq⟩
        have hsub : x - y = q := by
          apply e.injective
          simpa [map_sub] using hEq.symm
        have hsub' : x - y ∈ H := hsub ▸ hq
        have hEq : -x + y = -(x - y) := by
          simpa [sub_eq_add_neg, neg_add, neg_neg] using (hadd_comm (-x) y)
        rw [hEq]
        exact H.neg_mem hsub')
  exact qEquiv.trans (by
    have hN : N = (matrixAction A).range.toIntSubmodule := by
      dsimp [N]
      rw [hmap]
    rw [hN]
    exact (matrixAction_cokernel_smithEquivOfDetNeZero A hA).toEquiv)

/-- Membership in the matrix quotient homomorphism's kernel is exactly the
kernel condition for its winding-lattice action. -/
theorem matrixMapQuotientAddHom_mem_ker_iff {n m : ℕ}
    (A : Fin m → Fin n → ℤ) (q : LoopQuot n) :
    q ∈ (matrixMapQuotientAddHom A).ker ↔
      matrixAction A (encode q) = 0 := by
  change matrixMapQuotientMap A q = (0 : LoopQuot m) ↔ _
  exact matrixMapQuotientMap_eq_zero_iff A q

theorem matrixMapQuotientAddHom_comp {n m k : ℕ}
    (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ) :
    matrixMapQuotientAddHom (matrixCompose A B) =
      (matrixMapQuotientAddHom B).comp (matrixMapQuotientAddHom A) := by
  ext q
  exact (matrixMapQuotientMap_comp A B q).symm

/-! The quotient winding equivalence has a composition-compatible form whose
target is written using the explicit homomorphism composite.  This makes the
naturality statement below independent of proof-irrelevant subgroup casts. -/

/-- The winding equivalence for a rectangular composite written as an
explicit additive-homomorphism composition. -/
noncomputable def matrixMapQuotientAddHom_cokernel_windingEquiv_comp
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ) :
    (LoopQuot k ⧸
        ((matrixMapQuotientAddHom B).comp
          (matrixMapQuotientAddHom A)).range) ≃+
      ((Fin k → ℤ) ⧸
        ((matrixAction B).comp (matrixAction A)).range) := by
  have hmap :
      ((matrixMapQuotientAddHom B).comp
          (matrixMapQuotientAddHom A)).range.map
          (loopQuotAddEquivIntVector k : LoopQuot k →+ (Fin k → ℤ)) =
        ((matrixAction B).comp (matrixAction A)).range := by
    rw [← matrixMapQuotientAddHom_comp A B,
      ← matrixAction_comp_hom A B]
    exact matrixMapQuotientAddHom_range_map (matrixCompose A B)
  exact QuotientAddGroup.congr _ _ (loopQuotAddEquivIntVector k) hmap

@[simp] theorem matrixMapQuotientAddHom_cokernel_windingEquiv_comp_apply_mk
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (q : LoopQuot k) :
    matrixMapQuotientAddHom_cokernel_windingEquiv_comp A B
        (QuotientAddGroup.mk'
          ((matrixMapQuotientAddHom B).comp
            (matrixMapQuotientAddHom A)).range q) =
      QuotientAddGroup.mk'
        ((matrixAction B).comp (matrixAction A)).range
        (loopQuotAddEquivIntVector k q) := by
  rfl

/-- The explicit composite finite-torus and lattice cokernels have the same
cardinality in all composable dimensions. -/
theorem matrixMapQuotientAddHom_cokernel_comp_card_eq_matrixAction_cokernel_comp
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ) :
    Nat.card (LoopQuot k ⧸
        ((matrixMapQuotientAddHom B).comp
          (matrixMapQuotientAddHom A)).range) =
      Nat.card ((Fin k → ℤ) ⧸
        ((matrixAction B).comp (matrixAction A)).range) := by
  exact Nat.card_congr
    (matrixMapQuotientAddHom_cokernel_windingEquiv_comp A B).toEquiv

/-- Finiteness of the explicit composite finite-torus cokernel is equivalent
to finiteness of its lattice counterpart. -/
theorem matrixMapQuotientAddHom_cokernel_comp_finite_iff_matrixAction_cokernel_comp
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ) :
    Finite (LoopQuot k ⧸
        ((matrixMapQuotientAddHom B).comp
          (matrixMapQuotientAddHom A)).range) ↔
      Finite ((Fin k → ℤ) ⧸
        ((matrixAction B).comp (matrixAction A)).range) := by
  exact Equiv.finite_iff
    (matrixMapQuotientAddHom_cokernel_windingEquiv_comp A B).toEquiv

/-! The quotient-level matrix map is natural with respect to the winding
equivalences: applying the topological cokernel embedding and then decoding
windings agrees with first decoding and applying the lattice embedding. -/

/-- Naturality of the rectangular cokernel embedding under the winding
equivalence. -/
theorem matrixMapQuotientAddHom_cokernel_windingEquiv_compMap_naturality
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ) :
    (matrixMapQuotientAddHom_cokernel_windingEquiv_comp A B).toAddMonoidHom.comp
        (addCokernelCompMap (matrixMapQuotientAddHom A)
          (matrixMapQuotientAddHom B)) =
      (addCokernelCompMap (matrixAction A) (matrixAction B)).comp
        (matrixMapQuotientAddHom_cokernel_windingEquiv A).toAddMonoidHom := by
  apply AddMonoidHom.ext
  intro q
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective
    (matrixMapQuotientAddHom A).range q
  simp only [AddMonoidHom.comp_apply]
  change
    matrixMapQuotientAddHom_cokernel_windingEquiv_comp A B
        (addCokernelCompMap (matrixMapQuotientAddHom A)
          (matrixMapQuotientAddHom B)
          (QuotientAddGroup.mk' (matrixMapQuotientAddHom A).range x)) =
      addCokernelCompMap (matrixAction A) (matrixAction B)
        (matrixMapQuotientAddHom_cokernel_windingEquiv A
          (QuotientAddGroup.mk' (matrixMapQuotientAddHom A).range x))
  rw [show addCokernelCompMap (matrixMapQuotientAddHom A)
          (matrixMapQuotientAddHom B)
          (QuotientAddGroup.mk' (matrixMapQuotientAddHom A).range x) =
        QuotientAddGroup.mk'
          ((matrixMapQuotientAddHom B).comp
            (matrixMapQuotientAddHom A)).range
          (matrixMapQuotientAddHom B x) by
    rfl]
  rw [show matrixMapQuotientAddHom_cokernel_windingEquiv A
          (QuotientAddGroup.mk' (matrixMapQuotientAddHom A).range x) =
        QuotientAddGroup.mk' (matrixAction A).range
          (loopQuotAddEquivIntVector m x) by rfl]
  rw [show matrixMapQuotientAddHom_cokernel_windingEquiv_comp A B
        (QuotientAddGroup.mk'
          ((matrixMapQuotientAddHom B).comp
            (matrixMapQuotientAddHom A)).range
          (matrixMapQuotientAddHom B x)) =
      QuotientAddGroup.mk'
        ((matrixAction B).comp (matrixAction A)).range
        (loopQuotAddEquivIntVector k
          (matrixMapQuotientAddHom B x)) by rfl]
  simp only [addCokernelCompMap, QuotientAddGroup.map_mk']
  apply congrArg
    (QuotientAddGroup.mk' ((matrixAction B).comp (matrixAction A)).range)
  change encode (matrixMapQuotientMap B x) =
    matrixAction B (encode x)
  exact encode_matrixMapQuotientMap B x

/-- Naturality of the rectangular cokernel projection under the winding
equivalence. -/
theorem matrixMapQuotientAddHom_cokernel_windingEquiv_compProjection_naturality
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ) :
    (matrixMapQuotientAddHom_cokernel_windingEquiv B).toAddMonoidHom.comp
        (addCokernelCompProjection (matrixMapQuotientAddHom A)
          (matrixMapQuotientAddHom B)) =
      (addCokernelCompProjection (matrixAction A) (matrixAction B)).comp
        (matrixMapQuotientAddHom_cokernel_windingEquiv_comp A B).toAddMonoidHom := by
  apply AddMonoidHom.ext
  intro q
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective
    ((matrixMapQuotientAddHom B).comp
      (matrixMapQuotientAddHom A)).range q
  simp only [AddMonoidHom.comp_apply]
  change
    matrixMapQuotientAddHom_cokernel_windingEquiv B
        (addCokernelCompProjection (matrixMapQuotientAddHom A)
          (matrixMapQuotientAddHom B)
          (QuotientAddGroup.mk'
            ((matrixMapQuotientAddHom B).comp
              (matrixMapQuotientAddHom A)).range x)) =
      addCokernelCompProjection (matrixAction A) (matrixAction B)
        (matrixMapQuotientAddHom_cokernel_windingEquiv_comp A B
          (QuotientAddGroup.mk'
            ((matrixMapQuotientAddHom B).comp
              (matrixMapQuotientAddHom A)).range x))
  rw [show addCokernelCompProjection (matrixMapQuotientAddHom A)
          (matrixMapQuotientAddHom B)
          (QuotientAddGroup.mk'
            ((matrixMapQuotientAddHom B).comp
              (matrixMapQuotientAddHom A)).range x) =
        QuotientAddGroup.mk' (matrixMapQuotientAddHom B).range x by
    rfl]
  rw [show matrixMapQuotientAddHom_cokernel_windingEquiv B
          (QuotientAddGroup.mk' (matrixMapQuotientAddHom B).range x) =
        QuotientAddGroup.mk' (matrixAction B).range
          (loopQuotAddEquivIntVector k x) by rfl]
  rw [show matrixMapQuotientAddHom_cokernel_windingEquiv_comp A B
          (QuotientAddGroup.mk'
            ((matrixMapQuotientAddHom B).comp
              (matrixMapQuotientAddHom A)).range x) =
        QuotientAddGroup.mk'
          ((matrixAction B).comp (matrixAction A)).range
          (loopQuotAddEquivIntVector k x) by rfl]
  simp only [addCokernelCompProjection, QuotientAddGroup.map_mk']
  rfl

/-! The two naturality laws and the two exactness packages can be consumed as
one diagram-level certificate.  This avoids making downstream users recover
the common maps from the existential rectangular statements separately. -/

/-- The rectangular topological and lattice cokernel sequences are short exact
and form a commuting winding diagram whenever the second lattice action is
injective. -/
theorem matrixMapQuotientAddHom_rectangular_cokernel_winding_shortExact
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixAction B)) :
    Function.Injective
          (addCokernelCompMap (matrixMapQuotientAddHom A)
            (matrixMapQuotientAddHom B)) ∧
      (addCokernelCompProjection (matrixMapQuotientAddHom A)
          (matrixMapQuotientAddHom B)).ker =
        (addCokernelCompMap (matrixMapQuotientAddHom A)
          (matrixMapQuotientAddHom B)).range ∧
      Function.Surjective
        (addCokernelCompProjection (matrixMapQuotientAddHom A)
          (matrixMapQuotientAddHom B)) ∧
      Function.Injective
          (addCokernelCompMap (matrixAction A) (matrixAction B)) ∧
      (addCokernelCompProjection (matrixAction A) (matrixAction B)).ker =
        (addCokernelCompMap (matrixAction A) (matrixAction B)).range ∧
      Function.Surjective
        (addCokernelCompProjection (matrixAction A) (matrixAction B)) ∧
      (matrixMapQuotientAddHom_cokernel_windingEquiv_comp A B).toAddMonoidHom.comp
          (addCokernelCompMap (matrixMapQuotientAddHom A)
            (matrixMapQuotientAddHom B)) =
        (addCokernelCompMap (matrixAction A) (matrixAction B)).comp
          (matrixMapQuotientAddHom_cokernel_windingEquiv A).toAddMonoidHom ∧
      (matrixMapQuotientAddHom_cokernel_windingEquiv B).toAddMonoidHom.comp
          (addCokernelCompProjection (matrixMapQuotientAddHom A)
            (matrixMapQuotientAddHom B)) =
        (addCokernelCompProjection (matrixAction A) (matrixAction B)).comp
          (matrixMapQuotientAddHom_cokernel_windingEquiv_comp A B).toAddMonoidHom := by
  have hB' : Function.Injective (matrixMapQuotientAddHom B) := by
    change Function.Injective (matrixMapQuotientMap B)
    exact (matrixMapQuotientMap_injective_iff B).mpr hB
  have hTop := addCokernelComp_shortExact_of_injective
    (matrixMapQuotientAddHom A) (matrixMapQuotientAddHom B) hB'
  have hLat := addCokernelComp_shortExact_of_injective
    (matrixAction A) (matrixAction B) hB
  exact ⟨hTop.1, hTop.2.1, hTop.2.2,
    hLat.1, hLat.2.1, hLat.2.2,
    matrixMapQuotientAddHom_cokernel_windingEquiv_compMap_naturality A B,
    matrixMapQuotientAddHom_cokernel_windingEquiv_compProjection_naturality A B⟩

/-! The square-matrix cokernel maps exposed earlier use the canonical
`matrixCompose` target ranges.  The same two naturality laws are recorded
directly for those named maps, so users can invoke the checked diagram without
first rewriting to explicit homomorphism compositions. -/

/-- Naturality of the canonical square cokernel embedding under winding. -/
theorem matrixMapQuotientAddHom_cokernel_windingEquiv_compMap_matrixCompose_naturality
    {n : ℕ} (A B : Fin n → Fin n → ℤ) :
    (matrixMapQuotientAddHom_cokernel_windingEquiv (matrixCompose A B)).toAddMonoidHom.comp
        (matrixMapQuotientAddHom_cokernel_compMap A B) =
      (matrixAction_cokernel_compMap A B).comp
        (matrixMapQuotientAddHom_cokernel_windingEquiv A).toAddMonoidHom := by
  apply AddMonoidHom.ext
  intro q
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective
    (matrixMapQuotientAddHom A).range q
  simp only [AddMonoidHom.comp_apply]
  change
    matrixMapQuotientAddHom_cokernel_windingEquiv (matrixCompose A B)
        (matrixMapQuotientAddHom_cokernel_compMap A B
          (QuotientAddGroup.mk' (matrixMapQuotientAddHom A).range x)) =
      matrixAction_cokernel_compMap A B
        (matrixMapQuotientAddHom_cokernel_windingEquiv A
          (QuotientAddGroup.mk' (matrixMapQuotientAddHom A).range x))
  rw [show matrixMapQuotientAddHom_cokernel_compMap A B
          (QuotientAddGroup.mk' (matrixMapQuotientAddHom A).range x) =
        QuotientAddGroup.mk'
          (matrixMapQuotientAddHom (matrixCompose A B)).range
          (matrixMapQuotientAddHom B x) by
    rfl]
  rw [show matrixMapQuotientAddHom_cokernel_windingEquiv A
          (QuotientAddGroup.mk' (matrixMapQuotientAddHom A).range x) =
        QuotientAddGroup.mk' (matrixAction A).range
          (loopQuotAddEquivIntVector n x) by rfl]
  rw [show matrixMapQuotientAddHom_cokernel_windingEquiv (matrixCompose A B)
          (QuotientAddGroup.mk'
            (matrixMapQuotientAddHom (matrixCompose A B)).range
            (matrixMapQuotientAddHom B x)) =
        QuotientAddGroup.mk' (matrixAction (matrixCompose A B)).range
          (loopQuotAddEquivIntVector n (matrixMapQuotientAddHom B x)) by
    rfl]
  simp only [matrixAction_cokernel_compMap, QuotientAddGroup.map_mk']
  apply congrArg
    (QuotientAddGroup.mk' (matrixAction (matrixCompose A B)).range)
  change encode (matrixMapQuotientMap B x) =
    matrixAction B (encode x)
  exact encode_matrixMapQuotientMap B x

/-- Naturality of the canonical square cokernel projection under winding. -/
theorem matrixMapQuotientAddHom_cokernel_windingEquiv_compProjection_matrixCompose_naturality
    {n : ℕ} (A B : Fin n → Fin n → ℤ) :
    (matrixMapQuotientAddHom_cokernel_windingEquiv B).toAddMonoidHom.comp
        (matrixMapQuotientAddHom_cokernel_compProjection A B) =
      (matrixAction_cokernel_compProjection A B).comp
        (matrixMapQuotientAddHom_cokernel_windingEquiv (matrixCompose A B)).toAddMonoidHom := by
  apply AddMonoidHom.ext
  intro q
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective
    (matrixMapQuotientAddHom (matrixCompose A B)).range q
  simp only [AddMonoidHom.comp_apply]
  change
    matrixMapQuotientAddHom_cokernel_windingEquiv B
        (matrixMapQuotientAddHom_cokernel_compProjection A B
          (QuotientAddGroup.mk'
            (matrixMapQuotientAddHom (matrixCompose A B)).range x)) =
      matrixAction_cokernel_compProjection A B
        (matrixMapQuotientAddHom_cokernel_windingEquiv (matrixCompose A B)
          (QuotientAddGroup.mk'
            (matrixMapQuotientAddHom (matrixCompose A B)).range x))
  rw [show matrixMapQuotientAddHom_cokernel_compProjection A B
          (QuotientAddGroup.mk'
            (matrixMapQuotientAddHom (matrixCompose A B)).range x) =
        QuotientAddGroup.mk' (matrixMapQuotientAddHom B).range x by
    rfl]
  rw [show matrixMapQuotientAddHom_cokernel_windingEquiv B
          (QuotientAddGroup.mk' (matrixMapQuotientAddHom B).range x) =
        QuotientAddGroup.mk' (matrixAction B).range
          (loopQuotAddEquivIntVector n x) by rfl]
  rw [show matrixMapQuotientAddHom_cokernel_windingEquiv (matrixCompose A B)
          (QuotientAddGroup.mk'
            (matrixMapQuotientAddHom (matrixCompose A B)).range x) =
        QuotientAddGroup.mk' (matrixAction (matrixCompose A B)).range
          (loopQuotAddEquivIntVector n x) by rfl]
  simp only [matrixAction_cokernel_compProjection, QuotientAddGroup.map_mk']
  rfl

/-- The image of a rectangular finite-torus composite is independent of
whether it is written as an explicit homomorphism composition or through the
row-by-column `matrixCompose` operation. -/
theorem matrixMapQuotientAddHom_comp_range_eq_matrixCompose_range
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ) :
    ((matrixMapQuotientAddHom B).comp
      (matrixMapQuotientAddHom A)).range =
      (matrixMapQuotientAddHom (matrixCompose A B)).range := by
  rw [← matrixMapQuotientAddHom_comp A B]

/-- The coprime determinant exponent product in canonical finite-torus
matrix-compose notation. -/
theorem matrixMapQuotientAddHom_cokernel_matrixCompose_exponent_eq_mul_of_det_coprime
    {n : ℕ} (A B : Fin n → Fin n → ℤ) (hB : Matrix.det B ≠ 0)
    (hcop : Nat.Coprime (Matrix.det A).natAbs (Matrix.det B).natAbs) :
    AddMonoid.exponent
        (LoopQuot n ⧸
          (matrixMapQuotientAddHom (matrixCompose A B)).range) =
      AddMonoid.exponent (LoopQuot n ⧸ (matrixMapQuotientAddHom A).range) *
        AddMonoid.exponent (LoopQuot n ⧸ (matrixMapQuotientAddHom B).range) := by
  rw [← matrixMapQuotientAddHom_comp_range_eq_matrixCompose_range A B]
  exact matrixMapQuotientAddHom_cokernel_comp_exponent_eq_mul_of_det_coprime
    A B hB hcop

/-- A nonzero determinant for the second square matrix discharges the
injectivity hypothesis in the finite-torus prime-support law. -/
theorem matrixMapQuotientAddHom_cokernel_comp_exponent_prime_dvd_iff_of_det_ne_zero
    {n : ℕ} (A B : Fin n → Fin n → ℤ) (hB : Matrix.det B ≠ 0)
    (p : ℕ) (hp : Nat.Prime p) :
    p ∣ AddMonoid.exponent
        (LoopQuot n ⧸ ((matrixMapQuotientAddHom B).comp
          (matrixMapQuotientAddHom A)).range) ↔
      p ∣ AddMonoid.exponent
          (LoopQuot n ⧸ (matrixMapQuotientAddHom A).range) ∨
        p ∣ AddMonoid.exponent
          (LoopQuot n ⧸ (matrixMapQuotientAddHom B).range) := by
  exact matrixMapQuotientAddHom_rectangular_cokernel_exponent_prime_dvd_iff_of_injective
    A B ((matrixMapQuotientMap_injective_iff_det_ne_zero B).mpr hB) p hp

/-- The determinant-based prime-support law in canonical finite-torus
matrix-compose notation. -/
theorem matrixMapQuotientAddHom_cokernel_matrixCompose_exponent_prime_dvd_iff_of_det_ne_zero
    {n : ℕ} (A B : Fin n → Fin n → ℤ) (hB : Matrix.det B ≠ 0)
    (p : ℕ) (hp : Nat.Prime p) :
    p ∣ AddMonoid.exponent
        (LoopQuot n ⧸ (matrixMapQuotientAddHom (matrixCompose A B)).range) ↔
      p ∣ AddMonoid.exponent
          (LoopQuot n ⧸ (matrixMapQuotientAddHom A).range) ∨
        p ∣ AddMonoid.exponent
          (LoopQuot n ⧸ (matrixMapQuotientAddHom B).range) := by
  rw [← matrixMapQuotientAddHom_comp_range_eq_matrixCompose_range A B]
  exact matrixMapQuotientAddHom_cokernel_comp_exponent_prime_dvd_iff_of_det_ne_zero
    A B hB p hp

/-- The finite-torus prime-support law in canonical matrix-compose notation. -/
theorem matrixMapQuotientAddHom_rectangular_cokernel_exponent_prime_dvd_iff_of_matrixCompose_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixMapQuotientAddHom B)) (p : ℕ)
    (hp : Nat.Prime p) :
    p ∣ AddMonoid.exponent
        (LoopQuot k ⧸ (matrixMapQuotientAddHom (matrixCompose A B)).range) ↔
      p ∣ AddMonoid.exponent
          (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) ∨
        p ∣ AddMonoid.exponent
          (LoopQuot k ⧸ (matrixMapQuotientAddHom B).range) := by
  rw [← matrixMapQuotientAddHom_comp_range_eq_matrixCompose_range A B]
  exact matrixMapQuotientAddHom_rectangular_cokernel_exponent_prime_dvd_iff_of_injective
    A B hB p hp

/-- The finite-torus prime-support law in matrix-compose notation also follows
from injectivity of the underlying lattice action. -/
theorem matrixMapQuotientAddHom_rectangular_cokernel_exponent_prime_dvd_iff_of_matrixCompose_matrixAction_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixAction B)) (p : ℕ) (hp : Nat.Prime p) :
    p ∣ AddMonoid.exponent
        (LoopQuot k ⧸ (matrixMapQuotientAddHom (matrixCompose A B)).range) ↔
      p ∣ AddMonoid.exponent
          (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) ∨
        p ∣ AddMonoid.exponent
          (LoopQuot k ⧸ (matrixMapQuotientAddHom B).range) := by
  rw [← matrixMapQuotientAddHom_comp_range_eq_matrixCompose_range A B]
  exact
    matrixMapQuotientAddHom_rectangular_cokernel_exponent_prime_dvd_iff_of_matrixAction_injective
    A B hB p hp

/-- The rectangular finite-torus exponent bound in canonical matrix-compose
notation. -/
theorem matrixMapQuotientAddHom_rectangular_cokernel_exponent_dvd_mul_matrixCompose
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ) :
    AddMonoid.exponent
        (LoopQuot k ⧸ (matrixMapQuotientAddHom (matrixCompose A B)).range) ∣
      AddMonoid.exponent (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) *
        AddMonoid.exponent (LoopQuot k ⧸ (matrixMapQuotientAddHom B).range) := by
  rw [← matrixMapQuotientAddHom_comp_range_eq_matrixCompose_range A B]
  exact matrixMapQuotientAddHom_rectangular_cokernel_exponent_dvd_mul A B

/-- The finite-torus lcm lower bound in canonical matrix-compose notation. -/
theorem matrixMapQuotientAddHom_rectangular_cokernel_exponent_lcm_dvd_of_matrixCompose_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixMapQuotientAddHom B)) :
    Nat.lcm
        (AddMonoid.exponent (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range))
        (AddMonoid.exponent (LoopQuot k ⧸ (matrixMapQuotientAddHom B).range)) ∣
      AddMonoid.exponent
        (LoopQuot k ⧸ (matrixMapQuotientAddHom (matrixCompose A B)).range) := by
  rw [← matrixMapQuotientAddHom_comp_range_eq_matrixCompose_range A B]
  exact matrixMapQuotientAddHom_rectangular_cokernel_exponent_lcm_dvd_of_injective
    A B hB

/-- The finite-torus lcm lower bound in matrix-compose notation also follows
from injectivity of the underlying lattice action. -/
theorem matrixMapQuotientAddHom_rectangular_cokernel_exponent_lcm_dvd_of_matrixCompose_matrixAction_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixAction B)) :
    Nat.lcm
        (AddMonoid.exponent (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range))
        (AddMonoid.exponent (LoopQuot k ⧸ (matrixMapQuotientAddHom B).range)) ∣
      AddMonoid.exponent
        (LoopQuot k ⧸ (matrixMapQuotientAddHom (matrixCompose A B)).range) := by
  rw [← matrixMapQuotientAddHom_comp_range_eq_matrixCompose_range A B]
  exact matrixMapQuotientAddHom_rectangular_cokernel_exponent_lcm_dvd_of_matrixAction_injective
    A B hB

/-- The finite-torus coprime exponent product in canonical matrix-compose
notation. -/
theorem matrixMapQuotientAddHom_rectangular_cokernel_exponent_eq_mul_of_matrixCompose_coprime_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixMapQuotientAddHom B))
    (hcop : Nat.Coprime
      (AddMonoid.exponent (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range))
      (AddMonoid.exponent (LoopQuot k ⧸ (matrixMapQuotientAddHom B).range))) :
    AddMonoid.exponent
        (LoopQuot k ⧸ (matrixMapQuotientAddHom (matrixCompose A B)).range) =
      AddMonoid.exponent (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) *
        AddMonoid.exponent (LoopQuot k ⧸ (matrixMapQuotientAddHom B).range) := by
  rw [← matrixMapQuotientAddHom_comp_range_eq_matrixCompose_range A B]
  exact matrixMapQuotientAddHom_rectangular_cokernel_exponent_eq_mul_of_coprime_of_injective
    A B hB hcop

/-- The finite-torus coprime exponent product in matrix-compose notation also
follows from injectivity of the underlying lattice action. -/
theorem matrixMapQuotientAddHom_rectangular_cokernel_exponent_eq_mul_of_matrixCompose_matrixAction_coprime_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixAction B))
    (hcop : Nat.Coprime
      (AddMonoid.exponent (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range))
      (AddMonoid.exponent (LoopQuot k ⧸ (matrixMapQuotientAddHom B).range))) :
    AddMonoid.exponent
        (LoopQuot k ⧸ (matrixMapQuotientAddHom (matrixCompose A B)).range) =
      AddMonoid.exponent (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) *
        AddMonoid.exponent (LoopQuot k ⧸ (matrixMapQuotientAddHom B).range) := by
  rw [← matrixMapQuotientAddHom_comp_range_eq_matrixCompose_range A B]
  exact
    matrixMapQuotientAddHom_rectangular_cokernel_exponent_eq_mul_of_matrixAction_coprime_injective
    A B hB hcop

/-- The rectangular finite-torus cardinality product in canonical
matrix-compose notation. -/
theorem matrixMapQuotientAddHom_rectangular_cokernel_card_mul_of_matrixCompose_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixMapQuotientAddHom B)) :
    Nat.card (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) *
        Nat.card (LoopQuot k ⧸ (matrixMapQuotientAddHom B).range) =
      Nat.card
        (LoopQuot k ⧸
          (matrixMapQuotientAddHom (matrixCompose A B)).range) := by
  rw [← matrixMapQuotientAddHom_comp_range_eq_matrixCompose_range A B]
  exact matrixMapQuotientAddHom_rectangular_cokernel_card_mul_of_injective A B hB

/-- The finite-torus cardinality product in matrix-compose notation also
follows from injectivity of the underlying lattice action. -/
theorem matrixMapQuotientAddHom_rectangular_cokernel_card_mul_of_matrixCompose_matrixAction_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixAction B)) :
    Nat.card (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) *
        Nat.card (LoopQuot k ⧸ (matrixMapQuotientAddHom B).range) =
      Nat.card
        (LoopQuot k ⧸
          (matrixMapQuotientAddHom (matrixCompose A B)).range) := by
  rw [← matrixMapQuotientAddHom_comp_range_eq_matrixCompose_range A B]
  exact matrixMapQuotientAddHom_rectangular_cokernel_card_mul_of_matrixAction_injective
    A B hB

/-- The finite-torus finiteness equivalence in matrix-compose notation. -/
theorem matrixMapQuotientAddHom_rectangular_cokernel_finite_iff_of_matrixCompose_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixMapQuotientAddHom B)) :
    (Finite (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) ∧
      Finite (LoopQuot k ⧸ (matrixMapQuotientAddHom B).range)) ↔
      Finite
        (LoopQuot k ⧸
          (matrixMapQuotientAddHom (matrixCompose A B)).range) := by
  rw [← matrixMapQuotientAddHom_comp_range_eq_matrixCompose_range A B]
  exact matrixMapQuotientAddHom_rectangular_cokernel_finite_iff_of_injective A B hB

/-- The finite-torus finiteness equivalence in matrix-compose notation also
follows from injectivity of the underlying lattice action. -/
theorem matrixMapQuotientAddHom_rectangular_cokernel_finite_iff_of_matrixCompose_matrixAction_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixAction B)) :
    (Finite (LoopQuot m ⧸ (matrixMapQuotientAddHom A).range) ∧
      Finite (LoopQuot k ⧸ (matrixMapQuotientAddHom B).range)) ↔
      Finite
        (LoopQuot k ⧸
          (matrixMapQuotientAddHom (matrixCompose A B)).range) := by
  rw [← matrixMapQuotientAddHom_comp_range_eq_matrixCompose_range A B]
  exact matrixMapQuotientAddHom_rectangular_cokernel_finite_iff_of_matrixAction_injective
    A B hB

/-- The rectangular finite-torus exact sequence can be consumed directly
through the canonical matrix-composition notation. -/
theorem matrixMapQuotientAddHom_rectangular_cokernel_shortExact_of_matrixCompose_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixMapQuotientAddHom B)) :
    ∃ f : LoopQuot m ⧸ (matrixMapQuotientAddHom A).range →+
          LoopQuot k ⧸
            (matrixMapQuotientAddHom (matrixCompose A B)).range,
    ∃ g : LoopQuot k ⧸
          (matrixMapQuotientAddHom (matrixCompose A B)).range →+
          LoopQuot k ⧸ (matrixMapQuotientAddHom B).range,
    ∃ _e : ((LoopQuot k ⧸
          (matrixMapQuotientAddHom (matrixCompose A B)).range) ⧸
        g.ker) ≃+
          LoopQuot k ⧸ (matrixMapQuotientAddHom B).range,
      Function.Injective f ∧ g.ker = f.range ∧ Function.Surjective g := by
  rw [← matrixMapQuotientAddHom_comp_range_eq_matrixCompose_range A B]
  exact matrixMapQuotientAddHom_rectangular_cokernel_shortExact_of_injective
    A B hB

/-- The exact preimage-of-image criterion for the rectangular finite-torus
cokernel map also has a canonical matrix-compose presentation. -/
theorem matrixMapQuotientAddHom_rectangular_cokernel_compMap_injective_iff_matrixCompose
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ) :
    Function.Injective
        (addCokernelCompMap (matrixMapQuotientAddHom A)
          (matrixMapQuotientAddHom B)) ↔
      AddSubgroup.comap (matrixMapQuotientAddHom B)
          (matrixMapQuotientAddHom (matrixCompose A B)).range =
        (matrixMapQuotientAddHom A).range := by
  rw [← matrixMapQuotientAddHom_comp_range_eq_matrixCompose_range A B]
  exact matrixMapQuotientAddHom_rectangular_cokernel_compMap_injective_iff
    A B

theorem matrixMapQuotientAddHom_id (n : ℕ) :
    matrixMapQuotientAddHom (matrixIdentity n) =
      AddMonoidHom.id (LoopQuot n) := by
  ext q
  exact matrixMapQuotientMap_id q

/-- The matrix quotient homomorphism is continuous for the discrete quotient
topologies. -/
noncomputable def matrixMapQuotientContinuousAddHom {n m : ℕ}
    (A : Fin m → Fin n → ℤ) : LoopQuot n →ₜ+ LoopQuot m where
  toAddMonoidHom := matrixMapQuotientAddHom A
  continuous_toFun := continuous_of_discreteTopology

@[simp] theorem matrixMapQuotientContinuousAddHom_apply {n m : ℕ}
    (A : Fin m → Fin n → ℤ) (q : LoopQuot n) :
    matrixMapQuotientContinuousAddHom A q = matrixMapQuotientMap A q :=
  rfl

theorem matrixMapQuotientContinuousAddHom_comp {n m k : ℕ}
    (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ) :
    matrixMapQuotientContinuousAddHom (matrixCompose A B) =
      (matrixMapQuotientContinuousAddHom B).comp
        (matrixMapQuotientContinuousAddHom A) := by
  ext q
  exact (matrixMapQuotientMap_comp A B q).symm

theorem matrixMapQuotientContinuousAddHom_id (n : ℕ) :
    matrixMapQuotientContinuousAddHom (matrixIdentity n) =
      ContinuousAddMonoidHom.id (LoopQuot n) := by
  ext q
  exact matrixMapQuotientMap_id q

/-- Every finite-torus loop homotopy class is open in the compact-open loop
space. -/
theorem isOpen_homotopyClass {n : ℕ} (γ : Loop n) :
    IsOpen {δ : Loop n | γ.Homotopic δ} := by
  exact
    QuotientFundamentalGroup.isOpen_homotopyClass_of_isOpen_nullHomotopyClass
      (Carrier n) (base n) (isOpen_nullHomotopyClass n) γ

/-- Finite-torus loop homotopy as a Mathlib discrete quotient relation. -/
noncomputable def loopHomotopyDiscreteQuotient (n : ℕ) :
    DiscreteQuotient (Loop n) where
  toSetoid := _root_.Path.Homotopic.setoid (base n) (base n)
  isOpen_setOfPred_rel := isOpen_homotopyClass

/-- The square of the finite-torus loop quotient map is a quotient map. -/
theorem loopQuotientProd_isQuotientMap (n : ℕ) :
    IsQuotientMap
      (fun p : Loop n × Loop n =>
        ((Quotient.mk' p.1 : LoopQuot n), (Quotient.mk' p.2 : LoopQuot n))) := by
  exact QuotientFundamentalGroup.loopQuotientProd_isQuotientMap
    (Carrier n) (base n) (isOpen_nullHomotopyClass n)

/-- Loop-class composition is continuous for the ordinary product topology. -/
theorem continuous_quotientTrans (n : ℕ) :
    Continuous
      (fun p : LoopQuot n × LoopQuot n =>
        _root_.Path.Homotopic.Quotient.trans p.1 p.2) :=
  QuotientFundamentalGroup.continuous_quotientTrans
    (Carrier n) (base n) (isOpen_nullHomotopyClass n)

/-- Loop-class reversal is continuous. -/
theorem continuous_quotientSymm (n : ℕ) :
    Continuous
      (_root_.Path.Homotopic.Quotient.symm : LoopQuot n → LoopQuot n) :=
  QuotientFundamentalGroup.continuous_quotientSymm (Carrier n) (base n)

end FiniteTorusWinding

end
end GeometricTopology
end Path
end ComputationalPaths
