/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Topology.FiniteTorusWinding.CoordinateMap

/-!
# Integer matrices on the lattice

The action of an integer matrix on winding vectors, with its determinant criteria and cokernel.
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

/-! Integer matrices give a genuinely larger class of torus maps than
coordinate selections.  The rows of a matrix describe the target
coordinates, and the induced map on the winding lattice is ordinary matrix
multiplication over `ℤ`.  The endpoint cast in the quotient construction is
kept explicit because a matrix map sends the canonical zero basepoint to the
canonical zero basepoint only propositionally. -/

/-- The torus map associated to an integer matrix. -/
noncomputable def matrixMap {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    C(Carrier n, Carrier m) :=
  ⟨fun x j => ∑ i : Fin n, A j i • x i,
    continuous_pi (fun j =>
      continuous_finsetSum Finset.univ (fun i _ =>
        (continuous_apply i).zsmul (A j i)))⟩

/-- The induced action of an integer matrix on winding vectors. -/
noncomputable def matrixAction {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    (Fin n → ℤ) →+ (Fin m → ℤ) where
  toFun z j := ∑ i : Fin n, A j i * z i
  map_zero' := by
    ext j
    simp
  map_add' z w := by
    ext j
    simp [mul_add, Finset.sum_add_distrib]

/-- Matrix multiplication in the row-by-column convention used by
`matrixMap`. -/
def matrixCompose {n m k : ℕ}
    (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ) :
    Fin k → Fin n → ℤ :=
  fun l i => ∑ j : Fin m, B l j * A j i

/-- For square matrices, the determinant follows the row-by-column
`matrixCompose` convention (the standard product is `B * A`). -/
theorem matrixCompose_det {n : ℕ} (A B : Fin n → Fin n → ℤ) :
    Matrix.det (matrixCompose A B) = Matrix.det B * Matrix.det A := by
  let AM : Matrix (Fin n) (Fin n) ℤ := A
  let BM : Matrix (Fin n) (Fin n) ℤ := B
  have hmul : matrixCompose A B = BM * AM := by
    ext i j
    rfl
  rw [hmul]
  change Matrix.det (BM * AM) = Matrix.det BM * Matrix.det AM
  exact Matrix.det_mul BM AM

/-- The identity matrix in the same row-by-column convention. -/
def matrixIdentity (n : ℕ) : Fin n → Fin n → ℤ :=
  fun i j => if i = j then 1 else 0

/-- Matrix actions compose by ordinary integer matrix multiplication. -/
lemma matrixAction_comp {n m k : ℕ}
    (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ) (z : Fin n → ℤ) :
    matrixAction B (matrixAction A z) =
      matrixAction (matrixCompose A B) z := by
  ext l
  change (∑ i : Fin m, B l i * (∑ j : Fin n, A i j * z j)) =
    ∑ x : Fin n, (∑ j : Fin m, B l j * A j x) * z x
  rw [show (∑ i : Fin m, B l i * (∑ j : Fin n, A i j * z j)) =
      ∑ i : Fin m, ∑ j : Fin n, B l i * (A i j * z j) by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The matrix-action composition law as an equality of additive homomorphisms. -/
theorem matrixAction_comp_hom {n m k : ℕ}
    (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ) :
    matrixAction (matrixCompose A B) =
      (matrixAction B).comp (matrixAction A) := by
  apply AddMonoidHom.ext
  intro z
  exact (matrixAction_comp A B z).symm

/-- The image of a rectangular composite is independent of whether the
composition is written as an explicit homomorphism composition or as the
row-by-column `matrixCompose` operation. -/
theorem matrixAction_comp_range_eq_matrixCompose_range
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ) :
    ((matrixAction B).comp (matrixAction A)).range =
      (matrixAction (matrixCompose A B)).range := by
  rw [← matrixAction_comp_hom A B]

/-- The identity matrix acts as the identity on the winding lattice. -/
lemma matrixAction_id (n : ℕ) (z : Fin n → ℤ) :
    matrixAction (matrixIdentity n) z = z := by
  ext i
  simp [matrixAction, matrixIdentity]

/-- The identity-action law as an equality of additive homomorphisms. -/
theorem matrixAction_id_hom (n : ℕ) :
    matrixAction (matrixIdentity n) = AddMonoidHom.id (Fin n → ℤ) := by
  apply AddMonoidHom.ext
  intro z
  change matrixAction (matrixIdentity n) z = z
  exact matrixAction_id n z

/-! The cokernel argument is independent of matrices.  We first package it
for arbitrary composable additive homomorphisms; the rectangular matrix and
finite-torus statements below then become direct specializations. -/

/-- The map on additive cokernels induced by the second map in a composable
pair of additive homomorphisms. -/
noncomputable def addCokernelCompMap
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : U →+ V) (g : V →+ W) :
    V ⧸ f.range →+ W ⧸ (g.comp f).range := by
  let N : AddSubgroup V := f.range
  let M : AddSubgroup W := (g.comp f).range
  have hNM : N ≤ AddSubgroup.comap g M := by
    intro z hz
    rw [AddSubgroup.mem_comap]
    rcases (AddMonoidHom.mem_range).mp hz with ⟨w, hw⟩
    rw [AddMonoidHom.mem_range]
    refine ⟨w, ?_⟩
    rw [← hw]
    rfl
  exact QuotientAddGroup.map N M g hNM

/-- Representative formula for the induced map on additive cokernels. -/
@[simp] theorem addCokernelCompMap_apply_mk
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : U →+ V) (g : V →+ W) (v : V) :
    addCokernelCompMap f g (QuotientAddGroup.mk' f.range v) =
      QuotientAddGroup.mk' (g.comp f).range (g v) := by
  rfl

/-- The canonical projection from the cokernel of a composite onto the
cokernel of its second map. -/
noncomputable def addCokernelCompProjection
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : U →+ V) (g : V →+ W) :
    W ⧸ (g.comp f).range →+ W ⧸ g.range := by
  let N : AddSubgroup W := (g.comp f).range
  let M : AddSubgroup W := g.range
  have hNM : N ≤ AddSubgroup.comap (AddMonoidHom.id W) M := by
    intro z hz
    rw [AddSubgroup.mem_comap]
    rcases (AddMonoidHom.mem_range).mp hz with ⟨w, hw⟩
    rw [AddMonoidHom.mem_range]
    refine ⟨f w, ?_⟩
    simpa only [AddMonoidHom.id_apply, AddMonoidHom.comp_apply] using hw
  exact QuotientAddGroup.map N M (AddMonoidHom.id W) hNM

/-- Representative formula for the canonical projection on additive
cokernels. -/
@[simp] theorem addCokernelCompProjection_apply_mk
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : U →+ V) (g : V →+ W) (w : W) :
    addCokernelCompProjection f g
        (QuotientAddGroup.mk' (g.comp f).range w) =
      QuotientAddGroup.mk' g.range w := by
  rfl

/-- The cokernel projection of a composite is always surjective. -/
theorem addCokernelCompProjection_surjective
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : U →+ V) (g : V →+ W) :
    Function.Surjective (addCokernelCompProjection f g) := by
  let N : AddSubgroup W := (g.comp f).range
  let M : AddSubgroup W := g.range
  have hNM : N ≤ AddSubgroup.comap (AddMonoidHom.id W) M := by
    intro z hz
    rw [AddSubgroup.mem_comap]
    rcases (AddMonoidHom.mem_range).mp hz with ⟨w, hw⟩
    rw [AddMonoidHom.mem_range]
    refine ⟨f w, ?_⟩
    simpa only [AddMonoidHom.id_apply, AddMonoidHom.comp_apply] using hw
  intro y
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective M y
  refine ⟨(QuotientAddGroup.mk' N) v, ?_⟩
  change (QuotientAddGroup.map N M (AddMonoidHom.id W) hNM)
      ((QuotientAddGroup.mk' N) v) = (QuotientAddGroup.mk' M) v
  rw [QuotientAddGroup.map_mk' N M (AddMonoidHom.id W) hNM v]
  rfl

/-- If the second homomorphism is injective, the induced map on cokernels is
injective. -/
theorem addCokernelCompMap_injective_of_injective
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : U →+ V) (g : V →+ W)
    (hg : Function.Injective g) :
    Function.Injective (addCokernelCompMap f g) := by
  let N : AddSubgroup V := f.range
  let M : AddSubgroup W := (g.comp f).range
  have hNM : N ≤ AddSubgroup.comap g M := by
    intro z hz
    rw [AddSubgroup.mem_comap]
    rcases (AddMonoidHom.mem_range).mp hz with ⟨w, hw⟩
    rw [AddMonoidHom.mem_range]
    refine ⟨w, ?_⟩
    rw [← hw]
    rfl
  intro x y hxy
  obtain ⟨x', rfl⟩ := QuotientAddGroup.mk'_surjective N x
  obtain ⟨y', rfl⟩ := QuotientAddGroup.mk'_surjective N y
  change (QuotientAddGroup.map N M g hNM)
      ((QuotientAddGroup.mk' N) x') =
    (QuotientAddGroup.map N M g hNM)
      ((QuotientAddGroup.mk' N) y') at hxy
  rw [QuotientAddGroup.map_mk' N M g hNM x',
    QuotientAddGroup.map_mk' N M g hNM y'] at hxy
  change (x' : V ⧸ N) = (y' : V ⧸ N)
  rw [QuotientAddGroup.eq_iff_sub_mem] at hxy ⊢
  rcases hxy with ⟨z, hz⟩
  rw [AddMonoidHom.mem_range]
  refine ⟨z, ?_⟩
  have hzero : g (x' - y' - f z) = 0 := by
    rw [map_sub, map_sub]
    change g (f z) = g x' - g y' at hz
    rw [hz]
    simp
  have hEq : x' - y' - f z = 0 := by
    apply hg
    simpa using hzero
  have hrel : x' - y' = f z := by
    exact sub_eq_zero.mp hEq
  rw [hrel]

/-- The induced map on cokernels is injective exactly when the second map
creates no additional relations beyond the first map's image. -/
theorem addCokernelCompMap_injective_iff
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : U →+ V) (g : V →+ W) :
    Function.Injective (addCokernelCompMap f g) ↔
      AddSubgroup.comap g (g.comp f).range = f.range := by
  let N : AddSubgroup V := f.range
  let M : AddSubgroup W := (g.comp f).range
  have hNM : N ≤ AddSubgroup.comap g M := by
    intro z hz
    rw [AddSubgroup.mem_comap]
    rcases (AddMonoidHom.mem_range).mp hz with ⟨w, hw⟩
    rw [AddMonoidHom.mem_range]
    refine ⟨w, ?_⟩
    rw [← hw]
    rfl
  constructor
  · intro hinj
    change AddSubgroup.comap g M = N
    apply le_antisymm
    · intro v hv
      rw [AddSubgroup.mem_comap] at hv
      have hq :
          (addCokernelCompMap f g) (QuotientAddGroup.mk' N v) =
            (addCokernelCompMap f g) (QuotientAddGroup.mk' N (0 : V)) := by
        change (QuotientAddGroup.map N M g hNM)
            ((QuotientAddGroup.mk' N) v) =
          (QuotientAddGroup.map N M g hNM)
            ((QuotientAddGroup.mk' N) (0 : V))
        rw [QuotientAddGroup.map_mk' N M g hNM v,
          QuotientAddGroup.map_mk' N M g hNM (0 : V)]
        rw [QuotientAddGroup.eq_iff_sub_mem]
        simpa only [map_zero, sub_zero] using hv
      have hq0 := hinj hq
      change ((v : V) : V ⧸ N) = (((0 : V) : V) : V ⧸ N) at hq0
      have hvN := (QuotientAddGroup.eq_iff_sub_mem).mp hq0
      simpa only [sub_zero] using hvN
    · exact hNM
  · intro hN x y hxy
    obtain ⟨x', rfl⟩ := QuotientAddGroup.mk'_surjective N x
    obtain ⟨y', rfl⟩ := QuotientAddGroup.mk'_surjective N y
    change (QuotientAddGroup.map N M g hNM)
        ((QuotientAddGroup.mk' N) x') =
      (QuotientAddGroup.map N M g hNM)
        ((QuotientAddGroup.mk' N) y') at hxy
    rw [QuotientAddGroup.map_mk' N M g hNM x',
      QuotientAddGroup.map_mk' N M g hNM y'] at hxy
    change ((g x' : W) : W ⧸ M) = ((g y' : W) : W ⧸ M) at hxy
    rw [QuotientAddGroup.eq_iff_sub_mem] at hxy
    change ((x' : V) : V ⧸ N) = ((y' : V) : V ⧸ N)
    rw [QuotientAddGroup.eq_iff_sub_mem]
    change x' - y' ∈ f.range
    rw [← hN]
    rw [AddSubgroup.mem_comap]
    simpa only [map_sub] using hxy

/-- The kernel of the cokernel projection is exactly the range of the
induced composite map, with no injectivity hypothesis. -/
theorem addCokernelCompProjection_ker_eq_range
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : U →+ V) (g : V →+ W) :
    (addCokernelCompProjection f g).ker =
      (addCokernelCompMap f g).range := by
  let N₀ : AddSubgroup V := f.range
  let N : AddSubgroup W := (g.comp f).range
  let M : AddSubgroup W := g.range
  have hNM : N₀ ≤ AddSubgroup.comap g N := by
    intro z hz
    rw [AddSubgroup.mem_comap]
    rcases (AddMonoidHom.mem_range).mp hz with ⟨w, hw⟩
    rw [AddMonoidHom.mem_range]
    refine ⟨w, ?_⟩
    rw [← hw]
    rfl
  have hNP : N ≤ AddSubgroup.comap (AddMonoidHom.id W) M := by
    intro z hz
    rw [AddSubgroup.mem_comap]
    rcases (AddMonoidHom.mem_range).mp hz with ⟨w, hw⟩
    rw [AddMonoidHom.mem_range]
    refine ⟨f w, ?_⟩
    simpa only [AddMonoidHom.id_apply, AddMonoidHom.comp_apply] using hw
  have hcomp :
      (addCokernelCompProjection f g).comp
          (addCokernelCompMap f g) = 0 := by
    apply AddMonoidHom.ext
    intro q
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective N₀ q
    change (QuotientAddGroup.map N M (AddMonoidHom.id W) hNP)
        ((QuotientAddGroup.map N₀ N g hNM)
          ((QuotientAddGroup.mk' N₀) z)) = 0
    rw [QuotientAddGroup.map_mk' N₀ N g hNM z]
    change (QuotientAddGroup.map N M (AddMonoidHom.id W) hNP)
      ((QuotientAddGroup.mk' N) (g z)) = 0
    rw [QuotientAddGroup.map_mk' N M (AddMonoidHom.id W) hNP]
    change (QuotientAddGroup.mk' M) (g z) = 0
    change ((g z : W) : W ⧸ M) = ((0 : W) : W ⧸ M)
    rw [QuotientAddGroup.eq_iff_sub_mem]
    simp only [sub_zero]
    exact (AddMonoidHom.mem_range).mpr ⟨z, rfl⟩
  ext q
  constructor
  · intro hq
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective N q
    change (QuotientAddGroup.map N M (AddMonoidHom.id W) hNP)
        ((QuotientAddGroup.mk' N) x) = 0 at hq
    rw [QuotientAddGroup.map_mk' N M (AddMonoidHom.id W) hNP] at hq
    change (x : W ⧸ M) = 0 at hq
    have hx : x ∈ M := by
      have := (QuotientAddGroup.eq_iff_sub_mem).mp hq
      simpa only [sub_zero] using this
    rcases (AddMonoidHom.mem_range).mp hx with ⟨z, hz⟩
    refine ⟨(QuotientAddGroup.mk' N₀) z, ?_⟩
    change (QuotientAddGroup.map N₀ N g hNM)
        ((QuotientAddGroup.mk' N₀) z) = (QuotientAddGroup.mk' N) x
    rw [QuotientAddGroup.map_mk' N₀ N g hNM z]
    exact congrArg (QuotientAddGroup.mk' N) hz
  · intro hq
    rcases hq with ⟨qA, rfl⟩
    change (addCokernelCompProjection f g)
        ((addCokernelCompMap f g) qA) = 0
    have hcomp_q := congrArg
      (fun F : (V ⧸ N₀) →+ (W ⧸ M) => F qA) hcomp
    simpa only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply] using hcomp_q

/-- The first-isomorphism equivalence associated with the cokernel
projection. -/
noncomputable def addCokernelCompProjection_quotientKerEquiv
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : U →+ V) (g : V →+ W) :
    (W ⧸ (g.comp f).range) ⧸ (addCokernelCompProjection f g).ker ≃+
      W ⧸ g.range :=
  QuotientAddGroup.quotientKerEquivOfSurjective
    (addCokernelCompProjection f g)
    (addCokernelCompProjection_surjective f g)

@[simp] theorem addCokernelCompProjection_quotientKerEquiv_apply_mk
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : U →+ V) (g : V →+ W)
    (q : W ⧸ (g.comp f).range) :
    addCokernelCompProjection_quotientKerEquiv f g
        (QuotientAddGroup.mk'
          (addCokernelCompProjection f g).ker q) =
      addCokernelCompProjection f g q := by
  exact QuotientAddGroup.kerLift_mk
    (addCokernelCompProjection f g) q

/-- In any additive cokernel sequence, the exponent of the composite cokernel
divides the product of the exponents of the first and second cokernels. -/
theorem addCokernelComp_exponent_dvd_mul
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : U →+ V) (g : V →+ W) :
    AddMonoid.exponent (W ⧸ (g.comp f).range) ∣
      AddMonoid.exponent (V ⧸ f.range) * AddMonoid.exponent (W ⧸ g.range) := by
  apply AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero
  intro q
  let eF := AddMonoid.exponent (V ⧸ f.range)
  let eG := AddMonoid.exponent (W ⧸ g.range)
  have hproj : eG • addCokernelCompProjection f g q = 0 :=
    AddMonoid.exponent_nsmul_eq_zero _
  have hker : eG • q ∈ (addCokernelCompProjection f g).ker := by
    rw [AddMonoidHom.mem_ker, map_nsmul, hproj]
  have himage : eG • q ∈ (addCokernelCompMap f g).range := by
    rw [← addCokernelCompProjection_ker_eq_range f g]
    exact hker
  obtain ⟨p, hp⟩ := AddMonoidHom.mem_range.mp himage
  have hkill : eF • p = 0 := AddMonoid.exponent_nsmul_eq_zero _
  have hmul : eF • (eG • q) = 0 := by
    calc
      eF • (eG • q) = eF • (addCokernelCompMap f g p) :=
        congrArg (fun z => eF • z) hp.symm
      _ = addCokernelCompMap f g (eF • p) :=
        (AddMonoidHom.map_nsmul (addCokernelCompMap f g) eF p).symm
      _ = 0 := by rw [hkill, map_zero]
  change (eF * eG) • q = 0
  rw [Nat.mul_comm, mul_nsmul]
  exact hmul

/-- In an injective additive cokernel sequence, each successive exponent
divides the composite exponent, hence so does their least common multiple. -/
theorem addCokernelComp_exponent_lcm_dvd_of_injective
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : U →+ V) (g : V →+ W) (hg : Function.Injective g) :
    Nat.lcm (AddMonoid.exponent (V ⧸ f.range))
        (AddMonoid.exponent (W ⧸ g.range)) ∣
      AddMonoid.exponent (W ⧸ (g.comp f).range) := by
  let F := addCokernelCompMap f g
  let P := addCokernelCompProjection f g
  have hF : Function.Injective F :=
    addCokernelCompMap_injective_of_injective f g hg
  have hP : Function.Surjective P :=
    addCokernelCompProjection_surjective f g
  apply Nat.lcm_dvd
  · exact AddMonoid.exponent_dvd_of_addMonoidHom F hF
  · exact AddMonoidHom.exponent_dvd hP

/-- For an injective additive cokernel sequence, the prime divisors of the
composite exponent are exactly the union of those of the successive
exponents. -/
theorem addCokernelComp_exponent_prime_dvd_iff_of_injective
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : U →+ V) (g : V →+ W) (hg : Function.Injective g)
    (p : ℕ) (hp : Nat.Prime p) :
    p ∣ AddMonoid.exponent (W ⧸ (g.comp f).range) ↔
      p ∣ AddMonoid.exponent (V ⧸ f.range) ∨
        p ∣ AddMonoid.exponent (W ⧸ g.range) := by
  have hUpper := addCokernelComp_exponent_dvd_mul f g
  have hLower := addCokernelComp_exponent_lcm_dvd_of_injective f g hg
  constructor
  · intro hpC
    have hpProd : p ∣ AddMonoid.exponent (V ⧸ f.range) *
        AddMonoid.exponent (W ⧸ g.range) := dvd_trans hpC hUpper
    exact (hp.dvd_mul).mp hpProd
  · intro h
    have hpLcm : p ∣ Nat.lcm (AddMonoid.exponent (V ⧸ f.range))
        (AddMonoid.exponent (W ⧸ g.range)) := by
      rcases h with h | h
      · exact dvd_trans h (Nat.dvd_lcm_left _ _)
      · exact dvd_trans h (Nat.dvd_lcm_right _ _)
    exact dvd_trans hpLcm hLower

/-- If the two successive cokernel exponents are coprime, the product bound
is sharp: the composite exponent is their product. -/
theorem addCokernelComp_exponent_eq_mul_of_coprime_of_injective
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : U →+ V) (g : V →+ W) (hg : Function.Injective g)
    (hcop : Nat.Coprime (AddMonoid.exponent (V ⧸ f.range))
      (AddMonoid.exponent (W ⧸ g.range))) :
    AddMonoid.exponent (W ⧸ (g.comp f).range) =
      AddMonoid.exponent (V ⧸ f.range) * AddMonoid.exponent (W ⧸ g.range) := by
  let F := addCokernelCompMap f g
  let P := addCokernelCompProjection f g
  have hF : Function.Injective F :=
    addCokernelCompMap_injective_of_injective f g hg
  have hP : Function.Surjective P :=
    addCokernelCompProjection_surjective f g
  have hfirst : AddMonoid.exponent (V ⧸ f.range) ∣
      AddMonoid.exponent (W ⧸ (g.comp f).range) :=
    AddMonoid.exponent_dvd_of_addMonoidHom F hF
  have hsecond : AddMonoid.exponent (W ⧸ g.range) ∣
      AddMonoid.exponent (W ⧸ (g.comp f).range) :=
    AddMonoidHom.exponent_dvd hP
  apply Nat.dvd_antisymm
  · exact addCokernelComp_exponent_dvd_mul f g
  · exact hcop.mul_dvd_of_dvd_of_dvd hfirst hsecond

/-- When the second map is injective, the exact cokernel sequence multiplies
cardinalities: the composite cokernel has the product size of the two
successive cokernels. -/
theorem addCokernelComp_card_mul_of_injective
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : U →+ V) (g : V →+ W) (hg : Function.Injective g) :
    Nat.card (V ⧸ f.range) * Nat.card (W ⧸ g.range) =
      Nat.card (W ⧸ (g.comp f).range) := by
  let F := addCokernelCompMap f g
  let P := addCokernelCompProjection f g
  have hF : Function.Injective F :=
    addCokernelCompMap_injective_of_injective f g hg
  have hker : P.ker = F.range :=
    addCokernelCompProjection_ker_eq_range f g
  have hFcard : Nat.card (V ⧸ f.range) = Nat.card F.range :=
    Nat.card_congr (AddMonoidHom.ofInjective hF).toEquiv
  have hQcard :
      Nat.card ((W ⧸ (g.comp f).range) ⧸ P.ker) = Nat.card (W ⧸ g.range) :=
    Nat.card_congr (addCokernelCompProjection_quotientKerEquiv f g).toEquiv
  calc
    Nat.card (V ⧸ f.range) * Nat.card (W ⧸ g.range) =
        Nat.card F.range *
          Nat.card ((W ⧸ (g.comp f).range) ⧸ P.ker) := by
      rw [hFcard, hQcard]
    _ = Nat.card (W ⧸ (g.comp f).range) := by
      calc
        Nat.card F.range *
              Nat.card ((W ⧸ (g.comp f).range) ⧸ P.ker) =
            Nat.card P.ker * P.ker.index := by
              rw [hker, AddSubgroup.index_eq_card]
        _ = Nat.card (W ⧸ (g.comp f).range) := P.ker.card_mul_index

/-- Under injectivity of the second map, the composite cokernel is finite
exactly when both successive cokernels are finite. -/
theorem addCokernelComp_finite_iff_of_injective
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : U →+ V) (g : V →+ W) (hg : Function.Injective g) :
    (Finite (V ⧸ f.range) ∧ Finite (W ⧸ g.range)) ↔
      Finite (W ⧸ (g.comp f).range) := by
  have hcard := addCokernelComp_card_mul_of_injective f g hg
  constructor
  · rintro ⟨hF, hG⟩
    let := hF
    let := hG
    apply Nat.finite_of_card_ne_zero
    rw [← hcard]
    exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
  · intro hComp
    let := hComp
    have hComp0 : Nat.card (W ⧸ (g.comp f).range) ≠ 0 :=
      Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
    have hprod0 : Nat.card (V ⧸ f.range) * Nat.card (W ⧸ g.range) ≠ 0 := by
      rw [hcard]
      exact hComp0
    have hF0 : Nat.card (V ⧸ f.range) ≠ 0 :=
      fun h => hprod0 (by rw [h, zero_mul])
    have hG0 : Nat.card (W ⧸ g.range) ≠ 0 :=
      fun h => hprod0 (by rw [h, mul_zero])
    exact ⟨Nat.finite_of_card_ne_zero hF0, Nat.finite_of_card_ne_zero hG0⟩

/-- Rectangular matrix actions inherit the product exponent bound for their
additive cokernel sequence. -/
theorem matrixAction_rectangular_cokernel_exponent_dvd_mul
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ) :
    AddMonoid.exponent
        ((Fin k → ℤ) ⧸ ((matrixAction B).comp (matrixAction A)).range) ∣
      AddMonoid.exponent ((Fin m → ℤ) ⧸ (matrixAction A).range) *
        AddMonoid.exponent ((Fin k → ℤ) ⧸ (matrixAction B).range) := by
  exact addCokernelComp_exponent_dvd_mul (matrixAction A) (matrixAction B)

/-- The rectangular lattice exponent bound in canonical matrix-compose
notation. -/
theorem matrixAction_rectangular_cokernel_exponent_dvd_mul_matrixCompose
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ) :
    AddMonoid.exponent
        ((Fin k → ℤ) ⧸ (matrixAction (matrixCompose A B)).range) ∣
      AddMonoid.exponent ((Fin m → ℤ) ⧸ (matrixAction A).range) *
        AddMonoid.exponent ((Fin k → ℤ) ⧸ (matrixAction B).range) := by
  rw [← matrixAction_comp_range_eq_matrixCompose_range A B]
  exact matrixAction_rectangular_cokernel_exponent_dvd_mul A B

/-- Injective rectangular lattice sequences have a sharp lcm lower bound on
the composite cokernel exponent. -/
theorem matrixAction_rectangular_cokernel_exponent_lcm_dvd_of_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixAction B)) :
    Nat.lcm
        (AddMonoid.exponent ((Fin m → ℤ) ⧸ (matrixAction A).range))
        (AddMonoid.exponent ((Fin k → ℤ) ⧸ (matrixAction B).range)) ∣
      AddMonoid.exponent
        ((Fin k → ℤ) ⧸ ((matrixAction B).comp (matrixAction A)).range) := by
  exact addCokernelComp_exponent_lcm_dvd_of_injective
    (matrixAction A) (matrixAction B) hB

/-- The rectangular lattice lcm lower bound in canonical matrix-compose
notation. -/
theorem matrixAction_rectangular_cokernel_exponent_lcm_dvd_of_matrixCompose_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixAction B)) :
    Nat.lcm
        (AddMonoid.exponent ((Fin m → ℤ) ⧸ (matrixAction A).range))
        (AddMonoid.exponent ((Fin k → ℤ) ⧸ (matrixAction B).range)) ∣
      AddMonoid.exponent
        ((Fin k → ℤ) ⧸ (matrixAction (matrixCompose A B)).range) := by
  rw [← matrixAction_comp_range_eq_matrixCompose_range A B]
  exact matrixAction_rectangular_cokernel_exponent_lcm_dvd_of_injective
    A B hB

/-- Rectangular lattice cokernels have the exact prime-support law for their
composite exponent. -/
theorem matrixAction_rectangular_cokernel_exponent_prime_dvd_iff_of_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixAction B)) (p : ℕ) (hp : Nat.Prime p) :
    p ∣ AddMonoid.exponent
        ((Fin k → ℤ) ⧸ ((matrixAction B).comp (matrixAction A)).range) ↔
      p ∣ AddMonoid.exponent ((Fin m → ℤ) ⧸ (matrixAction A).range) ∨
        p ∣ AddMonoid.exponent ((Fin k → ℤ) ⧸ (matrixAction B).range) := by
  exact addCokernelComp_exponent_prime_dvd_iff_of_injective
    (matrixAction A) (matrixAction B) hB p hp

/-- The rectangular lattice prime-support law in canonical matrix-compose
notation. -/
theorem matrixAction_rectangular_cokernel_exponent_prime_dvd_iff_of_matrixCompose_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixAction B)) (p : ℕ) (hp : Nat.Prime p) :
    p ∣ AddMonoid.exponent
        ((Fin k → ℤ) ⧸ (matrixAction (matrixCompose A B)).range) ↔
      p ∣ AddMonoid.exponent ((Fin m → ℤ) ⧸ (matrixAction A).range) ∨
        p ∣ AddMonoid.exponent ((Fin k → ℤ) ⧸ (matrixAction B).range) := by
  rw [← matrixAction_comp_range_eq_matrixCompose_range A B]
  exact matrixAction_rectangular_cokernel_exponent_prime_dvd_iff_of_injective
    A B hB p hp

/-- For coprime successive lattice exponents, the rectangular composite
cokernel exponent is their product. -/
theorem matrixAction_rectangular_cokernel_exponent_eq_mul_of_coprime_of_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixAction B))
    (hcop : Nat.Coprime
      (AddMonoid.exponent ((Fin m → ℤ) ⧸ (matrixAction A).range))
      (AddMonoid.exponent ((Fin k → ℤ) ⧸ (matrixAction B).range))) :
    AddMonoid.exponent
        ((Fin k → ℤ) ⧸ ((matrixAction B).comp (matrixAction A)).range) =
      AddMonoid.exponent ((Fin m → ℤ) ⧸ (matrixAction A).range) *
        AddMonoid.exponent ((Fin k → ℤ) ⧸ (matrixAction B).range) := by
  exact addCokernelComp_exponent_eq_mul_of_coprime_of_injective
    (matrixAction A) (matrixAction B) hB hcop

/-- The coprime lattice exponent product in canonical matrix-compose
notation. -/
theorem matrixAction_rectangular_cokernel_exponent_eq_mul_of_matrixCompose_coprime_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixAction B))
    (hcop : Nat.Coprime
      (AddMonoid.exponent ((Fin m → ℤ) ⧸ (matrixAction A).range))
      (AddMonoid.exponent ((Fin k → ℤ) ⧸ (matrixAction B).range))) :
    AddMonoid.exponent
        ((Fin k → ℤ) ⧸ (matrixAction (matrixCompose A B)).range) =
      AddMonoid.exponent ((Fin m → ℤ) ⧸ (matrixAction A).range) *
        AddMonoid.exponent ((Fin k → ℤ) ⧸ (matrixAction B).range) := by
  rw [← matrixAction_comp_range_eq_matrixCompose_range A B]
  exact matrixAction_rectangular_cokernel_exponent_eq_mul_of_coprime_of_injective
    A B hB hcop

/-- Injective rectangular lattice sequences multiply cokernel cardinalities. -/
theorem matrixAction_rectangular_cokernel_card_mul_of_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixAction B)) :
    Nat.card ((Fin m → ℤ) ⧸ (matrixAction A).range) *
        Nat.card ((Fin k → ℤ) ⧸ (matrixAction B).range) =
      Nat.card
        ((Fin k → ℤ) ⧸ ((matrixAction B).comp (matrixAction A)).range) := by
  exact addCokernelComp_card_mul_of_injective (matrixAction A) (matrixAction B) hB

/-- The rectangular lattice cardinality product in canonical matrix-compose
notation. -/
theorem matrixAction_rectangular_cokernel_card_mul_of_matrixCompose_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixAction B)) :
    Nat.card ((Fin m → ℤ) ⧸ (matrixAction A).range) *
        Nat.card ((Fin k → ℤ) ⧸ (matrixAction B).range) =
      Nat.card ((Fin k → ℤ) ⧸ (matrixAction (matrixCompose A B)).range) := by
  rw [← matrixAction_comp_range_eq_matrixCompose_range A B]
  exact matrixAction_rectangular_cokernel_card_mul_of_injective A B hB

/-- Injective rectangular lattice sequences have a finite composite cokernel
exactly when both successive lattice cokernels are finite. -/
theorem matrixAction_rectangular_cokernel_finite_iff_of_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixAction B)) :
    (Finite ((Fin m → ℤ) ⧸ (matrixAction A).range) ∧
      Finite ((Fin k → ℤ) ⧸ (matrixAction B).range)) ↔
      Finite
        ((Fin k → ℤ) ⧸ ((matrixAction B).comp (matrixAction A)).range) := by
  exact addCokernelComp_finite_iff_of_injective (matrixAction A) (matrixAction B) hB

/-- The rectangular lattice finiteness equivalence in canonical
matrix-compose notation. -/
theorem matrixAction_rectangular_cokernel_finite_iff_of_matrixCompose_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixAction B)) :
    (Finite ((Fin m → ℤ) ⧸ (matrixAction A).range) ∧
      Finite ((Fin k → ℤ) ⧸ (matrixAction B).range)) ↔
      Finite ((Fin k → ℤ) ⧸ (matrixAction (matrixCompose A B)).range) := by
  rw [← matrixAction_comp_range_eq_matrixCompose_range A B]
  exact matrixAction_rectangular_cokernel_finite_iff_of_injective A B hB

/-- The additive cokernel sequence is short exact whenever the second map is
injective. -/
theorem addCokernelComp_shortExact_of_injective
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : U →+ V) (g : V →+ W) (hg : Function.Injective g) :
    Function.Injective (addCokernelCompMap f g) ∧
      (addCokernelCompProjection f g).ker =
        (addCokernelCompMap f g).range ∧
      Function.Surjective (addCokernelCompProjection f g) :=
  ⟨addCokernelCompMap_injective_of_injective f g hg,
    addCokernelCompProjection_ker_eq_range f g,
    addCokernelCompProjection_surjective f g⟩

/-- Rectangular integer matrices inherit the additive cokernel sequence for
any composable dimensions.  The only hypothesis is injectivity of the second
matrix action; no square determinant is needed. -/
theorem matrixAction_rectangular_cokernel_shortExact_of_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixAction B)) :
    ∃ f : (Fin m → ℤ) ⧸ (matrixAction A).range →+
          (Fin k → ℤ) ⧸ ((matrixAction B).comp (matrixAction A)).range,
    ∃ g : (Fin k → ℤ) ⧸ ((matrixAction B).comp (matrixAction A)).range →+
          (Fin k → ℤ) ⧸ (matrixAction B).range,
    ∃ _e : (((Fin k → ℤ) ⧸
          ((matrixAction B).comp (matrixAction A)).range) ⧸ g.ker) ≃+
          (Fin k → ℤ) ⧸ (matrixAction B).range,
      Function.Injective f ∧ g.ker = f.range ∧ Function.Surjective g := by
  refine ⟨addCokernelCompMap (matrixAction A) (matrixAction B),
    addCokernelCompProjection (matrixAction A) (matrixAction B),
    addCokernelCompProjection_quotientKerEquiv
      (matrixAction A) (matrixAction B), ?_⟩
  exact addCokernelComp_shortExact_of_injective
    (matrixAction A) (matrixAction B) hB

/-- The rectangular exact sequence can be consumed directly through the
matrix-composition notation, without exposing the underlying homomorphism
composition in the target cokernel. -/
theorem matrixAction_rectangular_cokernel_shortExact_of_matrixCompose_injective
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ)
    (hB : Function.Injective (matrixAction B)) :
    ∃ f : (Fin m → ℤ) ⧸ (matrixAction A).range →+
          (Fin k → ℤ) ⧸ (matrixAction (matrixCompose A B)).range,
    ∃ g : (Fin k → ℤ) ⧸ (matrixAction (matrixCompose A B)).range →+
          (Fin k → ℤ) ⧸ (matrixAction B).range,
    ∃ _e : (((Fin k → ℤ) ⧸
          (matrixAction (matrixCompose A B)).range) ⧸ g.ker) ≃+
          (Fin k → ℤ) ⧸ (matrixAction B).range,
      Function.Injective f ∧ g.ker = f.range ∧ Function.Surjective g := by
  rw [← matrixAction_comp_range_eq_matrixCompose_range A B]
  exact matrixAction_rectangular_cokernel_shortExact_of_injective A B hB

/-- The rectangular matrix cokernel embedding has the exact preimage-of-image
criterion inherited from the abstract additive construction. -/
theorem matrixAction_rectangular_cokernel_compMap_injective_iff
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ) :
    Function.Injective
        (addCokernelCompMap (matrixAction A) (matrixAction B)) ↔
      AddSubgroup.comap (matrixAction B)
          ((matrixAction B).comp (matrixAction A)).range =
        (matrixAction A).range := by
  exact addCokernelCompMap_injective_iff
    (matrixAction A) (matrixAction B)

/-- The exact preimage-of-image criterion also has a canonical matrix-compose
presentation. -/
theorem matrixAction_rectangular_cokernel_compMap_injective_iff_matrixCompose
    {n m k : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ) :
    Function.Injective
        (addCokernelCompMap (matrixAction A) (matrixAction B)) ↔
      AddSubgroup.comap (matrixAction B)
          (matrixAction (matrixCompose A B)).range =
        (matrixAction A).range := by
  rw [← matrixAction_comp_range_eq_matrixCompose_range A B]
  exact matrixAction_rectangular_cokernel_compMap_injective_iff A B

/-! For square matrices, the winding-lattice action has a sharp determinant
criterion.  Injectivity only asks for a nonzero determinant, whereas
surjectivity over `ℤ` is equivalent to unimodularity of that determinant. -/

/-- A square integer matrix acts injectively on the winding lattice exactly
when its determinant is nonzero. -/
theorem matrixAction_injective_iff_det_ne_zero {n : ℕ}
    (A : Fin n → Fin n → ℤ) :
    Function.Injective (matrixAction A) ↔ Matrix.det A ≠ 0 := by
  let M : Matrix (Fin n) (Fin n) ℤ := A
  change Function.Injective M.mulVec ↔ Matrix.det M ≠ 0
  constructor
  · intro hinj hdet
    obtain ⟨v, hv, hz⟩ :=
      (Matrix.exists_mulVec_eq_zero_iff (M := M)).mpr hdet
    have hEq : M.mulVec v = M.mulVec 0 := by
      simpa only [Matrix.mulVec_zero] using hz
    have hv0 := hinj hEq
    exact hv (by simpa using hv0)
  · intro hdet v w hvw
    have hz : M.mulVec (v - w) = 0 := by
      rw [Matrix.mulVec_sub, hvw, sub_self]
    have hzero := Matrix.eq_zero_of_mulVec_eq_zero hdet hz
    exact sub_eq_zero.mp hzero

/-- A square integer matrix acts surjectively on the winding lattice exactly
when its determinant is a unit in `ℤ` (equivalently, `±1`). -/
theorem matrixAction_surjective_iff_isUnit_det {n : ℕ}
    (A : Fin n → Fin n → ℤ) :
    Function.Surjective (matrixAction A) ↔ IsUnit (Matrix.det A) := by
  let M : Matrix (Fin n) (Fin n) ℤ := A
  change Function.Surjective M.mulVec ↔ IsUnit (Matrix.det M)
  rw [← M.isUnit_iff_isUnit_det]
  exact Matrix.mulVec_surjective_iff_isUnit (m := Fin n) (R := ℤ)

/-! The adjugate supplies a uniform annihilator certificate for square
matrix cokernels, including singular matrices. -/

/-- The adjugate gives an explicit determinant preimage for every square
matrix action. -/
theorem matrixAction_adjugate_apply {n : ℕ} (A : Fin n → Fin n → ℤ)
    (x : Fin n → ℤ) :
    matrixAction A (Matrix.mulVec (Matrix.adjugate A) x) =
      (Matrix.det A) • x := by
  let M : Matrix (Fin n) (Fin n) ℤ := A
  change Matrix.mulVec M (Matrix.mulVec (Matrix.adjugate M) x) =
    (Matrix.det M) • x
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec]

/-- Every determinant multiple belongs to the square matrix image, with the
adjugate as an explicit preimage. -/
theorem matrixAction_det_smul_mem_range {n : ℕ} (A : Fin n → Fin n → ℤ)
    (x : Fin n → ℤ) :
    (Matrix.det A) • x ∈ (matrixAction A).range := by
  exact AddMonoidHom.mem_range.mpr ⟨Matrix.mulVec (Matrix.adjugate A) x,
    matrixAction_adjugate_apply A x⟩

/-- The determinant annihilates every class in the square lattice cokernel. -/
theorem matrixAction_cokernel_det_smul_eq_zero {n : ℕ}
    (A : Fin n → Fin n → ℤ) (x : Fin n → ℤ) :
    (Matrix.det A) • QuotientAddGroup.mk' (matrixAction A).range x = 0 := by
  rw [← (QuotientAddGroup.mk' (matrixAction A).range).map_zsmul]
  apply (QuotientAddGroup.eq_iff_sub_mem).2
  simpa using matrixAction_det_smul_mem_range A x

/-- If a square integer matrix has nonzero determinant, its winding-lattice
cokernel is finite and has cardinality `natAbs (det A)`. -/
theorem matrixAction_cokernel_card_eq_natAbs_det {n : ℕ}
    (A : Fin n → Fin n → ℤ) (hA : Matrix.det A ≠ 0) :
    Nat.card ((Fin n → ℤ) ⧸ ((matrixAction A).range.toIntSubmodule)) =
      Int.natAbs (Matrix.det A) := by
  let f := matrixAction A
  have hf : Function.Injective f :=
    (matrixAction_injective_iff_det_ne_zero A).mpr hA
  let r : (Fin n → ℤ) ≃+ f.range := AddMonoidHom.ofInjective hf
  let s : f.range ≃+ f.range.toIntSubmodule :=
    { toFun := fun z =>
        ⟨z.1, by
          change z.1 ∈ (f.range : Set (Fin n → ℤ))
          exact z.2⟩
      invFun := fun y =>
        ⟨y.1, by
          change y.1 ∈ (f.range : Set (Fin n → ℤ))
          exact y.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        intro y
        apply Subtype.ext
        rfl
      map_add' := by
        intro z w
        apply Subtype.ext
        rfl }
  let e : (Fin n → ℤ) ≃+ f.range.toIntSubmodule := r.trans s
  have hcard := Submodule.natAbs_det_equiv f.range.toIntSubmodule e
  have hlin :
      (f.range.toIntSubmodule).subtype ∘ₗ
        (e : (Fin n → ℤ) →+ f.range.toIntSubmodule).toIntLinearMap =
        Matrix.toLin' A := by
    ext z j
    rfl
  have hdet_toLin :
      LinearMap.det (Matrix.toLin' (A : Matrix (Fin n) (Fin n) ℤ)) =
        Matrix.det (A : Matrix (Fin n) (Fin n) ℤ) :=
    LinearMap.det_toLin' _
  rw [hlin, hdet_toLin] at hcard
  simpa [f] using hcard.symm

/-- The exact finite index is multiplicative under composition of
non-singular square matrix actions. -/
theorem matrixAction_cokernel_card_comp {n : ℕ}
    (A B : Fin n → Fin n → ℤ)
    (hA : Matrix.det A ≠ 0) (hB : Matrix.det B ≠ 0) :
    Nat.card ((Fin n → ℤ) ⧸
        ((matrixAction (matrixCompose A B)).range.toIntSubmodule)) =
      Int.natAbs (Matrix.det A) * Int.natAbs (Matrix.det B) := by
  rw [matrixAction_cokernel_card_eq_natAbs_det (matrixCompose A B)]
  · rw [matrixCompose_det, Int.natAbs_mul]
    exact Nat.mul_comm _ _
  · rw [matrixCompose_det]
    exact mul_ne_zero hB hA

/-- Composition induces the canonical additive map from the cokernel of `A`
to the cokernel of `B ∘ A`.  The target uses the same row-by-column
`matrixCompose` convention as the torus maps. -/
noncomputable def matrixAction_cokernel_compMap {n : ℕ}
    (A B : Fin n → Fin n → ℤ) :
    (Fin n → ℤ) ⧸ (matrixAction A).range →+
      (Fin n → ℤ) ⧸ (matrixAction (matrixCompose A B)).range := by
  let N : AddSubgroup (Fin n → ℤ) := (matrixAction A).range
  let M : AddSubgroup (Fin n → ℤ) :=
    (matrixAction (matrixCompose A B)).range
  have hNM : N ≤ AddSubgroup.comap (matrixAction B) M := by
    intro z hz
    rw [AddSubgroup.mem_comap]
    rcases (AddMonoidHom.mem_range).mp hz with ⟨w, hw⟩
    rw [AddMonoidHom.mem_range]
    refine ⟨w, ?_⟩
    rw [← hw]
    exact congrArg (fun F : (Fin n → ℤ) →+ (Fin n → ℤ) => F w)
      (matrixAction_comp_hom A B)
  exact QuotientAddGroup.map N M (matrixAction B) hNM

/-- If `B` has nonzero determinant, the composition map on additive
cokernels is injective.  This is the algebraic embedding behind the
multiplicative determinant-index law. -/
theorem matrixAction_cokernel_compMap_injective_of_det_ne_zero
    {n : ℕ} (A B : Fin n → Fin n → ℤ) (hB : Matrix.det B ≠ 0) :
    Function.Injective (matrixAction_cokernel_compMap A B) := by
  let N : AddSubgroup (Fin n → ℤ) := (matrixAction A).range
  let M : AddSubgroup (Fin n → ℤ) :=
    (matrixAction (matrixCompose A B)).range
  have hNM : N ≤ AddSubgroup.comap (matrixAction B) M := by
    intro z hz
    rw [AddSubgroup.mem_comap]
    rcases (AddMonoidHom.mem_range).mp hz with ⟨w, hw⟩
    rw [AddMonoidHom.mem_range]
    refine ⟨w, ?_⟩
    rw [← hw]
    exact congrArg (fun F : (Fin n → ℤ) →+ (Fin n → ℤ) => F w)
      (matrixAction_comp_hom A B)
  intro x y hxy
  obtain ⟨x', rfl⟩ := QuotientAddGroup.mk'_surjective N x
  obtain ⟨y', rfl⟩ := QuotientAddGroup.mk'_surjective N y
  change (QuotientAddGroup.map N M (matrixAction B) hNM)
      ((QuotientAddGroup.mk' N) x') =
    (QuotientAddGroup.map N M (matrixAction B) hNM)
      ((QuotientAddGroup.mk' N) y') at hxy
  rw [QuotientAddGroup.map_mk' N M (matrixAction B) hNM x',
    QuotientAddGroup.map_mk' N M (matrixAction B) hNM y'] at hxy
  change (x' : (Fin n → ℤ) ⧸ N) = (y' : (Fin n → ℤ) ⧸ N)
  rw [QuotientAddGroup.eq_iff_sub_mem] at hxy ⊢
  rcases hxy with ⟨z, hz⟩
  rw [AddMonoidHom.mem_range]
  refine ⟨z, ?_⟩
  have hB_inj : Function.Injective (matrixAction B) :=
    (matrixAction_injective_iff_det_ne_zero B).mpr hB
  have hzero : matrixAction B (x' - y' - matrixAction A z) = 0 := by
    rw [map_sub, map_sub]
    rw [matrixAction_comp A B z, hz]
    simp
  have hEq : x' - y' - matrixAction A z = 0 := by
    apply hB_inj
    simpa using hzero
  have hrel : x' - y' = matrixAction A z := by
    exact sub_eq_zero.mp hEq
  rw [hrel]

/-- The composition cokernel map onto the cokernel of `B` is induced by the
identity on the winding lattice. -/
noncomputable def matrixAction_cokernel_compProjection {n : ℕ}
    (A B : Fin n → Fin n → ℤ) :
    (Fin n → ℤ) ⧸ (matrixAction (matrixCompose A B)).range →+
      (Fin n → ℤ) ⧸ (matrixAction B).range := by
  let N : AddSubgroup (Fin n → ℤ) :=
    (matrixAction (matrixCompose A B)).range
  let M : AddSubgroup (Fin n → ℤ) := (matrixAction B).range
  have hNM : N ≤ AddSubgroup.comap (AddMonoidHom.id (Fin n → ℤ)) M := by
    intro z hz
    rw [AddSubgroup.mem_comap]
    rcases (AddMonoidHom.mem_range).mp hz with ⟨w, hw⟩
    rw [AddMonoidHom.mem_range]
    refine ⟨matrixAction A w, ?_⟩
    have hcomp : matrixAction (matrixCompose A B) w =
        matrixAction B (matrixAction A w) :=
      (matrixAction_comp A B w).symm
    simpa only [AddMonoidHom.id_apply] using hcomp.symm.trans hw
  exact QuotientAddGroup.map N M (AddMonoidHom.id (Fin n → ℤ)) hNM

/-- The projection from the cokernel of `B ∘ A` to the cokernel of `B` is
surjective. -/
theorem matrixAction_cokernel_compProjection_surjective {n : ℕ}
    (A B : Fin n → Fin n → ℤ) :
    Function.Surjective (matrixAction_cokernel_compProjection A B) := by
  let N : AddSubgroup (Fin n → ℤ) :=
    (matrixAction (matrixCompose A B)).range
  let M : AddSubgroup (Fin n → ℤ) := (matrixAction B).range
  have hNM : N ≤ AddSubgroup.comap (AddMonoidHom.id (Fin n → ℤ)) M := by
    intro z hz
    rw [AddSubgroup.mem_comap]
    rcases (AddMonoidHom.mem_range).mp hz with ⟨w, hw⟩
    rw [AddMonoidHom.mem_range]
    refine ⟨matrixAction A w, ?_⟩
    have hcomp : matrixAction (matrixCompose A B) w =
        matrixAction B (matrixAction A w) :=
      (matrixAction_comp A B w).symm
    simpa only [AddMonoidHom.id_apply] using hcomp.symm.trans hw
  intro y
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective M y
  refine ⟨(QuotientAddGroup.mk' N) v, ?_⟩
  change (QuotientAddGroup.map N M (AddMonoidHom.id (Fin n → ℤ)) hNM)
      ((QuotientAddGroup.mk' N) v) = (QuotientAddGroup.mk' M) v
  rw [QuotientAddGroup.map_mk' N M (AddMonoidHom.id (Fin n → ℤ)) hNM v]
  rfl

/-- The kernel of the projection onto the cokernel of `B` is exactly the
image of the composition map from the cokernel of `A`. -/
theorem matrixAction_cokernel_compProjection_ker_eq_range {n : ℕ}
    (A B : Fin n → Fin n → ℤ) :
    (matrixAction_cokernel_compProjection A B).ker =
      (matrixAction_cokernel_compMap A B).range := by
  let NA : AddSubgroup (Fin n → ℤ) := (matrixAction A).range
  let N : AddSubgroup (Fin n → ℤ) :=
    (matrixAction (matrixCompose A B)).range
  let M : AddSubgroup (Fin n → ℤ) := (matrixAction B).range
  have hNM : NA ≤ AddSubgroup.comap (matrixAction B) N := by
    intro z hz
    rw [AddSubgroup.mem_comap]
    rcases (AddMonoidHom.mem_range).mp hz with ⟨w, hw⟩
    rw [AddMonoidHom.mem_range]
    refine ⟨w, ?_⟩
    rw [← hw]
    exact congrArg (fun F : (Fin n → ℤ) →+ (Fin n → ℤ) => F w)
      (matrixAction_comp_hom A B)
  have hNP : N ≤ AddSubgroup.comap (AddMonoidHom.id (Fin n → ℤ)) M := by
    intro z hz
    rw [AddSubgroup.mem_comap]
    rcases (AddMonoidHom.mem_range).mp hz with ⟨w, hw⟩
    rw [AddMonoidHom.mem_range]
    refine ⟨matrixAction A w, ?_⟩
    have hcomp : matrixAction (matrixCompose A B) w =
        matrixAction B (matrixAction A w) :=
      (matrixAction_comp A B w).symm
    simpa only [AddMonoidHom.id_apply] using hcomp.symm.trans hw
  have hcomp :
      (matrixAction_cokernel_compProjection A B).comp
          (matrixAction_cokernel_compMap A B) = 0 := by
    apply AddMonoidHom.ext
    intro q
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective NA q
    change (QuotientAddGroup.map N M (AddMonoidHom.id (Fin n → ℤ)) hNP)
        ((QuotientAddGroup.map NA N (matrixAction B) hNM)
          ((QuotientAddGroup.mk' NA) z)) = 0
    rw [QuotientAddGroup.map_mk' NA N (matrixAction B) hNM z]
    change (QuotientAddGroup.map N M (AddMonoidHom.id (Fin n → ℤ)) hNP)
      ((QuotientAddGroup.mk' N) (matrixAction B z)) = 0
    rw [QuotientAddGroup.map_mk' N M (AddMonoidHom.id (Fin n → ℤ)) hNP]
    change (QuotientAddGroup.mk' M) (matrixAction B z) = 0
    change ((matrixAction B z : (Fin n → ℤ)) :
      (Fin n → ℤ) ⧸ M) = ((0 : (Fin n → ℤ)) : (Fin n → ℤ) ⧸ M)
    rw [QuotientAddGroup.eq_iff_sub_mem]
    simp only [sub_zero]
    exact (AddMonoidHom.mem_range).mpr ⟨z, rfl⟩
  ext q
  constructor
  · intro hq
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective N q
    change (QuotientAddGroup.map N M (AddMonoidHom.id (Fin n → ℤ)) hNP)
        ((QuotientAddGroup.mk' N) x) = 0 at hq
    rw [QuotientAddGroup.map_mk' N M (AddMonoidHom.id (Fin n → ℤ)) hNP] at hq
    change (x : (Fin n → ℤ) ⧸ M) = 0 at hq
    have hx : x ∈ M := by
      have := (QuotientAddGroup.eq_iff_sub_mem).mp hq
      simpa only [sub_zero] using this
    rcases (AddMonoidHom.mem_range).mp hx with ⟨z, hz⟩
    refine ⟨(QuotientAddGroup.mk' NA) z, ?_⟩
    change (QuotientAddGroup.map NA N (matrixAction B) hNM)
        ((QuotientAddGroup.mk' NA) z) = (QuotientAddGroup.mk' N) x
    rw [QuotientAddGroup.map_mk' NA N (matrixAction B) hNM z]
    exact congrArg (QuotientAddGroup.mk' N) hz
  · intro hq
    rcases hq with ⟨qA, rfl⟩
    change (matrixAction_cokernel_compProjection A B)
        ((matrixAction_cokernel_compMap A B) qA) = 0
    have hcomp_q := congrArg
      (fun F : ((Fin n → ℤ) ⧸ NA) →+ ((Fin n → ℤ) ⧸ M) => F qA) hcomp
    simpa only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply] using hcomp_q

/-- The lattice cokernels of a composable pair form a short exact sequence:
the composition embedding is injective when `det B ≠ 0`, its image is the
projection kernel, and the projection is surjective. -/
theorem matrixAction_cokernel_comp_shortExact_of_det_ne_zero
    {n : ℕ} (A B : Fin n → Fin n → ℤ) (hB : Matrix.det B ≠ 0) :
    Function.Injective (matrixAction_cokernel_compMap A B) ∧
      (matrixAction_cokernel_compProjection A B).ker =
        (matrixAction_cokernel_compMap A B).range ∧
      Function.Surjective (matrixAction_cokernel_compProjection A B) :=
  ⟨matrixAction_cokernel_compMap_injective_of_det_ne_zero A B hB,
    matrixAction_cokernel_compProjection_ker_eq_range A B,
    matrixAction_cokernel_compProjection_surjective A B⟩

/-- The first-isomorphism quotient of the composition cokernel sequence is
canonically the cokernel of `B`.  This packages the projection quotient as an
explicit additive equivalence, rather than only recording its kernel and
surjectivity separately. -/
noncomputable def matrixAction_cokernel_compProjection_quotientKerEquiv
    {n : ℕ} (A B : Fin n → Fin n → ℤ) :
    ((Fin n → ℤ) ⧸ (matrixAction (matrixCompose A B)).range) ⧸
        (matrixAction_cokernel_compProjection A B).ker ≃+
      (Fin n → ℤ) ⧸ (matrixAction B).range :=
  QuotientAddGroup.quotientKerEquivOfSurjective
    (matrixAction_cokernel_compProjection A B)
    (matrixAction_cokernel_compProjection_surjective A B)

@[simp] theorem matrixAction_cokernel_compProjection_quotientKerEquiv_apply_mk
    {n : ℕ} (A B : Fin n → Fin n → ℤ)
    (q : (Fin n → ℤ) ⧸ (matrixAction (matrixCompose A B)).range) :
    matrixAction_cokernel_compProjection_quotientKerEquiv A B
        (QuotientAddGroup.mk'
          (matrixAction_cokernel_compProjection A B).ker q) =
      matrixAction_cokernel_compProjection A B q := by
  exact QuotientAddGroup.kerLift_mk
    (matrixAction_cokernel_compProjection A B) q

/-- A nonzero determinant makes the winding-lattice cokernel finite. -/
theorem matrixAction_cokernel_finite {n : ℕ}
    (A : Fin n → Fin n → ℤ) (hA : Matrix.det A ≠ 0) :
    Finite ((Fin n → ℤ) ⧸ ((matrixAction A).range.toIntSubmodule)) := by
  apply Nat.finite_of_card_ne_zero
  rw [matrixAction_cokernel_card_eq_natAbs_det A hA]
  exact Int.natAbs_ne_zero.mpr hA

/-- A non-singular winding action has a full-rank image submodule. -/
theorem matrixAction_cokernel_full_rank {n : ℕ}
    (A : Fin n → Fin n → ℤ) (hA : Matrix.det A ≠ 0) :
    Module.finrank ℤ ((matrixAction A).range.toIntSubmodule) =
      Module.finrank ℤ (Fin n → ℤ) := by
  exact (Submodule.finiteQuotient_iff _).mp
    (matrixAction_cokernel_finite A hA)

/-- For a rectangular matrix, finiteness of the lattice cokernel is exactly
the full-target-rank condition. -/
theorem matrixAction_cokernel_finite_iff_full_rank
    {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    Finite ((Fin m → ℤ) ⧸ ((matrixAction A).range.toIntSubmodule)) ↔
      Module.finrank ℤ ((matrixAction A).range.toIntSubmodule) =
        Module.finrank ℤ (Fin m → ℤ) :=
  Submodule.finiteQuotient_iff _

/-- Smith normal form presents the cokernel of any rectangular matrix whose
image has full rank in the target lattice. -/
noncomputable def matrixAction_cokernel_smithEquivOfFullRank
    {n m : ℕ} (A : Fin m → Fin n → ℤ)
    (hA : Module.finrank ℤ ((matrixAction A).range.toIntSubmodule) =
      Module.finrank ℤ (Fin m → ℤ)) :
    ((Fin m → ℤ) ⧸ ((matrixAction A).range.toIntSubmodule)) ≃+
      (∀ i : Fin m, ZMod ((Submodule.smithNormalFormCoeffs
        (Pi.basisFun ℤ (Fin m)) hA i).natAbs)) :=
  Submodule.quotientEquivPiZMod (matrixAction A).range.toIntSubmodule
    (Pi.basisFun ℤ (Fin m)) hA

/-- Smith normal form exposes the winding-lattice cokernel as a product of
finite cyclic groups. -/
noncomputable def matrixAction_cokernel_smithEquivOfDetNeZero {n : ℕ}
    (A : Fin n → Fin n → ℤ) (hA : Matrix.det A ≠ 0) :
    ((Fin n → ℤ) ⧸ ((matrixAction A).range.toIntSubmodule)) ≃+
      (∀ i : Fin n, ZMod ((Submodule.smithNormalFormCoeffs
        (Pi.basisFun ℤ (Fin n)) (matrixAction_cokernel_full_rank A hA) i).natAbs)) :=
  Submodule.quotientEquivPiZMod (matrixAction A).range.toIntSubmodule
    (Pi.basisFun ℤ (Fin n)) (matrixAction_cokernel_full_rank A hA)

/-- Extend the diagonal data of a (possibly rank-deficient) Smith-normal-form
pair to every coordinate of the ambient lattice.  Coordinates outside the
embedded Smith basis receive coefficient zero; consequently their `ZMod 0`
factors record the free part of the cokernel. -/
noncomputable def smithNormalFormFactor
    {m r : ℕ} {N : Submodule ℤ (Fin m → ℤ)}
    (snf : Module.Basis.SmithNormalForm N (Fin m) r) (i : Fin m) : ℤ :=
  if h : i ∈ Set.range snf.f then snf.a (Classical.choose h) else 0

@[simp] theorem smithNormalFormFactor_apply
    {m r : ℕ} {N : Submodule ℤ (Fin m → ℤ)}
    (snf : Module.Basis.SmithNormalForm N (Fin m) r) (j : Fin r) :
    smithNormalFormFactor snf (snf.f j) = snf.a j := by
  classical
  simp only [smithNormalFormFactor, dif_pos (Set.mem_range_self j)]
  congr 1
  apply snf.f.injective
  exact Classical.choose_spec (Set.mem_range_self j)

@[simp] theorem smithNormalFormFactor_eq_zero_of_not_mem_range
    {m r : ℕ} {N : Submodule ℤ (Fin m → ℤ)}
    (snf : Module.Basis.SmithNormalForm N (Fin m) r)
    {i : Fin m} (hi : i ∉ Set.range snf.f) :
    smithNormalFormFactor snf i = 0 := by
  simp [smithNormalFormFactor, hi]

/-- In Smith coordinates, an arbitrary-rank submodule is the product of the
coordinate ideals generated by its diagonal coefficients (with zero ideals
on the complementary free coordinates). -/
theorem map_smithNormalForm_eq_pi
    {m r : ℕ} {N : Submodule ℤ (Fin m → ℤ)}
    (snf : Module.Basis.SmithNormalForm N (Fin m) r) :
    Submodule.map (snf.bM.equivFun : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℤ)) N =
      Submodule.pi Set.univ
        (fun i => Submodule.span ℤ
          ({smithNormalFormFactor snf i} : Set ℤ)) := by
  classical
  ext x
  simp only [Submodule.mem_map, Submodule.mem_pi, Set.mem_univ, forall_true_left]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨c, rfl⟩ := snf.bN.mem_submodule_iff.mp hy
    intro i
    simp only [Submodule.mem_span_singleton]
    by_cases hi : i ∈ Set.range snf.f
    · obtain ⟨j, rfl⟩ := hi
      let yN : N := ⟨c.sum fun i x => x • (snf.bN i : (Fin m → ℤ)), by
        exact hy⟩
      refine ⟨snf.bN.repr yN j, ?_⟩
      rw [smithNormalFormFactor_apply snf j]
      change snf.bN.repr yN j * snf.a j =
        snf.bM.repr (yN : (Fin m → ℤ)) (snf.f j)
      rw [snf.repr_apply_embedding_eq_repr_smul]
      simp [mul_comm]
    · refine ⟨0, ?_⟩
      simp only [smithNormalFormFactor, dif_neg hi, zero_smul]
      let yN : N := ⟨c.sum fun i x => x • (snf.bN i : (Fin m → ℤ)), hy⟩
      change (0 : ℤ) = snf.bM.repr (yN : (Fin m → ℤ)) i
      exact (snf.repr_eq_zero_of_notMem_range yN hi).symm
  · intro hx
    have hxc : ∀ j : Fin r, ∃ c : ℤ, c * snf.a j = x (snf.f j) := by
      intro j
      rcases (Submodule.mem_span_singleton.mp (hx (snf.f j))) with ⟨c, hc⟩
      exact ⟨c, by simpa [smul_eq_mul, smithNormalFormFactor_apply snf j] using hc⟩
    choose c hc using hxc
    let y : (Fin m → ℤ) :=
      ∑ j : Fin r, c j • (snf.bN j : (Fin m → ℤ))
    have hy : y ∈ N := by
      dsimp [y]
      apply Submodule.sum_mem N
      intro j hj
      exact N.smul_mem (c j) (snf.bN j).property
    refine ⟨y, hy, ?_⟩
    ext i
    by_cases hi : i ∈ Set.range snf.f
    · obtain ⟨j, rfl⟩ := hi
      let yN : N := ⟨y, hy⟩
      change snf.bM.repr (yN : (Fin m → ℤ)) (snf.f j) = x (snf.f j)
      rw [snf.repr_apply_embedding_eq_repr_smul]
      have hyrepr : snf.bN.repr yN j = c j := by
        have hy_eq : yN = ∑ x, c x • snf.bN x := by
          apply Subtype.ext
          simp [yN, y]
        rw [hy_eq, snf.bN.repr_sum_self]
      rw [map_smul]
      change snf.a j * snf.bN.repr yN j = x (snf.f j)
      rw [hyrepr]
      simpa [mul_comm] using hc j
    · change snf.bM.repr y i = x i
      have hyzero : snf.bM.repr y i = 0 :=
        snf.repr_eq_zero_of_notMem_range ⟨y, hy⟩ hi
      have hxzero : x i = 0 := by
        rcases Submodule.mem_span_singleton.mp (hx i) with ⟨c, hc⟩
        have hc' : c * smithNormalFormFactor snf i = x i := by
          simpa [smul_eq_mul] using hc
        simpa [smithNormalFormFactor, hi] using hc'.symm
      exact hyzero.trans hxzero.symm

/-- Smith coordinates give a direct membership test for an arbitrary-rank
submodule: a vector lies in the submodule exactly when every transformed
coordinate is divisible by its Smith factor.  Divisibility by zero forces the
corresponding complementary coordinate to vanish. -/
theorem submodule_mem_iff_smithNormalFormFactor_dvd
    {m r : ℕ} {N : Submodule ℤ (Fin m → ℤ)}
    (snf : Module.Basis.SmithNormalForm N (Fin m) r)
    (x : Fin m → ℤ) :
    x ∈ N ↔ ∀ i : Fin m, smithNormalFormFactor snf i ∣
      (snf.bM.equivFun x) i := by
  classical
  constructor
  · intro hx i
    have hmem : snf.bM.equivFun x ∈
        Submodule.map (snf.bM.equivFun : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℤ)) N :=
      ⟨x, hx, rfl⟩
    rw [map_smithNormalForm_eq_pi snf] at hmem
    rcases Submodule.mem_span_singleton.mp (hmem i (Set.mem_univ _)) with ⟨c, hc⟩
    refine (dvd_iff_exists_eq_mul_left).2 ⟨c, ?_⟩
    simpa [mul_comm] using hc.symm
  · intro hx
    have hmem : snf.bM.equivFun x ∈
        Submodule.pi Set.univ
          (fun i => Submodule.span ℤ ({smithNormalFormFactor snf i} : Set ℤ)) := by
      intro i _
      rcases (dvd_iff_exists_eq_mul_left).1 (hx i) with ⟨c, hc⟩
      refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
      change c * smithNormalFormFactor snf i = (snf.bM.equivFun x) i
      exact hc.symm
    have hmap : snf.bM.equivFun x ∈
        Submodule.map (snf.bM.equivFun : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℤ)) N := by
      rw [map_smithNormalForm_eq_pi snf]
      exact hmem
    rcases Submodule.mem_map.mp hmap with ⟨y, hy, hyeq⟩
    have hxy : y = x := snf.bM.equivFun.injective hyeq
    simpa [hxy] using hy

/-- A multiple of a Smith cokernel class vanishes exactly when every
transformed coordinate is divisible by the corresponding multiple of its
Smith factor.  This gives an elementwise annihilation test, including the
zero-factor equations in the rank-deficient case. -/
theorem submoduleCokernel_nsmul_mk_eq_zero_iff_smithNormalFormFactor_dvd
    {m r : ℕ} {N : Submodule ℤ (Fin m → ℤ)}
    (snf : Module.Basis.SmithNormalForm N (Fin m) r)
    (x : Fin m → ℤ) (k : ℕ) :
    k • (Submodule.Quotient.mk x : (Fin m → ℤ) ⧸ N) = 0 ↔
      ∀ i : Fin m, smithNormalFormFactor snf i ∣
        (k : ℤ) * (snf.bM.equivFun x) i := by
  change Submodule.Quotient.mk ((k : ℤ) • x) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  rw [submodule_mem_iff_smithNormalFormFactor_dvd snf]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]

/-- A proposed period `k` is divisible by the additive order of a Smith
cokernel class exactly when the corresponding coordinatewise annihilation
equations hold. -/
theorem submoduleCokernel_addOrderOf_dvd_iff_smithNormalFormFactor_dvd
    {m r : ℕ} {N : Submodule ℤ (Fin m → ℤ)}
    (snf : Module.Basis.SmithNormalForm N (Fin m) r)
    (x : Fin m → ℤ) (k : ℕ) :
    addOrderOf (Submodule.Quotient.mk x : (Fin m → ℤ) ⧸ N) ∣ k ↔
      ∀ i : Fin m, smithNormalFormFactor snf i ∣
        (k : ℤ) * (snf.bM.equivFun x) i := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero]
  exact submoduleCokernel_nsmul_mk_eq_zero_iff_smithNormalFormFactor_dvd snf x k

end FiniteTorusWinding

end

end GeometricTopology
end Path
end ComputationalPaths
