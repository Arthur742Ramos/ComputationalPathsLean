/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Topology.FiniteTorusWinding.MatrixAction

/-!
# Cokernels of integer matrices

Smith coordinates of the lattice cokernel, and the orders and exponents that they give.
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

/-- The quotient by an arbitrary-rank Smith-normal-form submodule is the
coordinatewise product of the corresponding cyclic quotients.  The zero
coefficients on complementary coordinates are retained as `ZMod 0`, so the
equivalence records the free summand as well as the torsion summands. -/
noncomputable def submoduleCokernelSmithEquiv
    {m r : ℕ} {N : Submodule ℤ (Fin m → ℤ)}
    (snf : Module.Basis.SmithNormalForm N (Fin m) r) :
    ((Fin m → ℤ) ⧸ N) ≃+ (∀ i : Fin m, ZMod (smithNormalFormFactor snf i).natAbs) := by
  let p : (Fin m) → Submodule ℤ ℤ :=
    fun i => Submodule.span ℤ ({smithNormalFormFactor snf i} : Set ℤ)
  have hmap :
      Submodule.map (snf.bM.equivFun : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℤ)) N =
        Submodule.pi Set.univ p := by
    exact map_smithNormalForm_eq_pi snf
  let qEquiv : ((Fin m → ℤ) ⧸ N) ≃ₗ[ℤ]
      ((Fin m → ℤ) ⧸ Submodule.pi Set.univ p) := by
    exact Submodule.Quotient.equiv N (Submodule.pi Set.univ p)
      snf.bM.equivFun hmap
  let piEquiv : ((Fin m → ℤ) ⧸ Submodule.pi Set.univ p) ≃ₗ[ℤ]
      (∀ i : Fin m, ℤ ⧸ p i) := Submodule.quotientPi p
  let zmodEquiv : (∀ i : Fin m, ℤ ⧸ p i) ≃+
      (∀ i : Fin m, ZMod (smithNormalFormFactor snf i).natAbs) :=
    AddEquiv.piCongrRight fun i => Int.quotientSpanEquivZMod (smithNormalFormFactor snf i)
  exact (qEquiv.toAddEquiv.trans piEquiv.toAddEquiv).trans zmodEquiv

@[simp] theorem submoduleCokernelSmithEquiv_apply_mk
    {m r : ℕ} {N : Submodule ℤ (Fin m → ℤ)}
    (snf : Module.Basis.SmithNormalForm N (Fin m) r)
    (x : Fin m → ℤ) :
    submoduleCokernelSmithEquiv snf (Submodule.Quotient.mk x) =
      fun i => Int.quotientSpanEquivZMod (smithNormalFormFactor snf i)
        (Submodule.Quotient.mk
          (p := Submodule.span ℤ ({smithNormalFormFactor snf i} : Set ℤ))
          ((snf.bM.equivFun : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℤ)) x i)) := by
  rfl

/-- The exponent of an arbitrary-rank Smith cokernel is the lcm of the
Smith-factor moduli.  A zero factor therefore forces exponent zero, recording
the presence of a free summand rather than silently discarding it. -/
theorem submoduleCokernel_exponent_eq_smithFactorLcm
    {m r : ℕ} {N : Submodule ℤ (Fin m → ℤ)}
    (snf : Module.Basis.SmithNormalForm N (Fin m) r) :
    AddMonoid.exponent ((Fin m → ℤ) ⧸ N) =
      Finset.univ.lcm (fun i : Fin m =>
        (smithNormalFormFactor snf i).natAbs) := by
  rw [AddMonoid.exponent_eq_of_addEquiv (submoduleCokernelSmithEquiv snf)]
  rw [AddMonoid.exponent_pi]
  simp only [ZMod.exponent]

/-- For a finite family of nonzero moduli, the prime-adic valuation of their
least common multiple is the pointwise supremum of the valuations. -/
theorem finsetLcm_factorization_eq_sup_of_ne_zero
    {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (h : ∀ i, a i ≠ 0) (p : ℕ) :
    (Finset.univ.lcm a).factorization p =
      Finset.univ.sup (fun i => (a i).factorization p) := by
  classical
  have hlcm (s : Finset ι) :
      (s.lcm a).factorization p =
        s.sup (fun i => (a i).factorization p) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert b s hb ih =>
        rw [Finset.lcm_insert]
        have hs0 : s.lcm a ≠ 0 := by
          intro hs
          rcases (Finset.lcm_eq_zero_iff.mp hs) with ⟨i, hi, hzero⟩
          exact h i hzero
        change (Nat.lcm (a b) (s.lcm a)).factorization p = _
        rw [Nat.factorization_lcm (h b) hs0]
        simp only [Finsupp.sup_apply, Finset.sup_insert]
        rw [ih]
  exact hlcm (Finset.univ : Finset ι)

/-- A prime divides a Smith cokernel exponent exactly when it divides at
least one Smith-factor modulus. -/
theorem submoduleCokernel_exponent_prime_dvd_iff_smithFactor
    {m r : ℕ} {N : Submodule ℤ (Fin m → ℤ)}
    (snf : Module.Basis.SmithNormalForm N (Fin m) r)
    (p : ℕ) (hp : Nat.Prime p) :
    p ∣ AddMonoid.exponent ((Fin m → ℤ) ⧸ N) ↔
      ∃ i : Fin m, p ∣ (smithNormalFormFactor snf i).natAbs := by
  rw [submoduleCokernel_exponent_eq_smithFactorLcm snf]
  have hlcm (s : Finset (Fin m)) :
      p ∣ s.lcm (fun i : Fin m =>
        (smithNormalFormFactor snf i).natAbs) ↔
        ∃ i ∈ s, p ∣ (smithNormalFormFactor snf i).natAbs := by
    induction s using Finset.induction_on with
    | empty => simp [hp.ne_one]
    | @insert a s ha ih =>
        rw [Finset.lcm_insert]
        change p ∣ Nat.lcm (smithNormalFormFactor snf a).natAbs
            (s.lcm (fun i : Fin m =>
              (smithNormalFormFactor snf i).natAbs)) ↔ _
        rw [Nat.Prime.dvd_lcm hp]
        simp only [Finset.mem_insert, exists_eq_or_imp, ih]
  simpa using hlcm (Finset.univ : Finset (Fin m))

/-- A proposed global annihilator is a multiple of the Smith exponent exactly
when it is divisible by every Smith-factor modulus. -/
theorem submoduleCokernel_exponent_dvd_iff_smithFactor_dvd
    {m r : ℕ} {N : Submodule ℤ (Fin m → ℤ)}
    (snf : Module.Basis.SmithNormalForm N (Fin m) r) (k : ℕ) :
    AddMonoid.exponent ((Fin m → ℤ) ⧸ N) ∣ k ↔
      ∀ i : Fin m, (smithNormalFormFactor snf i).natAbs ∣ k := by
  rw [submoduleCokernel_exponent_eq_smithFactorLcm snf]
  rw [Finset.lcm_dvd_iff]
  simp only [Finset.mem_univ, true_implies]

/-- The Smith cokernel has exponent one exactly when every Smith factor is a
unit, so the decomposition has no nontrivial cyclic or free coordinate. -/
theorem submoduleCokernel_exponent_eq_one_iff_smithFactor_natAbs_eq_one
    {m r : ℕ} {N : Submodule ℤ (Fin m → ℤ)}
    (snf : Module.Basis.SmithNormalForm N (Fin m) r) :
    AddMonoid.exponent ((Fin m → ℤ) ⧸ N) = 1 ↔
      ∀ i : Fin m, (smithNormalFormFactor snf i).natAbs = 1 := by
  rw [submoduleCokernel_exponent_eq_smithFactorLcm snf]
  constructor
  · intro h i
    have hi : (smithNormalFormFactor snf i).natAbs ∣
        Finset.univ.lcm (fun j : Fin m =>
          (smithNormalFormFactor snf j).natAbs) :=
      Finset.dvd_lcm (Finset.mem_univ i)
    rw [h] at hi
    exact Nat.dvd_one.mp hi
  · intro h
    apply Nat.dvd_antisymm
    · apply Finset.lcm_dvd
      intro i hi
      rw [h i]
    · exact Nat.one_dvd _

/-- The Smith cokernel has exponent zero exactly when at least one zero Smith
factor survives, equivalently when its decomposition contains a free factor. -/
theorem submoduleCokernel_exponent_eq_zero_iff_smithFreeFactor
    {m r : ℕ} {N : Submodule ℤ (Fin m → ℤ)}
    (snf : Module.Basis.SmithNormalForm N (Fin m) r) :
    AddMonoid.exponent ((Fin m → ℤ) ⧸ N) = 0 ↔
      ∃ i : Fin m, smithNormalFormFactor snf i = 0 := by
  rw [submoduleCokernel_exponent_eq_smithFactorLcm snf]
  rw [Finset.lcm_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, Int.natAbs_eq_zero]

/-- The additive order of a Smith cokernel class is exactly the lcm of the
orders of its decoded cyclic coordinates.  This remains meaningful in the
rank-deficient case because a nonzero `ZMod 0` coordinate contributes order
zero, recording the infinite-order free direction. -/
theorem submoduleCokernel_addOrderOf_mk_eq_smithCoordinateLcm
    {m r : ℕ} {N : Submodule ℤ (Fin m → ℤ)}
    (snf : Module.Basis.SmithNormalForm N (Fin m) r)
    (x : Fin m → ℤ) :
    addOrderOf (Submodule.Quotient.mk x : (Fin m → ℤ) ⧸ N) =
      Finset.univ.lcm (fun i : Fin m =>
        addOrderOf (Int.quotientSpanEquivZMod (smithNormalFormFactor snf i)
          (Submodule.Quotient.mk
            ((snf.bM.equivFun x) i)))) := by
  rw [← (submoduleCokernelSmithEquiv snf).addOrderOf_eq]
  rw [submoduleCokernelSmithEquiv_apply_mk]
  rw [Pi.addOrderOf]
  rfl

/-- The order of an integer class in a nonzero cyclic Smith factor is the
usual modulus divided by the gcd with the represented integer. -/
theorem intQuotientSpan_addOrderOf_eq_natAbs_div_gcd
    (a n : ℤ) (hn : n.natAbs ≠ 0) :
    addOrderOf (Int.quotientSpanEquivZMod n
      (Submodule.Quotient.mk (p := Submodule.span ℤ ({n} : Set ℤ)) a)) =
      n.natAbs / Nat.gcd n.natAbs a.natAbs := by
  change addOrderOf ((a : ZMod n.natAbs)) = _
  cases a with
  | ofNat a =>
      simpa using (ZMod.addOrderOf_coe a hn)
  | negSucc a =>
      rw [Int.cast_negSucc, addOrderOf_neg]
      simpa using (ZMod.addOrderOf_coe (a + 1) hn)

/-- When all Smith factors are nonzero, the additive order of a Smith
cokernel class is the lcm of the explicit modulus/gcd orders of its decoded
coordinates. -/
theorem submoduleCokernel_addOrderOf_mk_eq_smithFactorGcdLcm
    {m r : ℕ} {N : Submodule ℤ (Fin m → ℤ)}
    (snf : Module.Basis.SmithNormalForm N (Fin m) r)
    (h : ∀ i : Fin m, smithNormalFormFactor snf i ≠ 0)
    (x : Fin m → ℤ) :
    addOrderOf (Submodule.Quotient.mk x : (Fin m → ℤ) ⧸ N) =
      Finset.univ.lcm (fun i : Fin m =>
        (smithNormalFormFactor snf i).natAbs /
          Nat.gcd (smithNormalFormFactor snf i).natAbs
            ((snf.bM.equivFun x) i).natAbs) := by
  rw [submoduleCokernel_addOrderOf_mk_eq_smithCoordinateLcm]
  have hi (i : Fin m) :
      addOrderOf (Int.quotientSpanEquivZMod (smithNormalFormFactor snf i)
        (Submodule.Quotient.mk ((snf.bM.equivFun x) i))) =
        (smithNormalFormFactor snf i).natAbs /
          Nat.gcd (smithNormalFormFactor snf i).natAbs
            ((snf.bM.equivFun x) i).natAbs := by
    apply intQuotientSpan_addOrderOf_eq_natAbs_div_gcd
    exact Int.natAbs_ne_zero.mpr (h i)
  refine Finset.lcm_congr rfl ?_
  intro i _
  exact hi i

/-- An integer class has infinite additive order precisely in the free Smith
factor, and precisely when its represented integer is nonzero there. -/
theorem intQuotientSpan_addOrderOf_eq_zero_iff
    (a n : ℤ) :
    addOrderOf (Int.quotientSpanEquivZMod n
      (Submodule.Quotient.mk (p := Submodule.span ℤ ({n} : Set ℤ)) a)) = 0 ↔
      n = 0 ∧ a ≠ 0 := by
  change addOrderOf ((a : ZMod n.natAbs)) = 0 ↔ n = 0 ∧ a ≠ 0
  by_cases hn : n = 0
  · rw [hn, addOrderOf_eq_zero_iff]
    simp only [eq_self, true_and]
    constructor
    · intro hfin ha0
      apply hfin
      rw [isOfFinAddOrder_iff_nsmul_eq_zero]
      have hcast : (a : ZMod 0) = (0 : ZMod 0) := by
        rw [ha0]
        rfl
      exact ⟨1, zero_lt_one, by rw [hcast]; rfl⟩
    · intro ha0 hfin
      rcases (isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin) with ⟨k, hk, hk0⟩
      have hk0' : (k : ℤ) * a = 0 := by
        change (k : ℤ) * a = 0 at hk0
        exact hk0
      exact ha0 ((mul_eq_zero.mp hk0').resolve_left (Int.ofNat_ne_zero.mpr hk.ne'))
  · have hnabs : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
    have hfin : IsOfFinAddOrder ((a : ZMod n.natAbs)) := by
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr
        ⟨n.natAbs, Nat.pos_of_ne_zero hnabs, ?_⟩
      rw [← Nat.cast_smul_eq_nsmul (ZMod n.natAbs) n.natAbs]
      simp
    rw [addOrderOf_eq_zero_iff]
    simp [hfin, hn]

/-! In the finite-torsion regime, the class-order lcm also refines
    pointwise to the full prime-adic profile of its Smith coordinates. -/
theorem submoduleCokernel_addOrderOf_mk_factorization_eq_smithCoordinate_sup
    {m r : ℕ} {N : Submodule ℤ (Fin m → ℤ)}
    (snf : Module.Basis.SmithNormalForm N (Fin m) r)
    (h : ∀ i : Fin m, smithNormalFormFactor snf i ≠ 0)
    (x : Fin m → ℤ) (p : ℕ) :
    (addOrderOf (Submodule.Quotient.mk x : (Fin m → ℤ) ⧸ N)).factorization p =
      Finset.univ.sup (fun i : Fin m =>
        (addOrderOf (Int.quotientSpanEquivZMod (smithNormalFormFactor snf i)
          (Submodule.Quotient.mk
            ((snf.bM.equivFun x) i)))).factorization p) := by
  rw [submoduleCokernel_addOrderOf_mk_eq_smithCoordinateLcm]
  exact finsetLcm_factorization_eq_sup_of_ne_zero
    (fun i : Fin m =>
      addOrderOf (Int.quotientSpanEquivZMod (smithNormalFormFactor snf i)
        (Submodule.Quotient.mk ((snf.bM.equivFun x) i))))
    (fun i => by
      intro hi
      exact (h i) ((intQuotientSpan_addOrderOf_eq_zero_iff
        ((snf.bM.equivFun x) i) (smithNormalFormFactor snf i)).mp hi |>.1)) p

/-- An arbitrary-rank Smith cokernel class has infinite additive order exactly
when some free `ZMod 0` coordinate is nonzero.  Thus the theorem detects the
free part elementwise, not merely at the level of the whole quotient. -/
theorem submoduleCokernel_addOrderOf_mk_eq_zero_iff_smithFreeCoordinate
    {m r : ℕ} {N : Submodule ℤ (Fin m → ℤ)}
    (snf : Module.Basis.SmithNormalForm N (Fin m) r)
    (x : Fin m → ℤ) :
    addOrderOf (Submodule.Quotient.mk x : (Fin m → ℤ) ⧸ N) = 0 ↔
      ∃ i : Fin m, smithNormalFormFactor snf i = 0 ∧
        (snf.bM.equivFun x) i ≠ 0 := by
  rw [submoduleCokernel_addOrderOf_mk_eq_smithCoordinateLcm]
  rw [Finset.lcm_eq_zero_iff]
  have hcoord (i : Fin m) :
      addOrderOf (Int.quotientSpanEquivZMod (smithNormalFormFactor snf i)
        (Submodule.Quotient.mk ((snf.bM.equivFun x) i))) = 0 ↔
        smithNormalFormFactor snf i = 0 ∧
          (snf.bM.equivFun x) i ≠ 0 := by
    exact intQuotientSpan_addOrderOf_eq_zero_iff
      ((snf.bM.equivFun x) i) (smithNormalFormFactor snf i)
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨i, hcoord i |>.mp hi⟩
  · rintro ⟨i, hi, hxi⟩
    exact ⟨i, Finset.mem_univ i, hcoord i |>.mpr ⟨hi, hxi⟩⟩

/-- A Smith cokernel class has finite additive order exactly when every free
coordinate is zero.  Thus the torsion subgroup is detected coordinatewise in
the arbitrary-rank decomposition. -/
theorem submoduleCokernel_isOfFinAddOrder_iff_smithFreeCoordinate
    {m r : ℕ} {N : Submodule ℤ (Fin m → ℤ)}
    (snf : Module.Basis.SmithNormalForm N (Fin m) r)
    (x : Fin m → ℤ) :
    IsOfFinAddOrder (Submodule.Quotient.mk x : (Fin m → ℤ) ⧸ N) ↔
      ∀ i : Fin m, smithNormalFormFactor snf i = 0 →
        (snf.bM.equivFun x) i = 0 := by
  constructor
  · intro hfin i hi
    by_contra hxi
    have hz :=
      (submoduleCokernel_addOrderOf_mk_eq_zero_iff_smithFreeCoordinate snf x).mpr
        ⟨i, hi, hxi⟩
    exact (addOrderOf_eq_zero_iff.mp hz) hfin
  · intro hcoords
    rw [← addOrderOf_pos_iff, Nat.pos_iff_ne_zero]
    intro hz
    rcases (submoduleCokernel_addOrderOf_mk_eq_zero_iff_smithFreeCoordinate snf x).mp hz with
      ⟨i, hi, hxi⟩
    exact hxi (hcoords i hi)

/-! A nonzero Smith cyclic factor admits a canonical prime-power refinement
through the Chinese remainder theorem. -/

/-- The additive form of the Chinese-remainder decomposition of a nonzero
`ZMod` into its prime-power factors. -/
noncomputable def zmodPrimePowerAddEquiv (n : ℕ) (hn : n ≠ 0) :
    ZMod n ≃+ (∀ p : n.primeFactors, ZMod (p ^ (n.factorization p))) :=
  (ZMod.equivPi n hn).toAddEquiv

@[simp] theorem zmodPrimePowerAddEquiv_card (n : ℕ) (hn : n ≠ 0) :
    Nat.card (∀ p : n.primeFactors, ZMod (p ^ (n.factorization p))) = n := by
  rw [Nat.card_pi]
  simp only [Nat.card_zmod]
  exact (Nat.prod_primeFactors_coe_pow_factorization hn).symm

theorem zmodPrimePowerAddEquiv_exponent (n : ℕ) (hn : n ≠ 0) :
    AddMonoid.exponent (∀ p : n.primeFactors,
      ZMod (p ^ (n.factorization p))) = n := by
  rw [AddMonoid.exponent_eq_of_addEquiv
    (zmodPrimePowerAddEquiv n hn).symm]
  exact ZMod.exponent n

/-- Apply the prime-power refinement coordinatewise to a finite product of
nonzero cyclic `ZMod` factors. -/
noncomputable def zmodPiPrimePowerAddEquiv {ι : Type*} [Fintype ι]
    (a : ι → ℕ) (h : ∀ i, a i ≠ 0) :
    (∀ i, ZMod (a i)) ≃+
      (∀ i, ∀ p : (a i).primeFactors,
        ZMod (p ^ ((a i).factorization p))) :=
  AddEquiv.piCongrRight fun i => zmodPrimePowerAddEquiv (a i) (h i)

/-- Refine an arbitrary-rank Smith cokernel into its prime-power cyclic
factors whenever the quotient is finite (equivalently, every Smith factor is
nonzero). -/
noncomputable def submoduleCokernelSmithPrimePowerEquiv
    {m r : ℕ} {N : Submodule ℤ (Fin m → ℤ)}
    (snf : Module.Basis.SmithNormalForm N (Fin m) r)
    (h : ∀ i : Fin m, smithNormalFormFactor snf i ≠ 0) :
    ((Fin m → ℤ) ⧸ N) ≃+
      (∀ i : Fin m, ∀ p : (smithNormalFormFactor snf i).natAbs.primeFactors,
        ZMod (p ^ ((smithNormalFormFactor snf i).natAbs.factorization p))) := by
  let a : Fin m → ℕ := fun i => (smithNormalFormFactor snf i).natAbs
  have ha : ∀ i, a i ≠ 0 := fun i => Int.natAbs_ne_zero.mpr (h i)
  exact (submoduleCokernelSmithEquiv snf).trans
    (zmodPiPrimePowerAddEquiv a ha)

@[simp] theorem submoduleCokernelSmithPrimePowerEquiv_apply_mk
    {m r : ℕ} {N : Submodule ℤ (Fin m → ℤ)}
    (snf : Module.Basis.SmithNormalForm N (Fin m) r)
    (h : ∀ i : Fin m, smithNormalFormFactor snf i ≠ 0)
    (x : Fin m → ℤ) :
    submoduleCokernelSmithPrimePowerEquiv snf h (Submodule.Quotient.mk x) =
      fun i => zmodPrimePowerAddEquiv
        (smithNormalFormFactor snf i).natAbs (Int.natAbs_ne_zero.mpr (h i))
        ((submoduleCokernelSmithEquiv snf (Submodule.Quotient.mk x)) i) := by
  rfl

theorem submoduleCokernelSmithPrimePowerEquiv_card_eq_primePowerProduct
    {m r : ℕ} {N : Submodule ℤ (Fin m → ℤ)}
    (snf : Module.Basis.SmithNormalForm N (Fin m) r)
    (h : ∀ i : Fin m, smithNormalFormFactor snf i ≠ 0) :
    Nat.card ((Fin m → ℤ) ⧸ N) =
      ∏ i : Fin m, ∏ p : (smithNormalFormFactor snf i).natAbs.primeFactors,
        (p : ℕ) ^ ((smithNormalFormFactor snf i).natAbs.factorization p) := by
  rw [Nat.card_congr (submoduleCokernelSmithPrimePowerEquiv snf h).toEquiv]
  simp only [Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [Nat.card_zmod]

theorem zmodPiPrimePowerAddEquiv_exponent_eq_lcm {ι : Type*} [Fintype ι]
    (a : ι → ℕ) (h : ∀ i, a i ≠ 0) :
    AddMonoid.exponent (∀ i, ∀ p : (a i).primeFactors,
      ZMod (p ^ ((a i).factorization p))) =
      Finset.univ.lcm a := by
  rw [AddMonoid.exponent_eq_of_addEquiv
    (zmodPiPrimePowerAddEquiv a h).symm]
  rw [AddMonoid.exponent_pi]
  simp only [ZMod.exponent]

theorem submoduleCokernelSmithPrimePowerEquiv_exponent_eq_smithFactorLcm
    {m r : ℕ} {N : Submodule ℤ (Fin m → ℤ)}
    (snf : Module.Basis.SmithNormalForm N (Fin m) r)
    (h : ∀ i : Fin m, smithNormalFormFactor snf i ≠ 0) :
    AddMonoid.exponent ((Fin m → ℤ) ⧸ N) =
      Finset.univ.lcm (fun i : Fin m =>
        (smithNormalFormFactor snf i).natAbs) := by
  let a : Fin m → ℕ := fun i => (smithNormalFormFactor snf i).natAbs
  have ha : ∀ i, a i ≠ 0 := fun i => Int.natAbs_ne_zero.mpr (h i)
  rw [AddMonoid.exponent_eq_of_addEquiv
    (submoduleCokernelSmithPrimePowerEquiv snf h)]
  change AddMonoid.exponent (∀ i, ∀ p : (a i).primeFactors,
      ZMod (p ^ ((a i).factorization p))) = Finset.univ.lcm a
  exact zmodPiPrimePowerAddEquiv_exponent_eq_lcm a ha

/-- The arbitrary-rank Smith equivalence gives the exact `Nat.card` of the
cokernel, including the infinite case: a zero factor contributes the zero
cardinality of `ZMod 0`. -/
theorem submoduleCokernel_card_eq_smithNormalFormFactorProduct
    {m r : ℕ} {N : Submodule ℤ (Fin m → ℤ)}
    (snf : Module.Basis.SmithNormalForm N (Fin m) r) :
    Nat.card ((Fin m → ℤ) ⧸ N) =
      ∏ i : Fin m, (smithNormalFormFactor snf i).natAbs := by
  rw [Nat.card_congr (submoduleCokernelSmithEquiv snf).toEquiv]
  simp [Nat.card_pi, Nat.card_zmod]

/-- Smith normal form decomposes an arbitrary-rank lattice cokernel into cyclic
`ZMod` factors.  A factor with modulus zero is the free `ZMod 0` coordinate,
so this single equivalence records both torsion and free cokernel parts. -/
noncomputable def matrixAction_cokernel_smithEquiv {n m : ℕ}
    (A : Fin m → Fin n → ℤ) :
    ((Fin m → ℤ) ⧸ ((matrixAction A).range.toIntSubmodule)) ≃+
      (∀ i : Fin m, ZMod (smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i).natAbs) := by
  exact submoduleCokernelSmithEquiv
    (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
      (matrixAction A).range.toIntSubmodule).2

/-- The lattice-cokernel class order is the lcm of the additive orders of its
Smith-decoded cyclic coordinates. -/
theorem matrixAction_cokernel_addOrderOf_mk_eq_smithCoordinateLcm
    {n m : ℕ} (A : Fin m → Fin n → ℤ) (x : Fin m → ℤ) :
    addOrderOf (Submodule.Quotient.mk x :
      (Fin m → ℤ) ⧸ ((matrixAction A).range.toIntSubmodule)) =
      Finset.univ.lcm (fun i : Fin m =>
        addOrderOf ((matrixAction_cokernel_smithEquiv A)
          (Submodule.Quotient.mk x) i)) := by
  rw [← (matrixAction_cokernel_smithEquiv A).addOrderOf_eq]
  rw [Pi.addOrderOf]

/-- The exponent of an arbitrary-rank lattice cokernel is the lcm of its
Smith-factor moduli, including exponent zero when a free factor remains. -/
theorem matrixAction_cokernel_exponent_eq_smithFactorLcm
    {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    AddMonoid.exponent ((Fin m → ℤ) ⧸ ((matrixAction A).range.toIntSubmodule)) =
      Finset.univ.lcm (fun i : Fin m =>
        (smithNormalFormFactor
          (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
            (matrixAction A).range.toIntSubmodule).2 i).natAbs) := by
  exact submoduleCokernel_exponent_eq_smithFactorLcm
    (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
      (matrixAction A).range.toIntSubmodule).2

/-! The lcm identity refines pointwise to the full prime-adic valuation
    profile of the rectangular lattice cokernel. -/
theorem matrixAction_cokernel_exponent_factorization_eq_smithFactor_sup
    {n m : ℕ} (A : Fin m → Fin n → ℤ)
    (h : ∀ i : Fin m, smithNormalFormFactor
      (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
        (matrixAction A).range.toIntSubmodule).2 i ≠ 0)
    (p : ℕ) :
    (AddMonoid.exponent ((Fin m → ℤ) ⧸
      ((matrixAction A).range.toIntSubmodule))).factorization p =
      Finset.univ.sup (fun i : Fin m =>
        (smithNormalFormFactor
          (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
            (matrixAction A).range.toIntSubmodule).2 i).natAbs.factorization p) := by
  rw [matrixAction_cokernel_exponent_eq_smithFactorLcm A]
  exact finsetLcm_factorization_eq_sup_of_ne_zero
    (fun i : Fin m =>
      (smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i).natAbs)
    (fun i => Int.natAbs_ne_zero.mpr (h i)) p

/-! The rectangular lattice class-order formula has the same full p-adic
    Smith-coordinate refinement. -/
theorem matrixAction_cokernel_addOrderOf_mk_factorization_eq_smithCoordinate_sup
    {n m : ℕ} (A : Fin m → Fin n → ℤ)
    (h : ∀ i : Fin m, smithNormalFormFactor
      (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
        (matrixAction A).range.toIntSubmodule).2 i ≠ 0)
    (x : Fin m → ℤ) (p : ℕ) :
    (addOrderOf (Submodule.Quotient.mk x :
      (Fin m → ℤ) ⧸ ((matrixAction A).range.toIntSubmodule))).factorization p =
      Finset.univ.sup (fun i : Fin m =>
        (addOrderOf (Int.quotientSpanEquivZMod
          (smithNormalFormFactor
            (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
              (matrixAction A).range.toIntSubmodule).2 i)
          (Submodule.Quotient.mk
            (((Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
              (matrixAction A).range.toIntSubmodule).2.bM.equivFun x) i)))).factorization p) := by
  exact submoduleCokernel_addOrderOf_mk_factorization_eq_smithCoordinate_sup
    (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
      (matrixAction A).range.toIntSubmodule).2 h x p

/-- A prime divides a rectangular lattice cokernel exponent exactly when it
divides at least one Smith-factor modulus. -/
theorem matrixAction_cokernel_exponent_prime_dvd_iff_smithFactor
    {n m : ℕ} (A : Fin m → Fin n → ℤ) (p : ℕ) (hp : Nat.Prime p) :
    p ∣ AddMonoid.exponent
        ((Fin m → ℤ) ⧸ ((matrixAction A).range.toIntSubmodule)) ↔
      ∃ i : Fin m, p ∣ (smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i).natAbs := by
  exact submoduleCokernel_exponent_prime_dvd_iff_smithFactor
    (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
      (matrixAction A).range.toIntSubmodule).2 p hp

/-- The adjugate annihilator gives a determinant bound on the lattice-cokernel
exponent, valid even for singular square matrices. -/
theorem matrixAction_cokernel_exponent_dvd_natAbs_det {n : ℕ}
    (A : Fin n → Fin n → ℤ) :
    AddMonoid.exponent ((Fin n → ℤ) ⧸ ((matrixAction A).range.toIntSubmodule)) ∣
      (Matrix.det A).natAbs := by
  apply AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero
  intro q
  refine QuotientAddGroup.induction_on q ?_
  intro x
  apply natAbs_nsmul_eq_zero.mpr
  exact matrixAction_cokernel_det_smul_eq_zero A x

/-- Coprime determinant bounds force the exact product exponent in the
square lattice cokernel sequence. -/
theorem matrixAction_cokernel_comp_exponent_eq_mul_of_det_coprime
    {n : ℕ} (A B : Fin n → Fin n → ℤ) (hB : Matrix.det B ≠ 0)
    (hcop : Nat.Coprime (Matrix.det A).natAbs (Matrix.det B).natAbs) :
    AddMonoid.exponent
        ((Fin n → ℤ) ⧸ ((matrixAction B).comp (matrixAction A)).range) =
      AddMonoid.exponent ((Fin n → ℤ) ⧸ (matrixAction A).range) *
        AddMonoid.exponent ((Fin n → ℤ) ⧸ (matrixAction B).range) := by
  have hEA : AddMonoid.exponent ((Fin n → ℤ) ⧸
      ((matrixAction A).range.toIntSubmodule)) ∣ (Matrix.det A).natAbs :=
    matrixAction_cokernel_exponent_dvd_natAbs_det A
  have hEB : AddMonoid.exponent ((Fin n → ℤ) ⧸
      ((matrixAction B).range.toIntSubmodule)) ∣ (Matrix.det B).natAbs :=
    matrixAction_cokernel_exponent_dvd_natAbs_det B
  have hcopExp : Nat.Coprime
      (AddMonoid.exponent ((Fin n → ℤ) ⧸ (matrixAction A).range))
      (AddMonoid.exponent ((Fin n → ℤ) ⧸ (matrixAction B).range)) := by
    exact Nat.Coprime.of_dvd hEA hEB hcop
  exact matrixAction_rectangular_cokernel_exponent_eq_mul_of_coprime_of_injective
    A B ((matrixAction_injective_iff_det_ne_zero B).mpr hB) hcopExp

/-- The coprime determinant exponent product in canonical lattice
matrix-compose notation. -/
theorem matrixAction_cokernel_matrixCompose_exponent_eq_mul_of_det_coprime
    {n : ℕ} (A B : Fin n → Fin n → ℤ) (hB : Matrix.det B ≠ 0)
    (hcop : Nat.Coprime (Matrix.det A).natAbs (Matrix.det B).natAbs) :
    AddMonoid.exponent
        ((Fin n → ℤ) ⧸ (matrixAction (matrixCompose A B)).range) =
      AddMonoid.exponent ((Fin n → ℤ) ⧸ (matrixAction A).range) *
        AddMonoid.exponent ((Fin n → ℤ) ⧸ (matrixAction B).range) := by
  rw [← matrixAction_comp_range_eq_matrixCompose_range A B]
  exact matrixAction_cokernel_comp_exponent_eq_mul_of_det_coprime A B hB hcop

/-- A nonzero determinant for the second square matrix discharges the
injectivity hypothesis in the exact prime-support law. -/
theorem matrixAction_cokernel_comp_exponent_prime_dvd_iff_of_det_ne_zero
    {n : ℕ} (A B : Fin n → Fin n → ℤ) (hB : Matrix.det B ≠ 0)
    (p : ℕ) (hp : Nat.Prime p) :
    p ∣ AddMonoid.exponent
        ((Fin n → ℤ) ⧸ ((matrixAction B).comp (matrixAction A)).range) ↔
      p ∣ AddMonoid.exponent ((Fin n → ℤ) ⧸ (matrixAction A).range) ∨
        p ∣ AddMonoid.exponent ((Fin n → ℤ) ⧸ (matrixAction B).range) := by
  exact matrixAction_rectangular_cokernel_exponent_prime_dvd_iff_of_injective
    A B ((matrixAction_injective_iff_det_ne_zero B).mpr hB) p hp

/-- The determinant-based prime-support law in canonical lattice
matrix-compose notation. -/
theorem matrixAction_cokernel_matrixCompose_exponent_prime_dvd_iff_of_det_ne_zero
    {n : ℕ} (A B : Fin n → Fin n → ℤ) (hB : Matrix.det B ≠ 0)
    (p : ℕ) (hp : Nat.Prime p) :
    p ∣ AddMonoid.exponent
        ((Fin n → ℤ) ⧸ (matrixAction (matrixCompose A B)).range) ↔
      p ∣ AddMonoid.exponent ((Fin n → ℤ) ⧸ (matrixAction A).range) ∨
        p ∣ AddMonoid.exponent ((Fin n → ℤ) ⧸ (matrixAction B).range) := by
  rw [← matrixAction_comp_range_eq_matrixCompose_range A B]
  exact matrixAction_cokernel_comp_exponent_prime_dvd_iff_of_det_ne_zero
    A B hB p hp

/-- A proposed global lattice-cokernel annihilator is a multiple of its Smith
exponent exactly when every Smith-factor modulus divides it. -/
theorem matrixAction_cokernel_exponent_dvd_iff_smithFactor_dvd
    {n m : ℕ} (A : Fin m → Fin n → ℤ) (k : ℕ) :
    AddMonoid.exponent ((Fin m → ℤ) ⧸ ((matrixAction A).range.toIntSubmodule)) ∣ k ↔
      ∀ i : Fin m, (smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i).natAbs ∣ k := by
  exact submoduleCokernel_exponent_dvd_iff_smithFactor_dvd
    (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
      (matrixAction A).range.toIntSubmodule).2 k

/-- The lattice cokernel has exponent one exactly when every Smith factor has
unit absolute value. -/
theorem matrixAction_cokernel_exponent_eq_one_iff_smithFactor_natAbs_eq_one
    {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    AddMonoid.exponent ((Fin m → ℤ) ⧸ ((matrixAction A).range.toIntSubmodule)) = 1 ↔
      ∀ i : Fin m, (smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i).natAbs = 1 := by
  exact submoduleCokernel_exponent_eq_one_iff_smithFactor_natAbs_eq_one
    (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
      (matrixAction A).range.toIntSubmodule).2

/-- A rectangular lattice action is surjective exactly when its Smith factors
all have unit absolute value. -/
theorem matrixAction_surjective_iff_smithFactor_natAbs_eq_one
    {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    Function.Surjective (matrixAction A) ↔
      ∀ i : Fin m, (smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i).natAbs = 1 := by
  rw [← matrixAction_cokernel_exponent_eq_one_iff_smithFactor_natAbs_eq_one]
  constructor
  · intro hs
    apply AddMonoid.exp_eq_one_iff.mpr
    apply Submodule.Quotient.subsingleton_iff.mpr
    have hR : (matrixAction A).range = (⊤ : AddSubgroup (Fin m → ℤ)) :=
      AddMonoidHom.range_eq_top.mpr hs
    rw [hR, AddSubgroup.toIntSubmodule.map_top]
  · intro he
    have hs : Subsingleton ((Fin m → ℤ) ⧸ ((matrixAction A).range.toIntSubmodule)) :=
      AddMonoid.exp_eq_one_iff.mp he
    have hS : (matrixAction A).range.toIntSubmodule = (⊤ : Submodule ℤ (Fin m → ℤ)) :=
      Submodule.Quotient.subsingleton_iff.mp hs
    have hR : (matrixAction A).range = (⊤ : AddSubgroup (Fin m → ℤ)) := by
      apply AddSubgroup.toIntSubmodule.injective
      simpa only [AddSubgroup.toIntSubmodule.map_top] using hS
    exact AddMonoidHom.range_eq_top.mp hR

/-- The lattice cokernel has exponent zero exactly when a zero Smith factor
survives. -/
theorem matrixAction_cokernel_exponent_eq_zero_iff_smithFreeFactor
    {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    AddMonoid.exponent ((Fin m → ℤ) ⧸ ((matrixAction A).range.toIntSubmodule)) = 0 ↔
      ∃ i : Fin m, smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i = 0 := by
  exact submoduleCokernel_exponent_eq_zero_iff_smithFreeFactor
    (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
      (matrixAction A).range.toIntSubmodule).2

/-- For a finite lattice cokernel, the class order is the lcm of the explicit
Smith modulus/gcd orders of the transformed winding coordinates. -/
theorem matrixAction_cokernel_addOrderOf_mk_eq_smithFactorGcdLcm
    {n m : ℕ} (A : Fin m → Fin n → ℤ)
    (h : ∀ i : Fin m, smithNormalFormFactor
      (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
        (matrixAction A).range.toIntSubmodule).2 i ≠ 0)
    (x : Fin m → ℤ) :
    addOrderOf (Submodule.Quotient.mk x :
      (Fin m → ℤ) ⧸ ((matrixAction A).range.toIntSubmodule)) =
      Finset.univ.lcm (fun i : Fin m =>
        (smithNormalFormFactor
          (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
            (matrixAction A).range.toIntSubmodule).2 i).natAbs /
          Nat.gcd (smithNormalFormFactor
            (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
              (matrixAction A).range.toIntSubmodule).2 i).natAbs
            ((Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
              (matrixAction A).range.toIntSubmodule).2.bM.equivFun x i).natAbs) := by
  exact submoduleCokernel_addOrderOf_mk_eq_smithFactorGcdLcm
    (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
      (matrixAction A).range.toIntSubmodule).2 h x

/-- A lattice cokernel class has infinite additive order exactly when some
free Smith coordinate is nonzero. -/
theorem matrixAction_cokernel_addOrderOf_mk_eq_zero_iff_smithFreeCoordinate
    {n m : ℕ} (A : Fin m → Fin n → ℤ) (x : Fin m → ℤ) :
    addOrderOf (Submodule.Quotient.mk x :
      (Fin m → ℤ) ⧸ ((matrixAction A).range.toIntSubmodule)) = 0 ↔
      ∃ i : Fin m, smithNormalFormFactor
          (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
            (matrixAction A).range.toIntSubmodule).2 i = 0 ∧
        ((Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2.bM.equivFun x) i ≠ 0 := by
  exact submoduleCokernel_addOrderOf_mk_eq_zero_iff_smithFreeCoordinate
    (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
      (matrixAction A).range.toIntSubmodule).2 x

/-- A lattice cokernel class has finite additive order exactly when every free
Smith coordinate is zero. -/
theorem matrixAction_cokernel_isOfFinAddOrder_iff_smithFreeCoordinate
    {n m : ℕ} (A : Fin m → Fin n → ℤ) (x : Fin m → ℤ) :
    IsOfFinAddOrder (Submodule.Quotient.mk x :
      (Fin m → ℤ) ⧸ ((matrixAction A).range.toIntSubmodule)) ↔
      ∀ i : Fin m, smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i = 0 →
        ((Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2.bM.equivFun x) i = 0 := by
  exact submoduleCokernel_isOfFinAddOrder_iff_smithFreeCoordinate
    (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
      (matrixAction A).range.toIntSubmodule).2 x

/-- Refine a finite rectangular lattice cokernel into prime-power cyclic
factors whenever all of its arbitrary-rank Smith moduli are nonzero. -/
noncomputable def matrixAction_cokernel_smithPrimePowerEquiv
    {n m : ℕ} (A : Fin m → Fin n → ℤ)
    (h : ∀ i : Fin m, smithNormalFormFactor
      (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
        (matrixAction A).range.toIntSubmodule).2 i ≠ 0) :
    ((Fin m → ℤ) ⧸ ((matrixAction A).range.toIntSubmodule)) ≃+
      (∀ i : Fin m, ∀ p : (smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i).natAbs.primeFactors,
        ZMod (p ^ ((smithNormalFormFactor
          (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
            (matrixAction A).range.toIntSubmodule).2 i).natAbs.factorization p))) :=
  submoduleCokernelSmithPrimePowerEquiv
    (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
      (matrixAction A).range.toIntSubmodule).2 h

@[simp] theorem matrixAction_cokernel_smithPrimePowerEquiv_apply_mk
    {n m : ℕ} (A : Fin m → Fin n → ℤ)
    (h : ∀ i : Fin m, smithNormalFormFactor
      (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
        (matrixAction A).range.toIntSubmodule).2 i ≠ 0)
    (x : Fin m → ℤ) :
    matrixAction_cokernel_smithPrimePowerEquiv A h
        (Submodule.Quotient.mk x) =
      fun i => zmodPrimePowerAddEquiv
        (smithNormalFormFactor
          (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
            (matrixAction A).range.toIntSubmodule).2 i).natAbs
        (Int.natAbs_ne_zero.mpr (h i))
        ((submoduleCokernelSmithEquiv
          (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
            (matrixAction A).range.toIntSubmodule).2
          (Submodule.Quotient.mk x)) i) := by
  rfl

theorem matrixAction_cokernel_smithPrimePowerEquiv_card_eq_primePowerProduct
    {n m : ℕ} (A : Fin m → Fin n → ℤ)
    (h : ∀ i : Fin m, smithNormalFormFactor
      (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
        (matrixAction A).range.toIntSubmodule).2 i ≠ 0) :
    Nat.card ((Fin m → ℤ) ⧸ ((matrixAction A).range.toIntSubmodule)) =
      ∏ i : Fin m, ∏ p : (smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i).natAbs.primeFactors,
        (p : ℕ) ^ ((smithNormalFormFactor
          (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
            (matrixAction A).range.toIntSubmodule).2 i).natAbs.factorization p) := by
  exact submoduleCokernelSmithPrimePowerEquiv_card_eq_primePowerProduct
    (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
      (matrixAction A).range.toIntSubmodule).2 h

theorem matrixAction_cokernel_smithPrimePowerEquiv_exponent_eq_smithFactorLcm
    {n m : ℕ} (A : Fin m → Fin n → ℤ)
    (h : ∀ i : Fin m, smithNormalFormFactor
      (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
        (matrixAction A).range.toIntSubmodule).2 i ≠ 0) :
    AddMonoid.exponent ((Fin m → ℤ) ⧸ ((matrixAction A).range.toIntSubmodule)) =
      Finset.univ.lcm (fun i : Fin m => (smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i).natAbs) := by
  exact submoduleCokernelSmithPrimePowerEquiv_exponent_eq_smithFactorLcm
    (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
      (matrixAction A).range.toIntSubmodule).2 h

/-- A finite product of `ZMod` coordinates is finite exactly when every
modulus is nonzero.  This is the finiteness criterion that detects whether an
arbitrary-rank Smith decomposition has a free coordinate. -/
theorem finite_zmod_pi_iff {m : ℕ} (n : Fin m → ℕ) :
    Finite (∀ i, ZMod (n i)) ↔ ∀ i, n i ≠ 0 := by
  constructor
  · intro hp i
    have hi : Finite (ZMod (n i)) := by
      let : Finite (∀ j, ZMod (n j)) := hp
      apply Finite.of_injective (fun z => Function.update (fun j => 0) i z)
      intro a b hab
      have h := congrFun hab i
      simpa using h
    cases hn : n i with
    | zero =>
        rw [hn] at hi
        exact False.elim (ZMod.infinite.not_finite hi)
    | succ k => exact Nat.succ_ne_zero k
  · intro h
    let : ∀ i, Finite (ZMod (n i)) := fun i => by
      cases hn : n i with
      | zero => exact (h i hn).elim
      | succ k => infer_instance
    infer_instance

/-- A Smith cokernel is finite exactly when its additive exponent is nonzero:
the only obstruction is a surviving `ZMod 0` free factor. -/
theorem submoduleCokernel_finite_iff_exponent_ne_zero
    {m r : ℕ} {N : Submodule ℤ (Fin m → ℤ)}
    (snf : Module.Basis.SmithNormalForm N (Fin m) r) :
    Finite ((Fin m → ℤ) ⧸ N) ↔
      AddMonoid.exponent ((Fin m → ℤ) ⧸ N) ≠ 0 := by
  rw [Equiv.finite_iff (submoduleCokernelSmithEquiv snf).toEquiv]
  rw [AddMonoid.exponent_eq_of_addEquiv (submoduleCokernelSmithEquiv snf)]
  rw [AddMonoid.exponent_pi]
  simp only [ZMod.exponent]
  rw [Finset.lcm_ne_zero_iff]
  simpa only [Finset.mem_univ, true_implies] using
    (finite_zmod_pi_iff (fun j : Fin m =>
      (smithNormalFormFactor snf j).natAbs))

/-- The arbitrary-rank Smith presentation gives an exact finiteness test for
the lattice cokernel: it is finite precisely when no complementary `ZMod 0`
factor occurs. -/
theorem matrixAction_cokernel_finite_iff_smithNormalFormFactor_ne_zero
    {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    Finite ((Fin m → ℤ) ⧸ ((matrixAction A).range.toIntSubmodule)) ↔
      ∀ i : Fin m, smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i ≠ 0 := by
  refine (Equiv.finite_iff (matrixAction_cokernel_smithEquiv A).toEquiv).trans ?_
  simpa only [Int.natAbs_ne_zero] using
    (finite_zmod_pi_iff (fun i =>
      (smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i).natAbs))

/-- Combining the finite-quotient theorem with the Smith presentation yields
a direct full-rank criterion in terms of the diagonal coefficients. -/
theorem matrixAction_cokernel_full_rank_iff_smithNormalFormFactor_ne_zero
    {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    Module.finrank ℤ ((matrixAction A).range.toIntSubmodule) =
        Module.finrank ℤ (Fin m → ℤ) ↔
      ∀ i : Fin m, smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i ≠ 0 := by
  exact (matrixAction_cokernel_finite_iff_full_rank A).symm.trans
    (matrixAction_cokernel_finite_iff_smithNormalFormFactor_ne_zero A)

/-- The lattice cokernel has exponent zero exactly when the matrix image is
not full rank in the target winding lattice. -/
theorem matrixAction_cokernel_exponent_eq_zero_iff_not_full_rank
    {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    AddMonoid.exponent ((Fin m → ℤ) ⧸ ((matrixAction A).range.toIntSubmodule)) = 0 ↔
      Module.finrank ℤ ((matrixAction A).range.toIntSubmodule) ≠
        Module.finrank ℤ (Fin m → ℤ) := by
  rw [matrixAction_cokernel_exponent_eq_zero_iff_smithFreeFactor]
  constructor
  · rintro ⟨i, hi⟩ hfull
    exact ((matrixAction_cokernel_full_rank_iff_smithNormalFormFactor_ne_zero A).mp hfull i) hi
  · intro hnot
    by_contra hno
    apply hnot
    exact (matrixAction_cokernel_full_rank_iff_smithNormalFormFactor_ne_zero A).mpr
      (fun i hi => hno ⟨i, hi⟩)

/-- The lattice cokernel is finite exactly when its arbitrary-rank Smith
exponent is nonzero. -/
theorem matrixAction_cokernel_finite_iff_exponent_ne_zero
    {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    Finite ((Fin m → ℤ) ⧸ ((matrixAction A).range.toIntSubmodule)) ↔
      AddMonoid.exponent ((Fin m → ℤ) ⧸ ((matrixAction A).range.toIntSubmodule)) ≠ 0 := by
  exact submoduleCokernel_finite_iff_exponent_ne_zero
    (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
      (matrixAction A).range.toIntSubmodule).2

/-- The arbitrary-rank lattice cokernel cardinality is the product of the
Smith moduli, with the same formula remaining valid when the quotient is
infinite. -/
theorem matrixAction_cokernel_card_eq_smithNormalFormFactorProduct
    {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    Nat.card ((Fin m → ℤ) ⧸ ((matrixAction A).range.toIntSubmodule)) =
      ∏ i : Fin m, (smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i).natAbs := by
  exact submoduleCokernel_card_eq_smithNormalFormFactorProduct
    (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
      (matrixAction A).range.toIntSubmodule).2

/-- The matrix-image membership problem is decided in Smith coordinates by
coordinatewise divisibility, including the zero-factor equations in the
rank-deficient case. -/
theorem matrixAction_mem_range_iff_smithNormalFormFactor_dvd
    {n m : ℕ} (A : Fin m → Fin n → ℤ) (x : Fin m → ℤ) :
    x ∈ (matrixAction A).range.toIntSubmodule ↔
      ∀ i : Fin m, smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i ∣
        ((Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2.bM.equivFun x) i := by
  exact submodule_mem_iff_smithNormalFormFactor_dvd
    (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
      (matrixAction A).range.toIntSubmodule).2 x

/-- A multiple of a lattice cokernel class vanishes exactly when its Smith
coordinates satisfy the corresponding coordinatewise divisibility equations. -/
theorem matrixAction_cokernel_nsmul_mk_eq_zero_iff_smithNormalFormFactor_dvd
    {n m : ℕ} (A : Fin m → Fin n → ℤ) (x : Fin m → ℤ) (k : ℕ) :
    k • (Submodule.Quotient.mk x :
      (Fin m → ℤ) ⧸ ((matrixAction A).range.toIntSubmodule)) = 0 ↔
      ∀ i : Fin m, smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i ∣
        (k : ℤ) * ((Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2.bM.equivFun x) i := by
  exact submoduleCokernel_nsmul_mk_eq_zero_iff_smithNormalFormFactor_dvd
    (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
      (matrixAction A).range.toIntSubmodule).2 x k

/-- A proposed period `k` is divisible by the additive order of a lattice
cokernel class exactly when its Smith-coordinate annihilation equations hold. -/
theorem matrixAction_cokernel_addOrderOf_dvd_iff_smithNormalFormFactor_dvd
    {n m : ℕ} (A : Fin m → Fin n → ℤ) (x : Fin m → ℤ) (k : ℕ) :
    addOrderOf (Submodule.Quotient.mk x :
      (Fin m → ℤ) ⧸ ((matrixAction A).range.toIntSubmodule)) ∣ k ↔
      ∀ i : Fin m, smithNormalFormFactor
        (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2 i ∣
        (k : ℤ) * ((Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m))
          (matrixAction A).range.toIntSubmodule).2.bM.equivFun x) i := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero]
  exact matrixAction_cokernel_nsmul_mk_eq_zero_iff_smithNormalFormFactor_dvd A x k

/-- Under full target rank, the Smith factors give the exact cardinality of
the lattice cokernel as their product of moduli. -/
theorem matrixAction_cokernel_card_eq_smithNormalFormProduct
    {n m : ℕ} (A : Fin m → Fin n → ℤ)
    (hA : Module.finrank ℤ ((matrixAction A).range.toIntSubmodule) =
      Module.finrank ℤ (Fin m → ℤ)) :
    Nat.card ((Fin m → ℤ) ⧸ ((matrixAction A).range.toIntSubmodule)) =
      ∏ i : Fin m, (Submodule.smithNormalFormCoeffs
        (Pi.basisFun ℤ (Fin m)) hA i).natAbs := by
  rw [Nat.card_congr (matrixAction_cokernel_smithEquivOfFullRank A hA).toEquiv]
  simp [Nat.card_pi, Nat.card_zmod]

/-- In the square nonsingular case, the product of the Smith moduli is the
determinant index.  This is the arithmetic compatibility between the
invariant-factor and determinant cardinality certificates. -/
theorem matrixAction_smithNormalFormProduct_eq_natAbs_det {n : ℕ}
    (A : Fin n → Fin n → ℤ) (hA : Matrix.det A ≠ 0) :
    ∏ i : Fin n, (Submodule.smithNormalFormCoeffs
      (Pi.basisFun ℤ (Fin n)) (matrixAction_cokernel_full_rank A hA) i).natAbs =
      Int.natAbs (Matrix.det A) := by
  rw [← matrixAction_cokernel_card_eq_smithNormalFormProduct A
    (matrixAction_cokernel_full_rank A hA)]
  exact matrixAction_cokernel_card_eq_natAbs_det A hA

/-- The matrix action is continuous for the product topologies on the
integer lattices. -/
noncomputable def matrixActionContinuous {n m : ℕ}
    (A : Fin m → Fin n → ℤ) :
    (Fin n → ℤ) →ₜ+ (Fin m → ℤ) where
  toAddMonoidHom := matrixAction A
  continuous_toFun := by
    apply continuous_pi
    intro j
    exact continuous_finsetSum Finset.univ (fun i _ =>
      (continuous_const.mul (continuous_apply i)))

/-- Continuous matrix actions satisfy the same composition law. -/
theorem matrixActionContinuous_comp {n m k : ℕ}
    (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ) :
    matrixActionContinuous (matrixCompose A B) =
      (matrixActionContinuous B).comp (matrixActionContinuous A) := by
  ext z l
  change matrixAction (matrixCompose A B) z l =
    matrixAction B (matrixAction A z) l
  exact congrFun (matrixAction_comp A B z).symm l

/-- The continuous identity matrix action is the identity morphism. -/
theorem matrixActionContinuous_id (n : ℕ) :
    matrixActionContinuous (matrixIdentity n) =
      ContinuousAddMonoidHom.id (Fin n → ℤ) := by
  ext z i
  change matrixAction (matrixIdentity n) z i = z i
  exact congrFun (matrixAction_id n z) i

lemma matrixSum_zsmul {α G : Type*} [AddCommGroup G]
    (s : Finset α) (a : α → ℤ) (x : G) :
    (∑ i ∈ s, a i) • x = ∑ i ∈ s, a i • x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, add_zsmul, ih]

/-- Matrix maps compose contravariantly on finite tori. -/
lemma matrixMap_comp {n m k : ℕ}
    (A : Fin m → Fin n → ℤ) (B : Fin k → Fin m → ℤ) :
    (matrixMap B).comp (matrixMap A) = matrixMap (matrixCompose A B) := by
  ext x l
  change (∑ j : Fin m, B l j • (∑ i : Fin n, A j i • x i)) =
    ∑ i : Fin n, (∑ j : Fin m, B l j * A j i) • x i
  rw [show (∑ j : Fin m, B l j • (∑ i : Fin n, A j i • x i)) =
      ∑ j : Fin m, ∑ i : Fin n, B l j • (A j i • x i) by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.smul_sum]]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [matrixSum_zsmul]
  apply Finset.sum_congr rfl
  intro j _
  simp [mul_zsmul]

/-- The identity matrix map is the identity continuous map. -/
lemma matrixMap_id (n : ℕ) :
    matrixMap (matrixIdentity n) = ContinuousMap.id (Carrier n) := by
  ext x i
  change (∑ j : Fin n, (if i = j then 1 else 0) • x j) = x i
  simp

/-- Matrix maps preserve the canonical zero basepoint. -/
lemma matrixMap_base {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    matrixMap A (base n) = base m := by
  funext j
  simp [matrixMap, base]

end FiniteTorusWinding

end

end GeometricTopology
end Path
end ComputationalPaths
