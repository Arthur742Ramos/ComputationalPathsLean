/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Algebra.HomologicalAlgebra
import ComputationalPaths.Path.Homotopy.FundamentalGroup
import ComputationalPaths.Path.Rewrite.Quot
import ComputationalPaths.Path.Rewrite.SimpleEquiv
import ComputationalPaths.Path.Rewrite.TraceCollapse
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Perm.Basic

/-!
# Hurewicz Theorem

This module develops the Hurewicz theorem entirely within the Path/Step/RwEq
framework:

1. **Loop quotient** (§1–§4): the Hurewicz map `h : π₁(A,a) → H₁(A)` from loops up to `RwEq`
   to loops up to `RwEq` and commutators.  It is a surjective homomorphism whose kernel is
   the commutator subgroup.  Both groups are trivial for every `A`, because `RwEq` relates
   any two parallel paths, so §4 holds for that reason alone.
2. **Traces** (§5): the group `TraceGroup A a` of raw loops, in which only `p⁻¹ · p` and
   `p · p⁻¹` are cancelled.  Here the Hurewicz theorem has content: the kernel of
   `traceHurewicz` is the commutator subgroup, and for `A = Bool` the map is not injective
   (`traceHurewicz_not_injective`).
3. **Second Hurewicz map** (§6): the map `h₂ : π₂ → H₂` on 2-cells.  It is constant
   (`hurewiczMap2_constant`), so this is not the higher Hurewicz theorem.
-/

namespace ComputationalPaths.Path.Homotopy.HurewiczTheorem

open ComputationalPaths
open ComputationalPaths.Path

universe u

noncomputable section

-- Use Path's LoopSpace to avoid ambiguity
/-- Raw loop type at basepoint a. -/
abbrev Loop (A : Type u) (a : A) : Type u := Path (A := A) a a

/-! ## §1  The Abelianization Relation via Computational Paths -/

/-- The commutator `[p,q] = p · q · p⁻¹ · q⁻¹` of two loops. -/
noncomputable def loopCommutator {A : Type u} {a : A}
    (p q : Loop A a) : Loop A a :=
  Path.trans (Path.trans p q) (Path.trans (Path.symm p) (Path.symm q))

/-- The abelianization relation on loops: two loops are related when they
    differ by commutators, witnessed by Step-level rewriting. -/
inductive AbelRel {A : Type u} {a : A} :
    Loop A a → Loop A a → Prop where
  | rweq  {p q : Loop A a} : RwEqProp p q → AbelRel p q
  | comm  (p q : Loop A a) :
      AbelRel (Path.trans p q) (Path.trans q p)
  | congr_left  {p q : Loop A a} (r : Loop A a) :
      AbelRel p q → AbelRel (Path.trans r p) (Path.trans r q)
  | congr_right {p q : Loop A a} (r : Loop A a) :
      AbelRel p q → AbelRel (Path.trans p r) (Path.trans q r)
  | symm  {p q : Loop A a} : AbelRel p q → AbelRel q p
  | trans {p q r : Loop A a} : AbelRel p q → AbelRel q r → AbelRel p r

theorem abelRel_refl {A : Type u} {a : A} (p : Loop A a) :
    AbelRel p p :=
  AbelRel.rweq ⟨RwEq.refl p⟩

theorem abelRel_equiv {A : Type u} {a : A} :
    Equivalence (@AbelRel A a) where
  refl := abelRel_refl
  symm := AbelRel.symm
  trans := AbelRel.trans

/-- The abelianized relation on loops, as a setoid. -/
noncomputable def abelSetoid (A : Type u) (a : A) : Setoid (Loop A a) where
  r := AbelRel
  iseqv := abelRel_equiv

/-- First homology group: loops modulo abelianization relation. -/
noncomputable def H₁ (A : Type u) (a : A) : Type u :=
  Quotient (abelSetoid A a)

/-! ## §2  The Hurewicz Map -/

/-- The Hurewicz map on `π₁(A,a)`, well-defined because RwEq ⊆ AbelRel. -/
noncomputable def hurewiczMap (A : Type u) (a : A) : π₁(A, a) → H₁ A a :=
  Quot.lift (fun p => Quotient.mk (abelSetoid A a) p)
    (by
      intro p q h
      rcases h with ⟨h⟩
      exact Quotient.sound (AbelRel.rweq ⟨h⟩))

/-! ## §3  h is a Group Homomorphism -/

/-- Multiplication on H₁ induced by Path.trans. -/
noncomputable def h1Mul {A : Type u} {a : A} :
    H₁ A a → H₁ A a → H₁ A a :=
  Quotient.lift₂
    (fun p q => Quotient.mk (abelSetoid A a) (Path.trans p q))
    (by
      intro p₁ q₁ p₂ q₂ hp hq
      apply Quotient.sound
      exact AbelRel.trans
        (AbelRel.congr_right q₁ hp)
        (AbelRel.congr_left p₂ hq))

/-- Identity element in H₁. -/
noncomputable def h1One {A : Type u} (a : A) : H₁ A a :=
  Quotient.mk (abelSetoid A a) (Path.refl a)

/-- AbelRel is congruent under Path.symm. -/
theorem abelRel_symm_congr {A : Type u} {a : A}
    {p q : Loop A a} (h : AbelRel p q) :
    AbelRel (Path.symm p) (Path.symm q) := by
  induction h with
  | rweq hrw =>
      exact AbelRel.rweq (by rcases hrw with ⟨hrw⟩; exact ⟨rweq_symm_congr hrw⟩)
  | comm p' q' =>
      -- Goal: AbelRel (symm (trans p' q')) (symm (trans q' p'))
      -- Chain: symm(p'·q') ~step q'⁻¹·p'⁻¹ ~comm p'⁻¹·q'⁻¹ ~step symm(q'·p')
      exact AbelRel.trans
        (AbelRel.rweq ⟨rweq_of_step (Step.symm_trans_congr p' q')⟩)
        (AbelRel.trans
          (AbelRel.comm (Path.symm q') (Path.symm p'))
          (AbelRel.rweq ⟨rweq_symm (rweq_of_step (Step.symm_trans_congr q' p'))⟩))
  | congr_left r' _hpq ih =>
      -- Goal: AbelRel (symm (trans r' p)) (symm (trans r' q))
      -- Chain: symm(r'·p) ~step p⁻¹·r'⁻¹ ~congr q⁻¹·r'⁻¹ ~step symm(r'·q)
      exact AbelRel.trans
        (AbelRel.rweq ⟨rweq_of_step (Step.symm_trans_congr r' _)⟩)
        (AbelRel.trans
          (AbelRel.congr_right (Path.symm r') ih)
          (AbelRel.rweq ⟨rweq_symm (rweq_of_step (Step.symm_trans_congr r' _))⟩))
  | congr_right r' _hpq ih =>
      -- Goal: AbelRel (symm (trans p r')) (symm (trans q r'))
      -- Chain: symm(p·r') ~step r'⁻¹·p⁻¹ ~congr r'⁻¹·q⁻¹ ~step symm(q·r')
      exact AbelRel.trans
        (AbelRel.rweq ⟨rweq_of_step (Step.symm_trans_congr _ r')⟩)
        (AbelRel.trans
          (AbelRel.congr_left (Path.symm r') ih)
          (AbelRel.rweq ⟨rweq_symm (rweq_of_step (Step.symm_trans_congr _ r'))⟩))
  | symm _ ih => exact AbelRel.symm ih
  | trans _ _ ih1 ih2 => exact AbelRel.trans ih1 ih2

/-- Inverse in H₁, descending Path.symm. -/
noncomputable def h1Inv {A : Type u} {a : A} :
    H₁ A a → H₁ A a :=
  Quotient.lift
    (fun p => Quotient.mk (abelSetoid A a) (Path.symm p))
    (by
      intro p q h
      exact Quotient.sound (abelRel_symm_congr h))

/-- `h(p · q) = h(p) · h(q)`. -/
theorem hurewiczMap_mul {A : Type u} {a : A}
    (x y : π₁(A, a)) :
    hurewiczMap A a (LoopQuot.comp x y) =
    h1Mul (hurewiczMap A a x) (hurewiczMap A a y) := by
  refine Quot.inductionOn x ?_
  intro p
  refine Quot.inductionOn y ?_
  intro q
  rfl

/-- Path witness for multiplicativity of the Hurewicz map. -/
noncomputable def hurewiczMap_mul_path {A : Type u} {a : A}
    (x y : π₁(A, a)) :
    Path (hurewiczMap A a (LoopQuot.comp x y))
      (h1Mul (hurewiczMap A a x) (hurewiczMap A a y)) :=
  Path.stepChain (hurewiczMap_mul x y)

/-- `h(id) = 1`. -/
theorem hurewiczMap_one {A : Type u} (a : A) :
    hurewiczMap A a LoopQuot.id = h1One a := rfl

/-- Path witness for the unit law of the Hurewicz map. -/
noncomputable def hurewiczMap_one_path {A : Type u} (a : A) :
    Path (hurewiczMap A a LoopQuot.id) (h1One a) :=
  Path.stepChain (hurewiczMap_one a)

/-- `h(x⁻¹) = h(x)⁻¹`. -/
theorem hurewiczMap_inv {A : Type u} {a : A}
    (x : π₁(A, a)) :
    hurewiczMap A a (LoopQuot.inv x) = h1Inv (hurewiczMap A a x) := by
  refine Quot.inductionOn x ?_
  intro p
  simp only [hurewiczMap, LoopQuot.inv, PathRwQuot.symm, h1Inv]
  rfl

/-- Path witness for inversion compatibility of the Hurewicz map. -/
noncomputable def hurewiczMap_inv_path {A : Type u} {a : A}
    (x : π₁(A, a)) :
    Path (hurewiczMap A a (LoopQuot.inv x)) (h1Inv (hurewiczMap A a x)) :=
  Path.stepChain (hurewiczMap_inv x)

/-- H₁ is associative, witnessed by `Step.trans_assoc`. -/
theorem h1Mul_assoc {A : Type u} {a : A}
    (x y z : H₁ A a) :
    h1Mul (h1Mul x y) z = h1Mul x (h1Mul y z) := by
  refine Quotient.inductionOn x ?_
  intro p
  refine Quotient.inductionOn y ?_
  intro q
  refine Quotient.inductionOn z ?_
  intro r
  apply Quotient.sound
  exact AbelRel.rweq ⟨rweq_of_step (Step.trans_assoc p q r)⟩

/-- Path witness for associativity on `H₁`. -/
noncomputable def h1Mul_assoc_path {A : Type u} {a : A}
    (x y z : H₁ A a) :
    Path (h1Mul (h1Mul x y) z) (h1Mul x (h1Mul y z)) :=
  Path.stepChain (h1Mul_assoc x y z)

/-- H₁ left identity via `Step.trans_refl_left`. -/
theorem h1One_mul {A : Type u} {a : A}
    (x : H₁ A a) : h1Mul (h1One a) x = x := by
  refine Quotient.inductionOn x ?_
  intro p
  apply Quotient.sound
  exact AbelRel.rweq ⟨rweq_of_step (Step.trans_refl_left p)⟩

/-- Path witness for left identity on `H₁`. -/
noncomputable def h1One_mul_path {A : Type u} {a : A}
    (x : H₁ A a) :
    Path (h1Mul (h1One a) x) x :=
  Path.stepChain (h1One_mul x)

/-- H₁ right identity via `Step.trans_refl_right`. -/
theorem h1Mul_one {A : Type u} {a : A}
    (x : H₁ A a) : h1Mul x (h1One a) = x := by
  refine Quotient.inductionOn x ?_
  intro p
  apply Quotient.sound
  exact AbelRel.rweq ⟨rweq_of_step (Step.trans_refl_right p)⟩

/-- Path witness for right identity on `H₁`. -/
noncomputable def h1Mul_one_path {A : Type u} {a : A}
    (x : H₁ A a) :
    Path (h1Mul x (h1One a)) x :=
  Path.stepChain (h1Mul_one x)

/-- H₁ left inverse via `Step.symm_trans`. -/
theorem h1Inv_mul {A : Type u} {a : A}
    (x : H₁ A a) : h1Mul (h1Inv x) x = h1One a := by
  refine Quotient.inductionOn x ?_
  intro p
  apply Quotient.sound
  exact AbelRel.rweq ⟨rweq_of_step (Step.symm_trans p)⟩

/-- Path witness for left inverses on `H₁`. -/
noncomputable def h1Inv_mul_path {A : Type u} {a : A}
    (x : H₁ A a) :
    Path (h1Mul (h1Inv x) x) (h1One a) :=
  Path.stepChain (h1Inv_mul x)

/-- H₁ right inverse via `Step.trans_symm`. -/
theorem h1Mul_inv {A : Type u} {a : A}
    (x : H₁ A a) : h1Mul x (h1Inv x) = h1One a := by
  refine Quotient.inductionOn x ?_
  intro p
  apply Quotient.sound
  exact AbelRel.rweq ⟨rweq_of_step (Step.trans_symm p)⟩

/-- Path witness for right inverses on `H₁`. -/
noncomputable def h1Mul_inv_path {A : Type u} {a : A}
    (x : H₁ A a) :
    Path (h1Mul x (h1Inv x)) (h1One a) :=
  Path.stepChain (h1Mul_inv x)

/-- H₁ is abelian: `p · q = q · p`, by `AbelRel.comm`. -/
theorem h1Mul_comm {A : Type u} {a : A}
    (x y : H₁ A a) : h1Mul x y = h1Mul y x := by
  refine Quotient.inductionOn x ?_
  intro p
  refine Quotient.inductionOn y ?_
  intro q
  exact Quotient.sound (AbelRel.comm p q)

/-- Path witness for commutativity on `H₁`. -/
noncomputable def h1Mul_comm_path {A : Type u} {a : A}
    (x y : H₁ A a) :
    Path (h1Mul x y) (h1Mul y x) :=
  Path.stepChain (h1Mul_comm x y)

/-- Bundle: H₁ is an abelian group under h1Mul. -/
structure H1GroupWitness (A : Type u) (a : A) where
  mul_assoc : ∀ x y z : H₁ A a, h1Mul (h1Mul x y) z = h1Mul x (h1Mul y z)
  one_mul   : ∀ x : H₁ A a, h1Mul (h1One a) x = x
  mul_one   : ∀ x : H₁ A a, h1Mul x (h1One a) = x
  inv_mul   : ∀ x : H₁ A a, h1Mul (h1Inv x) x = h1One a
  mul_inv   : ∀ x : H₁ A a, h1Mul x (h1Inv x) = h1One a
  mul_comm  : ∀ x y : H₁ A a, h1Mul x y = h1Mul y x

theorem h1GroupWitness (A : Type u) (a : A) : H1GroupWitness A a where
  mul_assoc := h1Mul_assoc
  one_mul   := h1One_mul
  mul_one   := h1Mul_one
  inv_mul   := h1Inv_mul
  mul_inv   := h1Mul_inv
  mul_comm  := h1Mul_comm

/-! ## §4  Hurewicz Theorem: Surjectivity and Kernel -/

/-- **Surjectivity**: every element of H₁ is the image of some element of π₁. -/
theorem hurewiczMap_surjective {A : Type u} {a : A} :
    ∀ z : H₁ A a, ∃ α : π₁(A, a), hurewiczMap A a α = z := by
  intro z
  refine Quotient.inductionOn z ?_
  intro p
  exact ⟨Quot.mk _ p, rfl⟩

/-- The commutator of two elements of π₁. -/
noncomputable def pi1Commutator {A : Type u} {a : A}
    (α β : π₁(A, a)) : π₁(A, a) :=
  LoopQuot.comp (LoopQuot.comp α β) (LoopQuot.comp (LoopQuot.inv α) (LoopQuot.inv β))

/-- A loop commutator maps to the identity in H₁.
    Core proof uses `AbelRel.comm` and Step chains
    (`Step.trans_assoc`, `Step.trans_symm`, `Step.trans_refl_left`). -/
theorem hurewicz_commutator_trivial {A : Type u} {a : A}
    (α β : π₁(A, a)) :
    hurewiczMap A a (pi1Commutator α β) = h1One a := by
  refine Quot.inductionOn α ?_
  intro p
  refine Quot.inductionOn β ?_
  intro q
  -- pi1Commutator at raw loops = loopCommutator p q
  -- = trans (trans p q) (trans (symm p) (symm q))
  -- Need to show this equals refl a in H₁
  -- First show: hurewiczMap reduces correctly
  show Quotient.mk (abelSetoid A a)
    (Path.trans (Path.trans p q) (Path.trans (Path.symm p) (Path.symm q))) =
    h1One a
  apply Quotient.sound
  -- Chain: (p·q)·(p⁻¹·q⁻¹)
  --   ~_comm  (q·p)·(p⁻¹·q⁻¹)
  --   ~_assoc q·(p·(p⁻¹·q⁻¹))
  --   ~_assoc q·((p·p⁻¹)·q⁻¹)  [reverse]
  --   ~_step  q·(refl·q⁻¹)      [trans_symm]
  --   ~_step  q·q⁻¹              [trans_refl_left]
  --   ~_step  refl                [trans_symm]
  have step1 : AbelRel (Path.trans (Path.trans p q) (Path.trans (Path.symm p) (Path.symm q)))
                       (Path.trans (Path.trans q p) (Path.trans (Path.symm p) (Path.symm q))) :=
    AbelRel.congr_right _ (AbelRel.comm p q)
  have step2 : AbelRel (Path.trans (Path.trans q p) (Path.trans (Path.symm p) (Path.symm q)))
                       (Path.trans q (Path.trans p (Path.trans (Path.symm p) (Path.symm q)))) :=
    AbelRel.rweq ⟨rweq_of_step (Step.trans_assoc q p _)⟩
  have step3 : AbelRel (Path.trans p (Path.trans (Path.symm p) (Path.symm q)))
                        (Path.trans (Path.trans p (Path.symm p)) (Path.symm q)) :=
    AbelRel.rweq ⟨rweq_symm (rweq_of_step (Step.trans_assoc p (Path.symm p) (Path.symm q)))⟩
  have step4 : AbelRel (Path.trans (Path.trans p (Path.symm p)) (Path.symm q))
                       (Path.trans (Path.refl a) (Path.symm q)) :=
    AbelRel.congr_right _ (AbelRel.rweq ⟨rweq_of_step (Step.trans_symm p)⟩)
  have step5 : AbelRel (Path.trans (Path.refl a) (Path.symm q)) (Path.symm q) :=
    AbelRel.rweq ⟨rweq_of_step (Step.trans_refl_left _)⟩
  have inner : AbelRel (Path.trans p (Path.trans (Path.symm p) (Path.symm q))) (Path.symm q) :=
    AbelRel.trans step3 (AbelRel.trans step4 step5)
  have step6 : AbelRel (Path.trans q (Path.trans p (Path.trans (Path.symm p) (Path.symm q))))
                       (Path.trans q (Path.symm q)) :=
    AbelRel.congr_left q inner
  have step7 : AbelRel (Path.trans q (Path.symm q)) (Path.refl a) :=
    AbelRel.rweq ⟨rweq_of_step (Step.trans_symm q)⟩
  exact AbelRel.trans step1 (AbelRel.trans step2 (AbelRel.trans step6 step7))

/-- Membership in the commutator subgroup. -/
inductive InCommutatorSubgroup {A : Type u} {a : A} :
    π₁(A, a) → Prop where
  | comm (α β : π₁(A, a)) :
      InCommutatorSubgroup (pi1Commutator α β)
  | mul {α β : π₁(A, a)} :
      InCommutatorSubgroup α → InCommutatorSubgroup β →
      InCommutatorSubgroup (LoopQuot.comp α β)
  | inv {α : π₁(A, a)} :
      InCommutatorSubgroup α →
      InCommutatorSubgroup (LoopQuot.inv α)
  | id : InCommutatorSubgroup LoopQuot.id
  | conj {α : π₁(A, a)} (β : π₁(A, a)) :
      InCommutatorSubgroup α →
      InCommutatorSubgroup (LoopQuot.comp (LoopQuot.comp β α) (LoopQuot.inv β))

/-- Forward: commutator subgroup elements map to 1 in H₁. -/
theorem commutator_in_kernel {A : Type u} {a : A}
    {α : π₁(A, a)} (h : InCommutatorSubgroup α) :
    hurewiczMap A a α = h1One a := by
  induction h with
  | comm α β => exact hurewicz_commutator_trivial α β
  | mul _ _ ih1 ih2 =>
      rw [hurewiczMap_mul, ih1, ih2]
      exact (h1One_mul (h1One a)).symm
  | inv _ ih =>
      rw [hurewiczMap_inv, ih]
      show h1Inv (h1One a) = h1One a
      apply Quotient.sound
      exact AbelRel.rweq ⟨rweq_of_step (Step.symm_refl (A := A) (a := a))⟩
  | id => exact hurewiczMap_one a
  | conj β _ ih =>
      rw [hurewiczMap_mul, hurewiczMap_mul, hurewiczMap_inv]
      rw [ih, h1Mul_one]
      exact h1Mul_inv (hurewiczMap A a β)

/-- Path witness that commutator-subgroup elements map to the identity in `H₁`. -/
noncomputable def commutator_in_kernel_path {A : Type u} {a : A}
    {α : π₁(A, a)} (h : InCommutatorSubgroup α) :
    Path (hurewiczMap A a α) (h1One a) :=
  Path.stepChain (commutator_in_kernel h)

/-- Backward: kernel elements are in the commutator subgroup.  In the loop quotient every
element is the identity, so the hypothesis isn't needed.  `traceHurewicz_eq_one_iff` is the
version with content. -/
theorem kernel_in_commutator {A : Type u} {a : A}
    (α : π₁(A, a))
    (_h : hurewiczMap A a α = h1One a) :
    InCommutatorSubgroup α := by
  have hα : α = LoopQuot.id :=
    Quot.inductionOn α fun p => Quot.sound ⟨QuotientPathInduction.rweqAny p (Path.refl a)⟩
  rw [hα]
  exact InCommutatorSubgroup.id

/-- **Hurewicz Theorem (First Isomorphism Form)** -/
structure HurewiczTheoremWitness (A : Type u) (a : A) where
  map : π₁(A, a) → H₁ A a
  map_mul : ∀ x y, map (LoopQuot.comp x y) = h1Mul (map x) (map y)
  surjective : ∀ z, ∃ α, map α = z
  comm_trivial : ∀ α β, map (pi1Commutator α β) = h1One a
  kernel : ∀ α, map α = h1One a ↔ InCommutatorSubgroup α
  target_abelian : ∀ x y : H₁ A a, h1Mul x y = h1Mul y x

/-- The Hurewicz theorem in dimension one. -/
noncomputable def hurewiczTheorem (A : Type u) (a : A) : HurewiczTheoremWitness A a where
  map := hurewiczMap A a
  map_mul := hurewiczMap_mul
  surjective := hurewiczMap_surjective
  comm_trivial := hurewicz_commutator_trivial
  kernel := fun α => ⟨kernel_in_commutator α, commutator_in_kernel⟩
  target_abelian := h1Mul_comm

/-! ## §5  The Hurewicz Theorem for Traces -/

/-- Cancellation of inverse traces, and nothing else. -/
inductive Cancels {A : Type u} {a : A} : Loop A a → Loop A a → Prop where
  | refl (p : Loop A a) : Cancels p p
  | symm {p q : Loop A a} : Cancels p q → Cancels q p
  | trans {p q r : Loop A a} : Cancels p q → Cancels q r → Cancels p r
  | inv_left (p : Loop A a) : Cancels (Path.trans (Path.symm p) p) (Path.refl a)
  | inv_right (p : Loop A a) : Cancels (Path.trans p (Path.symm p)) (Path.refl a)
  | congr {p p' q q' : Loop A a} :
      Cancels p p' → Cancels q q' → Cancels (Path.trans p q) (Path.trans p' q')

/-- Raw loops up to cancellation. -/
def TraceGroup (A : Type u) (a : A) : Type u := Quot (Cancels (A := A) (a := a))

/-- The class of a raw loop. -/
def TraceGroup.mk {A : Type u} {a : A} (p : Loop A a) : TraceGroup A a := Quot.mk _ p

theorem Cancels.symm_congr {A : Type u} {a : A} {p q : Loop A a} (h : Cancels p q) :
    Cancels (Path.symm p) (Path.symm q) := by
  have h₁ : Cancels (Path.trans (Path.symm p) (Path.trans q (Path.symm q)))
      (Path.trans (Path.symm p) (Path.trans p (Path.symm q))) :=
    .congr (.refl _) (.congr h.symm (.refl _))
  have h₂ : Cancels (Path.trans (Path.symm p) (Path.trans q (Path.symm q))) (Path.symm p) := by
    have := Cancels.congr (.refl (Path.symm p)) (.inv_right q)
    rwa [Path.trans_refl_right] at this
  have h₃ : Cancels (Path.trans (Path.symm p) (Path.trans p (Path.symm q))) (Path.symm q) := by
    have := Cancels.congr (.inv_left p) (.refl (Path.symm q))
    rwa [Path.trans_refl_left, Path.trans_assoc] at this
  exact h₂.symm.trans (h₁.trans h₃)

instance (A : Type u) (a : A) : Group (TraceGroup A a) where
  mul := fun x y => Quot.liftOn₂ x y (fun p q => TraceGroup.mk (Path.trans p q))
    (fun _ _ _ h => Quot.sound (.congr (.refl _) h))
    (fun _ _ _ h => Quot.sound (.congr h (.refl _)))
  one := TraceGroup.mk (Path.refl a)
  inv := fun x => Quot.liftOn x (fun p => TraceGroup.mk (Path.symm p))
    fun _ _ h => Quot.sound h.symm_congr
  mul_assoc := by
    rintro ⟨p⟩ ⟨q⟩ ⟨r⟩
    exact _root_.congrArg TraceGroup.mk (Path.trans_assoc p q r)
  one_mul := by
    rintro ⟨p⟩
    exact _root_.congrArg TraceGroup.mk (Path.trans_refl_left p)
  mul_one := by
    rintro ⟨p⟩
    exact _root_.congrArg TraceGroup.mk (Path.trans_refl_right p)
  inv_mul_cancel := by
    rintro ⟨p⟩
    exact Quot.sound (.inv_left p)

/-- First homology of the trace group. -/
abbrev TraceH₁ (A : Type u) (a : A) : Type u := Group.Abelianization (TraceGroup A a)

/-- The Hurewicz map on traces. -/
def traceHurewicz (A : Type u) (a : A) : TraceGroup A a →* TraceH₁ A a := Group.Abelianization.of

/-- The Hurewicz map on traces is surjective. -/
theorem traceHurewicz_surjective (A : Type u) (a : A) :
    Function.Surjective (traceHurewicz A a) := by
  rintro ⟨x⟩
  exact ⟨x, rfl⟩

/-- **Hurewicz theorem for traces**: the kernel is the commutator subgroup. -/
theorem traceHurewicz_eq_one_iff {A : Type u} {a : A} (x : TraceGroup A a) :
    traceHurewicz A a x = 1 ↔ x ∈ commutator (TraceGroup A a) :=
  QuotientGroup.eq_one_iff (N := commutator (TraceGroup A a)) x

/-- Two loops commute in homology, as a computational path. -/
noncomputable def traceHurewicz_comm_path {A : Type u} {a : A} (p q : Loop A a) :
    Path (traceHurewicz A a (TraceGroup.mk (Path.trans p q)))
      (traceHurewicz A a (TraceGroup.mk (Path.trans q p))) :=
  Path.stepChain (by
    show traceHurewicz A a (TraceGroup.mk p * TraceGroup.mk q) =
      traceHurewicz A a (TraceGroup.mk q * TraceGroup.mk p)
    rw [map_mul, map_mul, mul_comm])

/-- The product of a function on steps along a trace. -/
def traceValue {A : Type u} {a : A} {G : Type*} [Group G]
    (φ : ComputationalPaths.Step A → G) (p : Loop A a) : G :=
  (p.steps.map φ).prod

theorem traceValue_trans {A : Type u} {a : A} {G : Type*} [Group G]
    (φ : ComputationalPaths.Step A → G)
    (p q : Loop A a) : traceValue φ (Path.trans p q) = traceValue φ p * traceValue φ q := by
  simp [traceValue]

theorem traceValue_symm {A : Type u} {a : A} {G : Type*} [Group G]
    (φ : ComputationalPaths.Step A → G)
    (hφ : ∀ s : ComputationalPaths.Step A, φ (ComputationalPaths.Step.symm s) = (φ s)⁻¹)
    (p : Loop A a) :
    traceValue φ (Path.symm p) = (traceValue φ p)⁻¹ := by
  have h : ∀ l : List (ComputationalPaths.Step A),
      ((l.reverse.map ComputationalPaths.Step.symm).map φ).prod = ((l.map φ).prod)⁻¹ := by
    intro l
    induction l with
    | nil => simp
    | cons s l ih =>
      rw [List.reverse_cons, List.map_append, List.map_append, List.prod_append, ih,
        List.map_cons (l := l), List.prod_cons (l := l.map φ), mul_inv_rev]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hφ]
  exact h p.steps

/-- A function on steps that respects inverses gives a homomorphism on the trace group. -/
def traceHom {A : Type u} {a : A} {G : Type*} [Group G] (φ : ComputationalPaths.Step A → G)
    (hφ : ∀ s : ComputationalPaths.Step A, φ (ComputationalPaths.Step.symm s) = (φ s)⁻¹)
    : TraceGroup A a →* G where
  toFun := Quot.lift (traceValue φ) (by
    intro p q h
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | inv_left p => rw [traceValue_trans, traceValue_symm φ hφ, inv_mul_cancel]; rfl
    | inv_right p => rw [traceValue_trans, traceValue_symm φ hφ, mul_inv_cancel]; rfl
    | congr _ _ ih₁ ih₂ => rw [traceValue_trans, traceValue_trans, ih₁, ih₂])
  map_one' := rfl
  map_mul' := by
    rintro ⟨p⟩ ⟨q⟩
    exact traceValue_trans φ p q

/-- Send steps at `true` and `false` to two transpositions of three points. -/
def boolStepPerm (s : ComputationalPaths.Step Bool) : Equiv.Perm (Fin 3) :=
  if s.src then Equiv.swap 0 1 else Equiv.swap 1 2

/-- The two endpoints of a step are equal, and a transposition is its own inverse. -/
theorem boolStepPerm_symm (s : ComputationalPaths.Step Bool) :
    boolStepPerm (ComputationalPaths.Step.symm s) = (boolStepPerm s)⁻¹ := by
  obtain ⟨x, y, rfl⟩ := s
  cases x <;> rfl

/-- The one-step loop at `true` whose step is recorded at `x`. -/
def boolLoop (x : Bool) : Loop Bool true := Path.mk [ComputationalPaths.Step.mk x x rfl] rfl

/-- The loops recorded at `true` and at `false` don't commute in the trace group. -/
theorem boolLoop_not_comm :
    (TraceGroup.mk (boolLoop true) : TraceGroup Bool true) * TraceGroup.mk (boolLoop false) ≠
      TraceGroup.mk (boolLoop false) * TraceGroup.mk (boolLoop true) := by
  intro h
  have h' := _root_.congrArg (traceHom boolStepPerm boolStepPerm_symm) h
  rw [map_mul, map_mul] at h'
  have ht : ∀ x, traceHom boolStepPerm boolStepPerm_symm (TraceGroup.mk (boolLoop x)) =
      if x then Equiv.swap (0 : Fin 3) 1 else Equiv.swap 1 2 := fun x => mul_one _
  rw [ht, ht] at h'
  have h'' : Equiv.swap (0 : Fin 3) 1 (Equiv.swap 1 2 0) =
      Equiv.swap (1 : Fin 3) 2 (Equiv.swap 0 1 0) := _root_.congrArg (fun σ => σ 0) h'
  exact absurd h'' (by simp [Equiv.swap_apply_def])

/-- The Hurewicz map on traces is not injective, so its kernel isn't trivial. -/
theorem traceHurewicz_not_injective : ¬ Function.Injective (traceHurewicz Bool true) := by
  intro h
  refine boolLoop_not_comm (h ?_)
  rw [map_mul, map_mul, mul_comm]

/-! ## §6  The Second Hurewicz Map h₂ : π₂ → H₂ -/

/-- Simply connected: every loop is RwEq-equivalent to refl. -/
noncomputable def IsSimplyConnected (A : Type u) (a : A) : Prop :=
  ∀ (p : Path a a), Nonempty (RwEq p (Path.refl a))

/-- The second homotopy group π₂(A,a): 2-cells from refl to refl. -/
noncomputable def Pi2 (A : Type u) (a : A) : Type (u + 1) :=
  RwEq (Path.refl (A := A) a) (Path.refl a)

/-- The second homology group H₂(A). -/
noncomputable def H₂ (A : Type u) : Type (u + 1) := Algebra.H2 A

/-- The second Hurewicz map h₂: a 2-cell from `refl` to `refl` is a 2-cycle, and `h₂` sends it to
its class. -/
noncomputable def hurewiczMap2 {A : Type u} {a : A} :
    Pi2 A a → H₂ A :=
  fun w => Quot.mk _ ⟨Algebra.chain2 w,
    (Algebra.chainBoundary2_chain2 _).trans (sub_self _)⟩

/-- The map h₂ is constant, because `Algebra.H2 A` has one element (`Algebra.h2_eq`). -/
theorem hurewiczMap2_constant {A : Type u} {a : A} (w w' : Pi2 A a) :
    hurewiczMap2 w = hurewiczMap2 w' :=
  Algebra.h2_eq _ _

/-- A simply connected type with a map `π₂ → H₂`.  Nothing says that the map is an isomorphism,
so this is not the higher Hurewicz theorem.  The first field holds for every type, and the map in
`higherHurewicz` is constant. -/
structure HigherHurewiczWitness (A : Type u) (a : A) where
  simply_connected : IsSimplyConnected A a
  map : Pi2 A a → H₂ A

/-- The Hurewicz map in dimension two for a simply connected type. -/
noncomputable def higherHurewicz {A : Type u} {a : A}
    (hsc : IsSimplyConnected A a) : HigherHurewiczWitness A a where
  simply_connected := hsc
  map := hurewiczMap2

/-! ## §7  Comparison with HomologicalAlgebra.H1 -/

/-- Canonical map from `Algebra.H1`, the loops modulo boundaries of 2-chains, to `H₁`, the loops
modulo `AbelRel`. -/
noncomputable def algebraH1ToH1 {A : Type u} {a : A} :
    Algebra.H1 A a → H₁ A a :=
  Quot.lift
    (fun p => Quotient.mk (abelSetoid A a) p)
    (by
      intro p q _
      exact Quotient.sound (AbelRel.rweq ⟨QuotientPathInduction.rweqAny p q⟩))

/-- algebraH1ToH1 is surjective. -/
theorem algebraH1ToH1_surjective {A : Type u} {a : A} :
    ∀ z : H₁ A a, ∃ w : Algebra.H1 A a, algebraH1ToH1 w = z := by
  intro z
  refine Quotient.inductionOn z ?_
  intro p
  exact ⟨Quot.mk _ p, rfl⟩

/-- Full Hurewicz package. -/
structure HurewiczPackage (A : Type u) (a : A) where
  dim1 : HurewiczTheoremWitness A a
  h1Group : H1GroupWitness A a

/-- The Hurewicz theorem in dimension one, together with the group structure on `H1`. -/
noncomputable def hurewiczPackage (A : Type u) (a : A) : HurewiczPackage A a where
  dim1 := hurewiczTheorem A a
  h1Group := h1GroupWitness A a

end

end ComputationalPaths.Path.Homotopy.HurewiczTheorem
