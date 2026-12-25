/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Divisibility

/-!
# Uniform structures with a countable base

A uniform structure is given here by a sequence of entourages, each contained in
the earlier ones, such that every entourage contains the composite of a later one
with itself.

- Uniformly continuous maps and totally bounded sets.
- Cauchy sequences, and the completion: Cauchy sequences up to equivalence. Two
  points have the same image exactly when every entourage relates them, and a
  uniformly continuous map induces a map of completions. Completeness of the
  completion is not proved.
- The 2-adic structure on the integers, where the partial sums of
  `1 + 2 + 4 + ...` have the class of `-1`.

## References

- Bourbaki, *General Topology*, Ch. II
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace UniformPaths

open ComputationalPaths.Path

universe u v

/-! ## Entourages -/

/-- An entourage: a reflexive and symmetric relation on `A`. -/
structure PathEntourage (A : Type u) where
  /-- The entourage relation. -/
  rel : A → A → Prop
  /-- Reflexivity: every element is related to itself. -/
  refl_mem : ∀ a, rel a a
  /-- Symmetry: the relation is symmetric. -/
  symm_mem : ∀ a b, rel a b → rel b a

/-- The diagonal entourage: relates only equal elements. -/
noncomputable def diagonalEntourage (A : Type u) : PathEntourage A where
  rel := fun a b => a = b
  refl_mem := fun _ => rfl
  symm_mem := fun _ _ h => h.symm

/-- The universal entourage: relates all elements. -/
noncomputable def universalEntourage (A : Type u) : PathEntourage A where
  rel := fun _ _ => True
  refl_mem := fun _ => trivial
  symm_mem := fun _ _ _ => trivial

/-- Intersection of two entourages. -/
noncomputable def entourageInter {A : Type u} (E₁ E₂ : PathEntourage A) :
    PathEntourage A where
  rel := fun a b => E₁.rel a b ∧ E₂.rel a b
  refl_mem := fun a => ⟨E₁.refl_mem a, E₂.refl_mem a⟩
  symm_mem := fun a b ⟨h1, h2⟩ => ⟨E₁.symm_mem a b h1, E₂.symm_mem a b h2⟩

/-- The diagonal is contained in every entourage. -/
theorem diagonal_sub_entourage {A : Type u} (E : PathEntourage A)
    (a b : A) (h : a = b) : E.rel a b := by
  subst h; exact E.refl_mem a

/-- Self-composition of an entourage: relates a to c if there exists b
    with the entourage relating a to b and b to c. -/
noncomputable def entourageSelfComp {A : Type u} (E : PathEntourage A) :
    PathEntourage A where
  rel := fun a c => ∃ b, E.rel a b ∧ E.rel b c
  refl_mem := fun a => ⟨a, E.refl_mem a, E.refl_mem a⟩
  symm_mem := fun _a _c ⟨b, h1, h2⟩ =>
    ⟨b, E.symm_mem _ _ h2, E.symm_mem _ _ h1⟩

/-- An entourage is contained in its self-composition. -/
theorem entourage_sub_selfcomp {A : Type u} (E : PathEntourage A) (a b : A)
    (h : E.rel a b) :
    (entourageSelfComp E).rel a b :=
  ⟨b, h, E.refl_mem b⟩

/-! ## Uniform spaces -/

/-- A uniform structure with a countable base. -/
structure UniformPathSpace (A : Type u) where
  /-- The basic entourages. -/
  entourage : Nat → PathEntourage A
  /-- Later entourages are contained in earlier ones. -/
  mono : ∀ n m, n ≤ m → ∀ a b, (entourage m).rel a b → (entourage n).rel a b
  /-- Every entourage contains the self-composite of some entourage. -/
  comp : ∀ n, ∃ m, ∀ a c, (entourageSelfComp (entourage m)).rel a c →
    (entourage n).rel a c

/-- The discrete uniform structure. -/
noncomputable def discreteUniform (A : Type u) : UniformPathSpace A where
  entourage := fun _ => diagonalEntourage A
  mono := fun _ _ _ _ _ h => h
  comp := fun n => ⟨n, fun _ _ ⟨_, h, k⟩ => Eq.trans h k⟩

/-- The indiscrete uniform structure. -/
noncomputable def indiscreteUniform (A : Type u) : UniformPathSpace A where
  entourage := fun _ => universalEntourage A
  mono := fun _ _ _ _ _ _ => trivial
  comp := fun n => ⟨n, fun _ _ _ => trivial⟩

/-! ## Uniform Continuity -/

/-- A map f : A → B is uniformly continuous with respect to uniform structures. -/
structure UniformContinuous {A : Type u} {B : Type v}
    (UA : UniformPathSpace A) (UB : UniformPathSpace B) (f : A → B) : Prop where
  /-- For every entourage in B, there exists a finer entourage in A
      that maps into it. -/
  ucont : ∀ n, ∃ m, ∀ a₁ a₂, (UA.entourage m).rel a₁ a₂ →
    (UB.entourage n).rel (f a₁) (f a₂)

/-- The identity is uniformly continuous. -/
theorem id_uniform_continuous {A : Type u} (U : UniformPathSpace A) :
    UniformContinuous U U id :=
  ⟨fun n => ⟨n, fun _ _ h => h⟩⟩

/-- Constant maps are uniformly continuous. -/
theorem const_uniform_continuous {A : Type u} {B : Type v}
    (UA : UniformPathSpace A) (UB : UniformPathSpace B) (b : B) :
    UniformContinuous UA UB (fun _ => b) :=
  ⟨fun n => ⟨0, fun _ _ _ => (UB.entourage n).refl_mem b⟩⟩

/-- Composition preserves uniform continuity. -/
theorem comp_uniform_continuous {A : Type u} {B : Type v} {C : Type u}
    {UA : UniformPathSpace A} {UB : UniformPathSpace B} {UC : UniformPathSpace C}
    {f : A → B} {g : B → C}
    (hf : UniformContinuous UA UB f) (hg : UniformContinuous UB UC g) :
    UniformContinuous UA UC (g ∘ f) :=
  ⟨fun n => by
    obtain ⟨m, hm⟩ := hg.ucont n
    obtain ⟨k, hk⟩ := hf.ucont m
    exact ⟨k, fun a₁ a₂ h => hm _ _ (hk a₁ a₂ h)⟩⟩

/-! ## Totally Bounded Path Sets -/

/-- A subset S of A is totally bounded: for every entourage level,
    S can be covered by finitely many entourage-balls. -/
structure TotallyBounded {A : Type u} (U : UniformPathSpace A) (S : A → Prop) : Prop where
  /-- Finite cover existence. -/
  cover : ∀ n, ∃ centers : List A, ∀ a, S a →
    ∃ c, c ∈ centers ∧ (U.entourage n).rel c a

/-- The empty set is totally bounded. -/
theorem empty_totally_bounded {A : Type u} (U : UniformPathSpace A) :
    TotallyBounded U (fun _ => False) :=
  ⟨fun _ => ⟨[], fun _a h => absurd h id⟩⟩

/-- A singleton is totally bounded. -/
theorem singleton_totally_bounded {A : Type u} (U : UniformPathSpace A) (a : A) :
    TotallyBounded U (fun x => x = a) :=
  ⟨fun n => ⟨[a], fun x hx => ⟨a, by simp, hx ▸ (U.entourage n).refl_mem a⟩⟩⟩

/-! ## Cauchy sequences -/

/-- A Cauchy sequence. Despite the name this is a sequence, not a filter: with a
countable base, sequences are what the completion needs. -/
structure CauchyFilter {A : Type u} (U : UniformPathSpace A) where
  /-- The underlying sequence. -/
  seq : Nat → A
  /-- Cauchy condition. -/
  cauchy : ∀ n, ∃ N, ∀ i j, N ≤ i → N ≤ j → (U.entourage n).rel (seq i) (seq j)

/-- A constant sequence is a Cauchy filter. -/
noncomputable def constCauchyFilter {A : Type u} (U : UniformPathSpace A) (a : A) :
    CauchyFilter U where
  seq := fun _ => a
  cauchy := fun n => ⟨0, fun _ _ _ _ => (U.entourage n).refl_mem a⟩

/-- Two Cauchy sequences are equivalent when at every level their terms are
related from some index on. -/
def CauchyEquiv {A : Type u} {U : UniformPathSpace A}
    (c d : CauchyFilter U) : Prop :=
  ∀ n, ∃ N, ∀ i, N ≤ i → (U.entourage n).rel (c.seq i) (d.seq i)

/-- Equivalence of Cauchy sequences; transitivity uses `UniformPathSpace.comp`. -/
def cauchySetoid {A : Type u} (U : UniformPathSpace A) :
    Setoid (CauchyFilter U) where
  r := CauchyEquiv
  iseqv :=
    { refl := fun c n => ⟨0, fun i _ => (U.entourage n).refl_mem (c.seq i)⟩
      symm := fun h n => by
        obtain ⟨N, hN⟩ := h n
        exact ⟨N, fun i hi => (U.entourage n).symm_mem _ _ (hN i hi)⟩
      trans := fun h k n => by
        obtain ⟨m, hm⟩ := U.comp n
        obtain ⟨N, hN⟩ := h m
        obtain ⟨M, hM⟩ := k m
        exact ⟨max N M, fun i hi => hm _ _
          ⟨_, hN i (Nat.le_trans (Nat.le_max_left N M) hi),
            hM i (Nat.le_trans (Nat.le_max_right N M) hi)⟩⟩ }

/-! ## Uniform completion -/

/-- The completion: Cauchy sequences up to equivalence. -/
def UniformCompletion {A : Type u} (U : UniformPathSpace A) : Type u :=
  Quotient (cauchySetoid U)

/-- The class of a Cauchy sequence. -/
def completionMk {A : Type u} {U : UniformPathSpace A} (c : CauchyFilter U) :
    UniformCompletion U :=
  Quotient.mk (cauchySetoid U) c

/-- A point goes to the class of its constant sequence. -/
noncomputable def embedUniform {A : Type u} (U : UniformPathSpace A) (a : A) :
    UniformCompletion U :=
  completionMk (constCauchyFilter U a)

/-- Two points have the same image in the completion exactly when every
entourage relates them. -/
theorem embedUniform_eq_iff {A : Type u} (U : UniformPathSpace A) (a b : A) :
    embedUniform U a = embedUniform U b ↔ ∀ n, (U.entourage n).rel a b := by
  constructor
  · intro h n
    obtain ⟨N, hN⟩ := Quotient.exact (s := cauchySetoid U) h n
    exact hN N (Nat.le_refl N)
  · intro h
    exact Quotient.sound (s := cauchySetoid U) fun n => ⟨0, fun _ _ => h n⟩

/-- A sequence that agrees with a Cauchy sequence from some index on is Cauchy. -/
def cauchyOfEventuallyEq {A : Type u} {U : UniformPathSpace A}
    (c : CauchyFilter U) (d : Nat → A) (h : ∃ N, ∀ i, N ≤ i → d i = c.seq i) :
    CauchyFilter U where
  seq := d
  cauchy := fun n => by
    obtain ⟨N, hN⟩ := h
    obtain ⟨M, hM⟩ := c.cauchy n
    refine ⟨max N M, fun i j hi hj => ?_⟩
    rw [hN i (Nat.le_trans (Nat.le_max_left N M) hi),
      hN j (Nat.le_trans (Nat.le_max_left N M) hj)]
    exact hM i j (Nat.le_trans (Nat.le_max_right N M) hi)
      (Nat.le_trans (Nat.le_max_right N M) hj)

/-- It also has the same class. -/
noncomputable def completionMk_eventuallyEq {A : Type u} {U : UniformPathSpace A}
    (c : CauchyFilter U) (d : Nat → A) (h : ∃ N, ∀ i, N ≤ i → d i = c.seq i) :
    Path (completionMk (cauchyOfEventuallyEq c d h)) (completionMk c) :=
  Path.stepChain <| Quotient.sound (s := cauchySetoid U) fun n => by
    obtain ⟨N, hN⟩ := h
    refine ⟨N, fun i hi => ?_⟩
    change (U.entourage n).rel (d i) (c.seq i)
    rw [hN i hi]
    exact (U.entourage n).refl_mem _

/-! ## The map of completions -/

/-- A uniformly continuous map takes Cauchy sequences to Cauchy sequences. -/
def mapCauchy {A : Type u} {B : Type v} {UA : UniformPathSpace A}
    {UB : UniformPathSpace B} {f : A → B} (hf : UniformContinuous UA UB f)
    (c : CauchyFilter UA) : CauchyFilter UB where
  seq := fun i => f (c.seq i)
  cauchy := fun n => by
    obtain ⟨m, hm⟩ := hf.ucont n
    obtain ⟨N, hN⟩ := c.cauchy m
    exact ⟨N, fun i j hi hj => hm _ _ (hN i j hi hj)⟩

/-- The map of completions induced by a uniformly continuous map. -/
def completionMap {A : Type u} {B : Type v} {UA : UniformPathSpace A}
    {UB : UniformPathSpace B} {f : A → B} (hf : UniformContinuous UA UB f) :
    UniformCompletion UA → UniformCompletion UB :=
  Quotient.lift (fun c => completionMk (mapCauchy hf c)) fun c d h =>
    Quotient.sound (s := cauchySetoid UB) fun n => by
      obtain ⟨m, hm⟩ := hf.ucont n
      obtain ⟨N, hN⟩ := h m
      exact ⟨N, fun i hi => hm _ _ (hN i hi)⟩

/-! ## Uniform Equivalence -/

/-- Two uniform spaces are uniformly equivalent if there are uniformly
    continuous maps in both directions composing to the identity. -/
structure UniformEquiv {A : Type u} {B : Type v}
    (UA : UniformPathSpace A) (UB : UniformPathSpace B) where
  /-- Forward map. -/
  toFun : A → B
  /-- Inverse map. -/
  invFun : B → A
  /-- Forward is uniformly continuous. -/
  fwd_cont : UniformContinuous UA UB toFun
  /-- Inverse is uniformly continuous. -/
  inv_cont : UniformContinuous UB UA invFun
  /-- Round-trip forward. -/
  left_inv : ∀ a, invFun (toFun a) = a
  /-- Round-trip backward. -/
  right_inv : ∀ b, toFun (invFun b) = b

/-- The identity is a uniform equivalence. -/
noncomputable def idUniformEquiv {A : Type u} (U : UniformPathSpace A) :
    UniformEquiv U U where
  toFun := id
  invFun := id
  fwd_cont := id_uniform_continuous U
  inv_cont := id_uniform_continuous U
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-! ## Example: the 2-adic structure on the integers -/

/-- `a` and `b` are related at level `n` when `2 ^ n` divides `a - b`. -/
def twoAdicUniform : UniformPathSpace Int where
  entourage := fun n =>
    { rel := fun a b => (2 : Int) ^ n ∣ a - b
      refl_mem := fun a => by
        rw [Int.sub_self]
        exact Int.dvd_zero _
      symm_mem := fun a b h => by
        rw [← Int.neg_sub]
        exact Int.dvd_neg.mpr h }
  mono := fun _ _ h _ _ k => Int.dvd_trans (pow_dvd_pow 2 h) k
  comp := fun n => ⟨n, fun a c ⟨b, h, k⟩ => by
    have s := Int.dvd_add h k
    have e : a - b + (b - c) = a - c := by omega
    rwa [e] at s⟩

/-- The structure is not indiscrete. -/
theorem twoAdic_not_indiscrete : ¬ (twoAdicUniform.entourage 1).rel 0 1 := by
  change ¬ (2 : Int) ^ 1 ∣ 0 - 1
  decide

/-- Nor is it discrete: every level relates two different integers. -/
theorem twoAdic_not_discrete (n : Nat) :
    ∃ a b : Int, a ≠ b ∧ (twoAdicUniform.entourage n).rel a b := by
  refine ⟨(2 : Int) ^ n, 0, Int.ne_of_gt (Int.pow_pos (by decide)), ?_⟩
  change (2 : Int) ^ n ∣ (2 : Int) ^ n - 0
  rw [Int.sub_zero]

/-- The partial sums of `1 + 2 + 4 + ...`. -/
def twoPowSum : Nat → Int
  | 0 => 0
  | k + 1 => twoPowSum k + 2 ^ k

theorem twoPowSum_eq (k : Nat) : twoPowSum k = 2 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have double : (2 : Int) ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Int.pow_succ]
      omega
    simp only [twoPowSum, ih, double]
    omega

/-- The partial sums form a Cauchy sequence. -/
def twoPowSumCauchy : CauchyFilter twoAdicUniform where
  seq := twoPowSum
  cauchy := fun n => ⟨n, fun i j hi hj => by
    change (2 : Int) ^ n ∣ twoPowSum i - twoPowSum j
    have s := Int.dvd_sub (pow_dvd_pow (2 : Int) hi) (pow_dvd_pow (2 : Int) hj)
    have e : twoPowSum i - twoPowSum j = 2 ^ i - 2 ^ j := by
      rw [twoPowSum_eq, twoPowSum_eq]
      omega
    rwa [e]⟩

/-- In the completion, `1 + 2 + 4 + ...` is `-1`. -/
noncomputable def twoPowSum_class :
    Path (completionMk twoPowSumCauchy) (embedUniform twoAdicUniform (-1)) :=
  Path.stepChain <| Quotient.sound (s := cauchySetoid twoAdicUniform)
    fun n => ⟨n, fun i hi => by
      change (2 : Int) ^ n ∣ twoPowSum i - (-1)
      have e : twoPowSum i - (-1) = 2 ^ i := by
        rw [twoPowSum_eq]
        omega
      rw [e]
      exact pow_dvd_pow 2 hi⟩

/-- It is not the image of `0`. -/
theorem twoPowSum_class_ne_zero :
    completionMk twoPowSumCauchy ≠ embedUniform twoAdicUniform 0 := by
  intro h
  have k := (embedUniform_eq_iff twoAdicUniform (-1) 0).mp
    (twoPowSum_class.toEq.symm.trans h) 1
  change (2 : Int) ^ 1 ∣ -1 - 0 at k
  exact absurd k (by decide)

end UniformPaths
end Topology
end Path
end ComputationalPaths
