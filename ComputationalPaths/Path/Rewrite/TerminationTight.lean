/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import ComputationalPaths.Path.Rewrite.GroupoidTRS
import Mathlib.Tactic.Linarith

/-!
# The termination measure of the groupoid rules: smaller weights and chain reductions

`GroupoidTRS.lean` proves termination of the rules `Step` by the pair `(weight, leftWeight)`.
This file says how far the coefficients of `weight` are forced, and how long reductions by
associativity can be.

## Main results

- `smallWeight_lex_decrease`: `weight` is not minimal.  With `symm e ↦ 2w`,
  `trans ↦ w₁ + w₂ + 1` and atoms and `refl` of weight `1`, the pair still decreases at every
  step.
- `candWeight_symm_trans_congr_iff`: with `symm e ↦ 2w + s` and `trans ↦ w₁ + w₂ + t`, the
  rule `(p·q)⁻¹ → q⁻¹·p⁻¹` decreases the weight exactly if `s < t`.
- `weight_coeff_minimal_symm_mul`: with `symm e ↦ w + s` and a positive coefficient of
  `trans`, that rule never decreases the weight.
- `assoc_reduction_leftChain`: the left chain with `n + 1` atoms reduces to the right chain in
  `assocSteps n` associativity steps, innermost first; `2 * assocSteps n + n = n * n`
  (`assocSteps_formula`).
- `short_reduction_leftChain`: for `n + 2` atoms, `n` steps at the root are enough.
- `weightKeeping_le_size_sq`: a reduction by steps that keep `weight` has at most `size²`
  steps.  So the longest associativity reductions are quadratic in the size.

## References

- Baader and Nipkow, "Term Rewriting and All That", chapter 5
-/

namespace ComputationalPaths.Path.Rewrite.GroupoidTRS

open Expr

/-! ## Polynomial weights -/

/-- A candidate weight function parameterized by coefficients. -/
@[simp] noncomputable def candWeight (symmMul symmAdd transMul transAdd atomW reflW : Nat)
    : Expr → Nat
  | .atom _ => atomW
  | .refl => reflW
  | .symm e => symmMul * candWeight symmMul symmAdd transMul transAdd atomW reflW e + symmAdd
  | .trans e₁ e₂ =>
      transMul * (candWeight symmMul symmAdd transMul transAdd atomW reflW e₁ +
                  candWeight symmMul symmAdd transMul transAdd atomW reflW e₂) + transAdd

/-- The weight of `GroupoidTRS.lean` is one of the candidates. -/
theorem weight_eq_candWeight (e : Expr) : e.weight = candWeight 2 1 1 2 4 4 e := by
  induction e with
  | atom _ => simp [weight]
  | refl => simp [weight]
  | symm e ih => simp [weight, ih]
  | trans e₁ e₂ ih₁ ih₂ => simp [weight, ih₁, ih₂]

/-- With `symmMul = 1` the rule `(p·q)⁻¹ → q⁻¹·p⁻¹` never decreases the weight, as long as
the coefficient of `trans` is positive. -/
theorem weight_coeff_minimal_symm_mul (symmAdd transMul transAdd atomW reflW : Nat)
    (h : 1 ≤ transMul) (p q : Expr) :
    ¬ candWeight 1 symmAdd transMul transAdd atomW reflW (.trans (.symm q) (.symm p)) <
      candWeight 1 symmAdd transMul transAdd atomW reflW (.symm (.trans p q)) := by
  simp only [candWeight, Nat.one_mul, Nat.not_lt]
  nlinarith

/-- With `symmMul = 2` and `transMul = 1` the same rule decreases the weight exactly if
`symmAdd < transAdd`. -/
theorem candWeight_symm_trans_congr_iff (symmAdd transAdd atomW reflW : Nat) (p q : Expr) :
    candWeight 2 symmAdd 1 transAdd atomW reflW (.trans (.symm q) (.symm p)) <
        candWeight 2 symmAdd 1 transAdd atomW reflW (.symm (.trans p q)) ↔
      symmAdd < transAdd := by
  simp only [candWeight]
  omega

/-! ## The weight of `GroupoidTRS.lean` is not minimal -/

/-- The smaller weight: `symm` doubles, `trans` adds one, leaves weigh one. -/
noncomputable abbrev smallWeight : Expr → Nat := candWeight 2 0 1 1 1 1

theorem smallWeight_pos (e : Expr) : 1 ≤ smallWeight e := by
  induction e with
  | atom _ => simp
  | refl => simp
  | symm e ih => simp only [smallWeight, candWeight] at ih ⊢; omega
  | trans e₁ e₂ ih₁ ih₂ => simp only [smallWeight, candWeight] at ih₁ ih₂ ⊢; omega

/-- A step is an associativity step if it applies `trans_assoc`, possibly inside a context. -/
def IsAssoc : {p q : Expr} → Expr.Step p q → Prop
  | _, _, .trans_assoc _ _ _ => True
  | _, _, .symm_congr h => IsAssoc h
  | _, _, .trans_congr_left _ h => IsAssoc h
  | _, _, .trans_congr_right _ h => IsAssoc h
  | _, _, _ => False

/-- Associativity steps keep both weights. -/
theorem weight_eq_of_isAssoc {p q : Expr} (h : Expr.Step p q) (ha : IsAssoc h) :
    q.weight = p.weight ∧ smallWeight q = smallWeight p := by
  induction h with
  | trans_assoc a b c =>
    constructor
    · simp only [weight]; omega
    · simp only [smallWeight, candWeight]; omega
  | symm_congr _ ih =>
    obtain ⟨h₁, h₂⟩ := ih ha
    simp only [smallWeight, candWeight, weight] at h₂ ⊢
    omega
  | trans_congr_left _ _ ih =>
    obtain ⟨h₁, h₂⟩ := ih ha
    simp only [smallWeight, candWeight, weight] at h₂ ⊢
    omega
  | trans_congr_right _ _ ih =>
    obtain ⟨h₁, h₂⟩ := ih ha
    simp only [smallWeight, candWeight, weight] at h₂ ⊢
    omega
  | _ => exact ha.elim

/-- Every other step decreases the smaller weight. -/
theorem smallWeight_lt_of_not_isAssoc {p q : Expr} (h : Expr.Step p q) (ha : ¬ IsAssoc h) :
    smallWeight q < smallWeight p := by
  induction h with
  | symm_refl => simp
  | symm_symm a =>
    have := smallWeight_pos a
    simp only [smallWeight, candWeight] at this ⊢
    omega
  | trans_refl_left a => simp only [smallWeight, candWeight]; omega
  | trans_refl_right a => simp only [smallWeight, candWeight]; omega
  | trans_symm a =>
    have := smallWeight_pos a
    simp only [smallWeight, candWeight] at this ⊢
    omega
  | symm_trans a =>
    have := smallWeight_pos a
    simp only [smallWeight, candWeight] at this ⊢
    omega
  | symm_trans_congr a b => simp only [smallWeight, candWeight]; omega
  | trans_assoc a b c => exact absurd trivial ha
  | symm_congr _ ih =>
    have := ih ha
    simp only [smallWeight, candWeight] at this ⊢
    omega
  | trans_congr_left _ _ ih =>
    have := ih ha
    simp only [smallWeight, candWeight] at this ⊢
    omega
  | trans_congr_right _ _ ih =>
    have := ih ha
    simp only [smallWeight, candWeight] at this ⊢
    omega

/-! ## Chains -/

/-- Left-associated chain of the atoms `0, ..., n`. -/
noncomputable def leftChain : Nat → Expr
  | 0 => .atom 0
  | n + 1 => .trans (leftChain n) (.atom (n + 1))

/-- Right-associated chain of the atoms `0, ..., n`. -/
noncomputable def rightChain : Nat → Expr
  | 0 => .atom 0
  | n + 1 => .trans (.atom 0) (rightChainAux 1 n)
where
  rightChainAux : Nat → Nat → Expr
    | k, 0 => .atom k
    | k, n + 1 => .trans (.atom k) (rightChainAux (k + 1) n)

/-- Size of the left chain is 2n+1. -/
theorem leftChain_size : ∀ n, (leftChain n).size = 2 * n + 1 := by
  intro n; induction n with
  | zero => simp [leftChain, size]
  | succ n ih => simp [leftChain, size, ih]; omega

/-- Weight of the left chain. -/
theorem leftChain_weight : ∀ n, (leftChain n).weight = 6 * n + 4 := by
  intro n; induction n with
  | zero => simp [leftChain, weight]
  | succ n ih => simp [leftChain, weight, ih]; omega

/-- `leftWeight` of the left chain, at the start and by a recurrence. -/
theorem leftChain_leftWeight_zero : (leftChain 0).leftWeight = 0 := by
  simp [leftChain, leftWeight]

theorem leftChain_leftWeight_succ (n : Nat) :
    (leftChain (n + 1)).leftWeight =
    (leftChain n).leftWeight + (2 * n + 1) := by
  simp [leftChain, leftWeight, leftChain_size]

/-- leftWeight grows at least quadratically: leftWeight(leftChain n) ≥ n*n. -/
theorem leftChain_leftWeight_ge (n : Nat) : n * n ≤ (leftChain n).leftWeight := by
  induction n with
  | zero => simp [leftChain, leftWeight]
  | succ n ih =>
    rw [leftChain_leftWeight_succ]
    nlinarith

/-- The number of associativity steps in the innermost-first reduction of `leftChain n`. -/
noncomputable def assocSteps : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => n + 1 + assocSteps (n + 1)

theorem assocSteps_formula : ∀ n, 2 * assocSteps n + n = n * n := by
  intro n
  induction n with
  | zero => simp [assocSteps]
  | succ n ih =>
    cases n with
    | zero => simp [assocSteps]
    | succ n =>
      simp only [assocSteps]
      nlinarith

theorem assocSteps_succ (n : Nat) : assocSteps (n + 1) = assocSteps n + n := by
  cases n with
  | zero => simp [assocSteps]
  | succ n => simp only [assocSteps]; omega

/-! ## The order on the steps -/

/-- A step that keeps `weight` decreases `leftWeight`. -/
theorem leftWeight_step_decrease {p q : Expr} (h : Expr.Step p q)
    (hw : q.weight = p.weight) : q.leftWeight < p.leftWeight := by
  have := step_lex_decrease h
  rcases this with hlt | ⟨_, hlt⟩
  · omega
  · exact hlt

/-- `weight` does not increase at any step. -/
theorem step_weight_le {p q : Expr} (h : Expr.Step p q) : q.weight ≤ p.weight := by
  have := step_lex_decrease h
  rcases this with hw | ⟨heq, _⟩ <;> omega

/-- The smaller weight proves termination just as well: the pair
`(smallWeight, leftWeight)` decreases lexicographically at every step. -/
theorem smallWeight_lex_decrease {p q : Expr} (h : Expr.Step p q) :
    smallWeight q < smallWeight p ∨
      (smallWeight q = smallWeight p ∧ q.leftWeight < p.leftWeight) := by
  by_cases ha : IsAssoc h
  · obtain ⟨hw, hs⟩ := weight_eq_of_isAssoc h ha
    exact Or.inr ⟨hs, leftWeight_step_decrease h hw⟩
  · exact Or.inl (smallWeight_lt_of_not_isAssoc h ha)

/-! ## Lengths of reductions that keep the weight -/

/-- `WeightKeeping k p q`: `q` is reached from `p` in `k` steps that keep `weight`. -/
inductive WeightKeeping : Nat → Expr → Expr → Prop where
  | refl (p : Expr) : WeightKeeping 0 p p
  | head {k : Nat} {p q r : Expr} (s : Expr.Step p q) (hw : q.weight = p.weight) :
      WeightKeeping k q r → WeightKeeping (k + 1) p r

namespace WeightKeeping

theorem trans {m n : Nat} {p q r : Expr} (h₁ : WeightKeeping m p q)
    (h₂ : WeightKeeping n q r) : WeightKeeping (m + n) p r := by
  induction h₁ with
  | refl => simpa using h₂
  | head s hw _ ih =>
    rw [Nat.add_right_comm]
    exact .head s hw (ih h₂)

theorem congr_left {k : Nat} {p q : Expr} (r : Expr) (h : WeightKeeping k p q) :
    WeightKeeping k (.trans p r) (.trans q r) := by
  induction h with
  | refl => exact .refl _
  | head s hw _ ih => exact .head (.trans_congr_left r s) (by simp only [weight, hw]) ih

theorem congr_right {k : Nat} {p q : Expr} (r : Expr) (h : WeightKeeping k p q) :
    WeightKeeping k (.trans r p) (.trans r q) := by
  induction h with
  | refl => exact .refl _
  | head s hw _ ih => exact .head (.trans_congr_right r s) (by simp only [weight, hw]) ih

/-- A single associativity step at the root. -/
theorem assoc {k : Nat} {p q r t : Expr} (h : WeightKeeping k (.trans p (.trans q r)) t) :
    WeightKeeping (k + 1) (.trans (.trans p q) r) t :=
  .head (.trans_assoc p q r) (by simp only [weight]; omega) h

/-- Each step lowers `leftWeight`, so there are at most `leftWeight p` of them. -/
theorem add_leftWeight_le {k : Nat} {p q : Expr} (h : WeightKeeping k p q) :
    k + q.leftWeight ≤ p.leftWeight := by
  induction h with
  | refl => omega
  | head s hw _ ih =>
    have := leftWeight_step_decrease s hw
    omega

/-- Steps that keep `weight` keep it along the whole reduction. -/
theorem weight_eq {k : Nat} {p q : Expr} (h : WeightKeeping k p q) : q.weight = p.weight := by
  induction h with
  | refl => rfl
  | head _ hw _ ih => exact ih.trans hw

end WeightKeeping

/-- leftWeight is bounded by size². -/
theorem leftWeight_le_size_sq (e : Expr) : e.leftWeight ≤ e.size * e.size := by
  induction e with
  | atom _ => simp [leftWeight, size]
  | refl => simp [leftWeight, size]
  | symm e ih => simp [leftWeight, size]; nlinarith [size_pos e]
  | trans e₁ e₂ ih₁ ih₂ =>
    simp [leftWeight, size]
    have h1 := size_pos e₁
    have h2 := size_pos e₂
    nlinarith

/-- A reduction by steps that keep `weight` has at most `size²` steps. -/
theorem weightKeeping_le_size_sq {k : Nat} {p q : Expr} (h : WeightKeeping k p q) :
    k ≤ p.size * p.size := by
  have h₁ := h.add_leftWeight_le
  have h₂ := leftWeight_le_size_sq p
  omega

/-! ## Reductions of the left chain -/

private theorem rightChain_eq_aux (n : Nat) : rightChain n = rightChain.rightChainAux 0 n := by
  cases n <;> simp [rightChain, rightChain.rightChainAux]

/-- Appending one atom to a right-associated chain of `n + 1` atoms takes `n` steps. -/
private theorem push_atom (n : Nat) : ∀ k,
    WeightKeeping n (.trans (rightChain.rightChainAux k n) (.atom (k + n + 1)))
      (rightChain.rightChainAux k (n + 1)) := by
  induction n with
  | zero =>
    intro k
    simpa [rightChain.rightChainAux] using
      WeightKeeping.refl (.trans (.atom k) (.atom (k + 1)))
  | succ n ih =>
    intro k
    have h := WeightKeeping.congr_right (.atom k) (ih (k + 1))
    rw [show k + 1 + n + 1 = k + (n + 1) + 1 by omega] at h
    simp only [rightChain.rightChainAux] at h ⊢
    exact h.assoc

/-- The left chain reduces to the right chain in exactly `assocSteps n` associativity steps,
taken innermost first. -/
theorem assoc_reduction_leftChain (n : Nat) :
    WeightKeeping (assocSteps n) (leftChain n) (rightChain n) := by
  induction n with
  | zero =>
    simpa [assocSteps, leftChain, rightChain] using WeightKeeping.refl (.atom 0)
  | succ n ih =>
    rw [assocSteps_succ]
    refine (ih.congr_left (.atom (n + 1))).trans ?_
    have h := push_atom n 0
    rw [Nat.zero_add] at h
    rwa [rightChain_eq_aux, rightChain_eq_aux]

/-- For `n + 2` atoms the same two chains are also joined by only `n` steps, taken at the
root.  So `assocSteps` is not the number of steps that is needed. -/
theorem short_reduction_leftChain (n : Nat) :
    WeightKeeping n (leftChain (n + 1)) (rightChain (n + 1)) := by
  have key : ∀ n m, WeightKeeping n
      (.trans (leftChain n) (rightChain.rightChainAux (n + 1) m))
      (rightChain.rightChainAux 0 (n + m + 1)) := by
    intro n
    induction n with
    | zero =>
      intro m
      simpa [leftChain, rightChain.rightChainAux] using
        WeightKeeping.refl (.trans (.atom 0) (rightChain.rightChainAux 1 m))
    | succ n ih =>
      intro m
      have h := ih (m + 1)
      rw [show n + (m + 1) + 1 = n + 1 + m + 1 by omega] at h
      simp only [rightChain.rightChainAux] at h
      exact h.assoc
  have h := key n 0
  rw [rightChain_eq_aux]
  simpa [leftChain, rightChain.rightChainAux] using h

/-- The two chains have the same weight, as a path between the separately computed
numbers. -/
noncomputable def chain_weight_path (n : Nat) :
    _root_.ComputationalPaths.Path (leftChain n).weight (rightChain n).weight :=
  _root_.ComputationalPaths.Path.stepChain (assoc_reduction_leftChain n).weight_eq.symm

/-- Two reductions of the chain with four atoms have different lengths. -/
theorem leftChain_three_lengths :
    WeightKeeping 3 (leftChain 3) (rightChain 3) ∧
      WeightKeeping 2 (leftChain 3) (rightChain 3) :=
  ⟨by simpa [assocSteps] using assoc_reduction_leftChain 3, short_reduction_leftChain 2⟩

end ComputationalPaths.Path.Rewrite.GroupoidTRS
