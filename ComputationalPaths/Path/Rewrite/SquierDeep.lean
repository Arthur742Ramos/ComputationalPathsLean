import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Rewrite.CriticalPairs
import Batteries.Tactic.Alias
namespace ComputationalPaths.Path.Rewriting

open ComputationalPaths
open ComputationalPaths.Path

universe u

/-!
# Squier Deepening for Computational Paths

This file collects finiteness data in the style of Squier's theorem.  It does
not prove that any monoid has finite derivation type.  The data are:

* the 77 rewrite generators (`allStepRules`);
* critical-pair fillers (`allCriticalPairs`);
* induction on `RwEq` constructors for decomposition of 2-cells.
-/

/-! ## Basic and generated 2-cells -/

/-- Basic generating 2-cells: primitive Step reductions and critical-pair fillers. -/
inductive BasicTwoCell {A : Type u} {a b : A} : Path a b → Path a b → Prop where
  | step {p q : Path a b} (h : ComputationalPaths.Path.Step p q) : BasicTwoCell p q
  | critical {p q : Path a b} (h : JoinableRw p q) : BasicTwoCell p q

/-- Closure of basic 2-cells by identity, inversion, and composition. -/
inductive GeneratedTwoCell {A : Type u} {a b : A} : Path a b → Path a b → Prop where
  | refl (p : Path a b) : GeneratedTwoCell p p
  | basic {p q : Path a b} (h : BasicTwoCell (A := A) (a := a) (b := b) p q) :
      GeneratedTwoCell p q
  | symm {p q : Path a b} (h : GeneratedTwoCell p q) : GeneratedTwoCell q p
  | trans {p q r : Path a b}
      (h₁ : GeneratedTwoCell p q) (h₂ : GeneratedTwoCell q r) : GeneratedTwoCell p r

/-- Every `RwEq` derivation decomposes into generated 2-cells. -/
theorem generatedTwoCell_of_rweq {A : Type u} {a b : A} {p q : Path a b}
    (h : RwEq p q) : GeneratedTwoCell (A := A) (a := a) (b := b) p q := by
  induction h with
  | refl p => exact .refl p
  | step hs => exact .basic (.step hs)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-! ## Finite package of rules and critical pairs -/

/-- A finite list of all rules and a finite list of all catalogued critical pairs,
each of them joinable. -/
structure SquierFiniteDerivationType.{u_1} where
  stepGenerators : List StepRule
  criticalGenerators : List CriticalPairCase
  step_complete : ∀ r : StepRule, r ∈ stepGenerators
  critical_complete : ∀ c : CriticalPairCase, c ∈ criticalGenerators
  critical_resolves : ∀ c, c ∈ criticalGenerators → c.Statement.{u_1}

/-- Finite package from the 77-rule catalogue and critical-pair resolutions. -/
noncomputable def squierFDT : SquierFiniteDerivationType where
  stepGenerators := allStepRules
  criticalGenerators := allCriticalPairs
  step_complete := allStepRules_complete
  critical_complete := allCriticalPairs_complete
  critical_resolves := fun c hc => all_critical_pairs_joinable c hc

theorem squier_step_generator_count : squierFDT.stepGenerators.length = 77 := by
  simpa [squierFDT] using allStepRules_count

/-- Generation theorem: the 77 rules and critical fillers generate all `RwEq`. -/
theorem squier_generates_all_rweq {A : Type u} {a b : A} {p q : Path a b}
    (h : RwEq p q) : GeneratedTwoCell (A := A) (a := a) (b := b) p q :=
  generatedTwoCell_of_rweq h

/-! ## Homotopy basis via critical pairs -/

/-- The homotopy basis consists of all enumerated critical-pair cases. -/
noncomputable def homotopyBasis : List CriticalPairCase := allCriticalPairs

theorem homotopyBasis_resolves :
    ∀ c ∈ homotopyBasis, c.Statement := by
  intro c hc
  exact all_critical_pairs_joinable c hc

/-- Inductive decomposition of any `RwEq` 2-cell into basic generators. -/
theorem homotopyBasis_decompose_rweq {A : Type u} {a b : A} {p q : Path a b}
    (h : RwEq p q) : GeneratedTwoCell (A := A) (a := a) (b := b) p q := by
  induction h with
  | refl p => exact .refl p
  | step hs => exact .basic (.step hs)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-! ## Finiteness bound -/

/-- Bound on overlap positions per critical pair (root vs inner overlap). -/
noncomputable def overlapPositionBound : Nat := 2

/-- Global bound: `#criticalPairs × #overlapPositions`. -/
noncomputable def homotopyBasisUpperBound : Nat := allCriticalPairs.length * overlapPositionBound

theorem homotopyBasis_finite_bound :
    homotopyBasis.length ≤ allCriticalPairs.length * overlapPositionBound := by
  rw [homotopyBasis, allCriticalPairs_count]
  decide

theorem homotopyBasis_bound_formula :
    homotopyBasisUpperBound = allCriticalPairs.length * overlapPositionBound := rfl

theorem homotopyBasis_bound_eval : homotopyBasisUpperBound = 66 := by
  simp [homotopyBasisUpperBound, overlapPositionBound, allCriticalPairs_count]

/-! ## Finite lists of rules and critical pairs

These two statements say that the rules and the listed critical pairs are
finitely many.  They are not Squier's conditions on a monoid: finite derivation
type asks for a finite homotopy basis of the derivation graph, and `FP₃` for a
partial resolution by finitely generated projective modules.  Neither is
formalized here. -/

/-- Some finite list contains every rule of `Step`. -/
def HasFiniteStepRuleList : Prop :=
  ∃ rules : List StepRule, ∀ r : StepRule, r ∈ rules

/-- Some finite list contains every critical-pair schema of the catalogue, and
each schema on it is joinable. -/
def HasFiniteCriticalPairList.{u_1} : Prop :=
  ∃ pairs : List CriticalPairCase,
    (∀ c : CriticalPairCase, c ∈ pairs) ∧ ∀ c ∈ pairs, c.Statement.{u_1}

theorem hasFiniteStepRuleList : HasFiniteStepRuleList :=
  ⟨allStepRules, allStepRules_complete⟩

theorem hasFiniteCriticalPairList : HasFiniteCriticalPairList :=
  ⟨allCriticalPairs, allCriticalPairs_complete, all_critical_pairs_joinable⟩

/-! ### Former names, cited in the companion book (p. 434)

`HasFDT` and `TypeFP3` took a monoid and ignored it, and `TypeFP3` said only that
one fixed list has a finite length. -/

@[deprecated HasFiniteStepRuleList (since := "2026-12-22")]
alias HasFDT := HasFiniteStepRuleList
@[deprecated HasFiniteCriticalPairList (since := "2026-12-22")]
alias TypeFP3 := HasFiniteCriticalPairList
@[deprecated hasFiniteCriticalPairList (since := "2026-12-22")]
theorem fdt_implies_typeFP3 : HasFiniteStepRuleList → HasFiniteCriticalPairList :=
  fun _ => hasFiniteCriticalPairList

end ComputationalPaths.Path.Rewriting
