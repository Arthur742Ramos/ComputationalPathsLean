import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Rewrite.CriticalPairs
import ComputationalPaths.Path.Rewrite.GroupoidConfluence
import Batteries.Tactic.Alias
namespace ComputationalPaths.Path.Rewriting

open ComputationalPaths
open ComputationalPaths.Path

universe u

/-!
# Rules, critical pairs and homotopy bases

The file has two parts.

The first part collects finite lists in the style of Squier's theorem, for the
`Path.Step` rules: the 77 rules (`allStepRules`) and the 33 listed critical pairs
(`allCriticalPairs`), with a join for each pair.  It does not show that any monoid has
finite derivation type, and the list of critical pairs is not a homotopy basis: no
relation between derivations is stated.

The second part defines a homotopy basis for an abstract rewriting system: a family of
pairs of parallel derivations that identifies any two parallel derivations.  It proves
Squier's theorem at that level: for a terminating system, one confluence square for
each one-step peak is enough (`AbstractRewriting.squares_isHomotopyBasis`).  For the
completed groupoid rules on expressions this gives a homotopy basis
(`AbstractRewriting.cstepSquare_isHomotopyBasis`), and the empty family is not one
(`AbstractRewriting.cstep_empty_not_homotopyBasis`).

Finite derivation type of a monoid is still not formalized.  It asks for a finite basis
up to the action of contexts on derivations; `cstepSquare` is infinite.  For the groupoid
rules on expressions, `Polygraph/CriticalPairBasis.lean` reduces it to the 48 critical pairs
(`Polygraph.CriticalPairBasis.hasFiniteDerivationType`).
-/

/-! ## Basic and generated 2-cells -/

/-- The two reducts of each listed critical pair.  `CriticalPairReducts c p q` says
that `p` and `q` are the reducts in the schema `c`, for some paths put in for its
variables. -/
inductive CriticalPairReducts : CriticalPairCase →
    {A : Type u} → {a b : A} → Path a b → Path a b → Prop where
  | trans_assoc_trans_refl_left
      {A : Type u} {a b c : A} (p : Path a b) (r : Path b c) :
      CriticalPairReducts .trans_assoc_trans_refl_left
        (Path.trans (Path.refl a) (Path.trans p r))
        (Path.trans p r)
  | trans_assoc_trans_refl_right
      {A : Type u} {a b c : A} (p : Path a b) (r : Path b c) :
      CriticalPairReducts .trans_assoc_trans_refl_right
        (Path.trans p (Path.trans (Path.refl b) r))
        (Path.trans p r)
  | trans_assoc_trans_symm
      {A : Type u} {a b c : A} (p : Path a b) (q : Path a c) :
      CriticalPairReducts .trans_assoc_trans_symm
        (Path.trans p (Path.trans (Path.symm p) q))
        (Path.trans (Path.refl a) q)
  | trans_assoc_symm_trans
      {A : Type u} {a b c : A} (p : Path a b) (q : Path b c) :
      CriticalPairReducts .trans_assoc_symm_trans
        (Path.trans (Path.symm p) (Path.trans p q))
        (Path.trans (Path.refl b) q)
  | trans_assoc_trans_assoc
      {A : Type u} {a b c d e : A} (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
      CriticalPairReducts .trans_assoc_trans_assoc
        (Path.trans (Path.trans p (Path.trans q r)) s)
        (Path.trans (Path.trans p q) (Path.trans r s))
  | symm_congr_symm_symm
      {A : Type u} {a b : A} {p p' : Path a b} (hp : Path.Step p p') :
      CriticalPairReducts .symm_congr_symm_symm
        (Path.symm (Path.symm p'))
        p
  | symm_congr_symm_trans_congr_left
      {A : Type u} {a b c : A} {p p' : Path a b} {q : Path b c} (hp : Path.Step p p') :
      CriticalPairReducts .symm_congr_symm_trans_congr_left
        (Path.symm (Path.trans p' q))
        (Path.trans (Path.symm q) (Path.symm p))
  | symm_congr_symm_trans_congr_right
      {A : Type u} {a b c : A} {p : Path a b} {q q' : Path b c} (hq : Path.Step q q') :
      CriticalPairReducts .symm_congr_symm_trans_congr_right
        (Path.symm (Path.trans p q'))
        (Path.trans (Path.symm q) (Path.symm p))
  | trans_congr_left_right
      {A : Type u} {a b c : A} {p p' : Path a b} {q q' : Path b c}
       (hp : Path.Step p p') (hq : Path.Step q q') :
      CriticalPairReducts .trans_congr_left_right
        (Path.trans p' q)
        (Path.trans p q')
  | trans_congr_left_trans_assoc
      {A : Type u} {a b c d : A} {p p' : Path a b} {q : Path b c} {r : Path c d}
       (hp : Path.Step p p') :
      CriticalPairReducts .trans_congr_left_trans_assoc
        (Path.trans (Path.trans p' q) r)
        (Path.trans p (Path.trans q r))
  | trans_congr_right_trans_assoc
      {A : Type u} {a b c d : A} {p : Path a b} {q q' : Path b c} {r : Path c d}
       (hq : Path.Step q q') :
      CriticalPairReducts .trans_congr_right_trans_assoc
        (Path.trans (Path.trans p q') r)
        (Path.trans p (Path.trans q r))
  | trans_assoc_trans_refl_inner_right
      {A : Type u} {a b c : A} (p : Path a b) (q : Path b c) :
      CriticalPairReducts .trans_assoc_trans_refl_inner_right
        (Path.trans p (Path.trans q (Path.refl c)))
        (Path.trans p q)
  | symm_symm_symm_refl
      {A : Type u} (a : A) :
      CriticalPairReducts .symm_symm_symm_refl
        (Path.refl a)
        (Path.symm (Path.refl a))
  | symm_symm_symm_trans_congr
      {A : Type u} {a b c : A} (p : Path a b) (q : Path b c) :
      CriticalPairReducts .symm_symm_symm_trans_congr
        (Path.trans p q)
        (Path.symm (Path.trans (Path.symm q) (Path.symm p)))
  | symm_trans_congr_trans_refl_left
      {A : Type u} {a b : A} (p : Path a b) :
      CriticalPairReducts .symm_trans_congr_trans_refl_left
        (Path.symm p)
        (Path.trans (Path.symm p) (Path.symm (Path.refl a)))
  | symm_trans_congr_trans_refl_right
      {A : Type u} {a b : A} (p : Path a b) :
      CriticalPairReducts .symm_trans_congr_trans_refl_right
        (Path.symm p)
        (Path.trans (Path.symm (Path.refl b)) (Path.symm p))
  | trans_cancel_left_trans_refl_left_inner
      {A : Type u} {a c : A} (q : Path a c) :
      CriticalPairReducts .trans_cancel_left_trans_refl_left_inner
        q
        (Path.trans (Path.symm (Path.refl a)) q)
  | trans_cancel_right_symm_refl
      {A : Type u} {a c : A} (q : Path a c) :
      CriticalPairReducts .trans_cancel_right_symm_refl
        q
        (Path.trans (Path.refl a) (Path.trans (Path.refl a) q))
  | trans_assoc_trans_cancel_left
      {A : Type u} {a b c d : A} (p : Path a b) (q : Path a c) (r : Path c d) :
      CriticalPairReducts .trans_assoc_trans_cancel_left
        (Path.trans q r)
        (Path.trans p (Path.trans (Path.trans (Path.symm p) q) r))
  | trans_assoc_trans_cancel_right
      {A : Type u} {a b c d : A} (p : Path a b) (q : Path b c) (r : Path c d) :
      CriticalPairReducts .trans_assoc_trans_cancel_right
        (Path.trans q r)
        (Path.trans (Path.symm p) (Path.trans (Path.trans p q) r))
  | symm_trans_congr_symm_symm_left
      {A : Type u} {a b c : A} (p : Path a b) (q : Path b c) :
      CriticalPairReducts .symm_trans_congr_symm_symm_left
        (Path.symm (Path.trans p q))
        (Path.trans (Path.symm q) (Path.symm (Path.symm (Path.symm p))))
  | symm_trans_congr_symm_symm_right
      {A : Type u} {a b c : A} (p : Path a b) (q : Path b c) :
      CriticalPairReducts .symm_trans_congr_symm_symm_right
        (Path.symm (Path.trans p q))
        (Path.trans (Path.symm (Path.symm (Path.symm q))) (Path.symm p))
  | trans_cancel_left_trans_refl_right
      {A : Type u} {a b c : A} (p : Path a b) (q : Path a c) :
      CriticalPairReducts .trans_cancel_left_trans_refl_right
        (Path.trans q (Path.refl c))
        (Path.trans p (Path.trans (Path.symm p) q))
  | trans_cancel_right_trans_refl_right
      {A : Type u} {a b c : A} (p : Path a b) (q : Path b c) :
      CriticalPairReducts .trans_cancel_right_trans_refl_right
        (Path.trans q (Path.refl c))
        (Path.trans (Path.symm p) (Path.trans p q))
  | trans_cancel_left_trans_refl_left
      {A : Type u} {a b c : A} (p : Path a b) (q : Path a c) :
      CriticalPairReducts .trans_cancel_left_trans_refl_left
        (Path.trans (Path.refl a) q)
        (Path.trans p (Path.trans (Path.symm p) q))
  | trans_cancel_right_trans_refl_left
      {A : Type u} {a b c : A} (p : Path a b) (q : Path b c) :
      CriticalPairReducts .trans_cancel_right_trans_refl_left
        (Path.trans (Path.refl b) q)
        (Path.trans (Path.symm p) (Path.trans p q))
  | trans_refl_left_trans_assoc
      {A : Type u} {a b c : A} (p : Path a b) (r : Path b c) :
      CriticalPairReducts .trans_refl_left_trans_assoc
        (Path.trans p r)
        (Path.trans (Path.refl a) (Path.trans p r))
  | trans_refl_right_trans_assoc
      {A : Type u} {a b c : A} (p : Path a b) (q : Path b c) :
      CriticalPairReducts .trans_refl_right_trans_assoc
        (Path.trans p q)
        (Path.trans p (Path.trans q (Path.refl c)))
  | trans_symm_trans_assoc
      {A : Type u} {a b c : A} (p : Path a b) (q : Path a c) :
      CriticalPairReducts .trans_symm_trans_assoc
        (Path.trans (Path.refl a) q)
        (Path.trans p (Path.trans (Path.symm p) q))
  | symm_trans_trans_assoc
      {A : Type u} {a b c : A} (p : Path a b) (q : Path b c) :
      CriticalPairReducts .symm_trans_trans_assoc
        (Path.trans (Path.refl b) q)
        (Path.trans (Path.symm p) (Path.trans p q))
  | symm_congr_trans_assoc
      {A : Type u} {a b c d : A} (p : Path a b) (q : Path b c) (r : Path c d) :
      CriticalPairReducts .symm_congr_trans_assoc
        (Path.trans (Path.symm r) (Path.symm (Path.trans p q)))
        (Path.symm (Path.trans p (Path.trans q r)))
  | symm_congr_trans_symm
      {A : Type u} {a b : A} (p : Path a b) :
      CriticalPairReducts .symm_congr_trans_symm
        (Path.symm (Path.refl a))
        (Path.trans (Path.symm (Path.symm p)) (Path.symm p))
  | symm_congr_symm_trans
      {A : Type u} {a b : A} (p : Path a b) :
      CriticalPairReducts .symm_congr_symm_trans
        (Path.symm (Path.refl b))
        (Path.trans (Path.symm p) (Path.symm (Path.symm p)))

/-- The reducts of every listed critical pair can be joined. -/
theorem CriticalPairReducts.joinable {c : CriticalPairCase} {A : Type u} {a b : A}
    {p q : Path a b} (h : CriticalPairReducts c p q) : JoinableRw p q := by
  have hc := all_critical_pairs_joinable.{u} c (allCriticalPairs_complete c)
  cases h <;> first
    | exact hc _ | exact hc _ _ | exact hc _ _ _ | exact hc _ _ _ _
    | exact hc (by assumption) | exact hc (by assumption) (by assumption)

/-- The schemas whose peak contains a rewrite step inside a variable. -/
def CriticalPairCase.HasInnerStep : CriticalPairCase → Bool
  | .symm_congr_symm_symm | .symm_congr_symm_trans_congr_left
  | .symm_congr_symm_trans_congr_right | .trans_congr_left_right
  | .trans_congr_left_trans_assoc | .trans_congr_right_trans_assoc => true
  | _ => false

/-- In a schema without an inner step, the numbers of steps of the two reducts have the
same parity.  So not every two parallel paths are the reducts of such a schema: see
`refl_stepChain_not_reducts`. -/
theorem CriticalPairReducts.length_parity {c : CriticalPairCase} {A : Type u} {a b : A}
    {p q : Path a b} (h : CriticalPairReducts c p q) (hc : c.HasInnerStep = false) :
    p.steps.length % 2 = q.steps.length % 2 := by
  cases h <;> first
    | exact absurd hc (by decide)
    | (simp <;> omega)

/-- The empty path and the one-step loop are not the reducts of a schema without an
inner step, although they can be joined, as any two parallel paths can. -/
theorem refl_stepChain_not_reducts {A : Type u} (a : A) (c : CriticalPairCase)
    (hc : c.HasInnerStep = false) :
    ¬ CriticalPairReducts c (Path.refl a) (Path.stepChain rfl) := by
  intro h
  simpa [Path.stepChain] using h.length_parity hc

/-- Basic 2-cells: a `Step`, or the two reducts of one of the 33 listed critical
pairs. -/
inductive BasicTwoCell {A : Type u} {a b : A} : Path a b → Path a b → Prop where
  | step {p q : Path a b} (h : ComputationalPaths.Path.Step p q) : BasicTwoCell p q
  | critical {p q : Path a b} (c : CriticalPairCase) (h : CriticalPairReducts c p q) :
      BasicTwoCell p q

/-- Closure of basic 2-cells by identity, inversion, and composition. -/
inductive GeneratedTwoCell {A : Type u} {a b : A} : Path a b → Path a b → Prop where
  | refl (p : Path a b) : GeneratedTwoCell p p
  | basic {p q : Path a b} (h : BasicTwoCell (A := A) (a := a) (b := b) p q) :
      GeneratedTwoCell p q
  | symm {p q : Path a b} (h : GeneratedTwoCell p q) : GeneratedTwoCell q p
  | trans {p q r : Path a b}
      (h₁ : GeneratedTwoCell p q) (h₂ : GeneratedTwoCell q r) : GeneratedTwoCell p r

/-- Paths related by `RwEq` are related by the closure of the basic 2-cells.  The
proof uses only the `step` cells.  The statement is about pairs of paths, not about
derivations. -/
theorem generatedTwoCell_of_rweq {A : Type u} {a b : A} {p q : Path a b}
    (h : RwEq p q) : GeneratedTwoCell (A := A) (a := a) (b := b) p q := by
  induction h with
  | refl p => exact .refl p
  | step hs => exact .basic (.step hs)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-! ## Finite package of rules and critical pairs -/

/-- A finite list of all rules and a finite list of all catalogued critical pairs,
each of them joinable.

In spite of the name, this is not Squier's finite derivation type, which asks for a
finite homotopy basis of the derivation graph.  For homotopy bases see
`AbstractRewriting.IsHomotopyBasis` below. -/
structure SquierFiniteDerivationType.{u_1} where
  stepGenerators : List StepRule
  criticalGenerators : List CriticalPairCase
  step_complete : ∀ r : StepRule, r ∈ stepGenerators
  critical_complete : ∀ c : CriticalPairCase, c ∈ criticalGenerators
  critical_resolves : ∀ c, c ∈ criticalGenerators → c.Statement.{u_1}

/-- The 77 rules, the 33 listed critical pairs, and a join for each pair. -/
noncomputable def squierFDT : SquierFiniteDerivationType where
  stepGenerators := allStepRules
  criticalGenerators := allCriticalPairs
  step_complete := allStepRules_complete
  critical_complete := allCriticalPairs_complete
  critical_resolves := fun c hc => all_critical_pairs_joinable c hc

theorem squier_step_generator_count : squierFDT.stepGenerators.length = 77 := by
  simpa [squierFDT] using allStepRules_count

/-- `RwEq` is contained in the equivalence closure of the steps and the listed
critical pairs.  The steps alone suffice.  This does not say that the critical pairs
generate the relations between derivations. -/
theorem squier_generates_all_rweq {A : Type u} {a b : A} {p q : Path a b}
    (h : RwEq p q) : GeneratedTwoCell (A := A) (a := a) (b := b) p q :=
  generatedTwoCell_of_rweq h

/-! ## The list of critical-pair names -/

/-- The list of the 33 critical-pair names.

In spite of the name, this is not a homotopy basis: it is a list of names, and nothing
is claimed about relations between derivations.  See
`AbstractRewriting.IsHomotopyBasis` below. -/
noncomputable def homotopyBasis : List CriticalPairCase := allCriticalPairs

theorem homotopyBasis_resolves :
    ∀ c ∈ homotopyBasis, c.Statement := by
  intro c hc
  exact all_critical_pairs_joinable c hc

/-- The same statement as `generatedTwoCell_of_rweq`.  `homotopyBasis` does not occur
in it. -/
theorem homotopyBasis_decompose_rweq {A : Type u} {a b : A} {p q : Path a b}
    (h : RwEq p q) : GeneratedTwoCell (A := A) (a := a) (b := b) p q :=
  generatedTwoCell_of_rweq h

/-! ## The length of the list

The list has 33 entries (`homotopyBasis_length`).  The bound 66 below is twice that
number, with a factor 2 that was set by hand. -/

theorem homotopyBasis_length : homotopyBasis.length = 33 :=
  allCriticalPairs_count

/-- The number 2.  It was chosen by hand to stand for a root and an inner overlap; it is
not computed from the rules. -/
noncomputable def overlapPositionBound : Nat := 2

/-- Twice the length of the list of critical pairs.  This is not a bound for the size of
a homotopy basis. -/
noncomputable def homotopyBasisUpperBound : Nat := allCriticalPairs.length * overlapPositionBound

/-- The list is not longer than twice its length. -/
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
formalized here; for homotopy bases without a finiteness condition see the next
section. -/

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

/-! ## Homotopy bases of abstract rewriting systems

`R a b` is the type of steps from `a` to `b`, so different steps with the same ends stay
different.  The definitions follow Guiraud and Malbos, "Polygraphs of finite derivation
type" (2018), in the case of abstract rewriting systems. -/

namespace AbstractRewriting

variable {α : Type u} {R : α → α → Type u}

/-- Derivations: composable sequences of steps, each used forwards or backwards. -/
inductive Deriv (R : α → α → Type u) : α → α → Type u where
  | nil (a : α) : Deriv R a a
  | fwd {a b c : α} : R a b → Deriv R b c → Deriv R a c
  | bwd {a b c : α} : R b a → Deriv R b c → Deriv R a c

/-- Reductions: composable sequences of steps used forwards. -/
inductive Reduction (R : α → α → Type u) : α → α → Type u where
  | nil (a : α) : Reduction R a a
  | cons {a b c : α} : R a b → Reduction R b c → Reduction R a c

namespace Deriv

/-- Composition of derivations. -/
def append : {a b c : α} → Deriv R a b → Deriv R b c → Deriv R a c
  | _, _, _, .nil _, g => g
  | _, _, _, .fwd s f, g => .fwd s (f.append g)
  | _, _, _, .bwd s f, g => .bwd s (f.append g)

/-- The reversed derivation. -/
def inv : {a b : α} → Deriv R a b → Deriv R b a
  | _, _, .nil a => .nil a
  | _, _, .fwd s f => f.inv.append (.bwd s (.nil _))
  | _, _, .bwd s f => f.inv.append (.fwd s (.nil _))

theorem append_nil {a b : α} (f : Deriv R a b) : f.append (.nil b) = f := by
  induction f with
  | nil => rfl
  | fwd s _ ih => exact _root_.congrArg (Deriv.fwd s) ih
  | bwd s _ ih => exact _root_.congrArg (Deriv.bwd s) ih

theorem append_assoc {a b c d : α} (f : Deriv R a b) (g : Deriv R b c)
    (h : Deriv R c d) : (f.append g).append h = f.append (g.append h) := by
  induction f with
  | nil => rfl
  | fwd s _ ih => exact _root_.congrArg (Deriv.fwd s) (ih g)
  | bwd s _ ih => exact _root_.congrArg (Deriv.bwd s) (ih g)

end Deriv

namespace Reduction

/-- A reduction as a derivation. -/
def toDeriv : {a b : α} → Reduction R a b → Deriv R a b
  | _, _, .nil a => .nil a
  | _, _, .cons s f => .fwd s f.toDeriv

/-- Composition of reductions. -/
def append : {a b c : α} → Reduction R a b → Reduction R b c → Reduction R a c
  | _, _, _, .nil _, g => g
  | _, _, _, .cons s f, g => .cons s (f.append g)

theorem toDeriv_append {a b c : α} (f : Reduction R a b) (g : Reduction R b c) :
    (f.append g).toDeriv = f.toDeriv.append g.toDeriv := by
  induction f with
  | nil => rfl
  | cons s _ ih => exact _root_.congrArg (Deriv.fwd s) (ih g)

end Reduction

/-- A family of pairs of parallel derivations. -/
abbrev CellFamily (R : α → α → Type u) : Type u :=
  ∀ a b : α, Deriv R a b → Deriv R a b → Prop

/-- The congruence on derivations generated by the pairs of `X` and by cancelling a step
against its inverse. -/
inductive Homotopic (X : CellFamily R) : {a b : α} → Deriv R a b → Deriv R a b → Prop where
  | cell {a b : α} {f g : Deriv R a b} : X a b f g → Homotopic X f g
  | fwd_bwd {a b c : α} (s : R a b) (f : Deriv R a c) : Homotopic X (.fwd s (.bwd s f)) f
  | bwd_fwd {a b c : α} (s : R a b) (f : Deriv R b c) : Homotopic X (.bwd s (.fwd s f)) f
  | refl {a b : α} (f : Deriv R a b) : Homotopic X f f
  | symm {a b : α} {f g : Deriv R a b} : Homotopic X f g → Homotopic X g f
  | trans {a b : α} {f g h : Deriv R a b} :
      Homotopic X f g → Homotopic X g h → Homotopic X f h
  | append {a b c : α} {f f' : Deriv R a b} {g g' : Deriv R b c} :
      Homotopic X f f' → Homotopic X g g' → Homotopic X (f.append g) (f'.append g')

/-- `X` is a homotopy basis if it identifies any two parallel derivations. -/
def IsHomotopyBasis (X : CellFamily R) : Prop :=
  ∀ (a b : α) (f g : Deriv R a b), Homotopic X f g

namespace Homotopic

variable {X : CellFamily R}

theorem fwd {a b c : α} (s : R a b) {f g : Deriv R b c} (h : Homotopic X f g) :
    Homotopic X (.fwd s f) (.fwd s g) :=
  .append (f := .fwd s (.nil b)) (.refl _) h

theorem bwd {a b c : α} (s : R b a) {f g : Deriv R b c} (h : Homotopic X f g) :
    Homotopic X (.bwd s f) (.bwd s g) :=
  .append (f := .bwd s (.nil b)) (.refl _) h

/-- A derivation followed by its reverse is homotopic to the empty one. -/
theorem append_inv {a b : α} (f : Deriv R a b) :
    Homotopic X (f.append f.inv) (.nil a) := by
  induction f with
  | nil a => exact .refl _
  | fwd s f ih =>
      have h : Homotopic X ((f.append f.inv).append (.bwd s (.nil _))) (.bwd s (.nil _)) :=
        .append ih (.refl _)
      rw [Deriv.append_assoc] at h
      exact (h.fwd s).trans (.fwd_bwd s _)
  | bwd s f ih =>
      have h : Homotopic X ((f.append f.inv).append (.fwd s (.nil _))) (.fwd s (.nil _)) :=
        .append ih (.refl _)
      rw [Deriv.append_assoc] at h
      exact (h.bwd s).trans (.bwd_fwd s _)

/-- A common right factor can be cancelled. -/
theorem cancel_right {a b c : α} {f g : Deriv R a b} (v : Deriv R b c)
    (h : Homotopic X (f.append v) (g.append v)) : Homotopic X f g := by
  have key : ∀ k : Deriv R a b, Homotopic X ((k.append v).append v.inv) k := by
    intro k
    have := Homotopic.append (Homotopic.refl (X := X) k) (append_inv (X := X) v)
    rwa [← Deriv.append_assoc, Deriv.append_nil] at this
  exact (key f).symm.trans ((Homotopic.append h (.refl v.inv)).trans (key g))

end Homotopic

/-- `X` contains a confluence square for each peak of two steps.  Peaks are ordered pairs
of steps with the same source, and the two steps may be equal. -/
def HasConfluenceSquares (X : CellFamily R) : Prop :=
  ∀ (a b c : α) (s : R a b) (t : R a c),
    ∃ (d : α) (p : Reduction R b d) (q : Reduction R c d),
      X a d (.fwd s p.toDeriv) (.fwd t q.toDeriv)

/-- No step leaves `n`. -/
def IsNormal (R : α → α → Type u) (n : α) : Prop :=
  ∀ m : α, R n m → False

theorem exists_reduction_to_normal (wf : WellFounded fun b a : α => Nonempty (R a b))
    (a : α) : ∃ n, Nonempty (Reduction R a n) ∧ IsNormal R n := by
  classical
  induction a using wf.induction with
  | _ a ih =>
      by_cases h : ∃ b, Nonempty (R a b)
      · obtain ⟨b, ⟨s⟩⟩ := h
        obtain ⟨n, ⟨f⟩, hn⟩ := ih b ⟨s⟩
        exact ⟨n, ⟨.cons s f⟩, hn⟩
      · exact ⟨a, ⟨.nil a⟩, fun m s => h ⟨m, ⟨s⟩⟩⟩

/-- Two reductions from one source to normal forms have the same target and are
homotopic. -/
theorem reductions_homotopic {X : CellFamily R}
    (wf : WellFounded fun b a : α => Nonempty (R a b)) (hX : HasConfluenceSquares X)
    (a : α) : ∀ {n m : α} (f : Reduction R a n) (g : Reduction R a m),
      IsNormal R n → IsNormal R m →
      ∃ h : n = m, Homotopic X (h ▸ f.toDeriv) g.toDeriv := by
  induction a using wf.induction with
  | _ a ih =>
      intro n m f g hn hm
      cases f with
      | nil =>
          cases g with
          | nil => exact ⟨rfl, .refl _⟩
          | cons t _ => exact (hn _ t).elim
      | cons s f =>
          cases g with
          | nil => exact (hm _ s).elim
          | cons t g =>
              obtain ⟨d, p, q, hsq⟩ := hX _ _ _ s t
              obtain ⟨r, ⟨u⟩, hr⟩ := exists_reduction_to_normal wf d
              obtain ⟨rfl, hf⟩ := ih _ ⟨s⟩ f (p.append u) hn hr
              obtain ⟨rfl, hg⟩ := ih _ ⟨t⟩ (q.append u) g hr hm
              refine ⟨rfl, ?_⟩
              simp only [Reduction.toDeriv_append] at hf hg
              exact (hf.fwd s).trans
                ((Homotopic.append (.cell hsq) (.refl u.toDeriv)).trans (hg.fwd t))

/-- **Squier's theorem for abstract rewriting systems.**  If `R` terminates and `X`
contains a confluence square for each peak of two steps, then `X` is a homotopy basis:
any two parallel derivations are homotopic. -/
theorem squares_isHomotopyBasis {X : CellFamily R}
    (wf : WellFounded fun b a : α => Nonempty (R a b)) (hX : HasConfluenceSquares X) :
    IsHomotopyBasis X := by
  -- A derivation, followed by a normalization of its target, is homotopic to any
  -- normalization of its source.
  have key : ∀ {a b : α} (f : Deriv R a b) {n m : α} (u : Reduction R a n)
      (v : Reduction R b m), IsNormal R n → IsNormal R m →
      ∃ h : n = m, Homotopic X (h ▸ u.toDeriv) (f.append v.toDeriv) := by
    intro a b f
    induction f with
    | nil a => intro n m u v hn hm; exact reductions_homotopic wf hX a u v hn hm
    | @fwd a b _ s f ih =>
        intro n m u v hn hm
        obtain ⟨k, ⟨w⟩, hk⟩ := exists_reduction_to_normal wf b
        obtain ⟨rfl, hw⟩ := ih w v hk hm
        obtain ⟨rfl, hu⟩ := reductions_homotopic wf hX a u (.cons s w) hn hk
        exact ⟨rfl, hu.trans (hw.fwd s)⟩
    | bwd s f ih =>
        intro n m u v hn hm
        obtain ⟨rfl, hw⟩ := ih (.cons s u) v hn hm
        exact ⟨rfl, (Homotopic.bwd_fwd s _).symm.trans (hw.bwd s)⟩
  intro a b f g
  obtain ⟨n, ⟨u⟩, hn⟩ := exists_reduction_to_normal wf a
  obtain ⟨m, ⟨v⟩, hm⟩ := exists_reduction_to_normal wf b
  obtain ⟨rfl, hf⟩ := key f u v hn hm
  obtain ⟨_, hg⟩ := key g u v hn hm
  exact (hf.symm.trans hg).cancel_right v.toDeriv

/-- If the empty family is a homotopy basis, every integer-valued weight of steps has the
same sum along any two parallel steps. -/
theorem weight_eq_of_empty_basis (h : IsHomotopyBasis (R := R) fun _ _ _ _ => False)
    (w : ∀ {a b : α}, R a b → Int) {a b : α} (s t : R a b) : w s = w t := by
  let sum : ∀ {a b : α}, Deriv R a b → Int := fun f =>
    Deriv.rec (motive := fun _ _ _ => Int) (fun _ => 0) (fun s _ n => w s + n)
      (fun s _ n => - w s + n) f
  have hadd : ∀ {a b c : α} (f : Deriv R a b) (g : Deriv R b c),
      sum (f.append g) = sum f + sum g := by
    intro a b c f g
    induction f with
    | nil => exact (Int.zero_add _).symm
    | fwd s f ih =>
        show w s + sum (f.append g) = (w s + sum f) + sum g
        rw [ih]; omega
    | bwd s f ih =>
        show - w s + sum (f.append g) = (- w s + sum f) + sum g
        rw [ih]; omega
  have hinv : ∀ {a b : α} {f g : Deriv R a b},
      Homotopic (fun _ _ _ _ => False) f g → sum f = sum g := by
    intro a b f g hfg
    induction hfg with
    | cell h => exact h.elim
    | fwd_bwd s f => show w s + (- w s + sum f) = sum f; omega
    | bwd_fwd s f => show - w s + (w s + sum f) = sum f; omega
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | append _ _ ih₁ ih₂ => rw [hadd, hadd, ih₁, ih₂]
  have := hinv (h a b (.fwd s (.nil b)) (.fwd t (.nil b)))
  change w s + 0 = w t + 0 at this
  omega

/-! ### The completed groupoid rules -/

open ComputationalPaths.Path.Rewrite.GroupoidTRS (Expr)
open ComputationalPaths.Path.Rewrite.GroupoidConfluence
  (CStep CStepProp CRTC local_confluence cstep_termination)

/-- All confluence squares of `CStep`: two reductions with the same ends, each with at
least one step. -/
def cstepSquare : CellFamily CStep := fun a d f g =>
  ∃ (b c : Expr) (s : CStep a b) (t : CStep a c) (p : Reduction CStep b d)
    (q : Reduction CStep c d), f = .fwd s p.toDeriv ∧ g = .fwd t q.toDeriv

theorem nonempty_reduction_of_crtc {a b : Expr} (h : CRTC a b) :
    Nonempty (Reduction CStep a b) := by
  induction h with
  | refl a => exact ⟨.nil a⟩
  | head s _ ih =>
      obtain ⟨s⟩ := s
      obtain ⟨f⟩ := ih
      exact ⟨.cons s f⟩

/-- The confluence squares of the completed groupoid rules form a homotopy basis: any
two parallel derivations between expressions are related by them. -/
theorem cstepSquare_isHomotopyBasis : IsHomotopyBasis cstepSquare := by
  refine squares_isHomotopyBasis cstep_termination fun a b c s t => ?_
  obtain ⟨d, hb, hc⟩ := local_confluence a b c ⟨s⟩ ⟨t⟩
  obtain ⟨p⟩ := nonempty_reduction_of_crtc hb
  obtain ⟨q⟩ := nonempty_reduction_of_crtc hc
  exact ⟨d, p, q, b, c, s, t, p, q, rfl, rfl⟩

/-- Cancelling inverse steps alone does not identify all parallel derivations: the two
unit laws give different steps from `refl · refl` to `refl`. -/
theorem cstep_empty_not_homotopyBasis :
    ¬ IsHomotopyBasis (R := CStep) fun _ _ _ _ => False := by
  intro h
  have := weight_eq_of_empty_basis h
    (fun s => match s with | .trans_refl_left _ => 1 | _ => 0)
    (CStep.trans_refl_left .refl) (CStep.trans_refl_right .refl)
  exact absurd this (by decide)

end AbstractRewriting

end ComputationalPaths.Path.Rewriting
