/-
# A coherent presentation from the critical pairs

The completed groupoid rules (`CStep`) terminate and are confluent.  Such a system has a
coherent presentation: the rules, together with one 3-cell for each critical pair, relate
any two parallel derivations (Squier; Guiraud and Malbos).  `CriticalPairBasis.lean` proves
this for the 48 families of critical pairs of `CriticalPairEnum.lean`.  This file packages
the result.

## Main results

1. `CoherentPresentation`: a convergent system for `CStep` with finitely many schemas of
   3-cells that relate all parallel derivations.  `coherentPresentation_groupoid` is the
   instance with the 48 generic critical pairs.
2. `fdt_of_coherent`: such a presentation gives finite derivation type.
3. `coherent_presentation_complete`: every peak of two steps closes to a square that the
   critical cells fill.
4. `quotient_is_free_group`: expressions modulo the rules have the universal property of
   the free group on the atoms.
5. `evalPath`: the value of a derivation in a group, a `Path` between the values of its ends.

The `gen3_` definitions give the confluence diagrams of nine of the critical pairs by hand.

**Not shown**: anything about cells of dimension four, and that the 48 schemas are
irredundant.

## References

- Guiraud & Malbos, "Higher-dimensional normalisation strategies for acyclicity" (2012)
- Squier, Otto & Kobayashi, "A finiteness condition for rewriting systems" (1994)
- Malbos & Mimram, "Homological computations for term rewriting systems" (2016)
-/

import ComputationalPaths.Path.Polygraph.CriticalPairBasis
import ComputationalPaths.Path.Rewrite.Squier
import Batteries.Tactic.Alias

namespace ComputationalPaths.Path.Polygraph.CoherentPresentation

universe u

open Rewrite.GroupoidTRS (Expr RTC)
open Rewrite.GroupoidConfluence (CStep CStepProp CRTC ExprRwEq canon toRW confluence
  cstep_termination reach_canon toRW_invariant toRW_invariant_rtc
  local_confluence exprRwEq_of_crtc rwAppend)
open Rewrite.Squier (CriticalPair)
open Rewrite.CriticalPairEnum (CPFamily)
open Rewriting.AbstractRewriting (Reduction)
open CriticalPairBasis (Schema HasFiniteDerivationType instances criticalSchemas criticalCells
  criticalSchemas_connect)

/-! ## Abstract Framework: Convergent Presentations -/

/-- A convergent rewriting relation on expressions: confluent and terminating.  Only the
relation is recorded, not a set of rules. -/
structure Convergent2Polygraph where
  /-- The step relation -/
  step : Expr → Expr → Prop
  /-- Termination: the step relation is well-founded -/
  terminating : WellFounded (fun q p => step p q)
  /-- Confluence: any two reduction sequences from a common source join -/
  confluent : ∀ a b c, RTC step a b → RTC step a c →
    ∃ d, RTC step b d ∧ RTC step c d

/-- The completed groupoid TRS is a convergent 2-polygraph. -/
noncomputable def groupoidPolygraph : Convergent2Polygraph where
  step := CStepProp
  terminating := cstep_termination
  confluent := confluence

/-! ## Confluence diagrams of critical pairs -/

/-- A confluence diagram: two steps from one source and a join of their targets.  The two
steps need not form a critical pair. -/
structure Generating3Cell where
  /-- The critical pair source -/
  source : Expr
  /-- Left reduct -/
  left : Expr
  /-- Right reduct -/
  right : Expr
  /-- Common join target -/
  nf : Expr
  /-- The step to the left reduct -/
  step_left : CStep source left
  /-- The step to the right reduct -/
  step_right : CStep source right
  /-- Left reduct reduces to join target -/
  join_left : CRTC left nf
  /-- Right reduct reduces to join target -/
  join_right : CRTC right nf

/-! ## Nine of the diagrams -/

/-- CP1: `trans_refl_left` vs `trans_assoc` on `trans (trans refl p) q`. -/
noncomputable def gen3_refl_left_assoc (p q : Expr) : Generating3Cell where
  source := .trans (.trans .refl p) q
  left := .trans p q
  right := .trans .refl (.trans p q)
  nf := .trans p q
  step_left := .trans_congr_left q (.trans_refl_left p)
  step_right := .trans_assoc .refl p q
  join_left := .refl _
  join_right := CRTC.single (.trans_refl_left (.trans p q))

/-- CP2: `trans_symm` vs `trans_assoc` on `trans (trans p (symm p)) q`. -/
noncomputable def gen3_symm_assoc (p q : Expr) : Generating3Cell where
  source := .trans (.trans p (.symm p)) q
  left := .trans .refl q
  right := .trans p (.trans (.symm p) q)
  nf := q
  step_left := .trans_congr_left q (.trans_symm p)
  step_right := .trans_assoc p (.symm p) q
  join_left := CRTC.single (.trans_refl_left q)
  join_right := CRTC.single (.trans_cancel_left p q)

/-- CP3: `symm_trans` vs `trans_assoc` on `trans (trans (symm p) p) q`. -/
noncomputable def gen3_symm_trans_assoc (p q : Expr) : Generating3Cell where
  source := .trans (.trans (.symm p) p) q
  left := .trans .refl q
  right := .trans (.symm p) (.trans p q)
  nf := q
  step_left := .trans_congr_left q (.symm_trans p)
  step_right := .trans_assoc (.symm p) p q
  join_left := CRTC.single (.trans_refl_left q)
  join_right := CRTC.single (.trans_cancel_right p q)

/-- CP4: `trans_refl_right` vs `trans_assoc` on `trans (trans p refl) q`. -/
noncomputable def gen3_refl_right_assoc (p q : Expr) : Generating3Cell where
  source := .trans (.trans p .refl) q
  left := .trans p q
  right := .trans p (.trans .refl q)
  nf := .trans p q
  step_left := .trans_congr_left q (.trans_refl_right p)
  step_right := .trans_assoc p .refl q
  join_left := .refl _
  join_right := CRTC.trans_congr_right p (CRTC.single (.trans_refl_left q))

/-- CP5: `trans_assoc` overlap (Mac Lane pentagon) on `trans (trans (trans p q) r) s`. -/
noncomputable def gen3_assoc_assoc (p q r s : Expr) : Generating3Cell where
  source := .trans (.trans (.trans p q) r) s
  left := .trans (.trans p q) (.trans r s)
  right := .trans (.trans p (.trans q r)) s
  nf := .trans p (.trans q (.trans r s))
  step_left := .trans_assoc (.trans p q) r s
  step_right := .trans_congr_left s (.trans_assoc p q r)
  join_left := CRTC.single (.trans_assoc p q (.trans r s))
  join_right :=
    (CRTC.single (.trans_assoc p (.trans q r) s)).trans
      (CRTC.trans_congr_right p (CRTC.single (.trans_assoc q r s)))

/-- CP6: `symm_trans_congr` vs `symm_congr ∘ trans_refl_left` on `symm (trans refl p)`. -/
noncomputable def gen3_symm_congr_refl_left (p : Expr) : Generating3Cell where
  source := .symm (.trans .refl p)
  left := .trans (.symm p) (.symm .refl)
  right := .symm p
  nf := .symm p
  step_left := .symm_trans_congr .refl p
  step_right := .symm_congr (.trans_refl_left p)
  join_left :=
    (CRTC.trans_congr_right (.symm p) (CRTC.single .symm_refl)).trans
      (CRTC.single (.trans_refl_right _))
  join_right := .refl _

/-- CP7: `symm_trans_congr` vs `symm_congr ∘ trans_refl_right` on `symm (trans p refl)`. -/
noncomputable def gen3_symm_congr_refl_right (p : Expr) : Generating3Cell where
  source := .symm (.trans p .refl)
  left := .trans (.symm .refl) (.symm p)
  right := .symm p
  nf := .symm p
  step_left := .symm_trans_congr p .refl
  step_right := .symm_congr (.trans_refl_right p)
  join_left :=
    (CRTC.trans_congr_left (.symm p) (CRTC.single .symm_refl)).trans
      (CRTC.single (.trans_refl_left _))
  join_right := .refl _

/-- CP8: `trans_cancel_left` vs `trans_assoc` on `trans (trans p (trans (symm p) q)) r`. -/
noncomputable def gen3_cancel_left_assoc (p q r : Expr) : Generating3Cell where
  source := .trans (.trans p (.trans (.symm p) q)) r
  left := .trans q r
  right := .trans p (.trans (.trans (.symm p) q) r)
  nf := .trans q r
  step_left := .trans_congr_left r (.trans_cancel_left p q)
  step_right := .trans_assoc p (.trans (.symm p) q) r
  join_left := .refl _
  join_right :=
    (CRTC.trans_congr_right p
      (CRTC.single (.trans_assoc (.symm p) q r))).trans
      (CRTC.single (.trans_cancel_left p (.trans q r)))

/-- CP9: `trans_cancel_right` vs `trans_assoc` on `trans (trans (symm p) (trans p q)) r`. -/
noncomputable def gen3_cancel_right_assoc (p q r : Expr) : Generating3Cell where
  source := .trans (.trans (.symm p) (.trans p q)) r
  left := .trans q r
  right := .trans (.symm p) (.trans (.trans p q) r)
  nf := .trans q r
  step_left := .trans_congr_left r (.trans_cancel_right p q)
  step_right := .trans_assoc (.symm p) (.trans p q) r
  join_left := .refl _
  join_right :=
    (CRTC.trans_congr_right (.symm p)
      (CRTC.single (.trans_assoc p q r))).trans
      (CRTC.single (.trans_cancel_right p (.trans q r)))

/-! ## The coherent presentation -/

/-- A coherent presentation of the completed groupoid rules: a convergent system with the
steps of `CStep`, and a finite list of schemas of 3-cells whose substitution instances,
with the structural laws, relate any two parallel derivations. -/
structure CoherentPresentation where
  /-- The rewriting relation -/
  poly : Convergent2Polygraph
  /-- It is the relation whose derivations `RwEqDeriv` records -/
  step_iff : ∀ p q : Expr, poly.step p q ↔ CStepProp p q
  /-- The generating 3-cells -/
  generators : List Schema
  /-- Any two parallel derivations are related by the generators -/
  generates : ∀ {e₁ e₂ : Expr} (d₁ d₂ : RwEqDeriv e₁ e₂), CellEquiv (instances generators) d₁ d₂

/-- The number of generating 3-cells. -/
def CoherentPresentation.numGenerators (P : CoherentPresentation) : Nat := P.generators.length

/-- The coherent presentation with one generating 3-cell for each of the 48 families of
critical pairs. -/
noncomputable def coherentPresentation_groupoid : CoherentPresentation where
  poly := groupoidPolygraph
  step_iff := fun _ _ => Iff.rfl
  generators := criticalSchemas
  generates := criticalSchemas_connect

/-! ## Finite derivation type -/

/-- A coherent presentation gives **finite derivation type**: the relations between
derivations are generated by finitely many schemas. -/
theorem fdt_of_coherent (P : CoherentPresentation) : HasFiniteDerivationType :=
  ⟨P.generators, P.generates⟩

/-! ## The cells of the presentation

| Dimension | Cells | Generators |
|-----------|-------|------------|
| 1 | expressions | the atoms |
| 2 | derivations | the 10 rules |
| 3 | relations between derivations | the 48 critical pairs |

Cells of dimension four are not considered. -/

/-- The presentation has 48 generating 3-cells, and it needs some: the structural laws alone
do not relate all parallel derivations.  That each of the 48 is needed is not shown. -/
theorem coherentPresentation_needs_generators :
    coherentPresentation_groupoid.numGenerators = 48 ∧
      ¬ ∀ {e₁ e₂ : Expr} (d₁ d₂ : RwEqDeriv e₁ e₂), DerivEquiv d₁ d₂ :=
  ⟨rfl, fun h => d_left_not_derivEquiv_d_right (h _ _)⟩

/-- Convergence of the groupoid polygraph: confluence + termination. -/
theorem convergence :
    (∀ a b c : Expr, CRTC a b → CRTC a c → ∃ d, CRTC b d ∧ CRTC c d) ∧
    WellFounded (fun q p : Expr => CStepProp p q) :=
  ⟨confluence, cstep_termination⟩

/-! ## Peaks and normal forms -/

/-- The join target of the first diagram has the same reduced word as its source. -/
theorem gen3_join_correct (p q : Expr) :
    toRW (gen3_refl_left_assoc p q).nf = toRW (gen3_refl_left_assoc p q).source := by
  simp [gen3_refl_left_assoc, toRW]

/-- Every peak of two steps closes to a square, and the critical cells relate its two
sides. -/
theorem coherent_presentation_complete {a b c : Expr} (s : CStep a b) (t : CStep a c) :
    ∃ (d : Expr) (f : Reduction CStep b d) (g : Reduction CStep c d),
      CellEquiv criticalCells ((RwEqDeriv.ofStep s).trans (.ofReduction f))
        ((RwEqDeriv.ofStep t).trans (.ofReduction g)) := by
  obtain ⟨d, f, g, h⟩ := CriticalPairBasis.Hom.square (X := criticalCells)
    (fun _ _ _ _ h => h) (Rewrite.CriticalPairEnum.peak_cover s t)
  rw [CriticalPairBasis.Hom.red_eq, CriticalPairBasis.Hom.red_eq] at h
  exact ⟨d, f, g, CriticalPairBasis.Hom.mk_eq.1 h⟩

/-! ## The quotient is the free group -/

/-- The operations of a group with their laws.  The remaining laws follow. -/
structure GroupLaws {G : Type u} (mul : G → G → G) (one : G) (inv : G → G) : Prop where
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  inv_mul : ∀ x, mul (inv x) x = one

namespace GroupLaws

variable {G : Type u} {mul : G → G → G} {one : G} {inv : G → G} (h : GroupLaws mul one inv)
include h

theorem inv_mul_cancel (x y : G) : mul (inv x) (mul x y) = y := by
  rw [← h.mul_assoc, h.inv_mul, h.one_mul]

theorem mul_inv (x : G) : mul x (inv x) = one := by
  rw [← h.inv_mul_cancel (inv x) (mul x (inv x)), h.inv_mul_cancel x (inv x), h.inv_mul]

theorem mul_one (x : G) : mul x one = x := by
  rw [← h.inv_mul x, ← h.mul_assoc, h.mul_inv, h.one_mul]

theorem eq_inv {x y : G} (e : mul x y = one) : y = inv x := by
  rw [← h.inv_mul_cancel x y, e, h.mul_one]

end GroupLaws

/-- The value of an expression in a group, for given values of the atoms. -/
def evalExpr {G : Type u} (mul : G → G → G) (one : G) (inv : G → G) (g : Nat → G) : Expr → G
  | .atom n => g n
  | .refl => one
  | .symm e => inv (evalExpr mul one inv g e)
  | .trans e₁ e₂ => mul (evalExpr mul one inv g e₁) (evalExpr mul one inv g e₂)

theorem evalExpr_step {G : Type u} {mul : G → G → G} {one : G} {inv : G → G}
    (h : GroupLaws mul one inv) (g : Nat → G) {p q : Expr} (s : CStep p q) :
    evalExpr mul one inv g p = evalExpr mul one inv g q := by
  induction s with
  | symm_refl => exact (h.eq_inv (h.one_mul one)).symm
  | symm_symm p => exact (h.eq_inv (h.inv_mul _)).symm
  | trans_refl_left p => exact h.one_mul _
  | trans_refl_right p => exact h.mul_one _
  | trans_symm p => exact h.mul_inv _
  | symm_trans p => exact h.inv_mul _
  | symm_trans_congr p q =>
      refine (h.eq_inv ?_).symm
      simp only [evalExpr]
      rw [h.mul_assoc, ← h.mul_assoc _ (inv _) (inv _), h.mul_inv, h.one_mul, h.mul_inv]
  | trans_assoc p q r => exact h.mul_assoc _ _ _
  | trans_cancel_left p q =>
      simp only [evalExpr]; rw [← h.mul_assoc, h.mul_inv, h.one_mul]
  | trans_cancel_right p q => exact h.inv_mul_cancel _ _
  | symm_congr _ ih => simp only [evalExpr, ih]
  | trans_congr_left _ _ ih => simp only [evalExpr, ih]
  | trans_congr_right _ _ ih => simp only [evalExpr, ih]

/-- The value of a derivation in a group: a `Path` between the values of its two ends.  Each rule
gives one step, and `symm`, composition and contexts go to the operations on `Path`s. -/
noncomputable def evalPath {G : Type u} {mul : G → G → G} {one : G} {inv : G → G}
    (h : GroupLaws mul one inv) (g : Nat → G) : {p q : Expr} → RwEqDeriv p q →
      Path (evalExpr mul one inv g p) (evalExpr mul one inv g q)
  | _, _, .symm_refl => .stepChain (evalExpr_step h g .symm_refl)
  | _, _, .symm_symm p => .stepChain (evalExpr_step h g (.symm_symm p))
  | _, _, .trans_refl_left p => .stepChain (evalExpr_step h g (.trans_refl_left p))
  | _, _, .trans_refl_right p => .stepChain (evalExpr_step h g (.trans_refl_right p))
  | _, _, .trans_symm p => .stepChain (evalExpr_step h g (.trans_symm p))
  | _, _, .symm_trans p => .stepChain (evalExpr_step h g (.symm_trans p))
  | _, _, .symm_trans_congr p q => .stepChain (evalExpr_step h g (.symm_trans_congr p q))
  | _, _, .trans_assoc p q r => .stepChain (evalExpr_step h g (.trans_assoc p q r))
  | _, _, .trans_cancel_left p q => .stepChain (evalExpr_step h g (.trans_cancel_left p q))
  | _, _, .trans_cancel_right p q => .stepChain (evalExpr_step h g (.trans_cancel_right p q))
  | _, _, .symm_congr d => Path.congrArg inv (evalPath h g d)
  | _, _, .trans_congr_left r d =>
      Path.congrArg (fun x => mul x (evalExpr mul one inv g r)) (evalPath h g d)
  | _, _, .trans_congr_right p d =>
      Path.congrArg (mul (evalExpr mul one inv g p)) (evalPath h g d)
  | _, _, .symm d => Path.symm (evalPath h g d)
  | _, _, .trans d₁ d₂ => Path.trans (evalPath h g d₁) (evalPath h g d₂)

/-- Expressions modulo the rules. -/
abbrev ExprQuotient := Rewrite.GroupoidConfluence.ExprRwQuot

namespace ExprQuotient

/-- The product induced by `trans`. -/
def mul : ExprQuotient → ExprQuotient → ExprQuotient :=
  Quot.lift (fun p => Quot.lift (fun q => Quot.mk _ (p.trans q))
      fun _ _ h => Quot.sound (RwEqDeriv.exprRwEq_transCongrRight p h))
    fun _ _ h => funext fun x => Quot.inductionOn x fun q =>
      Quot.sound (RwEqDeriv.exprRwEq_transCongrLeft q h)

/-- The class of `refl`. -/
def one : ExprQuotient := Quot.mk _ .refl

/-- The inverse induced by `symm`. -/
def inv : ExprQuotient → ExprQuotient :=
  Quot.lift (fun p => Quot.mk _ p.symm) fun _ _ h => Quot.sound (RwEqDeriv.exprRwEq_symmCongr h)

theorem groupLaws : GroupLaws mul one inv where
  mul_assoc x y z := Quot.inductionOn x fun p => Quot.inductionOn y fun q =>
    Quot.inductionOn z fun r => Quot.sound (.step (.trans_assoc p q r))
  one_mul x := Quot.inductionOn x fun p => Quot.sound (.step (.trans_refl_left p))
  inv_mul x := Quot.inductionOn x fun p => Quot.sound (.step (.symm_trans p))

end ExprQuotient

/-- **Expressions modulo the rules are the free group on the atoms.**  They form a group, and
every map from the atoms to a group extends to a unique homomorphism. -/
theorem quotient_is_free_group :
    GroupLaws ExprQuotient.mul ExprQuotient.one ExprQuotient.inv ∧
    ∀ {G : Type u} {mul : G → G → G} {one : G} {inv : G → G}, GroupLaws mul one inv →
      ∀ g : Nat → G, ∃ φ : ExprQuotient → G,
        ((∀ n, φ (Quot.mk _ (.atom n)) = g n) ∧
          ∀ x y, φ (ExprQuotient.mul x y) = mul (φ x) (φ y)) ∧
        ∀ ψ : ExprQuotient → G, (∀ n, ψ (Quot.mk _ (.atom n)) = g n) →
          (∀ x y, ψ (ExprQuotient.mul x y) = mul (ψ x) (ψ y)) → ψ = φ := by
  refine ⟨ExprQuotient.groupLaws, fun {G mul one inv} h g => ?_⟩
  have key : ∀ {p q : Expr}, ExprRwEq p q →
      evalExpr mul one inv g p = evalExpr mul one inv g q := by
    intro p q e
    induction e with
    | refl _ => rfl
    | step s => exact evalExpr_step h g s
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine ⟨Quot.lift (evalExpr mul one inv g) fun _ _ => key, ⟨fun _ => rfl, ?_⟩, ?_⟩
  · intro x y
    induction x using Quot.ind
    induction y using Quot.ind
    rfl
  · intro ψ hatom hmul
    have hone : ψ ExprQuotient.one = one := by
      have e := hmul ExprQuotient.one ExprQuotient.one
      rw [ExprQuotient.groupLaws.one_mul] at e
      rw [← h.inv_mul_cancel (ψ ExprQuotient.one) (ψ ExprQuotient.one), ← e, h.inv_mul]
    funext x
    induction x using Quot.ind with
    | _ p =>
      show ψ (Quot.mk _ p) = evalExpr mul one inv g p
      induction p with
      | atom n => exact hatom n
      | refl => exact hone
      | symm p ih =>
          have e := hmul (Quot.mk _ p) (ExprQuotient.inv (Quot.mk _ p))
          rw [ExprQuotient.groupLaws.mul_inv, hone] at e
          rw [evalExpr, ← ih]
          exact h.eq_inv e.symm
      | trans p q ihp ihq =>
          rw [evalExpr, ← ihp, ← ihq]
          exact hmul (Quot.mk _ p) (Quot.mk _ q)

/-! ## Former names -/

@[deprecated coherentPresentation_needs_generators (since := "2026-12-23")]
alias polygraph_dimension_three := coherentPresentation_needs_generators

end ComputationalPaths.Path.Polygraph.CoherentPresentation
