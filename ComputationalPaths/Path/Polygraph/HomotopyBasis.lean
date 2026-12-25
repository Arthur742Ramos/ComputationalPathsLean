/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Polygraph.CoherentPresentation
import Batteries.Tactic.Alias

/-!
# Homotopy bases for the groupoid rules

A homotopy basis is a set of 3-cells that relates any two parallel derivations.  The
generic critical pairs of the 48 families in `CriticalPairEnum.lean` form one
(`groupoidHomotopyBasis`, from `CriticalPairBasis.lean`).

The second part of the file looks at nine of the families, the ones that `Generator3CellT`
lists by name, with explicit cells, joins and reduced words.  These nine alone are not a
homotopy basis (`nine_generator_families_not_basis`).

## Main Results

1. `HomotopyBasis`, `groupoidHomotopyBasis`: the definition and the instance with 48 cells.
2. `generator_family_witness`: an explicit 3-cell for each of the nine families.
3. `proofRelevantCoherentPresentation3d`: the presentation with rules, critical pairs and the
   existence of a cell between any two parallel derivations, together with the data of the
   nine families.
4. `coherentPresentation3d`: the same without the data of the nine families.

**Not shown**: that the 48 cells are irredundant, and anything about cells of dimension
four or above.

## References

- Guiraud & Malbos, "Higher-dimensional normalisation strategies for
  acyclicity" (Advances in Mathematics, 2012)
- Guiraud & Malbos, "Coherence in monoidal track categories" (2009)
- Lafont & Métayer, "Polygraphic resolutions and homology of monoids" (2009)
-/

namespace ComputationalPaths.Path.Polygraph.HomotopyBasis

open Rewrite.GroupoidTRS (Expr RTC)
open Rewrite.GroupoidConfluence (CStep CStepProp CRTC ExprRwEq canon toRW confluence
  cstep_termination reach_canon toRW_invariant toRW_invariant_rtc
  local_confluence exprRwEq_of_crtc rwAppend)
open Polygraph (RwEqDeriv DerivEquiv DerivEquivT CellEquiv RuleName Generator3CellT
  cp_refl_left_assoc_left cp_refl_left_assoc_right
  cp_symm_assoc_left cp_symm_assoc_right
  cp_symm_trans_assoc_left cp_symm_trans_assoc_right
  cp_refl_right_assoc_left cp_refl_right_assoc_right
  cp_assoc_assoc_left cp_assoc_assoc_right
  cp_symm_congr_refl_left_left cp_symm_congr_refl_left_right
  cp_symm_congr_refl_right_left cp_symm_congr_refl_right_right
  cp_cancel_left_assoc_left cp_cancel_left_assoc_right
  cp_cancel_right_assoc_left cp_cancel_right_assoc_right)
open Rewrite.CriticalPairEnum (CPFamily)
open CriticalPairBasis (Schema instances criticalSchemas criticalSchemas_connect
  nonempty_derivEquivT)
open CoherentPresentation (Generating3Cell
  gen3_refl_left_assoc gen3_symm_assoc gen3_symm_trans_assoc
  gen3_refl_right_assoc gen3_assoc_assoc
  gen3_symm_congr_refl_left gen3_symm_congr_refl_right
  gen3_cancel_left_assoc gen3_cancel_right_assoc)

local notation "eRefl" => Rewrite.GroupoidTRS.Expr.refl
local notation "eSymm" => Rewrite.GroupoidTRS.Expr.symm
local notation "eTrans" => Rewrite.GroupoidTRS.Expr.trans

/-! ## Definition of Homotopy Basis -/

/-- A homotopy basis for the completed groupoid rules: finitely many schemas of 3-cells
whose substitution instances, with the structural laws, relate any two parallel
derivations. -/
structure HomotopyBasis where
  /-- The generating 3-cells -/
  generators : List Schema
  /-- They relate any two parallel derivations -/
  generates : ∀ {e₁ e₂ : Expr} (d₁ d₂ : RwEqDeriv e₁ e₂), CellEquiv (instances generators) d₁ d₂

/-- The homotopy basis given by the generic critical pairs of the 48 families. -/
noncomputable def groupoidHomotopyBasis : HomotopyBasis where
  generators := criticalSchemas
  generates := criticalSchemas_connect

/-- A homotopy basis can't be empty. -/
theorem HomotopyBasis.generators_ne_nil (B : HomotopyBasis) : B.generators ≠ [] := fun h =>
  CriticalPairBasis.no_schemas_not_enough fun d₁ d₂ => h ▸ B.generates d₁ d₂

/-! ## Nine of the families

These are the overlaps of `trans_assoc` with itself, the unit, inverse and cancellation
rules, and of `symm_trans_congr` with the unit rules. -/

/-- Names for the nine families. -/
inductive GeneratorFamily where
  | refl_left_assoc     : GeneratorFamily  -- CP1: trans_refl_left ↔ trans_assoc
  | symm_assoc          : GeneratorFamily  -- CP2: trans_symm ↔ trans_assoc
  | symm_trans_assoc    : GeneratorFamily  -- CP3: symm_trans ↔ trans_assoc
  | refl_right_assoc    : GeneratorFamily  -- CP4: trans_refl_right ↔ trans_assoc
  | assoc_assoc         : GeneratorFamily  -- CP5: trans_assoc ↔ trans_assoc (pentagon)
  | symm_congr_refl_l   : GeneratorFamily  -- CP6: symm_trans_congr ↔ symm_congr∘refl_left
  | symm_congr_refl_r   : GeneratorFamily  -- CP7: symm_trans_congr ↔ symm_congr∘refl_right
  | cancel_left_assoc   : GeneratorFamily  -- CP8: trans_cancel_left ↔ trans_assoc
  | cancel_right_assoc  : GeneratorFamily  -- CP9: trans_cancel_right ↔ trans_assoc
  deriving DecidableEq, Repr

/-- The family of critical pairs that a name stands for. -/
def GeneratorFamily.toCPFamily : GeneratorFamily → CPFamily
  | .refl_left_assoc => .refl_left_assoc
  | .symm_assoc => .symm_assoc
  | .symm_trans_assoc => .symm_trans_assoc
  | .refl_right_assoc => .refl_right_assoc
  | .assoc_assoc => .assoc_assoc
  | .symm_congr_refl_l => .symm_congr_refl_left
  | .symm_congr_refl_r => .symm_congr_refl_right
  | .cancel_left_assoc => .cancel_left_assoc
  | .cancel_right_assoc => .cancel_right_assoc

/-- There are exactly nine names, and they stand for the families in `nineFamilies`, each
once. -/
theorem generator_family_count :
    nineFamilies.length = 9 ∧ nineFamilies.Nodup ∧
      ∀ f, f ∈ nineFamilies ↔ ∃ g : GeneratorFamily, g.toCPFamily = f := by
  refine ⟨rfl, by decide, fun f => ⟨fun h => ?_, ?_⟩⟩
  · cases f <;> first
      | exact absurd h (by decide)
      | exact ⟨.refl_left_assoc, rfl⟩ | exact ⟨.symm_assoc, rfl⟩ | exact ⟨.symm_trans_assoc, rfl⟩
      | exact ⟨.refl_right_assoc, rfl⟩ | exact ⟨.assoc_assoc, rfl⟩
      | exact ⟨.symm_congr_refl_l, rfl⟩ | exact ⟨.symm_congr_refl_r, rfl⟩
      | exact ⟨.cancel_left_assoc, rfl⟩ | exact ⟨.cancel_right_assoc, rfl⟩
  · rintro ⟨g, rfl⟩
    cases g <;> decide

/-- The cells of the nine families do not relate all parallel derivations, so these families
alone are not a homotopy basis. -/
theorem nine_generator_families_not_basis :
    ¬ ∀ (e₁ e₂ : Expr) (d₁ d₂ : RwEqDeriv e₁ e₂),
      CellEquiv (fun a b f g => ∃ c : GeneratorFamily, CriticalCell c.toCPFamily a b f g)
        d₁ d₂ := by
  intro h
  refine nine_families_not_enough fun e₁ e₂ d₁ d₂ =>
    CriticalPairBasis.CellEquiv.mono ?_ (h _ _ d₁ d₂)
  rintro _ _ _ _ ⟨c, hc⟩
  exact ⟨_, (generator_family_count.2.2 _).2 ⟨c, rfl⟩, hc⟩

/-- Dependent type of explicit Type-valued 3-cell witnesses for a named
    generator family. -/
def GeneratorWitnessType :
    GeneratorFamily → Type
    | .refl_left_assoc => ∀ p q,
        Generator3CellT (cp_refl_left_assoc_left p q) (cp_refl_left_assoc_right p q)
    | .symm_assoc => ∀ p q,
        Generator3CellT (cp_symm_assoc_left p q) (cp_symm_assoc_right p q)
    | .symm_trans_assoc => ∀ p q,
        Generator3CellT (cp_symm_trans_assoc_left p q) (cp_symm_trans_assoc_right p q)
    | .refl_right_assoc => ∀ p q,
        Generator3CellT (cp_refl_right_assoc_left p q) (cp_refl_right_assoc_right p q)
    | .assoc_assoc => ∀ p q r s,
        Generator3CellT (cp_assoc_assoc_left p q r s) (cp_assoc_assoc_right p q r s)
    | .symm_congr_refl_l => ∀ p,
        Generator3CellT (cp_symm_congr_refl_left_left p) (cp_symm_congr_refl_left_right p)
    | .symm_congr_refl_r => ∀ p,
        Generator3CellT (cp_symm_congr_refl_right_left p) (cp_symm_congr_refl_right_right p)
    | .cancel_left_assoc => ∀ p q r,
        Generator3CellT (cp_cancel_left_assoc_left p q r) (cp_cancel_left_assoc_right p q r)
    | .cancel_right_assoc => ∀ p q r,
        Generator3CellT (cp_cancel_right_assoc_left p q r) (cp_cancel_right_assoc_right p q r)

/-- Each named generator family has an explicit Type-valued 3-cell witness on
    the derivation syntax side. -/
def generator_family_witness :
    ∀ (fam : GeneratorFamily), GeneratorWitnessType fam
    := by
  intro fam
  match fam with
  | .refl_left_assoc => intro p q; exact .refl_left_assoc p q
  | .symm_assoc => intro p q; exact .symm_assoc p q
  | .symm_trans_assoc => intro p q; exact .symm_trans_assoc p q
  | .refl_right_assoc => intro p q; exact .refl_right_assoc p q
  | .assoc_assoc => intro p q r s; exact .assoc_assoc p q r s
  | .symm_congr_refl_l => intro p; exact .symm_congr_refl_left p
  | .symm_congr_refl_r => intro p; exact .symm_congr_refl_right p
  | .cancel_left_assoc => intro p q r; exact .cancel_left_assoc p q r
  | .cancel_right_assoc => intro p q r; exact .cancel_right_assoc p q r

/-- Dependent proposition asserting that a named family resolves its critical
    pair by reduction to a common normal form. -/
def GeneratorResolutionType :
    GeneratorFamily → Prop
  | .refl_left_assoc => ∀ p q, ∃ nf,
      CRTC (eTrans p q) nf ∧ CRTC (eTrans eRefl (eTrans p q)) nf
  | .symm_assoc => ∀ p q, ∃ nf,
      CRTC (eTrans eRefl q) nf ∧ CRTC (eTrans p (eTrans (eSymm p) q)) nf
  | .symm_trans_assoc => ∀ p q, ∃ nf,
      CRTC (eTrans eRefl q) nf ∧ CRTC (eTrans (eSymm p) (eTrans p q)) nf
  | .refl_right_assoc => ∀ p q, ∃ nf,
      CRTC (eTrans p q) nf ∧ CRTC (eTrans p (eTrans eRefl q)) nf
  | .assoc_assoc => ∀ p q r s, ∃ nf,
      CRTC (eTrans (eTrans p q) (eTrans r s)) nf ∧
      CRTC (eTrans (eTrans p (eTrans q r)) s) nf
  | .symm_congr_refl_l => ∀ p, ∃ nf,
      CRTC (eTrans (eSymm p) (eSymm eRefl)) nf ∧ CRTC (eSymm p) nf
  | .symm_congr_refl_r => ∀ p, ∃ nf,
      CRTC (eTrans (eSymm eRefl) (eSymm p)) nf ∧ CRTC (eSymm p) nf
  | .cancel_left_assoc => ∀ p q r, ∃ nf,
      CRTC (eTrans q r) nf ∧ CRTC (eTrans p (eTrans (eTrans (eSymm p) q) r)) nf
  | .cancel_right_assoc => ∀ p q r, ∃ nf,
      CRTC (eTrans q r) nf ∧ CRTC (eTrans (eSymm p) (eTrans (eTrans p q) r)) nf

/-- Dependent proposition asserting that the two derivation branches of a named
    generator family preserve the free-group semantics `toRW`. -/
def GeneratorSemanticType :
    GeneratorFamily → Prop
  | .refl_left_assoc => ∀ p q,
      toRW (eTrans (eTrans eRefl p) q) = toRW (eTrans p q) ∧
      toRW (eTrans (eTrans eRefl p) q) = toRW (eTrans p q)
  | .symm_assoc => ∀ p q,
      toRW (eTrans (eTrans p (eSymm p)) q) = toRW q ∧
      toRW (eTrans (eTrans p (eSymm p)) q) = toRW q
  | .symm_trans_assoc => ∀ p q,
      toRW (eTrans (eTrans (eSymm p) p) q) = toRW q ∧
      toRW (eTrans (eTrans (eSymm p) p) q) = toRW q
  | .refl_right_assoc => ∀ p q,
      toRW (eTrans (eTrans p eRefl) q) = toRW (eTrans p q) ∧
      toRW (eTrans (eTrans p eRefl) q) = toRW (eTrans p q)
  | .assoc_assoc => ∀ p q r s,
      toRW (eTrans (eTrans (eTrans p q) r) s) = toRW (eTrans p (eTrans q (eTrans r s))) ∧
      toRW (eTrans (eTrans (eTrans p q) r) s) = toRW (eTrans p (eTrans q (eTrans r s)))
  | .symm_congr_refl_l => ∀ p,
      toRW (eSymm (eTrans eRefl p)) = toRW (eSymm p) ∧
      toRW (eSymm (eTrans eRefl p)) = toRW (eSymm p)
  | .symm_congr_refl_r => ∀ p,
      toRW (eSymm (eTrans p eRefl)) = toRW (eSymm p) ∧
      toRW (eSymm (eTrans p eRefl)) = toRW (eSymm p)
  | .cancel_left_assoc => ∀ p q r,
      toRW (eTrans (eTrans p (eTrans (eSymm p) q)) r) = toRW (eTrans q r) ∧
      toRW (eTrans (eTrans p (eTrans (eSymm p) q)) r) = toRW (eTrans q r)
  | .cancel_right_assoc => ∀ p q r,
      toRW (eTrans (eTrans (eSymm p) (eTrans p q)) r) = toRW (eTrans q r) ∧
      toRW (eTrans (eTrans (eSymm p) (eTrans p q)) r) = toRW (eTrans q r)

/-- Each generator family resolves a critical pair (the generating 3-cell
    witnesses joinability). -/
theorem generator_resolves :
    ∀ (fam : GeneratorFamily),
    GeneratorResolutionType fam := by
  intro fam
  match fam with
  | .refl_left_assoc =>
    intro p q; exact ⟨.trans p q, .refl _, CRTC.single (.trans_refl_left _)⟩
  | .symm_assoc =>
    intro p q; exact ⟨q, CRTC.single (.trans_refl_left _), CRTC.single (.trans_cancel_left _ _)⟩
  | .symm_trans_assoc =>
    intro p q; exact ⟨q, CRTC.single (.trans_refl_left _), CRTC.single (.trans_cancel_right _ _)⟩
  | .refl_right_assoc =>
    intro p q; exact ⟨.trans p q, .refl _,
      CRTC.trans_congr_right p (CRTC.single (.trans_refl_left _))⟩
  | .assoc_assoc =>
    intro p q r s
    exact ⟨.trans p (.trans q (.trans r s)),
           CRTC.single (.trans_assoc p q _),
           (CRTC.single (.trans_assoc p (.trans q r) s)).trans
             (CRTC.trans_congr_right p (CRTC.single (.trans_assoc q r s)))⟩
  | .symm_congr_refl_l =>
    intro p
    exact ⟨.symm p,
           (CRTC.trans_congr_right (.symm p) (CRTC.single .symm_refl)).trans
             (CRTC.single (.trans_refl_right _)),
           .refl _⟩
  | .symm_congr_refl_r =>
    intro p
    exact ⟨.symm p,
           (CRTC.trans_congr_left (.symm p) (CRTC.single .symm_refl)).trans
             (CRTC.single (.trans_refl_left _)),
           .refl _⟩
  | .cancel_left_assoc =>
    intro p q r
    exact ⟨.trans q r, .refl _,
           (CRTC.trans_congr_right p (CRTC.single (.trans_assoc (.symm p) q r))).trans
             (CRTC.single (.trans_cancel_left p _))⟩
  | .cancel_right_assoc =>
    intro p q r
    exact ⟨.trans q r, .refl _,
           (CRTC.trans_congr_right (.symm p) (CRTC.single (.trans_assoc p q r))).trans
              (CRTC.single (.trans_cancel_right p _))⟩

/-- The explicit derivation witnesses for each generator family are sound with
    respect to the free-group semantics used in the confluence proof. -/
theorem generator_family_semantics :
    ∀ (fam : GeneratorFamily), GeneratorSemanticType fam := by
  intro fam
  match fam with
  | .refl_left_assoc =>
      intro p q
      constructor
      · simpa using RwEqDeriv.toRW_eq (cp_refl_left_assoc_left p q)
      · simpa using RwEqDeriv.toRW_eq (cp_refl_left_assoc_right p q)
  | .symm_assoc =>
      intro p q
      constructor
      · simpa using RwEqDeriv.toRW_eq (cp_symm_assoc_left p q)
      · simpa using RwEqDeriv.toRW_eq (cp_symm_assoc_right p q)
  | .symm_trans_assoc =>
      intro p q
      constructor
      · simpa using RwEqDeriv.toRW_eq (cp_symm_trans_assoc_left p q)
      · simpa using RwEqDeriv.toRW_eq (cp_symm_trans_assoc_right p q)
  | .refl_right_assoc =>
      intro p q
      constructor
      · simpa using RwEqDeriv.toRW_eq (cp_refl_right_assoc_left p q)
      · simpa using RwEqDeriv.toRW_eq (cp_refl_right_assoc_right p q)
  | .assoc_assoc =>
      intro p q r s
      constructor
      · simpa using RwEqDeriv.toRW_eq (cp_assoc_assoc_left p q r s)
      · simpa using RwEqDeriv.toRW_eq (cp_assoc_assoc_right p q r s)
  | .symm_congr_refl_l =>
      intro p
      constructor
      · simpa using RwEqDeriv.toRW_eq (cp_symm_congr_refl_left_left p)
      · simpa using RwEqDeriv.toRW_eq (cp_symm_congr_refl_left_right p)
  | .symm_congr_refl_r =>
      intro p
      constructor
      · simpa using RwEqDeriv.toRW_eq (cp_symm_congr_refl_right_left p)
      · simpa using RwEqDeriv.toRW_eq (cp_symm_congr_refl_right_right p)
  | .cancel_left_assoc =>
      intro p q r
      constructor
      · simpa using RwEqDeriv.toRW_eq (cp_cancel_left_assoc_left p q r)
      · simpa using RwEqDeriv.toRW_eq (cp_cancel_left_assoc_right p q r)
  | .cancel_right_assoc =>
      intro p q r
      constructor
      · simpa using RwEqDeriv.toRW_eq (cp_cancel_right_assoc_left p q r)
      · simpa using RwEqDeriv.toRW_eq (cp_cancel_right_assoc_right p q r)

/-- A coherent presentation of the completed groupoid rules, together with explicit cells, joins
and reduced words for the nine families above.  Only the cells of these families
(`generatorWitness`) are data.  That a 3-cell joins any two parallel derivations (`connects`) is
recorded as existence, without a chosen cell. -/
structure ProofRelevantCoherentPresentation3D where
  /-- Number of rules -/
  num2cells : Nat
  /-- `num2cells` counts the names of rules -/
  rules_counted : ∃ l : List RuleName, l.length = num2cells ∧ l.Nodup ∧ ∀ r, r ∈ l
  /-- Number of families of generating 3-cells -/
  num3cells : Nat
  /-- `num3cells` counts the families of critical pairs -/
  families_counted : ∃ l : List CPFamily, l.length = num3cells ∧ l.Nodup ∧ ∀ f, f ∈ l
  /-- The rules are confluent and terminate -/
  convergent :
    (∀ a b c : Expr, CRTC a b → CRTC a c → ∃ d, CRTC b d ∧ CRTC c d) ∧
    WellFounded (fun q p : Expr => CStepProp p q)
  /-- A 3-cell between any two parallel derivations exists -/
  connects : ∀ {e₁ e₂ : Expr} (d₁ d₂ : RwEqDeriv e₁ e₂), Nonempty (DerivEquivT d₁ d₂)
  generatorWitness : ∀ fam : GeneratorFamily, GeneratorWitnessType fam
  generatorResolves : ∀ fam : GeneratorFamily, GeneratorResolutionType fam
  generatorSemantics : ∀ fam : GeneratorFamily, GeneratorSemanticType fam

/-- The names of the ten rules. -/
def allRuleNames : List RuleName :=
  [.symm_refl, .symm_symm, .trans_refl_left, .trans_refl_right, .trans_symm, .symm_trans,
    .symm_trans_congr, .trans_assoc, .trans_cancel_left, .trans_cancel_right]

theorem allRuleNames_counted :
    ∃ l : List RuleName, l.length = 10 ∧ l.Nodup ∧ ∀ r, r ∈ l :=
  ⟨allRuleNames, rfl, by decide, fun r => by cases r <;> decide⟩

/-- The coherent presentation with the ten rules and the 48 families of critical pairs. -/
noncomputable def proofRelevantCoherentPresentation3d :
    ProofRelevantCoherentPresentation3D where
  num2cells := 10
  rules_counted := allRuleNames_counted
  num3cells := 48
  families_counted := ⟨_, Rewrite.CriticalPairEnum.critical_pair_family_count⟩
  convergent := ⟨confluence, cstep_termination⟩
  connects := nonempty_derivEquivT
  generatorWitness := generator_family_witness
  generatorResolves := generator_resolves
  generatorSemantics := generator_family_semantics

/-! ## Joins and convergence -/

/-- The two sides of each of nine critical pairs have a common reduct.  This is not
completeness of a homotopy basis, for which see `groupoidHomotopyBasis`. -/
theorem homotopyBasis_complete :
    -- All 9 critical pair families are joinable
    (∀ p q, ∃ nf, CRTC (gen3_refl_left_assoc p q).left nf ∧
                   CRTC (gen3_refl_left_assoc p q).right nf) ∧
    (∀ p q, ∃ nf, CRTC (gen3_symm_assoc p q).left nf ∧
                   CRTC (gen3_symm_assoc p q).right nf) ∧
    (∀ p q, ∃ nf, CRTC (gen3_symm_trans_assoc p q).left nf ∧
                   CRTC (gen3_symm_trans_assoc p q).right nf) ∧
    (∀ p q, ∃ nf, CRTC (gen3_refl_right_assoc p q).left nf ∧
                   CRTC (gen3_refl_right_assoc p q).right nf) ∧
    (∀ p q r s, ∃ nf, CRTC (gen3_assoc_assoc p q r s).left nf ∧
                       CRTC (gen3_assoc_assoc p q r s).right nf) ∧
    (∀ p, ∃ nf, CRTC (gen3_symm_congr_refl_left p).left nf ∧
                CRTC (gen3_symm_congr_refl_left p).right nf) ∧
    (∀ p, ∃ nf, CRTC (gen3_symm_congr_refl_right p).left nf ∧
                CRTC (gen3_symm_congr_refl_right p).right nf) ∧
    (∀ p q r, ∃ nf, CRTC (gen3_cancel_left_assoc p q r).left nf ∧
                     CRTC (gen3_cancel_left_assoc p q r).right nf) ∧
    (∀ p q r, ∃ nf, CRTC (gen3_cancel_right_assoc p q r).left nf ∧
                     CRTC (gen3_cancel_right_assoc p q r).right nf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    exact ⟨_, Generating3Cell.join_left _, Generating3Cell.join_right _⟩

/-- **Convergence** of the completed groupoid TRS on `Expr`: it is confluent and
    terminating, and every local fork joins.  This says nothing about cells of
    dimension 4 or about acyclicity. -/
theorem completed_groupoid_trs_convergent :
    -- Confluence: any fork joins
    (∀ a b c : Expr, CRTC a b → CRTC a c → ∃ d, CRTC b d ∧ CRTC c d) ∧
    -- Termination: no infinite reduction sequences
    WellFounded (fun q p : Expr => CStepProp p q) ∧
    -- Local confluence: any one-step fork joins
    (∀ a b c : Expr, CStepProp a b → CStepProp a c → ∃ d, CRTC b d ∧ CRTC c d) :=
  ⟨confluence, cstep_termination, local_confluence⟩

@[deprecated completed_groupoid_trs_convergent (since := "2026-12-22")]
alias acyclic_above_3 := completed_groupoid_trs_convergent

/-! ## The 3-Dimensional Coherent Presentation -/

/-- A 3-dimensional coherent presentation of the completed groupoid rules: the rules, the
families of critical pairs, convergence, and the existence of a 3-cell between any two parallel
derivations. -/
structure CoherentPresentation3D where
  /-- Number of rules -/
  num2cells : Nat
  /-- `num2cells` counts the names of rules -/
  rules_counted : ∃ l : List RuleName, l.length = num2cells ∧ l.Nodup ∧ ∀ r, r ∈ l
  /-- Number of families of generating 3-cells -/
  num3cells : Nat
  /-- `num3cells` counts the families of critical pairs -/
  families_counted : ∃ l : List CPFamily, l.length = num3cells ∧ l.Nodup ∧ ∀ f, f ∈ l
  /-- Convergence of 2-cells -/
  convergent : (∀ a b c : Expr, CRTC a b → CRTC a c → ∃ d, CRTC b d ∧ CRTC c d) ∧
               WellFounded (fun q p : Expr => CStepProp p q)
  /-- A 3-cell between any two parallel derivations exists -/
  basis : ∀ {e₁ e₂ : Expr} (d₁ d₂ : RwEqDeriv e₁ e₂), Nonempty (DerivEquivT d₁ d₂)

/-- The coherent presentation of the completed groupoid rules. -/
noncomputable def coherentPresentation3d : CoherentPresentation3D where
  num2cells := 10
  rules_counted := allRuleNames_counted
  num3cells := 48
  families_counted := ⟨_, Rewrite.CriticalPairEnum.critical_pair_family_count⟩
  convergent := ⟨confluence, cstep_termination⟩
  basis := nonempty_derivEquivT

/-- The presentation has ten rules and 48 families of 3-cells. -/
theorem dimension_summary :
    coherentPresentation3d.num2cells = 10 ∧
    coherentPresentation3d.num3cells = 48 := ⟨rfl, rfl⟩

/-! ## Normal Forms

These results use the free-group interpretation of `GroupoidConfluence.lean`.
They compare expressions, not derivations. -/

/-- Every expression reduces to the normal form `canon e`, which has the same
    reduced word. -/
theorem normal_form_unique (e : Expr) :
    ∃ nf, CRTC e nf ∧ toRW nf = toRW e ∧ nf = canon e :=
  ⟨canon e, reach_canon e, (toRW_invariant_rtc (reach_canon e)).symm, rfl⟩

/-- Two expressions are rewrite-equivalent iff they have the same reduced word. -/
theorem homotopy_basis_decides_rwEq (e₁ e₂ : Expr) :
    ExprRwEq e₁ e₂ ↔ toRW e₁ = toRW e₂ := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | step s => exact toRW_invariant s
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    have h₁ := exprRwEq_of_crtc (reach_canon e₁)
    have h₂ := exprRwEq_of_crtc (reach_canon e₂)
    have hc : canon e₁ = canon e₂ := by
      unfold canon; rw [h]
    exact h₁.trans (hc ▸ h₂.symm)

/-! ## Summary

| Dimension | Cells | Generators |
|-----------|-------|------------|
| 1 | expressions | the atoms `atom n` |
| 2 | derivations | the 10 rules (8 base, 2 cancellation) |
| 3 | relations between derivations | the 48 critical pairs |

Proved: the rules are convergent, and the critical pairs relate all parallel derivations.

Open: which of the 48 families can be omitted, and generators in dimension four.
-/

end ComputationalPaths.Path.Polygraph.HomotopyBasis
