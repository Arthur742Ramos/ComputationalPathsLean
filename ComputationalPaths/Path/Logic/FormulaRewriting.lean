/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core

/-!
# Rewriting and derivations for a small formula language

The formulas mix classical and linear connectives.  There are two relations:

* `PTStep` and `PTPath` relate formulas by laws that hold in both directions, such as
  exchange, contraction, de Morgan and double negation.
* `PTDer` is one-way: weakening and dereliction of `!`, the switch and medial rules of
  deep inference, and composition of implications.  A one-way rule can be used inside
  a formula by monotonicity, and it turns around under a negation.

The rules are assumed and checked against truth tables, where `tensor` and `par` are
read as "and" and "or", and `!A` and `?A` as `A`.  This validates each rule but does
not capture linear logic.  No cut elimination theorem is proved.

## Main results

* `PTPath.eval_eq` and `PTDer.sound`: equivalent formulas have the same truth table,
  and derivations preserve truth.
* `PTPath.atom_iff`, `PTPath.not_unit_bot`: different atoms are not connected, and
  neither are truth and falsity.
* `PTDer.switch_not_reversible`, `PTDer.medial_not_reversible`: the converses of the
  switch and medial rules can't be derived.
-/

namespace ComputationalPaths

universe u

/-- The formulas of the sequent calculus. -/
inductive SeqFormula : Type where
  | atom : Nat → SeqFormula
  | neg : SeqFormula → SeqFormula
  | conj : SeqFormula → SeqFormula → SeqFormula
  | disj : SeqFormula → SeqFormula → SeqFormula
  | impl : SeqFormula → SeqFormula → SeqFormula
  | tensor : SeqFormula → SeqFormula → SeqFormula   -- linear logic tensor
  | par : SeqFormula → SeqFormula → SeqFormula       -- linear logic par
  | bang : SeqFormula → SeqFormula                    -- linear logic !
  | quest : SeqFormula → SeqFormula                   -- linear logic ?
  | unit : SeqFormula                                  -- truth
  | bot : SeqFormula                                   -- falsity
  deriving BEq, Repr

/-- Sequent: antecedent list ⊢ succedent list. -/
structure Sequent where
  ante : List SeqFormula
  succ : List SeqFormula
  deriving BEq, Repr

/-- Formulas with one hole.  Congruence is stated for these contexts, because an
arbitrary function on formulas would relate every two formulas. -/
inductive SeqCtx : Type where
  | hole : SeqCtx
  | neg : SeqCtx → SeqCtx
  | bang : SeqCtx → SeqCtx
  | quest : SeqCtx → SeqCtx
  | conj₁ : SeqCtx → SeqFormula → SeqCtx
  | conj₂ : SeqFormula → SeqCtx → SeqCtx
  | disj₁ : SeqCtx → SeqFormula → SeqCtx
  | disj₂ : SeqFormula → SeqCtx → SeqCtx
  | impl₁ : SeqCtx → SeqFormula → SeqCtx
  | impl₂ : SeqFormula → SeqCtx → SeqCtx
  | tensor₁ : SeqCtx → SeqFormula → SeqCtx
  | tensor₂ : SeqFormula → SeqCtx → SeqCtx
  | par₁ : SeqCtx → SeqFormula → SeqCtx
  | par₂ : SeqFormula → SeqCtx → SeqCtx

/-- Put a formula into the hole. -/
def SeqCtx.fill : SeqCtx → SeqFormula → SeqFormula
  | .hole, A => A
  | .neg C, A => .neg (C.fill A)
  | .bang C, A => .bang (C.fill A)
  | .quest C, A => .quest (C.fill A)
  | .conj₁ C B, A => .conj (C.fill A) B
  | .conj₂ B C, A => .conj B (C.fill A)
  | .disj₁ C B, A => .disj (C.fill A) B
  | .disj₂ B C, A => .disj B (C.fill A)
  | .impl₁ C B, A => .impl (C.fill A) B
  | .impl₂ B C, A => .impl B (C.fill A)
  | .tensor₁ C B, A => .tensor (C.fill A) B
  | .tensor₂ B C, A => .tensor B (C.fill A)
  | .par₁ C B, A => .par (C.fill A) B
  | .par₂ B C, A => .par B (C.fill A)

/-- Laws that hold in both directions. -/
inductive PTStep : SeqFormula → SeqFormula → Type where
  -- Basic structural
  | refl : (A : SeqFormula) → PTStep A A
  | symm : PTStep A B → PTStep B A
  | trans : PTStep A B → PTStep B C → PTStep A C
  | congrArg : (C : SeqCtx) → PTStep A B → PTStep (C.fill A) (C.fill B)
  -- Cut elimination steps
  | cutReduce : PTStep (SeqFormula.impl A B) (SeqFormula.impl A B)
  | cutAtom : PTStep (SeqFormula.conj (SeqFormula.atom n) (SeqFormula.neg (SeqFormula.atom n)))
      SeqFormula.bot
  | cutConj : PTStep (SeqFormula.conj (SeqFormula.conj A B) (SeqFormula.neg (SeqFormula.conj A B)))
                      (SeqFormula.conj (SeqFormula.conj A (SeqFormula.neg A))
                        (SeqFormula.conj B (SeqFormula.neg B)))
  -- Hauptsatz structure
  | hauptsatzWeaken : PTStep (SeqFormula.conj A SeqFormula.unit) A
  | hauptsatzContract : PTStep (SeqFormula.conj A A) A
  | hauptsatzExchange : PTStep (SeqFormula.conj A B) (SeqFormula.conj B A)
  -- Linear logic / proof nets
  | tensorPar : PTStep (SeqFormula.tensor A B)
      (SeqFormula.neg (SeqFormula.par (SeqFormula.neg A) (SeqFormula.neg B)))
  | bangContraction : PTStep (SeqFormula.bang A) (SeqFormula.tensor (SeqFormula.bang A)
      (SeqFormula.bang A))
  | questDual : PTStep (SeqFormula.quest A) (SeqFormula.neg (SeqFormula.bang (SeqFormula.neg A)))
  -- Focalization
  | focusPositive : PTStep (SeqFormula.disj A B) (SeqFormula.disj A B)
  | focusNegative : PTStep (SeqFormula.conj A B) (SeqFormula.conj A B)
  | blurPositive : PTStep (SeqFormula.disj A SeqFormula.bot) A
  -- Double negation / involution
  | dneg : PTStep (SeqFormula.neg (SeqFormula.neg A)) A
  | deMorgan : PTStep (SeqFormula.neg (SeqFormula.conj A B))
                       (SeqFormula.disj (SeqFormula.neg A) (SeqFormula.neg B))
  -- NbE
  | nbeReify : PTStep A A
  | nbeReflect : PTStep A A

/-- Lists of proof steps between formulas. -/
inductive PTPath : SeqFormula → SeqFormula → Type where
  | nil : PTPath A A
  | cons : PTStep A B → PTPath B C → PTPath A C

namespace PTPath

/-- Composition of proof transformations. -/
noncomputable def trans : PTPath A B → PTPath B C → PTPath A C
  | .nil, q => q
  | .cons s p, q => .cons s (trans p q)

/-- The inverse of a proof transformation. -/
noncomputable def symm : PTPath A B → PTPath B A
  | .nil => .nil
  | .cons s p => trans (symm p) (.cons (.symm s) .nil)

/-- A proof transformation inside a context. -/
noncomputable def congrArg (C : SeqCtx) : PTPath A B → PTPath (C.fill A) (C.fill B)
  | .nil => .nil
  | .cons s p => .cons (.congrArg C s) (congrArg C p)

end PTPath

/-- One-way derivations.  `PTDer A B` says that `B` follows from `A`. -/
inductive PTDer : SeqFormula → SeqFormula → Type where
  | ofStep : PTStep A B → PTDer A B
  | trans : PTDer A B → PTDer B C → PTDer A C
  -- Structural rules of `!`
  | bangDereliction : PTDer (SeqFormula.bang A) A
  | bangWeakening : PTDer (SeqFormula.bang A) SeqFormula.unit
  -- Deep inference
  | deepSwitch : PTDer (SeqFormula.conj A (SeqFormula.disj B C))
                       (SeqFormula.disj (SeqFormula.conj A B) C)
  | deepMedial : PTDer (SeqFormula.disj (SeqFormula.conj A C) (SeqFormula.conj B D))
                       (SeqFormula.conj (SeqFormula.disj A B) (SeqFormula.disj C D))
  -- Composition and application of implications
  | goiTrace : PTDer (SeqFormula.tensor (SeqFormula.impl A B) (SeqFormula.impl B C))
                     (SeqFormula.impl A C)
  | goiExec : PTDer (SeqFormula.tensor A (SeqFormula.impl A B)) B
  -- Monotonicity
  | neg : PTDer A B → PTDer (SeqFormula.neg B) (SeqFormula.neg A)
  | bang : PTDer A B → PTDer (SeqFormula.bang A) (SeqFormula.bang B)
  | quest : PTDer A B → PTDer (SeqFormula.quest A) (SeqFormula.quest B)
  | conj : PTDer A A' → PTDer B B' → PTDer (SeqFormula.conj A B) (SeqFormula.conj A' B')
  | disj : PTDer A A' → PTDer B B' → PTDer (SeqFormula.disj A B) (SeqFormula.disj A' B')
  | tensor : PTDer A A' → PTDer B B' →
      PTDer (SeqFormula.tensor A B) (SeqFormula.tensor A' B')
  | par : PTDer A A' → PTDer B B' → PTDer (SeqFormula.par A B) (SeqFormula.par A' B')
  | impl : PTDer A' A → PTDer B B' → PTDer (SeqFormula.impl A B) (SeqFormula.impl A' B')

/-- The empty derivation. -/
noncomputable def PTDer.refl (A : SeqFormula) : PTDer A A := .ofStep (.refl A)

/-- An equivalence gives a derivation. -/
noncomputable def PTDer.ofPath : PTPath A B → PTDer A B
  | .nil => .refl _
  | .cons s p => .trans (.ofStep s) (ofPath p)

/-! ## Truth tables -/

/-- The truth value of a formula, given the truth values of the atoms. -/
def SeqFormula.eval (v : Nat → Bool) : SeqFormula → Bool
  | .atom n => v n
  | .neg A => !A.eval v
  | .conj A B | .tensor A B => A.eval v && B.eval v
  | .disj A B | .par A B => A.eval v || B.eval v
  | .impl A B => !A.eval v || B.eval v
  | .bang A | .quest A => A.eval v
  | .unit => true
  | .bot => false

/-- Formulas with the same truth value keep it inside a context. -/
theorem SeqCtx.eval_fill (v : Nat → Bool) (C : SeqCtx) {A B : SeqFormula}
    (h : A.eval v = B.eval v) : (C.fill A).eval v = (C.fill B).eval v := by
  induction C with
  | hole => exact h
  | _ => simp_all [SeqCtx.fill, SeqFormula.eval]

/-- Both sides of a law have the same truth table. -/
theorem PTStep.eval_eq (v : Nat → Bool) (s : PTStep A B) : A.eval v = B.eval v := by
  induction s with
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congrArg C _ ih => exact C.eval_fill v ih
  | hauptsatzExchange => exact Bool.and_comm _ _
  | cutConj =>
    rename_i A B
    simp only [SeqFormula.eval]
    cases A.eval v <;> cases B.eval v <;> rfl
  | _ => simp [SeqFormula.eval]

namespace PTPath

/-- Connected formulas have the same truth table. -/
theorem eval_eq (v : Nat → Bool) (p : PTPath A B) : A.eval v = B.eval v := by
  induction p with
  | nil => rfl
  | cons s _ ih => exact (s.eval_eq v).trans ih

/-- The computational path between the truth values of two connected formulas. -/
noncomputable def evalPath (v : Nat → Bool) (p : PTPath A B) :
    Path (A.eval v) (B.eval v) :=
  Path.stepChain (p.eval_eq v)

/-- Different atoms are not connected. -/
theorem atom_iff (m n : Nat) :
    Nonempty (PTPath (SeqFormula.atom m) (SeqFormula.atom n)) ↔ m = n := by
  constructor
  · rintro ⟨p⟩
    have h := p.eval_eq (fun k => decide (k = m))
    simp only [SeqFormula.eval] at h
    exact (by simpa using h : n = m).symm
  · rintro rfl
    exact ⟨.nil⟩

/-- Truth and falsity are not connected. -/
theorem not_unit_bot : ¬ Nonempty (PTPath SeqFormula.unit SeqFormula.bot) := by
  rintro ⟨p⟩
  exact absurd (p.eval_eq fun _ => true) (by decide)

end PTPath

namespace PTDer

/-- Derivations preserve truth. -/
theorem sound (v : Nat → Bool) (d : PTDer A B) : A.eval v = true → B.eval v = true := by
  induction d with
  | ofStep s => exact fun h => (s.eval_eq v) ▸ h
  | trans _ _ ih₁ ih₂ => exact ih₂ ∘ ih₁
  | deepSwitch | deepMedial | goiTrace | goiExec =>
    simp only [SeqFormula.eval, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    grind
  | _ =>
    simp_all only [SeqFormula.eval, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq]
    try grind

/-- Falsity can't be derived from truth. -/
theorem consistent : ¬ Nonempty (PTDer SeqFormula.unit SeqFormula.bot) := by
  rintro ⟨d⟩
  exact absurd (d.sound (fun _ => true) rfl) (by decide)

/-- The converse of the switch rule can't be derived. -/
theorem switch_not_reversible :
    ¬ Nonempty (PTDer
      (SeqFormula.disj (SeqFormula.conj (.atom 0) (.atom 1)) (.atom 2))
      (SeqFormula.conj (.atom 0) (SeqFormula.disj (.atom 1) (.atom 2)))) := by
  rintro ⟨d⟩
  exact absurd (d.sound (fun n => decide (n = 2)) (by decide)) (by decide)

/-- The converse of the medial rule can't be derived. -/
theorem medial_not_reversible :
    ¬ Nonempty (PTDer
      (SeqFormula.conj (SeqFormula.disj (.atom 0) (.atom 1))
        (SeqFormula.disj (.atom 2) (.atom 3)))
      (SeqFormula.disj (SeqFormula.conj (.atom 0) (.atom 2))
        (SeqFormula.conj (.atom 1) (.atom 3)))) := by
  rintro ⟨d⟩
  exact absurd (d.sound (fun n => decide (n = 0 ∨ n = 3)) (by decide)) (by decide)

end PTDer

/-! ## Theorems -/

/-- An atom and its negation are contradictory. -/
noncomputable def cut_atom_elimination (n : Nat) :
    PTPath (SeqFormula.conj (SeqFormula.atom n) (SeqFormula.neg (SeqFormula.atom n)))
    SeqFormula.bot :=
  .cons .cutAtom .nil

/-- Cut on conjunction decomposes. -/
noncomputable def cut_conj_decompose (A B : SeqFormula) :
    PTPath (SeqFormula.conj (SeqFormula.conj A B) (SeqFormula.neg (SeqFormula.conj A B)))
           (SeqFormula.conj (SeqFormula.conj A (SeqFormula.neg A))
           (SeqFormula.conj B (SeqFormula.neg B))) :=
  .cons .cutConj .nil

/-- Truth is neutral for conjunction. -/
noncomputable def hauptsatz_weakening (A : SeqFormula) :
    PTPath (SeqFormula.conj A SeqFormula.unit) A :=
  .cons .hauptsatzWeaken .nil

/-- Hauptsatz contraction. -/
noncomputable def hauptsatz_contraction (A : SeqFormula) :
    PTPath (SeqFormula.conj A A) A :=
  .cons .hauptsatzContract .nil

/-- Hauptsatz exchange (commutativity of conjunction). -/
noncomputable def hauptsatz_exchange (A B : SeqFormula) :
    PTPath (SeqFormula.conj A B) (SeqFormula.conj B A) :=
  .cons .hauptsatzExchange .nil

/-- Exchange applied twice. -/
noncomputable def exchange_involution (A B : SeqFormula) :
    PTPath (SeqFormula.conj A B) (SeqFormula.conj A B) :=
  .cons .hauptsatzExchange (.cons .hauptsatzExchange .nil)

/-- Weakening after contraction. -/
noncomputable def contract_then_weaken (A : SeqFormula) :
    PTPath (SeqFormula.conj (SeqFormula.conj A A) SeqFormula.unit) A :=
  .cons .hauptsatzWeaken (.cons .hauptsatzContract .nil)

/-- Tensor-par duality in linear logic. -/
noncomputable def tensor_par_duality (A B : SeqFormula) :
    PTPath (SeqFormula.tensor A B) (SeqFormula.neg (SeqFormula.par (SeqFormula.neg A)
    (SeqFormula.neg B))) :=
  .cons .tensorPar .nil

/-- Bang dereliction. -/
noncomputable def bang_dereliction (A : SeqFormula) :
    PTDer (SeqFormula.bang A) A :=
  .bangDereliction

/-- Bang contraction. -/
noncomputable def bang_contraction (A : SeqFormula) :
    PTPath (SeqFormula.bang A) (SeqFormula.tensor (SeqFormula.bang A) (SeqFormula.bang A)) :=
  .cons .bangContraction .nil

/-- Bang weakening. -/
noncomputable def bang_weakening (A : SeqFormula) :
    PTDer (SeqFormula.bang A) SeqFormula.unit :=
  .bangWeakening

/-- Quest-bang duality. -/
noncomputable def quest_bang_duality (A : SeqFormula) :
    PTPath (SeqFormula.quest A) (SeqFormula.neg (SeqFormula.bang (SeqFormula.neg A))) :=
  .cons .questDual .nil

/-- Double negation elimination. -/
noncomputable def double_negation_elim (A : SeqFormula) :
    PTPath (SeqFormula.neg (SeqFormula.neg A)) A :=
  .cons .dneg .nil

/-- De Morgan's law as path. -/
noncomputable def de_morgan_conj (A B : SeqFormula) :
    PTPath (SeqFormula.neg (SeqFormula.conj A B))
           (SeqFormula.disj (SeqFormula.neg A) (SeqFormula.neg B)) :=
  .cons .deMorgan .nil

/-- GoI composition (trace). -/
noncomputable def goi_composition (A B C : SeqFormula) :
    PTDer (SeqFormula.tensor (SeqFormula.impl A B) (SeqFormula.impl B C))
           (SeqFormula.impl A C) :=
  .goiTrace

/-- GoI execution. -/
noncomputable def goi_execution (A B : SeqFormula) :
    PTDer (SeqFormula.tensor A (SeqFormula.impl A B)) B :=
  .goiExec

/-- Deep inference switch rule. -/
noncomputable def deep_switch (A B C : SeqFormula) :
    PTDer (SeqFormula.conj A (SeqFormula.disj B C))
           (SeqFormula.disj (SeqFormula.conj A B) C) :=
  .deepSwitch

/-- Deep inference medial rule. -/
noncomputable def deep_medial (A B C D : SeqFormula) :
    PTDer (SeqFormula.disj (SeqFormula.conj A C) (SeqFormula.conj B D))
           (SeqFormula.conj (SeqFormula.disj A B) (SeqFormula.disj C D)) :=
  .deepMedial

/-- Falsity is neutral for disjunction. -/
noncomputable def focus_blur_positive (A : SeqFormula) :
    PTPath (SeqFormula.disj A SeqFormula.bot) A :=
  .cons .blurPositive .nil

/-- Contraction of `!`, the same single step as `bang_contraction`.  Dereliction isn't
used. -/
noncomputable def bang_derelict_via_contraction (A : SeqFormula) :
    PTPath (SeqFormula.bang A) (SeqFormula.tensor (SeqFormula.bang A) (SeqFormula.bang A)) :=
  .cons .bangContraction .nil

/-- Congruence: a path between formulas gives one between their negations. -/
noncomputable def neg_congruence (A B : SeqFormula) (p : PTPath A B) :
    PTPath (SeqFormula.neg A) (SeqFormula.neg B) :=
  PTPath.congrArg (.neg .hole) p

/-- Congruence: conjunction left. -/
noncomputable def conj_left_congruence (A B C : SeqFormula) (p : PTPath A B) :
    PTPath (SeqFormula.conj A C) (SeqFormula.conj B C) :=
  PTPath.congrArg (.conj₁ .hole C) p

/-- Congruence: conjunction right. -/
noncomputable def conj_right_congruence (A B C : SeqFormula) (p : PTPath B C) :
    PTPath (SeqFormula.conj A B) (SeqFormula.conj A C) :=
  PTPath.congrArg (.conj₂ A .hole) p

/-- Congruence: disjunction left. -/
noncomputable def disj_left_congruence (A B C : SeqFormula) (p : PTPath A B) :
    PTPath (SeqFormula.disj A C) (SeqFormula.disj B C) :=
  PTPath.congrArg (.disj₁ .hole C) p

/-- Congruence: bang. -/
noncomputable def bang_congruence (A B : SeqFormula) (p : PTPath A B) :
    PTPath (SeqFormula.bang A) (SeqFormula.bang B) :=
  PTPath.congrArg (.bang .hole) p

/-- Symmetry of exchange path. -/
noncomputable def exchange_symm (A B : SeqFormula) :
    PTPath (SeqFormula.conj B A) (SeqFormula.conj A B) :=
  PTPath.symm (hauptsatz_exchange A B)

/-- Removing the factor `unit` next to `atom n ∧ ¬ atom n`: a single step.  The
contradiction isn't reduced further. -/
noncomputable def cut_atom_then_weaken (n : Nat) (_X : SeqFormula) :
    PTPath (SeqFormula.conj (SeqFormula.conj (SeqFormula.atom n)
    (SeqFormula.neg (SeqFormula.atom n))) SeqFormula.unit)
           (SeqFormula.conj (SeqFormula.atom n) (SeqFormula.neg (SeqFormula.atom n))) :=
  .cons .hauptsatzWeaken .nil

/-- Triple negation reduces to single negation. -/
noncomputable def triple_neg_reduce (A : SeqFormula) :
    PTPath (SeqFormula.neg (SeqFormula.neg (SeqFormula.neg A))) (SeqFormula.neg A) :=
  PTPath.congrArg (.neg .hole) (.cons .dneg .nil)

/-- De Morgan's law for a conjunction whose first factor is a double negation: a single
step.  The double negation is kept. -/
noncomputable def de_morgan_dneg (A B : SeqFormula) :
    PTPath (SeqFormula.neg (SeqFormula.conj (SeqFormula.neg (SeqFormula.neg A)) B))
           (SeqFormula.disj (SeqFormula.neg (SeqFormula.neg (SeqFormula.neg A)))
           (SeqFormula.neg B)) :=
  .cons .deMorgan .nil

/-- Composition of implications next to a factor `A`.  The implication isn't applied to
`A`; for that see `goi_execution`. -/
noncomputable def goi_compose_execute (A B C : SeqFormula) :
    PTDer (SeqFormula.tensor A (SeqFormula.tensor (SeqFormula.impl A B) (SeqFormula.impl B C)))
           (SeqFormula.tensor A (SeqFormula.impl A C)) :=
  .tensor (.refl A) .goiTrace

/-- The switch rule under a negation turns around. -/
noncomputable def deep_switch_neg (A B C : SeqFormula) :
    PTDer (SeqFormula.neg (SeqFormula.disj (SeqFormula.conj A B) C))
           (SeqFormula.neg (SeqFormula.conj A (SeqFormula.disj B C))) :=
  .neg .deepSwitch

/-- Composition of implications. -/
noncomputable def linear_compose_chain (A B C : SeqFormula) :
    PTDer (SeqFormula.tensor (SeqFormula.impl A B) (SeqFormula.impl B C))
           (SeqFormula.impl A C) :=
  .goiTrace

/-- Falsity is neutral for a disjunction `A ∨ B`: a single step. -/
noncomputable def focalization_positive_chain (A B : SeqFormula) :
    PTPath (SeqFormula.disj (SeqFormula.disj A B) SeqFormula.bot)
           (SeqFormula.disj A B) :=
  .cons .blurPositive .nil

/-- Two identity steps, named after the reify and reflect maps of normalization by
evaluation.  No evaluation takes place. -/
noncomputable def nbe_roundtrip (A : SeqFormula) :
    PTPath A A :=
  .cons .nbeReify (.cons .nbeReflect .nil)

/-- The two identity steps of `nbe_roundtrip` inside the first factor of a conjunction. -/
noncomputable def nbe_congruence (A B : SeqFormula) :
    PTPath (SeqFormula.conj A B) (SeqFormula.conj A B) :=
  PTPath.congrArg (.conj₁ .hole B) (.cons .nbeReify (.cons .nbeReflect .nil))

/-- Weakening and dereliction on different factors. -/
noncomputable def bang_structural_chain (A B : SeqFormula) :
    PTDer (SeqFormula.tensor (SeqFormula.bang A) (SeqFormula.bang B))
           (SeqFormula.tensor SeqFormula.unit B) :=
  .tensor .bangWeakening .bangDereliction

/-- The medial rule under a negation turns around. -/
noncomputable def deep_medial_neg (A B C D : SeqFormula) :
    PTDer (SeqFormula.neg (SeqFormula.conj (SeqFormula.disj A B) (SeqFormula.disj C D)))
           (SeqFormula.neg (SeqFormula.disj (SeqFormula.conj A C) (SeqFormula.conj B D))) :=
  .neg .deepMedial

/-- Exchange of two equal factors, then contraction. -/
noncomputable def exchange_contract (A : SeqFormula) :
    PTPath (SeqFormula.conj A A) A :=
  .cons .hauptsatzExchange (.cons .hauptsatzContract .nil)

/-- The duality of `?` and `!` for a double negation: a single step.  The negations are
kept. -/
noncomputable def quest_chain (A : SeqFormula) :
    PTPath (SeqFormula.quest (SeqFormula.neg (SeqFormula.neg A)))
           (SeqFormula.neg (SeqFormula.bang (SeqFormula.neg (SeqFormula.neg (SeqFormula.neg A)))))
           :=
  .cons .questDual .nil

/-- Tensor-par duality under a negation: a single step. -/
noncomputable def tensor_par_de_morgan (A B : SeqFormula) :
    PTPath (SeqFormula.neg (SeqFormula.tensor A B))
           (SeqFormula.neg (SeqFormula.neg (SeqFormula.par (SeqFormula.neg A) (SeqFormula.neg B))))
           :=
  PTPath.congrArg (.neg .hole) (.cons .tensorPar .nil)

/-- The switch rule, the same single step as `deep_switch`.  Exchange isn't used. -/
noncomputable def deep_switch_exchange (A B C : SeqFormula) :
    PTDer (SeqFormula.conj A (SeqFormula.disj B C))
           (SeqFormula.disj (SeqFormula.conj A B) C) :=
  .deepSwitch

/-- Tensor-par duality, once more. -/
noncomputable def proof_net_switching (A B : SeqFormula) :
    PTPath (SeqFormula.tensor A B)
           (SeqFormula.neg (SeqFormula.par (SeqFormula.neg A) (SeqFormula.neg B))) :=
  .cons .tensorPar .nil

/-- Application of an implication. -/
noncomputable def ludics_interaction (A B : SeqFormula) :
    PTDer (SeqFormula.tensor A (SeqFormula.impl A B)) B :=
  .goiExec

/-- Dereliction of an endomorphism. -/
noncomputable def transcendental_type_behavior (A : SeqFormula) :
    PTDer (SeqFormula.bang (SeqFormula.impl A A))
           (SeqFormula.impl A A) :=
  .bangDereliction

/-- Contraction under congruence. -/
noncomputable def contraction_congruence (A B : SeqFormula) :
    PTPath (SeqFormula.conj (SeqFormula.conj A A) B)
           (SeqFormula.conj A B) :=
  PTPath.congrArg (.conj₁ .hole B) (.cons .hauptsatzContract .nil)

end ComputationalPaths
