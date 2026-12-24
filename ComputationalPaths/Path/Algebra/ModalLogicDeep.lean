/-
# Modal logic and Kripke semantics

Propositional modal formulas with `□` and `◇`, their satisfaction in Kripke models, and an
epistemic language with common knowledge.

## Main results

| Name | Statement |
|------|-----------|
| `axiomK_valid` | K holds in every model |
| `axiom4_holds`, `axiom5_holds`, `axiomB_holds`, `axiomD_holds` | frame axioms |
| `box_conj_dist`, `diamond_disj_dist` | distribution laws |
| `bisim_preserves_satisfaction` | bisimilar worlds satisfy the same formulas |
| `boundedMorphism_preserves_satisfaction` | so do a world and its image under a bounded
morphism with matching valuations |
| `genSubmodel_preserves_satisfaction` | and a world of a generated subframe |
| `canonical_reflexive`, `canonical_transitive` | the canonical frame of a logic with T, or 4 |
| `positive_introspection`, `cknow_cknow` | knowledge and common knowledge |

No completeness theorem is proved: there is no truth lemma for the canonical model.
`ModalPaths` treats `□` and `◇` as operators on predicates; this file has the formulas.
-/

import ComputationalPaths.Path.Basic

/-!
# Modal formulas and Kripke semantics

`MFormula` with `KripkeModel.satisfies`.  The file proves that the frame
conditions validate the T, 4, B, 5 and D schemes, that bisimilar worlds satisfy
the same formulas (`bisim_preserves_satisfaction`), and the consequences for
bounded morphisms and generated submodels.

`EFormula` and `eSat` give knowledge and common knowledge, with `cknow_cknow`.
`canonicalFrame` is built from the sets `MCS`, and is reflexive or transitive if
the logic contains T or 4.  No truth lemma or completeness theorem is proved.
-/

namespace ModalLogicDeep

open ComputationalPaths

-- ============================================================
-- Modal Formulas
-- ============================================================

/-- Atomic propositions indexed by natural numbers -/
inductive Atom where
  | mk : Nat → Atom
  deriving DecidableEq, Repr

/-- Propositional modal logic formulas with Box and Diamond -/
inductive MFormula where
  | atom  : Atom → MFormula
  | bot   : MFormula
  | neg   : MFormula → MFormula
  | conj  : MFormula → MFormula → MFormula
  | disj  : MFormula → MFormula → MFormula
  | impl  : MFormula → MFormula → MFormula
  | box   : MFormula → MFormula
  | dia   : MFormula → MFormula
  deriving DecidableEq, Repr

namespace MFormula

/-- Top as negation of bottom -/
noncomputable def top : MFormula := neg bot

/-- Biconditional -/
noncomputable def biimp (p q : MFormula) : MFormula := conj (impl p q) (impl q p)

end MFormula

-- ============================================================
-- Kripke Frames
-- ============================================================

/-- A Kripke frame is a type of worlds with an accessibility relation -/
structure KripkeFrame where
  World : Type
  acc : World → World → Prop

/-- Reflexive frame property -/
noncomputable def KripkeFrame.isReflexive (F : KripkeFrame) : Prop :=
  ∀ w : F.World, F.acc w w

/-- Transitive frame property -/
noncomputable def KripkeFrame.isTransitive (F : KripkeFrame) : Prop :=
  ∀ w v u : F.World, F.acc w v → F.acc v u → F.acc w u

/-- Symmetric frame property -/
noncomputable def KripkeFrame.isSymmetric (F : KripkeFrame) : Prop :=
  ∀ w v : F.World, F.acc w v → F.acc v w

/-- Euclidean frame property -/
noncomputable def KripkeFrame.isEuclidean (F : KripkeFrame) : Prop :=
  ∀ w v u : F.World, F.acc w v → F.acc w u → F.acc v u

/-- Serial frame property -/
noncomputable def KripkeFrame.isSerial (F : KripkeFrame) : Prop :=
  ∀ w : F.World, ∃ v : F.World, F.acc w v

-- ============================================================
-- Kripke Models and Satisfaction
-- ============================================================

/-- A Kripke model adds a valuation to a frame -/
structure KripkeModel where
  frame : KripkeFrame
  val : KripkeFrame.World frame → Atom → Prop

/-- Satisfaction relation: model M, world w satisfies formula phi -/
noncomputable def KripkeModel.satisfies (M : KripkeModel) : M.frame.World → MFormula → Prop
  | _, MFormula.bot => False
  | w, MFormula.atom a => M.val w a
  | w, MFormula.neg p => ¬ M.satisfies w p
  | w, MFormula.conj p q => M.satisfies w p ∧ M.satisfies w q
  | w, MFormula.disj p q => M.satisfies w p ∨ M.satisfies w q
  | w, MFormula.impl p q => M.satisfies w p → M.satisfies w q
  | w, MFormula.box p => ∀ v, M.frame.acc w v → M.satisfies v p
  | w, MFormula.dia p => ∃ v, M.frame.acc w v ∧ M.satisfies v p

/-- Model validity: formula valid in a model -/
noncomputable def KripkeModel.valid (M : KripkeModel) (phi : MFormula) : Prop :=
  ∀ w : M.frame.World, M.satisfies w phi

/-- Frame validity: formula valid on a frame -/
noncomputable def KripkeFrame.valid (F : KripkeFrame) (phi : MFormula) : Prop :=
  ∀ (val : F.World → Atom → Prop),
    let M : KripkeModel := ⟨F, val⟩
    ∀ w, M.satisfies w phi

-- ============================================================
-- Frame Properties
-- ============================================================

/-- Euclidean + reflexive implies symmetric -/
theorem euclidean_reflexive_symmetric (F : KripkeFrame)
    (he : F.isEuclidean) (hr : F.isReflexive) : F.isSymmetric := by
  intro w v hwv
  exact he w v w hwv (hr w)

/-- Euclidean + reflexive implies transitive -/
theorem euclidean_reflexive_transitive (F : KripkeFrame)
    (he : F.isEuclidean) (hr : F.isReflexive) : F.isTransitive := by
  intro w v u hwv hvu
  have hsym := euclidean_reflexive_symmetric F he hr
  have hvw := hsym w v hwv
  exact he v w u hvw hvu

/-- S5 frame properties bundled -/
structure S5Frame extends KripkeFrame where
  refl_prop : KripkeFrame.isReflexive toKripkeFrame
  sym_prop  : KripkeFrame.isSymmetric toKripkeFrame
  trans_prop : KripkeFrame.isTransitive toKripkeFrame

/-- S5 frames are euclidean -/
theorem s5_euclidean (F : S5Frame) : F.toKripkeFrame.isEuclidean := by
  intro w v u hwv hwu
  exact F.trans_prop v w u (F.sym_prop w v hwv) hwu

-- ============================================================
-- Normal Modal Logic Axioms
-- ============================================================

/-- K axiom holds in all models -/
theorem axiomK_valid (M : KripkeModel) (p q : MFormula) :
    M.valid (MFormula.impl (MFormula.box (MFormula.impl p q))
              (MFormula.impl (MFormula.box p) (MFormula.box q))) := by
  intro w hbpq hbp v hwv
  exact hbpq v hwv (hbp v hwv)

/-- T axiom (Box p → p) on reflexive frames -/
theorem axiomT_holds (F : KripkeFrame) (hr : F.isReflexive)
    (val : F.World → Atom → Prop) (p : MFormula) (w : F.World) :
    let M : KripkeModel := ⟨F, val⟩
    M.satisfies w (MFormula.box p) → M.satisfies w p := by
  intro M hbox
  exact hbox w (hr w)

/-- 4 axiom (Box p → Box Box p) on transitive frames -/
theorem axiom4_holds (F : KripkeFrame) (ht : F.isTransitive)
    (val : F.World → Atom → Prop) (p : MFormula) (w : F.World) :
    let M : KripkeModel := ⟨F, val⟩
    M.satisfies w (MFormula.box p) → M.satisfies w (MFormula.box (MFormula.box p)) := by
  intro M hbox v hwv u hvu
  exact hbox u (ht w v u hwv hvu)

/-- B axiom (p → Box Diamond p) on symmetric frames -/
theorem axiomB_holds (F : KripkeFrame) (hs : F.isSymmetric)
    (val : F.World → Atom → Prop) (p : MFormula) (w : F.World) :
    let M : KripkeModel := ⟨F, val⟩
    M.satisfies w p → M.satisfies w (MFormula.box (MFormula.dia p)) := by
  intro M hp v hwv
  exact ⟨w, hs w v hwv, hp⟩

/-- 5 axiom (Diamond p → Box Diamond p) on euclidean frames -/
theorem axiom5_holds (F : KripkeFrame) (he : F.isEuclidean)
    (val : F.World → Atom → Prop) (p : MFormula) (w : F.World) :
    let M : KripkeModel := ⟨F, val⟩
    M.satisfies w (MFormula.dia p) → M.satisfies w (MFormula.box (MFormula.dia p)) := by
  intro M ⟨u, hwu, hu⟩ v hwv
  exact ⟨u, he w v u hwv hwu, hu⟩

/-- D axiom (Box p → Diamond p) on serial frames -/
theorem axiomD_holds (F : KripkeFrame) (hd : F.isSerial)
    (val : F.World → Atom → Prop) (p : MFormula) (w : F.World) :
    let M : KripkeModel := ⟨F, val⟩
    M.satisfies w (MFormula.box p) → M.satisfies w (MFormula.dia p) := by
  intro M hbox
  obtain ⟨v, hwv⟩ := hd w
  exact ⟨v, hwv, hbox v hwv⟩

-- ============================================================
-- Dual and Distribution Properties
-- ============================================================

/-- Box implies not-Diamond-not -/
theorem box_implies_not_dia_not (M : KripkeModel) (p : MFormula) (w : M.frame.World) :
    M.satisfies w (MFormula.box p) →
    ¬ M.satisfies w (MFormula.dia (MFormula.neg p)) := by
  intro hbox ⟨v, hwv, hnp⟩
  exact hnp (hbox v hwv)

/-- Diamond implies not-Box-not -/
theorem dia_implies_not_box_not (M : KripkeModel) (p : MFormula) (w : M.frame.World) :
    M.satisfies w (MFormula.dia p) →
    ¬ M.satisfies w (MFormula.box (MFormula.neg p)) := by
  intro ⟨v, hwv, hp⟩ hbn
  exact hbn v hwv hp

/-- Box distributes over conjunction -/
theorem box_conj_dist (M : KripkeModel) (p q : MFormula) (w : M.frame.World) :
    M.satisfies w (MFormula.box (MFormula.conj p q)) ↔
    (M.satisfies w (MFormula.box p) ∧ M.satisfies w (MFormula.box q)) := by
  constructor
  · intro h
    exact ⟨fun v hwv => (h v hwv).1, fun v hwv => (h v hwv).2⟩
  · intro ⟨hp, hq⟩ v hwv
    exact ⟨hp v hwv, hq v hwv⟩

/-- Diamond distributes over disjunction -/
theorem diamond_disj_dist (M : KripkeModel) (p q : MFormula) (w : M.frame.World) :
    M.satisfies w (MFormula.dia (MFormula.disj p q)) ↔
    (M.satisfies w (MFormula.dia p) ∨ M.satisfies w (MFormula.dia q)) := by
  constructor
  · intro ⟨v, hwv, hpq⟩
    match hpq with
    | Or.inl hp => exact Or.inl ⟨v, hwv, hp⟩
    | Or.inr hq => exact Or.inr ⟨v, hwv, hq⟩
  · intro h
    match h with
    | Or.inl ⟨v, hwv, hp⟩ => exact ⟨v, hwv, Or.inl hp⟩
    | Or.inr ⟨v, hwv, hq⟩ => exact ⟨v, hwv, Or.inr hq⟩

-- ============================================================
-- Bisimulation
-- ============================================================

/-- Bisimulation between two Kripke models -/
structure Bisimulation (M1 M2 : KripkeModel) where
  rel : M1.frame.World → M2.frame.World → Prop
  atom_agree : ∀ w1 w2, rel w1 w2 → ∀ a, M1.val w1 a ↔ M2.val w2 a
  forth : ∀ w1 w2 v1, rel w1 w2 → M1.frame.acc w1 v1 →
          ∃ v2, M2.frame.acc w2 v2 ∧ rel v1 v2
  back : ∀ w1 w2 v2, rel w1 w2 → M2.frame.acc w2 v2 →
         ∃ v1, M1.frame.acc w1 v1 ∧ rel v1 v2

/-- Bisimulation preserves satisfaction (full induction) -/
theorem bisim_preserves_satisfaction (M1 M2 : KripkeModel) (B : Bisimulation M1 M2)
    (phi : MFormula) :
    ∀ w1 w2, B.rel w1 w2 →
    (M1.satisfies w1 phi ↔ M2.satisfies w2 phi) := by
  induction phi with
  | atom a => exact fun w1 w2 hr => B.atom_agree w1 w2 hr a
  | bot => intro _ _ _; exact Iff.rfl
  | neg p ih =>
    intro w1 w2 hr
    constructor
    · intro hn hp2; exact hn ((ih w1 w2 hr).mpr hp2)
    · intro hn hp1; exact hn ((ih w1 w2 hr).mp hp1)
  | conj p q ihp ihq =>
    intro w1 w2 hr
    constructor
    · intro ⟨hp, hq⟩; exact ⟨(ihp w1 w2 hr).mp hp, (ihq w1 w2 hr).mp hq⟩
    · intro ⟨hp, hq⟩; exact ⟨(ihp w1 w2 hr).mpr hp, (ihq w1 w2 hr).mpr hq⟩
  | disj p q ihp ihq =>
    intro w1 w2 hr
    constructor
    · intro h; match h with
      | Or.inl hp => exact Or.inl ((ihp w1 w2 hr).mp hp)
      | Or.inr hq => exact Or.inr ((ihq w1 w2 hr).mp hq)
    · intro h; match h with
      | Or.inl hp => exact Or.inl ((ihp w1 w2 hr).mpr hp)
      | Or.inr hq => exact Or.inr ((ihq w1 w2 hr).mpr hq)
  | impl p q ihp ihq =>
    intro w1 w2 hr
    constructor
    · intro h hp2; exact (ihq w1 w2 hr).mp (h ((ihp w1 w2 hr).mpr hp2))
    · intro h hp1; exact (ihq w1 w2 hr).mpr (h ((ihp w1 w2 hr).mp hp1))
  | box p ih =>
    intro w1 w2 hr
    constructor
    · intro hbox v2 h2v
      obtain ⟨v1, h1v, hrv⟩ := B.back w1 w2 v2 hr h2v
      exact (ih v1 v2 hrv).mp (hbox v1 h1v)
    · intro hbox v1 h1v
      obtain ⟨v2, h2v, hrv⟩ := B.forth w1 w2 v1 hr h1v
      exact (ih v1 v2 hrv).mpr (hbox v2 h2v)
  | dia p ih =>
    intro w1 w2 hr
    constructor
    · intro ⟨v1, h1v, hv1⟩
      obtain ⟨v2, h2v, hrv⟩ := B.forth w1 w2 v1 hr h1v
      exact ⟨v2, h2v, (ih v1 v2 hrv).mp hv1⟩
    · intro ⟨v2, h2v, hv2⟩
      obtain ⟨v1, h1v, hrv⟩ := B.back w1 w2 v2 hr h2v
      exact ⟨v1, h1v, (ih v1 v2 hrv).mpr hv2⟩

/-- Satisfaction at bisimilar worlds, as a computational path between the two propositions. -/
noncomputable def bisim_satisfaction_path {M1 M2 : KripkeModel} (B : Bisimulation M1 M2)
    (phi : MFormula) (w1 : M1.frame.World) (w2 : M2.frame.World) (hr : B.rel w1 w2) :
    Path (M1.satisfies w1 phi) (M2.satisfies w2 phi) :=
  Path.stepChain (propext (bisim_preserves_satisfaction M1 M2 B phi w1 w2 hr))

-- ============================================================
-- Bounded Morphisms
-- ============================================================

/-- A bounded morphism between frames -/
structure BoundedMorphism (F1 F2 : KripkeFrame) where
  map : F1.World → F2.World
  forth : ∀ w v, F1.acc w v → F2.acc (map w) (map v)
  back : ∀ w u2, F2.acc (map w) u2 → ∃ v, F1.acc w v ∧ map v = u2

/-- Composition of bounded morphisms -/
noncomputable def bmorphism_comp {F1 F2 F3 : KripkeFrame}
    (f : BoundedMorphism F1 F2) (g : BoundedMorphism F2 F3) :
    BoundedMorphism F1 F3 where
  map := g.map ∘ f.map
  forth := by
    intro w v h
    exact g.forth _ _ (f.forth w v h)
  back := by
    intro w u3 h
    obtain ⟨u2, h2, hu2⟩ := g.back (f.map w) u3 h
    subst hu2
    obtain ⟨v, hv, hfv⟩ := f.back w u2 h2
    exact ⟨v, hv, by simp [Function.comp, hfv]⟩

/-- The graph of a bounded morphism with matching valuations is a bisimulation. -/
def Bisimulation.ofBoundedMorphism {M1 M2 : KripkeModel}
    (f : BoundedMorphism M1.frame M2.frame)
    (hval : ∀ w a, M1.val w a ↔ M2.val (f.map w) a) : Bisimulation M1 M2 where
  rel w1 w2 := f.map w1 = w2
  atom_agree w1 _ h a := h ▸ hval w1 a
  forth w1 _ v1 h hacc := ⟨f.map v1, h ▸ f.forth w1 v1 hacc, rfl⟩
  back w1 _ v2 h hacc := f.back w1 v2 (h.symm ▸ hacc)

/-- A bounded morphism with matching valuations preserves all formulas. -/
theorem boundedMorphism_preserves_satisfaction {M1 M2 : KripkeModel}
    (f : BoundedMorphism M1.frame M2.frame)
    (hval : ∀ w a, M1.val w a ↔ M2.val (f.map w) a) (phi : MFormula) (w : M1.frame.World) :
    M1.satisfies w phi ↔ M2.satisfies (f.map w) phi :=
  bisim_preserves_satisfaction M1 M2 (Bisimulation.ofBoundedMorphism f hval) phi w _ rfl

-- ============================================================
-- Generated Subframes
-- ============================================================

/-- Generated subframe: closed under accessibility -/
structure GenSubframe (F : KripkeFrame) where
  worlds : F.World → Prop
  closed : ∀ w v, worlds w → F.acc w v → worlds v

/-- Generated subframe is itself a frame -/
def genSubframeToFrame (F : KripkeFrame) (G : GenSubframe F) : KripkeFrame where
  World := { w : F.World // G.worlds w }
  acc := fun w v => F.acc w.1 v.1

/-- Reflexivity transfers to generated subframes -/
theorem genSubframe_refl (F : KripkeFrame) (G : GenSubframe F)
    (hr : F.isReflexive) :
    (genSubframeToFrame F G).isReflexive := by
  intro ⟨w, _⟩
  exact hr w

/-- Transitivity transfers to generated subframes -/
theorem genSubframe_trans (F : KripkeFrame) (G : GenSubframe F)
    (ht : F.isTransitive) :
    (genSubframeToFrame F G).isTransitive := by
  intro ⟨w, _⟩ ⟨v, _⟩ ⟨u, _⟩
  exact ht w v u

/-- Symmetry transfers to generated subframes -/
theorem genSubframe_sym (F : KripkeFrame) (G : GenSubframe F)
    (hs : F.isSymmetric) :
    (genSubframeToFrame F G).isSymmetric := by
  intro ⟨w, _⟩ ⟨v, _⟩
  exact hs w v

/-- The inclusion of a generated subframe is a bounded morphism. -/
def genInclusion (F : KripkeFrame) (G : GenSubframe F) :
    BoundedMorphism (genSubframeToFrame F G) F where
  map w := w.1
  forth _ _ h := h
  back w u h := ⟨⟨u, G.closed w.1 u w.2 h⟩, h, rfl⟩

/-- The submodel on a generated subframe. -/
def genSubmodel (M : KripkeModel) (G : GenSubframe M.frame) : KripkeModel where
  frame := genSubframeToFrame M.frame G
  val w a := M.val w.1 a

/-- A generated submodel satisfies the same formulas at its worlds. -/
theorem genSubmodel_preserves_satisfaction (M : KripkeModel) (G : GenSubframe M.frame)
    (phi : MFormula) (w : (genSubmodel M G).frame.World) :
    (genSubmodel M G).satisfies w phi ↔ M.satisfies w.1 phi :=
  boundedMorphism_preserves_satisfaction (M1 := genSubmodel M G) (M2 := M)
    (genInclusion M.frame G) (fun _ _ => Iff.rfl) phi w

-- ============================================================
-- Epistemic Logic
-- ============================================================

/-- Multi-agent epistemic formulas -/
inductive EFormula (Agent : Type) where
  | atom  : Atom → EFormula Agent
  | bot   : EFormula Agent
  | neg   : EFormula Agent → EFormula Agent
  | conj  : EFormula Agent → EFormula Agent → EFormula Agent
  | knows : Agent → EFormula Agent → EFormula Agent
  | cknow : List Agent → EFormula Agent → EFormula Agent

/-- Multi-agent Kripke model -/
structure EModel (Agent : Type) where
  World : Type
  acc : Agent → World → World → Prop
  val : World → Atom → Prop

/-- Group accessibility: union of agents' relations -/
noncomputable def groupAcc {Agent : Type} (M : EModel Agent) (agents : List Agent) :
    M.World → M.World → Prop :=
  fun w v => ∃ a, a ∈ agents ∧ M.acc a w v

/-- Transitive closure -/
inductive TClosure {A : Type} (R : A → A → Prop) : A → A → Prop where
  | base : R x y → TClosure R x y
  | step_tc : R x y → TClosure R y z → TClosure R x z

/-- Epistemic satisfaction -/
noncomputable def eSat {Agent : Type} (M : EModel Agent) : M.World → EFormula Agent → Prop
  | _, EFormula.bot => False
  | w, EFormula.atom a => M.val w a
  | w, EFormula.neg p => ¬ eSat M w p
  | w, EFormula.conj p q => eSat M w p ∧ eSat M w q
  | w, EFormula.knows ag p => ∀ v, M.acc ag w v → eSat M v p
  | w, EFormula.cknow agents p =>
    ∀ v, TClosure (groupAcc M agents) w v → eSat M v p

/-- Knowledge implies truth on reflexive epistemic frames -/
theorem knowledge_implies_truth {Agent : Type} (M : EModel Agent)
    (ag : Agent) (hrefl : ∀ w, M.acc ag w w) (w : M.World) (p : EFormula Agent) :
    eSat M w (EFormula.knows ag p) → eSat M w p := by
  intro hk
  exact hk w (hrefl w)

/-- Positive introspection (KK) on transitive frames -/
theorem positive_introspection {Agent : Type} (M : EModel Agent)
    (ag : Agent) (htrans : ∀ w v u, M.acc ag w v → M.acc ag v u → M.acc ag w u)
    (w : M.World) (p : EFormula Agent) :
    eSat M w (EFormula.knows ag p) →
    eSat M w (EFormula.knows ag (EFormula.knows ag p)) := by
  intro hk v hwv u hvu
  exact hk u (htrans w v u hwv hvu)

/-- Common knowledge implies individual knowledge -/
theorem cknow_implies_knows {Agent : Type} (M : EModel Agent)
    (ag : Agent) (agents : List Agent) (hmem : ag ∈ agents)
    (w : M.World) (p : EFormula Agent) :
    eSat M w (EFormula.cknow agents p) →
    eSat M w (EFormula.knows ag p) := by
  intro hck v hwv
  exact hck v (TClosure.base ⟨ag, hmem, hwv⟩)

/-- The transitive closure is transitive. -/
theorem TClosure.trans {A : Type} {R : A → A → Prop} {x y z : A}
    (h₁ : TClosure R x y) (h₂ : TClosure R y z) : TClosure R x z := by
  induction h₁ with
  | base h => exact .step_tc h h₂
  | step_tc h _ ih => exact .step_tc h (ih h₂)

/-- Common knowledge is itself commonly known. -/
theorem cknow_cknow {Agent : Type} (M : EModel Agent) (agents : List Agent)
    (w : M.World) (p : EFormula Agent) :
    eSat M w (EFormula.cknow agents p) →
    eSat M w (EFormula.cknow agents (EFormula.cknow agents p)) := by
  intro h v hwv u hvu
  exact h u (hwv.trans hvu)

-- ============================================================
-- Canonical Frame
-- ============================================================

/-- A maximal consistent set of formulas that contains the logic. -/
structure MCS (logic : MFormula → Prop) where
  formulas : MFormula → Prop
  contains : ∀ p, logic p → formulas p
  consistent : ¬ formulas MFormula.bot
  exclusive : ∀ p, ¬ (formulas p ∧ formulas (MFormula.neg p))
  maximal : ∀ p, formulas p ∨ formulas (MFormula.neg p)
  closed_mp : ∀ p q, formulas (MFormula.impl p q) → formulas p → formulas q

/-- The formulas true at a world where the whole logic holds form such a set, so `MCS logic`
is inhabited for every logic with a model. -/
def MCS.ofWorld {logic : MFormula → Prop} (M : KripkeModel) (w : M.frame.World)
    (h : ∀ p, logic p → M.satisfies w p) : MCS logic where
  formulas p := M.satisfies w p
  contains := h
  consistent hbot := hbot
  exclusive _ hp := hp.2 hp.1
  maximal p := Classical.em (M.satisfies w p)
  closed_mp _ _ hpq hp := hpq hp

/-- Canonical frame for a modal logic -/
noncomputable def canonicalFrame (logic : MFormula → Prop) : KripkeFrame where
  World := MCS logic
  acc := fun w v => ∀ p, w.formulas (MFormula.box p) → v.formulas p

/-- The canonical frame of a logic that contains axiom T is reflexive. -/
theorem canonical_reflexive (logic : MFormula → Prop)
    (hT : ∀ p, logic (MFormula.impl (MFormula.box p) p)) :
    (canonicalFrame logic).isReflexive := by
  intro w p hbox
  exact w.closed_mp _ _ (w.contains _ (hT p)) hbox

/-- The canonical frame of a logic that contains axiom 4 is transitive. -/
theorem canonical_transitive (logic : MFormula → Prop)
    (h4 : ∀ p, logic (MFormula.impl (MFormula.box p) (MFormula.box (MFormula.box p)))) :
    (canonicalFrame logic).isTransitive := by
  intro w v u hwv hvu p hbox
  exact hvu p (hwv (MFormula.box p) (w.closed_mp _ _ (w.contains _ (h4 p)) hbox))

-- ============================================================
-- Necessitation and Monotonicity
-- ============================================================

/-- Necessitation: if phi is valid, Box phi is valid -/
theorem necessitation (M : KripkeModel) (phi : MFormula)
    (hvalid : M.valid phi) : M.valid (MFormula.box phi) := by
  intro w v _
  exact hvalid v

/-- Box is monotone: if p → q valid then Box p → Box q valid -/
theorem box_monotone (M : KripkeModel) (p q : MFormula)
    (h : ∀ w, M.satisfies w p → M.satisfies w q) (w : M.frame.World) :
    M.satisfies w (MFormula.box p) → M.satisfies w (MFormula.box q) := by
  intro hbox v hwv
  exact h v (hbox v hwv)

/-- Diamond is monotone -/
theorem diamond_monotone (M : KripkeModel) (p q : MFormula)
    (h : ∀ w, M.satisfies w p → M.satisfies w q) (w : M.frame.World) :
    M.satisfies w (MFormula.dia p) → M.satisfies w (MFormula.dia q) := by
  intro ⟨v, hwv, hp⟩
  exact ⟨v, hwv, h v hp⟩

end ModalLogicDeep
