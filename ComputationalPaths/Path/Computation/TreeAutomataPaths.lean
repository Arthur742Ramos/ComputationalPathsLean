/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fin.VecNotation

/-!
# Tree automata on ranked trees

Trees are built over a ranked alphabet: each label `f : Sigma` has `arity f`
children, and the leaves are the labels of arity `0`.

- A bottom-up automaton computes a state for every tree; the run of the product
  automaton is the pair of the two runs.
- A top-down deterministic automaton assigns states to children from the state of
  their parent, and rejects where no transition is given.
- A tree language is regular when a bottom-up automaton with finitely many
  states accepts it. Regular languages are closed under intersection, union and
  complement.
- The example is the language of Boolean expressions that evaluate to true.

## References

- Comon et al., "Tree Automata Techniques and Applications"
- Gécseg, Steinby, "Tree Languages and Tree Automata"
-/

namespace ComputationalPaths
namespace Path
namespace Computation
namespace TreeAutomataPaths

universe u v w

/-! ## Ranked trees -/

/-- Trees over a ranked alphabet: a node labelled `f` has `arity f` children. -/
inductive RTree {Sigma : Type u} (arity : Sigma → Nat) : Type u
  | node (f : Sigma) (children : Fin (arity f) → RTree arity) : RTree arity

variable {Sigma : Type u} {arity : Sigma → Nat}

/-- The number of nodes of a tree. -/
def treeSize : RTree arity → Nat
  | .node _ children => 1 + (List.ofFn fun i => treeSize (children i)).sum

theorem treeSize_pos (t : RTree arity) : 0 < treeSize t := by
  cases t
  simp only [treeSize]
  omega

/-! ## Bottom-up automata -/

/-- A bottom-up deterministic tree automaton. -/
structure BUTreeAuto (arity : Sigma → Nat) (Q : Type v) where
  /-- The state of a node from its label and the states of its children. -/
  δ : (f : Sigma) → (Fin (arity f) → Q) → Q
  /-- Accepting states. -/
  accept : Q → Prop

variable {Q : Type v} {Q₁ : Type v} {Q₂ : Type w}

/-- The state a bottom-up automaton computes on a tree. -/
def buRun (A : BUTreeAuto arity Q) : RTree arity → Q
  | .node f children => A.δ f fun i => buRun A (children i)

/-- A tree is accepted when the state computed on it is accepting. -/
def buAccepts (A : BUTreeAuto arity Q) (t : RTree arity) : Prop :=
  A.accept (buRun A t)

/-! ## Top-down automata -/

/-- A top-down deterministic tree automaton. A transition `none` rejects. -/
structure TDTreeAuto (arity : Sigma → Nat) (Q : Type v) where
  /-- The state at the root. -/
  q₀ : Q
  /-- The states of the children, from the state of the node and its label. -/
  δ : Q → (f : Sigma) → Option (Fin (arity f) → Q)

/-- `tdAccepts A q t`: there is a run on `t` starting in `q`. -/
inductive tdAccepts (A : TDTreeAuto arity Q) : Q → RTree arity → Prop
  | node (q : Q) (f : Sigma) (children : Fin (arity f) → RTree arity)
      (qs : Fin (arity f) → Q) (hq : A.δ q f = some qs)
      (hchildren : ∀ i, tdAccepts A (qs i) (children i)) :
      tdAccepts A q (.node f children)

/-- A top-down automaton accepts a tree from its initial state. -/
def tdAcceptsTree (A : TDTreeAuto arity Q) (t : RTree arity) : Prop :=
  tdAccepts A A.q₀ t

/-! ## Product, union and complement -/

/-- The product automaton, accepting when both components accept. -/
def ProductBUTA (A₁ : BUTreeAuto arity Q₁) (A₂ : BUTreeAuto arity Q₂) :
    BUTreeAuto arity (Q₁ × Q₂) where
  δ := fun f qs => (A₁.δ f fun i => (qs i).1, A₂.δ f fun i => (qs i).2)
  accept := fun q => A₁.accept q.1 ∧ A₂.accept q.2

/-- The product automaton with the union acceptance condition. -/
def unionBUTA (A₁ : BUTreeAuto arity Q₁) (A₂ : BUTreeAuto arity Q₂) :
    BUTreeAuto arity (Q₁ × Q₂) where
  δ := (ProductBUTA A₁ A₂).δ
  accept := fun q => A₁.accept q.1 ∨ A₂.accept q.2

/-- The automaton with the complementary accepting states. -/
def complementBUTA (A : BUTreeAuto arity Q) : BUTreeAuto arity Q where
  δ := A.δ
  accept := fun q => ¬ A.accept q

/-- The run of the product is the pair of the runs. -/
theorem buRun_product (A₁ : BUTreeAuto arity Q₁) (A₂ : BUTreeAuto arity Q₂)
    (t : RTree arity) :
    buRun (ProductBUTA A₁ A₂) t = (buRun A₁ t, buRun A₂ t) := by
  induction t with
  | node f children ih =>
    simp only [buRun, ih]
    rfl

/-- `buRun_product` as a computational path. -/
noncomputable def buRun_product_path (A₁ : BUTreeAuto arity Q₁)
    (A₂ : BUTreeAuto arity Q₂) (t : RTree arity) :
    Path (buRun (ProductBUTA A₁ A₂) t) (buRun A₁ t, buRun A₂ t) :=
  Path.stepChain (buRun_product A₁ A₂ t)

theorem buRun_union (A₁ : BUTreeAuto arity Q₁) (A₂ : BUTreeAuto arity Q₂)
    (t : RTree arity) :
    buRun (unionBUTA A₁ A₂) t = (buRun A₁ t, buRun A₂ t) := by
  induction t with
  | node f children ih =>
    simp only [buRun, ih]
    rfl

theorem buRun_complement (A : BUTreeAuto arity Q) (t : RTree arity) :
    buRun (complementBUTA A) t = buRun A t := by
  induction t with
  | node f children ih =>
    simp only [buRun, ih]
    rfl

theorem buAccepts_product (A₁ : BUTreeAuto arity Q₁) (A₂ : BUTreeAuto arity Q₂)
    (t : RTree arity) :
    buAccepts (ProductBUTA A₁ A₂) t ↔ buAccepts A₁ t ∧ buAccepts A₂ t := by
  unfold buAccepts
  rw [buRun_product]
  rfl

theorem buAccepts_union (A₁ : BUTreeAuto arity Q₁) (A₂ : BUTreeAuto arity Q₂)
    (t : RTree arity) :
    buAccepts (unionBUTA A₁ A₂) t ↔ buAccepts A₁ t ∨ buAccepts A₂ t := by
  unfold buAccepts
  rw [buRun_union]
  rfl

theorem buAccepts_complement (A : BUTreeAuto arity Q) (t : RTree arity) :
    buAccepts (complementBUTA A) t ↔ ¬ buAccepts A t := by
  unfold buAccepts
  rw [buRun_complement]
  rfl

/-! ## Tree languages -/

/-- A tree language: a set of trees. -/
def TreeLang (arity : Sigma → Nat) := RTree arity → Prop

/-- The language recognized by a bottom-up automaton. -/
def buLang (A : BUTreeAuto arity Q) : TreeLang arity :=
  fun t => buAccepts A t

/-- Union of tree languages. -/
def treeLangUnion (L₁ L₂ : TreeLang arity) : TreeLang arity :=
  fun t => L₁ t ∨ L₂ t

/-- Intersection of tree languages. -/
def treeLangInter (L₁ L₂ : TreeLang arity) : TreeLang arity :=
  fun t => L₁ t ∧ L₂ t

/-- Complement of a tree language. -/
def treeLangCompl (L : TreeLang arity) : TreeLang arity :=
  fun t => ¬ L t

theorem treeLang_union_comm (L₁ L₂ : TreeLang arity) (t : RTree arity) :
    treeLangUnion L₁ L₂ t ↔ treeLangUnion L₂ L₁ t :=
  Or.comm

theorem treeLang_inter_comm (L₁ L₂ : TreeLang arity) (t : RTree arity) :
    treeLangInter L₁ L₂ t ↔ treeLangInter L₂ L₁ t :=
  And.comm

theorem treeLang_union_assoc (L₁ L₂ L₃ : TreeLang arity) (t : RTree arity) :
    treeLangUnion (treeLangUnion L₁ L₂) L₃ t ↔
      treeLangUnion L₁ (treeLangUnion L₂ L₃) t :=
  or_assoc

theorem treeLang_inter_union_distrib (L₁ L₂ L₃ : TreeLang arity)
    (t : RTree arity) :
    treeLangInter L₁ (treeLangUnion L₂ L₃) t ↔
      treeLangUnion (treeLangInter L₁ L₂) (treeLangInter L₁ L₃) t :=
  and_or_left

/-! ## Regular tree languages -/

/-- A language is regular when a bottom-up automaton with finitely many states
accepts exactly its trees. -/
def IsRegularTree (L : TreeLang arity) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (A : BUTreeAuto arity Q),
    ∀ t, buAccepts A t ↔ L t

theorem IsRegularTree.inter {L₁ L₂ : TreeLang arity}
    (h₁ : IsRegularTree L₁) (h₂ : IsRegularTree L₂) :
    IsRegularTree (treeLangInter L₁ L₂) := by
  obtain ⟨Q₁, _, A₁, e₁⟩ := h₁
  obtain ⟨Q₂, _, A₂, e₂⟩ := h₂
  exact ⟨Q₁ × Q₂, inferInstance, ProductBUTA A₁ A₂, fun t =>
    (buAccepts_product A₁ A₂ t).trans (and_congr (e₁ t) (e₂ t))⟩

theorem IsRegularTree.union {L₁ L₂ : TreeLang arity}
    (h₁ : IsRegularTree L₁) (h₂ : IsRegularTree L₂) :
    IsRegularTree (treeLangUnion L₁ L₂) := by
  obtain ⟨Q₁, _, A₁, e₁⟩ := h₁
  obtain ⟨Q₂, _, A₂, e₂⟩ := h₂
  exact ⟨Q₁ × Q₂, inferInstance, unionBUTA A₁ A₂, fun t =>
    (buAccepts_union A₁ A₂ t).trans (or_congr (e₁ t) (e₂ t))⟩

theorem IsRegularTree.compl {L : TreeLang arity} (h : IsRegularTree L) :
    IsRegularTree (treeLangCompl L) := by
  obtain ⟨Q, _, A, e⟩ := h
  exact ⟨Q, inferInstance, complementBUTA A, fun t =>
    (buAccepts_complement A t).trans (not_congr (e t))⟩

/-! ## Example: Boolean expressions -/

/-- Labels of Boolean expressions. -/
inductive BoolSym
  | and
  | or
  | tt
  | ff

/-- `and` and `or` are binary; `tt` and `ff` are leaves. -/
def boolArity : BoolSym → Nat
  | .and => 2
  | .or => 2
  | .tt => 0
  | .ff => 0

/-- The leaf `true`. -/
def tt : RTree boolArity := .node .tt Fin.elim0

/-- The leaf `false`. -/
def ff : RTree boolArity := .node .ff Fin.elim0

/-- A conjunction. -/
def conj (s t : RTree boolArity) : RTree boolArity := .node .and ![s, t]

/-- A disjunction. -/
def disj (s t : RTree boolArity) : RTree boolArity := .node .or ![s, t]

/-- The expressions that evaluate to true. -/
inductive EvaluatesTrue : RTree boolArity → Prop
  | tt (c : Fin 0 → RTree boolArity) : EvaluatesTrue (.node .tt c)
  | and (c : Fin 2 → RTree boolArity) :
      EvaluatesTrue (c 0) → EvaluatesTrue (c 1) → EvaluatesTrue (.node .and c)
  | orLeft (c : Fin 2 → RTree boolArity) :
      EvaluatesTrue (c 0) → EvaluatesTrue (.node .or c)
  | orRight (c : Fin 2 → RTree boolArity) :
      EvaluatesTrue (c 1) → EvaluatesTrue (.node .or c)

/-- The two-state automaton that evaluates an expression. -/
def boolAuto : BUTreeAuto boolArity Bool where
  δ := fun f => match f with
    | .and => fun c => c (0 : Fin 2) && c (1 : Fin 2)
    | .or => fun c => c (0 : Fin 2) || c (1 : Fin 2)
    | .tt => fun _ => true
    | .ff => fun _ => false
  accept := fun q => q = true

theorem buAccepts_boolAuto (t : RTree boolArity) :
    buAccepts boolAuto t ↔ EvaluatesTrue t := by
  unfold buAccepts
  constructor
  · induction t with
    | node f c ih =>
      intro h
      cases f with
      | and =>
        have h' : (buRun boolAuto (c (0 : Fin 2)) &&
            buRun boolAuto (c (1 : Fin 2))) = true := h
        rw [Bool.and_eq_true] at h'
        exact .and c (ih _ h'.1) (ih _ h'.2)
      | or =>
        have h' : (buRun boolAuto (c (0 : Fin 2)) ||
            buRun boolAuto (c (1 : Fin 2))) = true := h
        rw [Bool.or_eq_true] at h'
        exact h'.elim (fun k => .orLeft c (ih _ k)) (fun k => .orRight c (ih _ k))
      | tt => exact .tt c
      | ff => exact absurd (show false = true from h) Bool.false_ne_true
  · intro h
    induction h with
    | tt c => rfl
    | and c _ _ ih₀ ih₁ =>
      change (buRun boolAuto (c (0 : Fin 2)) &&
        buRun boolAuto (c (1 : Fin 2))) = true
      rw [show buRun boolAuto (c (0 : Fin 2)) = true from ih₀,
        show buRun boolAuto (c (1 : Fin 2)) = true from ih₁]
      rfl
    | orLeft c _ ih =>
      change (buRun boolAuto (c (0 : Fin 2)) ||
        buRun boolAuto (c (1 : Fin 2))) = true
      rw [show buRun boolAuto (c (0 : Fin 2)) = true from ih, Bool.true_or]
    | orRight c _ ih =>
      change (buRun boolAuto (c (0 : Fin 2)) ||
        buRun boolAuto (c (1 : Fin 2))) = true
      rw [show buRun boolAuto (c (1 : Fin 2)) = true from ih, Bool.or_true]

theorem isRegularTree_evaluatesTrue : IsRegularTree EvaluatesTrue :=
  ⟨Bool, inferInstance, boolAuto, buAccepts_boolAuto⟩

/-- `true or false` evaluates to true. -/
theorem evaluatesTrue_disj : EvaluatesTrue (disj tt ff) :=
  (buAccepts_boolAuto _).mp (show buRun boolAuto (disj tt ff) = true from rfl)

/-- `true and false` does not evaluate to true. -/
theorem not_evaluatesTrue_conj : ¬ EvaluatesTrue (conj tt ff) := fun h =>
  Bool.false_ne_true
    (show false = true from (buAccepts_boolAuto _).mpr h)

/-- A top-down automaton for the expressions built from `and` and `true`. -/
def allTrueAuto : TDTreeAuto boolArity Unit where
  q₀ := ()
  δ := fun _ f => match f with
    | .and => some fun _ => ()
    | .tt => some fun _ => ()
    | .or => none
    | .ff => none

theorem tdAcceptsTree_allTrueAuto_conj :
    tdAcceptsTree allTrueAuto (conj tt tt) := by
  have leaf : tdAccepts allTrueAuto () tt :=
    .node () BoolSym.tt _ (fun _ => ()) rfl (fun i => Fin.elim0 i)
  refine .node () BoolSym.and _ (fun _ => ()) rfl ?_
  intro (i : Fin 2)
  match i with
  | 0 => exact leaf
  | 1 => exact leaf

theorem not_tdAcceptsTree_allTrueAuto_conj :
    ¬ tdAcceptsTree allTrueAuto (conj tt ff) := by
  intro h
  cases h with
  | node _ _ _ qs _ hchildren =>
    have k : tdAccepts allTrueAuto (qs (1 : Fin 2)) ff := hchildren (1 : Fin 2)
    cases k with
    | node _ _ _ _ hq _ => exact Option.some_ne_none _ hq.symm

end TreeAutomataPaths
end Computation
end Path
end ComputationalPaths
