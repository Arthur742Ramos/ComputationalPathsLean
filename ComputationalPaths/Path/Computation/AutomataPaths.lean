/-
# Finite automata with computational paths

Deterministic and nondeterministic automata over any type of letters, with any
type of states; finiteness is assumed only where regular languages are defined.
Runs that agree are recorded as `Path`s between the states computed. The file
proves what the product, union, complement and subset constructions accept,
closure of regular languages under intersection, union and complement, the
relation between the Myhill-Nerode equivalence of a language and equivalence of
states, and that bisimilar automata accept the same words.

## References

- Hopcroft, Motwani, Ullman, "Introduction to Automata Theory"
- Sipser, "Introduction to the Theory of Computation"
-/

import ComputationalPaths.Path.Basic
import Mathlib.Data.Finite.Prod

namespace ComputationalPaths
namespace Path
namespace Computation
namespace AutomataPaths

universe u

/-! ## DFA Definition -/

/-- A deterministic automaton. `Q` is any type of states; it is assumed finite
    only where it matters (see `IsRegular`). -/
structure DFAPath (Q : Type u) (Alpha : Type u) where
  /-- Transition function. -/
  δ : Q → Alpha → Q
  /-- Initial state. -/
  q₀ : Q
  /-- Accepting states predicate. -/
  accept : Q → Prop

/-- Extended transition function for DFA on a word. -/
noncomputable def dfaExtend {Q Alpha : Type u} (M : DFAPath Q Alpha) : Q → List Alpha → Q
  | q, [] => q
  | q, a :: w => dfaExtend M (M.δ q a) w

/-- DFA acceptance: word is accepted iff extended transition from q₀ lands in accept. -/
noncomputable def dfaAccepts {Q Alpha : Type u} (M : DFAPath Q Alpha) (w : List Alpha) : Prop :=
  M.accept (dfaExtend M M.q₀ w)

/-! ## Basic DFA Path Theorems -/

/-- Empty word keeps the DFA in its current state. -/
noncomputable def dfa_empty_word {Q Alpha : Type u} (M : DFAPath Q Alpha) (q : Q) :
    Path (dfaExtend M q []) q :=
  Path.refl q

/-- Single character transition matches δ. -/
noncomputable def dfa_single_char {Q Alpha : Type u} (M : DFAPath Q Alpha) (q : Q) (a : Alpha) :
    Path (dfaExtend M q [a]) (M.δ q a) :=
  Path.refl (M.δ q a)

/-- Extending a word by one character. -/
noncomputable def dfa_extend_cons {Q Alpha : Type u} (M : DFAPath Q Alpha) (q : Q) (a : Alpha) (w : List Alpha) :
    Path (dfaExtend M q (a :: w)) (dfaExtend M (M.δ q a) w) :=
  Path.refl _

/-- Concatenation of words corresponds to sequential transition. -/
noncomputable def dfa_extend_append {Q Alpha : Type u} (M : DFAPath Q Alpha) (q : Q) (w₁ w₂ : List Alpha) :
    Path (dfaExtend M q (w₁ ++ w₂)) (dfaExtend M (dfaExtend M q w₁) w₂) := by
  induction w₁ generalizing q with
  | nil => exact Path.refl _
  | cons a w₁ ih => exact ih (M.δ q a)

/-! ## NFA Definition -/

/-- A nondeterministic automaton. `Q` is any type of states. -/
structure NFAPath (Q : Type u) (Alpha : Type u) where
  /-- Nondeterministic transition relation. -/
  δ : Q → Alpha → Q → Prop
  /-- Initial states predicate. -/
  initial : Q → Prop
  /-- Accepting states predicate. -/
  accept : Q → Prop

/-- NFA extended reachability: can reach state q' from q on word w. -/
inductive nfaReach {Q Alpha : Type u} (M : NFAPath Q Alpha) : Q → List Alpha → Q → Prop
  | empty (q : Q) : nfaReach M q [] q
  | step (q : Q) (a : Alpha) (w : List Alpha) (q' q'' : Q)
      (ht : M.δ q a q') (hr : nfaReach M q' w q'') :
      nfaReach M q (a :: w) q''

/-- NFA acceptance: some initial state reaches some accepting state. -/
noncomputable def nfaAccepts {Q Alpha : Type u} (M : NFAPath Q Alpha) (w : List Alpha) : Prop :=
  ∃ q₀ q, M.initial q₀ ∧ nfaReach M q₀ w q ∧ M.accept q

/-- Empty word NFA reach is reflexive. -/
theorem nfa_empty_reach {Q Alpha : Type u} (M : NFAPath Q Alpha) (q : Q) :
    nfaReach M q [] q :=
  nfaReach.empty q

/-! ## Product Construction -/

/-- Product of two DFAs. -/
noncomputable def ProductDFA {Q₁ Q₂ Alpha : Type u} (M₁ : DFAPath Q₁ Alpha) (M₂ : DFAPath Q₂ Alpha) :
    DFAPath (Q₁ × Q₂) Alpha where
  δ := fun ⟨q₁, q₂⟩ a => (M₁.δ q₁ a, M₂.δ q₂ a)
  q₀ := (M₁.q₀, M₂.q₀)
  accept := fun ⟨q₁, q₂⟩ => M₁.accept q₁ ∧ M₂.accept q₂

/-- Product DFA extend decomposes into components. -/
noncomputable def product_dfa_extend {Q₁ Q₂ Alpha : Type u}
    (M₁ : DFAPath Q₁ Alpha) (M₂ : DFAPath Q₂ Alpha)
    (q₁ : Q₁) (q₂ : Q₂) (w : List Alpha) :
    Path (dfaExtend (ProductDFA M₁ M₂) (q₁, q₂) w)
         (dfaExtend M₁ q₁ w, dfaExtend M₂ q₂ w) := by
  induction w generalizing q₁ q₂ with
  | nil => exact Path.refl _
  | cons a w ih => exact ih (M₁.δ q₁ a) (M₂.δ q₂ a)

/-- The product automaton accepts the intersection. -/
theorem product_accepts_iff {Q₁ Q₂ Alpha : Type u}
    (M₁ : DFAPath Q₁ Alpha) (M₂ : DFAPath Q₂ Alpha) (w : List Alpha) :
    dfaAccepts (ProductDFA M₁ M₂) w ↔ dfaAccepts M₁ w ∧ dfaAccepts M₂ w := by
  show (ProductDFA M₁ M₂).accept (dfaExtend (ProductDFA M₁ M₂) (M₁.q₀, M₂.q₀) w) ↔ _
  rw [(product_dfa_extend M₁ M₂ M₁.q₀ M₂.q₀ w).proof]
  exact Iff.rfl

/-! ## Complement Construction -/

/-- Complement DFA: swap accepting and rejecting states. -/
noncomputable def ComplementDFA {Q Alpha : Type u} (M : DFAPath Q Alpha) : DFAPath Q Alpha where
  δ := M.δ
  q₀ := M.q₀
  accept := fun q => ¬ M.accept q

/-- Complement preserves transitions. -/
noncomputable def complement_extend {Q Alpha : Type u} (M : DFAPath Q Alpha) (q : Q) (w : List Alpha) :
    Path (dfaExtend (ComplementDFA M) q w) (dfaExtend M q w) := by
  induction w generalizing q with
  | nil => exact Path.refl _
  | cons a w ih => exact ih (M.δ q a)

/-- The complement automaton accepts the complement. -/
theorem complement_accepts_iff {Q Alpha : Type u} (M : DFAPath Q Alpha) (w : List Alpha) :
    dfaAccepts (ComplementDFA M) w ↔ ¬ dfaAccepts M w := by
  show ¬ M.accept (dfaExtend (ComplementDFA M) M.q₀ w) ↔ _
  rw [(complement_extend M M.q₀ w).proof]
  exact Iff.rfl

/-! ## Subset Construction (NFA → DFA) -/

/-- Subset construction: state is a set of NFA states. -/
noncomputable def SubsetDFA {Q Alpha : Type u} (M : NFAPath Q Alpha) : DFAPath (Q → Prop) Alpha where
  δ := fun S a => fun q' => ∃ q, S q ∧ M.δ q a q'
  q₀ := M.initial
  accept := fun S => ∃ q, S q ∧ M.accept q

/-- Subset DFA initial state matches NFA initial states. -/
noncomputable def subset_initial {Q Alpha : Type u} (M : NFAPath Q Alpha) :
    Path (SubsetDFA M).q₀ M.initial :=
  Path.refl _

/-- From the set `S`, the subset automaton reaches the set of states that the
    NFA reaches from some member of `S`. -/
theorem subset_extend_iff {Q Alpha : Type u} (M : NFAPath Q Alpha) (S : Q → Prop)
    (w : List Alpha) (q : Q) :
    dfaExtend (SubsetDFA M) S w q ↔ ∃ p, S p ∧ nfaReach M p w q := by
  induction w generalizing S with
  | nil =>
    constructor
    · exact fun h => ⟨q, h, nfaReach.empty q⟩
    · rintro ⟨p, hp, hr⟩
      cases hr
      exact hp
  | cons a w ih =>
    refine (ih ((SubsetDFA M).δ S a)).trans ?_
    constructor
    · rintro ⟨p', ⟨p, hp, ht⟩, hr⟩
      exact ⟨p, hp, nfaReach.step p a w p' q ht hr⟩
    · rintro ⟨p, hp, hr⟩
      cases hr with
      | step _ _ _ p' _ ht hr => exact ⟨p', ⟨p, hp, ht⟩, hr⟩

/-- The subset automaton accepts the language of the NFA. -/
theorem subset_accepts_iff {Q Alpha : Type u} (M : NFAPath Q Alpha) (w : List Alpha) :
    dfaAccepts (SubsetDFA M) w ↔ nfaAccepts M w := by
  constructor
  · rintro ⟨q, hq, ha⟩
    obtain ⟨p, hp, hr⟩ := (subset_extend_iff M M.initial w q).mp hq
    exact ⟨p, q, hp, hr, ha⟩
  · rintro ⟨p, q, hp, hr, ha⟩
    exact ⟨q, (subset_extend_iff M M.initial w q).mpr ⟨p, hp, hr⟩, ha⟩

/-! ## Union DFA -/

/-- Union DFA via product construction. -/
noncomputable def UnionDFA {Q₁ Q₂ Alpha : Type u} (M₁ : DFAPath Q₁ Alpha) (M₂ : DFAPath Q₂ Alpha) :
    DFAPath (Q₁ × Q₂) Alpha where
  δ := fun ⟨q₁, q₂⟩ a => (M₁.δ q₁ a, M₂.δ q₂ a)
  q₀ := (M₁.q₀, M₂.q₀)
  accept := fun ⟨q₁, q₂⟩ => M₁.accept q₁ ∨ M₂.accept q₂

/-- Union DFA has same transition as product. -/
noncomputable def union_extend_eq_product {Q₁ Q₂ Alpha : Type u}
    (M₁ : DFAPath Q₁ Alpha) (M₂ : DFAPath Q₂ Alpha)
    (q₁ : Q₁) (q₂ : Q₂) (w : List Alpha) :
    Path (dfaExtend (UnionDFA M₁ M₂) (q₁, q₂) w)
         (dfaExtend M₁ q₁ w, dfaExtend M₂ q₂ w) := by
  induction w generalizing q₁ q₂ with
  | nil => exact Path.refl _
  | cons a w ih => exact ih (M₁.δ q₁ a) (M₂.δ q₂ a)

/-- The union automaton accepts the union. -/
theorem union_accepts_iff {Q₁ Q₂ Alpha : Type u}
    (M₁ : DFAPath Q₁ Alpha) (M₂ : DFAPath Q₂ Alpha) (w : List Alpha) :
    dfaAccepts (UnionDFA M₁ M₂) w ↔ dfaAccepts M₁ w ∨ dfaAccepts M₂ w := by
  show (UnionDFA M₁ M₂).accept (dfaExtend (UnionDFA M₁ M₂) (M₁.q₀, M₂.q₀) w) ↔ _
  rw [(union_extend_eq_product M₁ M₂ M₁.q₀ M₂.q₀ w).proof]
  exact Iff.rfl

/-! ## Regular languages -/

/-- A language is regular when a deterministic automaton with finitely many
    states accepts exactly its words. -/
def IsRegular {Alpha : Type u} (L : List Alpha → Prop) : Prop :=
  ∃ Q : Type u, Finite Q ∧ ∃ M : DFAPath Q Alpha, ∀ w, dfaAccepts M w ↔ L w

/-- Regular languages are closed under intersection. -/
theorem IsRegular.inter {Alpha : Type u} {L₁ L₂ : List Alpha → Prop}
    (h₁ : IsRegular L₁) (h₂ : IsRegular L₂) : IsRegular (fun w => L₁ w ∧ L₂ w) := by
  obtain ⟨Q₁, _, M₁, e₁⟩ := h₁
  obtain ⟨Q₂, _, M₂, e₂⟩ := h₂
  exact ⟨Q₁ × Q₂, inferInstance, ProductDFA M₁ M₂, fun w =>
    (product_accepts_iff M₁ M₂ w).trans (and_congr (e₁ w) (e₂ w))⟩

/-- Regular languages are closed under union. -/
theorem IsRegular.union {Alpha : Type u} {L₁ L₂ : List Alpha → Prop}
    (h₁ : IsRegular L₁) (h₂ : IsRegular L₂) : IsRegular (fun w => L₁ w ∨ L₂ w) := by
  obtain ⟨Q₁, _, M₁, e₁⟩ := h₁
  obtain ⟨Q₂, _, M₂, e₂⟩ := h₂
  exact ⟨Q₁ × Q₂, inferInstance, UnionDFA M₁ M₂, fun w =>
    (union_accepts_iff M₁ M₂ w).trans (or_congr (e₁ w) (e₂ w))⟩

/-- Regular languages are closed under complement. -/
theorem IsRegular.compl {Alpha : Type u} {L : List Alpha → Prop}
    (h : IsRegular L) : IsRegular (fun w => ¬ L w) := by
  obtain ⟨Q, hQ, M, e⟩ := h
  exact ⟨Q, hQ, ComplementDFA M, fun w =>
    (complement_accepts_iff M w).trans (not_congr (e w))⟩

/-- The language of a finite NFA is regular. -/
theorem isRegular_nfaAccepts {Q Alpha : Type u} [Finite Q] (M : NFAPath Q Alpha) :
    IsRegular (nfaAccepts M) :=
  ⟨Q → Prop, inferInstance, SubsetDFA M, subset_accepts_iff M⟩

/-! ## Words leading to the same state, and Myhill-Nerode equivalence -/

/-- Two words lead the automaton to the same state. -/
def sameStateEquiv {Q Alpha : Type u} (M : DFAPath Q Alpha) (w₁ w₂ : List Alpha) : Prop :=
  dfaExtend M M.q₀ w₁ = dfaExtend M M.q₀ w₂

/-- Leading to the same state is reflexive. -/
theorem mn_refl {Q Alpha : Type u} (M : DFAPath Q Alpha) (w : List Alpha) :
    sameStateEquiv M w w :=
  rfl

/-- Leading to the same state is symmetric. -/
theorem mn_symm {Q Alpha : Type u} (M : DFAPath Q Alpha) (w₁ w₂ : List Alpha)
    (h : sameStateEquiv M w₁ w₂) : sameStateEquiv M w₂ w₁ :=
  h.symm

/-- Leading to the same state is transitive. -/
theorem mn_trans_pf {Q Alpha : Type u} (M : DFAPath Q Alpha) (w₁ w₂ w₃ : List Alpha)
    (h₁₂ : sameStateEquiv M w₁ w₂) (h₂₃ : sameStateEquiv M w₂ w₃) :
    sameStateEquiv M w₁ w₃ :=
  h₁₂.trans h₂₃

/-- Words leading to the same state still do after appending a suffix. -/
theorem mn_right_congruent {Q Alpha : Type u} (M : DFAPath Q Alpha) (w₁ w₂ : List Alpha)
    (z : List Alpha) (h : sameStateEquiv M w₁ w₂) :
    sameStateEquiv M (w₁ ++ z) (w₂ ++ z) := by
  unfold sameStateEquiv
  rw [(dfa_extend_append M M.q₀ w₁ z).proof, (dfa_extend_append M M.q₀ w₂ z).proof]
  unfold sameStateEquiv at h
  rw [h]

/-- Words leading to the same state are accepted or rejected together. -/
theorem mn_acceptance {Q Alpha : Type u} (M : DFAPath Q Alpha) (w₁ w₂ : List Alpha)
    (h : sameStateEquiv M w₁ w₂) : dfaAccepts M w₁ ↔ dfaAccepts M w₂ := by
  unfold dfaAccepts; unfold sameStateEquiv at h; rw [h]

/-- The Myhill-Nerode equivalence of a language: no suffix tells the two words
    apart. -/
def NerodeEquiv {Alpha : Type u} (L : List Alpha → Prop) (w₁ w₂ : List Alpha) : Prop :=
  ∀ z, L (w₁ ++ z) ↔ L (w₂ ++ z)

/-- Myhill-Nerode equivalence is a right congruence. -/
theorem NerodeEquiv.append_right {Alpha : Type u} {L : List Alpha → Prop}
    {w₁ w₂ : List Alpha} (h : NerodeEquiv L w₁ w₂) (z : List Alpha) :
    NerodeEquiv L (w₁ ++ z) (w₂ ++ z) :=
  fun z' => by simpa only [List.append_assoc] using h (z ++ z')

/-- Myhill-Nerode equivalent words are both in the language or both outside it. -/
theorem NerodeEquiv.mem_iff {Alpha : Type u} {L : List Alpha → Prop}
    {w₁ w₂ : List Alpha} (h : NerodeEquiv L w₁ w₂) : L w₁ ↔ L w₂ := by
  simpa only [List.append_nil] using h []

/-- Words leading to the same state are Myhill-Nerode equivalent for the
    language of the automaton. -/
theorem sameStateEquiv.nerodeEquiv {Q Alpha : Type u} {M : DFAPath Q Alpha}
    {w₁ w₂ : List Alpha} (h : sameStateEquiv M w₁ w₂) :
    NerodeEquiv (dfaAccepts M) w₁ w₂ :=
  fun z => mn_acceptance M _ _ (mn_right_congruent M w₁ w₂ z h)

/-! ## State Reachability as Path Existence -/

/-- DFA state reachability: q' is reachable from q. -/
noncomputable def dfaReachable {Q Alpha : Type u} (M : DFAPath Q Alpha) (q q' : Q) : Prop :=
  ∃ w : List Alpha, dfaExtend M q w = q'

/-- Every state is reachable from itself (empty word). -/
theorem reachable_refl {Q Alpha : Type u} (M : DFAPath Q Alpha) (q : Q) :
    dfaReachable M q q :=
  ⟨[], rfl⟩

/-- Reachability is transitive. -/
theorem reachable_trans {Q Alpha : Type u} (M : DFAPath Q Alpha) (q₁ q₂ q₃ : Q)
    (h₁ : dfaReachable M q₁ q₂) (h₂ : dfaReachable M q₂ q₃) :
    dfaReachable M q₁ q₃ := by
  obtain ⟨w₁, hw₁⟩ := h₁
  obtain ⟨w₂, hw₂⟩ := h₂
  exact ⟨w₁ ++ w₂, by rw [(dfa_extend_append M q₁ w₁ w₂).proof, hw₁, hw₂]⟩

/-! ## Equivalence of states -/

/-- Two states are equivalent if they accept the same continuations. -/
noncomputable def stateEquiv {Q Alpha : Type u} (M : DFAPath Q Alpha) (q₁ q₂ : Q) : Prop :=
  ∀ w : List Alpha, M.accept (dfaExtend M q₁ w) ↔ M.accept (dfaExtend M q₂ w)

/-- State equivalence is reflexive. -/
theorem stateEquiv_refl {Q Alpha : Type u} (M : DFAPath Q Alpha) (q : Q) :
    stateEquiv M q q :=
  fun _ => Iff.rfl

/-- State equivalence is symmetric. -/
theorem stateEquiv_symm {Q Alpha : Type u} (M : DFAPath Q Alpha) (q₁ q₂ : Q)
    (h : stateEquiv M q₁ q₂) : stateEquiv M q₂ q₁ :=
  fun w => (h w).symm

/-- State equivalence is transitive. -/
theorem stateEquiv_trans {Q Alpha : Type u} (M : DFAPath Q Alpha) (q₁ q₂ q₃ : Q)
    (h₁ : stateEquiv M q₁ q₂) (h₂ : stateEquiv M q₂ q₃) : stateEquiv M q₁ q₃ :=
  fun w => Iff.trans (h₁ w) (h₂ w)

/-- Equivalent states move to equivalent states. -/
theorem stateEquiv_congr {Q Alpha : Type u} {M : DFAPath Q Alpha} {q₁ q₂ : Q}
    (h : stateEquiv M q₁ q₂) (a : Alpha) : stateEquiv M (M.δ q₁ a) (M.δ q₂ a) :=
  fun w => h (a :: w)

/-- Equivalent states are both accepting or both rejecting. -/
theorem stateEquiv_accept {Q Alpha : Type u} {M : DFAPath Q Alpha} {q₁ q₂ : Q}
    (h : stateEquiv M q₁ q₂) : M.accept q₁ ↔ M.accept q₂ :=
  h []

/-- Two words are Myhill-Nerode equivalent for the language of `M` exactly when
    the states they lead to are equivalent. -/
theorem nerodeEquiv_dfaAccepts_iff {Q Alpha : Type u} (M : DFAPath Q Alpha)
    (w₁ w₂ : List Alpha) :
    NerodeEquiv (dfaAccepts M) w₁ w₂ ↔
      stateEquiv M (dfaExtend M M.q₀ w₁) (dfaExtend M M.q₀ w₂) := by
  refine forall_congr' fun z => ?_
  unfold dfaAccepts
  rw [(dfa_extend_append M M.q₀ w₁ z).proof, (dfa_extend_append M M.q₀ w₂ z).proof]

/-- States told apart by acceptance, now or after reading more letters. -/
inductive Distinguishable {Q Alpha : Type u} (M : DFAPath Q Alpha) : Q → Q → Prop where
  | base {q₁ q₂ : Q} : ¬ (M.accept q₁ ↔ M.accept q₂) → Distinguishable M q₁ q₂
  | step {q₁ q₂ : Q} (a : Alpha) :
      Distinguishable M (M.δ q₁ a) (M.δ q₂ a) → Distinguishable M q₁ q₂

/-- Distinguishable states are not equivalent. -/
theorem Distinguishable.not_nerode {Q Alpha : Type u} {M : DFAPath Q Alpha} {q₁ q₂ : Q}
    (d : Distinguishable M q₁ q₂) : ¬ stateEquiv M q₁ q₂ := by
  induction d with
  | base hne => exact fun h => hne (stateEquiv_accept h)
  | step a _ ih => exact fun h => ih (stateEquiv_congr h a)

/-- States are distinguishable exactly when they are not equivalent. -/
theorem distinguishable_iff_not_stateEquiv {Q Alpha : Type u} (M : DFAPath Q Alpha)
    (q₁ q₂ : Q) : Distinguishable M q₁ q₂ ↔ ¬ stateEquiv M q₁ q₂ := by
  refine ⟨Distinguishable.not_nerode, fun h => ?_⟩
  obtain ⟨w, hw⟩ := Classical.not_forall.mp h
  clear h
  induction w generalizing q₁ q₂ with
  | nil => exact Distinguishable.base hw
  | cons a w ih => exact Distinguishable.step a (ih _ _ hw)

/-! ## Bisimulation -/

/-- A bisimulation between two automata, whose state types may differ. -/
structure Bisimulation {Q₁ Q₂ Alpha : Type u} (M₁ : DFAPath Q₁ Alpha)
    (M₂ : DFAPath Q₂ Alpha) where
  /-- The relation between states. -/
  rel : Q₁ → Q₂ → Prop
  /-- The initial states are related. -/
  start_rel : rel M₁.q₀ M₂.q₀
  /-- Related states move to related states. -/
  step_rel : ∀ q₁ q₂ a, rel q₁ q₂ → rel (M₁.δ q₁ a) (M₂.δ q₂ a)
  /-- Related states agree on acceptance. -/
  accept_compat : ∀ q₁ q₂, rel q₁ q₂ → (M₁.accept q₁ ↔ M₂.accept q₂)

/-- Related states stay related along any word. -/
theorem Bisimulation.deltaStar_rel {Q₁ Q₂ Alpha : Type u} {M₁ : DFAPath Q₁ Alpha}
    {M₂ : DFAPath Q₂ Alpha} (B : Bisimulation M₁ M₂) (q₁ : Q₁) (q₂ : Q₂) (w : List Alpha)
    (h : B.rel q₁ q₂) : B.rel (dfaExtend M₁ q₁ w) (dfaExtend M₂ q₂ w) := by
  induction w generalizing q₁ q₂ with
  | nil => exact h
  | cons a w ih => exact ih _ _ (B.step_rel q₁ q₂ a h)

/-- Bisimilar automata accept the same words. -/
theorem Bisimulation.toLangEquiv {Q₁ Q₂ Alpha : Type u} {M₁ : DFAPath Q₁ Alpha}
    {M₂ : DFAPath Q₂ Alpha} (B : Bisimulation M₁ M₂) (w : List Alpha) :
    dfaAccepts M₁ w ↔ dfaAccepts M₂ w :=
  B.accept_compat _ _ (B.deltaStar_rel _ _ w B.start_rel)

/-! ## Congruence of transitions -/

/-- congrArg for DFA transitions. -/
noncomputable def congrArg_dfa_transition {Q Alpha : Type u} (M : DFAPath Q Alpha) (a : Alpha)
    {q₁ q₂ : Q} (h : Path q₁ q₂) : Path (M.δ q₁ a) (M.δ q₂ a) :=
  Path.congrArg (fun q => M.δ q a) h

end AutomataPaths
end Computation
end Path
end ComputationalPaths
