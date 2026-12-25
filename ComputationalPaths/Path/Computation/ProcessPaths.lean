/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Process Algebra

Labelled transition systems with CCS-like actions, paths between pairs of states,
reachability, simulation and strong bisimulation, products and images of systems,
and traces with the actions on a label deleted or with new labels.

A simulation carries traces along (`Simulation.reaches`), so states related by a
bisimulation have the same traces (`Bisim.same_traces`).
-/

namespace ComputationalPaths
namespace Path
namespace Computation
namespace ProcessPaths

universe u

/-! ## Actions and Processes -/

/-- An action label, possibly with a complement (co-action). -/
inductive Act (L : Type u)
  | send : L → Act L
  | recv : L → Act L
  | tau  : Act L
  deriving DecidableEq

/-- The complement of an action. -/
noncomputable def Act.comp {L : Type u} : Act L → Act L
  | .send l => .recv l
  | .recv l => .send l
  | .tau    => .tau

/-- Parallel composition of process states. -/
structure ParState (S : Type u) where
  left : S
  right : S

/-- A labeled transition system for processes. -/
structure ProcLTS (L : Type u) (S : Type u) where
  trans : S → Act L → S → Prop

/-- A process trace: a list of actions, `tau` included. -/
noncomputable def ProcTrace (L : Type u) := List (Act L)

/-! ## Process Path Constructions -/

/-- Path for parallel composition from component paths. -/
noncomputable def parPath {S : Type u} {l₁ l₂ r₁ r₂ : S}
    (pl : Path l₁ l₂) (pr : Path r₁ r₂) :
    Path (ParState.mk l₁ r₁) (ParState.mk l₂ r₂) :=
  Path.congrArg (fun l => ParState.mk l r₁) pl
    |>.trans (Path.congrArg (fun r => ParState.mk l₂ r) pr)

/-! ## Basic Process Theorems -/

/-- 1. Complement is an involution. -/
noncomputable def act_comp_comp {L : Type u} (a : Act L) :
    Path (Act.comp (Act.comp a)) a := by
  cases a <;> exact Path.refl _

/-- 2. Tau is self-complementary. -/
noncomputable def tau_self_comp {L : Type u} :
    Path (Act.comp (Act.tau (L := L))) Act.tau :=
  Path.refl _

/-- 3. Parallel composition of reflexive paths is reflexive. -/
theorem parPath_refl {S : Type u} (s₁ s₂ : S) :
    parPath (Path.refl s₁) (Path.refl s₂) =
      Path.refl (ParState.mk s₁ s₂) := by
  simp [parPath]

/-- 4. Parallel composition respects path symmetry. -/
theorem parPath_symm {S : Type u} {l₁ l₂ r₁ r₂ : S}
    (pl : Path l₁ l₂) (pr : Path r₁ r₂) :
    (parPath pl pr).toEq.symm = (parPath (pl.symm) (pr.symm)).toEq := by
  cases pl with | mk sl eql => cases pr with | mk sr eqr =>
  cases eql; cases eqr; rfl

/-- 5. Parallel composition respects path transitivity. -/
theorem parPath_trans {S : Type u} {l₁ l₂ l₃ r₁ r₂ r₃ : S}
    (pl₁ : Path l₁ l₂) (pl₂ : Path l₂ l₃)
    (pr₁ : Path r₁ r₂) (pr₂ : Path r₂ r₃) :
    ((parPath pl₁ pr₁).trans (parPath pl₂ pr₂)).toEq =
      (parPath (pl₁.trans pl₂) (pr₁.trans pr₂)).toEq := by
  cases pl₁ with | mk s1 e1 => cases pl₂ with | mk s2 e2 =>
  cases pr₁ with | mk s3 e3 => cases pr₂ with | mk s4 e4 =>
  cases e1; cases e2; cases e3; cases e4; rfl

/-- 6. A path of the left component gives a path of pairs that keeps the right one. -/
noncomputable def parPath_left {S : Type u} {l₁ l₂ r : S}
    (pl : Path l₁ l₂) :
    Path (ParState.mk l₁ r) (ParState.mk l₂ r) :=
  Path.congrArg (fun l => ParState.mk l r) pl

/-- 7. A path of the right component gives a path of pairs that keeps the left one. -/
noncomputable def parPath_right {S : Type u} {l r₁ r₂ : S}
    (pr : Path r₁ r₂) :
    Path (ParState.mk l r₁) (ParState.mk l r₂) :=
  Path.congrArg (fun r => ParState.mk l r) pr

/-- 8. Parallel path decomposes into left then right. -/
theorem parPath_decompose {S : Type u} {l₁ l₂ r₁ r₂ : S}
    (pl : Path l₁ l₂) (pr : Path r₁ r₂) :
    (parPath pl pr).toEq =
      ((parPath_left pl).trans (parPath_right pr)).toEq := by
  cases pl with | mk sl eql => cases pr with | mk sr eqr =>
  cases eql; cases eqr; rfl

/-! ## Trace Semantics -/

/-- 9. Empty trace is left identity for append. -/
noncomputable def trace_nil_left {L : Type u} (t : List (Act L)) :
    Path ([] ++ t) t :=
  Path.refl t

/-- 10. Empty trace is right identity for append. -/
noncomputable def trace_nil_right {L : Type u} (t : List (Act L)) :
    Path (t ++ []) t := by
  exact Path.mk [Step.mk _ _ (List.append_nil t)] (List.append_nil t)

/-- 11. Trace concatenation is associative. -/
noncomputable def trace_assoc {L : Type u} (t₁ t₂ t₃ : List (Act L)) :
    Path (t₁ ++ t₂ ++ t₃) (t₁ ++ (t₂ ++ t₃)) :=
  Path.mk [Step.mk _ _ (List.append_assoc t₁ t₂ t₃)] (List.append_assoc t₁ t₂ t₃)

/-! ## Bisimulation via Paths -/

/-- A strong bisimulation over an LTS: related states can do the same actions and stay
related (Milner, "Communication and Concurrency", Chapter 4).  Every action counts, `tau`
included. -/
structure Bisim {L S : Type u} (lts : ProcLTS L S) (R : S → S → Prop) where
  sim_forth : ∀ s₁ s₂ (a : Act L) s₁', R s₁ s₂ → lts.trans s₁ a s₁' →
    ∃ s₂', lts.trans s₂ a s₂' ∧ R s₁' s₂'
  sim_back  : ∀ s₁ s₂ (a : Act L) s₂', R s₁ s₂ → lts.trans s₂ a s₂' →
    ∃ s₁', lts.trans s₁ a s₁' ∧ R s₁' s₂'

/-- 12. Identity relation is always a bisimulation. -/
theorem id_bisim {L S : Type u} (lts : ProcLTS L S) :
    Bisim lts (fun s₁ s₂ => s₁ = s₂) := by
  constructor
  · intro s₁ s₂ a s₁' heq ht
    exact ⟨s₁', by rw [← heq]; exact ht, rfl⟩
  · intro s₁ s₂ a s₂' heq ht
    exact ⟨s₂', by rw [heq]; exact ht, rfl⟩

/-- The converse of a bisimulation is a bisimulation. -/
theorem Bisim.converse {L S : Type u} {lts : ProcLTS L S} {R : S → S → Prop}
    (h : Bisim lts R) : Bisim lts (fun s₁ s₂ => R s₂ s₁) :=
  ⟨fun s₁ s₂ a s₁' => h.sim_back s₂ s₁ a s₁', fun s₁ s₂ a s₂' => h.sim_forth s₂ s₁ a s₂'⟩

/-- The composite of two bisimulations is a bisimulation. -/
theorem Bisim.comp {L S : Type u} {lts : ProcLTS L S} {R Q : S → S → Prop}
    (hR : Bisim lts R) (hQ : Bisim lts Q) :
    Bisim lts (fun s₁ s₃ => ∃ s₂, R s₁ s₂ ∧ Q s₂ s₃) := by
  constructor
  · rintro s₁ s₃ a s₁' ⟨s₂, h₁₂, h₂₃⟩ ht
    obtain ⟨s₂', ht₂, h₁₂'⟩ := hR.sim_forth _ _ _ _ h₁₂ ht
    obtain ⟨s₃', ht₃, h₂₃'⟩ := hQ.sim_forth _ _ _ _ h₂₃ ht₂
    exact ⟨s₃', ht₃, s₂', h₁₂', h₂₃'⟩
  · rintro s₁ s₃ a s₃' ⟨s₂, h₁₂, h₂₃⟩ ht
    obtain ⟨s₂', ht₂, h₂₃'⟩ := hQ.sim_back _ _ _ _ h₂₃ ht
    obtain ⟨s₁', ht₁, h₁₂'⟩ := hR.sim_back _ _ _ _ h₁₂ ht₂
    exact ⟨s₁', ht₁, s₂', h₁₂', h₂₃'⟩

/-- No bisimulation relates a state that can act to one that can't. -/
theorem Bisim.not_rel_of_stuck {L S : Type u} {lts : ProcLTS L S} {R : S → S → Prop}
    (h : Bisim lts R) {s₁ s₁' s₂ : S} {a : Act L} (ht : lts.trans s₁ a s₁')
    (hs : ∀ b s, ¬ lts.trans s₂ b s) : ¬ R s₁ s₂ := by
  intro hR
  obtain ⟨s₂', ht₂, _⟩ := h.sim_forth _ _ _ _ hR ht
  exact hs _ _ ht₂

/-! ## Reachability and simulation -/

/-- `Reaches lts s w s'`: from `s` the actions of `w`, in order, lead to `s'`. -/
inductive Reaches {L S : Type u} (lts : ProcLTS L S) : S → List (Act L) → S → Prop
  | refl (s : S) : Reaches lts s [] s
  | step {s s' s'' : S} {a : Act L} {w : List (Act L)} :
      lts.trans s a s' → Reaches lts s' w s'' → Reaches lts s (a :: w) s''

/-- `s'` is reachable from `s`. -/
def Reachable {L S : Type u} (lts : ProcLTS L S) (s s' : S) : Prop :=
  ∃ w, Reaches lts s w s'

/-- Traces compose. -/
theorem Reaches.append {L S : Type u} {lts : ProcLTS L S} {s₁ s₂ s₃ : S}
    {w₁ w₂ : List (Act L)} (h₁ : Reaches lts s₁ w₁ s₂) (h₂ : Reaches lts s₂ w₂ s₃) :
    Reaches lts s₁ (w₁ ++ w₂) s₃ := by
  induction h₁ with
  | refl => exact h₂
  | step ht _ ih => exact Reaches.step ht (ih h₂)

theorem reachable_refl {L S : Type u} (lts : ProcLTS L S) (s : S) : Reachable lts s s :=
  ⟨[], Reaches.refl s⟩

theorem reachable_trans {L S : Type u} {lts : ProcLTS L S} {s₁ s₂ s₃ : S}
    (h₁ : Reachable lts s₁ s₂) (h₂ : Reachable lts s₂ s₃) : Reachable lts s₁ s₃ := by
  obtain ⟨w₁, hw₁⟩ := h₁
  obtain ⟨w₂, hw₂⟩ := h₂
  exact ⟨w₁ ++ w₂, hw₁.append hw₂⟩

/-- A simulation of `lts₁` by `lts₂`: a related state can follow every action. -/
structure Simulation {L S₁ S₂ : Type u} (lts₁ : ProcLTS L S₁) (lts₂ : ProcLTS L S₂)
    (R : S₁ → S₂ → Prop) : Prop where
  sim : ∀ s₁ s₂ (a : Act L) s₁', R s₁ s₂ → lts₁.trans s₁ a s₁' →
    ∃ s₂', lts₂.trans s₂ a s₂' ∧ R s₁' s₂'

theorem id_simulation {L S : Type u} (lts : ProcLTS L S) :
    Simulation lts lts (fun s₁ s₂ => s₁ = s₂) :=
  ⟨fun _ _ _ s₁' heq ht => ⟨s₁', heq ▸ ht, rfl⟩⟩

/-- A simulation carries traces along. -/
theorem Simulation.reaches {L S₁ S₂ : Type u} {lts₁ : ProcLTS L S₁} {lts₂ : ProcLTS L S₂}
    {R : S₁ → S₂ → Prop} (h : Simulation lts₁ lts₂ R) {s s' : S₁} {w : List (Act L)}
    (hw : Reaches lts₁ s w s') {t : S₂} (hR : R s t) :
    ∃ t', Reaches lts₂ t w t' ∧ R s' t' := by
  induction hw generalizing t with
  | refl => exact ⟨t, Reaches.refl t, hR⟩
  | step ht _ ih =>
    obtain ⟨t₁, ht₁, hR₁⟩ := h.sim _ _ _ _ hR ht
    obtain ⟨t', hw', hR'⟩ := ih hR₁
    exact ⟨t', Reaches.step ht₁ hw', hR'⟩

/-- A bisimulation is a simulation. -/
theorem Bisim.simulation {L S : Type u} {lts : ProcLTS L S} {R : S → S → Prop}
    (h : Bisim lts R) : Simulation lts lts R :=
  ⟨h.sim_forth⟩

/-- States related by a bisimulation have the same traces. -/
theorem Bisim.same_traces {L S : Type u} {lts : ProcLTS L S} {R : S → S → Prop}
    (h : Bisim lts R) {s t : S} (hR : R s t) (w : List (Act L)) :
    (∃ s', Reaches lts s w s') ↔ (∃ t', Reaches lts t w t') := by
  constructor
  · rintro ⟨s', hw⟩
    obtain ⟨t', hw', _⟩ := h.simulation.reaches hw hR
    exact ⟨t', hw'⟩
  · rintro ⟨t', hw⟩
    obtain ⟨s', hw', _⟩ := h.converse.simulation.reaches hw hR
    exact ⟨s', hw'⟩

/-! ## Products and images -/

/-- The synchronous product: both components take the same action. -/
def productLTS {L S₁ S₂ : Type u} (lts₁ : ProcLTS L S₁) (lts₂ : ProcLTS L S₂) :
    ProcLTS L (S₁ × S₂) where
  trans p a p' := lts₁.trans p.1 a p'.1 ∧ lts₂.trans p.2 a p'.2

/-- The first projection is a simulation. -/
theorem productLTS_fst_simulation {L S₁ S₂ : Type u} (lts₁ : ProcLTS L S₁)
    (lts₂ : ProcLTS L S₂) :
    Simulation (productLTS lts₁ lts₂) lts₁ (fun p s => p.1 = s) :=
  ⟨fun _ _ _ p' heq ht => ⟨p'.1, heq ▸ ht.1, rfl⟩⟩

/-- The second projection is a simulation. -/
theorem productLTS_snd_simulation {L S₁ S₂ : Type u} (lts₁ : ProcLTS L S₁)
    (lts₂ : ProcLTS L S₂) :
    Simulation (productLTS lts₁ lts₂) lts₂ (fun p s => p.2 = s) :=
  ⟨fun _ _ _ p' heq ht => ⟨p'.2, heq ▸ ht.2, rfl⟩⟩

/-- The image of a system under a map of states. -/
def mapLTS {L S₁ S₂ : Type u} (f : S₁ → S₂) (lts : ProcLTS L S₁) : ProcLTS L S₂ where
  trans t a t' := ∃ s s', f s = t ∧ f s' = t' ∧ lts.trans s a s'

/-- The map of states is a simulation into the image. -/
theorem mapLTS_simulation {L S₁ S₂ : Type u} (f : S₁ → S₂) (lts : ProcLTS L S₁) :
    Simulation lts (mapLTS f lts) (fun s t => f s = t) :=
  ⟨fun s _ _ s' heq ht => ⟨f s', ⟨s, s', heq, rfl, ht⟩, rfl⟩⟩

/-- 13. The reflexive path at a state.  For bisimulations see `id_bisim`. -/
noncomputable def bisim_refl_path {S : Type u} (s : S) :
    Path s s :=
  Path.refl s

/-- 14. The inverse of a path between states.  For bisimulations see `Bisim.converse`. -/
noncomputable def bisim_symm_path {S : Type u} {s₁ s₂ : S} (p : Path s₁ s₂) :
    Path s₂ s₁ :=
  p.symm

/-- 15. The composite of paths between states.  For bisimulations see `Bisim.comp`. -/
noncomputable def bisim_trans_path {S : Type u} {s₁ s₂ s₃ : S}
    (p : Path s₁ s₂) (q : Path s₂ s₃) : Path s₁ s₃ :=
  p.trans q

/-! ## Deleting actions and relabelling -/

/-- Delete the actions on a label from a trace.  On traces this is hiding, as in CSP.
Restriction in CCS is different: it forbids the actions, so it keeps only the traces in
which they don't occur. -/
noncomputable def restrictTrace {L : Type u} [DecidableEq L] (l : L) (t : List (Act L)) : List (Act L) :=
  t.filter (fun a => match a with
    | .send l' => l' != l
    | .recv l' => l' != l
    | .tau     => true)

/-- 16. Deleting actions from the empty trace gives the empty trace. -/
noncomputable def restrict_nil {L : Type u} [DecidableEq L] (l : L) :
    Path (restrictTrace l ([] : List (Act L))) [] :=
  Path.refl []

/-- Relabel an action. -/
noncomputable def relabelAct {L : Type u} (f : L → L) : Act L → Act L
  | .send l => .send (f l)
  | .recv l => .recv (f l)
  | .tau    => .tau

/-- Relabel every action of a trace. -/
noncomputable def relabelTrace {L : Type u} (f : L → L) (t : List (Act L)) : List (Act L) :=
  t.map (relabelAct f)

/-- 17. Relabeling preserves trace length. -/
noncomputable def relabel_length {L : Type u} (f : L → L) (t : List (Act L)) :
    Path (relabelTrace f t).length t.length := by
  unfold relabelTrace
  have h : (List.map (relabelAct f) t).length = t.length := List.length_map (relabelAct f)
  exact ⟨[Step.mk _ _ h], h⟩

/-- 18. Relabeling distributes over concatenation. -/
noncomputable def relabel_concat {L : Type u} (f : L → L) (t₁ t₂ : List (Act L)) :
    Path (relabelTrace f (t₁ ++ t₂))
         (relabelTrace f t₁ ++ relabelTrace f t₂) := by
  unfold relabelTrace
  have h : List.map (relabelAct f) (t₁ ++ t₂) =
           List.map (relabelAct f) t₁ ++ List.map (relabelAct f) t₂ := List.map_append ..
  exact ⟨[Step.mk _ _ h], h⟩

/-- 19. Relabeling empty trace gives empty. -/
noncomputable def relabel_nil {L : Type u} (f : L → L) :
    Path (relabelTrace f ([] : List (Act L))) [] :=
  Path.refl []

/-- 20. Congruence for `restrictTrace` over paths. -/
noncomputable def restrict_congruence {L : Type u} [DecidableEq L]
    (l : L) {t₁ t₂ : List (Act L)} (p : Path t₁ t₂) :
    Path (restrictTrace l t₁) (restrictTrace l t₂) :=
  Path.congrArg (restrictTrace l) p

/-- 21. Congruence for `relabelTrace` over paths. -/
noncomputable def relabel_congruence {L : Type u} (f : L → L)
    {t₁ t₂ : List (Act L)} (p : Path t₁ t₂) :
    Path (relabelTrace f t₁) (relabelTrace f t₂) :=
  Path.congrArg (relabelTrace f) p

/-- 22. Trace concat congruence on left. -/
noncomputable def traceConcat_congrLeft {L : Type u}
    {t₁ t₁' : List (Act L)} (p : Path t₁ t₁') (t₂ : List (Act L)) :
    Path (t₁ ++ t₂) (t₁' ++ t₂) :=
  Path.congrArg (fun t => t ++ t₂) p

/-- 23. Trace concat congruence on right. -/
noncomputable def traceConcat_congrRight {L : Type u}
    (t₁ : List (Act L)) {t₂ t₂' : List (Act L)} (p : Path t₂ t₂') :
    Path (t₁ ++ t₂) (t₁ ++ t₂') :=
  Path.congrArg (fun t => t₁ ++ t) p

/-- 24. Symmetry of parPath inverts both components at toEq level. -/
theorem parPath_symm_toEq {S : Type u} {l₁ l₂ r₁ r₂ : S}
    (pl : Path l₁ l₂) (pr : Path r₁ r₂) :
    (parPath pl pr).symm.toEq = (parPath (pl.symm) (pr.symm)).toEq := by
  cases pl with | mk sl eql => cases pr with | mk sr eqr =>
  cases eql; cases eqr; rfl

/-- 25. Transport along a parallel path is transport along the left component and then the
right one. -/
theorem parPath_transport {S : Type u} (D : ParState S → Type u)
    {l₁ l₂ r₁ r₂ : S}
    (pl : Path l₁ l₂) (pr : Path r₁ r₂)
    (x : D (ParState.mk l₁ r₁)) :
    Path.transport (D := D) (parPath pl pr) x =
      Path.transport (D := D) (parPath_right pr)
        (Path.transport (D := D) (parPath_left pl) x) := by
  cases pl with | mk sl eql => cases pr with | mk sr eqr =>
  cases eql; cases eqr; rfl

end ProcessPaths
end Computation
end Path
end ComputationalPaths
