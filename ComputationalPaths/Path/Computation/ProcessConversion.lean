/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core

/-!
# Conversion and transitions for a process calculus

The terms are CCS and pi-calculus processes, together with labels such as
`bisim_class` and `hm_diamond` that only mark a process.  There are two relations:

* `ProcStep` and `ProcPath` are conversion: structural laws, together with internal
  moves used in either direction.  A communication relates the process before it to the
  process after it.  Conversion is therefore coarser than bisimilarity, and the labels
  don't define bisimilarity either.
* `Proc.Trans` is the one-way transition relation of CCS.  Visible actions and the two
  choices are transitions, not conversions.

Scope extrusion and the law for restriction need that the channel doesn't occur in the
other process, and the expansion law needs two actions that can't synchronise.
`pi_input` doesn't record the bound variable, so a communication leaves it as it is.

## Main results

* `ProcStep.net_eq`: conversion keeps the number of sends minus the number of receives.
* `ProcPath.sends_iff`: processes with different numbers of sends are not convertible.
* `Proc.Trans.sync_convertible`: conversion and transitions use the same complementary
  actions.
* `Proc.Trans.rename_iff`: the transitions of a renamed process.
* `Proc.Trans.expansion_iff`: the expansion law, as an equality of transitions.
* `Proc.Trans.expansion_fails`: the law fails for a send and a receive on one channel.
-/

namespace ComputationalPaths

universe u

/-- Actions: sending, receiving and the silent action. -/
inductive PAction : Type where
  | send : Nat → PAction
  | recv : Nat → PAction
  | tau : PAction
  | coname : Nat → PAction    -- complementary action
  deriving Repr, BEq

/-- Process expressions, with formal constructors for equivalence classes, formulas and laws. -/
inductive Proc : Type where
  | nil : Proc
  | prefix : PAction → Proc → Proc
  | choice : Proc → Proc → Proc
  | par : Proc → Proc → Proc
  | restrict : Nat → Proc → Proc
  | rename : Nat → Nat → Proc → Proc    -- rename channel m to k
  -- Bisimulation / equivalence witnesses
  | bisim_class : Proc → Proc         -- bisimulation equivalence class
  | trace_class : Proc → Proc         -- trace equivalence class
  | failure_class : Proc → Proc       -- failure equivalence class
  | divergence : Proc → Proc          -- divergence set
  -- HM logic satisfaction
  | hm_diamond : PAction → Proc → Proc  -- ⟨a⟩P
  | hm_box : PAction → Proc → Proc      -- [a]P
  | hm_and : Proc → Proc → Proc
  | hm_neg : Proc → Proc
  -- Tau laws
  | tau_close : Proc → Proc            -- τ-closure
  | weak_bisim : Proc → Proc           -- weak bisim class
  -- Pi-calculus
  | pi_new : Nat → Proc → Proc         -- (νa)P
  | pi_input : Nat → Proc → Proc       -- a(x).P
  | pi_output : Nat → Nat → Proc → Proc -- ā⟨v⟩.P
  | pi_scope_ext : Nat → Proc → Proc   -- scope extrusion witness
  -- Expansion & decomposition
  | expand : Proc → Proc               -- expansion law result
  | decompose : Proc → Proc            -- unique decomposition
  | prime : Proc → Proc                -- prime component
  deriving Repr, BEq

/-- Two actions that can synchronise. -/
def PAction.Complementary : PAction → PAction → Prop
  | .send m, .recv n | .recv m, .send n | .send m, .coname n | .coname m, .send n => m = n
  | _, _ => False

/-- The channel of a visible action. -/
def PAction.channel : PAction → Option Nat
  | .send n | .recv n | .coname n => some n
  | .tau => none

/-- Rename the channel `m` of an action to `k`.  The internal action has no channel. -/
def PAction.rename (m k : Nat) : PAction → PAction
  | .send c => .send (if c = m then k else c)
  | .recv c => .recv (if c = m then k else c)
  | .coname c => .coname (if c = m then k else c)
  | .tau => .tau

/-- Does the channel `n` occur in the process? -/
def Proc.mentions (n : Nat) : Proc → Bool
  | .nil => false
  | .prefix a p | .hm_diamond a p | .hm_box a p => a.channel == some n || p.mentions n
  | .choice p q | .par p q | .hm_and p q => p.mentions n || q.mentions n
  | .restrict m p | .pi_new m p | .pi_input m p | .pi_scope_ext m p =>
    m == n || p.mentions n
  | .rename m k p => m == n || k == n || p.mentions n
  | .pi_output m v p => m == n || v == n || p.mentions n
  | .bisim_class p | .trace_class p | .failure_class p | .divergence p | .hm_neg p
  | .tau_close p | .weak_bisim p | .expand p | .decompose p | .prime p => p.mentions n

/-- Processes with one hole.  Congruence is stated for these contexts, because an
arbitrary function on processes would relate every two processes. -/
inductive ProcCtx : Type where
  | hole : ProcCtx
  | bisim_class : ProcCtx → ProcCtx
  | trace_class : ProcCtx → ProcCtx
  | failure_class : ProcCtx → ProcCtx
  | divergence : ProcCtx → ProcCtx
  | hm_neg : ProcCtx → ProcCtx
  | tau_close : ProcCtx → ProcCtx
  | weak_bisim : ProcCtx → ProcCtx
  | expand : ProcCtx → ProcCtx
  | decompose : ProcCtx → ProcCtx
  | prime : ProcCtx → ProcCtx
  | choice₁ : ProcCtx → Proc → ProcCtx
  | choice₂ : Proc → ProcCtx → ProcCtx
  | par₁ : ProcCtx → Proc → ProcCtx
  | par₂ : Proc → ProcCtx → ProcCtx
  | hm_and₁ : ProcCtx → Proc → ProcCtx
  | hm_and₂ : Proc → ProcCtx → ProcCtx
  | prefix : PAction → ProcCtx → ProcCtx
  | hm_diamond : PAction → ProcCtx → ProcCtx
  | hm_box : PAction → ProcCtx → ProcCtx
  | restrict : Nat → ProcCtx → ProcCtx
  | rename : Nat → Nat → ProcCtx → ProcCtx
  | pi_new : Nat → ProcCtx → ProcCtx
  | pi_input : Nat → ProcCtx → ProcCtx
  | pi_scope_ext : Nat → ProcCtx → ProcCtx
  | pi_output : Nat → Nat → ProcCtx → ProcCtx

/-- Put a process into the hole. -/
def ProcCtx.fill : ProcCtx → Proc → Proc
  | .hole, x => x
  | .bisim_class C, x => .bisim_class (C.fill x)
  | .trace_class C, x => .trace_class (C.fill x)
  | .failure_class C, x => .failure_class (C.fill x)
  | .divergence C, x => .divergence (C.fill x)
  | .hm_neg C, x => .hm_neg (C.fill x)
  | .tau_close C, x => .tau_close (C.fill x)
  | .weak_bisim C, x => .weak_bisim (C.fill x)
  | .expand C, x => .expand (C.fill x)
  | .decompose C, x => .decompose (C.fill x)
  | .prime C, x => .prime (C.fill x)
  | .choice₁ C q, x => .choice (C.fill x) q
  | .choice₂ p C, x => .choice p (C.fill x)
  | .par₁ C q, x => .par (C.fill x) q
  | .par₂ p C, x => .par p (C.fill x)
  | .hm_and₁ C q, x => .hm_and (C.fill x) q
  | .hm_and₂ p C, x => .hm_and p (C.fill x)
  | .prefix a C, x => .prefix a (C.fill x)
  | .hm_diamond a C, x => .hm_diamond a (C.fill x)
  | .hm_box a C, x => .hm_box a (C.fill x)
  | .restrict a C, x => .restrict a (C.fill x)
  | .rename m k C, x => .rename m k (C.fill x)
  | .pi_new a C, x => .pi_new a (C.fill x)
  | .pi_input a C, x => .pi_input a (C.fill x)
  | .pi_scope_ext a C, x => .pi_scope_ext a (C.fill x)
  | .pi_output m v C, x => .pi_output m v (C.fill x)

/-- Conversion steps. -/
inductive ProcStep : Proc → Proc → Type where
  -- Core
  | refl : (a : Proc) → ProcStep a a
  | symm : ProcStep a b → ProcStep b a
  | trans : ProcStep a b → ProcStep b c → ProcStep a c
  | congrArg : (C : ProcCtx) → ProcStep a b → ProcStep (C.fill a) (C.fill b)
  -- Laws of parallel composition
  | par_left : ProcStep (Proc.par p q) (Proc.par p q)  -- context
  | par_comm : ProcStep (Proc.par p q) (Proc.par q p)
  | par_assoc : ProcStep (Proc.par (Proc.par p q) r) (Proc.par p (Proc.par q r))
  | par_nil : ProcStep (Proc.par p Proc.nil) p
  -- Communication (synchronization)
  | sync : ProcStep (Proc.par (Proc.prefix (PAction.send n) p)
                               (Proc.prefix (PAction.recv n) q))
                     (Proc.prefix PAction.tau (Proc.par p q))
  | sync_coname : ProcStep (Proc.par (Proc.prefix (PAction.send n) p)
                                      (Proc.prefix (PAction.coname n) q))
                            (Proc.prefix PAction.tau (Proc.par p q))
  -- Restriction
  | restrict_nil : ProcStep (Proc.restrict n Proc.nil) Proc.nil
  | restrict_par : Path (Proc.mentions n q) false →
      ProcStep (Proc.restrict n (Proc.par p q))
                             (Proc.par (Proc.restrict n p) (Proc.restrict n q))
  -- Bisimulation
  | bisim_refl : ProcStep p (Proc.bisim_class p)
  | bisim_idem : ProcStep (Proc.bisim_class (Proc.bisim_class p)) (Proc.bisim_class p)
  | bisim_choice_comm : ProcStep (Proc.bisim_class (Proc.choice p q))
                                  (Proc.bisim_class (Proc.choice q p))
  | bisim_par_comm : ProcStep (Proc.bisim_class (Proc.par p q))
                                (Proc.bisim_class (Proc.par q p))
  -- Trace equivalence
  | trace_refl : ProcStep p (Proc.trace_class p)
  | trace_from_bisim : ProcStep (Proc.bisim_class p) (Proc.trace_class p)
  | trace_idem : ProcStep (Proc.trace_class (Proc.trace_class p)) (Proc.trace_class p)
  -- Failure equivalence
  | failure_refl : ProcStep p (Proc.failure_class p)
  | failure_from_trace : ProcStep (Proc.trace_class p) (Proc.failure_class p)
  | failure_refines_bisim : ProcStep (Proc.bisim_class p) (Proc.failure_class p)
  -- Divergence
  | diverge_tau : ProcStep (Proc.prefix PAction.tau (Proc.divergence p)) (Proc.divergence p)
  | diverge_nil : ProcStep (Proc.divergence Proc.nil) Proc.nil
  -- Hennessy-Milner logic
  | hm_diamond_sat : ProcStep (Proc.hm_diamond act (Proc.prefix act p)) p
  | hm_box_sat : ProcStep (Proc.hm_box act (Proc.prefix act p)) p
  | hm_neg_neg : ProcStep (Proc.hm_neg (Proc.hm_neg p)) p
  | hm_characterizes_bisim : ProcStep (Proc.hm_diamond act (Proc.bisim_class p))
                                       (Proc.bisim_class (Proc.hm_diamond act p))
  -- Tau laws
  | tau1 : ProcStep (Proc.prefix PAction.tau p) p
  | tau2 : ProcStep (Proc.choice (Proc.prefix PAction.tau p) p) (Proc.prefix PAction.tau p)
  | tau3 : ProcStep (Proc.choice (Proc.prefix PAction.tau (Proc.choice p q)) q)
                     (Proc.prefix PAction.tau (Proc.choice p q))
  | tau_close_step : ProcStep (Proc.tau_close p) p
  | tau_close_idem : ProcStep (Proc.tau_close (Proc.tau_close p)) (Proc.tau_close p)
  -- Weak bisimulation
  | weak_from_strong : ProcStep (Proc.bisim_class p) (Proc.weak_bisim p)
  | weak_tau_absorb : ProcStep (Proc.weak_bisim (Proc.prefix PAction.tau p))
                                (Proc.weak_bisim p)
  | weak_idem : ProcStep (Proc.weak_bisim (Proc.weak_bisim p)) (Proc.weak_bisim p)
  -- Expansion law
  | expand_par : ProcStep (Proc.par p q) (Proc.expand (Proc.par p q))
  | expand_choice : ¬ PAction.Complementary a b →
      ProcStep (Proc.expand (Proc.par (Proc.prefix a p) (Proc.prefix b q)))
                              (Proc.choice
                                (Proc.prefix a (Proc.par p (Proc.prefix b q)))
                                (Proc.prefix b (Proc.par (Proc.prefix a p) q)))
  -- Unique decomposition
  | decompose_step : ProcStep p (Proc.decompose p)
  | decompose_par : ProcStep (Proc.decompose (Proc.par p q))
                              (Proc.par (Proc.decompose p) (Proc.decompose q))
  | decompose_prime : ProcStep (Proc.decompose (Proc.prime p)) (Proc.prime p)
  | prime_irreducible : ProcStep (Proc.par (Proc.prime p) Proc.nil) (Proc.prime p)
  -- Pi-calculus
  | pi_comm : ProcStep (Proc.par (Proc.pi_output ch v p) (Proc.pi_input ch q))
                         (Proc.prefix PAction.tau (Proc.par p q))
  | pi_scope_extrude : Path (Proc.mentions n q) false →
      ProcStep (Proc.par (Proc.pi_new n p) q)
                                  (Proc.pi_new n (Proc.par p q))
  | pi_scope_swap : ProcStep (Proc.pi_new n (Proc.pi_new m p))
                               (Proc.pi_new m (Proc.pi_new n p))
  | pi_scope_nil : ProcStep (Proc.pi_new n Proc.nil) Proc.nil

/-- Lists of steps between processes. -/
inductive ProcPath : Proc → Proc → Type where
  | nil : (a : Proc) → ProcPath a a
  | cons : ProcStep a b → ProcPath b c → ProcPath a c

namespace ProcPath

/-- Composition of process paths. -/
noncomputable def trans : ProcPath a b → ProcPath b c → ProcPath a c
  | nil _, q => q
  | cons s p, q => cons s (trans p q)

/-- The inverse of a process path. -/
noncomputable def symm : ProcPath a b → ProcPath b a
  | nil _ => nil _
  | cons s p => trans (symm p) (cons (ProcStep.symm s) (nil _))

/-- A process path inside a context. -/
noncomputable def congrArg (C : ProcCtx) : ProcPath a b → ProcPath (C.fill a) (C.fill b)
  | nil _ => nil _
  | cons s p => cons (ProcStep.congrArg C s) (congrArg C p)

/-- A step as a path of length one. -/
noncomputable def single (s : ProcStep a b) : ProcPath a b := cons s (nil _)

end ProcPath

/-! ## Sends minus receives -/

/-- One for a send, minus one for a receive. -/
def PAction.net : PAction → Int
  | .send _ => 1
  | .recv _ | .coname _ => -1
  | .tau => 0

/-- Two actions that can synchronise cancel. -/
theorem PAction.net_complementary {a b : PAction} (h : a.Complementary b) :
    a.net + b.net = 0 := by
  cases a <;> cases b <;> simp_all [PAction.Complementary, PAction.net]

/-- The number of sends minus the number of receives, with the larger value for a
choice.  A satisfied modality removes its action. -/
def Proc.net : Proc → Int
  | .nil => 0
  | .prefix a p => a.net + p.net
  | .choice p q | .hm_and p q => max p.net q.net
  | .par p q => p.net + q.net
  | .hm_diamond a p | .hm_box a p => p.net - a.net
  | .pi_output _ _ p => 1 + p.net
  | .pi_input _ p => p.net - 1
  | .restrict _ p | .rename _ _ p | .pi_new _ p | .pi_scope_ext _ p
  | .bisim_class p | .trace_class p | .failure_class p | .divergence p | .hm_neg p
  | .tau_close p | .weak_bisim p | .expand p | .decompose p | .prime p => p.net

/-- Equal values stay equal inside a context. -/
theorem ProcCtx.net_fill (C : ProcCtx) {p q : Proc} (h : p.net = q.net) :
    (C.fill p).net = (C.fill q).net := by
  induction C with
  | hole => exact h
  | _ => simp_all [ProcCtx.fill, Proc.net]

/-- Conversion keeps the number of sends minus the number of receives. -/
theorem ProcStep.net_eq {p q : Proc} (s : ProcStep p q) : p.net = q.net := by
  induction s with
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congrArg C _ ih => exact C.net_fill ih
  | _ => simp only [Proc.net, PAction.net] <;> omega

/-- `n` sends on channel zero, one after the other. -/
def Proc.sends : Nat → Proc
  | 0 => .nil
  | n + 1 => .prefix (.send 0) (sends n)

/-- Each send counts once. -/
theorem Proc.net_sends (n : Nat) : (Proc.sends n).net = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Proc.sends, Proc.net, PAction.net, ih]; omega

namespace ProcPath

/-- Convertible processes have the same number of sends minus receives. -/
theorem net_eq {p q : Proc} (c : ProcPath p q) : p.net = q.net := by
  induction c with
  | nil _ => rfl
  | cons s _ ih => exact s.net_eq.trans ih

/-- The computational path between the values of two convertible processes. -/
noncomputable def netPath {p q : Proc} (c : ProcPath p q) : Path p.net q.net :=
  Path.stepChain c.net_eq

/-- Processes with different numbers of sends are not convertible. -/
theorem sends_iff (m n : Nat) :
    Nonempty (ProcPath (Proc.sends m) (Proc.sends n)) ↔ m = n := by
  constructor
  · rintro ⟨c⟩
    have h := c.net_eq
    rw [Proc.net_sends, Proc.net_sends] at h
    omega
  · rintro rfl
    exact ⟨.nil _⟩

end ProcPath

/-! ## Transitions -/

/-- The labelled transitions of CCS. -/
inductive Proc.Trans : Proc → PAction → Proc → Prop where
  | prefix (a : PAction) (p : Proc) : Trans (.prefix a p) a p
  | choice_left (q : Proc) : Trans p a p' → Trans (.choice p q) a p'
  | choice_right (p : Proc) : Trans q a q' → Trans (.choice p q) a q'
  | par_left (q : Proc) : Trans p a p' → Trans (.par p q) a (.par p' q)
  | par_right (p : Proc) : Trans q a q' → Trans (.par p q) a (.par p q')
  | sync : Trans p a p' → Trans q b q' → a.Complementary b →
      Trans (.par p q) .tau (.par p' q')
  | restrict (n : Nat) : Trans p a p' → a.channel ≠ some n →
      Trans (.restrict n p) a (.restrict n p')
  | rename (m k : Nat) : Trans p a p' → Trans (.rename m k p) (a.rename m k) (.rename m k p')

namespace Proc.Trans

/-- The empty process has no transition. -/
theorem not_nil (a : PAction) (p : Proc) : ¬ Trans .nil a p := nofun

/-- A prefix has exactly one transition. -/
theorem prefix_iff {a b : PAction} {p q : Proc} :
    Trans (.prefix a p) b q ↔ b = a ∧ q = p := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .prefix _ _

/-- A choice has the transitions of both sides. -/
theorem choice_iff {p q r : Proc} {a : PAction} :
    Trans (.choice p q) a r ↔ Trans p a r ∨ Trans q a r := by
  constructor
  · intro h
    cases h with
    | choice_left _ h => exact .inl h
    | choice_right _ h => exact .inr h
  · rintro (h | h)
    · exact .choice_left _ h
    · exact .choice_right _ h

/-- A restricted channel can't be used. -/
theorem restrict_send (n : Nat) (p : Proc) (a : PAction) (q : Proc) :
    ¬ Trans (.restrict n (.prefix (.send n) p)) a q := by
  intro h
  cases h with
  | restrict _ h hn =>
    obtain ⟨rfl, _⟩ := prefix_iff.mp h
    exact hn rfl

/-- A renamed process has exactly the renamed transitions of the process. -/
theorem rename_iff {m k : Nat} {p q : Proc} {b : PAction} :
    Trans (.rename m k p) b q ↔
      ∃ a p', Trans p a p' ∧ b = a.rename m k ∧ q = .rename m k p' := by
  constructor
  · intro h
    cases h with
    | rename _ _ h => exact ⟨_, _, h, rfl, rfl⟩
  · rintro ⟨a, p', h, rfl, rfl⟩
    exact .rename m k h

/-- After `m` is renamed to another channel `k`, a send on `m` is a send on `k` only. -/
theorem rename_send {m k : Nat} (hk : k ≠ m) (p q : Proc) :
    Trans (.rename m k (.prefix (.send m) p)) (.send k) (.rename m k p) ∧
      ¬ Trans (.rename m k (.prefix (.send m) p)) (.send m) q := by
  constructor
  · have h := Trans.rename m k (Trans.prefix (.send m) p)
    simpa only [PAction.rename, if_true] using h
  · intro h
    obtain ⟨a, p', h, hb, -⟩ := rename_iff.mp h
    obtain ⟨rfl, -⟩ := prefix_iff.mp h
    simp only [PAction.rename, if_true, PAction.send.injEq] at hb
    exact hk hb.symm

/-- Two prefixes that can synchronise are convertible to the result of doing so. -/
theorem sync_convertible {a b : PAction} (h : a.Complementary b) (p q : Proc) :
    Nonempty (ProcPath (.par (.prefix a p) (.prefix b q)) (.prefix .tau (.par p q))) := by
  have flip : ∀ {a b : PAction} {p q : Proc},
      ProcStep (.par (.prefix b q) (.prefix a p)) (.prefix .tau (.par q p)) →
      Nonempty (ProcPath (.par (.prefix a p) (.prefix b q)) (.prefix .tau (.par p q))) :=
    fun s => ⟨.cons .par_comm (.cons s
      (.single (.congrArg (.prefix .tau .hole) .par_comm)))⟩
  cases a <;> cases b <;> simp only [PAction.Complementary] at h <;> subst h
  · exact ⟨.single .sync⟩
  · exact ⟨.single .sync_coname⟩
  · exact flip .sync
  · exact flip .sync_coname

/-- The expansion law: when `a` and `b` can't synchronise, two parallel prefixes have
the same transitions as the choice between the two orders. -/
theorem expansion_iff {a b : PAction} (hab : ¬ a.Complementary b) (p q r : Proc)
    (c : PAction) :
    Trans (.par (.prefix a p) (.prefix b q)) c r ↔
      Trans (.choice (.prefix a (.par p (.prefix b q)))
        (.prefix b (.par (.prefix a p) q))) c r := by
  rw [choice_iff, prefix_iff, prefix_iff]
  constructor
  · intro h
    cases h with
    | par_left _ h =>
      obtain ⟨rfl, rfl⟩ := prefix_iff.mp h
      exact .inl ⟨rfl, rfl⟩
    | par_right _ h =>
      obtain ⟨rfl, rfl⟩ := prefix_iff.mp h
      exact .inr ⟨rfl, rfl⟩
    | sync h₁ h₂ h =>
      obtain ⟨rfl, rfl⟩ := prefix_iff.mp h₁
      obtain ⟨rfl, rfl⟩ := prefix_iff.mp h₂
      exact absurd h hab
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .par_left _ (.prefix _ _)
    · exact .par_right _ (.prefix _ _)

/-- For a send and a receive on one channel the law fails: the parallel process can
synchronise, and the choice can't. -/
theorem expansion_fails (n : Nat) (p q : Proc) :
    Trans (.par (.prefix (.send n) p) (.prefix (.recv n) q)) .tau (.par p q) ∧
      ¬ Trans (.choice (.prefix (.send n) (.par p (.prefix (.recv n) q)))
        (.prefix (.recv n) (.par (.prefix (.send n) p) q))) .tau (.par p q) := by
  refine ⟨.sync (.prefix _ _) (.prefix _ _) rfl, ?_⟩
  rw [choice_iff, prefix_iff, prefix_iff]
  rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h

end Proc.Trans

/-! ## Conversions -/

/-- Choice is commutative up to bisimulation. -/
noncomputable def choice_comm_bisim (p q : Proc) :
    ProcPath (Proc.bisim_class (Proc.choice p q))
             (Proc.bisim_class (Proc.choice q p)) :=
  ProcPath.single ProcStep.bisim_choice_comm

/-- Parallel is commutative up to bisimulation. -/
noncomputable def par_comm_bisim (p q : Proc) :
    ProcPath (Proc.bisim_class (Proc.par p q))
             (Proc.bisim_class (Proc.par q p)) :=
  ProcPath.single ProcStep.bisim_par_comm

/-- Parallel is associative. -/
noncomputable def par_assoc (p q r : Proc) :
    ProcPath (Proc.par (Proc.par p q) r) (Proc.par p (Proc.par q r)) :=
  ProcPath.single ProcStep.par_assoc

/-- Nil is unit for parallel. -/
noncomputable def par_nil_unit (p : Proc) :
    ProcPath (Proc.par p Proc.nil) p :=
  ProcPath.single ProcStep.par_nil

/-- Bisimulation refines to trace equivalence. -/
noncomputable def bisim_refines_trace (p : Proc) :
    ProcPath (Proc.bisim_class p) (Proc.trace_class p) :=
  ProcPath.single ProcStep.trace_from_bisim

/-- Bisimulation refines to failure equivalence. -/
noncomputable def bisim_refines_failure (p : Proc) :
    ProcPath (Proc.bisim_class p) (Proc.failure_class p) :=
  ProcPath.single ProcStep.failure_refines_bisim

/-- Trace equivalence refines to failure. -/
noncomputable def trace_refines_failure (p : Proc) :
    ProcPath (Proc.trace_class p) (Proc.failure_class p) :=
  ProcPath.single ProcStep.failure_from_trace

/-- Bisimulation hierarchy: bisim → trace → failure. -/
noncomputable def equivalence_hierarchy (p : Proc) :
    ProcPath (Proc.bisim_class p) (Proc.failure_class p) :=
  ProcPath.trans (bisim_refines_trace p) (trace_refines_failure p)

/-- Bisimulation is idempotent. -/
noncomputable def bisim_idem (p : Proc) :
    ProcPath (Proc.bisim_class (Proc.bisim_class p)) (Proc.bisim_class p) :=
  ProcPath.single ProcStep.bisim_idem

/-- Trace equivalence is idempotent. -/
noncomputable def trace_idem (p : Proc) :
    ProcPath (Proc.trace_class (Proc.trace_class p)) (Proc.trace_class p) :=
  ProcPath.single ProcStep.trace_idem

/-- CCS synchronization. -/
noncomputable def ccs_sync (n : Nat) (p q : Proc) :
    ProcPath (Proc.par (Proc.prefix (PAction.send n) p)
                        (Proc.prefix (PAction.recv n) q))
             (Proc.prefix PAction.tau (Proc.par p q)) :=
  ProcPath.single ProcStep.sync

/-- Synchronization then tau reduction. -/
noncomputable def sync_then_tau (n : Nat) (p q : Proc) :
    ProcPath (Proc.par (Proc.prefix (PAction.send n) p)
                        (Proc.prefix (PAction.recv n) q))
             (Proc.par p q) :=
  ProcPath.cons ProcStep.sync (ProcPath.single ProcStep.tau1)

/-- Tau law 1: τ.P = P. -/
noncomputable def tau_law_1 (p : Proc) :
    ProcPath (Proc.prefix PAction.tau p) p :=
  ProcPath.single ProcStep.tau1

/-- Tau law 2. -/
noncomputable def tau_law_2 (p : Proc) :
    ProcPath (Proc.choice (Proc.prefix PAction.tau p) p)
             (Proc.prefix PAction.tau p) :=
  ProcPath.single ProcStep.tau2

/-- Tau law 3. -/
noncomputable def tau_law_3 (p q : Proc) :
    ProcPath (Proc.choice (Proc.prefix PAction.tau (Proc.choice p q)) q)
             (Proc.prefix PAction.tau (Proc.choice p q)) :=
  ProcPath.single ProcStep.tau3

/-- Tau closure is idempotent. -/
noncomputable def tau_closure_idem (p : Proc) :
    ProcPath (Proc.tau_close (Proc.tau_close p)) (Proc.tau_close p) :=
  ProcPath.single ProcStep.tau_close_idem

/-- Weak bisimulation absorbs tau. -/
noncomputable def weak_tau_absorb (p : Proc) :
    ProcPath (Proc.weak_bisim (Proc.prefix PAction.tau p)) (Proc.weak_bisim p) :=
  ProcPath.single ProcStep.weak_tau_absorb

/-- Strong bisim implies weak bisim. -/
noncomputable def strong_implies_weak (p : Proc) :
    ProcPath (Proc.bisim_class p) (Proc.weak_bisim p) :=
  ProcPath.single ProcStep.weak_from_strong

/-- Weak bisimulation is idempotent. -/
noncomputable def weak_bisim_idem (p : Proc) :
    ProcPath (Proc.weak_bisim (Proc.weak_bisim p)) (Proc.weak_bisim p) :=
  ProcPath.single ProcStep.weak_idem

/-- HM logic diamond satisfaction. -/
noncomputable def hm_diamond_sat (act : PAction) (p : Proc) :
    ProcPath (Proc.hm_diamond act (Proc.prefix act p)) p :=
  ProcPath.single ProcStep.hm_diamond_sat

/-- HM logic box satisfaction. -/
noncomputable def hm_box_sat (act : PAction) (p : Proc) :
    ProcPath (Proc.hm_box act (Proc.prefix act p)) p :=
  ProcPath.single ProcStep.hm_box_sat

/-- HM double negation. -/
noncomputable def hm_double_neg (p : Proc) :
    ProcPath (Proc.hm_neg (Proc.hm_neg p)) p :=
  ProcPath.single ProcStep.hm_neg_neg

/-- The diamond commutes with the label `bisim_class`. -/
noncomputable def hm_bisim_char (act : PAction) (p : Proc) :
    ProcPath (Proc.hm_diamond act (Proc.bisim_class p))
             (Proc.bisim_class (Proc.hm_diamond act p)) :=
  ProcPath.single ProcStep.hm_characterizes_bisim

/-- Expansion law. -/
noncomputable def expansion_law (a b : PAction) (p q : Proc)
    (h : ¬ a.Complementary b) :
    ProcPath (Proc.expand (Proc.par (Proc.prefix a p) (Proc.prefix b q)))
             (Proc.choice
               (Proc.prefix a (Proc.par p (Proc.prefix b q)))
               (Proc.prefix b (Proc.par (Proc.prefix a p) q))) :=
  ProcPath.single (ProcStep.expand_choice h)

/-- The label `decompose` distributes over parallel composition. -/
noncomputable def unique_decomp (p q : Proc) :
    ProcPath (Proc.decompose (Proc.par p q))
             (Proc.par (Proc.decompose p) (Proc.decompose q)) :=
  ProcPath.single ProcStep.decompose_par

/-- Prime components are irreducible. -/
noncomputable def prime_irreducible (p : Proc) :
    ProcPath (Proc.par (Proc.prime p) Proc.nil) (Proc.prime p) :=
  ProcPath.single ProcStep.prime_irreducible

/-- Decomposition preserves primes. -/
noncomputable def decompose_preserves_prime (p : Proc) :
    ProcPath (Proc.decompose (Proc.prime p)) (Proc.prime p) :=
  ProcPath.single ProcStep.decompose_prime

/-- Pi-calculus communication. -/
noncomputable def pi_comm (ch v : Nat) (p q : Proc) :
    ProcPath (Proc.par (Proc.pi_output ch v p) (Proc.pi_input ch q))
             (Proc.prefix PAction.tau (Proc.par p q)) :=
  ProcPath.single ProcStep.pi_comm

/-- Scope extrusion. -/
noncomputable def scope_extrusion (n : Nat) (p q : Proc)
    (h : Path (q.mentions n) false) :
    ProcPath (Proc.par (Proc.pi_new n p) q)
             (Proc.pi_new n (Proc.par p q)) :=
  ProcPath.single (ProcStep.pi_scope_extrude h)

/-- Scope swapping. -/
noncomputable def scope_swap (n m : Nat) (p : Proc) :
    ProcPath (Proc.pi_new n (Proc.pi_new m p))
             (Proc.pi_new m (Proc.pi_new n p)) :=
  ProcPath.single ProcStep.pi_scope_swap

/-- Scope garbage collection. -/
noncomputable def scope_gc (n : Nat) :
    ProcPath (Proc.pi_new n Proc.nil) Proc.nil :=
  ProcPath.single ProcStep.pi_scope_nil

/-- Restriction distributes over parallel. -/
noncomputable def restrict_par_distrib (n : Nat) (p q : Proc)
    (h : Path (q.mentions n) false) :
    ProcPath (Proc.restrict n (Proc.par p q))
             (Proc.par (Proc.restrict n p) (Proc.restrict n q)) :=
  ProcPath.single (ProcStep.restrict_par h)

/-- Pi-calculus communication then tau elimination. -/
noncomputable def pi_comm_then_tau (ch v : Nat) (p q : Proc) :
    ProcPath (Proc.par (Proc.pi_output ch v p) (Proc.pi_input ch q))
             (Proc.par p q) :=
  ProcPath.cons ProcStep.pi_comm (ProcPath.single ProcStep.tau1)

/-- Full bisimulation chain: par comm + bisim + trace. -/
noncomputable def full_bisim_chain (p q : Proc) :
    ProcPath (Proc.par p q) (Proc.trace_class (Proc.par q p)) :=
  ProcPath.cons ProcStep.par_comm
    (ProcPath.cons ProcStep.bisim_refl
      (ProcPath.single ProcStep.trace_from_bisim))

/-- The empty conversion in a parallel context. -/
noncomputable def bisim_par_congruence (p r : Proc) :
    ProcPath (Proc.par (Proc.bisim_class p) r)
             (Proc.par (Proc.bisim_class p) r) :=
  ProcPath.nil _

/-- Divergence of nil is nil. -/
noncomputable def diverge_nil :
    ProcPath (Proc.divergence Proc.nil) Proc.nil :=
  ProcPath.single ProcStep.diverge_nil

/-- HM logic and-elimination with double neg. -/
noncomputable def hm_and_elim_double_neg (p q : Proc) :
    ProcPath (Proc.hm_neg (Proc.hm_neg (Proc.hm_and p q))) (Proc.hm_and p q) :=
  ProcPath.single ProcStep.hm_neg_neg

/-- Weak bisim from strong through tau. -/
noncomputable def weak_from_strong_tau (p : Proc) :
    ProcPath (Proc.bisim_class (Proc.prefix PAction.tau p))
             (Proc.weak_bisim p) :=
  ProcPath.trans (strong_implies_weak _) (weak_tau_absorb p)

/-- Scope extrusion then communication. -/
noncomputable def scope_ext_then_comm (n ch v : Nat) (p q : Proc)
    (h : Path ((Proc.pi_input ch q).mentions n) false) :
    ProcPath (Proc.par (Proc.pi_new n (Proc.pi_output ch v p)) (Proc.pi_input ch q))
             (Proc.pi_new n (Proc.par (Proc.pi_output ch v p) (Proc.pi_input ch q))) :=
  scope_extrusion n _ _ h

/-- Full equivalence tower for a process. -/
noncomputable def equivalence_tower (p : Proc) :
    ProcPath p (Proc.failure_class p) :=
  ProcPath.cons ProcStep.bisim_refl
    (ProcPath.cons ProcStep.trace_from_bisim
      (ProcPath.single ProcStep.failure_from_trace))

/-- Expansion law applied to parallel. -/
noncomputable def expand_applied (a b : PAction) (p q : Proc)
    (h : ¬ a.Complementary b) :
    ProcPath (Proc.par (Proc.prefix a p) (Proc.prefix b q))
             (Proc.choice
               (Proc.prefix a (Proc.par p (Proc.prefix b q)))
               (Proc.prefix b (Proc.par (Proc.prefix a p) q))) :=
  ProcPath.cons ProcStep.expand_par (ProcPath.single (ProcStep.expand_choice h))

/-- Decomposition round-trip for prime. -/
noncomputable def decompose_prime_round (p : Proc) :
    ProcPath (Proc.prime p) (Proc.prime p) :=
  ProcPath.trans (ProcPath.symm (decompose_preserves_prime p))
    (decompose_preserves_prime p)

end ComputationalPaths
