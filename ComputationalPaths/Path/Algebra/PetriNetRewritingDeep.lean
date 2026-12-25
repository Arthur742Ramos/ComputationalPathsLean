/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Tactic.Ring

/-!
# Petri nets as rewriting systems.  A marking assigns a number of tokens to

each place, a transition consumes and produces tokens, and reachability is
the existence of a firing sequence.  The module treats reachability,
coverability, liveness, deadlock freedom, concurrent transitions, place
invariants and subnets.

Main results: `fire_mono` (firing is monotone), `concurrent_diamond_fire`
(concurrent transitions commute), `IsPlaceInvariant.reachable` (the weighted
token sum of a place invariant is the same at all reachable markings), with
the example `Move.not_reachable_two`.
-/

namespace ComputationalPaths.Path.Algebra.PetriNets

universe u

variable {P : Type u}

-- ============================================================
-- §1  Markings and Transitions
-- ============================================================

/-- A marking: the number of tokens in each place. -/
def Marking (P : Type u) := P → Nat

def Marking.zero : Marking P := fun _ => 0
def Marking.add (m₁ m₂ : Marking P) : Marking P := fun p => m₁ p + m₂ p
def Marking.le (m₁ m₂ : Marking P) : Prop := ∀ p : P, m₁ p ≤ m₂ p
def Marking.sub (m₁ m₂ : Marking P) : Marking P := fun p => m₁ p - m₂ p

instance : LE (Marking P) := ⟨Marking.le⟩

/-- A transition consumes the tokens in `pre` and produces those in `post`. -/
structure Transition (P : Type u) where
  name : Nat
  pre  : Marking P
  post : Marking P

abbrev PetriNet (P : Type u) := List (Transition P)

-- ============================================================
-- §2  Enabledness and Firing
-- ============================================================

def Transition.enabled (t : Transition P) (m : Marking P) : Prop :=
  t.pre ≤ m

/-- The marking after firing `t` at `m`; meaningful when `t` is enabled. -/
def Transition.fire (t : Transition P) (m : Marking P) : Marking P :=
  Marking.add (Marking.sub m t.pre) t.post

inductive Fire (N : PetriNet P) : Marking P → Marking P → Prop where
  | fire (t : Transition P) (m : Marking P)
      (hmem : t ∈ N)
      (hen : t.enabled m) :
      Fire N m (t.fire m)

-- ============================================================
-- §3  Firing Sequences as Paths
-- ============================================================

inductive FPath (N : PetriNet P) : Marking P → Marking P → Prop where
  | refl (m : Marking P) : FPath N m m
  | step {a b c : Marking P} : Fire N a b → FPath N b c → FPath N a c

/-- Transitivity of firing paths. -/
theorem FPath.trans {N : PetriNet P} {a b c : Marking P}
    (p : FPath N a b) (q : FPath N b c) : FPath N a c := by
  induction p with
  | refl _ => exact q
  | step f _ ih => exact FPath.step f (ih q)

/-- Single fire as a path. -/
theorem FPath.single {N : PetriNet P} {a b : Marking P}
    (f : Fire N a b) : FPath N a b :=
  FPath.step f (FPath.refl _)

/-- Append a fire step. -/
theorem FPath.append {N : PetriNet P} {a b c : Marking P}
    (p : FPath N a b) (f : Fire N b c) : FPath N a c :=
  FPath.trans p (FPath.single f)

-- ============================================================
-- §4  Reachability
-- ============================================================

def Reachable (N : PetriNet P) (m m' : Marking P) : Prop := FPath N m m'

/-- Reachability is reflexive. -/
theorem Reachable.refl (N : PetriNet P) (m : Marking P) : Reachable N m m :=
  FPath.refl m

/-- Reachability is transitive. -/
theorem Reachable.trans {N : PetriNet P} {a b c : Marking P}
    (h1 : Reachable N a b) (h2 : Reachable N b c) : Reachable N a c :=
  FPath.trans h1 h2

/-- A single fire implies reachability. -/
theorem Reachable.of_fire {N : PetriNet P} {a b : Marking P}
    (f : Fire N a b) : Reachable N a b :=
  FPath.single f

-- ============================================================
-- §5  Path Length (Step Counting)
-- ============================================================

inductive BoundedFPath (N : PetriNet P) : Marking P → Marking P → Nat → Prop where
  | refl (m : Marking P) : BoundedFPath N m m 0
  | step {a b c : Marking P} {n : Nat} :
      Fire N a b → BoundedFPath N b c n → BoundedFPath N a c (n + 1)

/-- A 0‑bounded path implies equality. -/
theorem BoundedFPath.zero_eq {N : PetriNet P} {a b : Marking P}
    (h : BoundedFPath N a b 0) : a = b := by
  cases h with
  | refl _ => rfl

/-- Bounded path to unbounded path. -/
theorem BoundedFPath.toFPath {N : PetriNet P} {a b : Marking P} {n : Nat}
    (h : BoundedFPath N a b n) : FPath N a b := by
  induction h with
  | refl _ => exact FPath.refl _
  | step f _ ih => exact FPath.step f ih

-- ============================================================
-- §6  Coverability
-- ============================================================

def Covers (m m' : Marking P) : Prop := m ≤ m'

def Coverable (N : PetriNet P) (m₀ target : Marking P) : Prop :=
  ∃ m', Reachable N m₀ m' ∧ Covers target m'

/-- Reachability implies coverability. -/
theorem Reachable.toCoverable {N : PetriNet P} {m₀ target : Marking P}
    (h : Reachable N m₀ target) : Coverable N m₀ target :=
  ⟨target, h, fun _ => Nat.le_refl _⟩

/-- Covers is reflexive. -/
theorem Covers.refl (m : Marking P) : Covers m m :=
  fun _ => Nat.le_refl _

/-- Covers is transitive. -/
theorem Covers.trans {a b c : Marking P}
    (h1 : Covers a b) (h2 : Covers b c) : Covers a c :=
  fun p => Nat.le_trans (h1 p) (h2 p)

/-- Coverable via transitive reachability. -/
theorem Coverable.of_reach_trans {N : PetriNet P} {m₀ m₁ target : Marking P}
    (h1 : Reachable N m₀ m₁) (h2 : Coverable N m₁ target) :
    Coverable N m₀ target := by
  obtain ⟨m', hreach, hcov⟩ := h2
  exact ⟨m', Reachable.trans h1 hreach, hcov⟩

-- ============================================================
-- §7  Marking Algebra
-- ============================================================

/-- Addition of markings is commutative. -/
theorem Marking.add_comm (m₁ m₂ : Marking P) :
    Marking.add m₁ m₂ = Marking.add m₂ m₁ := by
  funext p; simp [Marking.add, Nat.add_comm]

/-- Addition of markings is associative. -/
theorem Marking.add_assoc' (m₁ m₂ m₃ : Marking P) :
    Marking.add (Marking.add m₁ m₂) m₃ = Marking.add m₁ (Marking.add m₂ m₃) := by
  funext p; simp [Marking.add, Nat.add_assoc]

/-- Adding zero marking is identity. -/
theorem Marking.add_zero (m : Marking P) :
    Marking.add m Marking.zero = m := by
  funext p; simp [Marking.add, Marking.zero]

/-- Zero is left identity. -/
theorem Marking.zero_add (m : Marking P) :
    Marking.add Marking.zero m = m := by
  funext p; simp [Marking.add, Marking.zero]

-- ============================================================
-- §8  Monotonicity of Enabledness
-- ============================================================

theorem enabled_mono {t : Transition P} {m₁ m₂ : Marking P}
    (hen : t.enabled m₁) (hle : m₁ ≤ m₂) : t.enabled m₂ :=
  fun p => Nat.le_trans (hen p) (hle p)

-- ============================================================
-- §9  Symmetric Paths (firing in both directions)
-- ============================================================

inductive SymFPath (N : PetriNet P) : Marking P → Marking P → Prop where
  | refl (m : Marking P) : SymFPath N m m
  | fwd  {a b c : Marking P} : Fire N a b → SymFPath N b c → SymFPath N a c
  | bwd  {a b c : Marking P} : Fire N b a → SymFPath N b c → SymFPath N a c

/-- Transitivity of symmetric paths. -/
theorem SymFPath.trans {N : PetriNet P} {a b c : Marking P}
    (p : SymFPath N a b) (q : SymFPath N b c) : SymFPath N a c := by
  induction p with
  | refl _ => exact q
  | fwd f _ ih => exact SymFPath.fwd f (ih q)
  | bwd f _ ih => exact SymFPath.bwd f (ih q)

/-- Symmetry of symmetric paths. -/
theorem SymFPath.symm {N : PetriNet P} {a b : Marking P}
    (p : SymFPath N a b) : SymFPath N b a := by
  induction p with
  | refl _ => exact SymFPath.refl _
  | fwd f _ ih => exact SymFPath.trans ih (SymFPath.bwd f (SymFPath.refl _))
  | bwd f _ ih => exact SymFPath.trans ih (SymFPath.fwd f (SymFPath.refl _))

/-- Forward path lifts to symmetric. -/
theorem FPath.toSym {N : PetriNet P} {a b : Marking P}
    (p : FPath N a b) : SymFPath N a b := by
  induction p with
  | refl _ => exact SymFPath.refl _
  | step f _ ih => exact SymFPath.fwd f ih

-- ============================================================
-- §10  Parallel Firing (Concurrent Steps)
-- ============================================================

def Concurrent (t₁ t₂ : Transition P) : Prop :=
  ∀ p, t₁.pre p = 0 ∨ t₂.pre p = 0

inductive ParFire (N : PetriNet P) : Marking P → Marking P → Prop where
  | par (t₁ t₂ : Transition P) (m : Marking P)
      (hm1 : t₁ ∈ N) (hm2 : t₂ ∈ N)
      (hen1 : t₁.enabled m) (hen2 : t₂.enabled m)
      (hconc : Concurrent t₁ t₂) :
      ParFire N m
        (Marking.add (Marking.sub (Marking.sub m t₁.pre) t₂.pre)
                     (Marking.add t₁.post t₂.post))

inductive ParPath (N : PetriNet P) : Marking P → Marking P → Prop where
  | refl (m : Marking P) : ParPath N m m
  | seqStep  {a b c : Marking P} : Fire N a b → ParPath N b c → ParPath N a c
  | parStep  {a b c : Marking P} : ParFire N a b → ParPath N b c → ParPath N a c

/-- Transitivity of parallel paths. -/
theorem ParPath.trans {N : PetriNet P} {a b c : Marking P}
    (p : ParPath N a b) (q : ParPath N b c) : ParPath N a c := by
  induction p with
  | refl _ => exact q
  | seqStep f _ ih => exact ParPath.seqStep f (ih q)
  | parStep f _ ih => exact ParPath.parStep f (ih q)

/-- Sequential path embeds in parallel path. -/
theorem FPath.toParPath {N : PetriNet P} {a b : Marking P}
    (p : FPath N a b) : ParPath N a b := by
  induction p with
  | refl _ => exact ParPath.refl _
  | step f _ ih => exact ParPath.seqStep f ih

-- ============================================================
-- §11  Diamond Property for Concurrent Transitions
-- ============================================================

/-- Concurrent post-set addition is commutative. -/
theorem concurrent_post_comm (t₁ t₂ : Transition P) :
    Marking.add t₁.post t₂.post = Marking.add t₂.post t₁.post :=
  Marking.add_comm t₁.post t₂.post

/-- Concurrent pre-set subtraction commutes. -/
theorem concurrent_sub_comm {t₁ t₂ : Transition P} {m : Marking P}
    (hconc : Concurrent t₁ t₂) :
    Marking.sub (Marking.sub m t₁.pre) t₂.pre =
    Marking.sub (Marking.sub m t₂.pre) t₁.pre := by
  funext p
  simp [Marking.sub]
  cases hconc p with
  | inl h => simp [h]
  | inr h => simp [h]

/-- The two ways of adding up a concurrent firing agree. -/
noncomputable def concurrent_diamond_path
    {t₁ t₂ : Transition P} {m : Marking P}
    (hconc : Concurrent t₁ t₂) :
    ComputationalPaths.Path
      (Marking.add (Marking.sub (Marking.sub m t₁.pre) t₂.pre)
        (Marking.add t₁.post t₂.post))
      (Marking.add (Marking.sub (Marking.sub m t₂.pre) t₁.pre)
        (Marking.add t₂.post t₁.post)) :=
  ComputationalPaths.Path.trans
    (ComputationalPaths.Path.stepChain
      (_root_.congrArg
        (fun consumed =>
          Marking.add consumed (Marking.add t₁.post t₂.post))
        (concurrent_sub_comm hconc)))
    (ComputationalPaths.Path.stepChain
      (_root_.congrArg
        (Marking.add (Marking.sub (Marking.sub m t₂.pre) t₁.pre))
        (concurrent_post_comm t₁ t₂)))

theorem concurrent_diamond {t₁ t₂ : Transition P} {m : Marking P}
    (hconc : Concurrent t₁ t₂) :
    Marking.add (Marking.sub (Marking.sub m t₁.pre) t₂.pre)
                (Marking.add t₁.post t₂.post) =
    Marking.add (Marking.sub (Marking.sub m t₂.pre) t₁.pre)
                (Marking.add t₂.post t₁.post) :=
  (concurrent_diamond_path hconc).toEq

/-- A concurrent transition stays enabled after the other one has fired. -/
theorem concurrent_enabled {t₁ t₂ : Transition P} {m : Marking P}
    (hconc : Concurrent t₁ t₂) (h₁ : t₁.enabled m) (h₂ : t₂.enabled m) :
    t₂.enabled (t₁.fire m) ∧ t₁.enabled (t₂.fire m) := by
  constructor <;> intro p <;>
    have a : t₁.pre p ≤ m p := h₁ p <;>
    have b : t₂.pre p ≤ m p := h₂ p <;>
    rcases hconc p with h | h <;>
    simp only [Transition.fire, Marking.add, Marking.sub] <;> omega

/-- The diamond property: both orders of two concurrent enabled transitions give the
same marking. -/
noncomputable def concurrent_diamond_fire {t₁ t₂ : Transition P} {m : Marking P}
    (hconc : Concurrent t₁ t₂) (h₁ : t₁.enabled m) (h₂ : t₂.enabled m) :
    ComputationalPaths.Path (t₂.fire (t₁.fire m)) (t₁.fire (t₂.fire m)) :=
  ComputationalPaths.Path.stepChain (by
    funext p
    have a : t₁.pre p ≤ m p := h₁ p
    have b : t₂.pre p ≤ m p := h₂ p
    simp only [Transition.fire, Marking.add, Marking.sub]
    rcases hconc p with h | h <;> omega)

/-- In a net, the two firing sequences can be completed to the same marking. -/
theorem concurrent_fire_join {N : PetriNet P} {t₁ t₂ : Transition P} {m : Marking P}
    (hm₁ : t₁ ∈ N) (hm₂ : t₂ ∈ N) (hconc : Concurrent t₁ t₂)
    (h₁ : t₁.enabled m) (h₂ : t₂.enabled m) :
    ∃ m', Fire N (t₁.fire m) m' ∧ Fire N (t₂.fire m) m' := by
  have he := concurrent_enabled hconc h₁ h₂
  refine ⟨t₂.fire (t₁.fire m), Fire.fire t₂ _ hm₂ he.1, ?_⟩
  rw [(concurrent_diamond_fire hconc h₁ h₂).toEq]
  exact Fire.fire t₁ _ hm₁ he.2

-- ============================================================
-- §12  Liveness
-- ============================================================

def Live (N : PetriNet P) (m₀ : Marking P) (t : Transition P) : Prop :=
  ∀ m, Reachable N m₀ m → ∃ m', Reachable N m m' ∧ t.enabled m'

/-- Liveness preserved through reachable markings. -/
theorem Live.of_reachable {N : PetriNet P} {m₀ m₁ : Marking P} {t : Transition P}
    (hlive : Live N m₀ t) (hreach : Reachable N m₀ m₁) :
    Live N m₁ t :=
  fun m hm => hlive m (Reachable.trans hreach hm)

def DeadlockFree (N : PetriNet P) (m₀ : Marking P) : Prop :=
  ∀ m, Reachable N m₀ m → ∃ t, t ∈ N ∧ t.enabled m

/-- Deadlock‑free implies extendability. -/
theorem deadlockFree_extend {N : PetriNet P} {m₀ m : Marking P}
    (hdf : DeadlockFree N m₀) (hreach : Reachable N m₀ m) :
    ∃ m', Fire N m m' := by
  obtain ⟨t, hmem, hen⟩ := hdf m hreach
  exact ⟨_, Fire.fire t m hmem hen⟩

/-- Deadlock‑free preserved through reachability. -/
theorem DeadlockFree.of_reachable {N : PetriNet P} {m₀ m₁ : Marking P}
    (hdf : DeadlockFree N m₀) (hreach : Reachable N m₀ m₁) :
    DeadlockFree N m₁ :=
  fun m hm => hdf m (Reachable.trans hreach hm)

-- ============================================================
-- §13  Place Invariants
-- ============================================================

/-- The number of tokens in the listed places, each counted with its weight. -/
def weightedSum (places : List P) (w : P → Int) (m : Marking P) : Int :=
  (places.map (fun p => w p * (m p : Int))).sum

/-- `w` is a place invariant: `places` lists, without repetition, a set containing the
support of `w`, and no transition changes the weighted sum of tokens. -/
structure IsPlaceInvariant (N : PetriNet P) (places : List P) (w : P → Int) : Prop where
  nodup : places.Nodup
  support : ∀ p, w p ≠ 0 → p ∈ places
  balanced : ∀ t ∈ N, weightedSum places w t.post = weightedSum places w t.pre

/-- The zero weight is always a place invariant. -/
theorem zero_invariant (N : PetriNet P) :
    IsPlaceInvariant N [] (fun _ => 0) :=
  ⟨List.nodup_nil, fun _ h => absurd rfl h, fun _ _ => rfl⟩

/-- The effect of one firing on a weighted sum. -/
theorem weightedSum_fire (places : List P) (w : P → Int) {t : Transition P}
    {m : Marking P} (hen : t.enabled m) :
    weightedSum places w (t.fire m) =
      weightedSum places w m - weightedSum places w t.pre +
        weightedSum places w t.post := by
  induction places with
  | nil => rfl
  | cons p l ih =>
      have h : t.pre p ≤ m p := hen p
      have hp : (t.fire m p : Int) = (m p : Int) - t.pre p + t.post p := by
        show (((m p - t.pre p) + t.post p : Nat) : Int) = _
        omega
      simp only [weightedSum, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, hp]
      ring

/-- Every reachable marking has the same weighted sum as the initial one. -/
noncomputable def IsPlaceInvariant.reachable {N : PetriNet P} {places : List P} {w : P → Int}
    (hw : IsPlaceInvariant N places w) {m m' : Marking P} (h : Reachable N m m') :
    ComputationalPaths.Path (weightedSum places w m') (weightedSum places w m) :=
  ComputationalPaths.Path.stepChain (by
    induction h with
    | refl _ => rfl
    | step f _ ih =>
        rw [ih]
        cases f with
        | fire t _ hmem hen =>
          rw [weightedSum_fire places w hen, hw.balanced t hmem]
          ring)

/-! ### Example: moving a token -/

namespace Move

/-- One token in place `false` (called `p`). -/
def inP : Marking Bool := fun b => if b then 0 else 1

/-- One token in place `true` (called `q`). -/
def inQ : Marking Bool := fun b => if b then 1 else 0

/-- The transition that moves a token from `p` to `q`. -/
def move : Transition Bool := ⟨0, inP, inQ⟩

/-- Weight 1 on both places is an invariant of the net. -/
theorem invariant : IsPlaceInvariant [move] [false, true] (fun _ => 1) where
  nodup := by decide
  support := fun b _ => by cases b <;> simp
  balanced := fun t ht => by
    rw [List.mem_singleton.mp ht]
    rfl

/-- The invariant holds although the transition changes the contents of each place,
so it can't be checked place by place. -/
theorem not_placewise : ¬ ∀ b, (1 : Int) * (move.post b : Int) = 1 * (move.pre b : Int) :=
  fun h => absurd (h false) (by decide)

/-- From one token in `p` no marking with two tokens in `q` is reachable. -/
theorem not_reachable_two :
    ¬ Reachable [move] inP (fun b => if b then 2 else 0) :=
  fun h => absurd (invariant.reachable h).toEq (by decide)

end Move

-- ============================================================
-- §15  Marking Order Properties
-- ============================================================

/-- ≤ on markings is reflexive. -/
theorem Marking.le_refl' (m : Marking P) : m ≤ m :=
  fun _ => Nat.le_refl _

/-- ≤ on markings is transitive. -/
theorem Marking.le_trans' {a b c : Marking P}
    (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  fun p => Nat.le_trans (h1 p) (h2 p)

/-- ≤ on markings is antisymmetric. -/
theorem Marking.le_antisymm' {a b : Marking P}
    (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  funext p; exact Nat.le_antisymm (h1 p) (h2 p)

/-- Zero is the least marking. -/
theorem Marking.zero_le (m : Marking P) : Marking.zero ≤ m :=
  fun _ => Nat.zero_le _

/-- Add preserves ordering. -/
theorem Marking.add_le_add {a b c d : Marking P}
    (h1 : a ≤ b) (h2 : c ≤ d) : Marking.add a c ≤ Marking.add b d :=
  fun p => Nat.add_le_add (h1 p) (h2 p)

-- ============================================================
-- §16  Structural Properties of Nets
-- ============================================================

def Transition.pure (t : Transition P) : Prop :=
  ∀ p, t.pre p = 0 ∨ t.post p = 0

def PetriNet.pure (N : PetriNet P) : Prop :=
  ∀ t ∈ N, Transition.pure t

def Transition.isSource (t : Transition P) : Prop :=
  t.pre = Marking.zero

/-- Source transitions are always enabled. -/
theorem source_always_enabled {t : Transition P}
    (hsrc : t.isSource) (m : Marking P) : t.enabled m := by
  intro p
  simp [Transition.isSource] at hsrc
  have : t.pre p = 0 := congrFun hsrc p
  omega

def Transition.isSink (t : Transition P) : Prop :=
  t.post = Marking.zero

/-- Firing a sink can only decrease tokens. -/
theorem sink_decreases {t : Transition P} {m : Marking P}
    (hsink : t.isSink) :
    t.fire m ≤ m := by
  intro p
  have : t.post p = 0 := congrFun hsink p
  show (m p - t.pre p) + t.post p ≤ m p
  omega

-- ============================================================
-- §17  Token Conservation
-- ============================================================

def totalTokens (places : List P) (m : Marking P) : Nat :=
  places.foldl (fun acc p => acc + m p) 0

/-- Total tokens in zero marking is 0. -/
theorem totalTokens_zero (places : List P) :
    totalTokens places Marking.zero = 0 := by
  simp [totalTokens, Marking.zero]
  induction places with
  | nil => rfl
  | cons _ _ ih =>
    simp [List.foldl]
    exact ih

-- ============================================================
-- §18  Confluence
-- ============================================================

def Confluent (N : PetriNet P) (m₀ : Marking P) : Prop :=
  ∀ m₁ m₂, Reachable N m₀ m₁ → Reachable N m₀ m₂ →
    ∃ m₃, Reachable N m₁ m₃ ∧ Reachable N m₂ m₃

/-- Confluence is inherited by reachable markings. -/
theorem confluent_of_reachable {N : PetriNet P} {m₀ m₁ : Marking P}
    (hconf : Confluent N m₀) (hreach : Reachable N m₀ m₁) :
    Confluent N m₁ :=
  fun a b ha hb => hconf a b (Reachable.trans hreach ha) (Reachable.trans hreach hb)

-- ============================================================
-- §19  Subnet and Projection
-- ============================================================

def PetriNet.restrict (N : PetriNet P) (sub : List Nat) : PetriNet P :=
  N.filter (fun t => decide (t.name ∈ sub))

/-- Firing in a subnet is firing in the parent. -/
theorem subnet_fire {N : PetriNet P} {sub : List Nat} {m m' : Marking P}
    (f : Fire (N.restrict sub) m m') : Fire N m m' := by
  cases f with
  | fire t m hmem hen =>
    have hmemN : t ∈ N := by
      simp [PetriNet.restrict] at hmem
      exact hmem.1
    exact Fire.fire t m hmemN hen

/-- Paths in a subnet lift to paths in parent. -/
theorem subnet_path {N : PetriNet P} {sub : List Nat} {m m' : Marking P}
    (p : FPath (N.restrict sub) m m') : FPath N m m' := by
  induction p with
  | refl _ => exact FPath.refl _
  | step f _ ih => exact FPath.step (subnet_fire f) ih

-- ============================================================
-- §20  Firing with Trace (labelled paths)
-- ============================================================

inductive TracePath (N : PetriNet P) : Marking P → Marking P → List (Transition P) → Prop where
  | refl (m : Marking P) : TracePath N m m []
  | step {a b c : Marking P} {t : Transition P} {ts : List (Transition P)}
      (hmem : t ∈ N) (hen : t.enabled a)
      (hfired : b = t.fire a)
      (rest : TracePath N b c ts) :
      TracePath N a c (t :: ts)

/-- Trace path to firing path (forget labels). -/
theorem TracePath.toFPath {N : PetriNet P} {a b : Marking P} {ts : List (Transition P)}
    (h : TracePath N a b ts) : FPath N a b := by
  induction h with
  | refl _ => exact FPath.refl _
  | step hmem hen hfired _ ih =>
    subst hfired
    exact FPath.step (Fire.fire _ _ hmem hen) ih

/-- Trace trans. -/
theorem TracePath.trans {N : PetriNet P} {a b c : Marking P} {ts₁ ts₂ : List (Transition P)}
    (p : TracePath N a b ts₁) (q : TracePath N b c ts₂) :
    TracePath N a c (ts₁ ++ ts₂) := by
  induction p with
  | refl _ => exact q
  | step hmem hen hfired _ ih =>
    exact TracePath.step hmem hen hfired (ih q)

/-- An enabled transition of the net also fires at every larger marking, with a result
that dominates the result at the smaller one. -/
theorem fire_mono {N : PetriNet P} {t : Transition P} {m₁ m₂ : Marking P}
    (hmem : t ∈ N) (hen : t.enabled m₁) (hle : m₁ ≤ m₂) :
    TracePath N m₂ (t.fire m₂) [t] ∧ t.fire m₁ ≤ t.fire m₂ :=
  ⟨TracePath.step hmem (enabled_mono hen hle) rfl (TracePath.refl _),
    fun p => Nat.add_le_add_right (Nat.sub_le_sub_right (hle p) (t.pre p)) (t.post p)⟩

-- ============================================================
-- §21  Misc / Advanced
-- ============================================================

/-- Empty net has only reflexive paths. -/
theorem empty_net_refl {m m' : Marking P}
    (p : FPath [] m m') : m = m' := by
  induction p with
  | refl _ => rfl
  | step f _ _ =>
    cases f with
    | fire t _ hmem _ => simp at hmem

/-- A marking minus itself is zero. -/
theorem Marking.sub_self (m : Marking P) :
    Marking.sub m m = Marking.zero := by
  funext p; simp [Marking.sub, Marking.zero]

/-- A transition with pre = post doesn't change marking. -/
theorem fire_identity {t : Transition P} {m : Marking P}
    (heq : t.pre = t.post) (hen : t.enabled m) :
    t.fire m = m := by
  funext p
  have hpre_le : t.pre p ≤ m p := hen p
  have hpost_eq : t.pre p = t.post p := congrFun heq p
  show (m p - t.pre p) + t.post p = m p
  omega

/-- Coverable is monotone in the initial marking. -/
theorem Coverable.mono_initial {N : PetriNet P} {m₀ m₁ target : Marking P}
    (hcov : Coverable N m₁ target) (hreach : Reachable N m₀ m₁) :
    Coverable N m₀ target :=
  Coverable.of_reach_trans hreach hcov

end ComputationalPaths.Path.Algebra.PetriNets
