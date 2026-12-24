/-
  Separation logic over heaps
  ===========================

  A heap is a partial map from locations to values. Assertions are predicates on
  heaps, with the separating conjunction and the magic wand, and commands are
  total functions on heaps, so no command faults.

  - disjoint union of heaps is commutative and associative
  - `⋆` has `emp` as unit, is commutative and associative, and is adjoint to `-⋆`
  - Hoare triples with the usual rules and weakest preconditions
  - the frame rule for local commands: writing and freeing an allocated cell are
    local; allocation at a given location is not, and the frame rule fails for it

  There is no concurrency and there are no fractional permissions.

  Author: armada-365 (SeparationLogicDeep)
-/

import ComputationalPaths.Path.Basic

/-!
# Separation logic over heaps

Heaps are partial maps `Nat → Option Nat`, assertions are predicates on them, and
a command `Cmd` is a total function on heaps.

- `star` is commutative and associative with unit `emp`, and `star_entails_iff`
  gives its adjunction with `wand`.
- Hoare rules for `HoareTriple`, including `hoare_while` for bounded loops.
- `frame_rule` for commands that are `Local`; `local_write` and `local_free`
  are instances, and `alloc_frame_fails` shows that allocation is not.
-/

namespace ComputationalPaths.SeparationLogicDeep

open ComputationalPaths

-- =====================================================================
-- Section 1: Heaps
-- =====================================================================

abbrev Loc := Nat
abbrev Val := Nat

def Heap : Type := Loc → Option Val

namespace Heap

def empty : Heap := fun _ => none

def singleton (l : Loc) (v : Val) : Heap := fun k => if k = l then some v else none

def disjoint (h1 h2 : Heap) : Prop := ∀ l, h1 l = none ∨ h2 l = none

/-- Union of heaps; on a common location the left heap wins. -/
def union (h1 h2 : Heap) : Heap := fun l => (h1 l).or (h2 l)

def write (h : Heap) (l : Loc) (v : Val) : Heap := fun k => if k = l then some v else h k

def free (h : Heap) (l : Loc) : Heap := fun k => if k = l then none else h k

end Heap

notation:60 h1 " ⊕h " h2 => Heap.union h1 h2

namespace Heap

theorem disjoint_symm {h1 h2 : Heap} (h : disjoint h1 h2) : disjoint h2 h1 :=
  fun l => (h l).symm

theorem disjoint_empty_left (h : Heap) : disjoint empty h := fun _ => Or.inl rfl

theorem disjoint_empty_right (h : Heap) : disjoint h empty := fun _ => Or.inr rfl

theorem empty_union (h : Heap) : (empty ⊕h h) = h :=
  funext fun _ => Option.none_or

theorem union_empty (h : Heap) : (h ⊕h empty) = h :=
  funext fun _ => Option.or_none

theorem union_comm {h1 h2 : Heap} (h : disjoint h1 h2) : (h1 ⊕h h2) = (h2 ⊕h h1) := by
  funext l
  rcases h l with e | e <;> simp [union, e]

theorem union_assoc (h1 h2 h3 : Heap) : ((h1 ⊕h h2) ⊕h h3) = (h1 ⊕h (h2 ⊕h h3)) :=
  funext fun _ => Option.or_assoc

theorem disjoint_union_left (h1 h2 h3 : Heap) :
    disjoint (h1 ⊕h h2) h3 ↔ disjoint h1 h3 ∧ disjoint h2 h3 := by
  unfold disjoint union
  rw [← forall_and]
  refine forall_congr' fun l => ?_
  rw [Option.or_eq_none_iff]
  exact and_or_right

theorem disjoint_union_right (h1 h2 h3 : Heap) :
    disjoint h1 (h2 ⊕h h3) ↔ disjoint h1 h2 ∧ disjoint h1 h3 :=
  ⟨fun h =>
    have k := (disjoint_union_left h2 h3 h1).mp (disjoint_symm h)
    ⟨disjoint_symm k.1, disjoint_symm k.2⟩,
   fun h => disjoint_symm ((disjoint_union_left h2 h3 h1).mpr
    ⟨disjoint_symm h.1, disjoint_symm h.2⟩)⟩

/-- Commutativity of disjoint union as a path. -/
def unionCommPath {h1 h2 : Heap} (h : disjoint h1 h2) : Path (h1 ⊕h h2) (h2 ⊕h h1) :=
  Path.mk [] (union_comm h)

/-- Associativity of union as a path. -/
def unionAssocPath (h1 h2 h3 : Heap) :
    Path ((h1 ⊕h h2) ⊕h h3) (h1 ⊕h (h2 ⊕h h3)) :=
  Path.mk [] (union_assoc h1 h2 h3)

end Heap

-- =====================================================================
-- Section 2: Assertions
-- =====================================================================

def Assertion := Heap → Prop

def emp : Assertion := fun h => h = Heap.empty

def pointsTo (l : Loc) (v : Val) : Assertion := fun h => h = Heap.singleton l v

notation:70 l " ↦sl " v => pointsTo l v

/-- Separating conjunction `P ⋆ Q`. -/
def star (P Q : Assertion) : Assertion :=
  fun h => ∃ h1 h2 : Heap, Heap.disjoint h1 h2 ∧ (h = h1 ⊕h h2) ∧ P h1 ∧ Q h2

notation:55 P " ⋆ " Q => star P Q

/-- Magic wand `P -⋆ Q`. -/
def wand (P Q : Assertion) : Assertion :=
  fun h => ∀ h' : Heap, Heap.disjoint h h' → P h' → Q (h ⊕h h')

notation:50 P " -⋆ " Q => wand P Q

def aEntails (P Q : Assertion) : Prop := ∀ h : Heap, P h → Q h

def pureSL (p : Prop) : Assertion := fun _ => p
def aAnd (P Q : Assertion) : Assertion := fun h => P h ∧ Q h
def aOr (P Q : Assertion) : Assertion := fun h => P h ∨ Q h

def aExists {A : Type} (F : A → Assertion) : Assertion := fun h => ∃ a : A, F a h

-- =====================================================================
-- Section 3: Laws of the separating conjunction
-- =====================================================================

theorem emp_star_left_fwd (P : Assertion) (h : Heap) : (emp ⋆ P) h → P h := by
  rintro ⟨h1, h2, _, heq, rfl, hp⟩
  rw [heq, Heap.empty_union]; exact hp

theorem emp_star_left_bwd (P : Assertion) (h : Heap) : P h → (emp ⋆ P) h :=
  fun hp => ⟨Heap.empty, h, Heap.disjoint_empty_left h, (Heap.empty_union h).symm, rfl, hp⟩

theorem emp_star_right_fwd (P : Assertion) (h : Heap) : (P ⋆ emp) h → P h := by
  rintro ⟨h1, h2, _, heq, hp, rfl⟩
  rw [heq, Heap.union_empty]; exact hp

theorem emp_star_right_bwd (P : Assertion) (h : Heap) : P h → (P ⋆ emp) h :=
  fun hp => ⟨h, Heap.empty, Heap.disjoint_empty_right h, (Heap.union_empty h).symm, hp, rfl⟩

theorem star_comm (P Q : Assertion) (h : Heap) : (P ⋆ Q) h ↔ (Q ⋆ P) h := by
  have key : ∀ P Q : Assertion, (P ⋆ Q) h → (Q ⋆ P) h :=
    fun P Q ⟨h1, h2, hd, heq, hp, hq⟩ =>
      ⟨h2, h1, Heap.disjoint_symm hd, heq.trans (Heap.union_comm hd), hq, hp⟩
  exact ⟨key P Q, key Q P⟩

theorem star_assoc (P Q R : Assertion) (h : Heap) :
    ((P ⋆ Q) ⋆ R) h ↔ (P ⋆ (Q ⋆ R)) h := by
  constructor
  · rintro ⟨_, h3, hd, heq, ⟨h1, h2, hd12, rfl, hp, hq⟩, hr⟩
    obtain ⟨hd13, hd23⟩ := (Heap.disjoint_union_left _ _ _).mp hd
    exact ⟨h1, h2 ⊕h h3, (Heap.disjoint_union_right _ _ _).mpr ⟨hd12, hd13⟩,
      heq.trans (Heap.union_assoc _ _ _), hp, h2, h3, hd23, rfl, hq, hr⟩
  · rintro ⟨h1, _, hd, heq, hp, ⟨h2, h3, hd23, rfl, hq, hr⟩⟩
    obtain ⟨hd12, hd13⟩ := (Heap.disjoint_union_right _ _ _).mp hd
    exact ⟨h1 ⊕h h2, h3, (Heap.disjoint_union_left _ _ _).mpr ⟨hd13, hd23⟩,
      heq.trans (Heap.union_assoc _ _ _).symm, ⟨h1, h2, hd12, rfl, hp, hq⟩, hr⟩

/-- The wand is right adjoint to the separating conjunction. -/
theorem star_entails_iff (P Q R : Assertion) :
    aEntails (P ⋆ Q) R ↔ aEntails P (Q -⋆ R) := by
  constructor
  · intro e h hp h' hd hq
    exact e _ ⟨h, h', hd, rfl, hp, hq⟩
  · rintro e _ ⟨h1, h2, hd, rfl, hp, hq⟩
    exact e h1 hp h2 hd hq

theorem star_mono_left {P P' Q : Assertion} (e : aEntails P P') :
    aEntails (P ⋆ Q) (P' ⋆ Q) :=
  fun _ ⟨h1, h2, hd, heq, hp, hq⟩ => ⟨h1, h2, hd, heq, e h1 hp, hq⟩

theorem star_mono_right {P Q Q' : Assertion} (e : aEntails Q Q') :
    aEntails (P ⋆ Q) (P ⋆ Q') :=
  fun _ ⟨h1, h2, hd, heq, hp, hq⟩ => ⟨h1, h2, hd, heq, hp, e h2 hq⟩

theorem wand_mono {P P' Q Q' : Assertion} (eP : aEntails P' P) (eQ : aEntails Q Q') :
    aEntails (P -⋆ Q) (P' -⋆ Q') :=
  fun _ hw h' hd hp' => eQ _ (hw h' hd (eP h' hp'))

-- =====================================================================
-- Section 4: Commands
-- =====================================================================

structure Cmd where
  run : Heap → Heap

namespace Cmd

def seq (c1 c2 : Cmd) : Cmd := ⟨fun h => c2.run (c1.run h)⟩

def skip : Cmd := ⟨id⟩

/-- Allocation at a given location. It does not check that the location is free. -/
def alloc (l : Loc) (v : Val) : Cmd := ⟨fun h => h.write l v⟩

def doWrite (l : Loc) (v : Val) : Cmd := ⟨fun h => h.write l v⟩

def doFree (l : Loc) : Cmd := ⟨fun h => h.free l⟩

def ite' (cond : Heap → Bool) (c1 c2 : Cmd) : Cmd :=
  ⟨fun h => if cond h then c1.run h else c2.run h⟩

/-- At most `n` rounds of a loop. -/
def whileN (n : Nat) (cond : Heap → Bool) (body : Cmd) : Cmd :=
  ⟨fun h => Nat.rec h (fun _ ih => if cond ih then body.run ih else ih) n⟩

end Cmd

/-- Freeing a location after allocating it is the same as freeing it. -/
theorem free_alloc (l : Loc) (v : Val) (h : Heap) :
    (Cmd.seq (Cmd.alloc l v) (Cmd.doFree l)).run h = (Cmd.doFree l).run h := by
  funext k
  by_cases hk : k = l <;> simp [Cmd.seq, Cmd.alloc, Cmd.doFree, Heap.write, Heap.free, hk]

/-- `free_alloc` as a path. -/
def freeAllocPath (l : Loc) (v : Val) (h : Heap) :
    Path ((Cmd.seq (Cmd.alloc l v) (Cmd.doFree l)).run h) ((Cmd.doFree l).run h) :=
  Path.mk [] (free_alloc l v h)

-- =====================================================================
-- Section 5: Hoare triples
-- =====================================================================

def HoareTriple (P : Assertion) (c : Cmd) (Q : Assertion) : Prop :=
  ∀ h, P h → Q (c.run h)

theorem hoare_skip (P : Assertion) : HoareTriple P Cmd.skip P := fun _ hp => hp

theorem hoare_seq {P Q R : Assertion} {c1 c2 : Cmd}
    (h1 : HoareTriple P c1 Q) (h2 : HoareTriple Q c2 R) :
    HoareTriple P (Cmd.seq c1 c2) R :=
  fun h hp => h2 (c1.run h) (h1 h hp)

theorem hoare_pre {P P' Q : Assertion} {c : Cmd}
    (impl : aEntails P' P) (ht : HoareTriple P c Q) : HoareTriple P' c Q :=
  fun h hp' => ht h (impl h hp')

theorem hoare_post {P Q Q' : Assertion} {c : Cmd}
    (ht : HoareTriple P c Q) (impl : aEntails Q Q') : HoareTriple P c Q' :=
  fun h hp => impl (c.run h) (ht h hp)

theorem hoare_consequence {P P' Q Q' : Assertion} {c : Cmd}
    (pre : aEntails P' P) (ht : HoareTriple P c Q) (post : aEntails Q Q') :
    HoareTriple P' c Q' :=
  hoare_post (hoare_pre pre ht) post

theorem hoare_conj {P Q1 Q2 : Assertion} {c : Cmd}
    (h1 : HoareTriple P c Q1) (h2 : HoareTriple P c Q2) :
    HoareTriple P c (aAnd Q1 Q2) :=
  fun h hp => ⟨h1 h hp, h2 h hp⟩

theorem hoare_disj {P1 P2 Q1 Q2 : Assertion} {c : Cmd}
    (h1 : HoareTriple P1 c Q1) (h2 : HoareTriple P2 c Q2) :
    HoareTriple (aOr P1 P2) c (aOr Q1 Q2) :=
  fun h hp => hp.imp (h1 h) (h2 h)

theorem hoare_exists {A : Type} {P : A → Assertion} {c : Cmd} {Q : Assertion}
    (ht : ∀ a, HoareTriple (P a) c Q) : HoareTriple (aExists P) c Q :=
  fun h ⟨a, hp⟩ => ht a h hp

theorem hoare_forall_post {A : Type} {P : Assertion} {c : Cmd} {Q : A → Assertion}
    (ht : ∀ a, HoareTriple P c (Q a)) : HoareTriple P c (fun h => ∀ a, Q a h) :=
  fun h hp a => ht a h hp

theorem hoare_ite {P Q : Assertion} {cond : Heap → Bool} {c1 c2 : Cmd}
    (h1 : HoareTriple (aAnd P fun h => cond h = true) c1 Q)
    (h2 : HoareTriple (aAnd P fun h => cond h = false) c2 Q) :
    HoareTriple P (Cmd.ite' cond c1 c2) Q := by
  intro h hp
  show Q (if cond h then c1.run h else c2.run h)
  split
  next hc => exact h1 h ⟨hp, hc⟩
  next hc => exact h2 h ⟨hp, Bool.eq_false_iff.mpr hc⟩

/-- The invariant rule for a bounded loop. -/
theorem hoare_while {P : Assertion} {cond : Heap → Bool} {body : Cmd} (n : Nat)
    (hb : HoareTriple (aAnd P fun h => cond h = true) body P) :
    HoareTriple P (Cmd.whileN n cond body) P := by
  intro h hp
  induction n with
  | zero => exact hp
  | succ n ih =>
    show P (if cond ((Cmd.whileN n cond body).run h)
      then body.run ((Cmd.whileN n cond body).run h) else (Cmd.whileN n cond body).run h)
    split
    next hc => exact hb _ ⟨ih, hc⟩
    next => exact ih

-- =====================================================================
-- Section 6: Weakest preconditions
-- =====================================================================

def cmdWP (c : Cmd) (Q : Assertion) : Assertion := fun h => Q (c.run h)

theorem wp_is_weakest (c : Cmd) (P Q : Assertion)
    (ht : HoareTriple P c Q) : aEntails P (cmdWP c Q) :=
  ht

theorem wp_triple (c : Cmd) (Q : Assertion) : HoareTriple (cmdWP c Q) c Q :=
  fun _ hwp => hwp

-- =====================================================================
-- Section 7: The frame rule
-- =====================================================================

/-- `c` is local for `P`: on a heap satisfying `P`, extended by a disjoint heap,
`c` acts on the first part and leaves the rest alone. -/
def Local (P : Assertion) (c : Cmd) : Prop :=
  ∀ h1 h2 : Heap, P h1 → Heap.disjoint h1 h2 →
    Heap.disjoint (c.run h1) h2 ∧ c.run (h1 ⊕h h2) = (c.run h1 ⊕h h2)

theorem frame_rule {P Q : Assertion} {c : Cmd} (F : Assertion)
    (ht : HoareTriple P c Q) (hl : Local P c) : HoareTriple (P ⋆ F) c (Q ⋆ F) := by
  rintro _ ⟨h1, h2, hd, rfl, hp, hf⟩
  obtain ⟨hd', he⟩ := hl h1 h2 hp hd
  exact ⟨c.run h1, h2, hd', he, ht h1 hp, hf⟩

/-- A location in the domain of a singleton heap is free in every disjoint heap. -/
private theorem frame_none {l : Loc} {w : Val} {h : Heap}
    (hd : Heap.disjoint (Heap.singleton l w) h) : h l = none :=
  (hd l).resolve_left (by simp [Heap.singleton])

theorem local_write (l : Loc) (v : Val) :
    Local (aExists fun w => l ↦sl w) (Cmd.doWrite l v) := by
  rintro _ h2 ⟨w, rfl⟩ hd
  have hl := frame_none hd
  refine ⟨fun k => ?_, funext fun k => ?_⟩
  · by_cases hk : k = l
    · exact Or.inr (hk ▸ hl)
    · exact Or.inl (by simp [Cmd.doWrite, Heap.write, Heap.singleton, hk])
  · by_cases hk : k = l <;> simp [Cmd.doWrite, Heap.write, Heap.union, hk]

theorem local_free (l : Loc) : Local (aExists fun w => l ↦sl w) (Cmd.doFree l) := by
  rintro _ h2 ⟨w, rfl⟩ hd
  have hl := frame_none hd
  refine ⟨fun k => Or.inl ?_, funext fun k => ?_⟩
  · by_cases hk : k = l <;> simp [Cmd.doFree, Heap.free, Heap.singleton, hk]
  · by_cases hk : k = l <;>
      simp [Cmd.doFree, Heap.free, Heap.union, Heap.singleton, hk, hl]

theorem hoare_write (l : Loc) (v : Val) :
    HoareTriple (aExists fun w => l ↦sl w) (Cmd.doWrite l v) (l ↦sl v) := by
  rintro _ ⟨w, rfl⟩
  funext k
  by_cases hk : k = l <;> simp [Cmd.doWrite, Heap.write, Heap.singleton, hk]

theorem hoare_free (l : Loc) :
    HoareTriple (aExists fun w => l ↦sl w) (Cmd.doFree l) emp := by
  rintro _ ⟨w, rfl⟩
  funext k
  by_cases hk : k = l <;> simp [Cmd.doFree, Heap.free, Heap.singleton, Heap.empty, hk]

theorem hoare_alloc (l : Loc) (v : Val) : HoareTriple emp (Cmd.alloc l v) (l ↦sl v) := by
  rintro _ rfl
  funext k
  by_cases hk : k = l <;> simp [Cmd.alloc, Heap.write, Heap.singleton, Heap.empty, hk]

/-- The frame rule fails without locality: `{emp} alloc l v {l ↦ v}` holds, but not
with the frame `l ↦ w`, since no heap has two disjoint cells at `l`. -/
theorem alloc_frame_fails (l : Loc) (v w : Val) :
    ¬ HoareTriple (emp ⋆ (l ↦sl w)) (Cmd.alloc l v) ((l ↦sl v) ⋆ (l ↦sl w)) := by
  intro ht
  obtain ⟨h1, h2, hd, _, rfl, rfl⟩ := ht _ (emp_star_left_bwd (l ↦sl w) _ rfl)
  rcases hd l with e | e <;> simp [Heap.singleton] at e

theorem not_local_alloc (l : Loc) (v : Val) : ¬ Local emp (Cmd.alloc l v) :=
  fun hl => alloc_frame_fails l v 0 (frame_rule _ (hoare_alloc l v) hl)

end ComputationalPaths.SeparationLogicDeep
