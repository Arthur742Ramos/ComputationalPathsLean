/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic

/-!
# Propositional resolution: soundness and refutation completeness

Atoms are natural numbers, a clause is a list of literals read as a disjunction,
and a valuation is a map `Nat → Bool`. Resolving on a literal removes every
occurrence of it from the first clause and every occurrence of its negation from
the second, so merging repeated literals needs no separate rule.

A derivation from a set of clauses is a tree whose leaves are clauses of the set
and whose inner nodes are resolution steps. A refutation is a derivation of the
empty clause. The set may be infinite.

## Main results

| Name                          | Statement                                                    |
|-------------------------------|--------------------------------------------------------------|
| `resolve_sound`               | A valuation satisfying two clauses satisfies their resolvent |
| `Derivation.sound`            | A derivable clause holds wherever the clause set does        |
| `Refutation.unsatisfiable`    | A clause set with a refutation is unsatisfiable              |
| `refutation_complete`         | An unsatisfiable clause set has a refutation                 |
| `unitPropagate_path_resolve`  | Unit propagation is resolution with a unit clause            |
| `Satisfies.of_subsumes`       | A clause implies every clause it subsumes                    |
| `twoAtomRefutation`           | A refutation of the four clauses on two atoms                |
| `threeClauses_no_refutation`  | Three of those four clauses have no refutation               |

`Path` is used for equalities between separately computed clauses and truth
values. A derivation is not a `Path`: resolution steps are not equalities.

## References

- Robinson, "A Machine-Oriented Logic Based on the Resolution Principle"
- Leitsch, "The Resolution Calculus"
-/

namespace ComputationalPaths
namespace Path
namespace Logic
namespace ResolutionPaths

universe u

/-! ## Literals and clauses -/

/-- A literal is a positive or negative atom. -/
inductive Literal : Type where
  | pos : Nat → Literal
  | neg : Nat → Literal
  deriving DecidableEq, Repr

/-- Negate a literal. -/
noncomputable def Literal.negate : Literal → Literal
  | pos n => neg n
  | neg n => pos n

@[simp] theorem Literal.negate_negate (l : Literal) :
    l.negate.negate = l := by
  cases l <;> simp [Literal.negate]

/-- A literal and its negation are complementary. -/
noncomputable def Literal.isComplementary (l₁ l₂ : Literal) : Prop :=
  l₁.negate = l₂

theorem Literal.complementary_symm (l : Literal) :
    l.isComplementary l.negate := by
  cases l <;> rfl

theorem Literal.complementary_comm (l₁ l₂ : Literal) :
    l₁.isComplementary l₂ → l₂.isComplementary l₁ := by
  intro h
  simp [isComplementary] at *
  rw [← h, negate_negate]

/-- The atom of a literal. -/
def Literal.atom : Literal → Nat
  | pos n => n
  | neg n => n

/-- A clause is a disjunction of literals, represented as a list. -/
abbrev Clause := List Literal

/-- The empty clause (⊥). -/
noncomputable def emptyClause : Clause := []

/-- A unit clause contains exactly one literal. -/
noncomputable def isUnitClause (c : Clause) : Prop := c.length = 1

/-- Clause size. -/
noncomputable def clauseSize (c : Clause) : Nat := c.length

/-! ## Truth values -/

/-- A valuation gives every atom a truth value. -/
abbrev Valuation := Nat → Bool

/-- The truth value of a literal. -/
def Literal.eval (v : Valuation) : Literal → Bool
  | pos n => v n
  | neg n => !v n

/-- Negating a literal flips its truth value. -/
noncomputable def Literal.eval_negate_path (v : Valuation) (l : Literal) :
    Path (l.negate.eval v) (!l.eval v) :=
  Path.ofEq (by cases l <;> simp [Literal.negate, Literal.eval])

/-- A valuation satisfies a clause when it makes one of its literals true. -/
def Satisfies (v : Valuation) (c : Clause) : Prop :=
  ∃ l ∈ c, l.eval v = true

/-- No valuation satisfies the empty clause. -/
theorem not_satisfies_empty (v : Valuation) : ¬ Satisfies v emptyClause := by
  rintro ⟨l, hl, _⟩
  simp [emptyClause] at hl

/-- A set of clauses, possibly infinite. -/
abbrev ClauseSet := Clause → Prop

/-- Some valuation satisfies every clause of the set. -/
def Satisfiable (S : ClauseSet) : Prop :=
  ∃ v : Valuation, ∀ c, S c → Satisfies v c

/-! ## The resolution rule -/

/-- Resolution on `l`: drop `l` from the first clause and `l.negate` from the
second, and join what is left. -/
noncomputable def resolve (c₁ c₂ : Clause) (l : Literal) : Clause :=
  (c₁.filter (· != l)) ++ (c₂.filter (· != l.negate))

/-- With the empty clause on the right, `l` is dropped from the first clause. -/
theorem resolve_empty_right (c : Clause) (l : Literal) :
    resolve c emptyClause l = c.filter (· != l) := by
  simp [resolve, emptyClause]

/-- With the empty clause on the left, `l.negate` is dropped from the second. -/
theorem resolve_empty_left (c : Clause) (l : Literal) :
    resolve emptyClause c l = c.filter (· != l.negate) := by
  simp [resolve, emptyClause]

/-- The literals of a resolvent are those of the first clause other than `l` and
those of the second other than `l.negate`. -/
theorem mem_resolve (c₁ c₂ : Clause) (l x : Literal) :
    x ∈ resolve c₁ c₂ l ↔ (x ∈ c₁ ∧ x ≠ l) ∨ (x ∈ c₂ ∧ x ≠ l.negate) := by
  simp [resolve, List.mem_append, List.mem_filter]

/-- Every literal of a resolvent comes from one of the two clauses. -/
theorem resolve_subset (c₁ c₂ : Clause) (l : Literal) (x : Literal)
    (hx : x ∈ resolve c₁ c₂ l) : x ∈ c₁ ∨ x ∈ c₂ := by
  simp [resolve, List.mem_append, List.mem_filter] at hx
  cases hx with
  | inl h => exact Or.inl h.1
  | inr h => exact Or.inr h.1

/-- The resolution rule is sound. -/
theorem resolve_sound {v : Valuation} {c₁ c₂ : Clause} (l : Literal)
    (h₁ : Satisfies v c₁) (h₂ : Satisfies v c₂) :
    Satisfies v (resolve c₁ c₂ l) := by
  obtain ⟨x, hx, hxv⟩ := h₁
  obtain ⟨y, hy, hyv⟩ := h₂
  by_cases hxl : x = l
  · refine ⟨y, (mem_resolve _ _ _ _).2 (Or.inr ⟨hy, ?_⟩), hyv⟩
    intro hyl
    have h := (Literal.eval_negate_path v l).toEq
    rw [← hyl, ← hxl, hxv, hyv] at h
    exact absurd h (by decide)
  · exact ⟨x, (mem_resolve _ _ _ _).2 (Or.inl ⟨hx, hxl⟩), hxv⟩

/-! ## Derivations and refutations -/

/-- Resolution derivations from a clause set. The two clauses of a step must
contain the literal resolved on and its negation. -/
inductive Derivation (S : ClauseSet) : Clause → Type where
  | input {c : Clause} : S c → Derivation S c
  | step {c₁ c₂ : Clause} (l : Literal) :
      Derivation S c₁ → Derivation S c₂ → l ∈ c₁ → l.negate ∈ c₂ →
      Derivation S (resolve c₁ c₂ l)

/-- A valuation that satisfies the clause set satisfies every derivable clause. -/
theorem Derivation.sound {S : ClauseSet} {v : Valuation}
    (hv : ∀ c, S c → Satisfies v c) {c : Clause} (d : Derivation S c) :
    Satisfies v c := by
  induction d with
  | input h => exact hv _ h
  | step l _ _ _ _ ih₁ ih₂ => exact resolve_sound l ih₁ ih₂

/-- A refutation of a clause set is a derivation of the empty clause from it. -/
abbrev Refutation (S : ClauseSet) : Type := Derivation S emptyClause

/-- A clause set that contains the empty clause is refuted without any step. -/
noncomputable def trivialRefutation {S : ClauseSet} (h : S emptyClause) : Refutation S :=
  .input h

/-- A clause set with a refutation is unsatisfiable. -/
theorem Refutation.unsatisfiable {S : ClauseSet} (r : Refutation S) :
    ¬ Satisfiable S := by
  rintro ⟨v, hv⟩
  exact not_satisfies_empty v (r.sound hv)

/-! ## Completeness

Atoms are given values in increasing order. Atom `n` is made true unless some
derivable clause on the atoms up to `n` would then be false. If a derivable
clause became false when `n` is made false as well, the two clauses would
resolve on `n` to a false derivable clause on smaller atoms. -/

/-- The valuation that agrees with `v` except that atom `n` gets value `b`. -/
def Valuation.set (v : Valuation) (n : Nat) (b : Bool) : Valuation :=
  fun m => if m = n then b else v m

/-- The clause has a derivation, its atoms are below `n`, and `v` makes it
false. -/
def Conflict (S : ClauseSet) (n : Nat) (v : Valuation) (c : Clause) : Prop :=
  Nonempty (Derivation S c) ∧ ∀ l ∈ c, l.atom < n ∧ l.eval v = false

open Classical in
/-- Values for the atoms below `n`, chosen one after the other. -/
noncomputable def partialModel (S : ClauseSet) : Nat → Valuation
  | 0 => fun _ => false
  | n + 1 => (partialModel S n).set n
      (decide (¬ ∃ c, Conflict S (n + 1) ((partialModel S n).set n true) c))

private theorem eval_congr {v w : Valuation} {l : Literal}
    (h : v l.atom = w l.atom) : l.eval v = l.eval w := by
  cases l <;> simp_all [Literal.eval, Literal.atom]

private theorem conflict_step {S : ClauseSet} {n : Nat} {v : Valuation}
    (hv : ∀ c, ¬ Conflict S n v c) {c d : Clause}
    (hc : Conflict S (n + 1) (v.set n false) c)
    (hd : Conflict S (n + 1) (v.set n true) d) : False := by
  -- a false literal on atom `n` is `pos n` in `c` and `neg n` in `d`
  have low : ∀ (b : Bool) (l : Literal), l.atom < n + 1 →
      l.eval (v.set n b) = false →
      (l.atom < n ∧ l.eval v = false) ∨
        l = (if b then Literal.neg n else Literal.pos n) := by
    intro b l hl he
    by_cases h : l.atom = n
    · right
      cases l <;> cases b <;> simp_all [Literal.eval, Literal.atom, Valuation.set]
    · left
      refine ⟨by omega, ?_⟩
      rw [← he]
      exact eval_congr (by simp [Valuation.set, h])
  obtain ⟨⟨dc⟩, hc⟩ := hc
  obtain ⟨⟨dd⟩, hd⟩ := hd
  by_cases h₁ : Literal.pos n ∈ c
  · by_cases h₂ : Literal.neg n ∈ d
    · refine hv _ ⟨⟨Derivation.step (.pos n) dc dd h₁ h₂⟩, ?_⟩
      intro l hl
      rcases (mem_resolve _ _ _ _).1 hl with ⟨hm, hne⟩ | ⟨hm, hne⟩
      · exact (low false l (hc l hm).1 (hc l hm).2).resolve_right (by simpa using hne)
      · exact (low true l (hd l hm).1 (hd l hm).2).resolve_right
          (by simpa [Literal.negate] using hne)
    · refine hv _ ⟨⟨dd⟩, fun l hl => ?_⟩
      exact (low true l (hd l hl).1 (hd l hl).2).resolve_right
        (fun h => h₂ (by simpa [h] using hl))
  · refine hv _ ⟨⟨dc⟩, fun l hl => ?_⟩
    exact (low false l (hc l hl).1 (hc l hl).2).resolve_right
      (fun h => h₁ (by simpa [h] using hl))

private theorem partialModel_no_conflict {S : ClauseSet}
    (hS : ¬ Nonempty (Refutation S)) :
    ∀ n c, ¬ Conflict S n (partialModel S n) c
  | 0, c => by
      rintro ⟨hd, hc⟩
      cases c with
      | nil => exact hS hd
      | cons l c => exact absurd (hc l (by simp)).1 (by omega)
  | n + 1, c => by
      intro h
      by_cases hex : ∃ d, Conflict S (n + 1) ((partialModel S n).set n true) d
      · obtain ⟨d, hd⟩ := hex
        have hval : partialModel S (n + 1) = (partialModel S n).set n false := by
          simp only [partialModel]
          congr 1
          simpa using ⟨d, hd⟩
        rw [hval] at h
        exact conflict_step (partialModel_no_conflict hS n) h hd
      · have hval : partialModel S (n + 1) = (partialModel S n).set n true := by
          simp only [partialModel]
          congr 1
          simpa using hex
        rw [hval] at h
        exact hex ⟨c, h⟩

private theorem partialModel_stable (S : ClauseSet) (m k : Nat) :
    partialModel S (m + 1 + k) m = partialModel S (m + 1) m := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [← ih]
      show (partialModel S (m + 1 + k)).set (m + 1 + k) _ m = _
      simp only [Valuation.set]
      rw [if_neg (by omega)]

private theorem exists_atom_bound (c : Clause) : ∃ n, ∀ l ∈ c, l.atom < n := by
  induction c with
  | nil => exact ⟨0, by simp⟩
  | cons l c ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨n + l.atom + 1, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := hn x hx
        omega

/-- Refutation completeness: an unsatisfiable clause set, finite or not, has a
refutation. -/
theorem refutation_complete {S : ClauseSet} (hS : ¬ Satisfiable S) :
    Nonempty (Refutation S) := by
  refine Classical.byContradiction fun hr => hS ?_
  refine ⟨fun m => partialModel S (m + 1) m, fun c hc => ?_⟩
  refine Classical.byContradiction fun hsat => ?_
  obtain ⟨n, hn⟩ := exists_atom_bound c
  refine partialModel_no_conflict hr n c ⟨⟨.input hc⟩, fun l hl => ⟨hn l hl, ?_⟩⟩
  have hfalse : l.eval (fun m => partialModel S (m + 1) m) = false := by
    cases he : l.eval (fun m => partialModel S (m + 1) m) with
    | false => rfl
    | true => exact absurd ⟨l, hl, he⟩ hsat
  rw [← hfalse]
  apply eval_congr
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (hn l hl)
  have hk' : n = l.atom + 1 + k := by omega
  rw [hk']
  exact partialModel_stable S l.atom k

/-- A clause set has a refutation exactly when it is unsatisfiable. -/
theorem refutation_iff_unsatisfiable (S : ClauseSet) :
    Nonempty (Refutation S) ↔ ¬ Satisfiable S :=
  ⟨fun ⟨r⟩ => r.unsatisfiable, refutation_complete⟩

/-! ## Unit propagation -/

/-- Unit propagation of `l` in one clause: drop the literal `l.negate`, which is
false once `l` is true. Solvers also delete the clauses that contain `l`; that
second rule is not part of this function. -/
noncomputable def unitPropagate (c : Clause) (l : Literal) : Clause :=
  c.filter (· != l.negate)

/-- Unit propagation is resolution with the unit clause `[l]`. -/
noncomputable def unitPropagate_path_resolve (c : Clause) (l : Literal) :
    Path (unitPropagate c l) (resolve [l] c l) :=
  Path.ofEq (by simp [unitPropagate, resolve])

/-- Where `l` is true, a clause and its unit propagation by `l` have the same
truth value. -/
theorem satisfies_unitPropagate_iff {v : Valuation} {l : Literal}
    (hl : l.eval v = true) (c : Clause) :
    Satisfies v (unitPropagate c l) ↔ Satisfies v c := by
  constructor
  · rintro ⟨x, hx, hxv⟩
    exact ⟨x, (List.mem_filter.1 hx).1, hxv⟩
  · intro h
    rw [(unitPropagate_path_resolve c l).toEq]
    exact resolve_sound l ⟨l, by simp, hl⟩ h

/-- Unit propagation does not increase clause size. -/
theorem unit_propagation_shortens (c : Clause) (l : Literal) :
    (unitPropagate c l).length ≤ c.length :=
  List.length_filter_le _ c

/-- Unit propagation preserves membership of unaffected literals. -/
theorem unit_propagation_preserves (c : Clause) (l x : Literal)
    (hx : x ∈ c) (hneq : x ≠ l.negate) :
    x ∈ unitPropagate c l := by
  simp [unitPropagate, List.mem_filter]
  exact ⟨hx, hneq⟩

/-- Unit propagation of the empty clause is empty. -/
theorem unit_propagation_empty (l : Literal) :
    unitPropagate emptyClause l = emptyClause := by
  simp [unitPropagate, emptyClause]

/-- Two unit propagations are one pass that drops both negated literals. -/
theorem unit_propagation_compose (c : Clause) (l₁ l₂ : Literal) :
    unitPropagate (unitPropagate c l₁) l₂ =
      c.filter (fun x => x != l₁.negate && x != l₂.negate) := by
  simp [unitPropagate, List.filter_filter, Bool.and_comm]

/-! ## Subsumption -/

/-- Subsumption: every literal of the first clause is in the second. -/
noncomputable def subsumes (c₁ c₂ : Clause) : Prop :=
  ∀ l : Literal, l ∈ c₁ → l ∈ c₂

/-- Subsumption is reflexive. -/
theorem subsumes_refl (c : Clause) : subsumes c c :=
  fun _ h => h

/-- Subsumption is transitive. -/
theorem subsumes_trans (c₁ c₂ c₃ : Clause)
    (h₁ : subsumes c₁ c₂) (h₂ : subsumes c₂ c₃) : subsumes c₁ c₃ :=
  fun l hl => h₂ l (h₁ l hl)

/-- The empty clause subsumes every clause. -/
theorem empty_subsumes_all (c : Clause) : subsumes emptyClause c := by
  intro l hl
  simp [emptyClause] at hl

/-- A clause implies every clause it subsumes. -/
theorem Satisfies.of_subsumes {v : Valuation} {c₁ c₂ : Clause}
    (h : Satisfies v c₁) (hs : subsumes c₁ c₂) : Satisfies v c₂ := by
  obtain ⟨l, hl, hv⟩ := h
  exact ⟨l, hs l hl, hv⟩

/-! ## Paths between clauses

These are the general laws of `congrArg` and `transport`, stated for clauses. They
say nothing about resolution. -/

/-- An equality of clauses can be followed by a subsumption. -/
theorem subsumes_congrArg (c₁ c₂ c₃ : Clause)
    (p : Path c₁ c₂) (h : subsumes c₂ c₃) :
    subsumes c₁ c₃ := by
  cases p with | mk _ proof => cases proof; exact h

/-- Reflexivity at the image of a path under unit propagation. -/
theorem congrArg_unit_prop (c₁ c₂ : Clause) (l : Literal)
    (p : Path c₁ c₂) :
    Path.congrArg (fun c => unitPropagate c l) p =
      Path.congrArg (fun c => unitPropagate c l) p := rfl

/-- `congrArg` distributes over `trans`. -/
theorem congrArg_trans_clause (f : Clause → Clause)
    (c₁ c₂ c₃ : Clause) (p : Path c₁ c₂) (q : Path c₂ c₃) :
    Path.congrArg f (Path.trans p q) =
      Path.trans (Path.congrArg f p) (Path.congrArg f q) := by simp

/-- `congrArg` commutes with `symm`. -/
theorem congrArg_symm_clause (f : Clause → Clause)
    (c₁ c₂ : Clause) (p : Path c₁ c₂) :
    Path.congrArg f (Path.symm p) =
      Path.symm (Path.congrArg f p) := by simp

/-- Transport along the reflexive path is the identity. -/
theorem transport_clause_refl (P : Clause → Type u) (c : Clause) (x : P c) :
    Path.transport (D := P) (Path.refl c) x = x := rfl

/-- Transport along a composite is the composite of the transports. -/
theorem transport_clause_trans (P : Clause → Type u)
    (c₁ c₂ c₃ : Clause) (p : Path c₁ c₂) (q : Path c₂ c₃) (x : P c₁) :
    Path.transport (D := P) (Path.trans p q) x =
      Path.transport (D := P) q (Path.transport (D := P) p x) := by
  cases p with
  | mk _ proof₁ =>
    cases proof₁
    cases q with
    | mk _ proof₂ =>
      cases proof₂
      rfl

/-! ## An example on two atoms -/

/-- `p ∨ q`, `¬p ∨ q`, `p ∨ ¬q`, with `p` and `q` the atoms `0` and `1`. -/
def threeClauses : ClauseSet := fun c =>
  c ∈ [[Literal.pos 0, .pos 1], [.neg 0, .pos 1], [.pos 0, .neg 1]]

/-- The three clauses together with `¬p ∨ ¬q`. -/
def fourClauses : ClauseSet := fun c =>
  threeClauses c ∨ c = [Literal.neg 0, .neg 1]

/-- The two resolvents on `p` contain `q` and `¬q` twice each, and one more step
gives the empty clause. -/
noncomputable def twoAtom_resolvent_path :
    Path
      (resolve
        (resolve [.pos 0, .pos 1] [.neg 0, .pos 1] (.pos 0))
        (resolve [.pos 0, .neg 1] [.neg 0, .neg 1] (.pos 0))
        (.pos 1))
      emptyClause :=
  Path.ofEq (by decide)

/-- The four clauses are refuted in three steps. -/
noncomputable def twoAtomRefutation : Refutation fourClauses :=
  Path.transport (D := Derivation fourClauses) twoAtom_resolvent_path
    (.step (.pos 1)
      (.step (.pos 0) (.input (Or.inl (by simp [threeClauses])))
        (.input (Or.inl (by simp [threeClauses]))) (by decide) (by decide))
      (.step (.pos 0) (.input (Or.inl (by simp [threeClauses])))
        (.input (Or.inr rfl)) (by decide) (by decide))
      (by decide) (by decide))

/-- The first three clauses hold where both atoms are true, so they have no
refutation. -/
theorem threeClauses_no_refutation : ¬ Nonempty (Refutation threeClauses) := by
  rintro ⟨r⟩
  refine r.unsatisfiable ⟨fun _ => true, fun c hc => ?_⟩
  simp only [threeClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨.pos 0, by simp, rfl⟩
  · exact ⟨.pos 1, by simp, rfl⟩
  · exact ⟨.pos 0, by simp, rfl⟩

end ResolutionPaths
end Logic
end Path
end ComputationalPaths
