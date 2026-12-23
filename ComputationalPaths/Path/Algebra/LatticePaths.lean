/-
# The shorter and the longer of two paths

Paths with the same ends are compared by the number of steps in their traces. This is a
total preorder. `pathMeet` picks the shorter of two paths and `pathJoin` the longer one.

## Main results

- the preorder and its interaction with `trans`, `symm` and `congrArg`
- `pathMeet` and `pathJoin` are idempotent and satisfy the absorption laws
- `congrArg_pathMeet`, `congrArg_pathJoin`, `symm_pathMeet`, `symm_pathJoin`: `congrArg f` and
  `symm` keep both operations
- `pathMeet_not_comm`, `pathJoin_not_comm`: the operations aren't commutative, since two different
  paths can have the same length. So this is no lattice in the usual sense
- `trans_symm_cancel`, `symm_trans_cancel`: a loop and its inverse compose to the equation of
  the empty path. These are inverse laws, not laws for complements in a lattice
-/

import ComputationalPaths.Path.Basic

namespace ComputationalPaths.Path.Algebra.LatticePaths

open ComputationalPaths.Path

universe u v

variable {A : Type u} {B : Type v}

/-! ## Step-count preorder -/

/-- Step-count ordering. -/
noncomputable def stepCountLe {a b : A} (p q : Path a b) : Prop :=
  p.steps.length ≤ q.steps.length

theorem stepCountLe_refl {a b : A} (p : Path a b) :
    stepCountLe p p :=
  Nat.le_refl _

theorem stepCountLe_trans {a b : A} {p q r : Path a b}
    (hpq : stepCountLe p q) (hqr : stepCountLe q r) :
    stepCountLe p r :=
  Nat.le_trans hpq hqr

theorem stepCountLe_antisymm {a b : A} {p q : Path a b}
    (h1 : stepCountLe p q) (h2 : stepCountLe q p) :
    p.steps.length = q.steps.length :=
  Nat.le_antisymm h1 h2

/-- refl is the minimum in step-count. -/
theorem refl_minimal {a : A} (p : Path a a) :
    stepCountLe (Path.refl a) p :=
  Nat.zero_le _

/-- `trans` is monotone in step-count. -/
theorem trans_stepCount_mono {a b c : A}
    {p₁ p₂ : Path a b} {q₁ q₂ : Path b c}
    (hp : stepCountLe p₁ p₂) (hq : stepCountLe q₁ q₂) :
    stepCountLe (Path.trans p₁ q₁) (Path.trans p₂ q₂) := by
  simp [stepCountLe, Path.trans]
  exact Nat.add_le_add hp hq

/-- `symm` preserves step count exactly. -/
theorem symm_stepCount {a b : A} (p : Path a b) :
    (Path.symm p).steps.length = p.steps.length := by
  simp

/-- `congrArg` preserves step count exactly. -/
theorem congrArg_stepCount (f : A → B) {a b : A} (p : Path a b) :
    (Path.congrArg f p).steps.length = p.steps.length := by
  simp

/-! ## Proof-level meet/join -/

/-- Meet: pick the shorter trace. -/
noncomputable def pathMeet {a b : A} (p q : Path a b) : Path a b :=
  if p.steps.length ≤ q.steps.length then p else q

/-- Join: pick the longer trace. -/
noncomputable def pathJoin {a b : A} (p q : Path a b) : Path a b :=
  if p.steps.length ≤ q.steps.length then q else p

theorem pathMeet_idem {a b : A} (p : Path a b) :
    pathMeet p p = p := by
  simp [pathMeet]

theorem pathJoin_idem {a b : A} (p : Path a b) :
    pathJoin p p = p := by
  simp [pathJoin]

/-- Two different loops of the same length: `pathMeet` picks the first one in both orders. -/
theorem pathMeet_not_comm : ∃ p q : Path true true, pathMeet p q ≠ pathMeet q p := by
  refine ⟨⟨[⟨true, true, rfl⟩], rfl⟩, ⟨[⟨false, false, rfl⟩], rfl⟩, fun h => ?_⟩
  have h1 := _root_.congrArg Path.steps h
  simp [pathMeet] at h1

/-- Two different loops of the same length: `pathJoin` picks the second one in both orders. -/
theorem pathJoin_not_comm : ∃ p q : Path true true, pathJoin p q ≠ pathJoin q p := by
  refine ⟨⟨[⟨true, true, rfl⟩], rfl⟩, ⟨[⟨false, false, rfl⟩], rfl⟩, fun h => ?_⟩
  have h1 := _root_.congrArg Path.steps h
  simp [pathJoin] at h1

/-- Meet agrees at proof level (UIP). -/
theorem pathMeet_toEq {a b : A} (p q : Path a b) :
    (pathMeet p q).toEq = p.toEq := by
  cases p with | mk sp pp =>
  cases q with | mk sq pq =>
  cases pp; cases pq; rfl

/-- Join agrees at proof level (UIP). -/
theorem pathJoin_toEq {a b : A} (p q : Path a b) :
    (pathJoin p q).toEq = p.toEq := by
  cases p with | mk sp pp =>
  cases q with | mk sq pq =>
  cases pp; cases pq; rfl

/-! ## Absorption laws -/

/-- meet p (join p q) = p. -/
theorem pathMeet_pathJoin_absorb {a b : A} (p q : Path a b) :
    pathMeet p (pathJoin p q) = p := by
  unfold pathMeet pathJoin
  split <;> simp_all <;> split <;> simp_all <;> omega

/-- join p (meet p q) = p. -/
theorem pathJoin_pathMeet_absorb {a b : A} (p q : Path a b) :
    pathJoin p (pathMeet p q) = p := by
  unfold pathJoin pathMeet
  split <;> simp_all <;> split <;> simp_all <;> omega

/-! ## Transport through lattice operations -/

theorem transport_pathMeet {D : A → Sort v} {a b : A}
    (p q : Path a b) (x : D a) :
    Path.transport (pathMeet p q) x = Path.transport p x := by
  cases p with | mk sp pp =>
  cases q with | mk sq pq =>
  cases pp; cases pq; rfl

theorem transport_pathJoin {D : A → Sort v} {a b : A}
    (p q : Path a b) (x : D a) :
    Path.transport (pathJoin p q) x = Path.transport p x := by
  cases p with | mk sp pp =>
  cases q with | mk sq pq =>
  cases pp; cases pq; rfl

/-! ## congrArg through lattice operations -/

/-- `congrArg f` keeps the shorter path. -/
theorem congrArg_pathMeet (f : A → B) {a b : A} (p q : Path a b) :
    Path.congrArg f (pathMeet p q) = pathMeet (Path.congrArg f p) (Path.congrArg f q) := by
  unfold pathMeet
  rw [congrArg_stepCount, congrArg_stepCount]
  split <;> rfl

/-- `congrArg f` keeps the longer path. -/
theorem congrArg_pathJoin (f : A → B) {a b : A} (p q : Path a b) :
    Path.congrArg f (pathJoin p q) = pathJoin (Path.congrArg f p) (Path.congrArg f q) := by
  unfold pathJoin
  rw [congrArg_stepCount, congrArg_stepCount]
  split <;> rfl

/-- The equation of `congrArg f (pathMeet p q)` is the one of `congrArg f p`. -/
theorem congrArg_pathMeet_toEq (f : A → B) {a b : A}
    (p q : Path a b) :
    (Path.congrArg f (pathMeet p q)).toEq =
    (Path.congrArg f p).toEq := by
  cases p with | mk sp pp =>
  cases q with | mk sq pq =>
  cases pp; cases pq; rfl

/-- The equation of `congrArg f (pathJoin p q)` is the one of `congrArg f p`. -/
theorem congrArg_pathJoin_toEq (f : A → B) {a b : A}
    (p q : Path a b) :
    (Path.congrArg f (pathJoin p q)).toEq =
    (Path.congrArg f p).toEq := by
  cases p with | mk sp pp =>
  cases q with | mk sq pq =>
  cases pp; cases pq; rfl

/-! ## symm through lattice operations -/

/-- `symm` keeps the shorter path. -/
theorem symm_pathMeet {a b : A} (p q : Path a b) :
    Path.symm (pathMeet p q) = pathMeet (Path.symm p) (Path.symm q) := by
  unfold pathMeet
  rw [symm_stepCount, symm_stepCount]
  split <;> rfl

/-- `symm` keeps the longer path. -/
theorem symm_pathJoin {a b : A} (p q : Path a b) :
    Path.symm (pathJoin p q) = pathJoin (Path.symm p) (Path.symm q) := by
  unfold pathJoin
  rw [symm_stepCount, symm_stepCount]
  split <;> rfl

theorem symm_pathMeet_toEq {a b : A} (p q : Path a b) :
    (Path.symm (pathMeet p q)).toEq =
    (Path.symm p).toEq := by
  cases p with | mk sp pp =>
  cases q with | mk sq pq =>
  cases pp; cases pq; rfl

theorem symm_pathJoin_toEq {a b : A} (p q : Path a b) :
    (Path.symm (pathJoin p q)).toEq =
    (Path.symm p).toEq := by
  cases p with | mk sp pp =>
  cases q with | mk sq pq =>
  cases pp; cases pq; rfl

/-! ## Inverse laws for loops -/

/-- For a loop, `trans p (symm p)` has the equation of the empty path. -/
theorem trans_symm_cancel {a : A} (p : Path a a) :
    (Path.trans p (Path.symm p)).toEq = (Path.refl a).toEq := by
  simp

/-- For a loop, `trans (symm p) p` has the equation of the empty path. -/
theorem symm_trans_cancel {a : A} (p : Path a a) :
    (Path.trans (Path.symm p) p).toEq = (Path.refl a).toEq := by
  simp

end ComputationalPaths.Path.Algebra.LatticePaths
