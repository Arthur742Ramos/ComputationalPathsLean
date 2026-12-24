/-
  ComputationalPaths / Path / Algebra / UnificationDeep.lean

  Syntactic first-order unification: the Martelli-Montanari rules.

  * The rules delete, decompose, orient and eliminate act on any equation of a
    problem, and each of them, and so each sequence of them, keeps the set of
    unifiers.
  * A problem in solved form has a most general unifier, read off from its
    equations.
  * Two failure rules are justified: clashing head symbols and the occurs check.
  * Ground terms have a unifier exactly when they are equal.

  Not proved: that the rules terminate, and hence that every solvable problem has
  a most general unifier.
-/
import ComputationalPaths.Path.Basic

/-!
# First-order unification rules

Terms `Tm`, substitutions and the Martelli-Montanari rules `MMStep`.

- Each rule, and each `MMPath`, preserves the set of unifiers (`MMPath.solutionEquiv`).
- A solved problem has a most general unifier (`solvedSubst_mgu`, `MMPath.mgu`).
- Failure: `const_app_no_unifier`, `const_const_no_unifier` and `occurs_no_unifier`.

Termination of the rules, and so existence of most general unifiers for every solvable
problem, is not proved.
-/

namespace UnificationDeep

open ComputationalPaths

-- ============================================================
-- §1  Terms
-- ============================================================

inductive Tm where
  | var   : Nat → Tm
  | const : String → Tm
  | app   : Tm → Tm → Tm
deriving DecidableEq, Repr

def Tm.size : Tm → Nat
  | .var _    => 1
  | .const _  => 1
  | .app l r  => 1 + l.size + r.size

theorem Tm.size_pos (t : Tm) : t.size > 0 := by
  cases t <;> simp [Tm.size] <;> omega

/-- Whether the variable `x` occurs in a term. -/
def Tm.occurs (x : Nat) : Tm → Bool
  | .var n    => n == x
  | .const _  => false
  | .app l r  => l.occurs x || r.occurs x

def Tm.isGround : Tm → Bool
  | .var _    => false
  | .const _  => true
  | .app l r  => l.isGround && r.isGround

theorem Tm.ground_no_occurs (t : Tm) (x : Nat)
    (hg : t.isGround = true) : t.occurs x = false := by
  induction t with
  | var n => simp [Tm.isGround] at hg
  | const _ => rfl
  | app l r ihl ihr =>
    simp [Tm.isGround, Bool.and_eq_true] at hg
    simp [Tm.occurs, ihl hg.1, ihr hg.2]

-- ============================================================
-- §2  Substitutions
-- ============================================================

def Subst := Nat → Tm

def Subst.id : Subst := Tm.var

def applyS (σ : Subst) : Tm → Tm
  | .var n    => σ n
  | .const c  => .const c
  | .app l r  => .app (applyS σ l) (applyS σ r)

/-- A substitution that fixes every variable of `t` fixes `t`. -/
theorem applyS_of_fixes (σ : Subst) (t : Tm)
    (h : ∀ x, t.occurs x = true → σ x = .var x) : applyS σ t = t := by
  induction t with
  | var n => exact h n (by simp [Tm.occurs])
  | const _ => rfl
  | app l r ihl ihr =>
    have hl := ihl fun x hx => h x (by simp [Tm.occurs, hx])
    have hr := ihr fun x hx => h x (by simp [Tm.occurs, hx])
    simp [applyS, hl, hr]

/-- The identity substitution changes no term. -/
noncomputable def applyS_id (t : Tm) : Path (applyS Subst.id t) t :=
  Path.stepChain (applyS_of_fixes _ t fun _ _ => rfl)

/-- A ground term is changed by no substitution. -/
noncomputable def applyS_ground (σ : Subst) {t : Tm} (ht : t.isGround = true) :
    Path (applyS σ t) t :=
  Path.stepChain <| applyS_of_fixes σ t fun x hx => by
    rw [Tm.ground_no_occurs t x ht] at hx
    cases hx

/-- Composition: first `τ`, then `σ`. -/
def Subst.comp (σ τ : Subst) : Subst :=
  fun n => applyS σ (τ n)

/-- Applying a composite is applying one substitution after the other. -/
noncomputable def applyS_comp (σ τ : Subst) (u : Tm) :
    Path (applyS (Subst.comp σ τ) u) (applyS σ (applyS τ u)) :=
  Path.stepChain <| by
    induction u with
    | var _ => rfl
    | const _ => rfl
    | app l r ihl ihr => simp [applyS, ihl, ihr]

/-- The substitution `x ↦ t`. -/
def Subst.single (x : Nat) (t : Tm) : Subst :=
  fun n => if n = x then t else .var n

theorem Subst.single_hit (x : Nat) (t : Tm) :
    Subst.single x t x = t := by simp [Subst.single]

theorem Subst.single_miss (x y : Nat) (t : Tm) (h : y ≠ x) :
    Subst.single x t y = .var y := by
  simp [Subst.single, h]

/-- A substitution that unifies `x` with `t` cannot see whether `x` was first
replaced by `t`. -/
noncomputable def applyS_single_of_unifies (σ : Subst) (x : Nat) (t : Tm)
    (h : applyS σ (.var x) = applyS σ t) (u : Tm) :
    Path (applyS σ (applyS (Subst.single x t) u)) (applyS σ u) :=
  Path.stepChain <| by
    induction u with
    | var n =>
      by_cases hn : n = x
      · subst hn
        simp only [applyS, Subst.single_hit]
        exact h.symm
      · simp only [applyS, Subst.single_miss x n t hn]
    | const _ => rfl
    | app l r ihl ihr => simp [applyS, ihl, ihr]

/-- `σ` is more general than `τ`: `τ` factors through `σ`. -/
def Subst.moreGeneral (σ τ : Subst) : Prop :=
  ∃ ρ : Subst, ∀ n, τ n = applyS ρ (σ n)

theorem Subst.moreGeneral_refl (σ : Subst) :
    Subst.moreGeneral σ σ :=
  ⟨Subst.id, fun n => (applyS_id (σ n)).toEq.symm⟩

theorem Subst.moreGeneral_trans {σ τ υ : Subst}
    (h₁ : Subst.moreGeneral σ τ) (h₂ : Subst.moreGeneral τ υ) :
    Subst.moreGeneral σ υ := by
  obtain ⟨ρ₁, h₁⟩ := h₁
  obtain ⟨ρ₂, h₂⟩ := h₂
  refine ⟨Subst.comp ρ₂ ρ₁, fun n => ?_⟩
  rw [h₂ n, h₁ n]
  exact (applyS_comp ρ₂ ρ₁ (σ n)).toEq.symm

-- ============================================================
-- §3  Unification problems
-- ============================================================

structure UEq where
  lhs : Tm
  rhs : Tm
deriving DecidableEq, Repr

abbrev UProblem := List UEq

def UEq.unifiedBy (e : UEq) (σ : Subst) : Prop :=
  applyS σ e.lhs = applyS σ e.rhs

def UProblem.unifiedBy (P : UProblem) (σ : Subst) : Prop :=
  ∀ e, e ∈ P → e.unifiedBy σ

theorem UProblem.unifiedBy_cons (e : UEq) (P : UProblem) (σ : Subst) :
    UProblem.unifiedBy (e :: P) σ ↔ e.unifiedBy σ ∧ UProblem.unifiedBy P σ :=
  List.forall_mem_cons

theorem UProblem.unifiedBy_append (P Q : UProblem) (σ : Subst) :
    UProblem.unifiedBy (P ++ Q) σ ↔
      UProblem.unifiedBy P σ ∧ UProblem.unifiedBy Q σ :=
  List.forall_mem_append

/-- Apply a substitution to both sides of an equation. -/
def UEq.subst (τ : Subst) (e : UEq) : UEq :=
  ⟨applyS τ e.lhs, applyS τ e.rhs⟩

/-- Whether the variable `x` occurs on either side. -/
def UEq.mentions (x : Nat) (e : UEq) : Bool :=
  e.lhs.occurs x || e.rhs.occurs x

/-- Two problems with the same unifiers. -/
def solutionEquiv (P Q : UProblem) : Prop :=
  ∀ σ : Subst, P.unifiedBy σ ↔ Q.unifiedBy σ

theorem solutionEquiv_refl (P : UProblem) : solutionEquiv P P :=
  fun _ => Iff.rfl

theorem solutionEquiv_symm {P Q : UProblem}
    (h : solutionEquiv P Q) : solutionEquiv Q P :=
  fun σ => (h σ).symm

theorem solutionEquiv_trans {P Q R : UProblem}
    (hpq : solutionEquiv P Q) (hqr : solutionEquiv Q R) :
    solutionEquiv P R :=
  fun σ => Iff.trans (hpq σ) (hqr σ)

/-- Equivalent problems stay equivalent behind the same equations. -/
theorem solutionEquiv_append_left (pre : UProblem) {P Q : UProblem}
    (h : solutionEquiv P Q) : solutionEquiv (pre ++ P) (pre ++ Q) := by
  intro σ
  rw [UProblem.unifiedBy_append, UProblem.unifiedBy_append, h σ]

-- ============================================================
-- §4  Martelli-Montanari rules
-- ============================================================

/-- One rule application, at any position of the problem. -/
inductive MMStep : UProblem → UProblem → Type where
  | delete (pre post : UProblem) (t : Tm) :
      MMStep (pre ++ ⟨t, t⟩ :: post) (pre ++ post)
  | decompose (pre post : UProblem) (l₁ l₂ r₁ r₂ : Tm) :
      MMStep (pre ++ ⟨.app l₁ r₁, .app l₂ r₂⟩ :: post)
             (pre ++ ⟨l₁, l₂⟩ :: ⟨r₁, r₂⟩ :: post)
  | orient (pre post : UProblem) (t : Tm) (x : Nat)
      (hNotVar : ∀ n, t ≠ .var n) :
      MMStep (pre ++ ⟨t, .var x⟩ :: post) (pre ++ ⟨.var x, t⟩ :: post)
  | eliminate (pre post : UProblem) (x : Nat) (t : Tm)
      (hOccurs : t.occurs x = false)
      (hUsed : (pre ++ post).any (UEq.mentions x) = true) :
      MMStep (pre ++ ⟨.var x, t⟩ :: post)
             (pre.map (UEq.subst (Subst.single x t)) ++
               ⟨.var x, t⟩ :: post.map (UEq.subst (Subst.single x t)))

inductive MMPath : UProblem → UProblem → Prop where
  | refl (P : UProblem) : MMPath P P
  | step {P Q R : UProblem} : MMStep P Q → MMPath Q R → MMPath P R

theorem MMPath.trans {P Q R : UProblem}
    (pq : MMPath P Q) (qr : MMPath Q R) : MMPath P R := by
  induction pq with
  | refl _ => exact qr
  | step s _ ih => exact MMPath.step s (ih qr)

theorem MMPath.single {P Q : UProblem} (s : MMStep P Q) : MMPath P Q :=
  MMPath.step s (MMPath.refl _)

-- ============================================================
-- §5  The rules keep the unifiers
-- ============================================================

theorem delete_preserves (t : Tm) (rest : UProblem) (σ : Subst)
    (h : UProblem.unifiedBy (⟨t, t⟩ :: rest) σ) :
    UProblem.unifiedBy rest σ :=
  ((UProblem.unifiedBy_cons _ _ _).mp h).2

theorem delete_reverse (t : Tm) (rest : UProblem) (σ : Subst)
    (h : UProblem.unifiedBy rest σ) :
    UProblem.unifiedBy (⟨t, t⟩ :: rest) σ :=
  (UProblem.unifiedBy_cons _ _ _).mpr ⟨_root_.rfl, h⟩

theorem delete_equiv (t : Tm) (rest : UProblem) :
    solutionEquiv (⟨t, t⟩ :: rest) rest :=
  fun σ => ⟨delete_preserves t rest σ, delete_reverse t rest σ⟩

theorem decompose_fwd (l₁ l₂ r₁ r₂ : Tm) (rest : UProblem) (σ : Subst)
    (h : UProblem.unifiedBy (⟨.app l₁ r₁, .app l₂ r₂⟩ :: rest) σ) :
    UProblem.unifiedBy (⟨l₁, l₂⟩ :: ⟨r₁, r₂⟩ :: rest) σ := by
  simp only [UProblem.unifiedBy_cons, UEq.unifiedBy, applyS, Tm.app.injEq] at h ⊢
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem decompose_bwd (l₁ l₂ r₁ r₂ : Tm) (rest : UProblem) (σ : Subst)
    (h : UProblem.unifiedBy (⟨l₁, l₂⟩ :: ⟨r₁, r₂⟩ :: rest) σ) :
    UProblem.unifiedBy (⟨.app l₁ r₁, .app l₂ r₂⟩ :: rest) σ := by
  simp only [UProblem.unifiedBy_cons, UEq.unifiedBy, applyS, Tm.app.injEq] at h ⊢
  exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

theorem orient_preserves (t : Tm) (x : Nat) (rest : UProblem) (σ : Subst)
    (h : UProblem.unifiedBy (⟨t, .var x⟩ :: rest) σ) :
    UProblem.unifiedBy (⟨.var x, t⟩ :: rest) σ := by
  rw [UProblem.unifiedBy_cons] at h ⊢
  exact ⟨_root_.Eq.symm h.1, h.2⟩

theorem orient_reverse (t : Tm) (x : Nat) (rest : UProblem) (σ : Subst)
    (h : UProblem.unifiedBy (⟨.var x, t⟩ :: rest) σ) :
    UProblem.unifiedBy (⟨t, .var x⟩ :: rest) σ := by
  rw [UProblem.unifiedBy_cons] at h ⊢
  exact ⟨_root_.Eq.symm h.1, h.2⟩

/-- Under a unifier of `x = t`, substituting `t` for `x` in other equations
changes nothing. -/
theorem unifiedBy_map_single (σ : Subst) (x : Nat) (t : Tm)
    (h : applyS σ (.var x) = applyS σ t) (P : UProblem) :
    UProblem.unifiedBy (P.map (UEq.subst (Subst.single x t))) σ ↔
      UProblem.unifiedBy P σ := by
  have key : ∀ e : UEq, (e.subst (Subst.single x t)).unifiedBy σ ↔ e.unifiedBy σ := by
    intro e
    simp only [UEq.unifiedBy, UEq.subst,
      (applyS_single_of_unifies σ x t h _).toEq]
  simp only [UProblem.unifiedBy, List.forall_mem_map, key]

theorem eliminate_equiv (pre post : UProblem) (x : Nat) (t : Tm) :
    solutionEquiv (pre ++ ⟨.var x, t⟩ :: post)
      (pre.map (UEq.subst (Subst.single x t)) ++
        ⟨.var x, t⟩ :: post.map (UEq.subst (Subst.single x t))) := by
  intro σ
  simp only [UProblem.unifiedBy_append, UProblem.unifiedBy_cons]
  constructor
  · rintro ⟨hpre, hx, hpost⟩
    exact ⟨(unifiedBy_map_single σ x t hx _).mpr hpre, hx,
      (unifiedBy_map_single σ x t hx _).mpr hpost⟩
  · rintro ⟨hpre, hx, hpost⟩
    exact ⟨(unifiedBy_map_single σ x t hx _).mp hpre, hx,
      (unifiedBy_map_single σ x t hx _).mp hpost⟩

/-- A rule application keeps the unifiers. -/
theorem MMStep.solutionEquiv {P Q : UProblem} (s : MMStep P Q) :
    UnificationDeep.solutionEquiv P Q := by
  cases s with
  | delete pre post t =>
    exact solutionEquiv_append_left pre (delete_equiv t post)
  | decompose pre post l₁ l₂ r₁ r₂ =>
    exact solutionEquiv_append_left pre fun σ =>
      ⟨decompose_fwd l₁ l₂ r₁ r₂ post σ, decompose_bwd l₁ l₂ r₁ r₂ post σ⟩
  | orient pre post t x _ =>
    exact solutionEquiv_append_left pre fun σ =>
      ⟨orient_preserves t x post σ, orient_reverse t x post σ⟩
  | eliminate pre post x t _ _ => exact eliminate_equiv pre post x t

/-- A sequence of rule applications keeps the unifiers. -/
theorem MMPath.solutionEquiv {P Q : UProblem} (p : MMPath P Q) :
    UnificationDeep.solutionEquiv P Q := by
  induction p with
  | refl P => exact solutionEquiv_refl P
  | step s _ ih => exact solutionEquiv_trans s.solutionEquiv ih

-- ============================================================
-- §6  Solved form and most general unifiers
-- ============================================================

/-- Solved form: the left sides are distinct variables, and none of these
variables occurs on a right side. -/
structure UProblem.Solved (P : UProblem) : Prop where
  lhs_var : ∀ e, e ∈ P → ∃ x, e.lhs = .var x
  distinct : (P.map UEq.lhs).Nodup
  fresh : ∀ e, e ∈ P → ∀ f, f ∈ P → ∀ x, e.lhs = .var x → f.rhs.occurs x = false

/-- The substitution read off from the equations. -/
def solvedSubst : UProblem → Subst
  | [], n => .var n
  | e :: rest, n => if e.lhs = .var n then e.rhs else solvedSubst rest n

theorem solvedSubst_of_not_lhs (P : UProblem) (n : Nat)
    (h : ∀ e, e ∈ P → e.lhs ≠ .var n) : solvedSubst P n = .var n := by
  induction P with
  | nil => rfl
  | cons e rest ih =>
    rw [solvedSubst, if_neg (h e List.mem_cons_self)]
    exact ih fun f hf => h f (List.mem_cons_of_mem _ hf)

theorem solvedSubst_of_mem (P : UProblem) (hd : (P.map UEq.lhs).Nodup)
    (e : UEq) (he : e ∈ P) (n : Nat) (hn : e.lhs = .var n) :
    solvedSubst P n = e.rhs := by
  induction P with
  | nil => cases he
  | cons f rest ih =>
    rw [List.map_cons, List.nodup_cons] at hd
    rcases List.mem_cons.mp he with rfl | hmem
    · rw [solvedSubst, if_pos hn]
    · have hf : f.lhs ≠ .var n := fun hf =>
        hd.1 (List.mem_map.mpr ⟨e, hmem, hn.trans hf.symm⟩)
      rw [solvedSubst, if_neg hf]
      exact ih hd.2 hmem

/-- The substitution of a solved problem unifies it. -/
theorem solvedSubst_unifies {P : UProblem} (h : P.Solved) :
    P.unifiedBy (solvedSubst P) := by
  intro e he
  obtain ⟨x, hx⟩ := h.lhs_var e he
  have hrhs : applyS (solvedSubst P) e.rhs = e.rhs :=
    applyS_of_fixes _ _ fun y hy =>
      solvedSubst_of_not_lhs P y fun f hf hfy => by
        rw [h.fresh f hf e he y hfy] at hy
        cases hy
  rw [UEq.unifiedBy, hrhs, hx]
  exact solvedSubst_of_mem P h.distinct e he x hx

/-- Every unifier of a solved problem factors through its substitution: a
unifier `σ` is `σ` after `solvedSubst P`. -/
noncomputable def solvedSubst_factor {P : UProblem} (h : P.Solved) (σ : Subst)
    (hσ : P.unifiedBy σ) (n : Nat) :
    Path (σ n) (applyS σ (solvedSubst P n)) :=
  Path.stepChain <| by
    by_cases hn : ∃ e, e ∈ P ∧ e.lhs = .var n
    · obtain ⟨e, he, hx⟩ := hn
      rw [solvedSubst_of_mem P h.distinct e he n hx]
      have := hσ e he
      rwa [UEq.unifiedBy, hx] at this
    · rw [solvedSubst_of_not_lhs P n fun e he hx => hn ⟨e, he, hx⟩]
      rfl

/-- A solved problem has a most general unifier. -/
theorem solvedSubst_mgu {P : UProblem} (h : P.Solved) :
    P.unifiedBy (solvedSubst P) ∧
      ∀ σ, P.unifiedBy σ → Subst.moreGeneral (solvedSubst P) σ :=
  ⟨solvedSubst_unifies h,
    fun σ hσ => ⟨σ, fun n => (solvedSubst_factor h σ hσ n).toEq⟩⟩

/-- If the rules lead from `P` to a solved problem `Q`, the substitution of `Q`
is a most general unifier of `P`. -/
theorem MMPath.mgu {P Q : UProblem} (p : MMPath P Q) (h : Q.Solved) :
    P.unifiedBy (solvedSubst Q) ∧
      ∀ σ, P.unifiedBy σ → Subst.moreGeneral (solvedSubst Q) σ :=
  ⟨(p.solutionEquiv _).mpr (solvedSubst_mgu h).1,
    fun σ hσ => (solvedSubst_mgu h).2 σ ((p.solutionEquiv σ).mp hσ)⟩

-- ============================================================
-- §7  Failure
-- ============================================================

/-- A constant and an application have no unifier. -/
theorem const_app_no_unifier (c : String) (l r : Tm) (σ : Subst) :
    ¬ UEq.unifiedBy ⟨.const c, .app l r⟩ σ := by
  simp [UEq.unifiedBy, applyS]

/-- Two different constants have no unifier. -/
theorem const_const_no_unifier {c d : String} (h : c ≠ d) (σ : Subst) :
    ¬ UEq.unifiedBy ⟨.const c, .const d⟩ σ := by
  simpa [UEq.unifiedBy, applyS] using h

/-- The image of a variable is no larger than the image of a term containing
it. -/
theorem size_le_of_occurs (σ : Subst) (x : Nat) (t : Tm)
    (h : t.occurs x = true) : (σ x).size ≤ (applyS σ t).size := by
  induction t with
  | var n =>
    have hn : n = x := by simpa [Tm.occurs] using h
    subst hn
    exact Nat.le_refl _
  | const _ => cases h
  | app l r ihl ihr =>
    simp only [Tm.occurs, Bool.or_eq_true] at h
    simp only [applyS, Tm.size]
    rcases h with h | h
    · have := ihl h; omega
    · have := ihr h; omega

/-- The occurs check: if `x` occurs in `t` and `t` is not `x`, then `x = t` has
no unifier. -/
theorem occurs_no_unifier (x : Nat) (t : Tm) (h : t.occurs x = true)
    (hne : t ≠ .var x) (σ : Subst) : ¬ UEq.unifiedBy ⟨.var x, t⟩ σ := by
  intro hu
  have hs : (σ x).size = (applyS σ t).size := _root_.congrArg Tm.size hu
  cases t with
  | var n =>
    have hn : n = x := by simpa [Tm.occurs] using h
    exact hne (hn ▸ _root_.rfl)
  | const _ => cases h
  | app l r =>
    simp only [Tm.occurs, Bool.or_eq_true] at h
    simp only [applyS, Tm.size] at hs
    rcases h with h | h
    · have := size_le_of_occurs σ x l h; omega
    · have := size_le_of_occurs σ x r h; omega

-- ============================================================
-- §8  Ground unification
-- ============================================================

/-- Ground terms are unified by a substitution exactly when they are equal. -/
theorem ground_unif_eq (s t : Tm)
    (hs : s.isGround = true) (ht : t.isGround = true) (σ : Subst) :
    UEq.unifiedBy ⟨s, t⟩ σ ↔ s = t := by
  simp only [UEq.unifiedBy, (applyS_ground σ hs).toEq, (applyS_ground σ ht).toEq]

-- ============================================================
-- §9  Size measure
-- ============================================================

def sizeSum : UProblem → Nat
  | []      => 0
  | e :: es => e.lhs.size + e.rhs.size + sizeSum es

theorem decompose_reduces_size (l₁ l₂ r₁ r₂ : Tm) (rest : UProblem) :
    sizeSum (⟨l₁, l₂⟩ :: ⟨r₁, r₂⟩ :: rest) <
    sizeSum (⟨.app l₁ r₁, .app l₂ r₂⟩ :: rest) := by
  simp only [sizeSum, Tm.size]; omega

-- ============================================================
-- §10  Example
-- ============================================================

/-- `x₀ = x₁, x₁ = a` becomes solved by eliminating `x₁`, so
`x₀ ↦ a, x₁ ↦ a` is a most general unifier. -/
theorem example_mgu :
    let P : UProblem := [⟨.var 0, .var 1⟩, ⟨.var 1, .const "a"⟩]
    let Q : UProblem := [⟨.var 0, .const "a"⟩, ⟨.var 1, .const "a"⟩]
    P.unifiedBy (solvedSubst Q) ∧
      ∀ σ, P.unifiedBy σ → Subst.moreGeneral (solvedSubst Q) σ := by
  intro P Q
  have step : MMStep P Q :=
    MMStep.eliminate [⟨.var 0, .var 1⟩] [] 1 (.const "a") _root_.rfl (by decide)
  have solved : Q.Solved :=
    { lhs_var := by simp [Q]
      distinct := by decide
      fresh := by simp [Q, Tm.occurs] }
  exact (MMPath.single step).mgu solved

end UnificationDeep
