/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Denotational Semantics

A small language of expressions with `let` and of statements, its denotation in environments
of natural numbers, and semantic equivalence.

## Main results

- `env_update_shadow`, `env_update_comm`: laws of environment updates
- `evalExpr_update_of_not_free`: updating a variable that isn't free doesn't change the value
- `evalExpr_subst`: the substitution lemma, when no variable bound in the expression is free in
  the substituted one; `substExpr_captures` shows that the condition is needed
- `SemEquiv`, `StmtEquiv`: equivalence of expressions and of statements, with arithmetic laws,
  associativity of sequencing and congruence

## References

- Stoy, "Denotational Semantics"
- Winskel, "The Formal Semantics of Programming Languages"
-/

namespace ComputationalPaths
namespace Path
namespace Computation
namespace DenotationalPaths

/-! ## Syntax -/

/-- Simple expression language. -/
inductive Expr where
  | lit : Nat → Expr
  | var : Nat → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | letE : Nat → Expr → Expr → Expr
  deriving Repr, BEq, DecidableEq

/-- Simple statement language. -/
inductive Stmt where
  | skip : Stmt
  | assign : Nat → Expr → Stmt
  | seq : Stmt → Stmt → Stmt
  | ifZ : Expr → Stmt → Stmt → Stmt
  deriving Repr, BEq, DecidableEq

/-! ## Environments -/

/-- An environment maps variables to values. -/
structure Env where
  lookup : Nat → Nat

/-- Update an environment at a given variable. -/
noncomputable def Env.update (env : Env) (x : Nat) (v : Nat) : Env :=
  ⟨fun y => if y == x then v else env.lookup y⟩

/-- Update-same: retrieving updated variable. -/
theorem env_update_same (env : Env) (x : Nat) (v : Nat) :
    (env.update x v).lookup x = v := by
  simp [Env.update]

/-- Update-other: different variable unchanged. -/
theorem env_update_other (env : Env) (x y : Nat) (v : Nat) (h : y != x) :
    (env.update x v).lookup y = env.lookup y := by
  simp [Env.update]
  intro heq; rw [heq] at h; simp at h

/-- Double update at same variable: last wins. -/
theorem env_update_shadow (env : Env) (x : Nat) (v1 v2 : Nat) :
    (env.update x v1).update x v2 = env.update x v2 := by
  show Env.mk _ = Env.mk _
  congr 1; funext y; simp [Env.update]; split <;> rfl

/-- Updates at different variables commute. -/
theorem env_update_comm (env : Env) (x y : Nat) (vx vy : Nat) (hne : x ≠ y) :
    (env.update x vx).update y vy = (env.update y vy).update x vx := by
  show Env.mk _ = Env.mk _
  congr 1; funext z; simp only [Env.update]
  split <;> split <;> simp_all <;> omega

/-! ## Meaning Functions -/

/-- Expression denotation. -/
noncomputable def evalExpr (env : Env) : Expr → Nat
  | Expr.lit n => n
  | Expr.var x => env.lookup x
  | Expr.add e1 e2 => evalExpr env e1 + evalExpr env e2
  | Expr.mul e1 e2 => evalExpr env e1 * evalExpr env e2
  | Expr.letE x e1 e2 => evalExpr (env.update x (evalExpr env e1)) e2

/-- Statement denotation. -/
noncomputable def evalStmt (env : Env) : Stmt → Env
  | Stmt.skip => env
  | Stmt.assign x e => env.update x (evalExpr env e)
  | Stmt.seq s1 s2 => evalStmt (evalStmt env s1) s2
  | Stmt.ifZ cond s1 s2 => if evalExpr env cond == 0 then evalStmt env s1 else evalStmt env s2

/-! ## Substitution -/

/-- Simple substitution: replace var x with expression e. -/
noncomputable def substExpr (x : Nat) (e : Expr) : Expr → Expr
  | Expr.lit n => Expr.lit n
  | Expr.var y => if y == x then e else Expr.var y
  | Expr.add e1 e2 => Expr.add (substExpr x e e1) (substExpr x e e2)
  | Expr.mul e1 e2 => Expr.mul (substExpr x e e1) (substExpr x e e2)
  | Expr.letE y e1 e2 =>
    if y == x then Expr.letE y (substExpr x e e1) e2
    else Expr.letE y (substExpr x e e1) (substExpr x e e2)

/-- The variable `y` occurs free in an expression. -/
def occursFree (y : Nat) : Expr → Prop
  | Expr.lit _ => False
  | Expr.var x => x = y
  | Expr.add e1 e2 => occursFree y e1 ∨ occursFree y e2
  | Expr.mul e1 e2 => occursFree y e1 ∨ occursFree y e2
  | Expr.letE x e1 e2 => occursFree y e1 ∨ (x ≠ y ∧ occursFree y e2)

/-- Some `letE` in the expression binds the variable `z`. -/
def bindsVar (z : Nat) : Expr → Prop
  | Expr.lit _ => False
  | Expr.var _ => False
  | Expr.add e1 e2 => bindsVar z e1 ∨ bindsVar z e2
  | Expr.mul e1 e2 => bindsVar z e1 ∨ bindsVar z e2
  | Expr.letE x e1 e2 => x = z ∨ bindsVar z e1 ∨ bindsVar z e2

/-- Updating a variable that doesn't occur free doesn't change the value. -/
noncomputable def evalExpr_update_of_not_free (env : Env) (y v : Nat) (e : Expr)
    (h : ¬ occursFree y e) : Path (evalExpr (env.update y v) e) (evalExpr env e) :=
  Path.stepChain (by
    induction e generalizing env with
    | lit n => rfl
    | var x => exact env_update_other env y x v (by simpa [occursFree] using h)
    | add a b iha ihb =>
        simp only [occursFree, not_or] at h
        simp only [evalExpr, iha env h.1, ihb env h.2]
    | mul a b iha ihb =>
        simp only [occursFree, not_or] at h
        simp only [evalExpr, iha env h.1, ihb env h.2]
    | letE x a b iha ihb =>
        simp only [occursFree, not_or] at h
        simp only [evalExpr, iha env h.1]
        by_cases hx : x = y
        · subst hx
          rw [env_update_shadow]
        · rw [env_update_comm env y x v _ (Ne.symm hx)]
          exact ihb _ (fun hb => h.2 ⟨hx, hb⟩))

/-- The substitution lemma: substituting `e` for `x` is the same as evaluating with `x` set to
the value of `e`, when no variable bound by a `letE` in `e₀` is free in `e`. -/
noncomputable def evalExpr_subst (env : Env) (x : Nat) (e e₀ : Expr)
    (h : ∀ z, bindsVar z e₀ → ¬ occursFree z e) :
    Path (evalExpr env (substExpr x e e₀)) (evalExpr (env.update x (evalExpr env e)) e₀) :=
  Path.stepChain (by
    induction e₀ generalizing env with
    | lit n => rfl
    | var y =>
        by_cases hy : y = x
        · subst hy
          simp [substExpr, evalExpr, env_update_same]
        · simp [substExpr, evalExpr, Env.update, hy]
    | add a b iha ihb =>
        simp only [substExpr, evalExpr, iha env (fun z hz => h z (Or.inl hz)),
          ihb env (fun z hz => h z (Or.inr hz))]
    | mul a b iha ihb =>
        simp only [substExpr, evalExpr, iha env (fun z hz => h z (Or.inl hz)),
          ihb env (fun z hz => h z (Or.inr hz))]
    | letE y a b iha ihb =>
        have ha := iha env (fun z hz => h z (Or.inr (Or.inl hz)))
        by_cases hy : y = x
        · subst hy
          simp only [substExpr, beq_self_eq_true, if_true, evalExpr, ha, env_update_shadow]
        · have hfree : ¬ occursFree y e := h y (Or.inl rfl)
          simp only [substExpr, beq_iff_eq, if_neg hy, evalExpr, ha]
          rw [ihb _ (fun z hz => h z (Or.inr (Or.inr hz))),
            (evalExpr_update_of_not_free env y _ e hfree).toEq,
            env_update_comm env y x _ _ hy])

/-- Without the condition the lemma fails.  Substituting the variable 1 for the variable 0 in
`letE 1 (lit 5) (var 0)` captures it: the result has the value 5, while the value of the
expression with variable 0 set to the value of variable 1 is 0. -/
theorem substExpr_captures :
    evalExpr ⟨fun _ => 0⟩
        (substExpr 0 (Expr.var 1) (Expr.letE 1 (Expr.lit 5) (Expr.var 0))) = 5 ∧
      evalExpr (Env.update ⟨fun _ => 0⟩ 0 (evalExpr ⟨fun _ => 0⟩ (Expr.var 1)))
        (Expr.letE 1 (Expr.lit 5) (Expr.var 0)) = 0 :=
  ⟨rfl, rfl⟩

/-! ## Semantic Equivalence -/

/-- Two expressions are semantically equivalent. -/
noncomputable def SemEquiv (e1 e2 : Expr) : Prop :=
  ∀ env : Env, evalExpr env e1 = evalExpr env e2

/-- Semantic equivalence is reflexive. -/
theorem semEquiv_refl (e : Expr) : SemEquiv e e :=
  fun _ => rfl

/-- Semantic equivalence is symmetric. -/
theorem semEquiv_symm {e1 e2 : Expr} (h : SemEquiv e1 e2) : SemEquiv e2 e1 :=
  fun env => (h env).symm

/-- Semantic equivalence is transitive. -/
theorem semEquiv_trans {e1 e2 e3 : Expr} (h1 : SemEquiv e1 e2) (h2 : SemEquiv e2 e3) :
    SemEquiv e1 e3 :=
  fun env => (h1 env).trans (h2 env)

/-- Add is commutative semantically. -/
theorem add_comm_sem (e1 e2 : Expr) :
    SemEquiv (Expr.add e1 e2) (Expr.add e2 e1) := by
  intro env; simp [evalExpr, Nat.add_comm]

/-- Mul is commutative semantically. -/
theorem mul_comm_sem (e1 e2 : Expr) :
    SemEquiv (Expr.mul e1 e2) (Expr.mul e2 e1) := by
  intro env; simp [evalExpr, Nat.mul_comm]

/-- Add zero on right is identity. -/
theorem add_zero_right_sem (e : Expr) :
    SemEquiv (Expr.add e (Expr.lit 0)) e := by
  intro env; simp [evalExpr]

/-- Add zero on left is identity. -/
theorem add_zero_left_sem (e : Expr) :
    SemEquiv (Expr.add (Expr.lit 0) e) e := by
  intro env; simp [evalExpr]

/-- Mul one on right is identity. -/
theorem mul_one_right_sem (e : Expr) :
    SemEquiv (Expr.mul e (Expr.lit 1)) e := by
  intro env; simp [evalExpr]

/-- Mul zero annihilates. -/
theorem mul_zero_right_sem (e : Expr) :
    SemEquiv (Expr.mul e (Expr.lit 0)) (Expr.lit 0) := by
  intro env; simp [evalExpr]

/-- Add is associative semantically. -/
theorem add_assoc_sem (e1 e2 e3 : Expr) :
    SemEquiv (Expr.add (Expr.add e1 e2) e3) (Expr.add e1 (Expr.add e2 e3)) := by
  intro env; simp [evalExpr, Nat.add_assoc]

/-- Mul is associative semantically. -/
theorem mul_assoc_sem (e1 e2 e3 : Expr) :
    SemEquiv (Expr.mul (Expr.mul e1 e2) e3) (Expr.mul e1 (Expr.mul e2 e3)) := by
  intro env; simp [evalExpr, Nat.mul_assoc]

/-! ## Statement Equivalence -/

/-- Two statements are semantically equivalent. -/
noncomputable def StmtEquiv (s1 s2 : Stmt) : Prop :=
  ∀ env : Env, evalStmt env s1 = evalStmt env s2

/-- Statement equivalence is reflexive. -/
theorem stmtEquiv_refl (s : Stmt) : StmtEquiv s s :=
  fun _ => rfl

/-- Statement equivalence is symmetric. -/
theorem stmtEquiv_symm {s1 s2 : Stmt} (h : StmtEquiv s1 s2) : StmtEquiv s2 s1 :=
  fun env => (h env).symm

/-- Statement equivalence is transitive. -/
theorem stmtEquiv_trans {s1 s2 s3 : Stmt} (h1 : StmtEquiv s1 s2) (h2 : StmtEquiv s2 s3) :
    StmtEquiv s1 s3 :=
  fun env => (h1 env).trans (h2 env)

/-- Skip-seq equivalence. -/
theorem skip_seq_equiv (s : Stmt) : StmtEquiv (Stmt.seq Stmt.skip s) s :=
  fun _ => rfl

/-- Seq-skip equivalence. -/
theorem seq_skip_equiv (s : Stmt) : StmtEquiv (Stmt.seq s Stmt.skip) s :=
  fun _ => rfl

/-- Seq is associative. -/
theorem seq_assoc_equiv (s1 s2 s3 : Stmt) :
    StmtEquiv (Stmt.seq (Stmt.seq s1 s2) s3) (Stmt.seq s1 (Stmt.seq s2 s3)) :=
  fun _ => rfl

/-! ## Congruence Lifting -/

/-- Semantic equivalence of subexpressions lifts to add-left. -/
theorem semEquiv_add_left {e1 e2 : Expr} (h : SemEquiv e1 e2) (e3 : Expr) :
    SemEquiv (Expr.add e1 e3) (Expr.add e2 e3) :=
  fun env => by simp [evalExpr]; rw [h env]

/-- Semantic equivalence of subexpressions lifts to add-right. -/
theorem semEquiv_add_right {e1 e2 : Expr} (h : SemEquiv e1 e2) (e3 : Expr) :
    SemEquiv (Expr.add e3 e1) (Expr.add e3 e2) :=
  fun env => by simp [evalExpr]; rw [h env]

/-- Congruence for the left factor of a product. -/
theorem semEquiv_mul_left {e1 e2 : Expr} (h : SemEquiv e1 e2) (e3 : Expr) :
    SemEquiv (Expr.mul e1 e3) (Expr.mul e2 e3) :=
  fun env => by simp only [evalExpr, h env]

/-- Congruence for the right factor of a product. -/
theorem semEquiv_mul_right {e1 e2 : Expr} (h : SemEquiv e1 e2) (e3 : Expr) :
    SemEquiv (Expr.mul e3 e1) (Expr.mul e3 e2) :=
  fun env => by simp only [evalExpr, h env]

/-- Congruence for `letE`. -/
theorem semEquiv_letE {a a' b b' : Expr} (ha : SemEquiv a a') (hb : SemEquiv b b') (x : Nat) :
    SemEquiv (Expr.letE x a b) (Expr.letE x a' b') :=
  fun env => by
    simp only [evalExpr, ha env]
    exact hb _

/-- Congruence for sequencing. -/
theorem stmtEquiv_seq {s1 s1' s2 s2' : Stmt} (h1 : StmtEquiv s1 s1') (h2 : StmtEquiv s2 s2') :
    StmtEquiv (Stmt.seq s1 s2) (Stmt.seq s1' s2') :=
  fun env => by simp only [evalStmt, h1 env, h2 _]

/-- Congruence for `ifZ`. -/
theorem stmtEquiv_ifZ {c c' : Expr} {s1 s1' s2 s2' : Stmt} (hc : SemEquiv c c')
    (h1 : StmtEquiv s1 s1') (h2 : StmtEquiv s2 s2') :
    StmtEquiv (Stmt.ifZ c s1 s2) (Stmt.ifZ c' s1' s2') :=
  fun env => by simp only [evalStmt, hc env, h1 env, h2 env]

/-- Multiplication distributes over addition on the left. -/
theorem mul_add_sem (e1 e2 e3 : Expr) :
    SemEquiv (Expr.mul e1 (Expr.add e2 e3)) (Expr.add (Expr.mul e1 e2) (Expr.mul e1 e3)) := by
  intro env; simp [evalExpr, Nat.mul_add]

end DenotationalPaths
end Computation
end Path
end ComputationalPaths
