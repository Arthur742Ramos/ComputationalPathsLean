/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.GroupoidConfluence
import ComputationalPaths.Path.Rewrite.WordProblem

/-!
# Normalization by Evaluation for the Groupoid TRS

This module implements **Normalization by Evaluation (NbE)** as an alternative
to rewriting for computing normal forms of groupoid expressions.

## Strategy

The standard approach (iterated CStep rewriting) computes normal forms via
syntactic manipulation. NbE instead:

1. **Evaluates** an `Expr` into a semantic domain (reduced free-group words)
2. **Quotes** (reifies) the semantic value back to an `Expr`

This gives a direct, non-iterative normalization function whose correctness
follows from the soundness of the semantic interpretation.

## Main Results

1. `nbe : Expr → Expr`, which is `canon` by definition (`nbe_eq_canon`)
2. `nbe_sound`: `ExprRwEq e (nbe e)`, the output is rewrite-equivalent to the input
3. `nbe_is_normal_form`: no rule applies to `nbe e`, at the root or inside
4. `nbe_agrees_with_normalization`: any normal form that `e` reduces to is `nbe e`
5. `nbe_complete`: `ExprRwEq e₁ e₂ ↔ nbe e₁ = nbe e₂`

Running time is not formalized.  `rwInv` appends at the end of a list for each letter, so
`toRW` as defined is not linear.

## References

- Berger & Schwichtenberg, "An inverse of the evaluation functional" (1991)
- Abel, "Normalization by Evaluation: Dependent Types and Impredicativity" (2013)
- Altenkirch, Hofmann & Streicher, "Categorical reconstruction of NbE" (1995)
-/

namespace ComputationalPaths.Path.Rewrite.NormByEval

open GroupoidTRS (Expr)
open GroupoidConfluence (CStep CRTC ExprRwEq canon toRW rwToExpr Gen
  Reduced rwAppend rwInv prepend
  toRW_reduced rwAppend_reduced rwInv_reduced
  toRW_invariant toRW_invariant_rtc
  reach_canon toRW_rwToExpr_of_reduced
  exprRwEq_of_crtc toRW_eq_iff_exprRwEq
  canon_idempotent)

/-! ## The NbE Function

NbE = evaluate then quote. In our setting:
- `eval` = `toRW` (interpret into the free group)
- `quote` = `rwToExpr` (reify back to syntax)
- `nbe` = `quote ∘ eval` = `canon` -/

/-- Normalization by Evaluation: interpret into the free group, then
    reify the reduced word back to an expression. -/
@[simp] def nbe (e : Expr) : Expr := canon e

/-! ## Correctness: NbE Agrees with Rewriting -/

/-- NbE is definitionally equal to `canon`. -/
theorem nbe_eq_canon (e : Expr) : nbe e = canon e := rfl

/-- NbE output is rewrite-equivalent to the input. -/
theorem nbe_sound (e : Expr) : ExprRwEq e (nbe e) :=
  exprRwEq_of_crtc (reach_canon e)

/-- NbE is idempotent: normalizing a normal form is the identity. -/
theorem nbe_idempotent (e : Expr) : nbe (nbe e) = nbe e :=
  canon_idempotent e

/-- NbE is complete: two expressions are rewrite-equivalent iff they
    have the same NbE normal form. -/
theorem nbe_complete (e₁ e₂ : Expr) :
    ExprRwEq e₁ e₂ ↔ nbe e₁ = nbe e₂ := by
  simp only [nbe]
  constructor
  · intro h; exact (GroupoidConfluence.exprRwEq_iff_canon_eq e₁ e₂).1 h
  · intro h; exact (GroupoidConfluence.exprRwEq_iff_canon_eq e₁ e₂).2 h

/-- NbE decides the word problem. -/
noncomputable instance nbe_decidable (e₁ e₂ : Expr) : Decidable (nbe e₁ = nbe e₂) :=
  inferInstance

/-! ## Comparison: NbE vs Rewriting

NbE computes the normal form by recursion on the expression, without choosing a sequence of
rewrite steps.  The lemmas below give the recursion. -/

/-- The semantic domain: reduced words in the free group. -/
noncomputable def Sem := { w : List Gen // Reduced w }

/-- Evaluate into the semantic domain. -/
noncomputable def eval (e : Expr) : Sem := ⟨toRW e, toRW_reduced e⟩

/-- Quote back from the semantic domain. -/
noncomputable def quote (s : Sem) : Expr := rwToExpr s.1

/-- NbE is quote ∘ eval. -/
theorem nbe_is_quote_eval (e : Expr) : nbe e = quote (eval e) := rfl

/-- The eval function is a homomorphism: it respects the groupoid operations. -/
theorem eval_refl : eval .refl = ⟨[], GroupoidConfluence.reduced_nil⟩ := rfl

theorem eval_atom (n : Nat) :
    eval (.atom n) = ⟨[.pos n], GroupoidConfluence.reduced_singleton (.pos n)⟩ := rfl

theorem eval_symm (e : Expr) :
    (eval (.symm e)).1 = rwInv (eval e).1 := rfl

theorem eval_trans (e₁ e₂ : Expr) :
    (eval (.trans e₁ e₂)).1 = rwAppend (eval e₁).1 (eval e₂).1 := rfl

/-- Quoting a semantic value and re-evaluating yields the same value. -/
theorem eval_quote_roundtrip (s : Sem) : eval (quote s) = s := by
  rcases s with ⟨w, hw⟩
  apply Subtype.ext
  simp [eval, quote]
  exact toRW_rwToExpr_of_reduced hw

/-! ## NbE for Deciding the Word Problem

Comparing the outputs of NbE decides rewrite equivalence. -/

/-- NbE-based word problem decision. -/
noncomputable def decideNbE (e₁ e₂ : Expr) : Bool :=
  nbe e₁ == nbe e₂

/-- Soundness and completeness of the NbE decision procedure. -/
theorem decideNbE_spec (e₁ e₂ : Expr) :
    decideNbE e₁ e₂ = true ↔ ExprRwEq e₁ e₂ := by
  simp only [decideNbE, beq_iff_eq]
  exact (nbe_complete e₁ e₂).symm

/-! ## Worked Examples -/

/-- Example: `trans refl (atom 0)` normalizes to `atom 0`. -/
example : nbe (.trans .refl (.atom 0)) = .atom 0 := by decide

/-- Example: `trans (atom 0) (symm (atom 0))` normalizes to `refl`. -/
example : nbe (.trans (.atom 0) (.symm (.atom 0))) = .refl := by decide

/-- Example: `symm (symm (atom 1))` normalizes to `atom 1`. -/
example : nbe (.symm (.symm (.atom 1))) = .atom 1 := by decide

/-- Example: NbE identifies equivalent expressions. -/
example : nbe (.trans (.trans (.atom 0) (.atom 1)) (.atom 2)) =
          nbe (.trans (.atom 0) (.trans (.atom 1) (.atom 2))) := by decide

/-! ## The output is a normal form

The image of `nbe` consists of the expressions of reduced words.  They are exactly the
expressions to which no rule of `CStep` applies, one in each equivalence class. -/

theorem gen_toExpr_irreducible (g : Gen) (e : Expr) : ¬ Nonempty (CStep g.toExpr e) := by
  rintro ⟨s⟩
  cases g with
  | pos n => cases s
  | neg n => cases s with
    | symm_congr s => cases s

/-- No rule applies to the expression of a reduced word. -/
theorem rwToExpr_irreducible : ∀ {w : List Gen}, Reduced w → ∀ e, ¬ Nonempty (CStep (rwToExpr w) e)
  | [], _, e => by rintro ⟨s⟩; cases s
  | [g], _, e => gen_toExpr_irreducible g e
  | g :: h :: rest, hw, e => by
      have hv : toRW (rwToExpr (h :: rest)) = h :: rest := toRW_rwToExpr_of_reduced hw.2
      have hg : toRW g.toExpr = [g] := GroupoidConfluence.toRW_gen_toExpr g
      -- the first letter of a word, read off its expression
      have head : ∀ p q, rwToExpr (h :: rest) = .trans p q → p = h.toExpr := by
        intro p q hpq
        cases rest with
        | nil => cases h <;> cases hpq
        | cons k rest => exact (Expr.trans.inj hpq).1.symm
      rintro ⟨s⟩
      change CStep (.trans g.toExpr (rwToExpr (h :: rest))) e at s
      generalize ha : g.toExpr = a at s hg
      generalize hb : rwToExpr (h :: rest) = b at s hv
      cases s with
      | trans_refl_left => cases g <;> cases ha
      | trans_refl_right => cases hv
      | trans_symm =>
          change rwInv (toRW a) = _ at hv
          rw [hg] at hv
          exact hw.1 (List.cons.inj hv).1
      | symm_trans =>
          cases g with
          | pos n => cases ha
          | neg n =>
              cases ha
              exact hw.1 (List.cons.inj hv).1
      | trans_assoc => cases g <;> cases ha
      | trans_cancel_left =>
          have e := head _ _ hb
          cases g with
          | pos n =>
              cases ha
              cases h with
              | pos m => cases e
              | neg m => cases e; exact hw.1 rfl
          | neg n =>
              cases ha
              cases h with
              | pos m => cases e
              | neg m => cases e
      | trans_cancel_right =>
          have e := head _ _ hb
          cases g with
          | pos n => cases ha
          | neg n =>
              cases ha
              cases h with
              | pos m => cases e; exact hw.1 rfl
              | neg m => cases e
      | trans_congr_left _ s => exact gen_toExpr_irreducible g _ ⟨ha ▸ s⟩
      | trans_congr_right _ s => exact rwToExpr_irreducible hw.2 _ ⟨hb ▸ s⟩

/-- The output of NbE is a normal form: no rule applies to it, at the root or inside. -/
theorem nbe_is_normal_form (e : Expr) : ∀ e', ¬ Nonempty (CStep (nbe e) e') :=
  rwToExpr_irreducible (toRW_reduced e)

/-- The normal forms of `CStep` are the fixed points of NbE. -/
theorem irreducible_iff_nbe_eq (e : Expr) :
    (∀ e', ¬ Nonempty (CStep e e')) ↔ nbe e = e := by
  constructor
  · intro h
    have key : ∀ x, CRTC e x → x = e := by
      intro x hx
      cases hx with
      | refl => rfl
      | head s _ => exact absurd s (h _)
    exact key _ (reach_canon e)
  · intro h
    rw [← h]
    exact nbe_is_normal_form e

/-- Two expressions have the same NbE normal form iff they are
    rewrite-equivalent. This is the fundamental theorem of NbE
    for the groupoid TRS. -/
theorem nbe_fundamental (e₁ e₂ : Expr) :
    nbe e₁ = nbe e₂ ↔ ExprRwEq e₁ e₂ :=
  (nbe_complete e₁ e₂).symm

/-! ## NbE Homomorphism Properties

The key algebraic property of NbE is that it is a retraction:
`nbe ∘ nbe = nbe`, and it respects the groupoid operations up
to rewrite equivalence. -/

/-- NbE respects `symm`: normalizing `symm e` and `symm (nbe e)` yield
    the same result because they have the same free-group interpretation. -/
theorem nbe_symm_compat (e : Expr) :
    nbe (.symm e) = nbe (.symm (nbe e)) := by
  show canon (.symm e) = canon (.symm (canon e))
  have key : toRW (.symm e) = toRW (.symm (canon e)) := by
    show rwInv (toRW e) = rwInv (toRW (canon e))
    have := toRW_invariant_rtc (reach_canon e)
    rw [this]
  show rwToExpr (toRW (.symm e)) = rwToExpr (toRW (.symm (canon e)))
  rw [key]

/-- NbE respects `trans` up to NbE normal form: normalizing `trans e₁ e₂`
    and `trans (nbe e₁) (nbe e₂)` yield the same result. -/
theorem nbe_trans_compat (e₁ e₂ : Expr) :
    nbe (.trans e₁ e₂) = nbe (.trans (nbe e₁) (nbe e₂)) := by
  show canon (.trans e₁ e₂) = canon (.trans (canon e₁) (canon e₂))
  have key : toRW (.trans e₁ e₂) = toRW (.trans (canon e₁) (canon e₂)) := by
    show rwAppend (toRW e₁) (toRW e₂) =
         rwAppend (toRW (canon e₁)) (toRW (canon e₂))
    have h1 := toRW_invariant_rtc (reach_canon e₁)
    have h2 := toRW_invariant_rtc (reach_canon e₂)
    rw [h1, h2]
  show rwToExpr (toRW (.trans e₁ e₂)) = rwToExpr (toRW (.trans (canon e₁) (canon e₂)))
  rw [key]

/-- NbE maps `refl` to `refl`. -/
theorem nbe_refl : nbe .refl = .refl := by decide

/-- NbE maps atoms to atoms. -/
theorem nbe_atom (n : Nat) : nbe (.atom n) = .atom n := by
  simp [nbe, canon, toRW, rwToExpr, Gen.toExpr]

/-! ## NbE and rewriting -/

/-- NbE produces the same result as iterated rewriting to normal form. -/
theorem nbe_agrees_with_normalization (e : Expr) :
    ∀ nf, (∀ e', ¬ Nonempty (CStep nf e')) → CRTC e nf → nbe e = nf := by
  intro nf hnf hred
  -- Key: if nf has no CStep reducts, and CRTC nf x, then x = nf
  have nf_stuck : ∀ x, CRTC nf x → x = nf := by
    intro x hx
    induction hx with
    | refl _ => rfl
    | head s _ _ => exact False.elim (by
      rcases s with ⟨s⟩
      exact (hnf _ ⟨s⟩))
  have h_inv : toRW nf = toRW e := (toRW_invariant_rtc hred).symm
  have h_canon_eq : canon e = canon nf := by
    show rwToExpr (toRW e) = rwToExpr (toRW nf); rw [h_inv]
  have h_canon_nf : canon nf = nf := nf_stuck _ (reach_canon nf)
  -- nbe e = canon e  (by definition, since @[simp] unfolds nbe)
  change canon e = nf
  rw [h_canon_eq, h_canon_nf]

end ComputationalPaths.Path.Rewrite.NormByEval
