/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.InterpretationTyping
import ComputationalPaths.Path.TypeTheory.DependentPath.SplitOnly

/-!
# The options for the projections do not matter without projections

The options `Triangle`, `TriangleAll` and `Split` of `Families` are about the calculus with
projections.  No rule of `SplitOnly.Derivable` mentions them.  This file moves the judgements
between families that differ only in these three options, so a theorem on the calculus without
projections needs no assumption on them.

* `Families.options`: the same families with other options for the projections.
* `Exp.keep`: an expression, for the other families.
* `SplitOnly.Derivable.keep`: this keeps every judgement of the calculus without projections.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {k : Kind}

/-- The same families, with other options for the rules of the projections. -/
abbrev Families.options (S : Families.{u} G) (T T' P : Prop) : Families.{u} G :=
  { S with Triangle := T, TriangleAll := T', Split := P }

/-- Each constant for itself. -/
def Interp.keep (S : Families.{u} G) (T T' P T₁ T₁' P₁ : Prop) :
    Interp (S.options T T' P) (S.options T₁ T₁' P₁) where
  sym := id
  vertex := .vertex
  point x := .point x
  edge := .edge
  rel := .rel
  over e x y := .over e x y

variable {S : Families.{u} G} {T T' P T₁ T₁' P₁ : Prop}

/-- The same expression, for the families with other options for the projections. -/
def Exp.keep (T₁ T₁' P₁ : Prop) (t : Exp (S.options T T' P) k) : Exp (S.options T₁ T₁' P₁) k :=
  t.tr (.keep S T T' P T₁ T₁' P₁) .var

theorem Interp.keep_wk : (keep S T T' P T₁ T₁' P₁).mapTm (Exp.ren · Nat.succ) =
    keep S T T' P T₁ T₁' P₁ := rfl

theorem Interp.lift_vars {S : Families.{u} G} : lift (S := S) .var = .var := by
  funext i; cases i <;> rfl

theorem Exp.keep_keep (t : Exp (S.options T T' P) k) :
    (t.keep T₁ T₁' P₁).keep T T' P = t := by
  rw [Exp.keep, Exp.keep, Exp.tr_tr]
  exact t.tr_self_var

theorem Interp.path_keep {v w : G.Vertex} (p : BasePath G v w) :
    (Interp.keep S T T' P T₁ T₁' P₁).path p = quote _ p := by
  induction p with
  | edge | refl => rfl
  | symm _ ih => simp only [Interp.path, quote, ih]; rfl
  | trans _ _ ih ih' => simp only [Interp.path, quote, ih, ih']; rfl

theorem Exp.keep_quote {v w : G.Vertex} (p : BasePath G v w) :
    (quote (S.options T T' P) p).keep T₁ T₁' P₁ = quote _ p :=
  (quote_tr _ _ p).trans (Interp.path_keep p)

theorem Exp.keep_wk (t : Exp (S.options T T' P) k) :
    t.wk.keep T₁ T₁' P₁ = (t.keep T₁ T₁' P₁).wk := by
  have h := t.wk_tr_lift (.keep S T T' P T₁ T₁' P₁) .var
  rw [Interp.lift_vars] at h
  exact h

theorem Exp.tr_wk_keep (t : Exp (S.options T T' P) k) :
    t.wk.tr (.keep S T T' P T₁ T₁' P₁) .var = (t.tr (.keep S T T' P T₁ T₁' P₁) .var).wk := t.keep_wk

section
variable (B C : Ty (S.options T T' P))

private theorem tr_keep_wkUnder : (B.ren (liftRen Nat.succ)).tr (.keep S T T' P T₁ T₁' P₁) .var =
    (B.tr (.keep S T T' P T₁ T₁' P₁) .var).ren (liftRen Nat.succ) := by
  have h := Tm.wkUnder_tr (.keep S T T' P T₁ T₁' P₁) .var B
  rw [Interp.lift_vars, Interp.lift_vars] at h
  exact h

private theorem tr_keep_atSucc : (Ty.atSucc C).tr (.keep S T T' P T₁ T₁' P₁) .var =
    Ty.atSucc (C.tr (.keep S T T' P T₁ T₁' P₁) .var) := by
  have h := Ty.atSucc_tr C (.keep S T T' P T₁ T₁' P₁) .var
  rw [Interp.lift_vars, Interp.lift_vars] at h
  exact h

private theorem tr_keep_atPair : (C.atPair B).tr (.keep S T T' P T₁ T₁' P₁) .var =
    (C.tr (.keep S T T' P T₁ T₁' P₁) .var).atPair (B.tr (.keep S T T' P T₁ T₁' P₁) .var) := by
  have h := Exp.atPair_tr C B (.keep S T T' P T₁ T₁' P₁) .var
  rw [Interp.lift_vars, Interp.lift_vars] at h
  exact h

end

/-- The same judgement, for the families with other options for the projections. -/
def Judgement.keep (T₁ T₁' P₁ : Prop) :
    Judgement (S.options T T' P) → Judgement (S.options T₁ T₁' P₁)
  | ctx Γ => ctx (Γ.map (Exp.keep T₁ T₁' P₁))
  | ty Γ A => ty (Γ.map (Exp.keep T₁ T₁' P₁)) (A.keep T₁ T₁' P₁)
  | tm Γ a A => tm (Γ.map (Exp.keep T₁ T₁' P₁)) (a.keep T₁ T₁' P₁) (A.keep T₁ T₁' P₁)

theorem Lookup.keep {Γ : Ctx (S.options T T' P)} {i : Nat} {A : Ty (S.options T T' P)}
    (l : Lookup Γ i A) : Lookup (Γ.map (Exp.keep T₁ T₁' P₁)) i (A.keep T₁ T₁' P₁) := by
  induction l with
  | zero => rw [Exp.keep_wk]; exact .zero
  | succ _ ih => rw [Exp.keep_wk]; exact .succ ih

variable {R : Relations G}

/-- Push `Exp.keep` through the constructors and the defined terms. -/
local macro "keep_simp" : tactic => `(tactic| simp only [Judgement.keep, Exp.keep, List.map_cons,
  List.map_nil, Exp.tr, Interp.keep_wk, Interp.lift_vars, Exp.tr_wk_keep, Tm.tr_inst, Tm.tr_inst₂,
  Tm.transport_tr, Tm.reflFam_tr, Tm.valueAt_tr, Tm.values_tr, Tm.extEta_tr, Tm.extEtaBeta_tr,
  Tm.unpackEta_tr, tr_keep_wkUnder,
  tr_keep_atSucc, tr_keep_atPair, quote_tr, Interp.path_keep] at *)

/-- **Without projections, the options for the projections do not matter.** -/
theorem SplitOnly.Derivable.keep {j : Judgement (S.options T T' P)} (h : SplitOnly.Derivable R j) :
    SplitOnly.Derivable R (j.keep T₁ T₁' P₁) := by
  induction h with
  | nil =>
    keep_simp
    exact .nil
  | cons _ _ h0 h1 =>
    keep_simp
    exact .cons h0 h1
  | base _ h0 =>
    keep_simp
    exact .base h0
  | fam x0 _ h0 =>
    keep_simp
    exact .fam (S := S.options T₁ T₁' P₁) x0 h0
  | sig _ _ h0 h1 =>
    keep_simp
    exact .sig h0 h1
  | id _ _ _ h0 h1 h2 =>
    keep_simp
    exact .id h0 h1 h2
  | var _ t1 h0 =>
    keep_simp
    exact .var h0 t1.keep
  | vertex x0 _ h0 =>
    keep_simp
    exact .vertex x0 h0
  | point x0 _ h0 =>
    keep_simp
    exact .point (S := S.options T₁ T₁' P₁) x0 h0
  | edge x0 _ h0 =>
    keep_simp
    exact .edge x0 h0
  | rel _ t1 h0 =>
    keep_simp
    exact .rel h0 t1
  | over _ t1 h0 =>
    keep_simp
    exact .over (S := S.options T₁ T₁' P₁) h0 t1
  | pair _ _ _ _ h0 h1 h2 h3 =>
    keep_simp
    exact .pair h0 h1 h2 h3
  | refl _ _ h0 h1 =>
    keep_simp
    exact .refl h0 h1
  | J _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 =>
    keep_simp
    exact .J h0 h1 h2 h3 h4 h5
  | jBeta _ _ _ _ h0 h1 h2 h3 =>
    keep_simp
    exact .jBeta h0 h1 h2 h3
  | fnExtRefl t0 t1 _ _ _ _ _ h2 h3 h4 h5 h6 =>
    keep_simp
    exact .fnExtRefl t0 t1 h2 h3 h4 h5 h6
  | pi t0 _ _ h1 h2 =>
    keep_simp
    exact .pi t0 h1 h2
  | lam t0 _ _ _ h1 h2 h3 =>
    keep_simp
    exact .lam t0 h1 h2 h3
  | app t0 _ _ _ _ h1 h2 h3 h4 =>
    keep_simp
    exact .app t0 h1 h2 h3 h4
  | lamBeta t0 _ _ _ _ h1 h2 h3 h4 =>
    keep_simp
    exact .lamBeta t0 h1 h2 h3 h4
  | fnExt t0 _ _ _ _ _ h1 h2 h3 h4 h5 =>
    keep_simp
    exact .fnExt t0 h1 h2 h3 h4 h5
  | fnExtBeta t0 t1 _ _ _ _ _ _ _ _ h2 h3 h4 h5 h6 h7 h8 h9 =>
    keep_simp
    exact .fnExtBeta t0 t1 h2 h3 h4 h5 h6 h7 h8 h9
  | fnExtEta t0 t1 t2 _ _ _ _ _ _ h3 h4 h5 h6 h7 h8 =>
    keep_simp
    exact .fnExtEta t0 t1 t2 h3 h4 h5 h6 h7 h8
  | fnExtTriangle t0 t1 t2 t3 _ _ _ _ _ _ _ _ h4 h5 h6 h7 h8 h9 h10 h11 =>
    keep_simp
    exact .fnExtTriangle t0 t1 t2 t3 h4 h5 h6 h7 h8 h9 h10 h11
  | fnExtReflTriangle t0 t1 t2 t3 _ _ _ _ _ _ h4 h5 h6 h7 h8 h9 =>
    simp only [Judgement.keep, Exp.keep, Exp.tr, Ty.pathsAt, Tm.valueRuleRefl_tr] at h8 h9 ⊢
    keep_simp
    exact .fnExtReflTriangle t0 t1 t2 t3 h4 h5 h6 h7 h8 h9
  | univ t0 _ h1 =>
    keep_simp
    exact .univ t0 h1
  | el t0 _ h1 =>
    keep_simp
    exact .el t0 h1
  | code t0 t1 _ h2 =>
    keep_simp
    exact .code t0 (t1.tr _ _) h2
  | pack t0 t1 _ _ h2 h3 =>
    keep_simp
    exact .pack t0 (t1.tr _ _) h2 h3
  | unpack t0 t1 _ _ h2 h3 =>
    keep_simp
    exact .unpack t0 (t1.tr _ _) h2 h3
  | unpackPack t0 t1 _ _ h2 h3 =>
    keep_simp
    exact .unpackPack t0 (t1.tr _ _) h2 h3
  | packUnpack t0 t1 _ _ h2 h3 =>
    keep_simp
    exact .packUnpack t0 (t1.tr _ _) h2 h3
  | codeTriangle t0 t1 t2 _ _ _ _ h3 h4 h5 h6 =>
    keep_simp
    exact .codeTriangle t0 t1 (t2.tr _ _) h3 h4 h5 h6
  | ua t0 t1 _ _ _ _ _ _ h2 h3 h4 h5 h6 h7 =>
    keep_simp
    exact .ua t0 t1 h2 h3 h4 h5 h6 h7
  | uaBeta t0 t1 _ _ _ _ _ _ _ h2 h3 h4 h5 h6 h7 h8 =>
    keep_simp
    exact .uaBeta t0 t1 h2 h3 h4 h5 h6 h7 h8
  | isSet t0 t1 _ _ _ h2 h3 h4 =>
    keep_simp
    exact .isSet t0 (t1.tr _ _) h2 h3 h4
  | nat t0 _ h1 =>
    keep_simp
    exact .nat t0 h1
  | zero t0 _ h1 =>
    keep_simp
    exact .zero t0 h1
  | succ t0 _ h1 =>
    keep_simp
    exact .succ t0 h1
  | natRec t0 _ _ _ _ h1 h2 h3 h4 =>
    keep_simp
    exact .natRec t0 h1 h2 h3 h4
  | zeroBeta t0 _ _ _ h1 h2 h3 =>
    keep_simp
    exact .zeroBeta t0 h1 h2 h3
  | succBeta t0 _ _ _ _ h1 h2 h3 h4 =>
    keep_simp
    exact .succBeta t0 h1 h2 h3 h4
  | split _ _ _ _ _ h0 h1 h2 h3 h4 =>
    keep_simp
    exact .split h0 h1 h2 h3 h4
  | splitBeta _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 =>
    keep_simp
    exact .splitBeta h0 h1 h2 h3 h4 h5

end ComputationalPaths.DependentPath
