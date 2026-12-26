/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Interpretation

/-!
# Replacing constants keeps the judgements

If the terms of an interpretation have the types of the constants that they replace, then the
translation `Exp.tr` keeps every derivable judgement (`Derivable.tr`).  The second calculus needs at
least the rules of the first (`Families.HasRulesOf`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G G' : Graph.{u}} {S : Families.{u} G} {S' : Families.{u} G'} {R : Relations G}
  {R' : Relations G'}

/-- The calculus with families `S'` has at least the optional rules of the one with `S`. -/
structure Families.HasRulesOf (S' : Families.{u} G') (S : Families.{u} G) : Prop where
  triangle : S.Triangle → S'.Triangle
  triangleAll : S.TriangleAll → S'.TriangleAll
  functions : S.Functions → S'.Functions
  extBeta : S.ExtBeta → S'.ExtBeta
  univ : S.Universe → S'.Universe
  codeTriangle : S.CodeTriangle → S'.CodeTriangle
  sets : S.Sets → S'.Sets
  numbers : S.Numbers → S'.Numbers
  extRefl : S.ExtRefl → S'.ExtRefl
  extEta : S.ExtEta → S'.ExtEta
  extTriangle : S.ExtTriangle → S'.ExtTriangle
  extReflTriangle : S.ExtReflTriangle → S'.ExtReflTriangle
  split : S.Split → S'.Split

theorem Families.Observes.tr {A B X : Ty S} {h : Tm S} (o : S.Observes A B X h)
    (hS : S'.HasRulesOf S) (I : Interp S S') (σ : Nat → Tm S') :
    S'.Observes (A.tr I σ) (B.tr I.wk (lift σ)) (X.tr I σ) (h.tr I.wk.wk (lift (lift σ))) :=
  o.imp hS.triangleAll fun ⟨e, e'⟩ => ⟨by rw [e]; rfl, by rw [e', Tm.pairVars_tr]⟩

/-- The terms of `I` have the types of the constants in the context `Γ`. -/
structure Interp.Ok (R : Relations G) (R' : Relations G') (Γ : Ctx S') (I : Interp S S') :
    Prop where
  rules : S'.HasRulesOf S
  vertex : ∀ v, Derivable R' (tm Γ (I.vertex v) .base)
  point : ∀ {F v} (x : S.Pt F v), Derivable R' (tm Γ (I.point x) (.fam (I.sym F) (I.vertex v)))
  edge : ∀ {v w} (e : G.Edge v w),
    Derivable R' (tm Γ (I.edge e) (.id .base (I.vertex v) (I.vertex w)))
  rel : ∀ {v w} {p q : BasePath G v w}, R v w p q → Derivable R' (tm Γ (I.rel p q)
    (.id (.id .base (I.vertex v) (I.vertex w)) (I.path p) (I.path q)))
  over : ∀ {F v w} {e : G.Edge v w} {x : S.Pt F v} {y : S.Pt F w}, S.Over e x y →
    Derivable R' (tm Γ (I.over e x y) (.id (.fam (I.sym F) (I.vertex w))
      (Tm.transport (.fam (I.sym F) (.var 0)) (I.vertex v) (I.vertex w) (I.edge e) (I.point x))
      (I.point y)))

theorem Interp.Ok.wk {Γ : Ctx S'} {I : Interp S S'} (h : I.Ok R R' Γ) {A : Ty S'}
    (hA : Derivable R' (ctx (A :: Γ))) : I.wk.Ok R R' (A :: Γ) where
  rules := h.rules
  vertex v := (h.vertex v).wk_tm hA
  point x := (h.point x).wk_tm hA
  edge e := (h.edge e).wk_tm hA
  rel r := by
    have := (h.rel r).wk_tm hA
    simp only [Exp.wk, Exp.ren, Interp.path_ren] at this
    exact this
  over o := by
    have := (h.over o).wk_tm hA
    simp only [Exp.wk, Exp.ren, Derivable.transport_ren] at this
    exact this

/-- `σ` sends the variables of `Γ` to terms of the translated types in `Δ`. -/
def TrOk (R' : Relations G') (Γ : Ctx S) (Δ : Ctx S') (I : Interp S S') (σ : Nat → Tm S') : Prop :=
  ∀ i A, Lookup Γ i A → Derivable R' (tm Δ (σ i) (A.tr I σ))

theorem TrOk.lift {Γ : Ctx S} {Δ : Ctx S'} {I : Interp S S'} {σ : Nat → Tm S'}
    (h : TrOk R' Γ Δ I σ) {A : Ty S} (hA : Derivable R' (ctx (A.tr I σ :: Δ))) :
    TrOk R' (A :: Γ) (A.tr I σ :: Δ) I.wk (lift σ) := by
  intro i B l
  cases l with
  | zero => rw [Exp.wk_tr_lift]; exact .var hA .zero
  | succ l => rw [Exp.wk_tr_lift]; exact (h _ _ l).wk_tm hA

namespace Derivable

/-- What the translation says about each judgement. -/
def TrStable (S' : Families.{u} G') (R : Relations G) (R' : Relations G') : Judgement S → Prop
  | ctx _ => True
  | ty Γ A => ∀ (Δ : Ctx S') (I : Interp S S') (σ : Nat → Tm S'), Derivable R' (ctx Δ) →
      I.Ok R R' Δ → TrOk R' Γ Δ I σ → Derivable R' (ty Δ (A.tr I σ))
  | tm Γ a A => ∀ (Δ : Ctx S') (I : Interp S S') (σ : Nat → Tm S'), Derivable R' (ctx Δ) →
      I.Ok R R' Δ → TrOk R' Γ Δ I σ → Derivable R' (tm Δ (a.tr I σ) (A.tr I σ))

/-- **Replacing constants and variables by terms of the same types keeps every judgement.** -/
theorem trStable {j : Judgement S} (h : Derivable R j) : TrStable S' R R' j := by
  have key : ∀ {Γ : Ctx S} {Δ : Ctx S'} {A : Ty S} {a : Tm S} {I : Interp S S'} {σ : Nat → Tm S'},
      TrStable S' R R' (ty Γ A) → TrStable S' R R' (tm Γ a A) → Derivable R' (ctx Δ) → I.Ok R R' Δ →
      TrOk R' Γ Δ I σ →
      Derivable R' (ctx (DependentPath.pathCtx Δ (A.tr I σ) (a.tr I σ))) ∧
        I.wk.wk.Ok R R' (DependentPath.pathCtx Δ (A.tr I σ) (a.tr I σ)) ∧
        TrOk R' (DependentPath.pathCtx Γ A a) (DependentPath.pathCtx Δ (A.tr I σ) (a.tr I σ))
        I.wk.wk (lift (lift σ)) := by
    intro Γ Δ A a I σ hA ha hΔ hI hσ
    have h₁ := hΔ.cons (hA Δ I σ hΔ hI hσ)
    have hc := pathCtx hΔ (hA Δ I σ hΔ hI hσ) (ha Δ I σ hΔ hI hσ)
    refine ⟨hc, (hI.wk h₁).wk hc, ?_⟩
    have := (hσ.lift h₁).lift (A := .id A.wk a.wk (.var 0))
    simp only [Exp.tr, Exp.wk_tr_lift, lift_zero] at this
    exact this hc
  induction h with
  | nil => trivial
  | cons => trivial
  | base _ => exact fun Δ I σ hΔ hI _ => .base hΔ
  | fam F _ ih => exact fun Δ I σ hΔ hI hσ => .fam _ (ih Δ I σ hΔ hI hσ)
  | sig _ _ ih ih' =>
      intro Δ I σ hΔ hI hσ
      have hc := hΔ.cons (ih Δ I σ hΔ hI hσ)
      exact .sig (ih Δ I σ hΔ hI hσ) (ih' _ _ _ hc (hI.wk hc) (hσ.lift hc))
  | id _ _ _ ih ih' ih'' =>
      exact fun Δ I σ hΔ hI hσ => .id (ih Δ I σ hΔ hI hσ) (ih' Δ I σ hΔ hI hσ) (ih'' Δ I σ hΔ hI hσ)
  | var _ l => exact fun Δ I σ _ _ hσ => hσ _ _ l
  | vertex v _ => exact fun Δ I σ hΔ hI _ => hI.vertex v
  | point x _ => exact fun Δ I σ hΔ hI _ => hI.point x
  | edge e _ => exact fun Δ I σ hΔ hI _ => hI.edge e
  | rel _ r =>
      intro Δ I σ hΔ hI _
      simp only [Exp.tr, quote_tr]
      exact hI.rel r
  | over _ o =>
      intro Δ I σ hΔ hI _
      simp only [Exp.tr, Tm.transport_tr]
      exact hI.over o
  | pair _ _ _ _ iA iB ia ib =>
      intro Δ I σ hΔ hI hσ
      have hc := hΔ.cons (iA Δ I σ hΔ hI hσ)
      have := ib Δ I σ hΔ hI hσ
      rw [Tm.tr_inst] at this
      exact .pair (iA Δ I σ hΔ hI hσ) (iB _ _ _ hc (hI.wk hc) (hσ.lift hc)) (ia Δ I σ hΔ hI hσ) this
  | fst _ _ _ iA iB is =>
      intro Δ I σ hΔ hI hσ
      have hc := hΔ.cons (iA Δ I σ hΔ hI hσ)
      exact .fst (iA Δ I σ hΔ hI hσ) (iB _ _ _ hc (hI.wk hc) (hσ.lift hc)) (is Δ I σ hΔ hI hσ)
  | snd _ _ _ iA iB is =>
      intro Δ I σ hΔ hI hσ
      have hc := hΔ.cons (iA Δ I σ hΔ hI hσ)
      rw [Tm.tr_inst]
      exact .snd (iA Δ I σ hΔ hI hσ) (iB _ _ _ hc (hI.wk hc) (hσ.lift hc)) (is Δ I σ hΔ hI hσ)
  | refl _ _ ih ih' => exact fun Δ I σ hΔ hI hσ => .refl (ih Δ I σ hΔ hI hσ) (ih' Δ I σ hΔ hI hσ)
  | J _ _ _ _ _ _ iA ia ib ip iC id =>
      intro Δ I σ hΔ hI hσ
      have hc := key iA ia hΔ hI hσ
      have hd := id Δ I σ hΔ hI hσ
      rw [Tm.tr_inst₂] at hd ⊢
      exact .J (iA Δ I σ hΔ hI hσ) (ia Δ I σ hΔ hI hσ) (ib Δ I σ hΔ hI hσ) (ip Δ I σ hΔ hI hσ)
        (iC _ _ _ hc.1 hc.2.1 hc.2.2) hd
  | fstBeta _ _ _ _ iA iB ia ib =>
      intro Δ I σ hΔ hI hσ
      have hc := hΔ.cons (iA Δ I σ hΔ hI hσ)
      have := ib Δ I σ hΔ hI hσ
      rw [Tm.tr_inst] at this
      exact .fstBeta (iA Δ I σ hΔ hI hσ) (iB _ _ _ hc (hI.wk hc) (hσ.lift hc))
        (ia Δ I σ hΔ hI hσ) this
  | sndBeta _ _ _ _ iA iB ia ib =>
      intro Δ I σ hΔ hI hσ
      have hc := hΔ.cons (iA Δ I σ hΔ hI hσ)
      have := ib Δ I σ hΔ hI hσ
      simp only [Exp.tr, Tm.transport_tr]
      rw [Tm.tr_inst] at this ⊢
      exact .sndBeta (iA Δ I σ hΔ hI hσ) (iB _ _ _ hc (hI.wk hc) (hσ.lift hc))
        (ia Δ I σ hΔ hI hσ) this
  | pairEta _ _ _ iA iB is =>
      intro Δ I σ hΔ hI hσ
      have hc := hΔ.cons (iA Δ I σ hΔ hI hσ)
      exact .pairEta (iA Δ I σ hΔ hI hσ) (iB _ _ _ hc (hI.wk hc) (hσ.lift hc)) (is Δ I σ hΔ hI hσ)
  | jBeta _ _ _ _ iA ia iC id =>
      intro Δ I σ hΔ hI hσ
      have hc := key iA ia hΔ hI hσ
      have hd := id Δ I σ hΔ hI hσ
      simp only [Exp.tr]
      rw [Tm.tr_inst₂] at hd ⊢
      exact .jBeta (iA Δ I σ hΔ hI hσ) (ia Δ I σ hΔ hI hσ) (iC _ _ _ hc.1 hc.2.1 hc.2.2) hd
  | fnExtRefl t t' _ _ _ _ _ iA iB ih iv iv' =>
      intro Δ I σ hΔ hI hσ
      have hc := hΔ.cons (iA Δ I σ hΔ hI hσ)
      have hv := iv Δ I σ hΔ hI hσ
      simp only [Exp.tr, Tm.reflFam_tr] at hv ⊢
      exact .fnExtRefl (hI.rules.functions t) (hI.rules.extRefl t') (iA Δ I σ hΔ hI hσ)
        (iB _ _ _ hc (hI.wk hc) (hσ.lift hc)) (ih Δ I σ hΔ hI hσ) hv (iv' Δ I σ hΔ hI hσ)
  | triangle t o _ _ _ _ _ _ _ iA iB is iX ih iE iE' =>
      intro Δ I σ hΔ hI hσ
      have hc := hΔ.cons (iA Δ I σ hΔ hI hσ)
      have hB := iB _ _ _ hc (hI.wk hc) (hσ.lift hc)
      have hc' := hc.cons hB
      have hh := ih _ _ _ hc' ((hI.wk hc).wk hc') ((hσ.lift hc).lift hc')
      have hE := iE Δ I σ hΔ hI hσ
      have hE' := iE' Δ I σ hΔ hI hσ
      simp only [Exp.tr, Tm.obsEta_tr, Tm.obsBeta_tr, Tm.at₂, Tm.tr_inst₂,
        Exp.wk_tr_lift] at hh hE hE' ⊢
      exact .triangle (hI.rules.triangle t) (o.tr hI.rules I σ) (iA Δ I σ hΔ hI hσ) hB
        (is Δ I σ hΔ hI hσ) (iX Δ I σ hΔ hI hσ) hh hE hE'
  | pi t _ _ iA iB =>
      intro Δ I σ hΔ hI hσ
      have hc := hΔ.cons (iA Δ I σ hΔ hI hσ)
      exact .pi (hI.rules.functions t) (iA Δ I σ hΔ hI hσ) (iB _ _ _ hc (hI.wk hc) (hσ.lift hc))
  | lam t _ _ _ iA iB ib =>
      intro Δ I σ hΔ hI hσ
      have hc := hΔ.cons (iA Δ I σ hΔ hI hσ)
      exact .lam (hI.rules.functions t) (iA Δ I σ hΔ hI hσ) (iB _ _ _ hc (hI.wk hc) (hσ.lift hc))
        (ib _ _ _ hc (hI.wk hc) (hσ.lift hc))
  | app t _ _ _ _ iA iB ih ia =>
      intro Δ I σ hΔ hI hσ
      have hc := hΔ.cons (iA Δ I σ hΔ hI hσ)
      rw [Tm.tr_inst]
      exact .app (hI.rules.functions t) (iA Δ I σ hΔ hI hσ) (iB _ _ _ hc (hI.wk hc) (hσ.lift hc))
        (ih Δ I σ hΔ hI hσ) (ia Δ I σ hΔ hI hσ)
  | lamBeta t _ _ _ _ iA iB ib ia =>
      intro Δ I σ hΔ hI hσ
      have hc := hΔ.cons (iA Δ I σ hΔ hI hσ)
      simp only [Exp.tr, Tm.tr_inst]
      exact .lamBeta (hI.rules.functions t) (iA Δ I σ hΔ hI hσ)
        (iB _ _ _ hc (hI.wk hc) (hσ.lift hc)) (ib _ _ _ hc (hI.wk hc) (hσ.lift hc))
        (ia Δ I σ hΔ hI hσ)
  | fnExt t _ _ _ _ _ iA iB ih ih' ip =>
      intro Δ I σ hΔ hI hσ
      have hc := hΔ.cons (iA Δ I σ hΔ hI hσ)
      have hp := ip Δ I σ hΔ hI hσ
      simp only [Exp.tr, Exp.wk_tr_lift, lift_zero] at hp
      exact .fnExt (hI.rules.functions t) (iA Δ I σ hΔ hI hσ) (iB _ _ _ hc (hI.wk hc) (hσ.lift hc))
        (ih Δ I σ hΔ hI hσ) (ih' Δ I σ hΔ hI hσ) hp
  | fnExtBeta t t' _ _ _ _ _ _ _ _ iA iB ih ih' ip ia iv iv' =>
      intro Δ I σ hΔ hI hσ
      have hc := hΔ.cons (iA Δ I σ hΔ hI hσ)
      have hp := ip Δ I σ hΔ hI hσ
      have hv := iv Δ I σ hΔ hI hσ
      have hv' := iv' Δ I σ hΔ hI hσ
      simp only [Exp.tr, Exp.wk_tr_lift, lift_zero, Tm.valueAt_tr, Tm.tr_inst] at hp hv hv' ⊢
      exact .fnExtBeta (hI.rules.functions t) (hI.rules.extBeta t') (iA Δ I σ hΔ hI hσ)
        (iB _ _ _ hc (hI.wk hc) (hσ.lift hc)) (ih Δ I σ hΔ hI hσ)
        (ih' Δ I σ hΔ hI hσ) hp (ia Δ I σ hΔ hI hσ) hv hv'
  | fnExtEta t t' u _ _ _ _ _ _ iA iB ih ih' ip iv =>
      intro Δ I σ hΔ hI hσ
      have hc := hΔ.cons (iA Δ I σ hΔ hI hσ)
      have hv := iv _ _ _ hc (hI.wk hc) (hσ.lift hc)
      simp only [Exp.tr, Tm.valueVar_tr, Exp.wk_tr_lift, lift_zero] at hv
      simp only [Exp.tr, Tm.values_tr]
      exact .fnExtEta (hI.rules.functions t) (hI.rules.extBeta t') (hI.rules.extEta u)
        (iA Δ I σ hΔ hI hσ) (iB _ _ _ hc (hI.wk hc) (hσ.lift hc)) (ih Δ I σ hΔ hI hσ)
        (ih' Δ I σ hΔ hI hσ) (ip Δ I σ hΔ hI hσ) hv
  | fnExtTriangle t t' u u' _ _ _ _ _ _ _ _ iA iB ih ih' ip ia iv iv' =>
      intro Δ I σ hΔ hI hσ
      have hc := hΔ.cons (iA Δ I σ hΔ hI hσ)
      have hv := iv Δ I σ hΔ hI hσ
      have hv' := iv' Δ I σ hΔ hI hσ
      simp only [Exp.tr, Tm.valueAt_tr, Tm.values_tr, Tm.extEta_tr, Tm.extEtaBeta_tr,
        Tm.tr_inst] at hv hv' ⊢
      exact .fnExtTriangle (hI.rules.functions t) (hI.rules.extBeta t') (hI.rules.extEta u)
        (hI.rules.extTriangle u') (iA Δ I σ hΔ hI hσ) (iB _ _ _ hc (hI.wk hc) (hσ.lift hc))
        (ih Δ I σ hΔ hI hσ) (ih' Δ I σ hΔ hI hσ) (ip Δ I σ hΔ hI hσ) (ia Δ I σ hΔ hI hσ) hv hv'
  | fnExtReflTriangle t t' u u' _ _ _ _ _ _ iA iB ih ia iv iv' =>
      intro Δ I σ hΔ hI hσ
      have hc := hΔ.cons (iA Δ I σ hΔ hI hσ)
      have hv := iv Δ I σ hΔ hI hσ
      have hv' := iv' Δ I σ hΔ hI hσ
      rw [Ty.valueRule_tr] at hv hv'
      rw [Tm.valueRuleRefl_tr] at hv'
      rw [Exp.tr, Ty.valueRule_tr, Tm.valueRuleRefl_tr]
      simp only [Exp.tr, Tm.reflFam_tr] at hv hv' ⊢
      exact .fnExtReflTriangle (hI.rules.functions t) (hI.rules.extBeta t') (hI.rules.extRefl u)
        (hI.rules.extReflTriangle u') (iA Δ I σ hΔ hI hσ) (iB _ _ _ hc (hI.wk hc) (hσ.lift hc))
        (ih Δ I σ hΔ hI hσ) (ia Δ I σ hΔ hI hσ) hv hv'
  | univ t _ => exact fun Δ I σ hΔ hI _ => .univ (hI.rules.univ t) hΔ
  | el t _ ih => exact fun Δ I σ hΔ hI hσ => .el (hI.rules.univ t) (ih Δ I σ hΔ hI hσ)
  | code t s _ ih =>
      exact fun Δ I σ hΔ hI hσ => .code (hI.rules.univ t) (s.tr I σ) (ih Δ I σ hΔ hI hσ)
  | pack t s _ _ iA ia =>
      exact fun Δ I σ hΔ hI hσ => .pack (hI.rules.univ t) (s.tr I σ) (iA Δ I σ hΔ hI hσ)
        (ia Δ I σ hΔ hI hσ)
  | unpack t s _ _ iA ia =>
      exact fun Δ I σ hΔ hI hσ => .unpack (hI.rules.univ t) (s.tr I σ) (iA Δ I σ hΔ hI hσ)
        (ia Δ I σ hΔ hI hσ)
  | unpackPack t s _ _ iA ia =>
      exact fun Δ I σ hΔ hI hσ => .unpackPack (hI.rules.univ t) (s.tr I σ) (iA Δ I σ hΔ hI hσ)
        (ia Δ I σ hΔ hI hσ)
  | packUnpack t s _ _ iA ia =>
      exact fun Δ I σ hΔ hI hσ => .packUnpack (hI.rules.univ t) (s.tr I σ) (iA Δ I σ hΔ hI hσ)
        (ia Δ I σ hΔ hI hσ)
  | codeTriangle t t' s _ _ _ _ iA ix iv iv' =>
      intro Δ I σ hΔ hI hσ
      have hv := iv Δ I σ hΔ hI hσ
      have hv' := iv' Δ I σ hΔ hI hσ
      simp only [Exp.tr, Tm.unpackEta_tr] at hv hv' ⊢
      exact .codeTriangle (hI.rules.univ t) (hI.rules.codeTriangle t') (s.tr I σ)
        (iA Δ I σ hΔ hI hσ) (ix Δ I σ hΔ hI hσ) hv hv'
  | ua t t' _ _ _ _ _ _ ia ib ih ig ip iq =>
      intro Δ I σ hΔ hI hσ
      have hf := ih Δ I σ hΔ hI hσ
      have hg := ig Δ I σ hΔ hI hσ
      have hp := ip Δ I σ hΔ hI hσ
      have hq := iq Δ I σ hΔ hI hσ
      simp only [Exp.tr, Exp.wk_tr_lift, lift_zero] at hf hg hp hq
      exact .ua (hI.rules.univ t) (hI.rules.functions t') (ia Δ I σ hΔ hI hσ)
        (ib Δ I σ hΔ hI hσ) hf hg hp hq
  | uaBeta t t' _ _ _ _ _ _ _ ia ib ih ig ip iq ix =>
      intro Δ I σ hΔ hI hσ
      have hf := ih Δ I σ hΔ hI hσ
      have hg := ig Δ I σ hΔ hI hσ
      have hp := ip Δ I σ hΔ hI hσ
      have hq := iq Δ I σ hΔ hI hσ
      simp only [Exp.tr, Exp.wk_tr_lift, lift_zero, Tm.transport_tr] at hf hg hp hq ⊢
      exact .uaBeta (hI.rules.univ t) (hI.rules.functions t') (ia Δ I σ hΔ hI hσ)
        (ib Δ I σ hΔ hI hσ) hf hg hp hq (ix Δ I σ hΔ hI hσ)
  | isSet t s _ _ _ iA ip iq =>
      exact fun Δ I σ hΔ hI hσ => .isSet (hI.rules.sets t) (s.tr I σ) (iA Δ I σ hΔ hI hσ)
        (ip Δ I σ hΔ hI hσ) (iq Δ I σ hΔ hI hσ)
  | nat t _ => exact fun Δ I σ hΔ hI _ => .nat (hI.rules.numbers t) hΔ
  | zero t _ => exact fun Δ I σ hΔ hI _ => .zero (hI.rules.numbers t) hΔ
  | succ t _ ih => exact fun Δ I σ hΔ hI hσ => .succ (hI.rules.numbers t) (ih Δ I σ hΔ hI hσ)
  | natRec t _ _ _ _ iC iz is i =>
      intro Δ I σ hΔ hI hσ
      have hc := hΔ.cons (.nat (hI.rules.numbers t) hΔ)
      have hC := iC _ _ _ hc (hI.wk hc) (hσ.lift (A := .nat) hc)
      have hz := iz Δ I σ hΔ hI hσ
      have hs := is _ _ _ (hc.cons hC) ((hI.wk hc).wk (hc.cons hC))
        ((hσ.lift (A := .nat) hc).lift (hc.cons hC))
      rw [Tm.tr_inst] at hz ⊢
      rw [Ty.atSucc_tr] at hs
      exact .natRec (hI.rules.numbers t) hC hz hs (i Δ I σ hΔ hI hσ)
  | zeroBeta t _ _ _ iC iz is =>
      intro Δ I σ hΔ hI hσ
      have hc := hΔ.cons (.nat (hI.rules.numbers t) hΔ)
      have hC := iC _ _ _ hc (hI.wk hc) (hσ.lift (A := .nat) hc)
      have hz := iz Δ I σ hΔ hI hσ
      have hs := is _ _ _ (hc.cons hC) ((hI.wk hc).wk (hc.cons hC))
        ((hσ.lift (A := .nat) hc).lift (hc.cons hC))
      simp only [Exp.tr, Tm.tr_inst] at hz ⊢
      rw [Ty.atSucc_tr] at hs
      exact .zeroBeta (hI.rules.numbers t) hC hz hs
  | succBeta t _ _ _ _ iC iz is i =>
      intro Δ I σ hΔ hI hσ
      have hc := hΔ.cons (.nat (hI.rules.numbers t) hΔ)
      have hC := iC _ _ _ hc (hI.wk hc) (hσ.lift (A := .nat) hc)
      have hz := iz Δ I σ hΔ hI hσ
      have hs := is _ _ _ (hc.cons hC) ((hI.wk hc).wk (hc.cons hC))
        ((hσ.lift (A := .nat) hc).lift (hc.cons hC))
      simp only [Exp.tr, Tm.tr_inst, Tm.tr_inst₂] at hz ⊢
      rw [Ty.atSucc_tr] at hs
      exact .succBeta (hI.rules.numbers t) hC hz hs (i Δ I σ hΔ hI hσ)
  | split t _ _ _ _ _ iA iB iC ih is =>
      intro Δ I σ hΔ hI hσ
      have hA := iA Δ I σ hΔ hI hσ
      have hc := hΔ.cons hA
      have hB := iB _ _ _ hc (hI.wk hc) (hσ.lift hc)
      have hP := hΔ.cons (.sig hA hB)
      have hC := iC _ _ _ hP (hI.wk hP) (hσ.lift (A := .sig _ _) hP)
      have hh := ih _ _ _ (hc.cons hB) ((hI.wk hc).wk (hc.cons hB)) ((hσ.lift hc).lift (hc.cons hB))
      rw [Exp.atPair_tr] at hh
      rw [Tm.tr_inst]
      exact .split (hI.rules.split t) hA hB hC hh (is Δ I σ hΔ hI hσ)
  | splitBeta t _ _ _ _ _ _ iA iB iC ih ia ib =>
      intro Δ I σ hΔ hI hσ
      have hA := iA Δ I σ hΔ hI hσ
      have hc := hΔ.cons hA
      have hB := iB _ _ _ hc (hI.wk hc) (hσ.lift hc)
      have hP := hΔ.cons (.sig hA hB)
      have hC := iC _ _ _ hP (hI.wk hP) (hσ.lift (A := .sig _ _) hP)
      have hh := ih _ _ _ (hc.cons hB) ((hI.wk hc).wk (hc.cons hB)) ((hσ.lift hc).lift (hc.cons hB))
      have hb := ib Δ I σ hΔ hI hσ
      rw [Exp.atPair_tr] at hh
      simp only [Exp.tr, Tm.tr_inst, Tm.tr_inst₂] at hb ⊢
      exact .splitBeta (hI.rules.split t) hA hB hC hh (ia Δ I σ hΔ hI hσ) hb

end Derivable

end ComputationalPaths.DependentPath
