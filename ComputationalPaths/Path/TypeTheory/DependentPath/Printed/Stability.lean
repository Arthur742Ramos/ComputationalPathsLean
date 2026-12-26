/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Printed.Typing

/-!
# The structural rules for the printed theory

The figures state each rule for variables, and weakening and substitution are rules of the theory.
In `Printed/Typing.lean` the rules are stated for arbitrary terms, and here weakening and
substitution are theorems.

* `Derivable.wk_ty`, `Derivable.wk_tm`: weakening by one variable.
* `Derivable.subst_ty`, `Derivable.subst_tm`: typing is stable under substitution, and
  `Derivable.inst_ty`, `Derivable.inst_tm` for the last variable.
-/

namespace ComputationalPaths.DependentPath.Printed

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {k : Kind}

/-! ## Substitution in the defined operations -/

theorem wk_subst_lift (t : Exp G k) (σ : Nat → Tm G) :
    t.wk.subst (lift σ) = (t.subst σ).wk := by
  rw [Exp.wk, Exp.subst_ren, Exp.wk, Exp.ren_subst]; rfl

theorem wkUnder_subst (t : Exp G k) (σ : Nat → Tm G) :
    t.wkUnder.subst (lift (lift σ)) = (t.subst (lift σ)).wkUnder := by
  rw [Exp.wkUnder, Exp.subst_ren, Exp.wkUnder, Exp.ren_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | i)
  · rfl
  · simp only [liftRen_succ, lift_succ, Exp.wk, Exp.ren_ren]

theorem inst_subst (t : Exp G k) (a : Tm G) (σ : Nat → Tm G) :
    (t.subst (inst a)).subst σ = (t.subst (lift σ)).subst (inst (a.subst σ)) := by
  rw [Exp.subst_subst, Exp.subst_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | i)
  · rfl
  · exact (Exp.wk_inst (σ i) _).symm

theorem wk_wk_inst₂ (t : Exp G k) (a b : Tm G) : t.wk.wk.subst (inst₂ a b) = t := by
  rw [Exp.wk, Exp.subst_ren, Exp.wk, Exp.subst_ren]; exact t.subst_var

theorem wk_wk_wk_inst₃ (t : Exp G k) (a b p : Tm G) : t.wk.wk.wk.subst (inst₃ a b p) = t := by
  rw [Exp.wk, Exp.subst_ren, Exp.wk, Exp.subst_ren, Exp.wk, Exp.subst_ren]; exact t.subst_var

theorem inst₂_subst (t : Exp G k) (a b : Tm G) (σ : Nat → Tm G) :
    (t.subst (inst₂ a b)).subst σ =
      (t.subst (lift (lift σ))).subst (inst₂ (a.subst σ) (b.subst σ)) := by
  rw [Exp.subst_subst, Exp.subst_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | _ | i)
  · rfl
  · rfl
  · exact (wk_wk_inst₂ (σ i) _ _).symm

theorem inst₃_subst (t : Exp G k) (a b p : Tm G) (σ : Nat → Tm G) :
    (t.subst (inst₃ a b p)).subst σ =
      (t.subst (lift (lift (lift σ)))).subst (inst₃ (a.subst σ) (b.subst σ) (p.subst σ)) := by
  rw [Exp.subst_subst, Exp.subst_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | _ | _ | i)
  · rfl
  · rfl
  · rfl
  · exact (wk_wk_wk_inst₃ (σ i) _ _ _).symm

theorem Ty.onRefl_subst (C : Ty G) (σ : Nat → Tm G) :
    (Ty.onRefl C).subst (lift σ) = Ty.onRefl (C.subst (lift (lift (lift σ)))) := by
  rw [Ty.onRefl, Ty.onRefl, Exp.subst_subst, Exp.subst_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | _ | _ | i)
  · rfl
  · rfl
  · rfl
  · simp only [cons_succ, lift_succ, Exp.subst, Exp.wk, Exp.subst_ren]
    exact Exp.ren_eq_subst _ _

theorem Ty.onPair_subst (B C : Ty G) (σ : Nat → Tm G) :
    (Ty.onPair B C).subst (lift (lift σ)) = Ty.onPair (B.subst (lift σ)) (C.subst (lift σ)) := by
  rw [Ty.onPair, Ty.onPair, Exp.subst_subst, Exp.subst_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | i)
  · simp only [cons_zero, lift_zero, Exp.subst, wkUnder_subst]; rfl
  · simp only [cons_succ, lift_succ, Exp.subst, Exp.wk, Exp.ren_ren, Exp.subst_ren]
    exact Exp.ren_eq_subst _ _

namespace Tm

theorem symm_subst (A : Ty G) (a b p : Tm G) (σ : Nat → Tm G) :
    (symm A a b p).subst σ = symm (A.subst σ) (a.subst σ) (b.subst σ) (p.subst σ) := by
  simp only [symm, Exp.subst, wk_subst_lift]; rfl

theorem ap_subst (X : Ty G) (t a b p : Tm G) (σ : Nat → Tm G) :
    (ap X t a b p).subst σ =
      ap (X.subst σ) (t.subst (lift σ)) (a.subst σ) (b.subst σ) (p.subst σ) := by
  simp only [ap, Exp.subst, wk_subst_lift, wkUnder_subst]

theorem valueAt_subst (B : Ty G) (f g p a : Tm G) (σ : Nat → Tm G) :
    (valueAt B f g p a).subst σ =
      valueAt (B.subst (lift σ)) (f.subst σ) (g.subst σ) (p.subst σ) (a.subst σ) := by
  simp only [valueAt, ap_subst, inst_subst, Exp.subst, wk_subst_lift]; rfl

theorem values_subst (A B : Ty G) (f g p : Tm G) (σ : Nat → Tm G) :
    (values A B f g p).subst σ =
      values (A.subst σ) (B.subst (lift σ)) (f.subst σ) (g.subst σ) (p.subst σ) := by
  simp only [values, Exp.subst, valueAt_subst, wk_subst_lift, wkUnder_subst]; rfl

theorem pushFn_subst (B : Ty G) (a b p : Tm G) (σ : Nat → Tm G) : (pushFn B a b p).subst σ =
    pushFn (B.subst (lift σ)) (a.subst σ) (b.subst σ) (p.subst σ) := by
  simp only [pushFn, Exp.subst, wk_subst_lift, wkUnder_subst]; rfl

theorem pullFn_subst (B : Ty G) (a b p : Tm G) (σ : Nat → Tm G) : (pullFn B a b p).subst σ =
    pullFn (B.subst (lift σ)) (a.subst σ) (b.subst σ) (p.subst σ) := by
  simp only [pullFn, Exp.subst, wk_subst_lift, wkUnder_subst]; rfl

theorem pull_subst (B : Ty G) (a b p y : Tm G) (σ : Nat → Tm G) : (pull B a b p y).subst σ =
    pull (B.subst (lift σ)) (a.subst σ) (b.subst σ) (p.subst σ) (y.subst σ) := by
  simp only [pull, Exp.subst, pullFn_subst]

end Tm

theorem Ty.pointwise_subst (A B : Ty G) (f g : Tm G) (σ : Nat → Tm G) :
    (Ty.pointwise A B f g).subst σ =
      Ty.pointwise (A.subst σ) (B.subst (lift σ)) (f.subst σ) (g.subst σ) := by
  simp only [Ty.pointwise, Exp.subst, wk_subst_lift]; rfl

/-! ## Stability

Renamings and substitutions are treated together.  The proof uses only that they give a typed term
for each variable, and that they can be weakened and extended under a binder. -/

variable {P : PairForm}

/-- What a class `V` of maps between contexts says about each judgement. -/
def Stable (P : PairForm) (V : Ctx G → Ctx G → (Nat → Tm G) → Prop) : Judgement G → Prop
  | ctx _ => True
  | ty Γ A => ∀ Δ σ, Derivable P (ctx Δ) → V Γ Δ σ → Derivable P (ty Δ (A.subst σ))
  | tm Γ a A => ∀ Δ σ, Derivable P (ctx Δ) → V Γ Δ σ →
      Derivable P (tm Δ (a.subst σ) (A.subst σ))

namespace Derivable

/-- A class of maps between contexts that can be weakened and extended under a binder. -/
structure Maps (P : PairForm) (V : Ctx G → Ctx G → (Nat → Tm G) → Prop) : Prop where
  /-- The terms are typed. -/
  var {Γ Δ : Ctx G} {σ : Nat → Tm G} {i : Nat} {A : Ty G} : V Γ Δ σ → Derivable P (ctx Δ) →
    Lookup Γ i A → Derivable P (tm Δ (σ i) (A.subst σ))
  /-- Weakening. -/
  wk {Γ Δ : Ctx G} {σ : Nat → Tm G} {B : Ty G} : V Γ Δ σ → Derivable P (ctx (B :: Δ)) →
    V Γ (B :: Δ) fun i => (σ i).wk
  /-- Extension under a binder. -/
  lift {Γ Δ : Ctx G} {σ : Nat → Tm G} {A : Ty G} : V Γ Δ σ →
    Derivable P (ctx (A.subst σ :: Δ)) → V (A :: Γ) (A.subst σ :: Δ) (lift σ)

/-- The context of a motive, after a map of contexts. -/
private theorem Maps.pathCtx {V : Ctx G → Ctx G → (Nat → Tm G) → Prop} (H : Maps P V)
    {Γ Δ : Ctx G} {A : Ty G} {σ : Nat → Tm G} (hA : Stable P V (ty Γ A))
    (hΔ : Derivable P (ctx Δ)) (hσ : V Γ Δ σ) :
    Derivable P (ctx (Printed.pathCtx Δ (A.subst σ))) ∧
      V (Printed.pathCtx Γ A) (Printed.pathCtx Δ (A.subst σ)) (Printed.lift (Printed.lift
        (Printed.lift σ))) := by
  have e : ∀ τ : Nat → Tm G, A.subst (fun i => (τ i).wk) = (A.subst τ).wk := fun τ =>
    (Exp.ren_subst A τ _).symm
  have c₁ := hΔ.cons (hA Δ σ hΔ hσ)
  have h₁ := hA _ _ c₁ (H.wk hσ c₁)
  rw [e] at h₁
  have c₂ := c₁.cons h₁
  have h₂ := hA _ _ c₂ (H.wk (H.wk hσ c₁) c₂)
  rw [e, e] at h₂
  have c₃ := c₂.cons (.id h₂ (.var c₂ (.succ .zero)) (.var c₂ .zero))
  have v₂ := H.lift (A := A.wk) (H.lift hσ c₁) (by rwa [wk_subst_lift])
  rw [wk_subst_lift] at v₂
  have v₃ := H.lift (A := .id A.wk.wk (.var 1) (.var 0)) v₂ (by
    simp only [Exp.subst, wk_subst_lift]; exact c₃)
  simp only [Exp.subst, wk_subst_lift] at v₃
  exact ⟨c₃, v₃⟩

theorem stable {V : Ctx G → Ctx G → (Nat → Tm G) → Prop} (H : Maps P V) {j : Judgement G}
    (h : Derivable P j) : Stable P V j := by
  induction h with
  | nil => trivial
  | cons => trivial
  | var _ l => exact fun Δ σ hΔ hσ => H.var hσ hΔ l
  | base => exact fun Δ σ hΔ _ => .base hΔ
  | vertex v => exact fun Δ σ hΔ _ => .vertex v hΔ
  | edge e => exact fun Δ σ hΔ _ => .edge e hΔ
  | id _ _ _ iA ia ib => exact fun Δ σ hΔ hσ => .id (iA Δ σ hΔ hσ) (ia Δ σ hΔ hσ) (ib Δ σ hΔ hσ)
  | refl _ _ iA ia => exact fun Δ σ hΔ hσ => .refl (iA Δ σ hΔ hσ) (ia Δ σ hΔ hσ)
  | J _ _ _ _ _ _ iA iC iq ia ib ip =>
    intro Δ σ hΔ hσ
    obtain ⟨hc, hs⟩ := H.pathCtx iA hΔ hσ
    have hc' := hΔ.cons (iA Δ σ hΔ hσ)
    have hq := iq _ _ hc' (H.lift hσ hc')
    rw [Ty.onRefl_subst] at hq
    rw [inst₃_subst]
    exact .J (iA Δ σ hΔ hσ) (iC _ _ hc hs) hq (ia Δ σ hΔ hσ) (ib Δ σ hΔ hσ) (ip Δ σ hΔ hσ)
  | jBeta _ _ _ _ iA iC iq ia =>
    intro Δ σ hΔ hσ
    obtain ⟨hc, hs⟩ := H.pathCtx iA hΔ hσ
    have hc' := hΔ.cons (iA Δ σ hΔ hσ)
    have hq := iq _ _ hc' (H.lift hσ hc')
    rw [Ty.onRefl_subst] at hq
    simp only [Exp.subst, inst₃_subst, inst_subst]
    exact .jBeta (iA Δ σ hΔ hσ) (iC _ _ hc hs) hq (ia Δ σ hΔ hσ)
  | pi _ _ iA iB =>
    intro Δ σ hΔ hσ
    have hc := hΔ.cons (iA Δ σ hΔ hσ)
    exact .pi (iA Δ σ hΔ hσ) (iB _ _ hc (H.lift hσ hc))
  | app _ _ _ _ iA iB ih ia =>
    intro Δ σ hΔ hσ
    have hc := hΔ.cons (iA Δ σ hΔ hσ)
    rw [inst_subst]
    exact .app (iA Δ σ hΔ hσ) (iB _ _ hc (H.lift hσ hc)) (ih Δ σ hΔ hσ) (ia Δ σ hΔ hσ)
  | lam _ _ _ iA iB ib =>
    intro Δ σ hΔ hσ
    have hc := hΔ.cons (iA Δ σ hΔ hσ)
    exact .lam (iA Δ σ hΔ hσ) (iB _ _ hc (H.lift hσ hc)) (ib _ _ hc (H.lift hσ hc))
  | lamBeta _ _ _ _ iA iB ib ia =>
    intro Δ σ hΔ hσ
    have hc := hΔ.cons (iA Δ σ hΔ hσ)
    simp only [Exp.subst, inst_subst]
    exact .lamBeta (iA Δ σ hΔ hσ) (iB _ _ hc (H.lift hσ hc)) (ib _ _ hc (H.lift hσ hc))
      (ia Δ σ hΔ hσ)
  | funext _ _ _ _ _ iA iB ih ig ip =>
    intro Δ σ hΔ hσ
    have hc := hΔ.cons (iA Δ σ hΔ hσ)
    have hp := ip Δ σ hΔ hσ
    rw [Ty.pointwise_subst] at hp
    exact .funext (iA Δ σ hΔ hσ) (iB _ _ hc (H.lift hσ hc)) (ih Δ σ hΔ hσ) (ig Δ σ hΔ hσ) hp
  | funextBeta _ _ _ _ _ iA iB ih ig ip =>
    intro Δ σ hΔ hσ
    have hc := hΔ.cons (iA Δ σ hΔ hσ)
    have hp := ip Δ σ hΔ hσ
    rw [Ty.pointwise_subst] at hp
    have := funextBeta (iA Δ σ hΔ hσ) (iB _ _ hc (H.lift hσ hc)) (ih Δ σ hΔ hσ)
      (ig Δ σ hΔ hσ) hp
    rw [← Exp.subst, ← Ty.pointwise_subst, ← Tm.values_subst] at this
    exact this
  | funextEta _ _ _ _ _ iA iB ih ig ip =>
    intro Δ σ hΔ hσ
    have hc := hΔ.cons (iA Δ σ hΔ hσ)
    simp only [Exp.subst, Tm.values_subst]
    exact .funextEta (iA Δ σ hΔ hσ) (iB _ _ hc (H.lift hσ hc)) (ih Δ σ hΔ hσ) (ig Δ σ hΔ hσ)
      (ip Δ σ hΔ hσ)
  | sig _ _ iA iB =>
    intro Δ σ hΔ hσ
    have hc := hΔ.cons (iA Δ σ hΔ hσ)
    exact .sig (iA Δ σ hΔ hσ) (iB _ _ hc (H.lift hσ hc))
  | pair _ _ _ _ iA iB ia ib =>
    intro Δ σ hΔ hσ
    have hc := hΔ.cons (iA Δ σ hΔ hσ)
    have hb := ib Δ σ hΔ hσ
    rw [inst_subst] at hb
    exact .pair (iA Δ σ hΔ hσ) (iB _ _ hc (H.lift hσ hc)) (ia Δ σ hΔ hσ) hb
  | split t _ _ _ _ _ iA iB iC ic is =>
    intro Δ σ hΔ hσ
    have hc := hΔ.cons (iA Δ σ hΔ hσ)
    have hB := iB _ _ hc (H.lift hσ hc)
    have hc₂ := hc.cons hB
    have hs := hΔ.cons (.sig (iA Δ σ hΔ hσ) hB)
    have hh := ic _ _ hc₂ (H.lift (H.lift hσ hc) hc₂)
    rw [Ty.onPair_subst] at hh
    rw [inst_subst]
    exact .split t (iA Δ σ hΔ hσ) hB (iC _ _ hs (H.lift (A := .sig _ _) hσ hs)) hh (is Δ σ hΔ hσ)
  | splitBeta t _ _ _ _ _ _ iA iB iC ic ia ib =>
    intro Δ σ hΔ hσ
    have hc := hΔ.cons (iA Δ σ hΔ hσ)
    have hB := iB _ _ hc (H.lift hσ hc)
    have hc₂ := hc.cons hB
    have hs := hΔ.cons (.sig (iA Δ σ hΔ hσ) hB)
    have hh := ic _ _ hc₂ (H.lift (H.lift hσ hc) hc₂)
    have hb := ib Δ σ hΔ hσ
    rw [Ty.onPair_subst] at hh
    simp only [Exp.subst, inst_subst, inst₂_subst] at hb ⊢
    exact .splitBeta t (iA Δ σ hΔ hσ) hB (iC _ _ hs (H.lift (A := .sig _ _) hσ hs)) hh
      (ia Δ σ hΔ hσ) hb
  | fst t _ _ _ iA iB is =>
    intro Δ σ hΔ hσ
    have hc := hΔ.cons (iA Δ σ hΔ hσ)
    exact .fst t (iA Δ σ hΔ hσ) (iB _ _ hc (H.lift hσ hc)) (is Δ σ hΔ hσ)
  | snd t _ _ _ iA iB is =>
    intro Δ σ hΔ hσ
    have hc := hΔ.cons (iA Δ σ hΔ hσ)
    rw [inst_subst]
    exact .snd t (iA Δ σ hΔ hσ) (iB _ _ hc (H.lift hσ hc)) (is Δ σ hΔ hσ)
  | fstBeta t _ _ _ _ iA iB ia ib =>
    intro Δ σ hΔ hσ
    have hc := hΔ.cons (iA Δ σ hΔ hσ)
    have hb := ib Δ σ hΔ hσ
    rw [inst_subst] at hb
    exact .fstBeta t (iA Δ σ hΔ hσ) (iB _ _ hc (H.lift hσ hc)) (ia Δ σ hΔ hσ) hb
  | sndBeta t _ _ _ _ iA iB ia ib =>
    intro Δ σ hΔ hσ
    have hc := hΔ.cons (iA Δ σ hΔ hσ)
    have hb := ib Δ σ hΔ hσ
    simp only [Exp.subst, inst_subst, Tm.pull_subst] at hb ⊢
    exact .sndBeta t (iA Δ σ hΔ hσ) (iB _ _ hc (H.lift hσ hc)) (ia Δ σ hΔ hσ) hb
  | pairEta t _ _ _ iA iB is =>
    intro Δ σ hΔ hσ
    have hc := hΔ.cons (iA Δ σ hΔ hσ)
    exact .pairEta t (iA Δ σ hΔ hσ) (iB _ _ hc (H.lift hσ hc)) (is Δ σ hΔ hσ)

/-! ### Renaming and substitution -/

/-- `ρ` sends the variables of `Γ` to variables of `Δ` of the renamed types. -/
def RenOk (Γ Δ : Ctx G) (ρ : Nat → Nat) : Prop :=
  ∀ i A, Lookup Γ i A → Lookup Δ (ρ i) (A.ren ρ)

theorem maps_ren : Maps (G := G) P fun Γ Δ σ => ∃ ρ, RenOk Γ Δ ρ ∧ σ = fun i => .var (ρ i) where
  var := by
    rintro Γ Δ _ i A ⟨ρ, h, rfl⟩ hΔ l
    rw [← Exp.ren_eq_subst]
    exact .var hΔ (h _ _ l)
  wk := by
    rintro Γ Δ _ B ⟨ρ, h, rfl⟩ _
    refine ⟨fun i => ρ i + 1, fun i A l => ?_, rfl⟩
    have := Lookup.succ (B := B) (h _ _ l)
    rwa [Exp.wk, Exp.ren_ren] at this
  lift := by
    rintro Γ Δ _ A ⟨ρ, h, rfl⟩ _
    refine ⟨liftRen ρ, fun i B l => ?_, Exp.lift_var_comp ρ⟩
    have e : ∀ B : Ty G, B.wk.ren (liftRen ρ) = (B.ren ρ).wk := fun B => by
      simp only [Exp.wk, Exp.ren_ren]; rfl
    cases l with
    | zero => rw [e, ← Exp.ren_eq_subst]; exact .zero
    | succ l => rw [e]; exact .succ (h _ _ l)

variable {Γ Δ : Ctx G} {A B X : Ty G} {a b c f g p q x : Tm G}

/-- Weakening of types. -/
theorem wk_ty (h : Derivable P (ty Γ A)) (hB : Derivable P (ctx (B :: Γ))) :
    Derivable P (ty (B :: Γ) A.wk) := by
  rw [Exp.wk, Exp.ren_eq_subst]
  exact h.stable maps_ren _ _ hB ⟨_, fun _ _ l => .succ l, rfl⟩

/-- Weakening of terms. -/
theorem wk_tm (h : Derivable P (tm Γ a A)) (hB : Derivable P (ctx (B :: Γ))) :
    Derivable P (tm (B :: Γ) a.wk A.wk) := by
  rw [Exp.wk, Exp.wk, Exp.ren_eq_subst, Exp.ren_eq_subst]
  exact h.stable maps_ren _ _ hB ⟨_, fun _ _ l => .succ l, rfl⟩

/-- `σ` sends the variables of `Γ` to terms of the substituted types in `Δ`. -/
def SubOk (P : PairForm) (Γ Δ : Ctx G) (σ : Nat → Tm G) : Prop :=
  ∀ i A, Lookup Γ i A → Derivable P (tm Δ (σ i) (A.subst σ))

theorem maps_sub : Maps (G := G) P (SubOk P) where
  var h _ l := h _ _ l
  wk h hB i A l := by
    have := (h i A l).wk_tm hB
    rwa [Exp.wk, Exp.wk, Exp.ren_subst] at this
  lift h hA i B l := by
    cases l with
    | zero => rw [wk_subst_lift]; exact .var hA .zero
    | succ l => rw [wk_subst_lift]; exact (h _ _ l).wk_tm hA

/-- **Substitution in types.** -/
theorem subst_ty {σ : Nat → Tm G} (h : Derivable P (ty Γ A)) (hΔ : Derivable P (ctx Δ))
    (hσ : SubOk P Γ Δ σ) : Derivable P (ty Δ (A.subst σ)) := h.stable maps_sub _ _ hΔ hσ

/-- **Substitution in terms.** -/
theorem subst_tm {σ : Nat → Tm G} (h : Derivable P (tm Γ a A)) (hΔ : Derivable P (ctx Δ))
    (hσ : SubOk P Γ Δ σ) : Derivable P (tm Δ (a.subst σ) (A.subst σ)) :=
  h.stable maps_sub _ _ hΔ hσ

theorem subOk_inst (hΓ : Derivable P (ctx Γ)) (ha : Derivable P (tm Γ a A)) :
    SubOk P (A :: Γ) Γ (inst a) := fun i C l => by
  cases l with
  | zero => rw [Exp.wk_inst]; exact ha
  | succ l => rw [Exp.wk_inst]; exact .var hΓ l

theorem inst_ty (hΓ : Derivable P (ctx Γ)) (hB : Derivable P (ty (A :: Γ) B))
    (ha : Derivable P (tm Γ a A)) : Derivable P (ty Γ (B.subst (inst a))) :=
  hB.subst_ty hΓ (subOk_inst hΓ ha)

theorem inst_tm (hΓ : Derivable P (ctx Γ)) (hb : Derivable P (tm (A :: Γ) b B))
    (ha : Derivable P (tm Γ a A)) : Derivable P (tm Γ (b.subst (inst a)) (B.subst (inst a))) :=
  hb.subst_tm hΓ (subOk_inst hΓ ha)

end Derivable

end ComputationalPaths.DependentPath.Printed
