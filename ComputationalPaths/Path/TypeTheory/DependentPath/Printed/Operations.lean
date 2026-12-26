/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Printed.Stability

/-!
# Operations on paths by the printed rules

The inverse of a path, transport, composition, and the action of a term on a path are defined by
path induction with two free ends (`Printed/Syntax.lean`).  This file proves that they have the
expected types, in every context and for both printed forms of the rules for pairs.

* `Derivable.symm`, `Derivable.trans`, `Derivable.push`, `Derivable.ap`, `Derivable.valueAt`,
  `Derivable.values`.
* `Derivable.quote`: a base path gives a path between the two atomic terms.
-/

namespace ComputationalPaths.DependentPath.Printed

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {k : Kind}

theorem onRefl_wk₃ (t : Exp G k) (σ : Nat → Tm G) (h : ∀ i, σ (i + 3) = .var (i + 1)) :
    t.wk.wk.wk.subst σ = t.wk := by
  simp only [Exp.wk, Exp.subst_ren]
  rw [Exp.ren_eq_subst]
  exact Exp.subst_congr _ h

theorem wkUnder_inst (t : Exp G k) (a : Tm G) :
    t.wkUnder.subst (inst a.wk) = (t.subst (inst a)).wk := by
  simp only [Exp.wk, Exp.wkUnder, Exp.subst_ren, Exp.ren_subst]
  exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)

theorem wkUnder_inst_zero (t : Exp G k) : t.wkUnder.subst (inst (.var 0)) = t := by
  rw [Exp.wkUnder, Exp.subst_ren]
  exact (Exp.subst_congr _ (by rintro (_ | i) <;> rfl)).trans t.subst_var

/-- A term with one variable, at the first of two ends. -/
theorem start_inst₃ (t : Exp G k) (a b p : Tm G) :
    t.wk.wk.subst (inst₃ a b p) = t.subst (inst a) := by
  rw [Exp.wk, Exp.subst_ren, Exp.wk, Exp.subst_ren]
  exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)

/-- A term with one variable, at the second of two ends. -/
theorem end_inst₃ (t : Exp G k) (a b p : Tm G) :
    t.wkUnder.wk.subst (inst₃ a b p) = t.subst (inst b) := by
  rw [Exp.wk, Exp.subst_ren, Exp.wkUnder, Exp.subst_ren]
  exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)

/-- The substitution of `Ty.onRefl`. -/
private abbrev diag : Nat → Tm G :=
  cons (.refl (.var 0)) (cons (.var 0) (cons (.var 0) fun i => .var (i + 1)))

private theorem start_diag (t : Exp G k) : t.wk.wk.subst diag = t := by
  rw [Exp.wk, Exp.subst_ren, Exp.wk, Exp.subst_ren]
  exact (Exp.subst_congr _ (by rintro (_ | i) <;> rfl)).trans t.subst_var

private theorem end_diag (t : Exp G k) : t.wkUnder.wk.subst diag = t := by
  rw [Exp.wk, Exp.subst_ren, Exp.wkUnder, Exp.subst_ren]
  exact (Exp.subst_congr _ (by rintro (_ | i) <;> rfl)).trans t.subst_var

namespace Derivable

variable {P : PairForm} {Γ : Ctx G} {A B X : Ty G} {a b c f g p q t x : Tm G}

theorem pathCtx (hΓ : Derivable P (ctx Γ)) (hA : Derivable P (ty Γ A)) :
    Derivable P (ctx (Printed.pathCtx Γ A)) := by
  have c₁ := hΓ.cons hA
  have c₂ := c₁.cons (hA.wk_ty c₁)
  exact c₂.cons (.id ((hA.wk_ty c₁).wk_ty c₂) (.var c₂ (.succ .zero)) (.var c₂ .zero))

theorem wkUnder_ty (hΓ : Derivable P (ctx (X :: Γ))) (hA : Derivable P (ty Γ A))
    (hB : Derivable P (ty (A :: Γ) B)) : Derivable P (ty (A.wk :: X :: Γ) B.wkUnder) := by
  have hc := hΓ.cons (hA.wk_ty hΓ)
  rw [Exp.wkUnder, Exp.ren_eq_subst, ← Exp.lift_var_comp]
  have e : A.wk = A.subst fun i => .var (Nat.succ i) := Exp.ren_eq_subst _ _
  rw [e] at hc ⊢
  exact hB.subst_ty hc (maps_sub.lift (fun i C l => by
    rw [← Exp.ren_eq_subst]; exact .var hΓ (.succ l)) hc)

theorem wkUnder_tm (hΓ : Derivable P (ctx (X :: Γ))) (hA : Derivable P (ty Γ A))
    (hB : Derivable P (tm (A :: Γ) b B)) :
    Derivable P (tm (A.wk :: X :: Γ) b.wkUnder B.wkUnder) := by
  have hc := hΓ.cons (hA.wk_ty hΓ)
  rw [Exp.wkUnder, Exp.wkUnder, Exp.ren_eq_subst, Exp.ren_eq_subst, ← Exp.lift_var_comp]
  have e : A.wk = A.subst fun i => .var (Nat.succ i) := Exp.ren_eq_subst _ _
  rw [e] at hc ⊢
  exact hB.subst_tm hc (maps_sub.lift (fun i C l => by
    rw [← Exp.ren_eq_subst]; exact .var hΓ (.succ l)) hc)

section Ends

variable (hΓ : Derivable P (ctx Γ)) (hA : Derivable P (ty Γ A))
include hΓ hA

/-- A type with one variable, at the first of the two ends. -/
theorem start_ty (hB : Derivable P (ty (A :: Γ) B)) :
    Derivable P (ty (Printed.pathCtx Γ A) B.wk.wk) :=
  have c₁ := hΓ.cons hA
  (hB.wk_ty (c₁.cons (hA.wk_ty c₁))).wk_ty (hΓ.pathCtx hA)

/-- A type with one variable, at the second of the two ends. -/
theorem end_ty (hB : Derivable P (ty (A :: Γ) B)) :
    Derivable P (ty (Printed.pathCtx Γ A) B.wkUnder.wk) :=
  (wkUnder_ty (hΓ.cons hA) hA hB).wk_ty (hΓ.pathCtx hA)

theorem start_tm (hb : Derivable P (tm (A :: Γ) b B)) :
    Derivable P (tm (Printed.pathCtx Γ A) b.wk.wk B.wk.wk) :=
  have c₁ := hΓ.cons hA
  (hb.wk_tm (c₁.cons (hA.wk_ty c₁))).wk_tm (hΓ.pathCtx hA)

theorem end_tm (hb : Derivable P (tm (A :: Γ) b B)) :
    Derivable P (tm (Printed.pathCtx Γ A) b.wkUnder.wk B.wkUnder.wk) :=
  (wkUnder_tm (hΓ.cons hA) hA hb).wk_tm (hΓ.pathCtx hA)

theorem wk₃_ty (hX : Derivable P (ty Γ X)) :
    Derivable P (ty (Printed.pathCtx Γ A) X.wk.wk.wk) := start_ty hΓ hA (hX.wk_ty (hΓ.cons hA))

end Ends

theorem symm (hΓ : Derivable P (ctx Γ)) (hA : Derivable P (ty Γ A)) (ha : Derivable P (tm Γ a A))
    (hb : Derivable P (tm Γ b A)) (hp : Derivable P (tm Γ p (.id A a b))) :
    Derivable P (tm Γ (Tm.symm A a b p) (.id A b a)) := by
  have hc := hΓ.pathCtx hA
  have hM : Derivable P (ty (Printed.pathCtx Γ A) (.id A.wk.wk.wk (.var 1) (.var 2))) :=
    .id (wk₃_ty hΓ hA hA) (.var hc (.succ .zero)) (.var hc (.succ (.succ .zero)))
  have h₁ := hΓ.cons hA
  have := J hA hM (q := .refl (.var 0)) (by
    rw [Ty.onRefl, Exp.subst, onRefl_wk₃ _ _ fun _ => rfl]
    exact .refl (hA.wk_ty h₁) (.var h₁ .zero)) ha hb hp
  rw [Exp.subst, wk_wk_wk_inst₃] at this
  exact this

theorem ap (hΓ : Derivable P (ctx Γ)) (hA : Derivable P (ty Γ A)) (hX : Derivable P (ty Γ X))
    (ht : Derivable P (tm (A :: Γ) t X.wk)) (ha : Derivable P (tm Γ a A))
    (hb : Derivable P (tm Γ b A)) (hp : Derivable P (tm Γ p (.id A a b))) :
    Derivable P (tm Γ (Tm.ap X t a b p) (.id X (t.subst (inst a)) (t.subst (inst b)))) := by
  have e : X.wk.wkUnder = X.wk.wk := by
    simp only [Exp.wkUnder, Exp.wk, Exp.ren_ren]; rfl
  have h₂ := end_tm hΓ hA ht
  rw [e] at h₂
  have := J hA (.id (wk₃_ty hΓ hA hX) (start_tm hΓ hA ht) h₂) (q := .refl t) (by
    rw [Ty.onRefl, Exp.subst, onRefl_wk₃ _ _ fun _ => rfl, start_diag, end_diag]
    exact .refl (hX.wk_ty (hΓ.cons hA)) ht) ha hb hp
  rwa [Exp.subst, wk_wk_wk_inst₃, start_inst₃, end_inst₃] at this

theorem pushFn (hΓ : Derivable P (ctx Γ)) (hA : Derivable P (ty Γ A))
    (hB : Derivable P (ty (A :: Γ) B)) (ha : Derivable P (tm Γ a A)) (hb : Derivable P (tm Γ b A))
    (hp : Derivable P (tm Γ p (.id A a b))) :
    Derivable P (tm Γ (Tm.pushFn B a b p) (.pi (B.subst (inst a)) (B.subst (inst b)).wk)) := by
  have h₁ := start_ty hΓ hA hB
  have h₂ := (end_ty hΓ hA hB).wk_ty ((hΓ.pathCtx hA).cons h₁)
  have hc := hΓ.cons hA
  have hc' := hc.cons hB
  have := J hA (.pi h₁ h₂) (q := .lam B B.wk (.var 0)) (by
    rw [Ty.onRefl, Exp.subst, start_diag, wk_subst_lift, end_diag]
    exact .lam hB (hB.wk_ty hc') (.var hc' .zero)) ha hb hp
  rwa [Exp.subst, start_inst₃, wk_subst_lift, end_inst₃] at this

theorem push (hΓ : Derivable P (ctx Γ)) (hA : Derivable P (ty Γ A))
    (hB : Derivable P (ty (A :: Γ) B)) (ha : Derivable P (tm Γ a A)) (hb : Derivable P (tm Γ b A))
    (hp : Derivable P (tm Γ p (.id A a b))) (hx : Derivable P (tm Γ x (B.subst (inst a)))) :
    Derivable P (tm Γ (Tm.push B a b p x) (B.subst (inst b))) := by
  have h₁ := inst_ty hΓ hB ha
  have := app h₁ ((inst_ty hΓ hB hb).wk_ty (hΓ.cons h₁)) (pushFn hΓ hA hB ha hb hp) hx
  rwa [Exp.wk_inst] at this

theorem trans (hΓ : Derivable P (ctx Γ)) (hA : Derivable P (ty Γ A)) (ha : Derivable P (tm Γ a A))
    (hb : Derivable P (tm Γ b A)) (hc : Derivable P (tm Γ c A))
    (hp : Derivable P (tm Γ p (.id A a b))) (hq : Derivable P (tm Γ q (.id A b c))) :
    Derivable P (tm Γ (Tm.trans A a b c p q) (.id A a c)) := by
  have h₁ := hΓ.cons hA
  have := push hΓ hA (B := .id A.wk a.wk (.var 0))
    (.id (hA.wk_ty h₁) (ha.wk_tm h₁) (.var h₁ .zero)) hb hc hq (x := p) (by
      simp only [Exp.subst, Exp.wk_inst]; exact hp)
  simp only [Exp.subst, Exp.wk_inst] at this
  exact this

/-- The path `ev(p, a)`. -/
theorem valueAt (hΓ : Derivable P (ctx Γ)) (hA : Derivable P (ty Γ A))
    (hB : Derivable P (ty (A :: Γ) B)) (hf : Derivable P (tm Γ f (.pi A B)))
    (hg : Derivable P (tm Γ g (.pi A B))) (ha : Derivable P (tm Γ a A))
    (hp : Derivable P (tm Γ p (.id (.pi A B) f g))) :
    Derivable P (tm Γ (Tm.valueAt B f g p a) (.id (B.subst (inst a)) (.app f a) (.app g a))) := by
  have hP := Derivable.pi hA hB
  have hc := hΓ.cons hP
  have hv : Derivable P (tm (.pi A B :: Γ) (.app (.var 0) a.wk) (B.subst (inst a)).wk) := by
    have := app (hA.wk_ty hc) (wkUnder_ty hc hA hB) (.var hc .zero) (ha.wk_tm hc)
    rwa [wkUnder_inst] at this
  have := ap hΓ hP (inst_ty hΓ hB ha) hv hf hg hp
  simp only [Exp.subst, Exp.wk_inst] at this
  exact this

/-- The family `λx.ev(p, x)`. -/
theorem values (hΓ : Derivable P (ctx Γ)) (hA : Derivable P (ty Γ A))
    (hB : Derivable P (ty (A :: Γ) B)) (hf : Derivable P (tm Γ f (.pi A B)))
    (hg : Derivable P (tm Γ g (.pi A B))) (hp : Derivable P (tm Γ p (.id (.pi A B) f g))) :
    Derivable P (tm Γ (Tm.values A B f g p) (Ty.pointwise A B f g)) := by
  have hc := hΓ.cons hA
  have hA' := hA.wk_ty hc
  have hB' := wkUnder_ty hc hA hB
  have hx : Derivable P (tm (A :: Γ) (.var 0) A.wk) := .var hc .zero
  have hv := valueAt hc hA' hB' (hf.wk_tm hc) (hg.wk_tm hc) hx (hp.wk_tm hc)
  have h₁ := app hA' hB' (hf.wk_tm hc) hx
  have h₂ := app hA' hB' (hg.wk_tm hc) hx
  rw [wkUnder_inst_zero] at hv h₁ h₂
  exact .lam hA (.id hB h₁ h₂) hv

/-- The term of a base path, in every context. -/
theorem quote (hΓ : Derivable P (ctx Γ)) {v w : G.Vertex} (p : BasePath G v w) :
    Derivable P (tm Γ (Printed.quote G p) (.id .base (.vertex v) (.vertex w))) := by
  induction p with
  | edge e => exact .edge e hΓ
  | refl v => exact .refl (.base hΓ) (.vertex v hΓ)
  | symm p ih => exact symm hΓ (.base hΓ) (.vertex _ hΓ) (.vertex _ hΓ) ih
  | trans p q ih ih' =>
    exact trans hΓ (.base hΓ) (.vertex _ hΓ) (.vertex _ hΓ) (.vertex _ hΓ) ih ih'

end Derivable

end ComputationalPaths.DependentPath.Printed
