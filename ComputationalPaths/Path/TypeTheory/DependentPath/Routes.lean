/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Moves
import ComputationalPaths.Path.TypeTheory.DependentPath.FunctionCovers

/-!
# The way of an argument

To find the value of the lift of a function at an argument, the argument has to travel back to the
end over which the function is given.  `Route` records the values on this way.  This file shows for
nice codes that the values are right (`right_V`, `right_κ`, `right_W`, `right_μ`), that the codes of
the results fit together (`code₀` to `code₄`), that there is exactly one standard way
(`Route.exists_std₀`, `Route.unique`), and that ways restrict (`Route.res`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c₁ c' c'' : Stage S}

theorem Code.rel_rt_id {A : Code c} {ρ : Map c' c} {t : Tm S} {v : Value c'} :
    (A.rel.res ρ).rt _ (.id _) t v ↔ A.Rt c' ρ t v := by
  change A.rel.rt _ (ρ.comp (.id _)) _ _ ↔ _
  rw [Map.comp_id]; rfl

theorem pr_side_eq (ρ : Map c' c) (e : Bool) : (ρ.comp c'.pr).comp (c'.side e) = ρ := by
  rw [Map.assoc, Stage.pr_side, Map.comp_id]

theorem back_at_eq (ρ : Map c' c) {A₀ : Ty S} {a₀ b₀ p₀ : Tm S} {h₀ : c'.world.Has a₀ A₀}
    (hp : c'.world.Has p₀ (.id A₀ a₀ b₀)) : (ρ.comp (c'.back h₀)).comp (c'.at h₀ hp) = ρ := by
  rw [Map.assoc, Stage.back_at, Map.comp_id]

theorem app_wk_at (f t q : Tm S) :
    (Exp.app f.wk.wk (.var 1)).subst (inst₂ t q) = .app f t :=
  congrArg (Exp.app · t) (Exp.wk_wk_inst₂ _ _ _)

/-- The code of the results, with the restricted data named. -/
theorem Code.Good.fn_res_of {A : Code c} {B₀ : Ty S}
    {B : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Code c'} (hT : (Code.pi A B₀ B).Good)
    {ρ : Map c' c} {t : Tm S} {v : Value c'} (hv : A.Rt c' ρ t v) (τ : Map c'' c')
    {ρ' : Map c'' c} {t' : Tm S} {v' : Value c''} (e : ρ.comp τ = ρ') (e' : t.subst τ.sub = t')
    (e'' : v.res τ = v') : B c'' ρ' t' v' = (B c' ρ t v).res τ := by
  subst e e' e''; exact (hT.2 _ _ _ _ hv).2.2 _ τ

theorem Code.Good.app_has {A : Code c} {B₀ : Ty S}
    {B : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Code c'} (hT : (Code.pi A B₀ B).Good)
    {ρ : Map c' c} {f t : Tm S} {v : Value c'} (hf : c.world.Has f (.pi A.ty B₀))
    (hv : A.Rt c' ρ t v) : c'.world.Has (.app (f.subst ρ.sub) t) (B c' ρ t v).ty := by
  have := Has.ap (hf.sub ρ.map) hv.has
  rw [(hT.2 _ _ _ _ hv).2.1]
  have e : (B₀.subst (lift ρ.sub)).subst (inst t) = B₀.subst (cons t ρ.sub) := by
    rw [Exp.subst_subst]; refine Exp.subst_congr _ ?_
    rintro (_ | i)
    · rfl
    · exact Exp.wk_inst _ _
  exact e ▸ this

namespace Route

variable {A : Code c} {F : Frame c' c} {ρ : Map c' c} {t : Tm S} {v : Value c'}
  (r : Route F A.rel ρ t v)

theorem right_V : A.Rt _ (ρ.comp (c'.back r.h₁)) (.var 1) r.V := Code.rel_rt_id.1 r.liftV.right

theorem right_κ : A.Rt _ (ρ.comp c'.pr) t r.κ := Code.rel_rt_id.1 r.liftV.cyl

theorem right_W : A.Rt _ r.ov F.s r.W := Code.rel_rt_id.1 r.liftW.right

theorem right_μ : A.Rt _ (ρ.comp c'.pr) F.t₁ r.μ := by
  rw [← r.s_at]; exact Code.rel_rt_id.1 r.liftW.cyl

/-- The lift `V`, for codes. -/
theorem isLift_V : IsLift r.h₁ r.hk (A.res (ρ.comp (c'.back r.h₁)))
    ((A.res (ρ.comp (c'.back r.h₁))).atEnd r.hk) (.var 1) v r.V r.κ := by
  have := r.liftV
  rw [IsLift, Code.atEnd, Code.res_res, ← Map.assoc, back_at_eq, Code.rel_res, Code.rel_res]
  exact this

/-- The lift `W`, for codes. -/
theorem isLift_W : IsLift r.h₀ r.hp₁ (A.res r.ov) ((A.res r.ov).atEnd r.hp₁) F.s
    (r.V.res (c'.base r.h₁)) r.W r.μ := by
  have := r.liftW
  rw [IsLift, Code.atEnd, Code.res_res, ← Map.assoc, r.ov_at, Code.rel_res, Code.rel_res]
  exact this

include r in
/-- The argument is right. -/
theorem right_end (hA : A.Good) : A.Rt c' ρ t v := by
  have := hA.mono_var r.right_κ (τ := c'.side true) rfl
  rw [pr_side_eq] at this
  exact r.liftV.end ▸ this

/-- **There is at most one way.** -/
theorem unique (hA : A.Nice) (r r' : Route F A.rel ρ t v) : r = r' := by
  obtain ⟨h₀, hp₀, hp₁, ov, o₁, o₂, o₃, h₁, hk, s_at, f_at, V, κ, W, μ, lV, lW⟩ := r
  obtain ⟨_, _, _, ov', o₁', o₂', o₃', _, _, _, _, V', κ', W', μ', lV', lW'⟩ := r'
  obtain rfl : ov = ov' := Map.ext (World.Hom.ext (o₁.trans o₁'.symm)) (o₂.trans o₂'.symm)
  let r₁ : Route F A.rel ρ t v :=
    ⟨h₀, hp₀, hp₁, ov, o₁, o₂, o₃, h₁, hk, s_at, f_at, V, κ, W, μ, lV, lW⟩
  let r₂ : Route F A.rel ρ t v :=
    ⟨h₀, hp₀, hp₁, ov, o₁, o₂, o₃, h₁, hk, s_at, f_at, V', κ', W', μ', lV', lW'⟩
  have e₁ := (hA.res _).lift_unique h₁ hk r₁.isLift_V r₂.isLift_V
  obtain ⟨rfl, rfl⟩ : V = V' ∧ κ = κ' := e₁
  have e₂ := (hA.res _).lift_unique h₀ hp₁ r₁.isLift_W r₂.isLift_W
  obtain ⟨rfl, rfl⟩ : W = W' ∧ μ = μ' := e₂
  rfl

/-! ### The codes of the results -/

section Codes

variable {B₀ : Ty S} {B : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Code c'}
  (hT : (Code.pi A B₀ B).Good)
include hT

theorem code₀ : B c' (r.ov.comp (c'.at r.h₀ r.hp₀)) (F.s.subst (inst₂ F.b₀ F.p₀)) r.start =
    (B _ r.ov F.s r.W).res (c'.at r.h₀ r.hp₀) := hT.fn_res_of r.right_W _ rfl rfl rfl

theorem code₁ : (B _ r.ov F.s r.W).res (c'.at r.h₀ r.hp₁) =
    (B c'.sq (ρ.comp c'.pr) F.t₁ r.μ).res (c'.side false) := by
  rw [← hT.fn_res_of r.right_W (c'.at r.h₀ r.hp₁) r.ov_at r.s_at rfl]
  exact hT.fn_res_of r.right_μ (c'.side false) (pr_side_eq _ _) (Exp.subst_var _) r.liftW.start

theorem code₂ : (B c'.sq (ρ.comp c'.pr) F.t₁ r.μ).res (c'.side true) =
    (B _ (ρ.comp (c'.back r.h₁)) (.var 1) r.V).res (c'.at r.h₁ (.refl r.h₁.regular.2 r.h₁)) := by
  rw [← hT.fn_res_of r.right_μ (c'.side true) (pr_side_eq _ _) (Exp.subst_var _) r.liftW.end]
  exact hT.fn_res_of r.right_V (c'.base r.h₁) (back_at_eq _ _) rfl rfl

theorem code₃ : (B _ (ρ.comp (c'.back r.h₁)) (.var 1) r.V).res (c'.at r.h₁ r.hk) =
    (B c'.sq (ρ.comp c'.pr) t r.κ).res (c'.side false) := by
  rw [← hT.fn_res_of r.right_V (c'.at r.h₁ r.hk) (back_at_eq _ _) rfl rfl]
  exact hT.fn_res_of r.right_κ (c'.side false) (pr_side_eq _ _) (Exp.subst_var _) r.liftV.start

theorem code₄ : (B c'.sq (ρ.comp c'.pr) t r.κ).res (c'.side true) = B c' ρ t v :=
  (hT.fn_res_of r.right_κ (c'.side true) (pr_side_eq _ _) (Exp.subst_var _) r.liftV.end).symm

end Codes

include r in
theorem app_at₁ : (Exp.app F.f₀ F.s).subst (inst₂ F.b₁ F.p₁) = .app F.f₁ F.t₁ :=
  congrArg₂ Exp.app r.f_at r.s_at

/-! ### Restriction -/

/-- The restriction of a way. -/
noncomputable def res (hA : A.Good) (τ : Map c'' c') :
    Route (F.res τ) A.rel (ρ.comp τ) (t.subst τ.sub) (v.res τ) where
  h₀ := r.h₀.sub τ.map
  hp₀ := r.hp₀.sub' τ.map
  hp₁ := r.hp₁.sub' τ.map
  ov := r.ov.comp (Stage.over r.h₀ τ)
  ov_sub := by
    funext i
    change (r.ov.sub i).subst (Stage.over r.h₀ τ).sub = _
    rw [r.ov_sub, Stage.over_sub]; rfl
  ov_fn := congrArg (· ∘ τ.fn) r.ov_fn
  ov_at := (Map.assoc _ _ _).trans ((congrArg r.ov.comp (Stage.over_at r.h₀ r.hp₁ τ)).trans
    ((Map.assoc _ _ _).symm.trans (congrArg (Map.comp · τ) r.ov_at)))
  h₁ := r.h₁.sub τ.map
  hk := r.hk.sub' τ.map
  s_at := (Tm.subst_inst₂ F.s F.b₁ F.p₁ τ.sub).symm.trans (congrArg (Exp.subst · τ.sub) r.s_at)
  f_at := (Tm.subst_inst₂ F.f₀ F.b₁ F.p₁ τ.sub).symm.trans (congrArg (Exp.subst · τ.sub) r.f_at)
  V := r.V.res (Stage.over r.h₁ τ)
  κ := r.κ.res τ.sq
  W := r.W.res (Stage.over r.h₀ τ)
  μ := r.μ.res τ.sq
  liftV := by
    have := r.liftV.res (hA.stable.res _) (hA.stable.res _) τ
    rw [Rel.res_res, Rel.res_res, Map.assoc, Map.assoc, Stage.back_over, Stage.pr_comp,
      ← Map.assoc, ← Map.assoc] at this
    exact this
  liftW := by
    have := r.liftW.res (hA.stable.res _) (hA.stable.res _) τ
    rw [Rel.res_res, Rel.res_res, Map.assoc, Stage.pr_comp, Value.res_res, ← Stage.over_base,
      ← Map.assoc, ← Value.res_res] at this
    exact this

theorem start_res (hA : A.Good) (τ : Map c'' c') : (r.res hA τ).start = r.start.res τ := by
  rw [start, start, Value.res_res, ← Stage.over_at, ← Value.res_res]; rfl

end Route

/-! ## The standard way -/

section Standard

variable {A' : Ty S} {a b p f : Tm S} {h : c.world.Has a A'} (hp : c.world.Has p (.id A' a b))
  {A : Code (c.path h)} {ρ : Map c' (c.path h)} {t : Tm S} {v : Value c'}

/-- The standard terms, for a code over the path itself. -/
abbrev Frame.path (A : Code (c.path h)) (b p f : Tm S) (ρ : Map c' (c.path h)) (t : Tm S) :
    Frame c' (c.path h) := .std A.ty a b p f h (.id _) ρ t

theorem Frame.path_res (τ : Map c'' c') :
    (Frame.path A b p f ρ t).res τ = .path A b p f (ρ.comp τ) (t.subst τ.sub) :=
  Frame.std_res _ _ _ _ _ _ _ _

theorem down_at (ρ₀ : Map c' c) : down ((c.at h hp).comp ρ₀) = ρ₀ := by
  rw [down, ← Map.assoc, Stage.back_at, Map.id_comp]

include hp in
/-- **There is a standard way for every right argument.** -/
theorem Route.exists_std₀ (hA : A.Nice) {B₀ : Ty S} (hf : (c.path h).world.Has f (.pi A.ty B₀))
    (hv : A.Rt c' ρ t v) : Nonempty (Route (.path A b p f ρ t) A.rel ρ t v) := by
  obtain ⟨hF, hX, -⟩ := hf.regular.2.pi_inv
  have eA : A.ty.subst (Map.id (c.path h)).sub = A.ty := Map.subst_id _
  have hX' : Derivable X.rel (ty (c.path h).world.ctx (A.ty.subst (Map.id (c.path h)).sub)) := by
    rw [eA]; exact hX
  obtain ⟨hz, hk⟩ := backPt_isFiller hF h hX' ρ.map (c := t) (by rw [eA]; exact hv.has)
  have h₁ := hk.regular.2.id_inv.2.1
  have h₀ := h.sub (down ρ).map
  have hp₁ : c'.world.Has (ρ.sub 0) (.id (A'.subst (down ρ).sub) (a.subst (down ρ).sub)
    (ρ.sub 1)) :=
    along_ok h ρ.map
  have e₁ : (Stage.over h (down ρ)).comp (c'.at h₀ hp₁) = ρ :=
    Map.ext (square_at h ρ.map) rfl
  obtain ⟨V, κ, H⟩ := (hA.res (ρ.comp (c'.back h₁))).lift h₁ hk (u := .var 1) (x := v) (by
    have := (congrArg (fun T : Ty S => (c'.world.path h₁).Has (.var 1) (T.subst ρ.sub).wk.wk)
      eA).mp (World.Hom.end_ok h₁)
    rw [Code.ty_res, Map.subst_comp]
    exact (World.Hom.subst_back _ h₁).symm ▸ this) (by
    rw [Code.res_res, back_at_eq, Code.rt_res_id]; exact hv)
  have hV := (Code.rt_res_id _ _).1 H.rt
  rw [IsLift, Code.atEnd, Code.res_res, ← Map.assoc, back_at_eq, Code.rel_res, Code.rel_res] at H
  let s := filler (A.ty.subst (Map.id (c.path h)).sub) a
    ((backPt (A.ty.subst (Map.id (c.path h)).sub) a).subst (cons t ρ.sub)) ρ.sub
  obtain ⟨W, μ, K⟩ := (hA.res (Stage.over h (down ρ))).lift h₀ hp₁ (u := s)
    (x := V.res (c'.base h₁))
    (by
      rw [Code.ty_res]
      exact (congrArg (fun T : Ty S => (c'.path h₀).world.Has s
        (T.subst (Stage.over h (down ρ)).sub)) eA).mp (filler_ok hX' hz)) (by
    rw [Code.res_res, e₁, Code.rt_res_id]
    have := hA.good.mono hV (c'.base h₁)
    rw [Stage.base, back_at_eq] at this
    exact (filler_at (h := h) (ρ := ρ.map) _ _).symm ▸ this)
  rw [IsLift, Code.atEnd, Code.res_res, ← Map.assoc, e₁, Code.rel_res, Code.rel_res] at K
  exact ⟨⟨h₀, hp.sub' (down ρ).map, hp₁, Stage.over h (down ρ), Stage.over_sub _ _, rfl, e₁, h₁, hk,
    filler_at (h := h) (ρ := ρ.map) _ _, by
      have := congrArg (fun σ : Map c' _ => f.subst σ.sub) e₁
      simp only [Map.subst_comp, Stage.over_sub] at this
      exact this, V, κ, W, μ, H, K⟩⟩

variable {hp}

theorem Route.path_at (r : Route (.path A b p f ρ t) A.rel ρ t v) :
    r.ov.comp (c'.at r.h₀ r.hp₀) = (c.at h hp).comp (down ρ) := by
  refine Map.ext (World.Hom.ext (funext fun i => ?_)) r.ov_fn
  change (r.ov.sub i).subst (inst₂ _ _) = _
  rw [r.ov_sub]
  rcases i with _ | _ | i
  · rfl
  · rfl
  · exact Exp.wk_wk_inst₂ _ _ _

/-- The start is a right argument over the end `(b, p)`. -/
theorem Route.start_right (hA : A.Good) (r : Route (.path A b p f ρ t) A.rel ρ t v) :
    (A.res (c.at h hp)).Rt c' (down ρ) ((Frame.path A b p f ρ t).s.subst
      (inst₂ (Frame.path A b p f ρ t).b₀ (Frame.path A b p f ρ t).p₀)) r.start := by
  rw [Code.rt_res]; dsimp only
  rw [← r.path_at]; exact hA.mono r.right_W (c'.at r.h₀ r.hp₀)

theorem Route.path_f₀ (r : Route (.path A b p f ρ t) A.rel ρ t v) :
    (Frame.path A b p f ρ t).f₀ = f.subst r.ov.sub := congrArg f.subst r.ov_sub.symm

end Standard

end ComputationalPaths.DependentPath
