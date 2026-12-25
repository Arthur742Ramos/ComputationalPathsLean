/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Routes

/-!
# Lifting a function along a path

A function at the end `(b, p)` of a path lifts to the path.  At an argument, the argument travels
back to the end `(b, p)`, the function is applied there, and the value comes back by four moves
(`Route.Out`).  A fifth value, moved along with the first four, links the lift to the function
(`Route.Link`).

* `Code.lift_pi`: the formula gives a lift.
* `Code.unique_pi`: there is only one, since the lift and the link are given by formulas.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c₁ c' c'' : Stage S}

/-- What the codes of the results say. -/
abbrev Code.results (B : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Code c') : Fam c :=
  fun c' ρ a v => (B c' ρ a v).rel

namespace Route

variable {A : Code c} {B₀ : Ty S} {B : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Code c'}
  {F : Frame c' c} {ρ : Map c' c} {t f : Tm S} {v : Value c'} (r : Route F A.rel ρ t v)

section

variable (hT : (Code.pi A B₀ B).Good)
  (hB : ∀ c' ρ t x, A.Rt c' ρ t x → (B c' ρ t x).Nice)
include hB

include hT in
/-- **The four moves lead to a right value.** -/
theorem Out.exists (hf : c.world.Has f (.pi A.ty B₀)) (e₀ : F.f₀ = f.subst r.ov.sub)
    (e₁ : F.f₁ = f.subst ρ.sub) {y : Value c'}
    (hy : (B c' (r.ov.comp (c'.at r.h₀ r.hp₀)) (F.s.subst (inst₂ F.b₀ F.p₀)) r.start).Rt c' (.id c')
      ((Exp.app F.f₀ F.s).subst (inst₂ F.b₀ F.p₀)) y) :
    ∃ y', r.Out (Code.results B) y y' ∧ (B c' ρ t v).Rt c' (.id c') (.app F.f₁ t) y' := by
  have eb : F.f₁.wk.wk = f.subst (ρ.comp (c'.back r.h₁)).sub := by
    rw [Map.subst_comp, e₁]; exact (World.Hom.subst_back _ r.h₁).symm
  obtain ⟨y₁, m₁, r₁⟩ := PathMove.exists (h := r.h₀) (hp₀ := r.hp₀) (hp₁ := r.hp₁)
    (hB _ _ _ _ r.right_W) (u := .app F.f₀ F.s) (by rw [e₀]; exact hT.app_has hf r.right_W)
    (hy.cast (r.code₀ hT).symm)
  rw [r.app_at₁] at r₁
  obtain ⟨y₂, m₂, r₂⟩ := TurnMove.exists (hB _ _ _ _ r.right_μ) (r₁.cast (r.code₁ hT).symm)
  obtain ⟨y₃, m₃, r₃⟩ := PathMove.exists (h := r.h₁) (hp₀ := .refl r.h₁.regular.2 r.h₁)
    (hp₁ := r.hk) (hB _ _ _ _ r.right_V) (u := .app F.f₁.wk.wk (.var 1)) (y := y₂)
    (by rw [eb]; exact hT.app_has hf r.right_V) (by
      rw [app_wk_at]; exact r₂.cast (r.code₂ hT).symm)
  rw [app_wk_at] at r₃
  obtain ⟨y₄, m₄, r₄⟩ := TurnMove.exists (hB _ _ _ _ r.right_κ) (r₃.cast (r.code₃ hT).symm)
  exact ⟨y₄, ⟨y₁, y₂, y₃, m₁, m₂, m₃, m₄⟩, r₄.cast (r.code₄ hT).symm⟩

theorem Out.unique {y y' y'' : Value c'} (H : r.Out (Code.results B) y y')
    (H' : r.Out (Code.results B) y y'') : y' = y'' := by
  obtain ⟨y₁, y₂, y₃, m₁, m₂, m₃, m₄⟩ := H
  obtain ⟨y₁', y₂', y₃', m₁', m₂', m₃', m₄'⟩ := H'
  obtain rfl := m₁.unique (hB _ _ _ _ r.right_W) m₁'
  obtain rfl := m₂.unique (hB _ _ _ _ r.right_μ) m₂'
  obtain rfl := m₃.unique (hB _ _ _ _ r.right_V) m₃'
  exact m₄.unique (hB _ _ _ _ r.right_κ) m₄'

end

section Restrict

variable (hT : (Code.pi A B₀ B).Good) (τ : Map c'' c')
include hT

theorem B_over₀ : (B _ r.ov F.s r.W).res (Stage.over r.h₀ τ) =
    B _ (r.res hT.1 τ).ov (F.res τ).s (r.res hT.1 τ).W :=
  (hT.fn_res_of r.right_W _ rfl (by rw [Stage.over_sub]; rfl) rfl).symm

theorem B_over₁ : (B _ (ρ.comp (c'.back r.h₁)) (.var 1) r.V).res (Stage.over r.h₁ τ) =
    B _ ((ρ.comp τ).comp (c''.back (r.res hT.1 τ).h₁)) (.var 1) (r.res hT.1 τ).V :=
  (hT.fn_res_of r.right_V _ ((Map.assoc ρ (c'.back r.h₁) (Stage.over r.h₁ τ)).trans
    (Map.assoc ρ τ (c''.back (r.h₁.sub τ.map))).symm) (by rw [Stage.over_sub]; rfl) rfl).symm

theorem B_sq {t : Tm S} {κ : Value c'.sq} (H : A.Rt _ (ρ.comp c'.pr) t κ) :
    (B c'.sq (ρ.comp c'.pr) t κ).res τ.sq =
      B c''.sq ((ρ.comp τ).comp c''.pr) (t.subst τ.sub) (κ.res τ.sq) :=
  (hT.fn_res_of H τ.sq (ρ' := (ρ.comp τ).comp c''.pr)
    ((Map.assoc ρ c'.pr τ.sq).trans ((congrArg ρ.comp (Stage.pr_comp τ)).trans
      (Map.assoc ρ τ c''.pr).symm)) rfl rfl).symm

omit hT in
theorem app_wk_over (f : Tm S) : (Exp.app f.wk.wk (.var 1)).subst (lift (lift τ.sub)) =
    .app (f.subst τ.sub).wk.wk (.var 1) :=
  congrArg (Exp.app · (.var 1)) (by rw [wk_subst_lift, wk_subst_lift])

theorem Out.res {y y' : Value c'} (H : r.Out (Code.results B) y y') :
    (r.res hT.1 τ).Out (Code.results B) (y.res τ) (y'.res τ) := by
  obtain ⟨y₁, y₂, y₃, m₁, m₂, m₃, m₄⟩ := H
  have g := fun {c' ρ t x} (h : A.Rt c' ρ t x) => (hT.2 _ _ _ _ h).1
  exact ⟨y₁.res τ, y₂.res τ, y₃.res τ,
    (m₁.res (g r.right_W) τ).cast (r.B_over₀ hT τ) rfl,
    (m₂.res (g r.right_μ) τ).cast (B_sq hT τ r.right_μ) rfl,
    (m₃.res (g r.right_V) τ).cast (r.B_over₁ hT τ) (app_wk_over τ _),
    (m₄.res (g r.right_κ) τ).cast (B_sq hT τ r.right_κ) rfl⟩

end Restrict

/-! ## The link to the function -/

section Links

variable {x : Value c'} (hx : (Code.pi A B₀ B).Rt c' ρ F.f₁ x)
include hx

theorem Link.exists (hT : (Code.pi A B₀ B).Good)
    (hB : ∀ c' ρ t x, A.Rt c' ρ t x → (B c' ρ t x).Nice) (hf : c.world.Has f (.pi A.ty B₀))
    (e₀ : F.f₀ = f.subst r.ov.sub) (eb : F.b₀ = F.b₁) (ep : F.p₀ = F.p₁) {y : Value c'}
    (hy : x.App c' (.id c') F.t₁ (r.W.res (c'.at r.h₀ r.hp₁)) y) :
    ∃ l', r.Link (Code.results B) x y l' ∧
      ((B c' ρ t v).res c'.pr).Rt _ (.id _) (.app F.f₁ t) l' := by
  have ea : c'.at r.h₀ r.hp₀ = c'.at r.h₀ r.hp₁ :=
    Map.ext (World.Hom.ext (congrArg₂ inst₂ eb ep)) rfl
  have g₁ := hB _ _ _ _ r.right_W
  have g₂ := hB _ _ _ _ r.right_μ
  have g₃ := hB _ _ _ _ r.right_V
  have g₄ := hB _ _ _ _ r.right_κ
  obtain ⟨σ₂, a₂, s₂⟩ := hx.fn_exists r.right_μ
  obtain ⟨σ₃, a₃, s₃⟩ := hx.fn_exists r.right_V
  obtain ⟨σ₄, a₄, s₄⟩ := hx.fn_exists r.right_κ
  rw [show F.f₁.subst c'.pr.sub = F.f₁ from Exp.subst_var _] at s₂ s₄
  rw [show F.f₁.subst (c'.back r.h₁).sub = F.f₁.wk.wk from World.Hom.subst_back _ r.h₁] at s₃
  -- the values of the function agree at the ends
  have n₂ : y = σ₂.res (c'.side false) := by
    have := hx.fn_var a₂ (τ := c'.side false) rfl
    rw [Stage.pr_side, r.liftW.start] at this
    exact hx.fn_unique hy this
  have n₃ : σ₂.res (c'.side true) = σ₃.res (c'.base r.h₁) := by
    have h₁ := hx.fn_var a₂ (τ := c'.side true) rfl
    rw [Stage.pr_side, r.liftW.end] at h₁
    have h₂ := hx.fn_res a₃ (c'.base r.h₁)
    rw [Stage.base, Stage.back_at] at h₂
    exact hx.fn_unique h₁ h₂
  have n₄ : σ₃.res (c'.at r.h₁ r.hk) = σ₄.res (c'.side false) := by
    have h₁ := hx.fn_var a₄ (τ := c'.side false) rfl
    rw [Stage.pr_side, r.liftV.start] at h₁
    have h₂ := hx.fn_res a₃ (c'.at r.h₁ r.hk)
    rw [Stage.back_at] at h₂
    exact hx.fn_unique h₂ h₁
  have x₁ : (Exp.app F.f₀ F.s).subst (inst₂ F.b₀ F.p₀) = .app F.f₁ F.t₁ := by
    rw [eb, ep]; exact r.app_at₁
  have d₁ : (B _ r.ov F.s r.W).res (c'.at r.h₀ r.hp₀) =
      (B c'.sq (ρ.comp c'.pr) F.t₁ r.μ).res (c'.side false) := by rw [ea]; exact r.code₁ hT
  have hy' : ((B _ r.ov F.s r.W).res (c'.at r.h₀ r.hp₀)).Rt c' (.id c')
      ((Exp.app F.f₀ F.s).subst (inst₂ F.b₀ F.p₀)) y := by
    rw [x₁, d₁, n₂]; exact g₂.good.res_var s₂ rfl
  obtain ⟨Y, κ, H⟩ := g₁.lift r.h₀ r.hp₀ (u := .app F.f₀ F.s)
    (by rw [e₀]; exact hT.app_has hf r.right_W) hy'
  have hκ := H.link
  rw [x₁, ← Code.pr_at_sq, Code.res_res, Stage.pr_at, ← Code.res_res, d₁] at hκ
  obtain ⟨l₂, m₂, q₂⟩ := TurnLink.exists g₂ s₂ hκ rfl (H.end.trans n₂)
  have w₂ := m₂.ends.2.trans n₃
  rw [r.code₂ hT] at q₂
  obtain ⟨l₃, m₃, q₃⟩ := PathLink.exists (h := r.h₁) (hp₀ := .refl r.h₁.regular.2 r.h₁)
    (hp₁ := r.hk) g₃ s₃ (l := l₂) (by rw [app_wk_at, Code.atEnd, ← Code.res_res]; exact q₂) rfl w₂
  have w₃ := m₃.ends.2.trans n₄
  rw [app_wk_at, Code.atEnd, ← Code.res_res, r.code₃ hT] at q₃
  obtain ⟨l₄, m₄, q₄⟩ := TurnLink.exists g₄ s₄ q₃ rfl w₃
  rw [r.code₄ hT] at q₄
  refine ⟨l₄, ⟨σ₂, σ₃, σ₄, a₂, a₃, a₄, Y, κ, l₂, l₃, ?_, m₂, m₃, m₄⟩, q₄⟩
  rw [IsLift, Code.rel_res] at H; exact H

/-- The link starts at the value from the four moves, and ends at the value of the function. -/
theorem Link.ends (eb : F.b₀ = F.b₁) (ep : F.p₀ = F.p₁) {y : Value c'} {l' : Value c'.sq}
    (H : r.Link (Code.results B) x y l') : r.Out (Code.results B) y (l'.res (c'.side false)) ∧
      x.App c' (.id c') t v (l'.res (c'.side true)) := by
  have ea : c'.at r.h₀ r.hp₀ = c'.at r.h₀ r.hp₁ :=
    Map.ext (World.Hom.ext (congrArg₂ inst₂ eb ep)) rfl
  obtain ⟨σ₂, σ₃, σ₄, a₂, a₃, a₄, Y, κ, l₂, l₃, H, m₂, m₃, m₄⟩ := H
  refine ⟨⟨_, _, _, ⟨Y, κ, H, ?_⟩, m₂.ends.1, m₃.ends.1, m₄.ends.1⟩, ?_⟩
  · rw [← ea]; exact H.start.symm
  · have := hx.fn_var a₄ (τ := c'.side true) rfl
    rw [Stage.pr_side, r.liftV.end] at this
    rw [m₄.ends.2]; exact this

theorem Link.unique (hB : ∀ c' ρ t x, A.Rt c' ρ t x → (B c' ρ t x).Nice) {y : Value c'}
    {l l' : Value c'.sq} (H : r.Link (Code.results B) x y l) (H' : r.Link (Code.results B) x y l') :
    l = l' := by
  obtain ⟨σ₂, σ₃, σ₄, a₂, a₃, a₄, Y, κ, l₂, l₃, m₁, m₂, m₃, m₄⟩ := H
  obtain ⟨σ₂', σ₃', σ₄', a₂', a₃', a₄', Y', κ', l₂', l₃', m₁', m₂', m₃', m₄'⟩ := H'
  obtain rfl := hx.fn_unique a₂ a₂'
  obtain rfl := hx.fn_unique a₃ a₃'
  obtain rfl := hx.fn_unique a₄ a₄'
  obtain ⟨rfl, rfl⟩ := (hB _ _ _ _ r.right_W).lift_unique r.h₀ r.hp₀
    (by rw [IsLift, Code.rel_res]; exact m₁) (by rw [IsLift, Code.rel_res]; exact m₁')
  obtain rfl := m₂.unique (hB _ _ _ _ r.right_μ) m₂'
  obtain rfl := m₃.unique (hB _ _ _ _ r.right_V) m₃'
  exact m₄.unique (hB _ _ _ _ r.right_κ) m₄'

theorem Link.res (hT : (Code.pi A B₀ B).Good) (τ : Map c'' c') {y : Value c'} {l : Value c'.sq}
    (H : r.Link (Code.results B) x y l) :
    (r.res hT.1 τ).Link (Code.results B) (x.res τ) (y.res τ) (l.res τ.sq) := by
  obtain ⟨σ₂, σ₃, σ₄, a₂, a₃, a₄, Y, κ, l₂, l₃, m₁, m₂, m₃, m₄⟩ := H
  have g := fun {c' ρ t x} (h : A.Rt c' ρ t x) => (hT.2 _ _ _ _ h).1
  have side : ∀ z : Value c'.sq, (z.res (c'.side false)).res τ =
      (z.res τ.sq).res (c''.side false) := fun z => by
    rw [Value.res_res, Value.res_res, Stage.side_comp]
  refine ⟨σ₂.res τ.sq, σ₃.res (Stage.over r.h₁ τ), σ₄.res τ.sq, ?_, ?_, ?_,
    Y.res (Stage.over r.h₀ τ), κ.res τ.sq, l₂.res τ.sq, l₃.res τ.sq, ?_, ?_, ?_, ?_⟩
  · have := hx.fn_res a₂ τ.sq
    rw [Stage.pr_comp] at this
    exact Value.app_res.2 this
  · have := hx.fn_res a₃ (Stage.over r.h₁ τ)
    rw [Stage.back_over, Stage.over_sub] at this
    exact Value.app_res.2 this
  · have := hx.fn_res a₄ τ.sq
    rw [Stage.pr_comp] at this
    exact Value.app_res.2 this
  · have G := (g r.right_W).stable
    have K := m₁.res G (G.res _) τ
    rw [Rel.atEnd_res, ← Code.rel_res, r.B_over₀ hT τ] at K
    exact K
  · exact (m₂.res (g r.right_μ) τ).cast (B_sq hT τ r.right_μ) rfl rfl (side _)
  · exact (m₃.res (g r.right_V) τ).cast (r.B_over₁ hT τ) (app_wk_over τ _) rfl (side _)
  · exact (m₄.res (g r.right_κ) τ).cast (B_sq hT τ r.right_κ) rfl rfl (side _)

end Links

end Route

/-! ## The lift -/

namespace Code

section Lift

variable {A' : Ty S} {a b p f : Tm S} {h : c.world.Has a A'} {hp : c.world.Has p (.id A' a b)}
  {A : Code (c.path h)} {B₀ : Ty S}
  {B : ∀ c' : Stage S, Map c' (c.path h) → Tm S → Value c' → Code c'}
  (hT : (pi A B₀ B).Good) (hA : A.Nice) (hB : ∀ c' ρ t x, A.Rt c' ρ t x → (B c' ρ t x).Nice)
  (hf : (c.path h).world.Has f (.pi A.ty B₀)) {x : Value c}
  (hx : (pi A B₀ B).Rt c (c.at h hp) (f.subst (inst₂ b p)) x)

/-- The lift of a function, for codes. -/
abbrev LiftedAt (A : Code (c.path h))
    (B : ∀ c' : Stage S, Map c' (c.path h) → Tm S → Value c' → Code c') (b p f : Tm S)
    (x : Value c) := Lifted A.rel (results B) A.ty b p f h (.id _) x

/-- The link to a function, for codes. -/
abbrev LinkedAt (A : Code (c.path h))
    (B : ∀ c' : Stage S, Map c' (c.path h) → Tm S → Value c' → Code c') (f : Tm S)
    (hp : c.world.Has p (.id A' a b)) (x : Value c) :=
  Linked A.rel (results B) A.ty f h hp (.id _) x

theorem lifted_mk {F : Frame c' (c.path h)} {ρ : Map c' (c.path h)} {t : Tm S}
    {v y w : Value c'} (e : F = .path A b p f ρ t) (r : Route F A.rel ρ t v)
    (k : x.App c' (down ρ) (F.s.subst (inst₂ F.b₀ F.p₀)) r.start y)
    (o : r.Out (results B) y w) : LiftedAt A B b p f x c' ρ t v w := by
  subst e; exact ⟨r, y, k, o⟩

include hp in
theorem at_term {ρ : Map c' (c.path h)} {t : Tm S} {v : Value c'}
    (r : Route (.path A b p f ρ t) A.rel ρ t v) :
    (f.subst (inst₂ b p)).subst (down ρ).sub =
      (f.subst r.ov.sub).subst (c'.at r.h₀ r.hp₀).sub := by
  rw [← Map.subst_comp, r.path_at (hp := hp)]
  exact (Map.subst_comp f (c.at h hp) (down ρ)).symm

section End

variable {σ : Map c' c} {t : Tm S} {v y : Value c'}

theorem end_b : (Frame.path A b p f ((c.at h hp).comp σ) t).b₀ =
    (Frame.path A b p f ((c.at h hp).comp σ) t).b₁ :=
  show b.subst (down ((c.at h hp).comp σ)).sub = b.subst σ.sub by rw [down_at hp σ]

theorem end_p : (Frame.path A b p f ((c.at h hp).comp σ) t).p₀ =
    (Frame.path A b p f ((c.at h hp).comp σ) t).p₁ :=
  show p.subst (down ((c.at h hp).comp σ)).sub = p.subst σ.sub by rw [down_at hp σ]

include hT hx in
theorem end_right : (pi A B₀ B).Rt c' ((c.at h hp).comp σ)
    (Frame.path A b p f ((c.at h hp).comp σ) t).f₁ (x.res σ) := by
  have := hT.mono hx σ
  rwa [show (f.subst (inst₂ b p)).subst σ.sub = _ from
    (Map.subst_comp f (c.at h hp) σ).symm] at this

theorem end_app (r : Route (.path A b p f ((c.at h hp).comp σ) t) A.rel ((c.at h hp).comp σ) t v)
    (k : x.App c' (down ((c.at h hp).comp σ))
      ((Frame.path A b p f ((c.at h hp).comp σ) t).s.subst
        (inst₂ (Frame.path A b p f ((c.at h hp).comp σ) t).b₀
          (Frame.path A b p f ((c.at h hp).comp σ) t).p₀)) r.start y) :
    (x.res σ).App c' (.id c') (Frame.path A b p f ((c.at h hp).comp σ) t).t₁
      (r.W.res (c'.at r.h₀ r.hp₁)) y := by
  have ea : c'.at r.h₀ r.hp₀ = c'.at r.h₀ r.hp₁ :=
    Map.ext (World.Hom.ext (congrArg₂ inst₂ end_b end_p)) rfl
  rw [Value.app_res, Map.comp_id]
  rw [Route.start, ea, down_at hp σ] at k
  have e := r.s_at
  rw [← end_b, ← end_p] at e
  rw [← e]; exact k

end End

/-- The way of an argument over the end `(b, p)`, with the maps named. -/
theorem linked_mk {F : Frame c' (c.path h)} {ρ : Map c' c.sq} {ρ' : Map c' (c.path h)}
    {t : Tm S} {v y w : Value c'} {l : Value c'.sq} {z : Value c'}
    (e₁ : ρ' = (c.at h hp).comp (c.pr.comp ρ)) (e : F = .path A b p f ρ' t)
    (r : Route F A.rel ρ' t v) (e₂ : z = x.res (c.pr.comp ρ))
    (k : x.App c' (down ρ') (F.s.subst (inst₂ F.b₀ F.p₀)) r.start y)
    (m : r.Link (results B) z y l) (e₃ : l.res (Stage.mix ρ) = w) :
    LinkedAt A B f hp x c' ρ t v w := by
  subst e; subst e₂; exact ⟨ρ', e₁, r, y, l, k, m, e₃⟩

include hT hA hB hf hx

theorem lifted_right : (pi A B₀ B).Rt _ (.id _) f
    (.fn A.ty.valShape B₀.valShape (LiftedAt A B b p f x)) := by
  refine hT.fn_right (by rwa [Map.subst_id]) ?_ ?_ ?_ ?_
  · rintro c' ρ t v w ⟨r, y, -, -⟩; exact r.right_end hA.good
  · intro c' ρ t v hv
    obtain ⟨r⟩ := Route.exists_std₀ (f := f) hp hA hf hv
    have hs := r.start_right (hp := hp) hA.good
    rw [rt_res] at hs
    obtain ⟨y, k, hy⟩ := hx.fn_exists hs
    obtain ⟨w, o, i⟩ := Route.Out.exists r hT hB hf r.path_f₀ rfl (y := y) (by
      rw [r.path_at (hp := hp)]
      rw [r.path_f₀]
      exact (congrArg (fun s => Rt _ c' (.id c') (.app s _) y) (at_term (hp := hp) r)).mp hy)
    exact ⟨w, ⟨r, y, k, o⟩, i⟩
  · rintro c' ρ t v w w' ⟨r, y, k, o⟩ ⟨r', y', k', o'⟩
    obtain rfl := Route.unique hA r r'
    obtain rfl := hx.fn_unique k k'
    exact o.unique r hB o'
  · rintro c' c'' ρ t v w ⟨r, y, k, o⟩ τ
    have o' := o.res r hT τ
    have k' := hx.fn_res k τ
    have e := Tm.subst_inst₂ (Frame.path A b p f ρ t).s (Frame.path A b p f ρ t).b₀
      (Frame.path A b p f ρ t).p₀ τ.sub
    rw [e, ← r.start_res hT.1] at k'
    exact lifted_mk (Frame.path_res τ) (r.res hT.1 τ) k' o'

omit hA hB hf in
/-- The link starts at the lift and ends at the function. -/
theorem linked_ends (e : Bool) {ρ₀ : Map c' c} {t : Tm S} {v w : Value c'}
    (H : LinkedAt A B f hp x c' ((c.side e).comp ρ₀) t v w) :
    (e = false → LiftedAt A B b p f x c' ((c.at h hp).comp ρ₀) t v w) ∧
      (e = true → x.App c' ρ₀ t v w) := by
  obtain ⟨ρ', eρ, r, y, l, k, m, rfl⟩ := H
  have er : c.pr.comp ((c.side e).comp ρ₀) = ρ₀ := by
    rw [← Map.assoc, Stage.pr_side, Map.id_comp]
  rw [er] at eρ m
  subst eρ
  obtain ⟨m₁, m₂⟩ := m.ends r (end_right hT hx) end_b end_p
  rw [Value.app_res, Map.comp_id] at m₂
  constructor
  · rintro rfl; exact ⟨r, y, k, m₁⟩
  · rintro rfl; exact m₂

theorem linked_right : ((pi A B₀ B).atEnd hp).Rt _ (.id _) (f.subst (inst₂ b p))
    (.fn A.ty.valShape B₀.valShape (LinkedAt A B f hp x)) := by
  rw [atEnd, rt_res]; dsimp only; rw [Map.comp_id]
  refine hT.fn_right ?_ ?_ ?_ ?_ ?_
  · rw [show f.subst (inst₂ b p) = f.subst ((c.at h hp).comp c.pr).sub by
      rw [Map.subst_comp]; exact (Exp.subst_var _).symm]
    exact hf.sub ((c.at h hp).comp c.pr).map
  · rintro c' ρ t v w ⟨_, rfl, r, y, l, k, m, rfl⟩
    exact Map.assoc _ _ ρ ▸ r.right_end hA.good
  · intro c' ρ t v hv
    rw [Map.assoc] at hv ⊢
    obtain ⟨r⟩ := Route.exists_std₀ (f := f) hp hA hf hv
    have hs := r.start_right (hp := hp) hA.good
    rw [rt_res] at hs
    obtain ⟨y, k, -⟩ := hx.fn_exists hs
    obtain ⟨l, m, i⟩ := Route.Link.exists r (end_right hT hx) hT hB hf r.path_f₀ end_b end_p
      (end_app r k)
    refine ⟨_, ⟨_, rfl, r, y, l, k, m, rfl⟩, ?_⟩
    have := ((hT.2 _ _ _ _ hv).1.res c'.pr).mono_var i (τ := Stage.mix ρ) rfl
    rw [rt_res] at this
    have e : (Frame.path A b p f ((c.at h hp).comp (c.pr.comp ρ)) t).f₁ =
        (f.subst (inst₂ b p)).subst ρ.sub := by
      change f.subst ((c.at h hp).comp (c.pr.comp ρ)).sub = _
      rw [Map.subst_comp]; rfl
    rw [e] at this
    exact this
  · rintro c' ρ t v w w' ⟨_, rfl, r, y, l, k, m, rfl⟩ ⟨_, rfl, r', y', l', k', m', rfl⟩
    obtain rfl := Route.unique hA r r'
    obtain rfl := hx.fn_unique k k'
    rw [m.unique r (end_right hT hx) hB m']
  · rintro c' c'' ρ t v w ⟨_, rfl, r, y, l, k, m, rfl⟩ τ
    have m' := m.res r (end_right hT hx) hT τ
    have k' := hx.fn_res k τ
    have e := Tm.subst_inst₂ (Frame.path A b p f ((c.at h hp).comp (c.pr.comp ρ)) t).s
      (Frame.path A b p f ((c.at h hp).comp (c.pr.comp ρ)) t).b₀
      (Frame.path A b p f ((c.at h hp).comp (c.pr.comp ρ)) t).p₀ τ.sub
    rw [e, ← r.start_res hT.1] at k'
    refine linked_mk (by rw [Map.assoc, Map.assoc]) (Frame.path_res τ) (r.res hT.1 τ) ?_ k' m' ?_
    · rw [Value.res_res, Map.assoc]
    · rw [Value.res_res, Value.res_res, Stage.mix_comp]

omit hx in
/-- **A function lifts along a path.** -/
theorem lift_pi (hx : ((pi A B₀ B).res (c.at h hp)).Rt c (.id c) (f.subst (inst₂ b p)) x) :
    IsLift h hp (pi A B₀ B) ((pi A B₀ B).atEnd hp) f x
      (.fn A.ty.valShape B₀.valShape (LiftedAt A B b p f x))
      (.fn A.ty.valShape B₀.valShape (LinkedAt A B f hp x)) := by
  have hx := (rt_res_id _ _).1 hx
  have rL := lifted_right hT hA hB hf hx
  have rK := linked_right hT hA hB hf hx
  have rκ : ∀ e : Bool, (pi A B₀ B).Rt c (c.at h hp) (f.subst (inst₂ b p))
      ((Value.fn A.ty.valShape B₀.valShape (LinkedAt A B f hp x)).res (c.side e)) := fun e => by
    have := (hT.res _).mono_var rK (τ := c.side e) rfl
    rw [rt_res] at this
    exact pr_side_eq (c.at h hp) e ▸ this
  have rY : (pi A B₀ B).Rt c (c.at h hp) (f.subst (inst₂ b p))
      ((Value.fn A.ty.valShape B₀.valShape (LiftedAt A B b p f x)).res (c.at h hp)) :=
    hT.mono rL (c.at h hp)
  refine ⟨rL, rK, ?_, ?_, ⟨rfl, rfl⟩⟩
  · refine (rκ false).fn_ext rY fun c' ρ a v w k => ?_
    rw [Value.app_res] at k ⊢
    obtain ⟨s₁, s₂, k⟩ := Value.app_fn.1 k
    exact Value.app_fn.2 ⟨s₁, s₂, (linked_ends hT hx false k).1 rfl⟩
  · refine (rκ true).fn_ext hx fun c' ρ a v w k => ?_
    rw [Value.app_res] at k
    exact (linked_ends hT hx true (Value.app_fn.1 k).2.2).2 rfl

end Lift

section Steps

variable {A' : Ty S} {a b p : Tm S} {h : c.world.Has a A'} {hp : c.world.Has p (.id A' a b)}
  {A : Code (c.path h)} {B₀ : Ty S}
  {B : ∀ c' : Stage S, Map c' (c.path h) → Tm S → Value c' → Code c'}

theorem liftStep_pi (hT : (pi A B₀ B).Good) (hA : A.Nice)
    (hB : ∀ c' ρ t x, A.Rt c' ρ t x → (B c' ρ t x).Nice) : (pi A B₀ B).Lift h hp :=
  fun hu H => ⟨_, _, lift_pi hT hA hB hu H⟩

/-- The lift and the link are given by formulas. -/
theorem unique_pi : (pi A B₀ B).Unique h hp := fun H H' =>
  ⟨H.std.1.trans H'.std.1.symm, H.std.2.trans H'.std.2.symm⟩

end Steps

end Code

end ComputationalPaths.DependentPath
