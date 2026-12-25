/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.FunctionLift

/-!
# Functions over a path from one end and single corners

A right function over a path is determined by its values at one end and at single corners, and such
data come from a function.  Its value at an argument is found along the way of the argument
(`Route`): in each of the four steps, the value is known on one side and at single corners, so the
type of the results fills in the rest.

* `Near`: the values that a family of functions at single corners gives.
* `Fit`: a right value that agrees with these.
* `Fill`: the four steps.
* `Code.full_pi`, `Code.pathExt_pi`: the statements for functions.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c d c' c'' : Stage S}

/-- The value `w` at the argument `v`, given by one of the functions `L k` at a single corner. -/
def Near (L : c.corners → Value (c.on Unit)) (ρ : Map c' c) (a : Tm S) (v w : Value c') : Prop :=
  ∃ (k : c.corners) (ρ₀ : Map c' (c.on Unit)), (c.dot k).comp ρ₀ = ρ ∧ (L k).App c' ρ₀ a v w

theorem Near.of_app {L : c.corners → Value (c.on Unit)} {k : c.corners} {ρ₀ : Map c' (c.on Unit)}
    {a : Tm S} {v w : Value c'} (h : (L k).App c' ρ₀ a v w) :
    Near L ((c.dot k).comp ρ₀) a v w := ⟨k, ρ₀, rfl, h⟩

/-- A map to a single corner is determined by its composite. -/
theorem Stage.dot_inj {k k' : c.corners} {ρ₀ ρ₁ : Map c' (c.on Unit)}
    (e : (c.dot k).comp ρ₀ = (c.dot k').comp ρ₁) : k = k' ∧ ρ₀ = ρ₁ :=

  ⟨congrFun (congrArg Map.fn e) c'.ne.some,
    Map.ext (show ((c.dot k).comp ρ₀).map = _ from congrArg Map.map e)
      (funext fun _ => rfl)⟩

/-- A map that sends all corners to one factors through this corner. -/
theorem Stage.factor (ρ : Map c' c) {k : c.corners} (e : ∀ j, ρ.fn j = k) :
    (c.dot k).comp ⟨ρ.map, fun _ => ()⟩ = ρ :=
  Map.ext rfl (funext fun j => (e j).symm)

section Local

variable {A : Code c} {B₀ : Ty S} {B : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Code c'}
  {f : Tm S} {L : c.corners → Value (c.on Unit)}
  (hL : ∀ k, (Code.pi A B₀ B).Rt _ (c.dot k) f (L k))
  {ρ : Map c' c} {a : Tm S} {v w w' : Value c'}

/-- `w` is a right value of the function at the argument `v`. -/
abbrev IsResult (B : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Code c') (f : Tm S) (ρ : Map c' c)
    (a : Tm S) (v w : Value c') : Prop :=
  (B c' ρ a v).Rt c' (.id c') (.app (f.subst ρ.sub) a) w

theorem IsResult.res (hT : (Code.pi A B₀ B).Good) (hv : A.Rt c' ρ a v) (H : IsResult B f ρ a v w)
    (τ : Map c'' c') : IsResult B f (ρ.comp τ) (a.subst τ.sub) (v.res τ) (w.res τ) := by
  have := (hT.2 _ _ _ _ hv).1.res_right H τ
  rw [IsResult, hT.fn_res_of hv τ rfl rfl rfl, Map.subst_comp]; exact this

theorem IsResult.var (hT : (Code.pi A B₀ B).Good) (hv : A.Rt c' ρ a v) (H : IsResult B f ρ a v w)
    {τ : Map c'' c'} (e : τ.sub = .var) : IsResult B f (ρ.comp τ) a (v.res τ) (w.res τ) := by
  have := H.res hT hv τ
  rwa [e, Exp.subst_var] at this

include hL

theorem Near.unique (H : Near L ρ a v w) (H' : Near L ρ a v w') : w = w' := by
  obtain ⟨k, ρ₀, e, h⟩ := H
  obtain ⟨k', ρ₁, e', h'⟩ := H'
  obtain ⟨rfl, rfl⟩ := Stage.dot_inj (e.trans e'.symm)
  exact (hL k).fn_unique h h'

theorem Near.res (H : Near L ρ a v w) (τ : Map c'' c') :
    Near L (ρ.comp τ) (a.subst τ.sub) (v.res τ) (w.res τ) := by
  obtain ⟨k, ρ₀, rfl, h⟩ := H
  exact ⟨k, ρ₀.comp τ, (Map.assoc _ _ _).symm, (hL k).fn_res h τ⟩

theorem Near.var (H : Near L ρ a v w) {τ : Map c'' c'} (e : τ.sub = .var) :
    Near L (ρ.comp τ) a (v.res τ) (w.res τ) := by
  have := H.res hL τ
  rwa [e, Exp.subst_var] at this

theorem Near.exists {k : c.corners} (e : ∀ j, ρ.fn j = k) (hv : A.Rt c' ρ a v) :
    ∃ w, Near L ρ a v w ∧ IsResult B f ρ a v w := by
  have e' := Stage.factor ρ e
  obtain ⟨w, h, r⟩ := (hL k).fn_exists (ρ := ⟨ρ.map, fun _ => ()⟩) (a := a) (v := v)
    (by rw [e']; exact hv)
  exact ⟨w, ⟨k, _, e', h⟩, by rw [e'] at r; exact r⟩

omit hL in
/-- A right value that agrees with the functions at single corners. -/
def Fit (B : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Code c') (f : Tm S)
    (L : c.corners → Value (c.on Unit)) (ρ : Map c' c) (a : Tm S) (v w : Value c') : Prop :=
  IsResult B f ρ a v w ∧ ∀ k, Near L (ρ.comp (c'.dot k)) a (v.res (c'.dot k)) (w.res (c'.dot k))

omit hL in
/-- A right value over two copies of each corner that agrees with the functions at both copies. -/
def Fit₂ (B : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Code c') (f : Tm S)
    (L : c.corners → Value (c.on Unit)) (ρ : Map c' c) (a : Tm S) (v w : Value c'.sq) : Prop :=
  IsResult B f (ρ.comp c'.pr) a v w ∧
    ∀ k, Near L ((ρ.comp c'.pr).comp (c'.tooth k)) a (v.res (c'.tooth k)) (w.res (c'.tooth k))

theorem Fit.res (hT : (Code.pi A B₀ B).Good) (hv : A.Rt c' ρ a v) (H : Fit B f L ρ a v w)
    (τ : Map c'' c') : Fit B f L (ρ.comp τ) (a.subst τ.sub) (v.res τ) (w.res τ) := by
  refine ⟨H.1.res hT hv τ, fun k => ?_⟩
  have := (H.2 (τ.fn k)).res hL (τ.dot k)
  rw [Value.res_res, Value.res_res, Map.assoc, Stage.dot_comp, ← Map.assoc, ← Value.res_res,
    ← Value.res_res] at this
  exact this

theorem Fit₂.side {v w : Value c'.sq} (hT : (Code.pi A B₀ B).Good)
    (hv : A.Rt c'.sq (ρ.comp c'.pr) a v) (H : Fit₂ B f L ρ a v w) (e : Bool) :
    Fit B f L ρ a (v.res (c'.side e)) (w.res (c'.side e)) := by
  have h := H.1.var hT hv (τ := c'.side e) rfl
  rw [pr_side_eq] at h
  refine ⟨h, fun k => ?_⟩
  have := (H.2 k).var hL (τ := c'.tip e) rfl
  rw [Value.res_res, Value.res_res, Map.assoc, Stage.tooth_tip, ← Map.assoc, pr_side_eq,
    ← Value.res_res, ← Value.res_res] at this
  exact this

theorem Fit₂.res {v w : Value c'.sq} (hT : (Code.pi A B₀ B).Good)
    (hv : A.Rt c'.sq (ρ.comp c'.pr) a v) (H : Fit₂ B f L ρ a v w) (τ : Map c'' c') :
    Fit₂ B f L (ρ.comp τ) (a.subst τ.sub) (v.res τ.sq) (w.res τ.sq) := by
  have e : (ρ.comp c'.pr).comp τ.sq = (ρ.comp τ).comp c''.pr :=
    (Map.assoc ρ c'.pr τ.sq).trans ((congrArg ρ.comp (Stage.pr_comp τ)).trans
      (Map.assoc ρ τ c''.pr).symm)
  refine ⟨e ▸ H.1.res hT hv τ.sq, fun k => ?_⟩
  have := (H.2 (τ.fn k)).res hL (τ.tooth k)
  rw [Value.res_res, Value.res_res, Map.assoc, Stage.tooth_comp, ← Map.assoc, ← Value.res_res,
    ← Value.res_res, e] at this
  exact this

section Steps

variable (hT : (Code.pi A B₀ B).Good) (hB : ∀ c' ρ t x, A.Rt c' ρ t x → (B c' ρ t x).Nice)
include hB

theorem Fit₂.unique {v w w' : Value c'.sq} (hv : A.Rt c'.sq (ρ.comp c'.pr) a v)
    (H : Fit₂ B f L ρ a v w) (H' : Fit₂ B f L ρ a v w')
    (e : w.res (c'.side false) = w'.res (c'.side false)) : w = w' :=
  (hB _ _ _ _ hv).comb_ext H.1 H'.1 e fun k => (H.2 k).unique hL (H'.2 k)

section Over

variable {A' : Ty S} {a₀ b₀ p₀ : Tm S} {h : c'.world.Has a₀ A'}
  {hp : c'.world.Has p₀ (.id A' a₀ b₀)} {σ : Map (c'.path h) c} {V W W' : Value (c'.path h)}

theorem Fit.unique (hV : A.Rt _ σ a V) (H : Fit B f L σ a V W) (H' : Fit B f L σ a V W')
    (e : W.res (c'.at h hp) = W'.res (c'.at h hp)) : W = W' :=
  (hB _ _ _ _ hV).path_ext h hp H.1 H'.1 e fun k => (H.2 k).unique hL (H'.2 k)

include hT

theorem Fit.exists (hV : A.Rt _ σ a V) {y : Value c'}
    (H : Fit B f L (σ.comp (c'.at h hp)) (a.subst (c'.at h hp).sub) (V.res (c'.at h hp)) y) :
    ∃ W, Fit B f L σ a V W ∧ W.res (c'.at h hp) = y := by
  have key := fun k => Near.exists hL (ρ := σ.comp ((c'.path h).dot k)) (k := σ.fn k)
    (fun _ => rfl) (hT.1.mono_var hV (τ := (c'.path h).dot k) rfl)
  choose E n r using key
  obtain ⟨W, rW, e, e'⟩ := (hB _ _ _ _ hV).full h hp (u := .app (f.subst σ.sub) a) (x := y)
    (L := E) (by
      have := H.1
      rw [IsResult, hT.fn_res_of hV (c'.at h hp) rfl rfl rfl, Map.subst_comp] at this
      exact this) (fun k => by
      have := r k
      rw [IsResult, hT.fn_res_var hV rfl] at this
      have e : f.subst (σ.comp ((c'.path h).dot k)).sub = f.subst σ.sub := by
        rw [Map.subst_comp]; exact Exp.subst_var _
      rw [e] at this
      exact this) fun k => by
      have := (n k).res hL ((c'.on Unit).at h hp)
      have q : (σ.comp ((c'.path h).dot k)).comp ((c'.on Unit).at h hp) =
          (σ.comp (c'.at h hp)).comp (c'.dot k) := by
        exact (Map.assoc σ ((c'.path h).dot k) _).trans
          ((congrArg σ.comp (Stage.part_at h hp _)).trans (Map.assoc σ (c'.at h hp) _).symm)
      have q' : (V.res ((c'.path h).dot k)).res ((c'.on Unit).at h hp) =
          (V.res (c'.at h hp)).res (c'.dot k) := by
        exact (Value.res_res V ((c'.path h).dot k) _).trans
          ((congrArg V.res (Stage.part_at h hp _)).trans (Value.res_res V (c'.at h hp) _).symm)
      rw [q, q'] at this
      exact this.unique hL (H.2 k)
  exact ⟨W, ⟨rW, fun k => by rw [e' k]; exact n k⟩, e⟩

end Over

include hT

theorem Fit₂.exists {v : Value c'.sq} (hv : A.Rt c'.sq (ρ.comp c'.pr) a v) {y : Value c'}
    (H : Fit B f L ρ a (v.res (c'.side false)) y) :
    ∃ w, Fit₂ B f L ρ a v w ∧ w.res (c'.side false) = y := by
  have key := fun k => Near.exists hL (ρ := (ρ.comp c'.pr).comp (c'.tooth k)) (k := ρ.fn k)
    (fun _ => rfl) (hT.1.mono_var hv (τ := c'.tooth k) rfl)
  choose E n r using key
  obtain ⟨W, rW, e, e'⟩ := (hB _ _ _ _ hv).comb (t := .app (f.subst (ρ.comp c'.pr).sub) a)
    (x := y) (E := E) (by
      have := H.1
      rw [IsResult, hT.fn_res_of hv (c'.side false) (pr_side_eq ρ false) (Exp.subst_var a) rfl]
        at this
      rw [show f.subst (ρ.comp c'.pr).sub = f.subst ρ.sub by
        rw [Map.subst_comp]; exact Exp.subst_var _]
      exact this) (fun k => by
      have := r k
      rw [IsResult, hT.fn_res_var hv rfl] at this
      have e : f.subst ((ρ.comp c'.pr).comp (c'.tooth k)).sub = f.subst (ρ.comp c'.pr).sub := by
        rw [Map.subst_comp]; exact Exp.subst_var _
      rw [e] at this
      exact this) fun k => by
      have := (n k).var hL (τ := c'.tip false) rfl
      rw [Value.res_res, Map.assoc, Stage.tooth_tip, ← Map.assoc, pr_side_eq,
        ← Value.res_res] at this
      exact this.unique hL (H.2 k)
  exact ⟨W, ⟨rW, fun k => by rw [e' k]; exact n k⟩, e⟩

end Steps

/-! ## The four steps -/

section Way

variable {F : Frame c' c} (r : Route F A.rel ρ a v)

omit hL in
/-- The value `w` at the argument `v` comes from the value `y` at the start of the way, by values
that agree with the functions at single corners. -/
def Fill (B : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Code c') (f : Tm S)
    (L : c.corners → Value (c.on Unit)) (r : Route F A.rel ρ a v) (y w : Value c') : Prop :=
  ∃ (w₀ : Value (c'.path r.h₀)) (m₁ : Value c'.sq) (w₂ : Value (c'.path r.h₁)) (m₃ : Value c'.sq),
    Fit B f L r.ov F.s r.W w₀ ∧ w₀.res (c'.at r.h₀ r.hp₀) = y ∧
    Fit₂ B f L ρ F.t₁ r.μ m₁ ∧ m₁.res (c'.side false) = w₀.res (c'.at r.h₀ r.hp₁) ∧
    Fit B f L (ρ.comp (c'.back r.h₁)) (.var 1) r.V w₂ ∧
      w₂.res (c'.base r.h₁) = m₁.res (c'.side true) ∧
    Fit₂ B f L ρ a r.κ m₃ ∧ m₃.res (c'.side false) = w₂.res (c'.at r.h₁ r.hk) ∧
      m₃.res (c'.side true) = w

variable (hT : (Code.pi A B₀ B).Good) (hB : ∀ c' ρ t x, A.Rt c' ρ t x → (B c' ρ t x).Nice)

theorem Fill.unique (hB : ∀ c' ρ t x, A.Rt c' ρ t x → (B c' ρ t x).Nice) {y : Value c'}
    (H : Fill B f L r y w) (H' : Fill B f L r y w') : w = w' := by
  obtain ⟨w₀, m₁, w₂, m₃, a₀, e₀, a₁, e₁, a₂, e₂, a₃, e₃, rfl⟩ := H
  obtain ⟨w₀', m₁', w₂', m₃', a₀', e₀', a₁', e₁', a₂', e₂', a₃', e₃', rfl⟩ := H'
  obtain rfl := a₀.unique hL hB r.right_W a₀' (e₀.trans e₀'.symm)
  obtain rfl := a₁.unique hL hB r.right_μ a₁' (e₁.trans e₁'.symm)
  obtain rfl := a₂.unique (hp := .refl r.h₁.regular.2 r.h₁) hL hB r.right_V a₂'
    (e₂.trans e₂'.symm)
  obtain rfl := a₃.unique hL hB r.right_κ a₃' (e₃.trans e₃'.symm)
  rfl

theorem Fill.exists (hT : (Code.pi A B₀ B).Good)
    (hB : ∀ c' ρ t x, A.Rt c' ρ t x → (B c' ρ t x).Nice) {y : Value c'}
    (hy : Fit B f L (r.ov.comp (c'.at r.h₀ r.hp₀)) (F.s.subst (inst₂ F.b₀ F.p₀)) r.start y) :
    ∃ w, Fill B f L r y w ∧ Fit B f L ρ a v w := by
  obtain ⟨w₀, a₀, e₀⟩ := Fit.exists hL hT hB r.right_W hy
  have q₀ := a₀.res hL hT r.right_W (c'.at r.h₀ r.hp₁)
  rw [r.ov_at] at q₀
  obtain ⟨m₁, a₁, e₁⟩ := Fit₂.exists hL hT hB r.right_μ (y := w₀.res (c'.at r.h₀ r.hp₁)) (by
    rw [r.liftW.start, ← r.s_at]; exact q₀)
  have q₁ := a₁.side hL hT r.right_μ true
  rw [r.liftW.end] at q₁
  obtain ⟨w₂, a₂, e₂⟩ := Fit.exists (hp := .refl r.h₁.regular.2 r.h₁) hL hT hB r.right_V
    (y := m₁.res (c'.side true)) (by rw [back_at_eq]; exact q₁)
  have q₂ := a₂.res hL hT r.right_V (c'.at r.h₁ r.hk)
  rw [back_at_eq] at q₂
  obtain ⟨m₃, a₃, e₃⟩ := Fit₂.exists hL hT hB r.right_κ (y := w₂.res (c'.at r.h₁ r.hk)) (by
    rw [r.liftV.start]; exact q₂)
  have q₃ := a₃.side hL hT r.right_κ true
  rw [r.liftV.end] at q₃
  exact ⟨_, ⟨w₀, m₁, w₂, m₃, a₀, e₀, a₁, e₁, a₂, e₂, a₃, e₃, rfl⟩, q₃⟩

theorem Fill.res (hT : (Code.pi A B₀ B).Good) {y : Value c'} (H : Fill B f L r y w)
    (τ : Map c'' c') : Fill B f L (r.res hT.1 τ) (y.res τ) (w.res τ) := by
  obtain ⟨w₀, m₁, w₂, m₃, a₀, e₀, a₁, e₁, a₂, e₂, a₃, e₃, rfl⟩ := H
  have side : ∀ (z : Value c'.sq) (e : Bool), (z.res (c'.side e)).res τ =
      (z.res τ.sq).res (c''.side e) := fun z e => by
    rw [Value.res_res, Value.res_res, Stage.side_comp]
  have at' : ∀ {A' : Ty S} {a₀ b₀ p₀ : Tm S} {h : c'.world.Has a₀ A'}
      (hp : c'.world.Has p₀ (.id A' a₀ b₀)) (z : Value (c'.path h)), (z.res (c'.at h hp)).res τ =
      (z.res (Stage.over h τ)).res (c''.at (h.sub τ.map) (hp.sub' τ.map)) := fun hp z => by
    rw [Value.res_res, Value.res_res, Stage.over_at]
  refine ⟨w₀.res (Stage.over r.h₀ τ), m₁.res τ.sq, w₂.res (Stage.over r.h₁ τ), m₃.res τ.sq,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := a₀.res hL hT r.right_W (Stage.over r.h₀ τ)
    rw [Stage.over_sub] at this; exact this
  · rw [← e₀]; exact (at' _ _).symm
  · exact a₁.res hL hT r.right_μ τ
  · rw [← side, e₁]; exact at' _ _
  · have := a₂.res hL hT r.right_V (Stage.over r.h₁ τ)
    rw [Map.assoc, Stage.back_over, ← Map.assoc, Stage.over_sub] at this
    exact this
  · rw [← side, ← e₂]; exact (at' (.refl r.h₁.regular.2 r.h₁) _).symm
  · exact a₃.res hL hT r.right_κ τ
  · rw [← side, e₃]; exact at' _ _
  · exact (side _ _).symm

/-! ## A function that agrees with the functions at single corners -/

section Tail

variable {σ : Map d c} {z : Value d} (hz : (Code.pi A B₀ B).Rt d σ (f.subst σ.sub) z)
  (near : ∀ {c' : Stage S} {ρ₁ : Map c' d} {a : Tm S} {v w : Value c'}, z.App c' ρ₁ a v w →
    ∀ {k}, (∀ j, (σ.comp ρ₁).fn j = k) → Near L (σ.comp ρ₁) a v w)
include hz near

omit hL in
theorem fit_of_app {ρ₁ : Map c' d} (h : z.App c' ρ₁ a v w) : Fit B f L (σ.comp ρ₁) a v w := by
  refine ⟨?_, fun k => ?_⟩
  · have := hz.fn_right h
    rw [← Map.subst_comp] at this; exact this
  · rw [Map.assoc]
    exact near (hz.fn_var h rfl) (k := σ.fn (ρ₁.fn k)) fun _ => rfl

omit hL in
theorem fit₂_of_app {ρ₁ : Map c' d} {v w : Value c'.sq} (h : z.App c'.sq (ρ₁.comp c'.pr) a v w) :
    Fit₂ B f L (σ.comp ρ₁) a v w := by
  refine ⟨?_, fun k => ?_⟩
  · have := hz.fn_right h
    rw [← Map.subst_comp, ← Map.assoc] at this; exact this
  · rw [Map.assoc, Map.assoc, ← Map.assoc ρ₁]
    exact near (hz.fn_var h rfl) (k := σ.fn (ρ₁.fn k)) fun _ => rfl

omit hL in
/-- If the values on the way agree with `z` after the first step, then the last one does. -/
theorem Fill.of_app {ρ₁ : Map c' d} (e : σ.comp ρ₁ = ρ) {w₀ : Value (c'.path r.h₀)}
    (h₀ : Fit B f L r.ov F.s r.W w₀)
    (h₁ : z.App c' ρ₁ F.t₁ (r.W.res (c'.at r.h₀ r.hp₁)) (w₀.res (c'.at r.h₀ r.hp₁)))
    (h : z.App c' ρ₁ a v w) : Fill B f L r (w₀.res (c'.at r.h₀ r.hp₀)) w := by
  subst e
  have g := fun {c'' : Stage S} (τ : Map c'' c') => Map.assoc σ ρ₁ τ
  obtain ⟨m₁, b₁, -⟩ := hz.fn_exists (ρ := ρ₁.comp c'.pr) (a := F.t₁) (v := r.μ)
    (by rw [← g]; exact r.right_μ)
  obtain ⟨w₂, b₂, -⟩ := hz.fn_exists (ρ := ρ₁.comp (c'.back r.h₁)) (a := .var 1) (v := r.V)
    (by rw [← g]; exact r.right_V)
  obtain ⟨m₃, b₃, -⟩ := hz.fn_exists (ρ := ρ₁.comp c'.pr) (a := a) (v := r.κ)
    (by rw [← g]; exact r.right_κ)
  have a₂ := fit_of_app hz near b₂
  rw [← g] at a₂
  refine ⟨w₀, m₁, w₂, m₃, h₀, rfl, fit₂_of_app hz near b₁, ?_, a₂, ?_,
    fit₂_of_app hz near b₃, ?_, ?_⟩
  · have := hz.fn_var b₁ (τ := c'.side false) rfl
    rw [pr_side_eq, r.liftW.start] at this
    exact hz.fn_unique this h₁
  · have k₁ := hz.fn_var b₁ (τ := c'.side true) rfl
    rw [pr_side_eq, r.liftW.end] at k₁
    have k₂ := hz.fn_res b₂ (c'.base r.h₁)
    rw [Stage.base, back_at_eq] at k₂
    exact hz.fn_unique k₂ k₁
  · have k₁ := hz.fn_var b₃ (τ := c'.side false) rfl
    rw [pr_side_eq, r.liftV.start] at k₁
    have k₂ := hz.fn_res b₂ (c'.at r.h₁ r.hk)
    rw [back_at_eq] at k₂
    exact hz.fn_unique k₁ k₂
  · have := hz.fn_var b₃ (τ := c'.side true) rfl
    rw [pr_side_eq, r.liftV.end] at this
    exact hz.fn_unique this h

end Tail

end Way

end Local

/-! ## The statements -/

namespace Code

section Path

variable {A' : Ty S} {a b p : Tm S} {h : c.world.Has a A'} {hp : c.world.Has p (.id A' a b)}
  {A : Code (c.path h)} {B₀ : Ty S}
  {B : ∀ c' : Stage S, Map c' (c.path h) → Tm S → Value c' → Code c'}
  {f : Tm S} {x : Value c} {L : c.corners → Value ((c.path h).on Unit)}
  (hT : (pi A B₀ B).Good) (hA : A.Nice) (hB : ∀ c' ρ t x, A.Rt c' ρ t x → (B c' ρ t x).Nice)
  (hL : ∀ k, (pi A B₀ B).Rt _ ((c.path h).dot k) f (L k))
  (hx : (pi A B₀ B).Rt c (c.at h hp) (f.subst (inst₂ b p)) x)
  (e : ∀ k, (L k).res ((c.on Unit).at h hp) = x.res (c.dot k))

include e in
/-- The function at the end agrees with the functions at single corners. -/
theorem near_end {ρ₁ : Map c' c} {t : Tm S} {v w : Value c'} (H : x.App c' ρ₁ t v w)
    {k : c.corners} (hk : ∀ j, ((c.at h hp).comp ρ₁).fn j = k) :
    Near (c := c.path h) L ((c.at h hp).comp ρ₁) t v w := by
  refine ⟨k, ((c.on Unit).at h hp).comp ⟨ρ₁.map, fun _ => ()⟩, ?_, ?_⟩
  · refine (Map.assoc _ _ _).symm.trans ((congrArg (Map.comp · _) (Stage.part_at h hp _)).trans
      ((Map.assoc _ _ _).trans (congrArg _ (Stage.factor ρ₁ hk))))
  · have q : (x.res (c.dot k)).App c' ⟨ρ₁.map, fun _ => ()⟩ t v w := by
      rw [Value.app_res, Stage.factor ρ₁ hk]; exact H
    rw [← e k] at q
    exact Value.app_res.1 q

/-- The value of the function over the path at an argument. -/
def Filled (A : Code (c.path h))
    (B : ∀ c' : Stage S, Map c' (c.path h) → Tm S → Value c' → Code c') (b p f : Tm S)
    (x : Value c) (L : c.corners → Value ((c.path h).on Unit)) (c' : Stage S)
    (ρ : Map c' (c.path h)) (t : Tm S) (v w : Value c') : Prop :=
  ∃ (r : Route (.path A b p f ρ t) A.rel ρ t v) (y : Value c'),
    x.App c' (down ρ) ((Frame.path A b p f ρ t).s.subst
      (inst₂ (Frame.path A b p f ρ t).b₀ (Frame.path A b p f ρ t).p₀)) r.start y ∧
    Fill (c := c.path h) B f L r y w

theorem filled_mk {F : Frame c' (c.path h)} {ρ : Map c' (c.path h)} {t : Tm S}
    {v y w : Value c'} (e : F = .path A b p f ρ t) (r : Route F A.rel ρ t v)
    (k : x.App c' (down ρ) (F.s.subst (inst₂ F.b₀ F.p₀)) r.start y)
    (o : Fill (c := c.path h) B f L r y w) : Filled A B b p f x L c' ρ t v w := by
  subst e; exact ⟨r, y, k, o⟩

include hx in
theorem end_term : (pi A B₀ B).Rt c (c.at h hp) (f.subst (c.at h hp).sub) x := hx

include hT hA hB hL hx e

theorem filled_right (hf : (c.path h).world.Has f (.pi A.ty B₀)) : (pi A B₀ B).Rt _ (.id _) f
    (.fn A.ty.valShape B₀.valShape (Filled A B b p f x L)) := by
  refine hT.fn_right (by rwa [Map.subst_id]) ?_ ?_ ?_ ?_
  · rintro c' ρ t v w ⟨r, y, -, -⟩; exact r.right_end hA.good
  · intro c' ρ t v hv
    obtain ⟨r⟩ := Route.exists_std₀ (f := f) hp hA hf hv
    have hs := r.start_right (hp := hp) hA.good
    rw [rt_res] at hs
    obtain ⟨y, k, -⟩ := hx.fn_exists hs
    obtain ⟨w, o, i⟩ := Fill.exists hL r hT hB (y := y) (by
      rw [r.path_at (hp := hp)]
      exact fit_of_app (end_term hx) (near_end e) k)
    exact ⟨w, ⟨r, y, k, o⟩, i.1⟩
  · rintro c' ρ t v w w' ⟨r, y, k, o⟩ ⟨r', y', k', o'⟩
    obtain rfl := Route.unique hA r r'
    obtain rfl := hx.fn_unique k k'
    exact o.unique hL r hB o'
  · rintro c' c'' ρ t v w ⟨r, y, k, o⟩ τ
    have k' := hx.fn_res k τ
    have e := Tm.subst_inst₂ (Frame.path A b p f ρ t).s (Frame.path A b p f ρ t).b₀
      (Frame.path A b p f ρ t).p₀ τ.sub
    rw [e, ← r.start_res hT.1] at k'
    exact filled_mk (Frame.path_res τ) (r.res hT.1 τ) k' (o.res hL r hT τ)

theorem filled_end (hf : (c.path h).world.Has f (.pi A.ty B₀)) :
    (Value.fn A.ty.valShape B₀.valShape (Filled A B b p f x L)).res (c.at h hp) = x := by
  have rY := filled_right hT hA hB hL hx e hf
  refine (hT.mono rY (c.at h hp)).fn_ext hx fun c' ρ₀ t v w H => ?_
  rw [Value.app_res] at H
  obtain ⟨-, -, r, y, k, o⟩ := Value.app_fn.1 H
  obtain ⟨w', H', -⟩ := hx.fn_exists (ρ := ρ₀) (r.right_end hA.good)
  have o' := o
  obtain ⟨w₀, _, _, _, a₀, e₀, -⟩ := o'
  have q := end_app r k
  rw [Value.app_res, Map.comp_id] at q
  have ea : c'.at r.h₀ r.hp₀ = c'.at r.h₀ r.hp₁ :=
    Map.ext (World.Hom.ext (congrArg₂ inst₂ end_b end_p)) rfl
  have := Fill.of_app r (end_term hx) (near_end e) rfl a₀ (by rw [← ea, e₀, ea]; exact q) H'
  rw [e₀] at this
  rwa [o.unique hL r hB this]

theorem filled_dot (hf : (c.path h).world.Has f (.pi A.ty B₀)) (k : c.corners) :
    (Value.fn A.ty.valShape B₀.valShape (Filled A B b p f x L)).res ((c.path h).dot k) = L k := by
  have rY := filled_right hT hA hB hL hx e hf
  refine Rt.fn_ext (hT.mono_var rY rfl) (hL k) fun c' ρ₀ t v w H => ?_
  rw [Value.app_res] at H
  obtain ⟨-, -, r, y, j, o⟩ := Value.app_fn.1 H
  obtain ⟨w', H', -⟩ := (hL k).fn_exists (ρ := ρ₀) (r.right_end hA.good)
  have o' := o
  obtain ⟨w₀, _, _, _, a₀, e₀, -⟩ := o'
  have hσ : (pi A B₀ B).Rt _ ((c.path h).dot k) (f.subst ((c.path h).dot k).sub) (L k) := by
    rw [show f.subst ((c.path h).dot k).sub = f from Exp.subst_var f]; exact hL k
  -- the functions over the path of the way, at the corner `k`
  have ov : ((c.path h).dot k).comp ⟨r.ov.map, fun _ => ()⟩ = r.ov :=
    Stage.factor r.ov fun j => congrFun r.ov_fn j
  obtain ⟨z₀, n₀, -⟩ := (hL k).fn_exists (ρ := ⟨r.ov.map, fun _ => ()⟩)
    (by rw [ov]; exact r.right_W)
  have b₀ := fit_of_app (L := L) hσ (fun H _ _ => Near.of_app (c := c.path h) H) n₀
  rw [ov] at b₀
  obtain rfl : z₀ = w₀ := by
    refine b₀.unique (hp := r.hp₀) hL hB r.right_W a₀ ?_
    rw [e₀]
    have n₁ := (Near.of_app (c := c.path h) n₀).res hL (c'.at r.h₀ r.hp₀)
    have n₂ := near_end e j (k := k) fun _ => rfl
    rw [ov, r.path_at (hp := hp)] at n₁
    exact n₁.unique hL n₂
  have n₁ := (hL k).fn_res n₀ (c'.at r.h₀ r.hp₁)
  rw [(Stage.dot_inj (c := c.path h) (k := k) (k' := k) ((Map.assoc _ _ _).symm.trans
    ((congrArg (Map.comp · _) ov).trans r.ov_at))).2] at n₁
  have := Fill.of_app r hσ (fun H _ _ => Near.of_app (c := c.path h) H) rfl a₀
    ((congrArg (fun s => (L k).App c' ρ₀ s _ _) r.s_at).mp n₁) H'
  rw [e₀] at this
  rwa [o.unique hL r hB this]

omit hx hL e in
/-- **A function over a path comes from its values at one end and at single corners.** -/
theorem full_pi : (pi A B₀ B).Full h hp := by
  intro f x L hx hL e
  have hL' := fun k => (rt_res_id _ _).1 (hL k)
  have hx' := (rt_res_id _ _).1 hx
  have hf : (c.path h).world.Has f (.pi A.ty B₀) := (hL c.ne.some).has_var rfl
  exact ⟨_, filled_right hT hA hB hL' hx' e hf, filled_end hT hA hB hL' hx' e hf,
    filled_dot hT hA hB hL' hx' e hf⟩

omit hL hx e in
/-- **Such a function is unique.** -/
theorem pathExt_pi : (pi A B₀ B).PathExt h hp := by
  intro f x' y' hx' hy' e₁ e₂
  have hx := hT.mono hx' (c.at h hp)
  have hL := fun k => hT.mono_var hx' (τ := (c.path h).dot k) rfl
  -- the values of both functions come from the same data
  have key : ∀ {z : Value (c.path h)}, (pi A B₀ B).Rt _ (.id _) f z →
      z.res (c.at h hp) = x'.res (c.at h hp) →
      (∀ k, z.res ((c.path h).dot k) = x'.res ((c.path h).dot k)) →
      ∀ {c' : Stage S} {ρ : Map c' (c.path h)} {t : Tm S} {v w : Value c'}, z.App c' ρ t v w →
        ∀ (r : Route (.path A b p f ρ t) A.rel ρ t v) {y : Value c'},
        (x'.res (c.at h hp)).App c' (down ρ) ((Frame.path A b p f ρ t).s.subst
          (inst₂ (Frame.path A b p f ρ t).b₀ (Frame.path A b p f ρ t).p₀)) r.start y →
        Fill (c := c.path h) B f (fun k => x'.res ((c.path h).dot k)) r y w := by
    intro z hz e₁ e₂ c' ρ t v w H r y hy
    have hσ : (pi A B₀ B).Rt _ (.id _) (f.subst (Map.id (c.path h)).sub) z := by
      rw [Map.subst_id]; exact hz
    have near : ∀ {c' : Stage S} {ρ₁ : Map c' (c.path h)} {a : Tm S} {v w : Value c'},
        z.App c' ρ₁ a v w → ∀ {k}, (∀ j, ((Map.id _).comp ρ₁).fn j = k) →
          Near (fun k => x'.res ((c.path h).dot k)) ((Map.id _).comp ρ₁) a v w := by
      intro c' ρ₁ a v w H k hk
      have hk := Stage.factor ρ₁ hk
      refine ⟨k, ⟨ρ₁.map, fun _ => ()⟩, hk, ?_⟩
      dsimp only; rw [← e₂, Value.app_res, hk]; exact H
    obtain ⟨w₀, n₀, -⟩ := hz.fn_exists (ρ := r.ov) r.right_W
    have n₁ := hz.fn_res n₀ (c'.at r.h₀ r.hp₁)
    rw [r.ov_at] at n₁
    have := Fill.of_app r hσ near rfl (fit_of_app hσ near n₀)
      ((congrArg (fun s => z.App c' ρ s _ _) r.s_at).mp n₁) H
    have n₂ := hz.fn_res n₀ (c'.at r.h₀ r.hp₀)
    rw [r.path_at (hp := hp), ← Value.app_res, e₁] at n₂
    rwa [hx.fn_unique n₂ hy] at this
  have hf : (c.path h).world.Has f (.pi A.ty B₀) := by
    have := hx'.has_id; exact this
  refine hx'.fn_ext hy' fun c' ρ t v w H => ?_
  have hv := hx'.fn_arg H
  obtain ⟨r⟩ := Route.exists_std₀ (f := f) hp hA hf hv
  have hs := r.start_right (hp := hp) hA.good
  rw [rt_res] at hs
  obtain ⟨y, k, -⟩ := hx.fn_exists hs
  obtain ⟨w', H', -⟩ := hy'.fn_exists hv
  rwa [(key hx' rfl (fun _ => rfl) H r k).unique hL r hB
    (key hy' e₁.symm (fun k => (e₂ k).symm) H' r k)]

end Path

end Code

end ComputationalPaths.DependentPath
