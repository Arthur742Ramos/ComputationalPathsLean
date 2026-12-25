/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Links

/-!
# Functions over several corners

The statements of `Below` about two copies of the corners, for the codes of types of functions.

An argument over a map `ρ` into two copies of the corners of `c` chooses one copy of each corner.
It extends by constant data to both copies (`spread_exists`), and this extension is unique.  Two
functions are compared, and a function is defined from its parts, at such extended arguments.

* `Code.combExt_pi`, `Code.comb_pi`: a function over two copies of the corners is given by one side
  and by the two copies of each single corner.
* `Code.ext_pi`, `Code.extUnique_pi`: a function on one side extends to both sides in one way by a
  function that sends constant data to constant data.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' c'' d : Stage S}

namespace Code

/-! ## Right functions -/

section Right

variable {A : Code c} {B₀ : Ty S} {B : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Code c'}
  {σ : Map d c} {f : Tm S} {x y : Value d}

section

variable (H : (pi A B₀ B).Rt d σ f x) {ρ : Map c' d} {a : Tm S} {v w w' : Value c'}
include H

theorem Rt.fn_shape : x.shape = .fn A.ty.valShape B₀.valShape := IsFn.shape H

theorem Rt.fn_arg (h : x.App c' ρ a v w) : A.Rt c' (σ.comp ρ) a v := IsFn.arg H h

theorem Rt.fn_unique (h : x.App c' ρ a v w) (h' : x.App c' ρ a v w') : w = w' :=
  IsFn.unique H h h'

theorem Rt.fn_res (h : x.App c' ρ a v w) (τ : Map c'' c') :
    x.App c'' (ρ.comp τ) (a.subst τ.sub) (v.res τ) (w.res τ) := IsFn.res H h τ

theorem Rt.fn_var (h : x.App c' ρ a v w) {τ : Map c'' c'} (e : τ.sub = .var) :
    x.App c'' (ρ.comp τ) a (v.res τ) (w.res τ) := by
  have := H.fn_res h τ
  rwa [e, Exp.subst_var] at this

theorem Rt.fn_exists (h : A.Rt c' (σ.comp ρ) a v) : ∃ w, x.App c' ρ a v w ∧
    (B c' (σ.comp ρ) a v).Rt c' (.id c') (.app (f.subst ρ.sub) a) w := IsFn.exists H h

theorem Rt.fn_right (h : x.App c' ρ a v w) :
    (B c' (σ.comp ρ) a v).Rt c' (.id c') (.app (f.subst ρ.sub) a) w := by
  obtain ⟨w', h', r⟩ := H.fn_exists (H.fn_arg h)
  rwa [H.fn_unique h h']

/-- **Right functions are equal if one has all values of the other.** -/
theorem Rt.fn_ext (H' : (pi A B₀ B).Rt d σ f y)
    (h : ∀ (c' : Stage S) (ρ : Map c' d) (a : Tm S) (v w : Value c'),
      x.App c' ρ a v w → y.App c' ρ a v w) : x = y := by
  refine Value.fn_ext H.fn_shape H'.fn_shape fun c' ρ a v w => ⟨h c' ρ a v w, fun k => ?_⟩
  obtain ⟨w', k', -⟩ := H.fn_exists (H'.fn_arg k)
  rwa [H'.fn_unique k (h _ _ _ _ _ k')]

end

/-- A relation that has one right value for every right argument and commutes with restriction gives
a right function. -/
theorem Good.fn_right (hT : (pi A B₀ B).Good) (hf : d.world.Has f ((Exp.pi A.ty B₀).subst σ.sub))
    {R : ∀ c' : Stage S, Map c' d → Tm S → Value c' → Value c' → Prop}
    (arg : ∀ {c' : Stage S} {ρ : Map c' d} {a : Tm S} {v w : Value c'}, R c' ρ a v w →
      A.Rt c' (σ.comp ρ) a v)
    (ex : ∀ {c' : Stage S} {ρ : Map c' d} {a : Tm S} {v : Value c'}, A.Rt c' (σ.comp ρ) a v →
      ∃ w, R c' ρ a v w ∧ (B c' (σ.comp ρ) a v).Rt c' (.id c') (.app (f.subst ρ.sub) a) w)
    (un : ∀ {c' : Stage S} {ρ : Map c' d} {a : Tm S} {v w w' : Value c'}, R c' ρ a v w →
      R c' ρ a v w' → w = w')
    (res : ∀ {c' c'' : Stage S} {ρ : Map c' d} {a : Tm S} {v w : Value c'}, R c' ρ a v w →
      ∀ τ : Map c'' c', R c'' (ρ.comp τ) (a.subst τ.sub) (v.res τ) (w.res τ)) :
    (pi A B₀ B).Rt d σ f (.fn A.ty.valShape B₀.valShape R) := by
  have sh : ∀ {c' : Stage S} {ρ : Map c' d} {a : Tm S} {v w : Value c'}, R c' ρ a v w →
      (Value.fn A.ty.valShape B₀.valShape R).App c' ρ a v w := fun {c' ρ a v w} h => by
    have hv := arg h
    obtain ⟨g, e, -⟩ := hT.2 _ _ _ _ hv
    obtain ⟨w', h', r⟩ := ex hv
    obtain rfl := un h h'
    refine Value.app_fn.2 ⟨hT.1.shape hv, ?_, h⟩
    rw [g.shape r, e, Exp.valShape_subst]
  exact ⟨hf, rfl, fun hv => by obtain ⟨w, h, r⟩ := ex hv; exact ⟨w, sh h, r⟩,
    fun h => arg (Value.app_fn.1 h).2.2,
    fun h h' => un (Value.app_fn.1 h).2.2 (Value.app_fn.1 h').2.2,
    fun h τ => sh (res (Value.app_fn.1 h).2.2 τ)⟩

/-- The code of the results, after a restriction that keeps the terms. -/
theorem Good.fn_res_var (hT : (pi A B₀ B).Good) {ρ : Map c' c} {a : Tm S} {v : Value c'}
    (hv : A.Rt c' ρ a v) {τ : Map c'' c'} (e : τ.sub = .var) :
    B c'' (ρ.comp τ) a (v.res τ) = (B c' ρ a v).res τ := by
  have := (hT.2 _ _ _ _ hv).2.2 _ τ
  rwa [e, Exp.subst_var] at this

theorem Good.mono_var {T : Code c} (hT : T.Good) {ρ : Map c' c} {t : Tm S} {x : Value c'}
    (h : T.Rt c' ρ t x) {τ : Map c'' c'} (e : τ.sub = .var) :
    T.Rt c'' (ρ.comp τ) t (x.res τ) := by
  have := hT.mono h τ
  rwa [e, Exp.subst_var] at this

end Right

/-! ## Extended arguments -/

section Spread

variable {A : Code c.sq} (hA : A.Nice) {ρ : Map c' c.sq} {a : Tm S} {v : Value c'}
include hA

/-- **An argument over one copy of each corner extends to both copies by constant data.** -/
theorem Nice.spread_exists (hv : A.Rt c' ρ a v) : ∃ V : Value c'.sq,
    A.Rt c'.sq (c.pr.comp ρ).sq a V ∧ V.res (Stage.mix ρ) = v ∧ V.Flat := by
  have : ((A.res (c.pr.comp ρ).sq).res (c'.pick fun k => (ρ.fn k).2)).Rt c' (.id c') a v := by
    rw [res_res, rt_res_id]
    exact (Stage.sq_mix ρ).symm ▸ hv
  obtain ⟨V, r, e, f⟩ := (hA.res (c.pr.comp ρ).sq).pick_exists _ this
  exact ⟨V, (rt_res_id _ _).1 r, e, f⟩

theorem Nice.spread_unique {V V' : Value c'.sq} (h : A.Rt c'.sq (c.pr.comp ρ).sq a V)
    (h' : A.Rt c'.sq (c.pr.comp ρ).sq a V') (f : V.Flat) (f' : V'.Flat)
    (e : V.res (Stage.mix ρ) = V'.res (Stage.mix ρ)) : V = V' :=
  (hA.res (c.pr.comp ρ).sq).pick_unique (fun k => (ρ.fn k).2) ((rt_res_id _ _).2 h)
    ((rt_res_id _ _).2 h') f f' e

end Spread

/-! ## Functions over two copies of the corners -/

section Pi

variable {A : Code c.sq} {B₀ : Ty S}
  {B : ∀ c' : Stage S, Map c' c.sq → Tm S → Value c' → Code c'}
  (hT : (pi A B₀ B).Good) (hA : A.Nice) (hB : ∀ c' ρ t x, A.Rt c' ρ t x → (B c' ρ t x).Nice)

/-- A value at the chosen copies, from the value at the extended argument. -/
theorem app_mix {T : Code c.sq} {f : Tm S} {x : Value c.sq} (hT : T = pi A B₀ B)
    (H : T.Rt _ (.id _) f x) {ρ : Map c' c.sq} {a : Tm S} {V W : Value c'.sq}
    (h : x.App c'.sq (c.pr.comp ρ).sq a V W) :
    x.App c' ρ a (V.res (Stage.mix ρ)) (W.res (Stage.mix ρ)) := by
  subst hT
  have := H.fn_var h (τ := Stage.mix ρ) rfl
  rwa [Stage.sq_mix] at this

include hA hB

theorem combExt_pi : (pi A B₀ B).CombExt := by
  intro f x y hx hy h₀ h₁
  refine hx.fn_ext hy fun c' ρ a v w h => ?_
  obtain ⟨V, hV, rfl, -⟩ := hA.spread_exists (ρ := ρ) (hx.fn_arg h)
  obtain ⟨W, k, r⟩ := hx.fn_exists (ρ := (c.pr.comp ρ).sq) hV
  obtain ⟨W', k', r'⟩ := hy.fn_exists (ρ := (c.pr.comp ρ).sq) hV
  obtain rfl : W = W' := by
    refine (hB _ _ _ _ hV).comb_ext r r' ?_ fun i => ?_
    · have k₁ := hx.fn_var k (τ := c'.side false) rfl
      rw [Stage.side_comp, ← Value.app_res, h₀, Value.app_res, ← Stage.side_comp] at k₁
      exact hy.fn_unique k₁ (hy.fn_var k' rfl)
    · have k₁ := hx.fn_var k (τ := c'.tooth i) rfl
      rw [← Stage.tooth_comp, ← Value.app_res, h₁, Value.app_res, Stage.tooth_comp] at k₁
      exact hy.fn_unique k₁ (hy.fn_var k' rfl)
  rw [hx.fn_unique h (app_mix rfl hx k)]
  exact app_mix rfl hy k'

theorem extUnique_pi : (pi A B₀ B).ExtUnique := by
  intro e f x y hx hy fx fy h₀
  rw [Value.flat_fn hx.fn_shape] at fx
  rw [Value.flat_fn hy.fn_shape] at fy
  refine hx.fn_ext hy fun c' ρ a v w h => ?_
  obtain ⟨V, hV, rfl, fV⟩ := hA.spread_exists (ρ := ρ) (hx.fn_arg h)
  obtain ⟨W, k, r⟩ := hx.fn_exists (ρ := (c.pr.comp ρ).sq) hV
  obtain ⟨W', k', r'⟩ := hy.fn_exists (ρ := (c.pr.comp ρ).sq) hV
  obtain rfl : W = W' := by
    refine (hB _ _ _ _ hV).ext_unique e r r' (fx _ _ _ (Stage.pr_comp _) _ _ _ fV k)
      (fy _ _ _ (Stage.pr_comp _) _ _ _ fV k') ?_
    have k₁ := hx.fn_var k (τ := c'.side e) rfl
    rw [Stage.side_comp, ← Value.app_res, h₀, Value.app_res, ← Stage.side_comp] at k₁
    exact hy.fn_unique k₁ (hy.fn_var k' rfl)
  rw [hx.fn_unique h (app_mix rfl hx k)]
  exact app_mix rfl hy k'

include hT

theorem ext_pi : (pi A B₀ B).Ext := by
  intro e f x hx
  have hx' := (rt_res_id _ _).1 hx
  -- the value at an extended argument
  let R : ∀ c' : Stage S, Map c' c.sq → Tm S → Value c' → Value c' → Prop := fun c' ρ a v w =>
    ∃ V W : Value c'.sq, A.Rt c'.sq (c.pr.comp ρ).sq a V ∧ V.Flat ∧ V.res (Stage.mix ρ) = v ∧
      (B c'.sq (c.pr.comp ρ).sq a V).Rt _ (.id _) (.app (f.subst ρ.sub) a) W ∧ W.Flat ∧
        x.App c' (c.pr.comp ρ) a (V.res (c'.side e)) (W.res (c'.side e)) ∧ W.res (Stage.mix ρ) = w
  have key : ∀ {c' : Stage S} {σ : Map c' c} {a : Tm S} {V : Value c'.sq}, A.Rt c'.sq σ.sq a V →
      ∃ W, (B c'.sq σ.sq a V).Rt _ (.id _) (.app (f.subst σ.sub) a) W ∧ W.Flat ∧
        x.App c' σ a (V.res (c'.side e)) (W.res (c'.side e)) := fun {c' σ a V} hV => by
    have hV' := hA.good.mono_var hV (τ := c'.side e) rfl
    rw [Stage.side_comp] at hV'
    obtain ⟨w, h, r⟩ := hx'.fn_exists hV'
    obtain ⟨W, r', rfl, fW⟩ := (hB _ _ _ _ hV).ext e (x := w) (r.cast (by
      rw [← hT.fn_res_var hV rfl, Stage.side_comp]))
    exact ⟨W, r', fW, h⟩
  have hR : (pi A B₀ B).Rt _ (.id _) f (.fn A.ty.valShape B₀.valShape R) := by
    refine hT.fn_right (by have := hx.has_var rfl; rwa [Map.subst_id]) ?_ ?_ ?_ ?_
    · rintro c' ρ a _ _ ⟨V, W, hV, -, rfl, -⟩
      have := hA.good.mono_var hV (τ := Stage.mix ρ) rfl
      rwa [Stage.sq_mix] at this
    · intro c' ρ a v hv
      obtain ⟨V, hV, rfl, fV⟩ := hA.spread_exists (ρ := ρ) hv
      obtain ⟨W, r, fW, h⟩ := key hV
      refine ⟨_, ⟨V, W, hV, fV, rfl, r, fW, h, rfl⟩, ?_⟩
      refine (((hB _ _ _ _ hV).good.res_var r (ρ := Stage.mix ρ) rfl)).cast ?_
      rw [← hT.fn_res_var hV rfl, Stage.sq_mix]; rfl
    · rintro c' ρ a _ _ _ ⟨V, W, hV, fV, rfl, r, fW, h, rfl⟩
        ⟨V', W', hV', fV', eV, r', fW', h', rfl⟩
      obtain rfl := hA.spread_unique hV hV' fV fV' eV.symm
      rw [(hB _ _ _ _ hV).ext_unique e r r' fW fW' (hx'.fn_unique h h')]
    · rintro c' c'' ρ a _ _ ⟨V, W, hV, fV, rfl, r, fW, h, rfl⟩ τ
      refine ⟨V.res τ.sq, W.res τ.sq, hA.good.mono hV τ.sq, fV.res_sq τ, ?_, ?_, fW.res_sq τ, ?_,
        ?_⟩
      · rw [Value.res_res, Value.res_res, Stage.mix_comp]
      · have := (hB _ _ _ _ hV).good.res_right r τ.sq
        rw [← (hT.2 _ _ _ _ hV).2.2] at this
        rw [Map.subst_comp]; exact this
      · have := hx'.fn_res h τ
        rw [Value.res_res, Value.res_res, ← Stage.side_comp, ← Value.res_res, ← Value.res_res]
          at this
        rw [← Map.assoc]; exact this
      · rw [Value.res_res, Value.res_res, Stage.mix_comp]
  refine ⟨_, hR, ?_, ?_⟩
  · refine Rt.fn_ext (σ := c.side e) (f := f) ?_ hx' fun c' ρ a v w h => ?_
    · exact (hT.mono_var hR (τ := c.side e) rfl :)
    · obtain ⟨-, -, V, W, hV, fV, rfl, r, fW, k, rfl⟩ := Value.app_fn.1 (Value.app_res.1 h)
      exact k
  · rw [Value.flat_fn rfl]
    intro c' g σ eg a v w fv h
    obtain ⟨-, -, V, W, hV, fV, rfl, r, fW, k, rfl⟩ := Value.app_fn.1 h
    -- the copy that `g` chooses
    let β : Map c'.sq c'.sq := ⟨.id _, fun x => (x.1, (g.fn x).2)⟩
    have eβ : σ.sq.comp β = g := Map.ext (congrArg Map.map eg).symm (funext fun x =>
      Prod.ext (congrFun (congrArg Map.fn eg) x).symm rfl)
    have eg' : f.subst g.sub = f.subst σ.sub := by
      rw [← eβ, Map.subst_comp]; exact Exp.subst_var _
    -- the argument extended from the first copy
    have hv := hA.good.mono_var hV (τ := Stage.mix g) rfl
    rw [Stage.sq_mix] at hv
    have hv₀ := hA.good.mono_var hv (τ := c'.side false) rfl
    have eσ : c.pr.comp (g.comp (c'.side false)) = σ := by
      rw [← Map.assoc, eg, Map.assoc, Stage.pr_side, Map.comp_id]
    obtain ⟨U, hU, eU, fU⟩ := hA.spread_exists hv₀
    rw [eσ] at hU
    obtain ⟨Z, rZ, fZ, hZ⟩ := key hU
    have e₁ : U.res β = V.res (Stage.mix g) := by
      refine (hA.res g).ext_unique false (t := a) ((rt_res_id _ _).2 ?_) ((rt_res_id _ _).2 hv)
        (fU.res (σ := .id c') rfl) fv ?_
      · have := hA.good.mono_var hU (τ := β) rfl
        rwa [eβ] at this
      · rw [Value.res_res]; exact eU
    have eq : (c.pr.comp g).sq = σ.sq.comp c'.pr.sq := by rw [eg, Stage.sq_comp]
    have hU' := hA.good.mono_var hU (τ := c'.pr.sq) rfl
    obtain rfl : U.res c'.pr.sq = V :=
      hA.spread_unique (eq ▸ hU') hV (fU.res_sq c'.pr) fV (by rw [Value.res_res]; exact e₁)
    obtain rfl : Z.res c'.pr.sq = W := by
      refine (hB _ _ _ _ hV).ext_unique e (t := .app (f.subst σ.sub) a) ?_ (eg' ▸ r)
        (fZ.res_sq c'.pr) fW ?_
      · refine ((hB _ _ _ _ hU).good.res_var rZ (ρ := c'.pr.sq) rfl).cast ?_
        rw [← hT.fn_res_var hU rfl, eq]
      · have := hx'.fn_var hZ (τ := c'.pr) rfl
        rw [Value.res_res, Value.res_res, ← Stage.side_comp, ← Value.res_res, ← Value.res_res,
          ← eg] at this
        exact hx'.fn_unique this k
    rw [Value.res_res]
    exact fZ.res (f := β) (σ := .id c') rfl

theorem comb_pi : (pi A B₀ B).Comb := by
  intro f x E hx hE e
  have hx' := (rt_res_id _ _).1 hx
  have hE' := fun k => (rt_res_id _ _).1 (hE k)
  have tf : c.sq.world.Has f (Exp.pi A.ty B₀) := hx.has_var rfl
  -- the value at an extended argument
  let P : ∀ {c' : Stage S}, Map c' c → Tm S → Value c'.sq → Value c'.sq → Prop :=
    fun {c'} σ a V W =>
      (B c'.sq σ.sq a V).Rt _ (.id _) (.app (f.subst σ.sub) a) W ∧
        x.App c' σ a (V.res (c'.side false)) (W.res (c'.side false)) ∧
          ∀ k, (E (σ.fn k)).App _ (σ.tooth k) a (V.res (c'.tooth k)) (W.res (c'.tooth k))
  let R : ∀ c' : Stage S, Map c' c.sq → Tm S → Value c' → Value c' → Prop := fun c' ρ a v w =>
    ∃ V W : Value c'.sq, A.Rt c'.sq (c.pr.comp ρ).sq a V ∧ V.Flat ∧ V.res (Stage.mix ρ) = v ∧
      P (c.pr.comp ρ) a V W ∧ W.res (Stage.mix ρ) = w
  -- the parts agree on the first copies
  have agree : ∀ {c' : Stage S} {ρ : Map c' (c.on Unit)} {k : c.corners} {a : Tm S}
      {v w w' : Value c'}, x.App c' ((c.dot k).comp ρ) a v w →
        (E k).App c' ((c.tip false).comp ρ) a v w' → w = w' := fun {c' ρ k a v w w'} h h' => by
    rw [← Value.app_res, ← e k, Value.app_res] at h
    exact (hE' k).fn_unique h h'
  have pex : ∀ {c' : Stage S} {σ : Map c' c} {a : Tm S} {V : Value c'.sq}, A.Rt c'.sq σ.sq a V →
      ∃ W, P σ a V W := fun {c' σ a V} hV => by
    have hV' := hA.good.mono_var hV (τ := c'.side false) rfl
    rw [Stage.side_comp] at hV'
    obtain ⟨w, h, r⟩ := hx'.fn_exists hV'
    have hk := fun k => by
      have := hA.good.mono_var hV (τ := c'.tooth k) rfl
      rw [← Stage.tooth_comp] at this
      exact (hE' (σ.fn k)).fn_exists this
    choose F hF rF using hk
    obtain ⟨W, r', rfl, eW⟩ := (hB _ _ _ _ hV).comb (x := w) (E := F)
      (t := .app (f.subst σ.sub) a)
      (r.cast (by rw [← hT.fn_res_var hV rfl, Stage.side_comp]))
      (fun k => by
        refine Rt.cast ?_ (?_ : _ = B _ ((c.tooth (σ.fn k)).comp (σ.tooth k)) a
          (V.res (c'.tooth k)))
        · exact rF k
        · rw [← hT.fn_res_var hV rfl, Stage.tooth_comp])
      fun k => by
        have h₁ := hx'.fn_var h (τ := c'.dot k) rfl
        have h₂ := (hE' _).fn_var (hF k) (τ := c'.tip false) rfl
        rw [← Stage.dot_comp, Value.res_res] at h₁
        rw [← Stage.tip_comp, Value.res_res] at h₂
        exact (agree h₁ h₂).symm
    exact ⟨W, r', h, fun k => by rw [eW]; exact hF k⟩
  have pun : ∀ {c' : Stage S} {σ : Map c' c} {a : Tm S} {V W W' : Value c'.sq},
      A.Rt c'.sq σ.sq a V → P σ a V W → P σ a V W' → W = W' := fun hV h h' =>
    (hB _ _ _ _ hV).comb_ext h.1 h'.1 (hx'.fn_unique h.2.1 h'.2.1) fun k =>
      (hE' _).fn_unique (h.2.2 k) (h'.2.2 k)
  have hR : (pi A B₀ B).Rt _ (.id _) f (.fn A.ty.valShape B₀.valShape R) := by
    refine hT.fn_right (by rwa [Map.subst_id]) ?_ ?_ ?_ ?_
    · rintro c' ρ a _ _ ⟨V, W, hV, -, rfl, -⟩
      have := hA.good.mono_var hV (τ := Stage.mix ρ) rfl
      rwa [Stage.sq_mix] at this
    · intro c' ρ a v hv
      obtain ⟨V, hV, rfl, fV⟩ := hA.spread_exists (ρ := ρ) hv
      obtain ⟨W, h⟩ := pex hV
      refine ⟨_, ⟨V, W, hV, fV, rfl, h, rfl⟩, ?_⟩
      refine (((hB _ _ _ _ hV).good.res_var h.1 (ρ := Stage.mix ρ) rfl)).cast ?_
      rw [← hT.fn_res_var hV rfl, Stage.sq_mix]; rfl
    · rintro c' ρ a _ _ _ ⟨V, W, hV, fV, rfl, h, rfl⟩ ⟨V', W', hV', fV', eV, h', rfl⟩
      obtain rfl := hA.spread_unique hV hV' fV fV' eV.symm
      rw [pun hV h h']
    · rintro c' c'' ρ a _ _ ⟨V, W, hV, fV, rfl, ⟨r, h, hk⟩, rfl⟩ τ
      refine ⟨V.res τ.sq, W.res τ.sq, hA.good.mono hV τ.sq, fV.res_sq τ, ?_, ⟨?_, ?_, fun k => ?_⟩,
        ?_⟩
      · rw [Value.res_res, Value.res_res, Stage.mix_comp]
      · have := (hB _ _ _ _ hV).good.res_right r τ.sq
        rw [← (hT.2 _ _ _ _ hV).2.2] at this
        rw [← Map.assoc, Map.subst_comp]; exact this
      · have := hx'.fn_res h τ
        rw [Value.res_res, Value.res_res, ← Stage.side_comp, ← Value.res_res, ← Value.res_res]
          at this
        rw [← Map.assoc]; exact this
      · have := (hE' _).fn_res (hk (τ.fn k)) (τ.tooth k)
        rw [Value.res_res, Value.res_res, Stage.tooth_comp, ← Value.res_res, ← Value.res_res]
          at this
        exact this
      · rw [Value.res_res, Value.res_res, Stage.mix_comp]
  refine ⟨_, hR, ?_, fun k => ?_⟩
  · refine Rt.fn_ext (σ := c.side false) (f := f) ?_ hx' fun c' ρ a v w h => ?_
    · exact (hT.mono_var hR (τ := c.side false) rfl :)
    · obtain ⟨-, -, V, W, hV, fV, rfl, q, rfl⟩ := Value.app_fn.1 (Value.app_res.1 h)
      exact q.2.1
  · refine Rt.fn_ext (σ := c.tooth k) (f := f) ?_ (hE' k) fun c' ρ a v w h => ?_
    · exact (hT.mono_var hR (τ := c.tooth k) rfl :)
    · obtain ⟨-, -, V, W, hV, fV, rfl, ⟨r, q, hk⟩, rfl⟩ := Value.app_fn.1 (Value.app_res.1 h)
      -- `E k` at the extended argument
      let ρ' : Map c'.sq (c.on Bool) := ⟨ρ.map, Prod.snd⟩
      have e₁ : (c.tooth k).comp ρ' = (c.pr.comp ((c.tooth k).comp ρ)).sq := rfl
      have e₂ : ρ'.comp (Stage.mix ((c.tooth k).comp ρ)) = ρ :=
        Map.ext (World.Hom.comp_id _) rfl
      obtain ⟨W', h', r'⟩ := (hE' k).fn_exists (ρ := ρ') hV
      obtain rfl : W' = W := by
        refine (hB _ _ _ _ hV).comb_ext r' r ?_ fun i => ?_
        · have h₁ := (hE' k).fn_var h' (τ := c'.side false) rfl
          exact (agree (ρ := ⟨ρ.map, fun _ => ()⟩) q
            (by rw [show (c.tip false).comp _ = ρ'.comp (c'.side false) from
              Map.ext (World.Hom.comp_id _).symm rfl]; exact h₁)).symm
        · have h₁ := (hE' k).fn_var h' (τ := c'.tooth i) rfl
          rw [show ρ'.comp (c'.tooth i) = (c.pr.comp ((c.tooth k).comp ρ)).tooth i from
            Map.ext (World.Hom.comp_id _) rfl] at h₁
          exact (hE' k).fn_unique h₁ (hk i)
      have := (hE' k).fn_var h' (τ := Stage.mix ((c.tooth k).comp ρ)) rfl
      rwa [e₂] at this

end Pi

end Code

end ComputationalPaths.DependentPath
