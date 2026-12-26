/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.ExtLink
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseSound
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseUaValue

/-!
# The rules for univalence respect the values

Let `f` be a function from `el a` to `el b` with the inverse `g`, by the paths `h` and `h'`.

* `UaSound.fnData`: the values of `f` are a bijection between the values of the elements of `a` and
  `b`.  The value of `h` says that the value of `g (f t)` is moved to the value of `t`, and moving
  along a path is a bijection on the values of a type with a code.
* `isUa_iff`: the property that gives the value of `ua a b f g h h'` is the one of the link that was
  constructed in `UniverseUaValue.lean`.
* `UaSound.ua`, `UaSound.uaBeta`: **the path of an equivalence and its computation rule respect the
  values.**
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' c'' : Stage S}

/-! ## The property of the link -/

section Link

variable {C C' : SetsAt c} {f g h h' : Tm S} {w : Value c}

omit C C' w in
theorem uaMove_wk_subst (a b f g h h' : Tm S) (σ : Nat → Tm S) (t : Tm S) :
    (Tm.uaMove a.wk b.wk f.wk g.wk h.wk h'.wk (.var 0)).subst (cons t σ) = Tm.uaMove (a.subst σ)
      (b.subst σ) (f.subst σ) (g.subst σ) (h.subst σ) (h'.subst σ) t := by
  refine (Tm.moveEl_subst _ _ _ _ _).trans ?_
  simp only [Exp.subst, wk_subst_cons]; rfl

omit C C' w in
theorem uaBeta_wk_subst (a b f g h h' : Tm S) (σ : Nat → Tm S) (t : Tm S) :
    (Exp.uaBeta a.wk b.wk f.wk g.wk h.wk h'.wk (.var 0)).subst (cons t σ) = .uaBeta (a.subst σ)
      (b.subst σ) (f.subst σ) (g.subst σ) (h.subst σ) (h'.subst σ) t := by
  simp only [Exp.subst, wk_subst_cons]; rfl

omit C C' w in
/-- The property is stable under restriction. -/
theorem IsUa.res {a b f g h h' : Tm S} {x y w : Value c} {z : Value c.sq}
    (hg : (Code.id .univ a b x y : Code c).Good) (H : IsUa a b f g h h' x y w z) (ρ : Map c' c) :
    IsUa (a.subst ρ.sub) (b.subst ρ.sub) (f.subst ρ.sub) (g.subst ρ.sub) (h.subst ρ.sub)
      (h'.subst ρ.sub) (x.res ρ) (y.res ρ) (w.res ρ) (z.res ρ.sq) := by
  refine ⟨hg.res_right H.1 ρ, fun c'' τ t v hv => ?_⟩
  rw [Code.ofVal_res, Code.rt_res] at hv
  obtain ⟨l, B⟩ := H.2 c'' (ρ.comp τ) t v hv
  refine ⟨l, ?_⟩
  rw [uaMove_wk_subst, uaBeta_wk_subst] at B ⊢
  simp only [Map.subst_comp, elFamily_res] at B
  simp only [elFamily_res, Value.res_res]
  exact B

/-- The property of the value of `ua` says that the link sends the values of transport to those that
are given by `f`. -/
theorem isUa_iff (H : FnData C C' f g h h' fun _ ρ t v => (w.res ρ).ap t v) {z : Value c.sq} :
    IsUa C.pt.1 C'.pt.1 f g h h' (.uni C) (.uni C') w z ↔
      IsUaLink C C' f g h h' (fun _ ρ t v => (w.res ρ).ap t v) z := by
  have et := fun {c' : Stage S} (ρ : Map c' c) => uaMove_wk_subst C.pt.1 C'.pt.1 f g h h' ρ.sub
  have eb := fun {c' : Stage S} (ρ : Map c' c) => uaBeta_wk_subst C.pt.1 C'.pt.1 f g h h' ρ.sub
  refine and_congr_right fun _ => ⟨fun K c' k m v hv => ?_, fun K c' ρ t v hv => ?_⟩
  · have hv := Corners.at_iff.1 hv
    obtain ⟨l, B⟩ := K c' (Corners.dropMap C k m) (m.sub 0) v ((Code.rt_res_id _ _).1 hv)
    rw [et, eb] at B
    exact (B.unique ((el_good C').res _).nice (H.uaVals_spec _ hv)).1
  · have hv' := (Code.rt_res_id _ _).2 hv
    obtain ⟨m, em, hm⟩ := (Corners.rt_el (C := C)).1 hv
    have E := K c' ρ.fn m v hm
    obtain ⟨θ, k⟩ := ρ
    obtain rfl : θ = (World.Hom.drop _).comp m := World.Hom.ext (by
      have := (Corners.sub_dropMap (C := C) k m).symm.trans em
      funext i; exact (congrFun this (i + 1)).symm)
    obtain rfl : t = m.sub 0 := (congrFun em 0).symm
    have B := H.uaVals_spec _ hv'
    rw [et, eb]
    exact ⟨_, Eq.mp (congrArg (fun y => IsBack ((Code.el C').res _) _ _ _ _ y _) E.symm) B⟩

end Link

namespace Values

variable {E : EdgeVals S} {Γ : Ctx S} {a b f g h h' x : Tm S} {e : Asg c}

/-- A function from `el a` to `el b` with an inverse, all with right values. -/
structure UaSound (E : EdgeVals S) (Γ : Ctx S) (a b f g h h' : Tm S) : Prop where
  /-- There is a universe. -/
  uni : S.Universe
  /-- The calculus has functions. -/
  functions : S.Functions
  /-- The first point. -/
  left : TmSound E Γ a .univ
  /-- The second point. -/
  right : TmSound E Γ b .univ
  /-- The function. -/
  fn : TmSound E Γ f (.maps a b)
  /-- Its inverse. -/
  inv : TmSound E Γ g (.maps b a)
  /-- The paths from `g (f x)` to `x`. -/
  retr : TmSound E Γ h (.retract a f g)
  /-- The paths from `f (g y)` to `y`. -/
  sect : TmSound E Γ h' (.retract b g f)

theorem TmAt.uni_pt (H : TmAt E a .univ e) {C : SetsAt c} (eC : val E a e = .uni C) :
    C.pt.1 = a.subst e.tm := by
  obtain ⟨D, eD, hD⟩ := H.uni
  rwa [← Value.uni.inj (eC.symm.trans eD)] at hD

/-- The value of a function at the newest variable. -/
theorem val_app_var (hf : ∀ ρ : Map c' c, val E f (e.res ρ) = (val E f e).res ρ) (ρ : Map c' c)
    (t : Tm S) (x : Value c') (T : Code c') :
    val E (.app f.wk (.var 0)) ((e.res ρ).cons t x T) = ((val E f e).res ρ).ap t x := by
  refine (congrArg Prod.fst (sem_app E _ _ _)).trans ?_
  dsimp only
  rw [show val E f.wk _ = _ from congrArg Prod.fst (sem_wk E f (e.res ρ) t x T), ← hf,
    show val E (.var 0) _ = _ from congrArg Prod.fst (sem_var E _ 0)]
  rfl

namespace UaSound

/-- The inverse function. -/
theorem symm (H : UaSound E Γ a b f g h h') : UaSound E Γ b a g f h' h :=
  ⟨H.uni, H.functions, H.right, H.left, H.inv, H.fn, H.sect, H.retr⟩

variable (H : UaSound E Γ a b f g h h')
include H

theorem dom : TySound E Γ (.el a) := .el H.uni H.left

theorem cod : TySound E (.el a :: Γ) (.el b.wk) := .el H.uni (H.right.wk H.dom)

/-- The function at the newest variable. -/
theorem fn_var : TmSound E (.el a :: Γ) (.app f.wk (.var 0)) (.el b.wk) :=
  .app_var H.functions H.dom H.cod H.fn

theorem comp_var : TmSound E (.el a :: Γ) (.app g.wk (.app f.wk (.var 0))) (.el a.wk) := by
  have := TmSound.app H.functions (H.symm.dom.wk H.dom) (H.symm.cod.wkUnder H.symm.dom H.dom)
    (H.inv.wk H.dom) H.fn_var
  have ew : a.wk.ren (liftRen Nat.succ) = a.wk.wk := by
    rw [Exp.wk, Exp.wk, Exp.ren_ren, Exp.ren_ren]; rfl
  rw [Exp.wkUnder, Exp.ren, ew, Exp.subst, Exp.wk_inst] at this
  exact this

/-- The path from `g (f x)` to `x`, for the newest variable `x`. -/
theorem retr_var : TmSound E (.el a :: Γ) (.app h.wk (.var 0))
    (.id (.el a.wk) (.app g.wk (.app f.wk (.var 0))) (.var 0)) :=
  .app_var H.functions H.dom (.id H.comp_var (.var_zero H.dom)) H.retr

variable (F : Fits E Γ e)
include F

theorem data : EquivTerms c.world (a.subst e.tm) (b.subst e.tm) (f.subst e.tm) (g.subst e.tm)
    (h.subst e.tm) (h'.subst e.tm) where
  uni := H.uni
  functions := H.functions
  left := H.left.1.subStable _ _ c.world.ok F.subOk
  right := H.right.1.subStable _ _ c.world.ok F.subOk
  fn := Ty.maps_subst a b e.tm ▸ H.fn.1.subStable _ _ c.world.ok F.subOk
  inv := Ty.maps_subst b a e.tm ▸ H.inv.1.subStable _ _ c.world.ok F.subOk
  retr := Ty.retract_subst a f g e.tm ▸ H.retr.1.subStable _ _ c.world.ok F.subOk
  sect := Ty.retract_subst b g f e.tm ▸ H.sect.1.subStable _ _ c.world.ok F.subOk

variable {C C' : SetsAt c} (eC : val E a e = .uni C) (eC' : val E b e = .uni C')
include eC

omit F H in
theorem code_dom : code E (.el a) e = .el C := by rw [code_el, eC, Code.ofVal_uni]

/-- The assignment with a right value of an element of `a`. -/
theorem fits_var {ρ : Map c' c} {t : Tm S} {v : Value c'}
    (hv : ((Code.el C).res ρ).Rt c' (.id c') t v) :
    Fits E (.el a :: Γ) ((e.res ρ).cons t v ((Code.el C).res ρ)) := by
  have := F.arg H.dom.2 (ρ := ρ) (t := t) (x := v)
  rw [code_dom eC] at this
  exact this ((Code.rt_res_id _ _).1 hv)

include eC'

/-- The values of the function are right. -/
theorem fn_right (ρ : Map c' c) {t : Tm S} {v : Value c'}
    (hv : ((Code.el C).res ρ).Rt c' (.id c') t v) :
    ((Code.el C').res ρ).Rt c' (.id c') (.app ((f.subst e.tm).subst ρ.sub) t)
      (((val E f e).res ρ).ap t v) := by
  have K := (H.fn_var.2 (H.fits_var F eC hv)).right
  rw [val_app_var fun ρ => (H.fn.2 F).val_res ρ, code_el,
    show val E b.wk _ = _ from congrArg Prod.fst (sem_wk E b (e.res ρ) _ _ _),
    show Prod.fst (sem E b (e.res ρ)) = _ from (H.right.2 F).val_res ρ, eC', Code.ofVal_res,
    Code.ofVal_uni] at K
  have es : (Exp.app f.wk (.var 0)).subst ((e.res ρ).cons t v ((Code.el C).res ρ)).tm =
      .app ((f.subst e.tm).subst ρ.sub) t := by
    rw [Asg.cons_subst]
    simp only [Exp.subst, wk_subst_lift, wk_subst_cons]; rfl
  rwa [es] at K

omit eC' in
/-- The values of the function commute with restriction. -/
theorem fn_res (ρ : Map c' c) {t : Tm S} {v : Value c'}
    (hv : ((Code.el C).res ρ).Rt c' (.id c') t v) (τ : Map c'' c') :
    ((val E f e).res (ρ.comp τ)).ap (t.subst τ.sub) (v.res τ) =
      (((val E f e).res ρ).ap t v).res τ := by
  have K := (H.fn_var.2 (H.fits_var F eC hv)).val_res τ
  rw [val_app_var fun ρ => (H.fn.2 F).val_res ρ, Asg.res_cons, Asg.res_res,
    val_app_var fun ρ => (H.fn.2 F).val_res ρ] at K
  exact K

omit eC' in
/-- The value of `g (f t)` is moved to the value of `t` along `h t`. -/
theorem retr_mv (ρ : Map c' c) {t : Tm S} {v : Value c'}
    (hv : ((Code.el C).res ρ).Rt c' (.id c') t v) :
    ((Code.el C).res ρ).Mv (.app ((g.subst e.tm).subst ρ.sub) (.app ((f.subst e.tm).subst ρ.sub) t))
      t (.app ((h.subst e.tm).subst ρ.sub) t)
      (((val E g e).res ρ).ap (.app ((f.subst e.tm).subst ρ.sub) t) (((val E f e).res ρ).ap t v))
      v := by
  have K := (H.retr_var.2 (H.fits_var F eC hv)).right
  have es : ∀ k : Tm S, k.wk.subst ((e.res ρ).cons t v ((Code.el C).res ρ)).tm =
      (k.subst e.tm).subst ρ.sub := fun k => by
    rw [Asg.cons_subst, wk_subst_lift, wk_subst_cons]
  have ew : ∀ k : Tm S, sem E k.wk ((e.res ρ).cons t v ((Code.el C).res ρ)) = sem E k (e.res ρ) :=
    fun k => sem_wk E k _ _ _ _
  have ec : code E (.el a.wk) ((e.res ρ).cons t v ((Code.el C).res ρ)) = (Code.el C).res ρ := by
    rw [code_el, show val E a.wk _ = _ from congrArg Prod.fst (ew a),
      show Prod.fst (sem E a (e.res ρ)) = _ from (H.left.2 F).val_res ρ, eC, Code.ofVal_res,
      Code.ofVal_uni]
  have ev : val E (.app g.wk (.app f.wk (.var 0))) ((e.res ρ).cons t v ((Code.el C).res ρ)) =
      ((val E g e).res ρ).ap (.app ((f.subst e.tm).subst ρ.sub) t)
        (((val E f e).res ρ).ap t v) := by
    refine (congrArg Prod.fst (sem_app E _ _ _)).trans ?_
    dsimp only
    rw [show val E g.wk _ = _ from congrArg Prod.fst (ew g),
      show Prod.fst (sem E g (e.res ρ)) = _ from (H.inv.2 F).val_res ρ,
      val_app_var fun ρ => (H.fn.2 F).val_res ρ, Exp.subst, es]
    rfl
  rw [code_id, ec, ev, show val E (.var 0) _ = _ from congrArg Prod.fst (sem_var E _ 0)] at K
  obtain ⟨-, z, -, r, e₁, m⟩ := Code.right_id.1 K
  rw [((el_rigid C).res ρ).link_ends ((el_good C).res ρ) r, e₁] at m
  simp only [Exp.subst, es] at m
  exact m

theorem fnData : FnData C C' (f.subst e.tm) (g.subst e.tm) (h.subst e.tm) (h'.subst e.tm)
    fun _ ρ t v => ((val E f e).res ρ).ap t v := by
  have ea := (H.left.2 F).uni_pt eC
  have eb := (H.right.2 F).uni_pt eC'
  have inj : ∀ {f g h h' a b : Tm S} (H : UaSound E Γ a b f g h h') {C C' : SetsAt c}
      (_ : val E a e = .uni C) (_ : val E b e = .uni C') {c' : Stage S} (ρ : Map c' c) {t : Tm S}
      {v w : Value c'}, ((Code.el C).res ρ).Rt c' (.id c') t v →
        ((Code.el C).res ρ).Rt c' (.id c') t w →
          ((val E f e).res ρ).ap t v = ((val E f e).res ρ).ap t w → v = w :=
    fun {_ _ _ _ _ _} H {C _} eC eC' {_} ρ {_ _ _} hv hw E => by
      have m₁ := H.retr_mv F eC ρ hv
      rw [E] at m₁
      exact ((el_good C).res ρ).mv_unique m₁ (H.retr_mv F eC ρ hw)
  have D := H.data F
  rw [← ea, ← eb] at D
  refine ⟨D, fun {_} ρ {_ _} hv => H.fn_right F eC eC' ρ hv,
    fun {_} ρ {_ _} hv {_} τ => H.fn_res F eC ρ hv τ,
    fun {_} ρ {_ _ _} hv hw e => inj H eC eC' ρ hv hw e, fun {c'} ρ {t y} ht hy => ?_⟩
  have hx := H.symm.fn_right F eC' eC ρ hy
  have hq := (D.sub ρ.map).retr_app ht
  have hv := ((el_good C).res ρ).move_right hq hx
  refine ⟨_, hv, ?_⟩
  have m := H.retr_mv F eC ρ hv
  exact inj H.symm eC' eC ρ (H.fn_right F eC eC' ρ hv) hy
    (((el_rigid C).res ρ).mv_inj ((el_good C).res ρ) m (((el_good C).res ρ).move_spec hq hx))

omit eC eC' in
/-- The value of the path of `f`. -/
theorem exists_isUa : ∃ z, val E (.ua a b f g h h') e = .path z ∧
    IsUa (a.subst e.tm) (b.subst e.tm) (f.subst e.tm) (g.subst e.tm) (h.subst e.tm)
      (h'.subst e.tm) (val E a e) (val E b e) (val E f e) z ∧
    ∀ z', IsUa (a.subst e.tm) (b.subst e.tm) (f.subst e.tm) (g.subst e.tm) (h.subst e.tm)
      (h'.subst e.tm) (val E a e) (val E b e) (val E f e) z' → z' = z := by
  obtain ⟨C, eC, ea⟩ := (H.left.2 F).uni
  obtain ⟨C', eC', eb⟩ := (H.right.2 F).uni
  have D := H.fnData F eC eC'
  obtain ⟨z, hz⟩ := D.exists
  have hz := (isUa_iff D).2 hz
  have u : ∀ z', IsUa C.pt.1 C'.pt.1 (f.subst e.tm) (g.subst e.tm) (h.subst e.tm)
      (h'.subst e.tm) (.uni C) (.uni C') (val E f e) z' → z' = z := fun z' hz' =>
    D.unique ((isUa_iff D).1 hz') ((isUa_iff D).1 hz)
  rw [ea, eb, ← eC, ← eC'] at hz u
  refine ⟨z, (congrArg Prod.fst (sem_ua E e a b f g h h')).trans ?_, hz, u⟩
  refine Value.the_eq ⟨z, rfl, hz⟩ ?_
  rintro _ ⟨z', rfl, hz'⟩
  rw [u z' hz']

omit eC eC' F in
/-- **The path of an equivalence respects the values.** -/
theorem ua : TmSound E Γ (.ua a b f g h h') (.id .univ a b) := by
  have hT := TySound.id H.left H.right
  refine ⟨.ua H.uni H.functions H.left.1 H.right.1 H.fn.1 H.inv.1 H.retr.1 H.sect.1,
    .mk hT.2 fun c e F => ?_⟩
  have ec : code E (.id .univ a b) e =
      .id .univ (a.subst e.tm) (b.subst e.tm) (val E a e) (val E b e) := by
    rw [code_id, code_univ]
  obtain ⟨z, ez, hz, -⟩ := H.exists_isUa F
  refine ⟨?_, ?_, fun c' ρ => ?_⟩
  · rw [ec, ez]; exact hz.1
  · rw [ec, code, sem_ua]
  · obtain ⟨z', ez', -, u⟩ := H.exists_isUa (F.at_res ρ)
    have K := hz.res (ec ▸ (hT.2 F).good) ρ
    rw [← (H.left.2 F).val_res, ← (H.right.2 F).val_res, ← (H.fn.2 F).val_res] at K
    simp only [← tm_res] at K
    rw [ez', ez, ← u _ K]; rfl

omit eC eC' F H in
/-- The family of the transport of elements. -/
theorem semFamily_el (ha : code E a e = .univ) :
    semFamily E (Exp.el (.var 0)).wk a e = elFamily (a.subst e.tm) (val E a e) := by
  rw [semFamily, ha]
  refine congrArg (Family.mk _ _ _ _ _) ?_
  funext c' ρ y q vy vq
  exact (code_el _ _ _).trans (congrArg (fun p => Code.ofVal p.1) (sem_var E _ _))

omit eC eC' F in
/-- **The computation rule of the path of an equivalence respects the values.** -/
theorem uaBeta (hx : TmSound E Γ x (.el a)) : TmSound E Γ (.uaBeta a b f g h h' x)
    (.id (.el b) (Tm.uaMove a b f g h h' x) (.app f x)) := by
  have hU := TySound.univ (E := E) H.uni hx.ctx
  have hm : TmSound E Γ (Tm.uaMove a b f g h h' x) (.el b) :=
    TmSound.transport (.el H.uni (.var_zero hU)) H.left H.right H.ua hx
  have hp : TmSound E Γ (.app f x) (.el b) := by
    have := TmSound.app H.functions H.dom H.cod H.fn hx
    rwa [Exp.subst, Exp.wk_inst] at this
  have hT := TySound.id hm hp
  refine ⟨.uaBeta H.uni H.functions H.left.1 H.right.1 H.fn.1 H.inv.1 H.retr.1 H.sect.1 hx.1,
    .mk hT.2 fun c e F => ?_⟩
  have D := H.data F
  have rx := (hx.2 F).right
  rw [code_el] at rx
  have ry := (hp.2 F).right
  have ep : ∀ {c : Stage S} (e : Asg c),
      val E (.app f x) e = (val E f e).ap (x.subst e.tm) (val E x e) :=
    fun e => congrArg Prod.fst (sem_app E e f x)
  rw [code_el, ep] at ry
  obtain ⟨z, ez, hz, -⟩ := H.exists_isUa F
  obtain ⟨l, B⟩ := hz.2 c (.id c) _ _ rx
  rw [uaMove_wk_subst, uaBeta_wk_subst] at B
  simp only [Map.subst_id, Value.res_id, elFamily_res, Stage.sq_id] at B
  obtain ⟨C', eC', eb⟩ := (H.right.2 F).uni
  have eO : Code.ofVal (val E b e) = .el C' := by rw [eC', Code.ofVal_uni]
  have hg : (Code.ofVal (val E b e)).Good := by rw [eO]; exact el_good C'
  have hR : (Code.ofVal (val E b e)).Rigid := by rw [eO]; exact el_rigid C'
  have hβ : c.world.Has (.uaBeta (a.subst e.tm) (b.subst e.tm) (f.subst e.tm) (g.subst e.tm)
      (h.subst e.tm) (h'.subst e.tm) (x.subst e.tm)) (.id (Code.ofVal (val E b e)).ty
        (Tm.uaMove (a.subst e.tm) (b.subst e.tm) (f.subst e.tm) (g.subst e.tm) (h.subst e.tm)
          (h'.subst e.tm) (x.subst e.tm)) (.app (f.subst e.tm) (x.subst e.tm))) := by
    rw [eO, show (Code.el C').ty = .el (b.subst e.tm) from congrArg Exp.el eb]
    exact D.beta (hx.2 F).has
  have es : semUa E a b f g h h' x e = (_, l) :=
    Value.theLink_eq B fun y m K => K.unique hg.nice B
  have ej : val E (Tm.uaMove a b f g h h' x) e = (semUa E a b f g h h' x e).1 := by
    rw [es]
    refine (congrArg Prod.fst (sem_J E e _ _ _ _ _)).trans ?_
    dsimp only
    rw [semFamily_el ((H.left.2 F).code_eq.trans (code_univ E e)), ez]; rfl
  have et : (Tm.uaMove a b f g h h' x).subst e.tm = Tm.uaMove (a.subst e.tm) (b.subst e.tm)
      (f.subst e.tm) (g.subst e.tm) (h.subst e.tm) (h'.subst e.tm) (x.subst e.tm) :=
    Tm.moveEl_subst _ _ _ _ _
  have ec : code E (.id (.el b) (Tm.uaMove a b f g h h' x) (.app f x)) e =
      code E (.uaBeta a b f g h h' x) e := by
    rw [code_id, code_el, ej, ep, et, code, sem_uaBeta]; rfl
  have ev : ∀ {c : Stage S} (e : Asg c), val E (.uaBeta a b f g h h' x) e =
      .path ((val E (.app f x) e).res c.pr) := fun e => by rw [ep, val, sem_uaBeta]
  refine ⟨?_, ec.symm, fun c' ρ => ?_⟩
  · rw [ec, ev, ep, code, sem_uaBeta]
    refine hg.const_path hβ ry ?_
    rw [es]
    exact hR.back_mv hg hβ ry B
  · rw [ev, ev, (hp.2 F).val_res, Value.res_path, Value.res_res, Value.res_res, Stage.pr_comp]


end UaSound

end Values

end ComputationalPaths.DependentPath
