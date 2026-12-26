/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseCorners
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseMoves

/-!
# The groupoid of meanings of a type in the universe

A type `a : univ` in the world `Δ` can mean any system of sets over the elements of `el a`.  These
meanings form a groupoid, they restrict strictly along maps of worlds, and along a path they lift by
moving elements to the end of the path.

* `meanings`: this groupoid, with restriction and lifts, as a `Fibres` of `univ`.
* `meanArr`: the arrow from the end of the lift of a system to the system.  Moving along
  `m⁻¹ ⬝ m` and back is not the identity, but two bridges lead to it.
* `meanArr_res`: this arrow commutes with maps of worlds.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World World.Hom CategoryTheory SetSystem
open DependentPath (cons inst inst₂)

universe u v

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
  {Γ Δ Δ' Δ'' : World S R} {A : Ty S} {a a' b m p t t' u w x : Tm S}

theorem World.Hom.elemsMap_id (ha : Δ.Has a .univ) (e : a = a.subst (World.Hom.id Δ).sub) :
    elemsMap ha (.id Δ) ha e = .id _ :=
  Hom.ext (by
    rw [elemsMap_sub]; funext i; rcases i with _ | i <;> rfl)

theorem World.Hom.elemsMap_comp (ha : Δ.Has a .univ) (θ : World.Hom Δ' Δ) (ha' : Δ'.Has a' .univ)
    (e : a' = a.subst θ.sub) (ρ : World.Hom Δ'' Δ') {a'' : Tm S} (ha'' : Δ''.Has a'' .univ)
    (e' : a'' = a'.subst ρ.sub) (e'' : a'' = a.subst (θ.comp ρ).sub) :
    (elemsMap ha θ ha' e).comp (elemsMap ha' ρ ha'' e') = elemsMap ha (θ.comp ρ) ha'' e'' := by
  refine (elemsMap_into ha θ ha' e _ _).trans ?_
  exact into_congr ha (World.Hom.assoc _ _ _).symm rfl

/-! ## Naturality of the two bridges -/

section Natural

variable {Γ' : World S R} (ha : Δ.Has w .univ) (θ : World.Hom Γ Δ)
  (hm : Γ.Has m (.id .univ x (w.subst θ.sub))) (ht : Γ.Has t (.el (w.subst θ.sub)))
  (σ : World.Hom Δ' Δ) (ha' : Δ'.Has a' .univ) (ea : a' = w.subst σ.sub)
  (κ : World.Hom Γ' Γ) (θ' : World.Hom Γ' Δ') (eθ : θ.comp κ = σ.comp θ')

include ea eθ in
theorem sub_square : a'.subst θ'.sub = (w.subst θ.sub).subst κ.sub := by
  subst ea; rw [← subst_comp, ← subst_comp, eθ]

theorem over_back {A' : Ty S} {c c' : Tm S} (h : Γ.Has c A) (h' : Γ'.Has c' A')
    (eA : A' = A.subst κ.sub) (ec : c' = c.subst κ.sub) :
    (θ.comp (back h)).comp (World.Hom.over h κ h' eA ec) = (θ.comp κ).comp (back h') := by
  rw [World.Hom.assoc, World.Hom.assoc]; rfl

include eθ in
theorem into_square {t' : Tm S} {f : World.Hom Γ' (Δ.elems ha)} {g : World.Hom Γ' (Δ'.elems ha')}
    (et : t.subst κ.sub = t') (e₁ : f.sub = fun i => (cons t θ.sub i).subst κ.sub)
    (e₂ : g.sub = cons t' θ'.sub) : f = (elemsMap ha σ ha' ea).comp g := by
  refine Hom.ext (funext fun i => ?_)
  change _ = ((elemsMap ha σ ha' ea).sub i).subst g.sub
  rw [elemsMap_sub, e₁, e₂]
  rcases i with _ | i
  · exact et
  · refine (congrFun (congrArg Hom.sub eθ) i).trans ?_
    change (σ.sub i).subst _ = (σ.sub i).wk.subst _
    rw [Exp.wk, Exp.ren_eq_subst, Exp.subst_subst]; rfl

include eθ in
/-- The bridge from moving along `m⁻¹ ⬝ m` to moving along `refl` commutes with maps of worlds. -/
theorem Bridge.loop_over {m' x' t' : Tm S} (hm' : Γ'.Has m' (.id .univ x' (a'.subst θ'.sub)))
    (ht' : Γ'.Has t' (.el (a'.subst θ'.sub))) (em : m' = m.subst κ.sub) (ex : x' = x.subst κ.sub)
    (et : t' = t.subst κ.sub) :
    (Bridge.loop ha θ hm ht).Over (Bridge.loop ha' θ' hm' ht') (elemsMap ha σ ha' ea) κ := by
  subst em ex et
  have ew := sub_square θ σ ea κ θ' eθ
  have ety : (Exp.id .univ (a'.subst θ'.sub) (a'.subst θ'.sub) : Ty S) =
      (Exp.id .univ (w.subst θ.sub) (w.subst θ.sub)).subst κ.sub := by rw [ew]; rfl
  have ept : Tm.univLoop (x.subst κ.sub) (a'.subst θ'.sub) (m.subst κ.sub) =
      (Tm.univLoop x (w.subst θ.sub) m).subst κ.sub := by
    rw [ew]; simp only [Tm.univLoop, Tm.trans_subst, Tm.symm_subst, Exp.subst]
  refine ⟨ety, ept, ept, congrArg Exp.refl ew, congrArg Exp.refl ept, ?_, ?_⟩
  · change Tm.linv _ _ _ _ = (Tm.linv _ _ _ _).subst κ.sub
    rw [ew, Tm.linv_subst]; rfl
  · refine into_square ha (θ.comp (back _)) σ ha' ea _ (θ'.comp (back _)) ?_ ?_ rfl rfl
    · refine (over_back θ κ _ _ ety ept).trans ?_
      rw [eθ, World.Hom.assoc]; rfl
    · refine (congrArg (Exp.subst _) (World.Hom.over_sub _ κ _ ety ept)).trans ?_
      rw [ew]
      simp only [Tm.moveEl_subst, wk_subst_lift]; rfl

include eθ in
/-- The bridge from moving along `refl` to not moving commutes with maps of worlds. -/
theorem Bridge.unit_over {t' : Tm S} (ht' : Γ'.Has t' (.el (a'.subst θ'.sub)))
    (et : t' = t.subst κ.sub) :
    (Bridge.unit ha θ ht).Over (Bridge.unit ha' θ' ht') (elemsMap ha σ ha' ea) κ := by
  subst et
  have ew := sub_square θ σ ea κ θ' eθ
  have ety : (Exp.el (a'.subst θ'.sub) : Ty S) = (Exp.el (w.subst θ.sub)).subst κ.sub := by
    rw [ew]; rfl
  have ept : Tm.moveEl (a'.subst θ'.sub) (a'.subst θ'.sub) (.refl (a'.subst θ'.sub))
      (t.subst κ.sub) = (Tm.moveEl (w.subst θ.sub) (w.subst θ.sub) (.refl (w.subst θ.sub)) t).subst
        κ.sub := by
    rw [ew, Tm.moveEl_subst]; rfl
  refine ⟨ety, ept, ept, rfl, congrArg Exp.refl ept, ?_, ?_⟩
  · change Exp.jBeta _ _ _ = (Exp.jBeta _ _ _).subst κ.sub
    rw [ew]; rfl
  · refine into_square ha (θ.comp (back _)) σ ha' ea _ (θ'.comp (back _)) ?_ ?_ rfl rfl
    · refine (over_back θ κ _ _ ety ept).trans ?_
      rw [eθ, World.Hom.assoc]; rfl
    · exact (congrArg (Exp.subst (.var 1)) (World.Hom.over_sub _ κ _ ety ept)).trans rfl

end Natural

/-! ## Lifts of meanings -/

section Lift

variable (h : Δ.Has a A) (hp : Δ.Has p (.id A a b)) (x : PointOf (Δ.path h) .univ)
  (y : PointOf Δ .univ) (e : y.1 = x.1.subst (World.Hom.at h hp).sub)

/-- The map that moves an element to the end of the path. -/
def toPoint : World.Hom ((Δ.path h).elems x.2) (Δ.elems y.2) :=
  into y.2 ((back h).comp (drop _))
    (t := Tm.moveEl (x.1.subst (drop (el_ty x.2.hasUniverse x.2)).sub)
    ((x.1.subst (World.Hom.at h hp).sub).subst ((back h).comp (drop _)).sub)
    ((endWay x.1 a b p).subst (drop (el_ty x.2.hasUniverse x.2)).sub) (.var 0)) (by
      rw [e]
      exact World.Has.moveEl (endWay_sub h hp x.2 (drop _)) (by
        rw [subst_drop]; exact more_var (el_ty x.2.hasUniverse x.2)))

include hp e in
/-- The path along which an element is moved at the end. -/
theorem wayAround_ok : (Δ.elems y.2).Has
    (((openWay x.1 a).subst (inst₂ b p)).subst (drop (el_ty y.2.hasUniverse y.2)).sub)
    (.id .univ ((x.1.subst (inst₂ a (.refl a))).subst (drop (el_ty y.2.hasUniverse y.2)).sub)
      (y.1.subst (drop (el_ty y.2.hasUniverse y.2)).sub)) := by
  have := World.Has.sub (openWayAt_ok h hp x.2) (drop (el_ty y.2.hasUniverse y.2))
  rwa [Exp.subst, show x.1.subst (inst₂ b p) = y.1 from e.symm] at this

theorem lastVar_ok : (Δ.elems y.2).Has (.var 0)
    (.el (y.1.subst (drop (el_ty y.2.hasUniverse y.2)).sub)) := by
  rw [subst_drop]; exact more_var (el_ty y.2.hasUniverse y.2)

theorem into_drop : into y.2 (drop _) (lastVar_ok y) = .id _ :=
  Hom.ext (funext fun i => by rcases i with _ | i <;> rfl)

theorem toPoint_elemsMap : (toPoint h hp x y e).comp (elemsMap x.2 (.at h hp) y.2 e) =
    into y.2 (drop _) (World.Has.moveEl (World.Has.univLoop _ (wayAround_ok h hp x y e))
      (lastVar_ok y)) := by
  obtain ⟨y, hy⟩ := y
  dsimp only at e
  subst e
  have := toEnd_atEnd_into h hp x.2 (drop (el_ty hy.hasUniverse hy)) (lastVar_ok ⟨_, hy⟩)
  exact (World.Hom.comp_id _).symm.trans ((congrArg _ (into_drop ⟨_, hy⟩).symm).trans this)

/-- From moving to the end and back to moving along `refl`. -/
def backBridge₁ : Bridge ((toPoint h hp x y e).comp (elemsMap x.2 (.at h hp) y.2 e))
    (into y.2 (drop _) (World.Has.moveEl (World.Has.refl₁ (World.Has.sub y.2 _)) (lastVar_ok y))) :=
  (Bridge.loop y.2 (drop _) (wayAround_ok h hp x y e) (lastVar_ok y)).cast
    (toPoint_elemsMap h hp x y e).symm rfl

/-- From moving along `refl` to not moving. -/
def backBridge₂ : Bridge (into y.2 (drop _)
    (World.Has.moveEl (World.Has.refl₁ (World.Has.sub y.2 _)) (lastVar_ok y))) (.id _) :=
  (Bridge.unit y.2 (drop _) (lastVar_ok y)).cast rfl (into_drop y)

/-- **The arrow from the end of the lift of a system to the system.** -/
noncomputable def meanArr (E : SetSystem.{u, v} (Δ.elems y.2)) :
    (pull (elemsMap x.2 (.at h hp) y.2 e)).obj ((pull (toPoint h hp x y e)).obj E) ⟶ E :=
  eqToHom (congrArg (fun P : _ ⥤ SetSystem.{u, v} _ => P.obj E) (pull_comp _ _)) ≫
    slide (backBridge₁ h hp x y e) E ≫ slide (backBridge₂ y) E ≫
      eqToHom (congrArg (fun P : _ ⥤ SetSystem.{u, v} _ => P.obj E) pull_id)

theorem meanArr_fn (E : SetSystem.{u, v} (Δ.elems y.2)) {ρ : World.Hom Γ (Δ.elems y.2)}
    (z : E.el ((toPoint h hp x y e).comp ((elemsMap x.2 (.at h hp) y.2 e).comp ρ)))
    (z' : E.el (((toPoint h hp x y e).comp (elemsMap x.2 (.at h hp) y.2 e)).comp ρ))
    (hz : HEq z z') :
    HEq ((meanArr h hp x y e E).fn (ρ := ρ) z)
      ((slide (backBridge₂ y) E).fn ((slide (backBridge₁ h hp x y e) E).fn (ρ := ρ) z')) := by
  change HEq ((eqToHom (congrArg (fun P : _ ⥤ SetSystem.{u, v} _ => P.obj E) pull_id)).fn
    ((slide (backBridge₂ y) E).fn ((slide (backBridge₁ h hp x y e) E).fn
      ((eqToHom (congrArg (fun P : _ ⥤ SetSystem.{u, v} _ => P.obj E) (pull_comp _ _))).fn z)))) _
  refine (eqToHom_fn_heq _ _).trans (heq_of_eq ?_)
  refine congrArg
    (fun w => (slide (backBridge₂ y) E).fn ((slide (backBridge₁ h hp x y e) E).fn w)) ?_
  exact eq_of_heq ((eqToHom_fn_heq _ _).trans hz)

variable (θ : World.Hom Δ' Δ) (x' : PointOf (Δ'.path (h.sub θ)) .univ) (y' : PointOf Δ' .univ)
  (ex : x'.1 = x.1.subst (World.Hom.over h θ (h.sub θ) rfl rfl).sub) (ey : y'.1 = y.1.subst θ.sub)
  (e' : y'.1 = x'.1.subst (World.Hom.at (h.sub θ) (hp.sub' θ)).sub)

include ex in
theorem toPoint_res : (toPoint h hp x y e).comp
    (elemsMap x.2 (.over h θ (h.sub θ) rfl rfl) x'.2 ex) =
      (elemsMap y.2 θ y'.2 ey).comp (toPoint (h.sub θ) (hp.sub' θ) x' y' e') := by
  have eo := World.Hom.over_sub h θ (h.sub θ) rfl rfl
  let κ := elemsMap x.2 (.over h θ (h.sub θ) rfl rfl) x'.2 ex
  have eθ : ((back h).comp (drop (el_ty x.2.hasUniverse x.2))).comp κ =
      θ.comp ((back (h.sub θ)).comp (drop (el_ty x'.2.hasUniverse x'.2))) := by
    rw [World.Hom.assoc, show (drop _).comp κ = (World.Hom.over h θ (h.sub θ) rfl rfl).comp (drop _)
      from rfl, ← World.Hom.assoc, ← World.Hom.assoc]; rfl
  have ed : ∀ t : Tm S, (t.subst (drop (el_ty x.2.hasUniverse x.2)).sub).subst κ.sub =
      (t.subst (lift (lift θ.sub))).subst (drop (el_ty x'.2.hasUniverse x'.2)).sub := fun t => by
    rw [← eo, ← subst_comp, ← subst_comp]; rfl
  refine into_square y.2 _ θ y'.2 ey κ _ eθ ?_ rfl rfl
  rw [Tm.moveEl_subst, ed, ed, endWay_subst, ← eo, ← ex, ← e, ← e', ← subst_comp, eθ, subst_comp,
    ← ey]
  rfl

include ex in
theorem backBridge₁_over :
    (backBridge₁ h hp x y e).Over (backBridge₁ (h.sub θ) (hp.sub' θ) x' y' e')
    (elemsMap y.2 θ y'.2 ey) (elemsMap y.2 θ y'.2 ey) := by
  have eo := World.Hom.over_sub h θ (h.sub θ) rfl rfl
  have ed : ∀ t : Tm S, (t.subst (drop (el_ty y.2.hasUniverse y.2)).sub).subst
      (elemsMap y.2 θ y'.2 ey).sub = (t.subst θ.sub).subst (drop (el_ty y'.2.hasUniverse
        y'.2)).sub := fun t => by rw [← subst_comp, ← subst_comp]; rfl
  refine (Bridge.loop_over y.2 _ (wayAround_ok h hp x y e) (lastVar_ok y) θ y'.2 ey _ _ rfl
    (wayAround_ok (h.sub θ) (hp.sub' θ) x' y' e') (lastVar_ok y') ?_ ?_ rfl).cast _ _ _ _
  · refine Eq.trans ?_ (ed _).symm
    refine congrArg (fun t : Tm S => t.subst (drop (el_ty y'.2.hasUniverse y'.2)).sub)
      (Eq.symm ?_)
    refine (Tm.subst_inst₂ _ _ _ _).trans ?_
    rw [openWay_subst, ← eo, ← ex]
  · refine Eq.trans ?_ (ed _).symm
    refine congrArg (fun t : Tm S => t.subst (drop (el_ty y'.2.hasUniverse y'.2)).sub)
      (Eq.symm ?_)
    refine (Tm.subst_inst₂ _ _ _ _).trans ?_
    rw [← eo, ← ex]; rfl

omit h hp x e x' ex e' in
theorem backBridge₂_over : (backBridge₂ y).Over (backBridge₂ y') (elemsMap y.2 θ y'.2 ey)
    (elemsMap y.2 θ y'.2 ey) :=
  (Bridge.unit_over y.2 _ (lastVar_ok y) θ y'.2 ey _ _ rfl (lastVar_ok y') rfl).cast _ _ _ _

include ex in
theorem meanArr_res (E : SetSystem.{u, v} (Δ.elems y.2)) :
    HEq ((pull (elemsMap y.2 θ y'.2 ey)).map (meanArr h hp x y e E))
      (meanArr (h.sub θ) (hp.sub' θ) x' y' e' ((pull (elemsMap y.2 θ y'.2 ey)).obj E)) := by
  refine arrow_heq ?_ rfl fun {Γ ρ} z z' hz => ?_
  · refine (congrArg _ (pull_obj_obj _ _ E)).trans ((pull_obj_obj _ _ E).trans ?_)
    refine Eq.trans ?_ (congrArg _ (pull_obj_obj _ _ E)).symm
    refine Eq.trans ?_ (pull_obj_obj _ _ E).symm
    rw [(backBridge₁_over h hp x y e θ x' y' ex ey e').comm₀, ← World.Hom.assoc]
  · have e₁ := backBridge₁_over h hp x y e θ x' y' ex ey e'
    have e₂ := backBridge₂_over y θ y' ey
    let κ := elemsMap y.2 θ y'.2 ey
    let w : E.el (((toPoint h hp x y e).comp (elemsMap x.2 (.at h hp) y.2 e)).comp (κ.comp ρ)) :=
      cast (congrArg E.el (World.Hom.assoc _ _ _).symm) z
    let w' : E.el (κ.comp (((toPoint (h.sub θ) (hp.sub' θ) x' y' e').comp
      (elemsMap x'.2 (.at (h.sub θ) (hp.sub' θ)) y'.2 e')).comp ρ)) :=
      cast (congrArg (fun f => E.el (κ.comp f)) (World.Hom.assoc _ _ _).symm) z'
    refine (meanArr_fn h hp x y e E z w (cast_heq _ _).symm).trans ?_
    refine HEq.trans ?_ (meanArr_fn (h.sub θ) (hp.sub' θ) x' y' e' ((pull κ).obj E) z' w'
      (cast_heq _ _).symm).symm
    refine slide_over E e₂ (slide_over E e₁ ?_)
    exact (cast_heq _ _).trans (hz.trans (cast_heq _ _).symm)

end Lift

/-- **The groupoid of meanings of a type in the universe.** -/
noncomputable def meanings (S : Families.{u} G) (R : Relations G) :
    Fibres.{u, max u (v + 1), max u v} S R (.univ : Ty S) where
  closed _ := rfl
  Fib a := SetSystem.{u, v} (World.elems _ a.2)
  iso _ := inferInstance
  res θ a b e := pull (elemsMap a.2 θ b.2 e)
  res_id a e := by rw [elemsMap_id, pull_id]
  res_res θ ρ a b c e e' e'' := by rw [pull_comp, elemsMap_comp a.2 θ b.2 e ρ c.2 e' e'']
  equiv h hp x y e := by
    obtain ⟨y, hy⟩ := y
    dsimp only at e
    subst e
    exact elemsAt_isEquivalence h hp x.2
  lift h hp x y e E := (pull (toPoint h hp x y e)).obj E
  arr h hp x y e E := meanArr h hp x y e E
  lift_res h hp x y e θ x' y' ex ey e' E := by
    have := toPoint_res h hp x y e θ x' y' ex ey e'
    have e₁ := pull_comp.{u, v} (toPoint h hp x y e)
      (elemsMap x.2 (.over h θ (h.sub θ) rfl rfl) x'.2 ex)
    have e₂ := pull_comp.{u, v} (elemsMap y.2 θ y'.2 ey) (toPoint (h.sub θ) (hp.sub' θ) x' y' e')
    rw [this, ← e₂] at e₁
    exact congrArg (fun P : _ ⥤ SetSystem.{u, v} _ => P.obj E) e₁
  arr_res h hp x y e θ x' y' ex ey e' E := meanArr_res h hp x y e θ x' y' ex ey e' E

end ComputationalPaths.DependentPath
