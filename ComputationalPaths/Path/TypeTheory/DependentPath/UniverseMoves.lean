/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.PathCells
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseSets
import ComputationalPaths.Path.TypeTheory.DependentPath.Univalence

/-!
# Moving the elements of a type in the universe

Let `u : univ` over `Δ.path a`.  The elements of `el u` can be moved to the end `el u[b, p]` along
the path from `u` to `u[b, p]`, and this has a formula that commutes with substitution.

* `Δ.elems ha`: the world `Δ` with one more element of `el a`.
* `Hom.into θ t`: the map to it that sends the new variable to `t`.
* `Bridge.loop`, `Bridge.unit`: moving along `m⁻¹ ⬝ m` is joined to the identity by two bridges.
* `toEnd`: the map between the worlds with one more element that moves this element to the end.
* `elemsAt_isEquivalence`: **systems of sets over the elements of a type in the universe extend from
  an end of a path to the path**, in exactly one way up to arrows.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World CategoryTheory
open DependentPath (cons inst inst₂)

universe u v

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
  {Γ Δ Δ' Δ'' : World S R} {A : Ty S} {a a' b m p t t' u w x : Tm S}

/-! ## One more element -/

/-- A calculus with a term of type `univ` has the universe. -/
theorem World.Has.hasUniverse (ha : Δ.Has a .univ) : S.Universe := by
  cases ha.regular.2 with
  | univ hU => exact hU

/-- The element `x` of `el a`, moved along a path from `a` to `b`. -/
def Tm.moveEl (a b p x : Tm S) : Tm S := Tm.transport (.el (.var 0)) a b p x

@[simp] theorem Tm.moveEl_subst (a b p x : Tm S) (σ : Nat → Tm S) : (Tm.moveEl a b p x).subst σ =
    Tm.moveEl (a.subst σ) (b.subst σ) (p.subst σ) (x.subst σ) :=
  Derivable.transport_subst _ _ _ _ _ _

theorem World.Has.moveEl (hp : Δ.Has p (.id .univ a b)) (hx : Δ.Has x (.el a)) :
    Δ.Has (Tm.moveEl a b p x) (.el b) :=
  .transport_el (World.Has.hasUniverse hp.regular.2.id_inv.2.1) hp hx

/-- Moving along `refl` computes to the element. -/
theorem World.Has.moveElBeta (ha : Δ.Has a .univ) (ht : Δ.Has t (.el a)) :
    Δ.Has (.jBeta (.el (.var 1)) a t) (.id (.el a) (Tm.moveEl a a (.refl a) t) t) :=
  .jBeta ha.regular.2 ha (.el ha.hasUniverse (Hom.end_ok ha)) ht

/-- The world with one more element of `el a`. -/
abbrev World.elems (Δ : World S R) (ha : Δ.Has a .univ) : World S R :=
  Δ.more (el_ty ha.hasUniverse ha)

namespace World.Hom

variable (ha : Δ.Has a .univ) (θ : Hom Δ' Δ)

/-- The map that sends the new variable to `t`. -/
def into (ht : Δ'.Has t (.el (a.subst θ.sub))) : Hom Δ' (Δ.elems ha) := ⟨cons t θ.sub, θ.ok.cons ht⟩

theorem into_congr {θ θ' : Hom Δ' Δ} (e : θ = θ') (e' : t = t') {ht} {ht'} :
    into ha θ (t := t) ht = into ha θ' (t := t') ht' := by
  subst e e'; rfl

theorem into_comp (ht : Δ'.Has t (.el (a.subst θ.sub))) (ρ : Hom Δ'' Δ') :
    (into ha θ ht).comp ρ = into ha (θ.comp ρ) (t := t.subst ρ.sub)
      (by rw [subst_comp]; exact ht.sub ρ) := by
  refine Hom.ext (funext fun i => ?_)
  rcases i with _ | i <;> rfl

/-- Every map to the world with one more element comes from `into`. -/
theorem eq_into (ρ : Hom Δ' (Δ.elems ha)) : ∃ ht, ρ = into ha ((drop _).comp ρ) (t := ρ.sub 0) ht :=
  ⟨by
    have := (more_var (el_ty ha.hasUniverse ha)).sub ρ
    rwa [← subst_drop _ (el_ty ha.hasUniverse ha), ← subst_comp] at this,
    Hom.ext (funext fun i => by rcases i with _ | i <;> rfl)⟩

variable (ha' : Δ'.Has a' .univ) (e : a' = a.subst θ.sub)

/-- The map between the worlds with one more element. -/
def elemsMap : Hom (Δ'.elems ha') (Δ.elems ha) :=
  into ha (θ.comp (drop _)) (t := .var 0) (by
    have := more_var (el_ty ha'.hasUniverse ha')
    rwa [subst_comp, subst_drop, ← e])

theorem elemsMap_sub : (elemsMap ha θ ha' e).sub = lift θ.sub := by
  funext i
  rcases i with _ | i
  · rfl
  · exact subst_drop _ _

theorem elemsMap_into (ρ : Hom Δ'' Δ') (ht : Δ''.Has t (.el (a'.subst ρ.sub))) :
    (elemsMap ha θ ha' e).comp (into ha' ρ ht) = into ha (θ.comp ρ) (t := t)
      (by rw [subst_comp, ← e]; exact ht) := by
  rw [elemsMap, into_comp]
  exact into_congr ha (World.Hom.assoc _ _ _) rfl

theorem drop_into (ht : Δ'.Has t (.el (a.subst θ.sub))) : (drop _).comp (into ha θ ht) = θ := rfl

end World.Hom

open World.Hom

/-! ## Moving along a path and back -/

/-- The path `m⁻¹ ⬝ m` in the universe. -/
def Tm.univLoop (x w m : Tm S) : Tm S := Tm.trans .univ w x w (Tm.symm .univ x w m) m

section Loop

variable (ha : Δ.Has w .univ) (θ : Hom Γ Δ) (hm : Γ.Has m (.id .univ x (w.subst θ.sub)))
  (ht : Γ.Has t (.el (w.subst θ.sub)))

include hm in
theorem World.Has.univLoop :
    Γ.Has (Tm.univLoop x (w.subst θ.sub) m) (.id .univ (w.subst θ.sub) (w.subst θ.sub)) :=
  hm.symm₂.trans₂ hm

/-- Moving along `m⁻¹ ⬝ m` and moving along `refl` are joined by a bridge. -/
def Bridge.loop : Bridge (into ha θ (World.Has.moveEl (World.Has.univLoop θ hm) ht))
    (into ha θ (World.Has.moveEl (World.Has.refl₁ (ha.sub θ)) ht)) :=
  have hl := World.Has.univLoop θ hm
  { has := hl
    has₀ := World.Has.refl₁ hl
    has₁ := World.Has.linv hm
    map := into ha (θ.comp (back hl)) (t := Tm.moveEl (w.subst θ.sub).wk.wk (w.subst θ.sub).wk.wk
      (.var 1) t.wk.wk) (by
        rw [subst_comp, subst_back]; exact .moveEl (end_ok hl) (ht.wk₂ hl))
    eq₀ := by
      rw [into_comp]
      refine into_congr ha ((World.Hom.assoc _ _ _).trans (World.Hom.comp_id θ)) ?_
      rw [Tm.moveEl_subst]; exact congr (congrArg₂ (fun a b => Tm.moveEl a b _)
        (Exp.wk_wk_inst₂ _ _ _) (Exp.wk_wk_inst₂ _ _ _)) (Exp.wk_wk_inst₂ _ _ _)
    eq₁ := by
      rw [into_comp]
      refine into_congr ha ((World.Hom.assoc _ _ _).trans (World.Hom.comp_id θ)) ?_
      rw [Tm.moveEl_subst]; exact congr (congrArg₂ (fun a b => Tm.moveEl a b _)
        (Exp.wk_wk_inst₂ _ _ _) (Exp.wk_wk_inst₂ _ _ _)) (Exp.wk_wk_inst₂ _ _ _) }

/-- Moving along `refl` and not moving are joined by a bridge. -/
def Bridge.unit : Bridge (into ha θ (World.Has.moveEl (World.Has.refl₁ (ha.sub θ)) ht))
    (into ha θ ht) :=
  have hl := World.Has.moveEl (World.Has.refl₁ (ha.sub θ)) ht
  { has := hl
    has₀ := World.Has.refl₁ hl
    has₁ := World.Has.moveElBeta (ha.sub θ) ht
    map := into ha (θ.comp (back hl)) (t := .var 1) (by
        rw [subst_comp, subst_back]; exact end_ok hl)
    eq₀ := by
      rw [into_comp]
      exact into_congr ha ((World.Hom.assoc _ _ _).trans (World.Hom.comp_id θ)) rfl
    eq₁ := by
      rw [into_comp]
      exact into_congr ha ((World.Hom.assoc _ _ _).trans (World.Hom.comp_id θ)) rfl }

/-- Moving along `m⁻¹ ⬝ m` is joined to the identity. -/
theorem Bridged.around : Bridged (into ha θ (World.Has.moveEl (World.Has.univLoop θ hm) ht))
    (into ha θ ht) :=
  .tail (.single ⟨.loop ha θ hm ht⟩) ⟨.unit ha θ ht⟩

end Loop

/-! ## Moving to the end of a path -/

/-- The path from `u[a, refl a]` to `u`, over the path variable. -/
def openWay (u a : Tm S) : Tm S :=
  jOver (.id .univ (u.subst (inst₂ a (.refl a))).wk.wk u) a (.refl (u.subst (inst₂ a (.refl a))))

/-- The path from `u` to `u[b, p]`, over the path variable. -/
def endWay (u a b p : Tm S) : Tm S :=
  let x := u.subst (inst₂ a (.refl a))
  Tm.trans .univ u x.wk.wk (u.subst (inst₂ b p)).wk.wk (Tm.symm .univ x.wk.wk u (openWay u a))
    ((openWay u a).subst (inst₂ b p)).wk.wk

section ToEnd

variable (h : Δ.Has a A) (hp : Δ.Has p (.id A a b)) (hu : (Δ.path h).Has u .univ)

include hu in
theorem openWay_ok : (Δ.path h).Has (openWay u a)
    (.id .univ (u.subst (inst₂ a (.refl a))).wk.wk u) := by
  have h₀ : Δ.Has (u.subst (inst₂ a (.refl a))) .univ := hu.sub (Hom.base h)
  refine (jOver_spec h (.id (.univ hu.hasUniverse (Δ.path h).ok) (h₀.wk₂ h) hu) ?_).1
  have := h₀.refl₁
  simpa only [Hom.base, Hom.at, Hom.pt, Hom.id, Exp.subst, Exp.wk_wk_inst₂] using this

include hp hu in
theorem openWayAt_ok : Δ.Has ((openWay u a).subst (inst₂ b p))
    (.id .univ (u.subst (inst₂ a (.refl a))) (u.subst (inst₂ b p))) := by
  have := (openWay_ok h hu).sub (Hom.at h hp)
  simp only [Hom.at, Hom.pt, Hom.id, Exp.subst, Exp.wk_wk_inst₂] at this
  exact this

include hp hu in
theorem endWay_ok : (Δ.path h).Has (endWay u a b p) (.id .univ u (u.subst (inst₂ b p)).wk.wk) :=
  ((openWay_ok h hu).symm₂).trans₂ ((openWayAt_ok h hp hu).wk₂ h)

theorem openWay_subst (u a : Tm S) (σ : Nat → Tm S) :
    (openWay u a).subst (lift (lift σ)) = openWay (u.subst (lift (lift σ))) (a.subst σ) := by
  simp only [openWay, jOver_subst, Exp.subst, wk_subst_lift, Tm.subst_inst₂]

theorem endWay_subst (u a b p : Tm S) (σ : Nat → Tm S) :
    (endWay u a b p).subst (lift (lift σ)) =
      endWay (u.subst (lift (lift σ))) (a.subst σ) (b.subst σ) (p.subst σ) := by
  simp only [endWay, Tm.trans_subst, Tm.symm_subst, wk_subst_lift, Tm.subst_inst₂,
    openWay_subst, Exp.subst]

theorem endWay_inst₂ (u a b p : Tm S) : (endWay u a b p).subst (inst₂ b p) =
    Tm.univLoop (u.subst (inst₂ a (.refl a))) (u.subst (inst₂ b p))
      ((openWay u a).subst (inst₂ b p)) := by
  simp only [endWay, Tm.univLoop, Tm.trans_subst, Tm.symm_subst, Exp.wk_wk_inst₂, Exp.subst]

include h hp hu in
/-- The end of a type in the universe over a path. -/
theorem endHas : Δ.Has (u.subst (World.Hom.at h hp).sub) .univ := hu.sub (Hom.at h hp)

include hp hu in
theorem endWay_sub (ρ : Hom Γ (Δ.path h)) : Γ.Has ((endWay u a b p).subst ρ.sub)
    (.id .univ (u.subst ρ.sub)
      ((u.subst (World.Hom.at h hp).sub).subst ((back h).comp ρ).sub)) := by
  have := (endWay_ok h hp hu).sub ρ
  rw [Exp.subst, ← subst_back _ h, ← subst_comp] at this
  exact this

/-- **The map that moves the new element to the end of the path.** -/
def toEnd : Hom ((Δ.path h).elems hu) (Δ.elems (endHas h hp hu)) :=
  into _ ((back h).comp (drop _)) (World.Has.moveEl (endWay_sub h hp hu (drop _)) (by
    rw [subst_drop]; exact more_var (el_ty hu.hasUniverse hu)))

theorem toEnd_into (ρ : Hom Γ (Δ.path h)) (ht : Γ.Has t (.el (u.subst ρ.sub))) :
    (toEnd h hp hu).comp (into hu ρ ht) =
      into _ ((back h).comp ρ) (World.Has.moveEl (endWay_sub h hp hu ρ) ht) := by
  rw [toEnd, into_comp]
  refine into_congr _ rfl ?_
  rw [Tm.moveEl_subst]
  exact congr (congr (congrArg₂ Tm.moveEl (subst_comp _ _ _).symm (subst_comp _ _ _).symm)
    (subst_comp _ _ _).symm) rfl

/-- The map between the elements that comes from the end of the path. -/
def atEnd : Hom (Δ.elems (endHas h hp hu)) ((Δ.path h).elems hu) :=
  elemsMap hu (.at h hp) (endHas h hp hu) rfl

theorem toEnd_atEnd_into (ρ : World.Hom Γ Δ)
    (ht : Γ.Has t (.el ((u.subst (World.Hom.at h hp).sub).subst ρ.sub))) :
    ((toEnd h hp hu).comp (atEnd h hp hu)).comp (into (endHas h hp hu) ρ ht) =
      into (endHas h hp hu) ρ (World.Has.moveEl (World.Has.univLoop ρ
        (World.Has.sub (openWayAt_ok h hp hu) ρ)) ht) := by
  have ht' : Γ.Has t (.el (u.subst ((World.Hom.at h hp).comp ρ).sub)) := by
    rw [subst_comp]; exact ht
  rw [World.Hom.assoc, atEnd, elemsMap_into, toEnd_into]
  refine into_congr _ rfl ?_
  rw [subst_comp u, subst_comp (endWay u a b p), show (World.Hom.at h hp).sub = inst₂ b p from rfl,
    endWay_inst₂]
  simp only [Tm.univLoop, Tm.trans_subst, Tm.symm_subst]; rfl

/-- Moving to the end does nothing at the end, up to bridges. -/
theorem bridged_toEnd_atEnd : Bridged ((toEnd h hp hu).comp (atEnd h hp hu)) (.id _) := by
  obtain ⟨ht, e⟩ := eq_into (endHas h hp hu) (.id (Δ.elems (endHas h hp hu)))
  have := Bridged.around (endHas h hp hu) _ (World.Has.sub (openWayAt_ok h hp hu) _) ht
  rw [← toEnd_atEnd_into h hp hu _ ht, ← e, World.Hom.comp_id] at this
  exact this

theorem atEnd_toEnd_into (ρ : World.Hom Γ (Δ.path h)) (ht : Γ.Has t (.el (u.subst ρ.sub))) :
    ((atEnd h hp hu).comp (toEnd h hp hu)).comp (into hu ρ ht) =
      into hu ((World.Hom.at h hp).comp ((back h).comp ρ)) (by
        rw [subst_comp]; exact World.Has.moveEl (endWay_sub h hp hu ρ) ht) := by
  rw [World.Hom.assoc, toEnd_into]
  exact elemsMap_into _ _ _ _ _ _

/-- Moving to the end and back, along the path between. -/
theorem nonempty_bridge_toEnd (ρ : World.Hom Γ (Δ.path h)) (ht : Γ.Has t (.el (u.subst ρ.sub))) :
    Nonempty (Bridge (((atEnd h hp hu).comp (toEnd h hp hu)).comp (into hu ρ ht))
      (into hu ρ (World.Has.moveEl (World.Has.univLoop ρ
        (x := (u.subst (inst₂ a (.refl a))).wk.wk.subst ρ.sub)
          ((openWay_ok h hu).sub ρ)) ht))) := by
  have k := h.sub ((back h).comp ρ)
  let ω := World.Hom.over h ((back h).comp ρ) k rfl rfl
  have ow := (openWay_ok h hu).sub ρ
  have ow' := (openWay_ok h hu).sub ω
  have ex : (u.subst (inst₂ a (.refl a))).wk.wk.subst ω.sub =
      ((u.subst (inst₂ a (.refl a))).wk.wk.subst ρ.sub).wk.wk := by
    rw [← subst_back _ h, ← subst_comp, ← subst_comp, ← subst_back _ k, ← subst_comp]; rfl
  have k₀ := hp.sub' ((back h).comp ρ)
  obtain ⟨k₁, eρ⟩ := eq_pt h ρ
  have e₀ : ω.comp (.at k k₀) = (World.Hom.at h hp).comp ((back h).comp ρ) :=
    over_at_eq h _ k rfl rfl hp k₀ rfl rfl
  have e₁ : ω.comp (.at k k₁) = ρ := (over_at h _ k rfl rfl k₁).trans eρ.symm
  exact ⟨{
    has := k
    has₀ := k₀
    has₁ := k₁
    map := into hu ω (t := Tm.moveEl (u.subst ρ.sub).wk.wk (u.subst ω.sub)
      (Tm.trans .univ (u.subst ρ.sub).wk.wk ((u.subst (inst₂ a (.refl a))).wk.wk.subst ω.sub)
        (u.subst ω.sub) (Tm.symm .univ ((u.subst (inst₂ a (.refl a))).wk.wk.subst ω.sub)
          (u.subst ρ.sub).wk.wk ((openWay u a).subst ρ.sub).wk.wk) ((openWay u a).subst ω.sub))
            t.wk.wk) (by
        refine World.Has.moveEl (World.Has.trans₂ (World.Has.symm₂ ?_) ow') (World.Has.wk₂ ht k)
        rw [ex]; exact World.Has.wk₂ ow k)
    eq₀ := by
      have f₀ : ∀ t : Tm S, (t.subst ω.sub).subst (World.Hom.at k k₀).sub =
          (t.subst (inst₂ b p)).wk.wk.subst ρ.sub := fun t => by
        rw [← subst_comp, e₀, subst_comp, ← subst_back _ h, subst_comp]; rfl
      rw [into_comp, atEnd_toEnd_into]
      refine into_congr _ e₀ ?_
      have g : ∀ t : Tm S, t.wk.wk.subst (World.Hom.at k k₀).sub = t := fun t =>
        Exp.wk_wk_inst₂ t _ _
      have g' : (u.subst (World.Hom.at h hp).sub).subst ((back h).comp ρ).sub =
          (u.subst (inst₂ b p)).wk.wk.subst ρ.sub := by
        rw [subst_comp, subst_back]; rfl
      simp only [endWay, Tm.moveEl_subst, Tm.trans_subst, Tm.symm_subst, f₀, g, g',
        Exp.wk_wk_inst₂, Exp.subst]
    eq₁ := by
      have f₁ : ∀ t : Tm S, (t.subst ω.sub).subst (World.Hom.at k k₁).sub = t.subst ρ.sub :=
        fun t => by rw [← subst_comp, e₁]
      rw [into_comp]
      refine into_congr _ e₁ ?_
      have g : ∀ t : Tm S, t.wk.wk.subst (World.Hom.at k k₁).sub = t := fun t =>
        Exp.wk_wk_inst₂ t _ _
      simp only [Tm.univLoop, Tm.moveEl_subst, Tm.trans_subst, Tm.symm_subst, f₁, g, Exp.subst] }⟩

theorem bridged_atEnd_toEnd : Bridged ((atEnd h hp hu).comp (toEnd h hp hu)) (.id _) := by
  obtain ⟨ht, e⟩ := eq_into hu (.id ((Δ.path h).elems hu))
  have := (Bridged.around hu _ ((openWay_ok h hu).sub _) ht).head
    (nonempty_bridge_toEnd h hp hu _ ht)
  rw [← e, World.Hom.comp_id] at this
  exact this

/-- **Systems of sets over the elements of a type in the universe extend from an end of a path to
the path.** -/
theorem elemsAt_isEquivalence : (SetSystem.pull.{u, v} (atEnd h hp hu)).IsEquivalence :=
  SetSystem.pull_isEquivalence (toEnd h hp hu) (bridged_atEnd_toEnd h hp hu)
    (bridged_toEnd_atEnd h hp hu)

end ToEnd

end ComputationalPaths.DependentPath
