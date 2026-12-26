/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseFibres

/-!
# Transport along a univalence path, as a map of worlds

Let `f` be a function from `el a` to `el b` with an inverse.  Transport along `ua a b f g h h'`
gives a map from the world with one more element of `a` to the world with one more element of `b`.
By `uaBeta` this map and the map of `f` are the two ends of a path, and the map of `f` has an
inverse up to paths.  So restriction of systems of sets along transport is an equivalence.

* `EquivTerms`: the function, its inverse, and the paths that `ua` needs.
* `Bridge.element`: a path between two elements gives a bridge.
* `EquivTerms.apply`, `EquivTerms.move`: the maps of worlds of `f` and of transport along the path.
* `EquivTerms.pull_move_isEquivalence`: restriction along transport is an equivalence.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World World.Hom CategoryTheory SetSystem
open DependentPath (cons inst inst₂)

universe u v

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
  {Γ Δ Δ' : World S R} {a b f g h h' t t' p w : Tm S}

/-- The transport of `t` along `ua a b f g h h'`. -/
abbrev Tm.uaMove (a b f g h h' t : Tm S) : Tm S :=
  Tm.transport (.el (.var 0)) a b (.ua a b f g h h') t

/-- The function `f` from `el a` to `el b` has the inverse `g`, by the paths `h` and `h'`. -/
structure EquivTerms (Δ : World S R) (a b f g h h' : Tm S) : Prop where
  /-- There is a universe. -/
  uni : S.Universe
  /-- The calculus has functions. -/
  functions : S.Functions
  /-- The first point. -/
  left : Δ.Has a .univ
  /-- The second point. -/
  right : Δ.Has b .univ
  /-- The function. -/
  fn : Δ.Has f (.maps a b)
  /-- Its inverse. -/
  inv : Δ.Has g (.maps b a)
  /-- The paths from `g (f x)` to `x`. -/
  retr : Δ.Has h (.retract a f g)
  /-- The paths from `f (g y)` to `y`. -/
  sect : Δ.Has h' (.retract b g f)

theorem Ty.maps_subst (a b : Tm S) (σ : Nat → Tm S) :
    (Ty.maps a b).subst σ = Ty.maps (a.subst σ) (b.subst σ) := by
  simp only [Ty.maps, Exp.subst, wk_subst_lift]

theorem Ty.retract_subst (a f g : Tm S) (σ : Nat → Tm S) :
    (Ty.retract a f g).subst σ = Ty.retract (a.subst σ) (f.subst σ) (g.subst σ) := by
  simp only [Ty.retract, Exp.subst, wk_subst_lift]; rfl

/-- A path between two elements gives a bridge between the maps that send the new variable to
them. -/
def Bridge.element (ha : Δ.Has w .univ) (θ : World.Hom Γ Δ) (ht : Γ.Has t (.el (w.subst θ.sub)))
    (ht' : Γ.Has t' (.el (w.subst θ.sub))) (hp : Γ.Has p (.id (.el (w.subst θ.sub)) t t')) :
    Bridge (into ha θ ht) (into ha θ ht') where
  has := ht
  has₀ := World.Has.refl₁ ht
  has₁ := hp
  map := into ha (θ.comp (back ht)) (t := .var 1) (by
    rw [subst_comp, subst_back]; exact end_ok ht)
  eq₀ := by
    rw [into_comp]
    exact into_congr ha ((World.Hom.assoc _ _ _).trans (World.Hom.comp_id θ)) rfl
  eq₁ := by
    rw [into_comp]
    exact into_congr ha ((World.Hom.assoc _ _ _).trans (World.Hom.comp_id θ)) rfl

namespace EquivTerms

theorem sub (H : EquivTerms Δ a b f g h h') (θ : World.Hom Δ' Δ) : EquivTerms Δ' (a.subst θ.sub)
    (b.subst θ.sub) (f.subst θ.sub) (g.subst θ.sub) (h.subst θ.sub) (h'.subst θ.sub) where
  uni := H.uni
  functions := H.functions
  left := H.left.sub θ
  right := H.right.sub θ
  fn := Ty.maps_subst a b θ.sub ▸ H.fn.sub θ
  inv := Ty.maps_subst b a θ.sub ▸ H.inv.sub θ
  retr := Ty.retract_subst a f g θ.sub ▸ H.retr.sub θ
  sect := Ty.retract_subst b g f θ.sub ▸ H.sect.sub θ

/-- The inverse function. -/
theorem symm (H : EquivTerms Δ a b f g h h') : EquivTerms Δ b a g f h' h :=
  ⟨H.uni, H.functions, H.right, H.left, H.inv, H.fn, H.sect, H.retr⟩

variable (H : EquivTerms Δ a b f g h h')
include H

theorem path : Δ.Has (.ua a b f g h h') (.id .univ a b) :=
  .ua H.uni H.functions H.left H.right H.fn H.inv H.retr H.sect

theorem app (ht : Δ.Has t (.el a)) : Δ.Has (.app f t) (.el b) := by
  have := World.Has.ap H.fn ht
  rwa [Exp.subst, Exp.wk_inst] at this

theorem retr_app (ht : Δ.Has t (.el a)) :
    Δ.Has (.app h t) (.id (.el a) (.app g (.app f t)) t) := by
  have := World.Has.ap H.retr ht
  simpa only [Exp.subst, Exp.wk_inst, inst_zero] using this

theorem beta (ht : Δ.Has t (.el a)) : Δ.Has (.uaBeta a b f g h h' t)
    (.id (.el b) (Tm.uaMove a b f g h h' t) (.app f t)) :=
  .uaBeta H.uni H.functions H.left H.right H.fn H.inv H.retr H.sect ht

theorem moved (ht : Δ.Has t (.el a)) : Δ.Has (Tm.uaMove a b f g h h' t) (.el b) :=
  (H.beta ht).regular.2.id_inv.2.1

omit H in
theorem last (ha : Δ.Has a .univ) : (Δ.elems ha).Has (.var 0)
    (.el (a.subst (drop (el_ty ha.hasUniverse ha)).sub)) := lastVar_ok ⟨a, ha⟩

/-- The map of `f`. -/
def apply : World.Hom (Δ.elems H.left) (Δ.elems H.right) :=
  into H.right (drop _) ((H.sub (drop _)).app (last H.left))

/-- **The map of transport along the path of `f`.** -/
def move : World.Hom (Δ.elems H.left) (Δ.elems H.right) :=
  into H.right (drop _) ((H.sub (drop _)).moved (last H.left))

theorem apply_into (θ : World.Hom Γ Δ) (ht : Γ.Has t (.el (a.subst θ.sub))) :
    H.apply.comp (into H.left θ ht) = into H.right θ ((H.sub θ).app ht) := by
  rw [apply, into_comp]
  refine into_congr _ (drop_into H.left θ ht) ?_
  rw [Exp.subst, ← subst_comp, drop_into]; rfl

theorem move_sub : H.move.sub = cons (Tm.uaMove a.wk b.wk f.wk g.wk h.wk h'.wk (.var 0))
    (drop (el_ty H.left.hasUniverse H.left)).sub := by
  simp only [← subst_drop _ (el_ty H.left.hasUniverse H.left)]; rfl

/-- The path between the two maps. -/
def moveApply : Bridge H.move H.apply :=
  Bridge.element H.right (drop _) _ _ ((H.sub (drop _)).beta (last H.left))

theorem apply_apply : Bridged (H.symm.apply.comp H.apply) (.id _) := by
  have ht := last H.left
  have e : into H.left (drop _) ht = .id _ := into_drop ⟨a, H.left⟩
  have : H.symm.apply.comp H.apply = into H.left (drop _)
      ((H.sub (drop _)).symm.app ((H.sub (drop _)).app ht)) :=
    H.symm.apply_into (drop _) ((H.sub (drop _)).app ht)
  rw [this, ← e]
  exact .single ⟨Bridge.element H.left (drop _) _ _ ((H.sub (drop _)).retr_app ht)⟩

theorem pull_apply_isEquivalence : (pull.{u, v} H.apply).IsEquivalence :=
  pull_isEquivalence H.symm.apply H.symm.apply_apply H.apply_apply

/-- **Restriction along transport is an equivalence.** -/
theorem pull_move_isEquivalence : (pull.{u, v} H.move).IsEquivalence :=
  haveI := pull_apply_isEquivalence.{u, v} H
  Functor.isEquivalence_of_iso (slideIso H.moveApply).symm

end EquivTerms

end ComputationalPaths.DependentPath
