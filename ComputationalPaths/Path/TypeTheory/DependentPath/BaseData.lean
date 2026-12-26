/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.DotLift
import ComputationalPaths.Path.TypeTheory.DependentPath.Sections

/-!
# Data of a point of the base in all later worlds

The data of a point of the base, with restriction (`PointData.lean`) and lifts along paths
(`DotLift.lean`), are a `Fibres`.  The values of points of the base use its data in all later
worlds.

* `rawBase`: the data of the points of the base, as a `Fibres`.
* `baseData`: the data in all later worlds.
* `Spots Δ K`: a point of the base in the world `Δ`, with such data at the corners `K`.
-/

namespace ComputationalPaths.DependentPath

open TypedPath hiding Hom
open Judgement World TwoComplex CategoryTheory

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {Δ Δ' Δ'' : World S X.rel}

/-- Data of equal points. -/
noncomputable def World.Data.move {a b : PointOf Δ .base} (h : a = b) : Δ.Data a ⥤ Δ.Data b :=
  h ▸ 𝟭 _

theorem World.Data.move_obj_heq {a b : PointOf Δ .base} (h : a = b) (x : Δ.Data a) :
    HEq ((move h).obj x) x := by subst h; rfl

theorem World.Data.move_map_heq {a b : PointOf Δ .base} (h : a = b) {x y : Δ.Data a} (f : x ⟶ y) :
    HEq ((move h).map f) f := by subst h; rfl

theorem World.Data.move_vertex {a b : PointOf Δ .base} (h : a = b) (x : Δ.Data a) :
    ((move h).obj x).vertex = x.vertex := by subst h; rfl

theorem World.Data.move_arrow {a b : PointOf Δ .base} (h : a = b) (x : Δ.Data a) :
    ((move h).obj x).arrow.1 = x.arrow.1 := by subst h; rfl

theorem World.Data.functor_heq {a : PointOf Δ .base} {b b' : PointOf Δ' .base} (h : b = b')
    {P : Δ.Data a ⥤ Δ'.Data b} {Q : Δ.Data a ⥤ Δ'.Data b'} (ho : ∀ x, HEq (P.obj x) (Q.obj x))
    (hm : ∀ {x y : Δ.Data a} (f : x ⟶ y), HEq (P.map f) (Q.map f)) : HEq P Q := by
  subst h
  exact heq_of_eq (CategoryTheory.Functor.hext (fun x => eq_of_heq (ho x)) fun _ _ f => hm f)

/-- **The groupoids of data of the points of the base.** -/
noncomputable def rawBase (S : Families.{u} X.graph) : Fibres.{u, u, u} S X.rel .base where
  closed _ := rfl
  Fib {Δ} a := Δ.Data a
  iso f := Under.isIso f
  res θ a b e := Data.res θ ⋙ Data.move (Subtype.ext e.symm)
  res_id a e := by
    refine eq_of_heq (Data.functor_heq rfl (fun x => ?_) fun f => ?_)
    · refine (Data.move_obj_heq _ _).trans ?_
      exact Data.obj_heq (Exp.subst_var _) rfl (Exp.subst_var _)
    · exact (Data.move_map_heq _ _).trans (Data.res_id_map f)
  res_res θ ρ a b c e e' e'' := by
    obtain rfl : b = bpt θ a := Subtype.ext e
    obtain rfl : c = bpt ρ (bpt θ a) := Subtype.ext e'
    refine eq_of_heq (Data.functor_heq rfl (fun x => ?_) fun f => ?_)
    · refine HEq.trans ?_ (Data.move_obj_heq _ _).symm
      exact Data.obj_heq (Exp.subst_subst _ _ _) rfl (Exp.subst_subst _ _ _)
    · exact (Data.res_res_map θ ρ f).trans (Data.move_map_heq _ _).symm
  equiv h hp x y e := by
    obtain rfl : y = bpt (World.Hom.at h hp) x := Subtype.ext e
    exact Data.res_at_isEquivalence h hp (a := x)
  lift h hp x y e d := ⟨d.vertex, ⟨_, liftPath_ok h hp x.2 (α := d.arrow.1)
    ((congrArg (fun t => Exp.id .base t (.vertex d.vertex)) e) ▸ d.arrow.2)⟩⟩
  arr h hp x y e d := by
    obtain rfl : y = bpt (World.Hom.at h hp) x := Subtype.ext e
    exact liftArr h hp x.2 d
  lift_res {_ _ _ a b p} h hp x y e θ x' y' ex ey e' d := by
    obtain rfl : x' = bpt _ x := Subtype.ext ex
    obtain rfl : y' = bpt θ y := Subtype.ext ey
    refine eq_of_heq (Data.obj_heq rfl rfl ?_)
    refine (congrArg (Exp.subst _) (World.Hom.over_sub h θ _ rfl rfl)).trans ?_
    refine (liftPath_subst x.1 a b p d.arrow.1 d.vertex θ.sub).trans ?_
    exact congrArg (fun u => liftPath u _ _ _ _ _) (congrArg (Exp.subst x.1)
      (World.Hom.over_sub h θ _ rfl rfl).symm)
  arr_res h hp x y e θ x' y' ex ey e' d := by
    obtain rfl : y = bpt (World.Hom.at h hp) x := Subtype.ext e
    have eo := (congrArg (Exp.subst x.1) (World.Hom.over_sub h θ (h.sub θ) rfl rfl))
    obtain ⟨u', hu'⟩ := x'
    obtain rfl : u' = x.1.subst (lift (lift θ.sub)) := ex.trans eo
    obtain rfl : y' = bpt (World.Hom.at (h.sub θ) (hp.sub' θ)) ⟨_, hu'⟩ := Subtype.ext e'
    refine (Data.move_map_heq _ _).trans (liftArr_res h hp x.2 θ d hu' _ ?_ ?_)
    · exact Data.move_vertex _ _
    · exact Data.move_arrow _ _

/-- **The data of the points of the base in all later worlds.** -/
noncomputable def baseData (S : Families.{u} X.graph) : Fibres.{u, u, u} S X.rel .base :=
  (rawBase S).sections

/-- A point of the base in the world `Δ`, with its data in all later worlds at the corners `K`. -/
abbrev Spots (Δ : World S X.rel) (K : Type) : Type u := Corners (baseData S) Δ K

end ComputationalPaths.DependentPath
