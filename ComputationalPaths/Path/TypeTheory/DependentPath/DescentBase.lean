/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Descent

/-!
# Descent for data in all later worlds

Data in all later worlds, of data in all later worlds, give data in all later worlds: take the part
that belongs to the world itself (`Fibres.sectionsDescent`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath hiding Hom
open Judgement World CategoryTheory

universe u v w

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G} {T : Ty S}
  {Δ Δ' Δ'' : World S R} (F : Fibres.{u, v, w} S R T) {a : PointOf Δ T}

namespace Later

theorem hom_heq₂ {x x' y y' : Later a} (h : x = x') (h' : y = y') {f : x ⟶ y} {f' : x' ⟶ y'}
    (e : HEq (Map.map f) (Map.map f')) : HEq f f' := by
  subst h h'; exact heq_of_eq (Map.ext (eq_of_heq e))

theorem hom_heq {x y y' : Later a} (h : y = y') {f : x ⟶ y} {f' : x ⟶ y'}
    (e : HEq (Map.map f) (Map.map f')) : HEq f f' := by
  subst h; exact heq_of_eq (Map.ext (eq_of_heq e))

/-- A map of later worlds, seen from the first of them. -/
def along {x y : Later a} (f : x ⟶ y) :
    first x.pt ⟶ (Shift.of (Map.map (x := x) (y := y) f) (compat a f)).functor.obj (first y.pt) :=
  show Map _ _ from ⟨Map.map (x := x) (y := y) f, (World.Hom.comp_id _).symm⟩

end Later

namespace Fibres

section Inner

variable (s t : Sys.Sec (F.sections.data a)) {x y z : Later a} (f : x ⟶ y) (g : y ⟶ z)

theorem _root_.ComputationalPaths.DependentPath.Sys.Sec.eqToHom_app_heq {J : Type*} [Category J]
    {P : Sys.{v, w} J} {s s' : Sys.Sec P} (h : s = s') (x : J) :
    HEq (Sys.Sec.Hom.app (eqToHom h) x) (𝟙 (s.obj x)) := by subst h; rfl

theorem _root_.ComputationalPaths.DependentPath.Sys.Sec.map_heq {J : Type*} [Category J]
    {P : Sys.{v, w} J} (s : Sys.Sec P) {x y y' : J} (h : y = y') {f : x ⟶ y} {f' : x ⟶ y'}
    (hf : HEq f f') : HEq (s.map f) (s.map f') := by subst h; obtain rfl := eq_of_heq hf; rfl

theorem _root_.ComputationalPaths.DependentPath.Sys.Sec.map_heq₂ {J : Type*} [Category J]
    {P : Sys.{v, w} J} (s : Sys.Sec P) {x x' y y' : J} (h : x = x') (h' : y = y') {f : x ⟶ y}
    {f' : x' ⟶ y'} (hf : HEq f f') : HEq (s.map f) (s.map f') := by
  subst h; exact s.map_heq h' hf

theorem _root_.ComputationalPaths.DependentPath.Sys.Sec.step_heq₂ {J : Type*} [Category J]
    {P : Sys.{v, w} J} (s : Sys.Sec P) {x x' y y' : J} (h : x = x') (h' : y = y') {f : x ⟶ y}
    {f' : x' ⟶ y'} (hf : HEq f f') :
    HEq ((P.step f).obj (s.obj x)) ((P.step f').obj (s.obj x')) := by
  subst h h'; obtain rfl := eq_of_heq hf; rfl

theorem comp_unit_heq {C : Type*} [Category C] {x x' y y' z : C} (hx : x = x') (hy : y = y')
    {m : x ⟶ y} {m' : x' ⟶ y'} (h : HEq m m') {e : y ⟶ z} (hz : y = z) (he : HEq e (𝟙 y)) :
    HEq (m ≫ e) m' := by
  subst hx hy hz; obtain rfl := eq_of_heq h; obtain rfl := eq_of_heq he
  exact heq_of_eq (Category.comp_id _)

theorem comp_unit {C : Type*} [Category C] {x x' y y' : C} (hx : x = x') (hy : y = y')
    {m : x ⟶ y} {m' : x' ⟶ y'} (h : HEq m m') {e : y ⟶ y'} (he : HEq e (𝟙 y)) :
    m ≫ e = eqToHom hx ≫ m' := by
  subst hx hy; obtain rfl := eq_of_heq h; obtain rfl := eq_of_heq he; simp

theorem comp_square {C : Type*} [Category C] {x x' y z w v t : C} {h : x = x} {M : x ⟶ z}
    {e : x ⟶ x'} {A : x' ⟶ y} {k : y ⟶ z} {l : z ⟶ w} {n : w ⟶ t} {B : y ⟶ v} {c : v ⟶ w}
    {D : x' ⟶ v} (h₃ : M = e ≫ A ≫ k) (h₂ : k ≫ l = B ≫ c) (h₁ : D = A ≫ B) :
    (eqToHom h ≫ M) ≫ l ≫ n = e ≫ D ≫ c ≫ n := by
  subst h₃ h₁
  simp only [eqToHom_refl, Category.id_comp, Category.assoc]
  rw [← Category.assoc k, h₂, Category.assoc]

/-- The data at a later world. -/
def innerSec (x : Later a) : Sys.Sec (F.data x.pt) := s.obj x

/-- The link between two later worlds. -/
def innerLink : (F.shift (.of (Later.Map.map f) (Later.compat a f))).obj (F.innerSec s x) ⟶
    F.innerSec s y := s.map f

/-- The part that belongs to the later world itself. -/
def innerObj (x : Later a) : F.Fib x.pt := (F.innerSec s x).obj (Later.first x.pt)

/-- The arrow between these parts. -/
def innerMap : ((F.data a).step f).obj (F.innerObj s x) ⟶ F.innerObj s y :=
  (F.innerSec s x).map (Later.along f) ≫ (F.innerLink s f).app (Later.first y.pt)

theorem innerMap_comp : F.innerMap s (f ≫ g) = eqToHom ((F.data a).step_obj rfl _) ≫
    ((F.data a).step g).map (F.innerMap s f) ≫ F.innerMap s g := by
  let K := (Later.Shift.of (Later.Map.map f) (Later.compat a f)).functor
  let z' := (Later.Shift.of (Later.Map.map g) (Later.compat a g)).functor.obj (Later.first z.pt)
  have ez : (Later.Shift.of (Later.Map.map (f ≫ g)) (Later.compat a (f ≫ g))).functor.obj
      (Later.first z.pt) = K.obj z' := Later.ext' rfl (heq_of_eq (World.Hom.assoc _ _ _))
  have h₁ : (F.innerLink s (f ≫ g)).app (Later.first z.pt) = _ ≫ (F.innerLink s f).app z' ≫
      (F.innerLink s g).app (Later.first z.pt) :=
    congrArg (fun m => Sys.Sec.Hom.app (P := F.data z.pt) m (Later.first z.pt)) (s.comp f g)
  have h₂ : (F.innerSec s x).map (K.map (Later.along g)) ≫ (F.innerLink s f).app z' =
    ((F.data a).step g).map ((F.innerLink s f).app (Later.first y.pt)) ≫
      (F.innerSec s y).map (Later.along g) := (F.innerLink s f).nat (Later.along g)
  have h₃ : (F.innerSec s x).map (Later.along f ≫ K.map (Later.along g)) = eqToHom _ ≫
    ((F.data a).step g).map ((F.innerSec s x).map (Later.along f)) ≫
      (F.innerSec s x).map (K.map (Later.along g)) := (F.innerSec s x).map_comp rfl
  have h₄ : HEq ((F.innerSec s x).map (Later.along (f ≫ g)))
      ((F.innerSec s x).map (Later.along f ≫ K.map (Later.along g))) := by
    exact Sys.Sec.map_heq _ ez (Later.hom_heq ez HEq.rfl)
  have h₅ := Sys.Sec.eqToHom_app_heq (P := F.data z.pt)
    ((F.sections.data a).step_obj (rfl : f ≫ g = _) (s.obj x)) (Later.first z.pt)
  refine (congrArg (_ ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) (comp_unit (C := F.Fib z.pt)
    (y := (F.innerSec s x).obj ((Later.Shift.of (Later.Map.map (f ≫ g))
      (Later.compat a (f ≫ g))).functor.obj (Later.first z.pt)))
    (y' := (F.innerSec s x).obj (K.obj z'))
    rfl (eq_of_heq (congr_arg_heq (F.innerSec s x).obj ez)) h₄ h₅)).trans ?_
  exact comp_square h₃ h₂ (Functor.map_comp _ _ _)

/-- The parts that belong to the later worlds themselves. -/
def innerSys : Sys.Sec (F.data a) := ⟨F.innerObj s, F.innerMap s, F.innerMap_comp s⟩

variable {s t}

/-- An arrow between the parts that belong to the later worlds themselves. -/
def innerHom (m : s ⟶ t) : F.innerSys s ⟶ F.innerSys t :=
  Sys.Sec.mkHom (fun x => Sys.Sec.Hom.app (P := F.data x.pt) (m.app x) (Later.first x.pt))
    fun {x y} f => by
      let mx : F.innerSec s x ⟶ F.innerSec t x := m.app x
      let my : F.innerSec s y ⟶ F.innerSec t y := m.app y
      let z := (Later.Shift.of (Later.Map.map f) (Later.compat a f)).functor.obj (Later.first y.pt)
      have h₁ : (F.innerLink s f).app (Later.first y.pt) ≫ my.app (Later.first y.pt) =
          mx.app z ≫ (F.innerLink t f).app (Later.first y.pt) :=
        congrArg (fun m => Sys.Sec.Hom.app (P := F.data y.pt) m (Later.first y.pt)) (m.nat f)
      have h₂ := mx.nat (Later.along f)
      change ((F.innerSec s x).map (Later.along f) ≫ (F.innerLink s f).app (Later.first y.pt)) ≫
        my.app (Later.first y.pt) = ((F.data a).step f).map (mx.app (Later.first x.pt)) ≫
          (F.innerSec t x).map (Later.along f) ≫ (F.innerLink t f).app (Later.first y.pt)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
      exact Category.assoc _ _ _

/-- The parts that belong to the later worlds themselves, as a functor. -/
def inner (a : PointOf Δ T) : Sys.Sec (F.sections.data a) ⥤ Sys.Sec (F.data a) where
  obj := F.innerSys
  map := F.innerHom
  map_id _ := rfl
  map_comp _ _ := rfl

end Inner

theorem sections_diag (a : PointOf Δ T) (d : F.sections.Fib a) :
    (F.inner a).obj (F.sections.diag a d) = d := by
  let d' : Sys.Sec (F.data a) := d
  have e : ∀ w : Later a, (Later.Shift.of w.map w.eq).functor.obj (Later.first w.pt) = w :=
    fun w => Later.ext' rfl (heq_of_eq (World.Hom.comp_id _))
  refine Sys.Sec.ext_heq (fun w => eq_of_heq (congr_arg_heq d'.obj (e w))) fun {w w'} f => ?_
  let K := (Later.Shift.of w.map w.eq).functor
  let y := (Later.Shift.of (Later.Map.map f) (Later.compat a f)).functor.obj (Later.first w'.pt)
  have ey : K.obj y = w' := Later.ext' rfl (heq_of_eq ((congrArg w.map.comp
    (World.Hom.comp_id _)).trans (Later.Map.eq f)))
  have h₁ : HEq (d'.map (K.map (Later.along f))) (d'.map f) :=
    Sys.Sec.map_heq₂ d' (e w) ey (Later.hom_heq₂ (e w) ey HEq.rfl)
  refine comp_unit_heq (C := F.Fib w'.pt) (y := d'.obj (K.obj y)) (y' := d'.obj w')
    (eq_of_heq ?_) (eq_of_heq (congr_arg_heq d'.obj ey)) h₁ (eq_of_heq ?_) ?_
  · exact Sys.Sec.step_heq₂ d' (e w) ey (Later.hom_heq₂ (e w) ey HEq.rfl)
  · exact congr_arg_heq d'.obj (ey.trans (e w').symm)
  · exact Sys.Sec.eqToHom_app_heq (P := F.data w'.pt)
      ((F.sections.data a).step_obj (Later.toFirst_comp f) d).symm (Later.first w'.pt)

/-- **Descent for data in all later worlds.** -/
def sectionsDescent : F.sections.Descent where
  fn := F.inner
  res θ a b e := rfl
  diag_obj := F.sections_diag
  diag_map a d d' m M h := by
    let n : Sys.Sec.Hom (P := F.data a) d d' := m
    have e : ∀ w : Later a, (Later.Shift.of w.map w.eq).functor.obj (Later.first w.pt) = w :=
      fun w => Later.ext' rfl (heq_of_eq (World.Hom.comp_id _))
    refine Sys.Sec.hom_heq (P := F.data a) (F.sections_diag a d) (F.sections_diag a d') fun w => ?_
    have := congrArg (fun k => Sys.Sec.Hom.app (P := F.data w.pt) k (Later.first w.pt)) (h w)
    exact (heq_of_eq this).trans (congr_arg_heq n.app (e w))

end Fibres

end ComputationalPaths.DependentPath
