/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.DescentBase
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseFibres

/-!
# Descent for systems of sets

A system of sets for the elements of a point of the universe has a set for each element in each
later world.  So systems in all later worlds give one system: over an element in the world `Γ` it
has the set that the system for `Γ` has there (`meaningsDescent`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath hiding Hom
open Judgement World World.Hom CategoryTheory SetSystem
open DependentPath (cons inst inst₂)

universe u v

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G} {Γ Γ' Γ'' Δ Δ' : World S R}
  {a : PointOf Δ .univ}

noncomputable section

namespace Meaning

/-! ## Elements in later worlds -/

/-- The later world of an element. -/
def spot (ρ : World.Hom Γ (Δ.elems a.2)) : Later a :=
  ⟨Γ, (drop _).comp ρ, ⟨a.1.subst ((drop _).comp ρ).sub, a.2.sub _⟩, rfl⟩

/-- An element of the point in the later world `x`. -/
abbrev IsAt (x : Later a) (t : Tm S) : Prop :=
  x.world.Has t (.el (x.pt.1.subst (World.Hom.id x.world).sub))

theorem spot_ok (ρ : World.Hom Γ (Δ.elems a.2)) : IsAt (spot ρ) (ρ.sub 0) := by
  obtain ⟨h, -⟩ := eq_into a.2 ρ
  exact (congrArg (fun A : Ty S => Γ.Has (ρ.sub 0) A) (congrArg Exp.el (Exp.subst_var _))).mpr h

variable (s : Sys.Sec ((meanings.{u, v} S R).data a)) {x y z : Later a} {t t' t'' : Tm S}

/-- The system in the later world `x`. -/
def sysAt (x : Later a) : SetSystem.{u, v} (x.world.elems x.pt.2) := s.obj x

/-- The link between two later worlds. -/
def link (f : x ⟶ y) :
    (pull (elemsMap x.pt.2 (Later.Map.map f) y.pt.2 (Later.compat a f))).obj (sysAt s x) ⟶
      sysAt s y := s.map f

/-- The set of the element `t`. -/
def elAt (x : Later a) (t : Tm S) (ht : IsAt x t) : Type v :=
  (sysAt s x).el (into x.pt.2 (.id _) ht)

theorem elAt_congr (e : x = y) (e' : t = t') (ht : IsAt x t) (ht' : IsAt y t') :
    elAt s x t ht = elAt s y t' ht' := by subst e e'; rfl

theorem into_map (f : x ⟶ y) (ht : IsAt x t) (ht' : IsAt y t')
    (e : t' = t.subst (Later.Map.map f).sub) : (into x.pt.2 (.id _) ht).comp (Later.Map.map f) =
      (elemsMap x.pt.2 (Later.Map.map f) y.pt.2 (Later.compat a f)).comp
        (into y.pt.2 (.id _) ht') := by
  exact (into_comp _ _ _ _).trans ((into_congr _ (World.Hom.comp_id _).symm e.symm).trans
    (elemsMap_into _ _ _ _ _ _).symm)

/-- Restriction of elements. -/
def resAt (f : x ⟶ y) (ht : IsAt x t) (ht' : IsAt y t') (e : t' = t.subst (Later.Map.map f).sub)
    (z : elAt s x t ht) : elAt s y t' ht' :=
  (link s f).fn ((sysAt s x).res (Later.Map.map f) (into_map f ht ht' e) z)

theorem resAt_congr {x' y' : Later a} {t₁ t₁' : Tm S} {f : x ⟶ y} {f' : x' ⟶ y'} (e : x = x')
    (e' : y = y') (ef : HEq f f') {ht : IsAt x t} {ht' : IsAt y t'} {h₁ : IsAt x' t₁}
    {h₁' : IsAt y' t₁'} {i : t' = t.subst (Later.Map.map f).sub}
    {i' : t₁' = t₁.subst (Later.Map.map f').sub} (et : t = t₁)
    {z : elAt s x t ht} {z' : elAt s x' t₁ h₁} (ez : HEq z z') :
    HEq (resAt s f ht ht' i z) (resAt s f' h₁ h₁' i' z') := by
  subst e e' et i i'; obtain rfl := eq_of_heq ef; obtain rfl := eq_of_heq ez; rfl

theorem resAt_id (ht : IsAt x t) (e : t = t.subst (Later.Map.map (𝟙 x)).sub) (z : elAt s x t ht) :
    resAt s (𝟙 x) ht ht e z = z := by
  have h : link s (𝟙 x) = eqToHom _ := Sys.Sec.map_id s x
  have h₁ : HEq ((sysAt s x).res (Later.Map.map (𝟙 x)) (into_map (𝟙 x) ht ht e) z) z :=
    ((sysAt s x).res_heq _ _ (World.Hom.comp_id _) rfl HEq.rfl).trans
      (heq_of_eq ((sysAt s x).res_id _ z))
  refine eq_of_heq (HEq.trans ?_ h₁)
  rw [resAt, h]
  exact eqToHom_fn_heq _ _

theorem resAt_resAt (f : x ⟶ y) (g : y ⟶ z) (ht : IsAt x t) (ht' : IsAt y t') (ht'' : IsAt z t'')
    (e : t' = t.subst (Later.Map.map f).sub) (e' : t'' = t'.subst (Later.Map.map g).sub)
    (e'' : t'' = t.subst (Later.Map.map (f ≫ g)).sub) (w : elAt s x t ht) :
    resAt s g ht' ht'' e' (resAt s f ht ht' e w) = resAt s (f ≫ g) ht ht'' e'' w := by
  let E := (pull (elemsMap x.pt.2 (Later.Map.map f) y.pt.2 (Later.compat a f))).obj (sysAt s x)
  have i₁ := into_map f ht ht' e
  have i₂ := into_map g ht' ht'' e'
  have h : link s (f ≫ g) = eqToHom _ ≫ (pull _).map (link s f) ≫ link s g := s.comp f g
  have h₁ : resAt s g ht' ht'' e' (resAt s f ht ht' e w) =
      (link s g).fn ((link s f).fn (E.res (Later.Map.map g) i₂ ((sysAt s x).res _ i₁ w))) :=
    congrArg (link s g).fn ((link s f).res _ i₂ _).symm
  refine h₁.trans (Eq.symm ((congrArg (fun k => Arrow.fn k _) h).trans ?_))
  refine congrArg (fun k => (link s g).fn ((link s f).fn k)) (eq_of_heq ?_)
  refine (eqToHom_fn_heq _ _).trans ?_
  have i₃ : (into x.pt.2 (.id _) ht).comp ((Later.Map.map f).comp (Later.Map.map g)) =
      (elemsMap x.pt.2 (Later.Map.map f) y.pt.2 (Later.compat a f)).comp
        ((elemsMap y.pt.2 (Later.Map.map g) z.pt.2 (Later.compat a g)).comp
          (into z.pt.2 (.id _) ht'')) := by
    rw [← World.Hom.assoc, i₁, World.Hom.assoc, i₂]
  refine ((sysAt s x).res_heq _ _ i₃ rfl HEq.rfl).trans
    (heq_of_eq ((sysAt s x).res_res _ _ i₁ _ i₃ w).symm)

/-! ## The glued system -/

/-- The map between the later worlds of an element and its restriction. -/
def spotMap {ρ : World.Hom Γ (Δ.elems a.2)} {ρ' : World.Hom Γ' (Δ.elems a.2)} (σ : World.Hom Γ' Γ)
    (h : ρ.comp σ = ρ') : spot ρ ⟶ spot ρ' :=
  show Later.Map _ _ from ⟨σ, (World.Hom.assoc _ _ _).trans (congrArg _ h)⟩

theorem spot_sub {ρ : World.Hom Γ (Δ.elems a.2)} {ρ' : World.Hom Γ' (Δ.elems a.2)}
    (σ : World.Hom Γ' Γ) (h : ρ.comp σ = ρ') : ρ'.sub 0 = (ρ.sub 0).subst σ.sub := by
  subst h; rfl

/-- **The system that has over an element in `Γ` the set of the system for `Γ`.** -/
def glued : SetSystem.{u, v} (Δ.elems a.2) where
  el ρ := elAt s (spot ρ) (ρ.sub 0) (spot_ok ρ)
  res σ h := resAt s (spotMap σ h) _ _ (spot_sub σ h)
  res_id _ x := resAt_id s _ _ x
  res_res σ τ h h' _ x := resAt_resAt s (spotMap σ h) (spotMap τ h') _ _ _ _ _ _ x
  bij h hp ρ := (Arrow.bij (link s (spotMap (.at h hp) rfl)) _).comp
    ⟨fun _ _ e => (sysAt s (spot ρ)).res_inj h hp _ e,
      fun y => (sysAt s (spot ρ)).res_surj h hp _ y⟩

variable {s} {s' : Sys.Sec ((meanings.{u, v} S R).data a)}

/-- An arrow between systems in all later worlds, on elements. -/
def appAt (m : s ⟶ s') (x : Later a) (ht : IsAt x t) (z : elAt s x t ht) : elAt s' x t ht :=
  Arrow.fn (E := sysAt s x) (F := sysAt s' x) (m.app x) z

theorem appAt_congr (m : s ⟶ s') (e : x = y) (e' : t = t') {ht : IsAt x t} {ht' : IsAt y t'}
    {z : elAt s x t ht} {z' : elAt s y t' ht'} (ez : HEq z z') :
    HEq (appAt m x ht z) (appAt m y ht' z') := by
  subst e e'; obtain rfl := eq_of_heq ez; rfl

theorem appAt_resAt (m : s ⟶ s') (f : x ⟶ y) (ht : IsAt x t) (ht' : IsAt y t')
    (e : t' = t.subst (Later.Map.map f).sub) (z : elAt s x t ht) :
    appAt m y ht' (resAt s f ht ht' e z) = resAt s' f ht ht' e (appAt m x ht z) := by
  let mx : sysAt s x ⟶ sysAt s' x := m.app x
  let my : sysAt s y ⟶ sysAt s' y := m.app y
  have h : link s f ≫ my = (pull _).map mx ≫ link s' f := m.nat f
  refine (congrArg (fun k => Arrow.fn k _) h).trans ?_
  exact congrArg (link s' f).fn (mx.res _ (into_map f ht ht' e) z)

/-- The glued system, as a functor. -/
def gluedFunctor (a : PointOf Δ .univ) :
    Sys.Sec ((meanings.{u, v} S R).data a) ⥤ SetSystem.{u, v} (Δ.elems a.2) where
  obj := glued
  map m := ⟨fun {_ ρ} x => appAt m (spot ρ) (spot_ok ρ) x,
    fun σ h x => appAt_resAt m (spotMap σ h) _ _ (spot_sub σ h) x,
    fun ρ => Arrow.bij (E := sysAt _ (spot ρ)) (F := sysAt _ (spot ρ)) (m.app (spot ρ)) _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

section Res

variable (θ : World.Hom Δ' Δ) {b : PointOf Δ' .univ} (e : b.1 = a.1.subst θ.sub)

theorem spot_shift (ρ : World.Hom Γ (Δ'.elems b.2)) :
    (Later.Shift.of θ e).functor.obj (spot ρ) = spot ((elemsMap a.2 θ b.2 e).comp ρ) :=
  Later.ext' rfl (heq_of_eq (World.Hom.assoc _ _ _).symm)

theorem glued_res (s : Sys.Sec ((meanings.{u, v} S R).data a)) :
    glued (((meanings.{u, v} S R).shift (.of θ e)).obj s) =
      (pull (elemsMap a.2 θ b.2 e)).obj (glued s) := by
  refine SetSystem.ext' (fun ρ => ?_) fun {Γ Γ' ρ ρ'} σ h x => ?_
  · exact elAt_congr s (spot_shift θ e ρ) rfl _ _
  · exact resAt_congr s (i := spot_sub σ h)
      (i' := spot_sub σ h) (spot_shift θ e ρ) (spot_shift θ e ρ')
      (Later.hom_heq₂ (spot_shift θ e ρ) (spot_shift θ e ρ') HEq.rfl) rfl (cast_heq _ _).symm

end Res

theorem spot_into (ρ : World.Hom Γ (Δ.elems a.2)) :
    (elemsMap a.2 (spot ρ).map (spot ρ).pt.2 (spot ρ).eq).comp
      (into (spot ρ).pt.2 (.id Γ) (spot_ok ρ)) = ρ := by
  obtain ⟨ht, h⟩ := eq_into a.2 ρ
  refine (elemsMap_into _ _ _ _ _ _).trans (Eq.trans ?_ h.symm)
  exact into_congr _ (World.Hom.comp_id _) rfl

theorem glued_diag (E : SetSystem.{u, v} (Δ.elems a.2)) :
    glued ((meanings.{u, v} S R).diag a E) = E := by
  refine SetSystem.ext' (fun ρ => congrArg E.el (spot_into ρ)) fun {Γ Γ' ρ ρ'} σ h x => ?_
  refine (eqToHom_fn_heq _ _).trans ?_
  exact E.res_heq σ _ _ (spot_into ρ) (cast_heq _ _).symm

end Meaning

open Meaning

/-- **Descent for systems of sets.** -/
def meaningsDescent : (meanings.{u, v} S R).Descent where
  fn := gluedFunctor
  res θ a b e := CategoryTheory.Functor.hext (fun s => glued_res θ e s) fun s s' m =>
    arrow_heq (glued_res θ e s) (glued_res θ e s') fun {Γ ρ} x y h =>
      appAt_congr m (spot_shift θ e ρ) rfl h
  diag_obj _ E := glued_diag E
  diag_map a E E' m M h := by
    refine arrow_heq (glued_diag E) (glued_diag E') fun {Γ ρ} x y hx => ?_
    have := congrArg (fun k : (pull _).obj E ⟶ (pull _).obj E' => k.fn x) (h (spot ρ))
    refine (heq_of_eq this).trans (fn_heq m (spot_into ρ) hx)

end

end ComputationalPaths.DependentPath
