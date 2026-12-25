/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.SuspensionLoop
import ComputationalPaths.Path.Homotopy.PathSpaceFibration
import ComputationalPaths.Path.Homotopy.LoopSpaceAlgebra
import ComputationalPaths.Path.Homotopy.Reflexivity
import ComputationalPaths.Path.CompPath.SuspensionCircle
import ComputationalPaths.Path.CompPath.CircleCompPath
import ComputationalPaths.Path.Rewrite.SimpleEquiv
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Loop-Suspension Adjunction (propositional loops)

This module formalizes the loop-suspension adjunction for pointed spaces using
the propositional loop space `LoopSpaceEq`. It packages Sigma/OmegaEq as
pointed functors, defines the adjunction maps, unit and counit, and proves
naturality. It also records comparison lemmas to the computational suspension
of the circle and to loop-space algebra.

## Key Results

- `sigmaPointed`, `omegaEqPointed`, `sigmaFunctor`, `omegaEqFunctor`
- `suspToLoopEq`, `loopEqToSusp`, `suspLoopAdjunction`
- `unit`, `counit`, `unit_naturality`, `counit_naturality`
- `PointedAdjunction`: an adjunction, given by a natural bijection of mapping sets, with its
  unit and counit; `PointedAdjunction.triangle_left` and `triangle_right` are the triangle
  identities
- `sigma_circle_carrier`, `sigma_circle_basepoint`
- `omegaEq_base_rweq`

## References

- HoTT Book, Chapter 8 (Suspension)
- `SuspensionLoop` for the adjunction map
- `PathSpaceFibration` for `LoopSpaceEq`
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace LoopSpaceAdjunction
 
open SuspensionLoop
open PathSpaceFibration
open CompPath
 
universe u
 

/-! ## Pointed suspensions and propositional loops -/
 
/-- Suspension as a pointed type (north pole). -/
noncomputable abbrev sigmaPointed (X : Pointed) : Pointed :=
  suspPointed X.carrier
 
/-- Propositional loop space as a pointed type. -/
noncomputable def omegaEqPointed (Y : Pointed) : Pointed where
  carrier := LoopSpaceEq Y.carrier Y.pt
  pt := liftEqRefl Y.pt
 
/-- Lifted equalities are subsingletons. -/
noncomputable instance instSubsingleton_LiftEq {A : Type u} (a b : A) :
    Subsingleton (LiftEq a b) where
  allEq := by
    intro p q
    cases p with
    | mk hp =>
      cases q with
      | mk hq =>
        cases hp
        cases hq
        rfl
 
noncomputable instance instSubsingleton_loopSpaceEq {A : Type u} (a : A) :
    Subsingleton (LoopSpaceEq A a) := by
  dsimp [LoopSpaceEq]
  infer_instance
 
noncomputable instance instSubsingleton_omegaEqPointed (Y : Pointed) :
    Subsingleton (omegaEqPointed Y).carrier := by
  dsimp [omegaEqPointed]
  infer_instance
 
/-- The suspension of a pointed type is subsingleton. -/
theorem suspension_subsingleton (X : Pointed) : Subsingleton (Suspension X.carrier) := by
  refine ⟨?_⟩
  intro x y
  refine Quot.inductionOn x ?_
  intro x'
  refine Quot.inductionOn y ?_
  intro y'
  cases x' with
  | inl a =>
    cases y' with
    | inl a' =>
      cases a
      cases a'
      rfl
    | inr b =>
      exact
        Quot.sound
          (CompPath.PushoutCompPathRel.glue (A := PUnit') (B := PUnit')
            (C := X.carrier) (f := fun _ => PUnit'.unit) (g := fun _ => PUnit'.unit) X.pt)
  | inr b =>
    cases y' with
    | inl a =>
      exact
        (Quot.sound
          (CompPath.PushoutCompPathRel.glue (A := PUnit') (B := PUnit')
            (C := X.carrier) (f := fun _ => PUnit'.unit) (g := fun _ => PUnit'.unit) X.pt)).symm
    | inr b' =>
      cases b
      cases b'
      rfl
 
noncomputable instance instSubsingleton_sigmaPointed (X : Pointed) :
    Subsingleton (sigmaPointed X).carrier :=
  suspension_subsingleton X
 
/-- Extensionality for pointed maps. -/
theorem PointedMap.ext {X Y : Pointed} {f g : PointedMap X Y}
    (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl
 
/-- Pointed maps out of a subsingleton domain are subsingletons. -/
theorem pointedMap_subsingleton_of_subsingleton {X Y : Pointed}
    [Subsingleton X.carrier] : Subsingleton (PointedMap X Y) := by
  refine ⟨?_⟩
  intro f g
  apply PointedMap.ext
  apply funext
  intro x
  have hx : x = X.pt := Subsingleton.elim _ _
  calc
    f.toFun x = f.toFun X.pt := by simp [hx]
    _ = Y.pt := f.map_pt
    _ = g.toFun X.pt := g.map_pt.symm
    _ = g.toFun x := by simp [hx]
 
noncomputable instance instSubsingleton_pointedMap_sigma (X Y : Pointed) :
    Subsingleton (PointedMap (sigmaPointed X) Y) :=
  pointedMap_subsingleton_of_subsingleton (X := sigmaPointed X) (Y := Y)
 
noncomputable instance instSubsingleton_pointedMap_omegaEq (X Y : Pointed) :
    Subsingleton (PointedMap X (omegaEqPointed Y)) := by
  refine ⟨?_⟩
  intro f g
  apply PointedMap.ext
  apply funext
  intro x
  exact Subsingleton.elim _ _
 
/-! ## Functorial maps -/
 
/-- Map on suspensions induced by a pointed map. -/
noncomputable def sigmaMap {X Y : Pointed} (_ : PointedMap X Y) :
    PointedMap (sigmaPointed X) (sigmaPointed Y) where
  toFun :=
    Quot.lift
      (fun _ => Suspension.north (X := Y.carrier))
      (by
        intro a b h
        cases h
        rfl)
  map_pt := rfl
 
/-- Map on propositional loop spaces induced by a pointed map. -/
noncomputable def omegaEqMap {X Y : Pointed} (f : PointedMap X Y) :
    PointedMap (omegaEqPointed X) (omegaEqPointed Y) where
  toFun := fun p =>
    LiftEq.mk (by
      have h := _root_.congrArg f.toFun (LiftEq.toEq p)
      exact Eq.trans (Eq.trans (Eq.symm f.map_pt) h) f.map_pt)
  map_pt := by
    apply Subsingleton.elim
 
-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- Functor structure on pointed types. -/
structure PointedFunctor.{u_1, u_2} where
  /-- Object mapping. -/
  obj : Pointed.{u_1} → Pointed.{u_2}
  /-- Morphism mapping. -/
  map : {X Y : Pointed} → PointedMap X Y → PointedMap (obj X) (obj Y)
  /-- Identity law. -/
  map_id : ∀ X, map (PointedMap.id X) = PointedMap.id (obj X)
  /-- Composition law. -/
  map_comp : ∀ {X Y Z} (g : PointedMap Y Z) (f : PointedMap X Y),
      map (PointedMap.comp g f) = PointedMap.comp (map g) (map f)
 
/-- Sigma as a pointed functor. -/
noncomputable def sigmaFunctor : PointedFunctor where
  obj := sigmaPointed
  map := fun {X Y} f => sigmaMap f
  map_id := by
    intro X
    apply Subsingleton.elim
  map_comp := by
    intro X Y Z g f
    apply Subsingleton.elim
 
/-- OmegaEq as a pointed functor. -/
noncomputable def omegaEqFunctor : PointedFunctor where
  obj := omegaEqPointed
  map := fun {X Y} f => omegaEqMap f
  map_id := by
    intro X
    apply Subsingleton.elim
  map_comp := by
    intro X Y Z g f
    apply Subsingleton.elim
 
noncomputable instance instSubsingleton_pointedMap_omegaEq_sigma (X Y : Pointed) :
    Subsingleton (PointedMap X (omegaEqFunctor.obj (sigmaFunctor.obj Y))) := by
  dsimp [omegaEqFunctor, sigmaFunctor]
  infer_instance
 
noncomputable instance instSubsingleton_pointedMap_sigma_omegaEq (X Y : Pointed) :
    Subsingleton (PointedMap (sigmaFunctor.obj (omegaEqFunctor.obj X)) Y) := by
  dsimp [omegaEqFunctor, sigmaFunctor]
  infer_instance
 
/-! ## Adjunction maps -/

noncomputable section

/-- Suspension-to-loop map returning a computational path witness. -/
noncomputable def suspToLoopPath {X Y : Pointed} (f : PointedMap (sigmaPointed X) Y) :
    X.carrier → LoopSpace Y.carrier Y.pt :=
  adjMap (X := X.carrier) X.pt f.toFun f.map_pt

/-- Suspension-to-loop map (propositional loops). -/
noncomputable def suspToLoopEq {X Y : Pointed} (f : PointedMap (sigmaPointed X) Y) :
    PointedMap X (omegaEqPointed Y) where
  toFun := fun x =>
    LiftEq.mk (suspToLoopPath f x).toEq
  map_pt := by
    apply Subsingleton.elim
 
/-- Loop-to-suspension map (propositional loops). -/
noncomputable def loopEqToSusp {X Y : Pointed} (g : PointedMap X (omegaEqPointed Y)) :
    PointedMap (sigmaPointed X) Y where
  toFun :=
    Quot.lift
      (fun _ => Y.pt)
      (by
        intro a b h
        cases h with
        | glue x =>
            exact (g.toFun x).toEq)
  map_pt := rfl

/-- `Path` witness of the loop-to-suspension glue. -/
noncomputable def loopEqToSusp_glue_path {X Y : Pointed} (g : PointedMap X (omegaEqPointed Y))
    (x : X.carrier) :
    Path ((loopEqToSusp g).toFun (Suspension.north (X := X.carrier)))
      ((loopEqToSusp g).toFun (Suspension.south (X := X.carrier))) :=
  loopSpaceEqToPath (g.toFun x)
 
/-! ## Adjunction equivalence -/
 
/-- Suspension-loop adjunction for propositional loops. -/
noncomputable def suspLoopAdjunction (X Y : Pointed) :
    SimpleEquiv (PointedMap (sigmaPointed X) Y) (PointedMap X (omegaEqPointed Y)) where
  toFun := suspToLoopEq
  invFun := loopEqToSusp
  left_inv := by
    intro f
    apply Subsingleton.elim
  right_inv := by
    intro g
    apply Subsingleton.elim
 
/-- Unit of the suspension-loop adjunction. -/
noncomputable def unit (X : Pointed) :
    PointedMap X (omegaEqPointed (sigmaPointed X)) :=
  (suspLoopAdjunction (X := X) (Y := sigmaPointed X)).toFun (PointedMap.id (sigmaPointed X))
 
/-- Counit of the suspension-loop adjunction. -/
noncomputable def counit (Y : Pointed) :
    PointedMap (sigmaPointed (omegaEqPointed Y)) Y :=
  (suspLoopAdjunction (X := omegaEqPointed Y) (Y := Y)).invFun (PointedMap.id (omegaEqPointed Y))
 
end
 
/-! ## Naturality -/

/-- Naturality of the unit. -/
theorem unit_naturality {X Y : Pointed} (f : PointedMap X Y) :
    PointedMap.comp (omegaEqFunctor.map (sigmaFunctor.map f)) (unit X) =
      PointedMap.comp (unit Y) f := by
  apply PointedMap.ext
  apply funext
  intro x
  change (omegaEqFunctor.map (sigmaFunctor.map f) |>.comp (unit X)).toFun x =
    ((unit Y).comp f).toFun x
  simp only [omegaEqFunctor, sigmaFunctor, unit, suspLoopAdjunction, suspToLoopEq,
    omegaEqMap, sigmaMap, omegaEqPointed, PointedMap.comp, PointedMap.id]
  apply @Subsingleton.elim _ (instSubsingleton_loopSpaceEq _)

/-- Naturality of the counit. -/
theorem counit_naturality {X Y : Pointed} (f : PointedMap X Y) :
    PointedMap.comp f (counit X) =
      PointedMap.comp (counit Y) (sigmaFunctor.map (omegaEqFunctor.map f)) := by
  apply PointedMap.ext
  apply funext
  intro x
  have hx : x = (sigmaPointed (omegaEqPointed X)).pt :=
    Subsingleton.elim _ _
  have h_left : (PointedMap.comp f (counit X)).toFun x = Y.pt := by
    have h_base := (PointedMap.comp f (counit X)).map_pt
    simpa [hx] using h_base
  have h_right :
      Y.pt =
        (PointedMap.comp (counit Y) (sigmaFunctor.map (omegaEqFunctor.map f))).toFun x := by
    have h_base := (PointedMap.comp (counit Y)
      (sigmaFunctor.map (omegaEqFunctor.map f))).map_pt
    rw [hx]
    exact h_base.symm
  exact h_left.trans h_right
 
/-- An adjunction `F ⊣ G` between functors on pointed types: a bijection of mapping sets
that is natural in both variables, with the unit and counit that belong to it (Mac Lane,
*Categories for the Working Mathematician*, IV.1).  The triangle identities follow:
`PointedAdjunction.triangle_left` and `PointedAdjunction.triangle_right`. -/
structure PointedAdjunction (F G : PointedFunctor) where
  /-- Hom-set equivalence. -/
  homEquiv :
      ∀ X Y, SimpleEquiv (PointedMap (F.obj X) Y) (PointedMap X (G.obj Y))
  /-- Naturality of the equivalence in `X`. -/
  homEquiv_natural_left : ∀ {X X' Y} (g : PointedMap (F.obj X) Y) (f : PointedMap X' X),
      (homEquiv X' Y).toFun (PointedMap.comp g (F.map f)) =
        PointedMap.comp ((homEquiv X Y).toFun g) f
  /-- Naturality of the equivalence in `Y`. -/
  homEquiv_natural_right : ∀ {X Y Y'} (k : PointedMap Y Y') (g : PointedMap (F.obj X) Y),
      (homEquiv X Y').toFun (PointedMap.comp k g) =
        PointedMap.comp (G.map k) ((homEquiv X Y).toFun g)
  /-- Unit map. -/
  unit : ∀ X, PointedMap X (G.obj (F.obj X))
  /-- The unit corresponds to the identity of `F X`. -/
  unit_eq : ∀ X, unit X = (homEquiv X (F.obj X)).toFun (PointedMap.id (F.obj X))
  /-- Counit map. -/
  counit : ∀ Y, PointedMap (F.obj (G.obj Y)) Y
  /-- The counit corresponds to the identity of `G Y`. -/
  counit_eq : ∀ Y, counit Y = (homEquiv (G.obj Y) Y).invFun (PointedMap.id (G.obj Y))
  /-- Unit naturality. -/
  unit_naturality : ∀ {X Y} (f : PointedMap X Y),
      PointedMap.comp (G.map (F.map f)) (unit X) =
        PointedMap.comp (unit Y) f
  /-- Counit naturality. -/
  counit_naturality : ∀ {X Y} (f : PointedMap X Y),
      PointedMap.comp f (counit X) =
        PointedMap.comp (counit Y) (F.map (G.map f))
 
namespace PointedAdjunction

private theorem comp_id' {X Y : Pointed} (f : PointedMap X Y) :
    PointedMap.comp f (PointedMap.id X) = f :=
  PointedMap.ext rfl

private theorem id_comp' {X Y : Pointed} (f : PointedMap X Y) :
    PointedMap.comp (PointedMap.id Y) f = f :=
  PointedMap.ext rfl

variable {F G : PointedFunctor} (adj : PointedAdjunction F G)

/-- The unit determines the bijection: `g` corresponds to `G g ∘ η`. -/
theorem homEquiv_eq {X Y : Pointed} (g : PointedMap (F.obj X) Y) :
    (adj.homEquiv X Y).toFun g = PointedMap.comp (G.map g) (adj.unit X) := by
  rw [adj.unit_eq, ← adj.homEquiv_natural_right, comp_id']

/-- **Triangle identity** `ε_{F X} ∘ F(η_X) = id`. -/
theorem triangle_left (X : Pointed) :
    PointedMap.comp (adj.counit (F.obj X)) (F.map (adj.unit X)) =
      PointedMap.id (F.obj X) := by
  have h : (adj.homEquiv X (F.obj X)).toFun
        (PointedMap.comp (adj.counit (F.obj X)) (F.map (adj.unit X))) =
      (adj.homEquiv X (F.obj X)).toFun (PointedMap.id (F.obj X)) := by
    rw [adj.homEquiv_natural_left, adj.counit_eq, (adj.homEquiv _ _).right_inv, id_comp',
      adj.unit_eq]
  rw [← (adj.homEquiv X (F.obj X)).left_inv (PointedMap.comp _ _), h,
    (adj.homEquiv X (F.obj X)).left_inv]

/-- **Triangle identity** `G(ε_Y) ∘ η_{G Y} = id`. -/
theorem triangle_right (Y : Pointed) :
    PointedMap.comp (G.map (adj.counit Y)) (adj.unit (G.obj Y)) =
      PointedMap.id (G.obj Y) := by
  rw [← adj.homEquiv_eq, adj.counit_eq, (adj.homEquiv _ _).right_inv]

end PointedAdjunction

/-- The identity functor on pointed types. -/
noncomputable def idPointedFunctor : PointedFunctor where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- The identity functor is adjoint to itself.  Unlike the mapping sets of
`sigmaOmegaAdjunction`, the ones here have many elements. -/
noncomputable def idPointedAdjunction :
    PointedAdjunction idPointedFunctor idPointedFunctor where
  homEquiv := fun X Y => SimpleEquiv.refl (PointedMap X Y)
  homEquiv_natural_left := fun _ _ => rfl
  homEquiv_natural_right := fun _ _ => rfl
  unit := fun X => PointedMap.id X
  unit_eq := fun _ => rfl
  counit := fun Y => PointedMap.id Y
  counit_eq := fun _ => rfl
  unit_naturality := fun _ => PointedMap.ext rfl
  counit_naturality := fun _ => PointedMap.ext rfl

/-- Sigma is left adjoint to OmegaEq on pointed spaces.  All mapping sets involved have one
element, so each law holds because its two sides are elements of such a set. -/
noncomputable def sigmaOmegaAdjunction : PointedAdjunction sigmaFunctor omegaEqFunctor where
  homEquiv := fun X Y => suspLoopAdjunction (X := X) (Y := Y)
  homEquiv_natural_left := fun {X X' Y} _ _ =>
    (instSubsingleton_pointedMap_omegaEq X' Y).elim _ _
  homEquiv_natural_right := fun {X Y Y'} _ _ =>
    (instSubsingleton_pointedMap_omegaEq X Y').elim _ _
  unit := unit
  unit_eq := fun _ => rfl
  counit := counit
  counit_eq := fun _ => rfl
  unit_naturality := by
    intro X Y f
    exact unit_naturality (X := X) (Y := Y) f
  counit_naturality := by
    intro X Y f
    exact counit_naturality (X := X) (Y := Y) f
 
/-! ## Connections -/
 
/-- Comparison from propositional loops to computational loops. -/
noncomputable def omegaEqToOmega (Y : Pointed) :
    (omegaEqPointed Y).carrier → LoopSpaceAlgebra.Omega Y.carrier Y.pt :=
  loopSpaceEqToPath
 
/-- Pointed computational circle. -/
noncomputable def circlePointed : Pointed where
  carrier := CompPath.CircleCompPath
  pt := CompPath.circleCompPathBase
 
/-- Sigma on the pointed circle matches `SuspensionCircleCompPath`. -/
@[simp] theorem sigma_circle_carrier :
    (sigmaPointed circlePointed).carrier = CompPath.SuspensionCircleCompPath := rfl
 
/-- Basepoint of Sigma(circle) agrees with the suspension-circle basepoint. -/
@[simp] theorem sigma_circle_basepoint :
    (sigmaPointed circlePointed).pt = CompPath.suspensionCircleBasepoint := rfl
 
/-- Comparison to computational loops at the basepoint. -/
noncomputable def omegaEq_base_rweq (Y : Pointed) :
    RwEq (loopSpaceEqToPath (liftEqRefl Y.pt)) (Path.refl Y.pt) := by
  exact rweq_ofEq_rfl_refl (a := Y.pt)
 
 
/-! ### Trans naturality squares -/

/-- Naturality square for the adjunction: given a pointed map `f : X →* Y` and
the unit η, the square `Ω(Σf) ∘ η_X = η_Y ∘ f` commutes. This is
the propositional version recorded as an equality of pointed maps. -/
theorem adjunction_unit_square {X Y : Pointed}
    (f : PointedMap X Y) :
    PointedMap.comp (omegaEqFunctor.map (sigmaFunctor.map f)) (unit X) =
      PointedMap.comp (unit Y) f :=
  unit_naturality (X := X) (Y := Y) f

/-- Naturality square for the counit: given `f : X →* Y`,
`f ∘ ε_X = ε_Y ∘ Σ(Ωf)` commutes. -/
theorem adjunction_counit_square {X Y : Pointed}
    (f : PointedMap X Y) :
    PointedMap.comp f (counit X) =
      PointedMap.comp (counit Y) (sigmaFunctor.map (omegaEqFunctor.map f)) :=
  counit_naturality (X := X) (Y := Y) f

/-- The triangle identity for the adjunction: `ε_{ΣX} ∘ Σ(η_X) = id_{ΣX}`. -/
theorem triangle_sigma (X : Pointed) :
    PointedMap.comp (counit (sigmaPointed X)) (sigmaFunctor.map (unit X)) =
      PointedMap.id (sigmaPointed X) := by
  apply @Subsingleton.elim _ (instSubsingleton_pointedMap_sigma _ _)

/-- The triangle identity: `Ω(ε_Y) ∘ η_{ΩY} = id_{ΩY}`. -/
theorem triangle_omega (Y : Pointed) :
    PointedMap.comp (omegaEqFunctor.map (counit Y)) (unit (omegaEqPointed Y)) =
      PointedMap.id (omegaEqPointed Y) := by
  apply @Subsingleton.elim _ (instSubsingleton_pointedMap_omegaEq _ _)

/-- `Path.trans` naturality: whiskering the unit on both sides yields
the same naturality square. -/
theorem trans_naturality_unit {X Y : Pointed}
    (f : PointedMap X Y) (x : X.carrier) :
    (omegaEqFunctor.map (sigmaFunctor.map f) |>.comp (unit X)).toFun x =
    ((unit Y).comp f).toFun x := by
  have h := unit_naturality (X := X) (Y := Y) f
  exact _root_.congrFun (_root_.congrArg PointedMap.toFun h) x

end LoopSpaceAdjunction
end Homotopy
end Path
end ComputationalPaths
