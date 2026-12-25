/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.LoopSpaceAdjunction
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Loop-Suspension Adjunction (Pointed Spaces)

This module packages the loop-suspension adjunction for pointed spaces using
the computational-path `Path` equality. It reuses the adjunction maps already
constructed in `LoopSpaceAdjunction`.

## Key Results

- `loopSpaceSuspensionAdjunction`: Path-based equivalence for the adjunction
- `unit`, `counit`: adjunction unit and counit maps
- `suspension_subsingleton_iff`: the suspension has one element exactly if there is a point to glue
- `subsingleton_maps_out`, `subsingleton_maps_in`: both sides of the adjunction have one element
- `no_equiv_raw_loops`: with raw loops in place of equalities there is no such bijection

The suspension is a quotient of two points, so it has one element as soon as `X` has a point. The
loops in `omegaEqPointed` are equalities, so there is one of them. The adjunction is therefore a
bijection between two sets of one element.

## References

- HoTT Book, Chapter 8 (Suspension)
- `LoopSpaceAdjunction` for the underlying construction
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace LoopSpaceSuspension

open SuspensionLoop
open LoopSpaceAdjunction

universe u v

/-! ## Adjunction package -/

noncomputable section

/-- Path-based equivalence structure (inverse laws witnessed by `Path`). -/
structure PathSimpleEquiv (α : Type u) (β : Type v) where
  /-- Forward map. -/
  toFun : α → β
  /-- Inverse map. -/
  invFun : β → α
  /-- Inverse after forward map is the identity, as a `Path`. -/
  left_inv : ∀ x : α, Path (invFun (toFun x)) x
  /-- Forward after inverse map is the identity, as a `Path`. -/
  right_inv : ∀ y : β, Path (toFun (invFun y)) y

/-- Convert a `SimpleEquiv` into a `PathSimpleEquiv`. -/
noncomputable def simpleEquivToPathSimpleEquiv {α : Type u} {β : Type v} (e : SimpleEquiv α β) :
    PathSimpleEquiv α β :=
  { toFun := e.toFun
    invFun := e.invFun
    left_inv := fun x => Path.stepChain (e.left_inv x)
    right_inv := fun y => Path.stepChain (e.right_inv y) }

/-- Loop-suspension adjunction as a `PathSimpleEquiv`. -/
noncomputable def loopSpaceSuspensionAdjunction (X Y : SuspensionLoop.Pointed) :
    PathSimpleEquiv (PointedMap (sigmaPointed X) Y) (PointedMap X (omegaEqPointed Y)) :=
  simpleEquivToPathSimpleEquiv (LoopSpaceAdjunction.suspLoopAdjunction (X := X) (Y := Y))

/-- Unit of the loop-suspension adjunction. -/
noncomputable def unit (X : SuspensionLoop.Pointed) :
    PointedMap X (omegaEqPointed (sigmaPointed X)) :=
  LoopSpaceAdjunction.unit X

/-- Counit of the loop-suspension adjunction. -/
noncomputable def counit (Y : SuspensionLoop.Pointed) :
    PointedMap (sigmaPointed (omegaEqPointed Y)) Y :=
  LoopSpaceAdjunction.counit Y

end

/-! ## Theorems -/

/-- A PathSimpleEquiv has an inverse map. -/
noncomputable def pathSimpleEquiv_has_inverse {α : Type u} {β : Type v} (e : PathSimpleEquiv α β) :
    ∀ y : β, Path (e.toFun (e.invFun y)) y :=
  e.right_inv

/-- Left inverse law of a PathSimpleEquiv. -/
noncomputable def pathSimpleEquiv_has_left_inv {α : Type u} {β : Type v} (e : PathSimpleEquiv α β) :
    ∀ x : α, Path (e.invFun (e.toFun x)) x :=
  e.left_inv

/-- Converting a SimpleEquiv preserves the forward map. -/
theorem simpleEquiv_to_path_toFun {α : Type u} {β : Type v} (e : SimpleEquiv α β) (x : α) :
    (simpleEquivToPathSimpleEquiv e).toFun x = e.toFun x := by
  rfl

/-- Converting a SimpleEquiv preserves the inverse map. -/
theorem simpleEquiv_to_path_invFun {α : Type u} {β : Type v} (e : SimpleEquiv α β) (y : β) :
    (simpleEquivToPathSimpleEquiv e).invFun y = e.invFun y := by
  rfl

/-- The adjunction round-trip on the forward direction. -/
noncomputable def adjunction_roundtrip_forward (X Y : SuspensionLoop.Pointed)
    (f : PointedMap (sigmaPointed X) Y) :
    Path ((loopSpaceSuspensionAdjunction X Y).invFun
      ((loopSpaceSuspensionAdjunction X Y).toFun f)) f :=
  (loopSpaceSuspensionAdjunction X Y).left_inv f

/-- The adjunction round-trip on the inverse direction. -/
noncomputable def adjunction_roundtrip_inverse (X Y : SuspensionLoop.Pointed)
    (g : PointedMap X (omegaEqPointed Y)) :
    Path ((loopSpaceSuspensionAdjunction X Y).toFun
      ((loopSpaceSuspensionAdjunction X Y).invFun g)) g :=
  (loopSpaceSuspensionAdjunction X Y).right_inv g

/-- Identity PathSimpleEquiv for any type. -/
noncomputable def pathSimpleEquivId (α : Type u) : PathSimpleEquiv α α :=
  { toFun := _root_.id
    invFun := _root_.id
    left_inv := fun x => Path.refl x
    right_inv := fun x => Path.refl x }

/-! ## What the two sides are -/

/-- Without points to glue, north and south are different. -/
theorem north_ne_south {X : Type u} (hX : ¬ Nonempty X) :
    (Suspension.north : Suspension X) ≠ Suspension.south := by
  intro h
  let side : Suspension X → Bool :=
    Quot.lift (fun s => Sum.elim (fun _ => true) (fun _ => false) s)
      (by
        intro a b r
        cases r with
        | glue c => exact absurd ⟨c⟩ hX)
  exact Bool.noConfusion (_root_.congrArg side h)

/-- The suspension has at most one element exactly if `X` has a point. -/
theorem suspension_subsingleton_iff (X : Type u) :
    Subsingleton (Suspension X) ↔ Nonempty X := by
  constructor
  · intro h
    exact Classical.byContradiction fun hX => north_ne_south hX (Subsingleton.elim _ _)
  · rintro ⟨x⟩
    exact LoopSpaceAdjunction.suspension_subsingleton ⟨X, x⟩

/-- There is one pointed map out of a suspension. -/
theorem subsingleton_maps_out (X Y : SuspensionLoop.Pointed) :
    Subsingleton (PointedMap (sigmaPointed X) Y) := by
  refine ⟨fun f g => ?_⟩
  haveI := LoopSpaceAdjunction.suspension_subsingleton X
  apply PointedMap.ext
  funext x
  rw [Subsingleton.elim x (sigmaPointed X).pt, f.map_pt, g.map_pt]

/-- There is one pointed map into the loops given by equalities. -/
theorem subsingleton_maps_in (X Y : SuspensionLoop.Pointed) :
    Subsingleton (PointedMap X (omegaEqPointed Y)) := inferInstance

/-- Two pointed maps from `Bool` to the raw loops of a point: the second takes `false` to a loop
with one step. -/
noncomputable def boolToLoops (b : Bool) :
    PointedMap ⟨Bool, true⟩ (loopPointed ⟨Unit, ()⟩) where
  toFun x := if x = true ∨ b = true then Path.refl () else Path.stepChain rfl
  map_pt := if_pos (Or.inl rfl)

theorem boolToLoops_ne : boolToLoops true ≠ boolToLoops false := by
  intro h
  have h' := _root_.congrArg (fun f => (f.toFun false).steps.length) h
  simp [boolToLoops] at h'

/-- For raw loops there is no adjunction: there is one pointed map from the suspension of `Bool` to
the point, and there are several from `Bool` to the raw loops of the point. -/
theorem no_equiv_raw_loops :
    ¬ Nonempty (PathSimpleEquiv (PointedMap (sigmaPointed ⟨Bool, true⟩) ⟨Unit, ()⟩)
      (PointedMap ⟨Bool, true⟩ (loopPointed ⟨Unit, ()⟩))) := by
  rintro ⟨e⟩
  haveI := subsingleton_maps_out ⟨Bool, true⟩ ⟨Unit, ()⟩
  apply boolToLoops_ne
  rw [← (e.right_inv (boolToLoops true)).toEq, ← (e.right_inv (boolToLoops false)).toEq,
    Subsingleton.elim (e.invFun (boolToLoops true)) (e.invFun (boolToLoops false))]

end LoopSpaceSuspension
end Homotopy

end Path
end ComputationalPaths
