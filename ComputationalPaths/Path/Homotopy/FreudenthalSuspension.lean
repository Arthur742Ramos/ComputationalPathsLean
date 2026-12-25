/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import ComputationalPaths.Path.Homotopy.Loops
import ComputationalPaths.Path.Homotopy.SuspensionLoop

/-!
# A raw-path approximation of the Freudenthal suspension map

This module defines a map on raw paths that has the shape of the suspension map in
the Freudenthal suspension theorem: it applies `x ↦ merid x · (merid x0)⁻¹` along a
loop.  It is not the topological map.  A path of the pushout `Suspension X` only
records its ends, so the meridians of all points are the same path, and the image of
a loop retains only its number of steps (`sigmaLoop_const`, `suspensionMap_eq_iff`).
The Freudenthal theorem, which says in which range the topological map is an
isomorphism, is neither stated nor proved here.

## Key Results

- `sigmaLoop`: the loop of a point in the suspension
- `suspBaseLoop`: the loop of the basepoint
- `suspensionMap`: the map from raw loops in `X` to raw loops in the loop space of
  the suspension, given by the action of `sigmaLoop` on paths
- `suspensionMap_trans`, `suspensionMap_symm`: it respects composition and inverses
- `suspensionMap_eq_refl_iff`: only loops without steps go to the reflexive loop
- `suspensionMap_eq_iff`: two loops have the same image exactly when they have the
  same number of steps
- `freudenthalPreview`: packaged data with the basepoint law

## References

- HoTT Book, Chapter 8 (Freudenthal suspension theorem)
- May, "A Concise Course in Algebraic Topology", Chapter 9
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace FreudenthalSuspension

open SuspensionLoop

universe u

/-! ## Suspension loops -/

variable {X : Type u}

/-- The loop of a point `x`: up along the meridian of `x` and back along the one of
the basepoint. -/
noncomputable def sigmaLoop (x0 x : X) :
    LoopSpace (Suspension X) (Suspension.north (X := X)) :=
  Path.trans (Suspension.merid (X := X) x) (Path.symm (Suspension.merid (X := X) x0))

/-- The loop of the basepoint. -/
noncomputable def suspBaseLoop (x0 : X) :
    LoopSpace (Suspension X) (Suspension.north (X := X)) :=
  sigmaLoop x0 x0

/-- The suspension map on raw loops.  It sends a loop `p` in `X` to the loop
`x ↦ sigmaLoop x0 x` along `p`, which is a loop in the loop space of the
suspension.  It only approximates the topological suspension map: the image depends
on the number of steps of `p` alone, by `suspensionMap_eq_iff`. -/
noncomputable def suspensionMap (x0 : X) (p : LoopSpace X x0) :
    LoopSpace (LoopSpace (Suspension X) (Suspension.north (X := X))) (suspBaseLoop x0) :=
  Path.congrArg (sigmaLoop x0) p

/-! ## Structural properties -/

/-- The reflexive loop goes to the reflexive loop. -/
noncomputable def suspensionMap_basepoint (x0 : X) :
    Path (suspensionMap x0 (Path.refl x0)) (Path.refl (suspBaseLoop x0)) :=
  Path.stepChain rfl

/-- The suspension map respects composition. -/
noncomputable def suspensionMap_trans (x0 : X) (p q : LoopSpace X x0) :
    Path (suspensionMap x0 (Path.trans p q))
      (Path.trans (suspensionMap x0 p) (suspensionMap x0 q)) :=
  Path.stepChain (Path.congrArg_trans (sigmaLoop x0) p q)

/-- The suspension map respects inverses. -/
noncomputable def suspensionMap_symm (x0 : X) (p : LoopSpace X x0) :
    Path (suspensionMap x0 (Path.symm p)) (Path.symm (suspensionMap x0 p)) :=
  Path.stepChain (Path.congrArg_symm (sigmaLoop x0) p)

/-- The suspension map keeps the number of steps. -/
theorem suspensionMap_length (x0 : X) (p : LoopSpace X x0) :
    (suspensionMap x0 p).steps.length = p.steps.length := by
  simp [suspensionMap]

/-- Only a loop without steps goes to the reflexive loop. -/
theorem suspensionMap_eq_refl_iff (x0 : X) (p : LoopSpace X x0) :
    suspensionMap x0 p = Path.refl (suspBaseLoop x0) ↔ p.steps = [] := by
  constructor
  · intro h
    have h' := _root_.congrArg (fun l => l.steps.length) h
    simp only [suspensionMap_length] at h'
    exact List.length_eq_zero_iff.mp h'
  · intro h
    obtain ⟨steps, proof⟩ := p
    simp only at h
    subst h
    rfl

/-- The meridians of all points are the same path of `Suspension X`, because a path
of the pushout only records its ends.  So `sigmaLoop` is a constant function. -/
theorem sigmaLoop_const (x0 x y : X) : sigmaLoop x0 x = sigmaLoop x0 y := rfl

/-- It follows that the image of a loop depends on its number of steps only: the map
forgets which points of `X` a loop records. -/
theorem suspensionMap_eq_iff (x0 : X) (p q : LoopSpace X x0) :
    suspensionMap x0 p = suspensionMap x0 q ↔ p.steps.length = q.steps.length := by
  constructor
  · intro h
    rw [← suspensionMap_length x0 p, ← suspensionMap_length x0 q, h]
  · intro h
    obtain ⟨s, hs⟩ := p
    obtain ⟨t, ht⟩ := q
    simp only at h
    have key : ∀ l : List (ComputationalPaths.Step X),
        l.map (Step.map (sigmaLoop x0)) =
          List.replicate l.length ⟨suspBaseLoop x0, suspBaseLoop x0, rfl⟩ := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.map_cons, ih]
        rfl
    have h' : s.map (Step.map (sigmaLoop x0)) = t.map (Step.map (sigmaLoop x0)) := by
      rw [key, key, h]
    show (Path.mk _ _ : Path (sigmaLoop x0 x0) (sigmaLoop x0 x0)) = Path.mk _ _
    simp only [h']

/-! ## Freudenthal preview data -/

/-- A map with the type of the suspension map that sends the reflexive loop to the
reflexive loop.  It does not state in which range such a map is an isomorphism. -/
structure FreudenthalPreview (X : SuspensionLoop.Pointed) where
  toFun :
    LoopSpace X.carrier X.pt →
      LoopSpace (LoopSpace (Suspension X.carrier) (Suspension.north (X := X.carrier)))
        (suspBaseLoop (X := X.carrier) X.pt)
  /-- The reflexive loop goes to the reflexive loop. -/
  basepoint :
    Path (toFun (Path.refl X.pt)) (Path.refl (suspBaseLoop (X := X.carrier) X.pt))

/-- The suspension map as preview data. -/
noncomputable def freudenthalPreview (X : SuspensionLoop.Pointed) : FreudenthalPreview X :=
  { toFun := suspensionMap (X := X.carrier) X.pt
    basepoint := suspensionMap_basepoint (X := X.carrier) X.pt }

/-! ## Summary

- `sigmaLoop` is the loop of a point, and `suspBaseLoop` the one of the basepoint.
- `suspensionMap` is the action of `sigmaLoop` on raw loops. It respects composition
  and inverses, and retains only the number of steps of a loop, so it is not the
  topological suspension map.
- `FreudenthalPreview` packages the map with its basepoint law. -/

end FreudenthalSuspension
end Homotopy
end Path
end ComputationalPaths
