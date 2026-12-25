/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.CompPath.CircleCompPath
import ComputationalPaths.Path.Homotopy.Loops
import ComputationalPaths.Path.Homotopy.FundamentalGroup
import ComputationalPaths.Path.Homotopy.Fibration
import ComputationalPaths.Path.Homotopy.LoopGroupAlgebra
import ComputationalPaths.Path.Algebra.GroupActionOps
import ComputationalPaths.Path.EquivariantPaths
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Free Loop Spaces

This module formalizes the free loop space LX, modeled as the mapping space
`Map(S1, X)` via the computational circle's universal property. We package the
evaluation fibration and relate free loops to conjugacy classes in PiOne.

## Key Results

- `MapS1`, `FreeLoopSpace`: maps from S1 to X as `(x, loop)` pairs
- `freeLoopEval`, `freeLoopEvalLift`: evaluation map and path lifting
- `freeLoopFiberSeq`: evaluation fibration `LoopSpace -> FreeLoopSpace -> X`
- `piOneConjClass`, `freeLoopConjClass`: conjugacy classes in PiOne and the
  induced map from free loops
- `freeLoopMap`, `freeLoopMap_id`, `freeLoopMap_comp`: `X ↦ LX` is a functor
- `freeLoopFiberSeq_functorial`: a map `X → Y` induces a map of evaluation fibrations

## Scope

Here `π₁(X, x)` consists of raw paths up to `RwEq`, and `RwEq` relates any two raw paths with the
same endpoints (`rweqAny`).  So this group has one element for every type (`PiOne.eq_id`).
Nontrivial fundamental groups come from presentations: see `PresentedFundamentalGroup.lean`.

## References

- HoTT Book, Chapter 2 (loop spaces and conjugation)
- May, "A Concise Course in Algebraic Topology", Chapter 8
-/

namespace ComputationalPaths
namespace Path
namespace FreeLoopSpace

open Algebra Fibration EquivariantPaths
open Homotopy

universe u

/-! ## Map(S1, X) and free loop space -/

/-- The computational circle S1. -/
abbrev S1 : Type u := CompPath.Circle

/-- Map(S1, X) modeled as a point with a loop (circle's universal property). -/
abbrev MapS1 (X : Type u) : Type u :=
  Sigma fun x : X => LoopSpace X x

/-- The free loop space LX. -/
abbrev FreeLoopSpace (X : Type u) : Type u :=
  MapS1 X

/-- Evaluation at the basepoint of S1. -/
abbrev freeLoopEval {X : Type u} : FreeLoopSpace X -> X :=
  Sigma.fst

/-- Constant free loop at a chosen basepoint. -/
noncomputable def freeLoopBase {X : Type u} (x0 : X) : FreeLoopSpace X :=
  Sigma.mk x0 (Path.refl x0)

@[simp] theorem freeLoopEval_base {X : Type u} (x0 : X) :
    freeLoopEval (X := X) (freeLoopBase x0) = x0 :=
  rfl

/-! ## Evaluation fibration -/

/-- Path lifting for the evaluation map. -/
noncomputable def freeLoopEvalLift {X : Type u} {x y : X}
    (p : Path x y) (l : LoopSpace X x) :
    Path (Sigma.mk x l : FreeLoopSpace X) (Sigma.mk y (Path.transport p l)) :=
  Fibration.liftPath (P := fun x => LoopSpace X x) p l

/-- The evaluation fibration `LoopSpace -> FreeLoopSpace -> X`. -/
noncomputable def freeLoopFiberSeq (X : Type u) (x0 : X) :
    FiberSeq (LoopSpace X x0) (FreeLoopSpace X) X :=
  canonicalFiberSeq (P := fun x => LoopSpace X x) x0 (Path.refl x0)

/-- The sequence from based loops to free loops to the base is exact. -/
noncomputable def freeLoopFiberSeq_exact (X : Type u) (x0 : X) :
    IsExactAt (freeLoopFiberSeq X x0) :=
  canonicalFiberSeq_exact (P := fun x => LoopSpace X x) x0 (Path.refl x0)

/-! ## Conjugacy classes in PiOne -/

/-- Conjugation action of PiOne on itself. -/
noncomputable abbrev piOneConjAction (X : Type u) (x0 : X) :
    Algebra.GroupAction (PiOne X x0)
      (Homotopy.LoopGroupAlgebra.loopGroupStructure X x0) (PiOne X x0) :=
  Algebra.GroupAction.conjugationAction
    (Homotopy.LoopGroupAlgebra.loopGroupStructure X x0)

/-- Conjugacy classes in PiOne(X, x0) as the orbit space. -/
abbrev piOneConjClass (X : Type u) (x0 : X) : Type u :=
  OrbitSpace (A := piOneConjAction X x0)

/-- The quotient map PiOne(X, x0) -> conjugacy classes. -/
noncomputable def piOneConjClassMap (X : Type u) (x0 : X) :
    PiOne X x0 -> piOneConjClass X x0 :=
  orbitMap (A := piOneConjAction X x0)

/-- Free loops map to conjugacy classes in their based fundamental group. -/
noncomputable def freeLoopConjClass {X : Type u} (l : FreeLoopSpace X) :
    piOneConjClass X l.1 :=
  piOneConjClassMap X l.1 (PiOne.ofLoop l.2)

@[simp] theorem freeLoopConjClass_conj {X : Type u} {x : X}
    (l : LoopSpace X x) (g : PiOne X x) :
    freeLoopConjClass (X := X) (Sigma.mk x l) =
      piOneConjClassMap X x (Homotopy.LoopGroupAlgebra.conj g (PiOne.ofLoop l)) := by
  exact
    (orbitMap_act (A := piOneConjAction X x) g (PiOne.ofLoop l))

/-! ## Deeper properties of the free loop space -/

/-- The free loop base is a section of the evaluation map. -/
theorem freeLoopBase_section {X : Type u} (x : X) :
    freeLoopEval (freeLoopBase x) = x := by
  rfl

/-- The map `LX → LY` induced by `f : X → Y`: apply `f` to the point and to the loop. -/
noncomputable def freeLoopMap {X Y : Type u} (f : X → Y) :
    FreeLoopSpace X → FreeLoopSpace Y :=
  fun l => ⟨f l.1, Path.congrArg f l.2⟩

/-- The identity induces the identity on free loops. -/
theorem freeLoopMap_id {X : Type u} (l : FreeLoopSpace X) :
    freeLoopMap (fun x : X => x) l = l := by
  obtain ⟨x, p⟩ := l
  exact _root_.congrArg (Sigma.mk x) (Path.congrArg_id p)

/-- A composite induces the composite on free loops. -/
theorem freeLoopMap_comp {X Y Z : Type u} (g : Y → Z) (f : X → Y) (l : FreeLoopSpace X) :
    freeLoopMap (fun x => g (f x)) l = freeLoopMap g (freeLoopMap f l) := by
  obtain ⟨x, p⟩ := l
  exact _root_.congrArg (Sigma.mk (g (f x))) (Path.congrArg_comp g f p)

/-- **Functoriality of the evaluation fibration.**  The map `LX → LY` induced by `f`
lies over `f`, and on the fiber over `x₀` it is `Ω(X, x₀) → Ω(Y, f x₀)`,
`l ↦ congrArg f l`. -/
theorem freeLoopFiberSeq_functorial {X Y : Type u} (f : X → Y) (x₀ : X) :
    (∀ l : FreeLoopSpace X, freeLoopEval (freeLoopMap f l) = f (freeLoopEval l)) ∧
    (∀ l : LoopSpace X x₀,
      freeLoopMap f ((freeLoopFiberSeq X x₀).incl l) =
        (freeLoopFiberSeq Y (f x₀)).incl (Path.congrArg f l)) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-! ## Summary

We defined Map(S1, X) and the free loop space as pairs of points and loops,
recorded the evaluation fibration via the canonical fiber sequence, and linked
free loops to conjugacy classes in the fundamental group through the orbit map.
-/

end FreeLoopSpace
end Path
end ComputationalPaths
