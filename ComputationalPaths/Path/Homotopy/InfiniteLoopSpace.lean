/-
# Infinite Loop Spaces

This module formalizes infinite loop spaces in the computational paths
framework. We define spectrum objects, Omega-spectra with Path-based structure
maps, connective covers, and infinite loop space machines.

## Key Results

- `InfiniteLoopSpace`: a type with compatible n-fold deloopings for all n
- `SpectrumObject`: spectrum with Path-based adjoint structure maps
- `ConnectiveCover`: connective cover of a spectrum
- `InfiniteLoopSpaceMachine`: machine producing spectra from categorical input
- `omegaInfiniteFromSpectrum`: extract infinite loop space from a spectrum

- `InfLoopSpace.IsStrict`: the structure maps are bijections onto the raw loops
- `natInfLoop_isStrict`: the natural numbers are a strict example
- `InfLoopSpace.IsStrict.infinite`: a strict infinite loop space has infinitely many elements
- `trivialInfLoop_not_isStrict`: the point is not one

An `InfLoopSpace` only asks for pointed maps into the loops, so the constant maps make every pointed
type one (`constantSpectrumObject`). The condition that carries information is `IsStrict`. It is
about raw loops, which are lists of steps, and not about loops up to rewriting.

## References

- May, "The Geometry of Iterated Loop Spaces"
- Adams, "Infinite Loop Spaces"
- Segal, "Categories and cohomology theories"
-/

import ComputationalPaths.Path.Homotopy.OmegaSpectrum
import ComputationalPaths.Path.Homotopy.SuspensionLoop
import ComputationalPaths.Path.Homotopy.Loops
import ComputationalPaths.Path.Homotopy.SpectrumTheory
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Logic.Equiv.List

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace InfiniteLoopSpace

open SuspensionLoop

universe u

/-! ## Iterated loop spaces -/

/-- Iterated loop space Ω^n(X, pt). -/
noncomputable def iteratedLoop (n : Nat) (X : Pointed) : Pointed :=
  Nat.recOn n X (fun _ acc => loopPointed acc)

/-- Iterated loop space unfolding: Ω^{n+1} X = Ω(Ω^n X). -/
theorem iteratedLoop_succ (n : Nat) (X : Pointed) :
    iteratedLoop (n + 1) X = loopPointed (iteratedLoop n X) := rfl

/-- The basepoint of Ω^n X is the n-fold reflexivity path. -/
noncomputable def iteratedLoop_pt (n : Nat) (X : Pointed) :
    (iteratedLoop n X).carrier :=
  (iteratedLoop n X).pt

/-! ## Infinite loop spaces -/

/-- A pointed type with a delooping at every level, and maps from each into the loops of the next.
The maps can be constant; see `IsStrict` for the condition that they are bijections. -/
structure InfLoopSpace.{u_1} where
  /-- The underlying pointed type. -/
  space : Pointed.{u_1}
  /-- The n-th delooping B^n(space). -/
  delooping : Nat → Pointed
  /-- Level 0 is the space itself. -/
  level_zero : delooping 0 = space
  /-- The loop space of level (n+1) maps into level n. -/
  structureMap : (n : Nat) →
    PointedMap (delooping n) (loopPointed (delooping (n + 1)))

/-- The trivial infinite loop space: a single point. -/
noncomputable def trivialInfLoop : InfLoopSpace where
  space := { carrier := Unit, pt := () }
  delooping := fun _ => { carrier := Unit, pt := () }
  level_zero := rfl
  structureMap := fun _ =>
    { toFun := fun _ => Path.refl ()
      map_pt := rfl }

/-! ## Spectrum objects -/

/-- A spectrum object with adjoint structure maps using Path. -/
structure SpectrumObject.{u_1} where
  /-- The levelwise pointed types. -/
  level : Nat → Pointed.{u_1}
  /-- Adjoint structure maps: level n → Ω(level (n+1)). -/
  adjointMap : (n : Nat) →
    PointedMap (level n) (loopPointed (level (n + 1)))

/-- Convert an OmegaSpectrum to a SpectrumObject. -/
noncomputable def SpectrumObject.ofOmega (E : Homotopy.OmegaSpectrum) : SpectrumObject where
  level := E.level
  adjointMap := E.structureMap
/-- The zeroth space of a spectrum is an infinite loop space. -/
noncomputable def omegaInfiniteFromSpectrum (E : SpectrumObject) : InfLoopSpace where
  space := E.level 0
  delooping := E.level
  level_zero := rfl
  structureMap := E.adjointMap

/-- Constant spectrum: every level is the same pointed type. -/
noncomputable def constantSpectrumObject (X : Pointed) : SpectrumObject where
  level := fun _ => X
  adjointMap := fun _ =>
    { toFun := fun _ => Path.refl X.pt
      map_pt := rfl }

/-! ## Connective covers -/

/-- A connective cover of a spectrum: a spectrum E' with a map to E
    such that π_n(E') = 0 for n < 0 (modeled as the spectrum itself
    for non-negative levels). -/
structure ConnectiveCover.{u_1, u_2} (E : SpectrumObject.{u_1}) where
  /-- The connective spectrum. -/
  cover : SpectrumObject.{u_2}
  /-- Map from the cover to the original spectrum. -/
  map : (n : Nat) → PointedMap (cover.level n) (E.level n)

/-- Trivial connective cover: the spectrum itself. -/
noncomputable def ConnectiveCover.trivial (E : SpectrumObject) : ConnectiveCover E where
  cover := E
  map := fun n => PointedMap.id (E.level n)

/-! ## Infinite loop space machines -/

/-- Input data for an infinite loop space machine:
    a sequence of pointed types with structure. -/
structure MachineInput.{u_1} where
  /-- Input pointed types at each level. -/
  input : Nat → Pointed.{u_1}
  /-- Compatibility maps between levels. -/
  compat : (n : Nat) → PointedMap (input n) (input (n + 1))

/-- An infinite loop space machine: a functor from structured input
    to spectra. -/
structure InfLoopMachine.{u_1, u_2} where
  /-- Apply the machine to input data. -/
  apply : MachineInput.{u_1} → SpectrumObject.{u_2}
  /-- The machine preserves the zeroth level up to a pointed map. -/
  level_zero_map : (inp : MachineInput) →
    PointedMap (inp.input 0) ((apply inp).level 0)

/-- The trivial infinite loop space machine: sends everything to the
    constant spectrum. -/
noncomputable def trivialMachine : InfLoopMachine where
  apply := fun inp => constantSpectrumObject (inp.input 0)
  level_zero_map := fun inp => PointedMap.id (inp.input 0)

/-! ## Shift and truncation -/

/-- Shift a spectrum object by k levels. -/
noncomputable def SpectrumObject.shift (E : SpectrumObject) (k : Nat) : SpectrumObject where
  level := fun n => E.level (n + k)
  adjointMap := fun n =>
    have h : n + k + 1 = n + 1 + k := by omega
    h ▸ E.adjointMap (n + k)

/-- The underlying infinite loop space of a shifted spectrum. -/
noncomputable def shiftedInfLoop (E : SpectrumObject) (k : Nat) : InfLoopSpace :=
  omegaInfiniteFromSpectrum (E.shift k)

/-- Two spectra are equivalent if there are levelwise pointed equivalences. -/
structure SpectrumEquiv (E F : SpectrumObject) where
  /-- Forward maps at each level. -/
  toMap : (n : Nat) → PointedMap (E.level n) (F.level n)
  /-- Inverse maps at each level. -/
  invMap : (n : Nat) → PointedMap (F.level n) (E.level n)
  /-- Left inverse at each level. -/
  left_inv : ∀ n x, (invMap n).toFun ((toMap n).toFun x) = x
  /-- Right inverse at each level. -/
  right_inv : ∀ n y, (toMap n).toFun ((invMap n).toFun y) = y

/-- Identity spectrum equivalence. -/
noncomputable def SpectrumEquiv.refl (E : SpectrumObject) : SpectrumEquiv E E where
  toMap := fun n => PointedMap.id (E.level n)
  invMap := fun n => PointedMap.id (E.level n)
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl

















/-! ## Strict infinite loop spaces -/

/-- Each delooping is in bijection with the raw loops of the next one. -/
def InfLoopSpace.IsStrict (E : InfLoopSpace) : Prop :=
  ∀ n, Function.Bijective (E.structureMap n).toFun

/-- A raw loop for each list of points. -/
noncomputable def loopOfList {A : Type u} (a : A) (l : List A) : LoopSpace A a :=
  Path.mk (l.map fun x => Step.mk x x rfl) rfl

theorem loopOfList_bijective {A : Type u} (a : A) : Function.Bijective (loopOfList a) := by
  constructor
  · intro l₁ l₂ h
    have h' := _root_.congrArg (fun p : Path a a => p.steps.map Step.src) h
    simpa [loopOfList, Function.comp_def] using h'
  · intro p
    refine ⟨p.steps.map Step.src, ?_⟩
    have : ((p.steps.map Step.src).map fun x => Step.mk x x rfl) = p.steps := by
      rw [List.map_map]
      refine (List.map_congr_left fun s _ => ?_).trans (List.map_id _)
      cases s with
      | mk x y h =>
          cases h
          rfl
    cases p
    simp only [loopOfList, this]

/-- The natural numbers as an infinite loop space: a number codes a list of numbers, and that is
a raw loop. -/
noncomputable def natInfLoop : InfLoopSpace where
  space := { carrier := Nat, pt := 0 }
  delooping := fun _ => { carrier := Nat, pt := 0 }
  level_zero := rfl
  structureMap := fun _ =>
    { toFun := fun n => loopOfList 0 (Denumerable.ofNat (List Nat) n)
      map_pt := by
        rw [Denumerable.list_ofNat_zero]
        rfl }

/-- The natural numbers are a strict infinite loop space. -/
theorem natInfLoop_isStrict : natInfLoop.IsStrict := fun _ =>
  (loopOfList_bijective 0).comp (Denumerable.eqv (List Nat)).symm.bijective

/-- A strict infinite loop space has infinitely many elements. -/
theorem InfLoopSpace.IsStrict.infinite {E : InfLoopSpace} (h : E.IsStrict) :
    Infinite E.space.carrier := by
  have hl : Infinite (LoopSpace (E.delooping 1).carrier (E.delooping 1).pt) :=
    haveI : Nonempty (E.delooping 1).carrier := ⟨(E.delooping 1).pt⟩
    Infinite.of_injective _ (loopOfList_bijective (E.delooping 1).pt).1
  rw [← E.level_zero]
  exact (Equiv.ofBijective _ (h 0)).infinite_iff.2 hl

/-- The point is an infinite loop space only in the weak sense. -/
theorem trivialInfLoop_not_isStrict : ¬ trivialInfLoop.IsStrict := fun h =>
  haveI : Infinite Unit := h.infinite
  not_finite Unit

/-- Under a strict structure map every loop is the image of a point. -/
noncomputable def InfLoopSpace.IsStrict.deloop {E : InfLoopSpace} (h : E.IsStrict) (n : Nat)
    (l : LoopSpace (E.delooping (n + 1)).carrier (E.delooping (n + 1)).pt) :
    (E.delooping n).carrier :=
  Classical.choose ((h n).2 l)

/-- The structure map takes the delooped point back to the loop. -/
noncomputable def InfLoopSpace.IsStrict.deloop_spec {E : InfLoopSpace} (h : E.IsStrict) (n : Nat)
    (l : LoopSpace (E.delooping (n + 1)).carrier (E.delooping (n + 1)).pt) :
    Path ((E.structureMap n).toFun (h.deloop n l)) l :=
  Path.stepChain (Classical.choose_spec ((h n).2 l))

/-! ## Summary -/

end InfiniteLoopSpace
end Homotopy

end Path
end ComputationalPaths
