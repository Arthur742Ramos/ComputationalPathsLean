/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic

/-!
# Classes of compact surfaces

The classification theorem names every compact connected surface by its orientability,
its genus or number of crosscaps, and its number of boundary circles.  This file has
these names, their Euler characteristics and the connected sum on them.  No surfaces are
constructed here, the classification theorem is not proved, and no fundamental groups
are defined.  The presented group of the closed orientable surface of genus 2 is
`Genus2Surface.PiOne` in `Path/CompPath/SeifertVanKampenDerived.lean`.

## Key Results

- `SurfaceClass`, `surfaceEulerChar`: the classes and their Euler characteristics
- `SurfaceClass.eq_of_invariants`: orientability, boundary count and Euler
  characteristic determine the class
- `SurfaceClass.connectedSum`: the connected sum on classes, commutative and associative
  with the sphere as unit
- `surfaceEulerChar_connectedSum`: `χ(M # N) = χ(M) + χ(N) - 2`
- `torus_connectedSum_projectivePlane`: it is the sum of three projective planes
- `torus_kleinBottle_eulerChar`: the torus and the Klein bottle have the same Euler
  characteristic, but only one is orientable

## References

- Massey, "A Basic Course in Algebraic Topology", Chapter I
-/

namespace ComputationalPaths
namespace Path
namespace CompPath

/-- The classes of compact connected surfaces.  `orientable g b` has genus `g` and `b`
boundary circles.  `nonorientable k b` has `k` crosscaps and `b` boundary circles; it
stands for a surface only when `k` is at least one. -/
inductive SurfaceClass : Type
  | orientable (genus : Nat) (boundary : Nat)
  | nonorientable (crosscaps : Nat) (boundary : Nat)
  deriving DecidableEq

/-- Boundary component count of a surface class. -/
def SurfaceClass.boundary : SurfaceClass → Nat
  | orientable _ b => b
  | nonorientable _ b => b

/-- Flag for whether a surface class is orientable. -/
def SurfaceClass.isOrientable : SurfaceClass → Bool
  | orientable _ _ => true
  | nonorientable _ _ => false

/-- Euler characteristic from surface-classification data. -/
def surfaceEulerChar : SurfaceClass → Int
  | SurfaceClass.orientable genus boundary =>
      2 - (2 * Int.ofNat genus) - Int.ofNat boundary
  | SurfaceClass.nonorientable crosscaps boundary =>
      2 - Int.ofNat crosscaps - Int.ofNat boundary

theorem surfaceGroups_eulerChar_sphere :
    surfaceEulerChar (SurfaceClass.orientable 0 0) = 2 := by
  rfl

theorem surfaceGroups_eulerChar_torus :
    surfaceEulerChar (SurfaceClass.orientable 1 0) = 0 := by
  rfl

theorem surfaceGroups_eulerChar_genus_g (g : Nat) :
    surfaceEulerChar (SurfaceClass.orientable g 0) = 2 - 2 * Int.ofNat g := by
  simp [surfaceEulerChar]

/-- Two classes with the same orientability, boundary count and Euler characteristic are
equal. -/
theorem SurfaceClass.eq_of_invariants {M N : SurfaceClass}
    (ho : M.isOrientable = N.isOrientable) (hb : M.boundary = N.boundary)
    (he : surfaceEulerChar M = surfaceEulerChar N) : M = N := by
  cases M <;> cases N <;>
    simp [SurfaceClass.isOrientable, SurfaceClass.boundary, surfaceEulerChar] at * <;>
    omega

/-! ## Connected sums -/

/-- The connected sum on classes.  Genera add, and so do crosscaps and boundary counts;
next to a crosscap, a handle counts as two crosscaps. -/
def SurfaceClass.connectedSum : SurfaceClass → SurfaceClass → SurfaceClass
  | orientable g b, orientable h c => orientable (g + h) (b + c)
  | orientable g b, nonorientable l c => nonorientable (2 * g + l) (b + c)
  | nonorientable k b, orientable h c => nonorientable (k + 2 * h) (b + c)
  | nonorientable k b, nonorientable l c => nonorientable (k + l) (b + c)

/-- `χ(M # N) = χ(M) + χ(N) - 2`. -/
noncomputable def surfaceEulerChar_connectedSum (M N : SurfaceClass) :
    Path (surfaceEulerChar (M.connectedSum N))
      (surfaceEulerChar M + surfaceEulerChar N - 2) :=
  Path.stepChain (by
    cases M <;> cases N <;>
      simp only [SurfaceClass.connectedSum, surfaceEulerChar, Int.ofNat_eq_natCast] <;>
      omega)

theorem SurfaceClass.connectedSum_comm (M N : SurfaceClass) :
    M.connectedSum N = N.connectedSum M := by
  cases M <;> cases N <;> simp [SurfaceClass.connectedSum] <;> omega

theorem SurfaceClass.connectedSum_assoc (M N K : SurfaceClass) :
    (M.connectedSum N).connectedSum K = M.connectedSum (N.connectedSum K) := by
  cases M <;> cases N <;> cases K <;> simp [SurfaceClass.connectedSum] <;> omega

/-- The sphere is a unit for the connected sum. -/
theorem SurfaceClass.sphere_connectedSum (M : SurfaceClass) :
    (SurfaceClass.orientable 0 0).connectedSum M = M := by
  cases M <;> simp [SurfaceClass.connectedSum]

/-- The torus plus a projective plane is the sum of three projective planes. -/
theorem torus_connectedSum_projectivePlane :
    (SurfaceClass.orientable 1 0).connectedSum (SurfaceClass.nonorientable 1 0) =
      (SurfaceClass.nonorientable 1 0).connectedSum
        ((SurfaceClass.nonorientable 1 0).connectedSum (SurfaceClass.nonorientable 1 0)) := by
  decide

/-- The torus and the Klein bottle have the same Euler characteristic, but only the torus
is orientable. -/
theorem torus_kleinBottle_eulerChar :
    surfaceEulerChar (SurfaceClass.orientable 1 0) =
        surfaceEulerChar (SurfaceClass.nonorientable 2 0) ∧
      (SurfaceClass.orientable 1 0).isOrientable ≠
        (SurfaceClass.nonorientable 2 0).isOrientable := by
  decide

end CompPath
end Path
end ComputationalPaths
