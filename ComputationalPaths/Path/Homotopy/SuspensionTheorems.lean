/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.SuspensionLoop
import ComputationalPaths.Path.Homotopy.FreudenthalSuspension
import ComputationalPaths.Path.Rewrite.TraceCollapse

/-!
# Suspension Theorems (Path-based)

This module records additional suspension lemmas using the computational-path
`Path` equality: which functions there are on a suspension, meridian cancellation,
and the base loop appearing in the Freudenthal preview.

## Key Results

- `extends_poles_iff`: a function on the suspension of `X` with given values at the
  poles exists exactly when the values are equal or `X` is empty
- `suspension_hom_ext`: it is determined by these values
- `nonempty_path_poles_iff`: the poles are joined by a path exactly when `X` has a point
- `merid_cancel_right`: meridian followed by its inverse reduces to refl (north)
- `merid_cancel_left`: inverse meridian followed by meridian reduces to refl (south)
- `suspBaseLoop_rweq_refl`: the Freudenthal base loop reduces to refl
- `suspensionMap_rweq_refl`: the suspension of a loop is rewrite equivalent to refl

## References

- HoTT Book, Chapter 8 (Suspension)
- `SuspensionLoop` and `FreudenthalSuspension`
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace SuspensionTheorems

open SuspensionLoop
open FreudenthalSuspension

universe u v

variable {X : Type u}

/-! ## Functions on a suspension

These results depend on `X`: every point of `X` gives a meridian, which forces a
function to take the same value at both poles. -/

/-- There is a function on the suspension of `X` with the values `n` and `s` at the
poles exactly when `n = s` holds as soon as `X` has a point. -/
theorem extends_poles_iff {P : Type v} (n s : P) :
    (∃ h : Suspension X → P, h Suspension.north = n ∧ h Suspension.south = s) ↔
      (Nonempty X → n = s) := by
  constructor
  · rintro ⟨h, hn, hs⟩ ⟨x⟩
    rw [← hn, ← hs, (Suspension.merid x).toEq]
  · intro H
    exact ⟨Quot.lift (Sum.elim (fun _ => n) (fun _ => s)) (by
      rintro _ _ ⟨x⟩
      exact H ⟨x⟩), rfl, rfl⟩

/-- A function on the suspension is determined by its values at the poles. -/
theorem suspension_hom_ext {P : Type v} {h h' : Suspension X → P}
    (hn : h Suspension.north = h' Suspension.north)
    (hs : h Suspension.south = h' Suspension.south) : h = h' := by
  funext z
  induction z using Quot.ind with
  | mk z =>
    rcases z with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · exact hn
    · exact hs

/-- The poles are joined by a path exactly when `X` has a point. -/
theorem nonempty_path_poles_iff :
    Nonempty (Path (Suspension.north (X := X)) Suspension.south) ↔ Nonempty X := by
  constructor
  · rintro ⟨p⟩
    refine Classical.byContradiction fun hX => ?_
    obtain ⟨h, hn, hs⟩ := (extends_poles_iff (X := X) true false).mpr fun hx => absurd hx hX
    exact Bool.noConfusion (hn.symm.trans ((_root_.congrArg h p.toEq).trans hs))
  · rintro ⟨x⟩
    exact ⟨Suspension.merid x⟩

/-! ## Meridian cancellation -/

/-- Meridian followed by its inverse is rewrite-equivalent to refl at the north pole. -/
noncomputable def merid_cancel_right (x : X) :
    RwEq
      (Path.trans (Suspension.merid (X := X) x)
        (Path.symm (Suspension.merid (X := X) x)))
      (Path.refl (Suspension.north (X := X))) := by
  simpa using rweq_cmpA_inv_right (Suspension.merid (X := X) x)

/-- Inverse meridian followed by meridian is rewrite-equivalent to refl at the south pole. -/
noncomputable def merid_cancel_left (x : X) :
    RwEq
      (Path.trans (Path.symm (Suspension.merid (X := X) x))
        (Suspension.merid (X := X) x))
      (Path.refl (Suspension.south (X := X))) := by
  simpa using rweq_cmpA_inv_left (Suspension.merid (X := X) x)

/-! ## Base loop consequences -/

/-- The Freudenthal base loop reduces to the reflexive path at the north pole. -/
noncomputable def suspBaseLoop_rweq_refl (x0 : X) :
    RwEq (suspBaseLoop (X := X) x0)
      (Path.refl (Suspension.north (X := X))) := by
  simpa [suspBaseLoop, sigmaLoop] using merid_cancel_right (X := X) x0

/-- The suspension of every loop is rewrite equivalent to the reflexive loop, as any
loop of the loop space is.  As paths they differ: see
`FreudenthalSuspension.suspensionMap_eq_refl_iff`. -/
noncomputable def suspensionMap_rweq_refl (x0 : X) (l : LoopSpace X x0) :
    RwEq (suspensionMap (X := X) x0 l)
      (Path.refl (suspBaseLoop (X := X) x0)) :=
  QuotientPathInduction.rweqAny _ _

end SuspensionTheorems
end Homotopy
end Path
end ComputationalPaths
