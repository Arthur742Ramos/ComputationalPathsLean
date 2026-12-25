/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# Cyclic homology

Cyclic homology comes from a mixed complex: groups with a boundary `b` of degree -1 and a
map `B` of degree 1 whose squares and anticommutator are zero. The Hochschild boundary of
a ring in low degrees is `b (x ⊗ y) = x y - y x`, so homology in degree 0 is the ring
modulo commutators and its dual are the traces.

## Key Results

- `CyclicHomologyPathData.totalPath`: `b + B` squares to zero on the total complex
- `hochschildPath`: the boundary of a boundary is zero, and `cyclic_term_needed`: it isn't without
  the cyclic term
- `trace_boundary`: a trace vanishes on boundaries
- `derivationCocyclePath` and `derivationCyclicPath`: a trace and a derivation that it annihilates
  give the cyclic cocycle `τ (x δy)`
- `matrix_commutator`: the unit matrices have a commutator that isn't zero

## References

- Connes, "Noncommutative Geometry", Chapter 3
- Loday, "Cyclic Homology"
-/

namespace ComputationalPaths
namespace NCG
namespace CyclicHomologyPaths

open Path

universe u v

/-- A mixed complex. -/
structure CyclicHomologyPathData (C : Nat → Type u) [∀ n, AddCommGroup (C n)] where
  /-- The Hochschild boundary. -/
  b : ∀ n, C (n + 1) →+ C n
  /-- The map of Connes. -/
  B : ∀ n, C n →+ C (n + 1)
  bSqZeroPath : ∀ n (x : C (n + 2)), Path (b n (b (n + 1) x)) 0
  BSqZeroPath : ∀ n (x : C n), Path (B (n + 1) (B n x)) 0
  /-- In degree 0 there is no boundary, so `b B` is zero. -/
  mixedZeroPath : ∀ x : C 0, Path (b 0 (B 0 x)) 0
  mixedPath : ∀ n (x : C (n + 1)), Path (b (n + 1) (B (n + 1) x) + B n (b n x)) 0

namespace CyclicHomologyPathData

variable {C : Nat → Type u} [∀ n, AddCommGroup (C n)] (H : CyclicHomologyPathData C)

/-- On two columns of the total complex the boundary sends `(x, y)` to `(b x + B y, b y)`. The first
component of its square is zero. -/
noncomputable def totalPath (n : Nat) (x : C (n + 3)) (y : C (n + 1)) :
    Path (H.b (n + 1) (H.b (n + 2) x + H.B (n + 1) y) + H.B n (H.b n y)) 0 :=
  Path.stepChain (by
    rw [map_add, (H.bSqZeroPath _ _).toEq, zero_add, (H.mixedPath _ _).toEq])

end CyclicHomologyPathData

/-! ## The Hochschild boundary of a ring -/

section Ring

variable {R : Type u} [Ring R]

/-- The boundary in degree 1: the commutator. -/
def hochschild1 (x y : R) : R := x * y - y * x

/-- The boundary in degree 2, followed by the boundary in degree 1, is zero. -/
noncomputable def hochschildPath (x y z : R) :
    Path (hochschild1 (x * y) z - hochschild1 x (y * z) + hochschild1 (z * x) y) 0 :=
  Path.stepChain (by
    unfold hochschild1
    noncomm_ring)

/-- The cycle `1 ⊗ x + x ⊗ 1`, which is the image of `x` under the map `B` of Connes. -/
noncomputable def connesPath (x : R) : Path (hochschild1 1 x + hochschild1 x 1) 0 :=
  Path.stepChain (by
    unfold hochschild1
    noncomm_ring)

variable {A : Type v} [AddCommGroup A]

/-- An additive map vanishes on all commutators exactly if it is a trace. -/
theorem trace_boundary (t : R →+ A) :
    (∀ x y, t (hochschild1 x y) = 0) ↔ ∀ x y, t (x * y) = t (y * x) := by
  unfold hochschild1
  simp only [map_sub, sub_eq_zero]

variable (t : R →+ A) (ht : ∀ x y, t (x * y) = t (y * x)) (d : R →+ R)
  (hd : ∀ x y, d (x * y) = d x * y + x * d y)

include ht hd in
/-- For a trace `t` and a derivation `d` the map `(x, y) ↦ t (x dy)` is a Hochschild cocycle. -/
noncomputable def derivationCocyclePath (x y z : R) :
    Path (t (x * y * d z) - t (x * d (y * z)) + t (z * x * d y)) 0 :=
  Path.stepChain (by
    rw [hd, mul_add, map_add, ← mul_assoc, ← mul_assoc, ht (x * d y) z, ← mul_assoc]
    abel)

include ht hd in
/-- If `t` is zero on the image of `d`, the cocycle is cyclic: it changes its sign when the
variables are exchanged. -/
noncomputable def derivationCyclicPath (h : ∀ x, t (d x) = 0) (x y : R) :
    Path (t (x * d y)) (-t (y * d x)) :=
  Path.stepChain (by
    have h1 := h (x * y)
    rw [hd, map_add, ht (d x) y] at h1
    exact eq_neg_of_add_eq_zero_right h1)

end Ring

/-! ## Matrices -/

/-- The matrix `E₁₂`. -/
def e12 : Matrix (Fin 2) (Fin 2) Int := !![0, 1; 0, 0]

/-- The matrix `E₂₁`. -/
def e21 : Matrix (Fin 2) (Fin 2) Int := !![0, 0; 1, 0]

/-- The commutator of the unit matrices `E₁₂` and `E₂₁` isn't zero. -/
theorem matrix_commutator : hochschild1 e12 e21 = !![1, 0; 0, -1] ∧ hochschild1 e12 e21 ≠ 0 := by
  decide

/-- Without the cyclic term `z x ⊗ y` the boundary of a boundary isn't zero. -/
theorem cyclic_term_needed :
    hochschild1 (e12 * e12) e21 - hochschild1 e12 (e12 * e21) ≠ 0 := by
  decide

/-- The entry in the first row and column isn't a trace. -/
theorem entry_not_trace : (e12 * e21) 0 0 ≠ (e21 * e12) 0 0 := by
  decide

end CyclicHomologyPaths
end NCG
end ComputationalPaths
