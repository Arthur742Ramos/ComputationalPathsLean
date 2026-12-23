import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Floer.FloerComplex
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Ring

/-!
# Floer theory paths: graded paths

This module enriches Floer complexes with grading data and explicit
computational paths for degree behavior. Degree transport and shift
compatibility are represented with `Path`, normalized by `Path.Step`,
and compared by `RwEq`.

The differential lowers the degree by one where it isn't zero. Without this restriction the
law would hold for zero too and bound all degrees by 2 (`unrestricted_law_bound`).

## Key Results

- `cancellingPairs`: a model with generators in all degrees
- `differential_of_grading_zero`: the differential vanishes on degree 0
- `eulerChar_cancel`: a pair of generators in consecutive degrees doesn't change the Euler
  characteristic, and `eulerChar_same_degree`: a pair in the same degree does
-/

namespace ComputationalPaths
namespace Floer
namespace GradedPaths

open Path
open FloerComplex

universe u

/-- Domain-specific rewrite tags for grading coherence moves. -/
inductive GradedStep : Type
  | differentialDegree
  | continuationDegree
  | shiftDegree
  | shiftCommutes
  | continuationShift

/-- Graded refinement of a Floer complex with explicit computational paths. -/
structure GradedFloerPathData (Gen : Type u) where
  complex : FloerComplexPathData Gen
  grading : Gen → Nat
  shift : Gen → Gen
  differentialDegreePath :
    ∀ x : Gen, complex.differential x ≠ complex.zero →
      Path (grading (complex.differential x) + 1) (grading x)
  continuationDegreePath :
    ∀ x : Gen, Path (grading (complex.continuation x)) (grading x)
  shiftDegreePath :
    ∀ x : Gen, Path (grading (shift x)) (grading x)
  shiftCommutesPath :
    ∀ x : Gen, Path (shift (complex.differential x)) (complex.differential (shift x))

namespace GradedFloerPathData

variable {Gen : Type u} (G : GradedFloerPathData Gen)

/-- Grading path for shifting continuation images. -/
noncomputable def continuationShiftPath (x : Gen) :
    Path
      (G.grading (G.shift (G.complex.continuation x)))
      (G.grading (G.complex.continuation x)) :=
  G.shiftDegreePath (G.complex.continuation x)

/-- Step witness: right-unit normalization for differential degree behavior. -/
noncomputable def differentialDegree_step (x : Gen)
    (hx : G.complex.differential x ≠ G.complex.zero) :
    Path.Step
      (Path.trans (G.differentialDegreePath x hx) (Path.refl (G.grading x)))
      (G.differentialDegreePath x hx) :=
  Path.Step.trans_refl_right (G.differentialDegreePath x hx)

noncomputable def differentialDegree_rweq (x : Gen)
    (hx : G.complex.differential x ≠ G.complex.zero) :
    RwEq
      (Path.trans (G.differentialDegreePath x hx) (Path.refl (G.grading x)))
      (G.differentialDegreePath x hx) :=
  rweq_of_step (G.differentialDegree_step x hx)

/-- The differential of a generator of degree 0 is zero. -/
theorem differential_of_grading_zero {x : Gen} (hx : G.grading x = 0) :
    ¬ G.complex.differential x ≠ G.complex.zero := fun h =>
  absurd ((G.differentialDegreePath x h).toEq.trans hx) (Nat.succ_ne_zero _)

/-- Step witness: right-unit normalization for continuation degree behavior. -/
noncomputable def continuationDegree_step (x : Gen) :
    Path.Step
      (Path.trans (G.continuationDegreePath x) (Path.refl (G.grading x)))
      (G.continuationDegreePath x) :=
  Path.Step.trans_refl_right (G.continuationDegreePath x)

noncomputable def continuationDegree_rweq (x : Gen) :
    RwEq
      (Path.trans (G.continuationDegreePath x) (Path.refl (G.grading x)))
      (G.continuationDegreePath x) :=
  rweq_of_step (G.continuationDegree_step x)

/-- Step witness: left-unit normalization for shift degree behavior. -/
noncomputable def shiftDegree_step (x : Gen) :
    Path.Step
      (Path.trans (Path.refl (G.grading (G.shift x))) (G.shiftDegreePath x))
      (G.shiftDegreePath x) :=
  Path.Step.trans_refl_left (G.shiftDegreePath x)

noncomputable def shiftDegree_rweq (x : Gen) :
    RwEq
      (Path.trans (Path.refl (G.grading (G.shift x))) (G.shiftDegreePath x))
      (G.shiftDegreePath x) :=
  rweq_of_step (G.shiftDegree_step x)

/-- Step witness: right-unit normalization for shift/differential compatibility. -/
noncomputable def shiftCommutes_step (x : Gen) :
    Path.Step
      (Path.trans (G.shiftCommutesPath x) (Path.refl (G.complex.differential (G.shift x))))
      (G.shiftCommutesPath x) :=
  Path.Step.trans_refl_right (G.shiftCommutesPath x)

noncomputable def shiftCommutes_rweq (x : Gen) :
    RwEq
      (Path.trans (G.shiftCommutesPath x) (Path.refl (G.complex.differential (G.shift x))))
      (G.shiftCommutesPath x) :=
  rweq_of_step (G.shiftCommutes_step x)

/-- Step witness: right-unit normalization for shifted continuation grading. -/
noncomputable def continuationShift_step (x : Gen) :
    Path.Step
      (Path.trans (G.continuationShiftPath x) (Path.refl (G.grading (G.complex.continuation x))))
      (G.continuationShiftPath x) :=
  Path.Step.trans_refl_right (G.continuationShiftPath x)

noncomputable def continuationShift_rweq (x : Gen) :
    RwEq
      (Path.trans (G.continuationShiftPath x) (Path.refl (G.grading (G.complex.continuation x))))
      (G.continuationShiftPath x) :=
  rweq_of_step (G.continuationShift_step x)

noncomputable def shiftCommutes_cancel_rweq (x : Gen) :
    RwEq
      (Path.trans (Path.symm (G.shiftCommutesPath x)) (G.shiftCommutesPath x))
      (Path.refl (G.complex.differential (G.shift x))) :=
  rweq_cmpA_inv_left (G.shiftCommutesPath x)

end GradedFloerPathData

/-- Trivial model instantiating the graded Floer computational-path interface. -/
noncomputable def trivialGradedFloerPathData : GradedFloerPathData PUnit where
  complex := FloerComplex.trivialFloerComplexPathData
  grading := fun _ => 0
  shift := fun _ => PUnit.unit
  differentialDegreePath := fun _ h => (h rfl).elim
  continuationDegreePath := fun _ => Path.refl 0
  shiftDegreePath := fun _ => Path.refl 0
  shiftCommutesPath := fun _ => Path.refl PUnit.unit

/-- If the differential lowered the degree of every element by one, zero included, all degrees
would be at most 2. -/
theorem unrestricted_law_bound {Gen : Type u} (F : FloerComplexPathData Gen) (grading : Gen → Nat)
    (h : ∀ x, grading (F.differential x) = grading x - 1) (x : Gen) : grading x ≤ 2 := by
  have h1 : ∀ y, grading F.zero = grading y - 1 - 1 := fun y => by
    rw [← h, ← h, (F.differentialSquarePath y).toEq]
  have h2 := h1 F.zero
  have h3 := h1 x
  omega

/-- Generators in all degrees: for each `n` a generator `(n, true)` of degree `n + 1` whose
differential is the generator `(n, false)` of degree `n`. The value `none` is zero. -/
noncomputable def cancellingPairs : GradedFloerPathData (Option (Nat × Bool)) where
  complex :=
    { zero := none
      differential := fun x => x.bind fun g => if g.2 then some (g.1, false) else none
      continuation := fun x => x
      actionLevel := fun _ => 0
      differentialSquarePath := by
        rintro (_ | ⟨n, _ | _⟩) <;> exact Path.stepChain rfl
      continuationChainPath := fun _ => Path.refl _
      actionFiltrationPath := fun _ => Path.refl _ }
  grading := fun x => x.elim 0 fun g => if g.2 then g.1 + 1 else g.1
  shift := fun x => x
  differentialDegreePath := by
    rintro (_ | ⟨n, _ | _⟩) h
    · exact (h rfl).elim
    · exact (h rfl).elim
    · exact Path.stepChain rfl
  continuationDegreePath := fun _ => Path.refl _
  shiftDegreePath := fun _ => Path.refl _
  shiftCommutesPath := fun _ => Path.refl _

/-- The Euler characteristic of generators with the given degrees. -/
def eulerChar (degrees : List Nat) : Int := (degrees.map fun d => (-1) ^ d).sum

/-- A pair of generators in consecutive degrees, such as arises at a birth of critical points,
doesn't change the Euler characteristic. -/
noncomputable def eulerChar_cancel (n : Nat) (l : List Nat) :
    Path (eulerChar ((n + 1) :: n :: l)) (eulerChar l) :=
  Path.stepChain (by
    simp only [eulerChar, List.map_cons, List.sum_cons, pow_succ]
    ring)

/-- A pair in the same degree changes it. -/
theorem eulerChar_same_degree (n : Nat) (l : List Nat) :
    eulerChar (n :: n :: l) ≠ eulerChar l := by
  intro h
  simp only [eulerChar, List.map_cons, List.sum_cons] at h
  rcases neg_one_pow_eq_or Int n with h1 | h1 <;> rw [h1] at h <;> omega

end GradedPaths
end Floer
end ComputationalPaths
