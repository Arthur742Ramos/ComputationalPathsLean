import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Moduli.DeformationSpacesPaths
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Virtual fundamental classes with computational paths

A moduli space has at each point a space of tangents and a space of obstructions. Their
dimensions can jump, but the difference, the expected dimension, doesn't.

`VirtualFundamentalClassPathData` assigns to each point a class, a tangent dimension and an
obstruction rank. The examples are complexes `T → O` with two finite-dimensional terms, the
form that an obstruction theory has at one point. The points are the linear maps, seen as
such complexes: the tangent dimension is the dimension of the kernel, the obstruction rank is
that of the cokernel, and the class is the index in the group `ℤ` of virtual vector spaces.
The kernel and the cokernel are the cohomology of the complex. They aren't the tangents and
obstructions of the space of linear maps, which is smooth, and no moduli space with this
obstruction theory is constructed here.

## Key Results

- `expectedDimPath`: the index of a complex `T → O` is the difference of the dimensions of the
  two spaces
- `classPath`: any two complexes with the same terms have the same class. This is the deformation
  invariance of the index
- `tangent_jumps`: the dimensions of the kernel and the cokernel do change
- `smooth_iff`: a point without obstructions has the expected dimension as tangent dimension

## References

- Behrend and Fantechi, "The intrinsic normal cone"
-/

namespace ComputationalPaths
namespace Moduli

open Path

universe u v

/-- Path-level virtual fundamental class package. -/
structure VirtualFundamentalClassPathData (X : Type u) (V : Type v) where
  /-- Assignment sending a moduli point to its virtual class representative. -/
  classOf : X → V
  /-- Dimension of the space of tangents at each moduli point. -/
  tangentDim : X → Nat
  /-- Obstruction rank associated to each moduli point. -/
  obstructionRank : X → Nat

/-- Primitive normalization steps for virtual-class path witnesses. -/
inductive VirtualFundamentalClassStep {V : Type v} :
    {a b : V} → Path a b → Path a b → Type v
  | contract_right {a b : V} (p : Path a b) :
      VirtualFundamentalClassStep (Path.trans p (Path.refl b)) p
  | contract_left {a b : V} (p : Path a b) :
      VirtualFundamentalClassStep (Path.trans (Path.refl a) p) p

/-- Primitive virtual-class steps induce `RwEq`. -/
noncomputable def VirtualFundamentalClassStep.to_rweq {V : Type v} {a b : V} {p q : Path a b}
    (h : VirtualFundamentalClassStep p q) : RwEq p q :=
  match p, q, h with
  | _, _, .contract_right p => rweq_of_step (Step.trans_refl_right p)
  | _, _, .contract_left p => rweq_of_step (Step.trans_refl_left p)

namespace VirtualFundamentalClassPathData

variable {X : Type u} {V : Type v} (C : VirtualFundamentalClassPathData X V)

/-- The expected dimension: the tangent dimension minus the obstruction rank. -/
def expectedDim (x : X) : Int := C.tangentDim x - C.obstructionRank x

/-- The tangent dimension is the expected one exactly if there are no obstructions. -/
theorem smooth_iff (x : X) :
    (C.tangentDim x : Int) = C.expectedDim x ↔ C.obstructionRank x = 0 := by
  unfold expectedDim
  omega

/-! In a `ConstantFamilyPathData` all fibers are the same point, given by paths. Therefore
the next three results hold for every function of the point, also for the obstruction
rank, which can jump in a family (`tangent_jumps`). They are congruences and not the
deformation invariance of the virtual class. See `classPath` for a statement about points
that differ. -/

/-- Equal fibers have the same class. -/
noncomputable def constantFamilyClass
    (D : ConstantFamilyPathData X) (n : Nat) :
    Path (C.classOf (D.fiber n)) (C.classOf D.specialFiber) :=
  Path.congrArg C.classOf (D.specializeFrom n)

/-- Equal fibers have the same expected dimension. -/
noncomputable def constantFamilyExpectedDim
    (D : ConstantFamilyPathData X) (n : Nat) :
    Path (C.expectedDim (D.fiber n)) (C.expectedDim D.specialFiber) :=
  Path.congrArg C.expectedDim (D.specializeFrom n)

/-- Equal fibers have the same obstruction rank. In a family of points that differ the obstruction
rank isn't invariant. -/
noncomputable def constantFamilyObstructionRank
    (D : ConstantFamilyPathData X) (n : Nat) :
    Path (C.obstructionRank (D.fiber n)) (C.obstructionRank D.specialFiber) :=
  Path.congrArg C.obstructionRank (D.specializeFrom n)

noncomputable def constantFamilyClass_refl_right_rweq
    (D : ConstantFamilyPathData X) (n : Nat) :
    RwEq
      (Path.trans
        (C.constantFamilyClass D n)
        (Path.refl (C.classOf D.specialFiber)))
      (C.constantFamilyClass D n) :=
  rweq_of_step (Path.Step.trans_refl_right (C.constantFamilyClass D n))

noncomputable def constantFamilyClass_cancel_left
    (D : ConstantFamilyPathData X) (n : Nat) :
    RwEq
      (Path.trans
        (Path.symm (C.constantFamilyClass D n))
        (C.constantFamilyClass D n))
      (Path.refl (C.classOf D.specialFiber)) :=
  rweq_cmpA_inv_left (C.constantFamilyClass D n)

noncomputable def constantFamilyExpectedDim_refl_right_rweq
    (D : ConstantFamilyPathData X) (n : Nat) :
    RwEq
      (Path.trans
        (C.constantFamilyExpectedDim D n)
        (Path.refl (C.expectedDim D.specialFiber)))
      (C.constantFamilyExpectedDim D n) :=
  rweq_of_step (Path.Step.trans_refl_right (C.constantFamilyExpectedDim D n))

noncomputable def constantFamilyObstructionRank_refl_left_rweq
    (D : ConstantFamilyPathData X) (n : Nat) :
    RwEq
      (Path.trans
        (Path.refl (C.obstructionRank (D.fiber n)))
        (C.constantFamilyObstructionRank D n))
      (C.constantFamilyObstructionRank D n) :=
  rweq_of_step (Path.Step.trans_refl_left (C.constantFamilyObstructionRank D n))

/-! ## Former names -/

@[deprecated constantFamilyClass (since := "2026-12-23"), reducible]
alias deformationInvariantClass := constantFamilyClass

@[deprecated constantFamilyExpectedDim (since := "2026-12-23"), reducible]
alias deformationInvariantDim := constantFamilyExpectedDim

@[deprecated constantFamilyObstructionRank (since := "2026-12-23"), reducible]
alias deformationInvariantRank := constantFamilyObstructionRank

@[deprecated constantFamilyClass_refl_right_rweq (since := "2026-12-23"), reducible]
alias deformationInvariantClass_refl_right_rweq := constantFamilyClass_refl_right_rweq

@[deprecated constantFamilyClass_cancel_left (since := "2026-12-23"), reducible]
alias deformationInvariantClass_cancel_left := constantFamilyClass_cancel_left

@[deprecated constantFamilyExpectedDim_refl_right_rweq (since := "2026-12-23"), reducible]
alias deformationInvariantDim_refl_right_rweq := constantFamilyExpectedDim_refl_right_rweq

@[deprecated constantFamilyObstructionRank_refl_left_rweq (since := "2026-12-23"), reducible]
alias deformationInvariantRank_refl_left_rweq := constantFamilyObstructionRank_refl_left_rweq

end VirtualFundamentalClassPathData

/-! ## Complexes with two terms -/

section LinearMaps

variable (K : Type u) [Field K] (T O : Type u) [AddCommGroup T] [Module K T] [AddCommGroup O]
  [Module K O]

/-- The complexes `f : T → O` with two given terms of finite dimension. The tangent dimension is
the dimension of the kernel, the obstruction rank that of the cokernel, and the class is the
index. For infinite dimensions `Module.finrank` would be zero, so they are excluded. -/
noncomputable def linearMaps [FiniteDimensional K T] [FiniteDimensional K O] :
    VirtualFundamentalClassPathData (T →ₗ[K] O) Int where
  classOf := fun f => Module.finrank K (LinearMap.ker f) - Module.finrank K (O ⧸ LinearMap.range f)
  tangentDim := fun f => Module.finrank K (LinearMap.ker f)
  obstructionRank := fun f => Module.finrank K (O ⧸ LinearMap.range f)

variable [FiniteDimensional K T] [FiniteDimensional K O]

/-- The expected dimension, which is the index of the complex, doesn't depend on the map. -/
noncomputable def expectedDimPath (f : T →ₗ[K] O) :
    Path ((linearMaps K T O).expectedDim f) (Module.finrank K T - Module.finrank K O) :=
  Path.stepChain (by
    show (Module.finrank K (LinearMap.ker f) : Int) - Module.finrank K (O ⧸ LinearMap.range f) = _
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range f)
    omega)

/-- Any two complexes with the same terms have the same class, even if the maps differ. -/
noncomputable def classPath (f g : T →ₗ[K] O) :
    Path ((linearMaps K T O).classOf f) ((linearMaps K T O).classOf g) :=
  Path.trans (expectedDimPath K T O f) (Path.symm (expectedDimPath K T O g))

/-- The dimensions of the kernel and the cokernel aren't constant: they are 1 for the zero map from
a line to itself, and 0 for the identity. -/
theorem tangent_jumps :
    (linearMaps K K K).tangentDim 0 = 1 ∧ (linearMaps K K K).tangentDim LinearMap.id = 0 ∧
      (linearMaps K K K).obstructionRank 0 = 1 ∧
      (linearMaps K K K).obstructionRank LinearMap.id = 0 := by
  have h1 : (linearMaps K K K).tangentDim 0 = 1 := by
    show Module.finrank K (LinearMap.ker (0 : K →ₗ[K] K)) = 1
    rw [LinearMap.ker_zero, finrank_top, Module.finrank_self]
  have h2 : (linearMaps K K K).tangentDim LinearMap.id = 0 := by
    show Module.finrank K (LinearMap.ker (LinearMap.id : K →ₗ[K] K)) = 0
    rw [LinearMap.ker_id, finrank_bot]
  have h3 := (expectedDimPath K K K 0).toEq
  have h4 := (expectedDimPath K K K LinearMap.id).toEq
  unfold VirtualFundamentalClassPathData.expectedDim at h3 h4
  exact ⟨h1, h2, by omega, by omega⟩

end LinearMaps

end Moduli
end ComputationalPaths
