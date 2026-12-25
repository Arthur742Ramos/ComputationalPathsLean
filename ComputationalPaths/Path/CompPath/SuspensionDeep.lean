/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.CompPath.SuspensionSpace
import ComputationalPaths.Path.CompPath.SuspensionCircle
import ComputationalPaths.Path.Homotopy.LoopSpaceAdjunction
import ComputationalPaths.Path.Homotopy.LoopSpaceSuspension
import ComputationalPaths.Path.TypeTheory.QuotientPathInduction

/-!
# Suspensions, and spheres as iterated suspensions

`Susp A` is the suspension of a type, with poles `north` and `south` and a path `merid a` between
them for each point.  It is a quotient, and the poles are equal in it.

## Main results

- `suspS1_pi1_equiv_unit`, `sphereN_piOne_equiv_unit`: the group `π₁` of raw loops of these
  suspensions has one element, as for every type (`PiOne.eq_id`)
- `susp_leftAdjoint_loop`: pointed maps out of a suspension, and pointed maps into the loop space
  of equalities
- `sigmaPowS0_eq_sphereN`: the spheres `SphereN n` are the iterated suspensions of two points
-/

namespace ComputationalPaths
namespace HIT
namespace SuspensionDeep

open ComputationalPaths.Path
open ComputationalPaths.Path.CompPath
open ComputationalPaths.Path.SuspensionLoop
open ComputationalPaths.Path.Homotopy.LoopSpaceAdjunction
open ComputationalPaths.Path.Homotopy.LoopSpaceSuspension

universe u

/-! ## 1) Suspension via computational paths -/

/-- The suspension of a type. -/
abbrev Susp (A : Type u) : Type u := SuspensionCompPath A

/-- The north pole. -/
noncomputable abbrev north (A : Type u) : Susp A :=
  SuspensionCompPath.north (X := A)

/-- The south pole. -/
noncomputable abbrev south (A : Type u) : Susp A :=
  SuspensionCompPath.south (X := A)

/-- The path from the north pole to the south pole at a point of `A`. -/
noncomputable abbrev merid {A : Type u} (a : A) : Path (north A) (south A) :=
  SuspensionCompPath.merid (X := A) a

/-- A suspension loop written as an explicit `Path.trans` chain. -/
noncomputable def meridLoop {A : Type u} (a b : A) : Path (north A) (north A) :=
  Path.trans (merid (A := A) a) (Path.symm (merid (A := A) b))

/-- The loop on two meridians, composed with the reflexive path, reduces to itself. -/
noncomputable def meridLoop_rightUnit_rwEq {A : Type u} (a b : A) :
    RwEq
      (Path.trans (meridLoop (A := A) a b) (Path.refl (north A)))
      (meridLoop (A := A) a b) :=
  rweq_of_step (Step.trans_refl_right (meridLoop (A := A) a b))

/-- The loop on a meridian and itself reduces to the reflexive path. -/
noncomputable def meridLoop_cancel_rwEq {A : Type u} (a : A) :
    RwEq (meridLoop (A := A) a a) (Path.refl (north A)) := by
  simpa [meridLoop] using
    (rweq_of_step (Step.trans_symm (merid (A := A) a)))

/-! ## 2) `Susp(S¹)` has trivial `π₁` -/

/-- The suspension of the circle. -/
abbrev SuspS1 : Type := SuspensionCircleCompPath

theorem suspS1_pi1_trivial :
    ∀ α : π₁(SuspS1, (suspensionCircleBasepoint : SuspS1)),
      α = Quot.mk _ (Path.refl _) := by
  intro α
  simpa [SuspS1] using suspensionCircleCompPath_pi1_trivial (α := α)

/-- The quotient of loops on the suspension of the circle by `RwEq` has one element. -/
noncomputable def suspS1_pi1_equiv_unit :
    SimpleEquiv (π₁(SuspS1, (suspensionCircleBasepoint : SuspS1))) Unit := by
  simpa [SuspS1] using suspensionCircleCompPath_pi1_equiv_unit

/-! ## 3) Freeness: suspension is left adjoint to loop space (path level) -/

/-- Pointed maps out of the suspension of `X` correspond to pointed maps from `X` to the loops. -/
noncomputable def susp_leftAdjoint_loop
    (X Y : Pointed) :
    ComputationalPaths.Path.Homotopy.LoopSpaceSuspension.PathSimpleEquiv
      (PointedMap (sigmaPointed X) Y)
      (PointedMap X (omegaEqPointed Y)) :=
  loopSpaceSuspensionAdjunction X Y

/-- One round trip of `susp_leftAdjoint_loop` is the identity. -/
noncomputable def susp_leftAdjoint_loop_leftInv (X Y : Pointed)
    (f : PointedMap (sigmaPointed X) Y) :
    Path ((susp_leftAdjoint_loop X Y).invFun ((susp_leftAdjoint_loop X Y).toFun f)) f :=
  (susp_leftAdjoint_loop X Y).left_inv f

/-- The other round trip of `susp_leftAdjoint_loop` is the identity. -/
noncomputable def susp_leftAdjoint_loop_rightInv (X Y : Pointed)
    (g : PointedMap X (omegaEqPointed Y)) :
    Path ((susp_leftAdjoint_loop X Y).toFun ((susp_leftAdjoint_loop X Y).invFun g)) g :=
  (susp_leftAdjoint_loop X Y).right_inv g

/-! ## 4) Iterated suspension `Σⁿ(S⁰) = Sⁿ` with explicit trans chains -/

/-- The 0-sphere: two points. -/
inductive Sphere0 : Type
  | left
  | right
deriving DecidableEq, Repr

/-- The `n`-sphere, as the `n`-fold suspension of two points. -/
noncomputable def SphereN : Nat → Type
  | 0 => Sphere0
  | Nat.succ n => Susp (SphereN n)

theorem sigmaPowS0_eq_sphereN (n : Nat) :
    iterSusp n Sphere0 = SphereN n := by
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      simp [iterSusp, SphereN, ih]

/-- The north pole of a sphere. -/
noncomputable abbrev sphereNorth (n : Nat) : SphereN (Nat.succ n) := north (SphereN n)

/-- The south pole of a sphere. -/
noncomputable abbrev sphereSouth (n : Nat) : SphereN (Nat.succ n) := south (SphereN n)

/-- The meridian of a sphere at a point of its equator. -/
noncomputable abbrev sphereMerid (n : Nat) (x : SphereN n) :
    Path (sphereNorth n) (sphereSouth n) :=
  merid (A := SphereN n) x

/-- The genuine loop quotient of every positive-dimensional iterated-suspension
sphere is equivalent to `Unit`.  This is a specialization of the universal
`PathRwQuot` collapse theorem and therefore has no SVK encode/decode
dependency. -/
noncomputable def sphereN_piOne_equiv_unit (n : Nat) :
    SimpleEquiv
      (π₁(SphereN (Nat.succ n), sphereNorth n))
      Unit :=
  QuotientPathInduction.pathRwQuotLoopEquivUnit
    (SphereN (Nat.succ n)) (sphereNorth n)

/-- The standard suspension loop on `Sⁿ` as a trans/symm chain in `Sⁿ⁺¹`. -/
noncomputable def sphereMeridChain (n : Nat) (x y : SphereN n) :
    Path (sphereNorth n) (sphereNorth n) :=
  Path.trans (sphereMerid n x) (Path.symm (sphereMerid n y))

/-- The loop on two meridians of a sphere, composed with the reflexive path, reduces to itself. -/
noncomputable def sphereMeridChain_rightUnit_rwEq (n : Nat) (x y : SphereN n) :
    RwEq
      (Path.trans (sphereMeridChain n x y) (Path.refl (sphereNorth n)))
      (sphereMeridChain n x y) :=
  rweq_of_step (Step.trans_refl_right (sphereMeridChain n x y))

/-- The loop on a meridian of a sphere and itself reduces to the reflexive path. -/
noncomputable def sphereMeridChain_cancel_rwEq (n : Nat) (x : SphereN n) :
    RwEq (sphereMeridChain n x x) (Path.refl (sphereNorth n)) := by
  simpa [sphereMeridChain] using
    (rweq_of_step (Step.trans_symm (sphereMerid n x)))

end SuspensionDeep
end HIT
end ComputationalPaths
