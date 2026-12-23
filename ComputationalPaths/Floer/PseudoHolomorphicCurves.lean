import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Floer.FloerComplex
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic

/-!
# Floer theory paths: pseudo-holomorphic curves

The module has two separate parts, and no theorem connects them.

The first part is the equation for maps. `IsPseudoHolomorphic J u` says that a map `u` from the
complex plane to a real vector space with an almost complex structure `J` is differentiable and
that its derivative satisfies `du (i v) = J (du v)`. For a target with a constant complex
structure this is the Cauchy-Riemann equation. For the plane itself the solutions are the
holomorphic maps (`isPseudoHolomorphic_iff`), and the conjugation is no solution
(`conj_not_pseudoHolomorphic`). Curves in manifolds, moduli spaces and compactness aren't treated.

The second part, `StripMapPathData`, is a record on the chain level. It holds functions on
the group of a Floer complex and equations between them. In Floer theory such functions
come from counts of strips. The record contains no curve and no count. Its laws are given
by `Path`s, normalized by `Path.Step`, and compared by `RwEq`.

## References

- McDuff and Salamon, "J-holomorphic Curves and Symplectic Topology"
-/

namespace ComputationalPaths
namespace Floer
namespace PseudoHolomorphicCurves

open ComputationalPaths.Path
open FloerComplex

universe u v

/-- Domain-specific rewrite tags for pseudo-holomorphic coherence moves. -/
inductive PseudoHolomorphicStep : Type
  | cauchyRiemann
  | asymptoticBoundary
  | energyAction
  | compactification
  | boundaryAfterCompactification
  | cancellation

/-! ## The equation -/

section Equation

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An almost complex structure on a real vector space, seen as a manifold: for each point `p` an
endomorphism `J p` of the tangent space, which depends continuously on `p` and has square `-1`. -/
structure AlmostComplexStructure (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : E → E →L[ℝ] E
  continuous_toFun : Continuous toFun
  squarePath : ∀ p v, Path (toFun p (toFun p v)) (-v)

/-- The map `u` is pseudo-holomorphic: its derivative turns the multiplication by `i` into `J`. -/
def IsPseudoHolomorphic (J : AlmostComplexStructure E) (u : ℂ → E) : Prop :=
  Differentiable ℝ u ∧
    ∀ z v, fderiv ℝ u z (Complex.I * v) = J.toFun (u z) (fderiv ℝ u z v)

/-- The multiplication by `i` on the complex plane. -/
noncomputable def standardStructure : AlmostComplexStructure ℂ where
  toFun := fun _ => Complex.I • ContinuousLinearMap.id ℝ ℂ
  continuous_toFun := continuous_const
  squarePath := fun _ v => Path.stepChain (by
    show Complex.I * (Complex.I * v) = -v
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul])

/-- The pseudo-holomorphic maps from the plane to itself are the holomorphic maps. -/
theorem isPseudoHolomorphic_iff (u : ℂ → ℂ) :
    IsPseudoHolomorphic standardStructure u ↔ Differentiable ℂ u := by
  constructor
  · rintro ⟨h1, h2⟩ z
    refine (differentiableAt_iff_restrictScalars ℝ (h1 z)).2
      ⟨(ContinuousLinearMap.id ℂ ℂ).smulRight (fderiv ℝ u z 1), ContinuousLinearMap.ext fun v => ?_⟩
    show v * fderiv ℝ u z 1 = fderiv ℝ u z v
    have h3 : fderiv ℝ u z (Complex.I * 1) = Complex.I * fderiv ℝ u z 1 := h2 z 1
    have h4 : v = v.re • (1 : ℂ) + v.im • (Complex.I * 1) := by
      rw [mul_one, Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
    conv_rhs => rw [h4, map_add, map_smul, map_smul, h3, Complex.real_smul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im v]
    ring
  · intro h
    refine ⟨fun z => (h z).restrictScalars ℝ, fun z v => ?_⟩
    rw [(h z).fderiv_restrictScalars ℝ]
    show fderiv ℂ u z (Complex.I • v) = Complex.I • fderiv ℂ u z v
    rw [map_smul]

/-- The conjugation is differentiable over the real numbers, but not pseudo-holomorphic. -/
theorem conj_not_pseudoHolomorphic :
    ¬ IsPseudoHolomorphic standardStructure (starRingEnd ℂ) := by
  rintro ⟨_, h⟩
  have h1 : fderiv ℝ (starRingEnd ℂ) 0 = Complex.conjCLE.toContinuousLinearMap :=
    Complex.conjCLE.toContinuousLinearMap.fderiv
  have h2 := h 0 1
  rw [h1] at h2
  have h3 : (starRingEnd ℂ) (Complex.I * 1) = Complex.I * (starRingEnd ℂ) 1 := h2
  have h4 := _root_.congrArg Complex.im h3
  norm_num at h4

end Equation

/-! ## The record on the chain level -/

/-- Three functions on a Floer complex, `strip`, `compactify` and `energy`, with four equations.
The names say which geometric statement an equation is modelled on:

- `cauchyRiemannPath`: `strip` commutes with the differential. This isn't the Cauchy-Riemann
  equation, which is `IsPseudoHolomorphic`.
- `asymptoticBoundaryPath`: `compactify` after `strip` is the continuation map.
- `energyActionPath`: `energy` after `strip` is the action level.
- `compactificationPath`: `strip`, the differential and `compactify` give the differential followed
  by the continuation map. This follows from the first two laws (`compactification_of_laws`). -/
structure StripMapPathData (Gen : Type u) [AddCommGroup Gen] where
  complex : FloerComplexPathData Gen
  strip : Gen → Gen
  compactify : Gen → Gen
  energy : Gen → Nat
  cauchyRiemannPath :
    ∀ x : Gen,
      Path (strip (complex.differential x)) (complex.differential (strip x))
  asymptoticBoundaryPath :
    ∀ x : Gen,
      Path (compactify (strip x)) (complex.continuation x)
  energyActionPath :
    ∀ x : Gen,
      Path (energy (strip x)) (complex.actionLevel x)
  compactificationPath :
    ∀ x : Gen,
      Path
        (compactify (complex.differential (strip x)))
        (complex.continuation (complex.differential x))

namespace StripMapPathData

variable {Gen : Type u} [AddCommGroup Gen] (P : StripMapPathData Gen)

/-- The law `compactificationPath` follows from `cauchyRiemannPath` and `asymptoticBoundaryPath`. -/
theorem compactification_of_laws (x : Gen) :
    P.compactify (P.complex.differential (P.strip x)) =
      P.complex.continuation (P.complex.differential x) := by
  rw [← (P.cauchyRiemannPath x).toEq, (P.asymptoticBoundaryPath _).toEq]

/-- The image of a boundary under `strip` and `compactify`. -/
noncomputable def boundaryAfterCompactificationPath (x : Gen) :
    Path
      (P.compactify (P.strip (P.complex.differential x)))
      (P.complex.continuation (P.complex.differential x)) :=
  Path.trans
    (Path.congrArg P.compactify (P.cauchyRiemannPath x))
    (P.compactificationPath x)

/-- Step witness: right-unit normalization for Cauchy-Riemann compatibility. -/
noncomputable def cauchyRiemann_step (x : Gen) :
    Path.Step
      (Path.trans
        (P.cauchyRiemannPath x)
        (Path.refl (P.complex.differential (P.strip x))))
      (P.cauchyRiemannPath x) :=
  Path.Step.trans_refl_right (P.cauchyRiemannPath x)

noncomputable def cauchyRiemann_rweq (x : Gen) :
    RwEq
      (Path.trans
        (P.cauchyRiemannPath x)
        (Path.refl (P.complex.differential (P.strip x))))
      (P.cauchyRiemannPath x) :=
  rweq_of_step (P.cauchyRiemann_step x)

/-- Step witness: right-unit normalization for asymptotic boundary behavior. -/
noncomputable def asymptoticBoundary_step (x : Gen) :
    Path.Step
      (Path.trans
        (P.asymptoticBoundaryPath x)
        (Path.refl (P.complex.continuation x)))
      (P.asymptoticBoundaryPath x) :=
  Path.Step.trans_refl_right (P.asymptoticBoundaryPath x)

noncomputable def asymptoticBoundary_rweq (x : Gen) :
    RwEq
      (Path.trans
        (P.asymptoticBoundaryPath x)
        (Path.refl (P.complex.continuation x)))
      (P.asymptoticBoundaryPath x) :=
  rweq_of_step (P.asymptoticBoundary_step x)

/-- Step witness: left-unit normalization for energy/action transport. -/
noncomputable def energyAction_step (x : Gen) :
    Path.Step
      (Path.trans
        (Path.refl (P.energy (P.strip x)))
        (P.energyActionPath x))
      (P.energyActionPath x) :=
  Path.Step.trans_refl_left (P.energyActionPath x)

noncomputable def energyAction_rweq (x : Gen) :
    RwEq
      (Path.trans
        (Path.refl (P.energy (P.strip x)))
        (P.energyActionPath x))
      (P.energyActionPath x) :=
  rweq_of_step (P.energyAction_step x)

/-- Step witness: right-unit normalization for compactification transport. -/
noncomputable def compactification_step (x : Gen) :
    Path.Step
      (Path.trans
        (P.compactificationPath x)
        (Path.refl (P.complex.continuation (P.complex.differential x))))
      (P.compactificationPath x) :=
  Path.Step.trans_refl_right (P.compactificationPath x)

noncomputable def compactification_rweq (x : Gen) :
    RwEq
      (Path.trans
        (P.compactificationPath x)
        (Path.refl (P.complex.continuation (P.complex.differential x))))
      (P.compactificationPath x) :=
  rweq_of_step (P.compactification_step x)

/-- Step witness: right-unit normalization for compactified strip boundary paths. -/
noncomputable def boundaryAfterCompactification_step (x : Gen) :
    Path.Step
      (Path.trans
        (P.boundaryAfterCompactificationPath x)
        (Path.refl (P.complex.continuation (P.complex.differential x))))
      (P.boundaryAfterCompactificationPath x) :=
  Path.Step.trans_refl_right (P.boundaryAfterCompactificationPath x)

noncomputable def boundaryAfterCompactification_rweq (x : Gen) :
    RwEq
      (Path.trans
        (P.boundaryAfterCompactificationPath x)
        (Path.refl (P.complex.continuation (P.complex.differential x))))
      (P.boundaryAfterCompactificationPath x) :=
  rweq_of_step (P.boundaryAfterCompactification_step x)

noncomputable def asymptoticBoundary_cancel_rweq (x : Gen) :
    RwEq
      (Path.trans (Path.symm (P.asymptoticBoundaryPath x)) (P.asymptoticBoundaryPath x))
      (Path.refl (P.complex.continuation x)) :=
  rweq_cmpA_inv_left (P.asymptoticBoundaryPath x)

end StripMapPathData

/-- The trivial model: the group is zero. -/
noncomputable def trivialStripMapPathData : StripMapPathData PUnit.{u + 1} where
  complex := FloerComplex.trivialFloerComplexPathData
  strip := fun _ => PUnit.unit
  compactify := fun _ => PUnit.unit
  energy := fun _ => 0
  cauchyRiemannPath := fun _ => Path.refl PUnit.unit
  asymptoticBoundaryPath := fun _ => Path.refl PUnit.unit
  energyActionPath := fun _ => Path.refl 0
  compactificationPath := fun _ => Path.refl PUnit.unit

/-! ## Former names -/

@[deprecated StripMapPathData (since := "2026-12-23"), reducible]
alias PseudoHolomorphicPathData := StripMapPathData
@[deprecated StripMapPathData.asymptoticBoundary_cancel_rweq (since := "2026-12-23"), reducible]
alias PseudoHolomorphicPathData.asymptoticBoundary_cancel_rweq := StripMapPathData.asymptoticBoundary_cancel_rweq
@[deprecated StripMapPathData.asymptoticBoundary_rweq (since := "2026-12-23"), reducible]
alias PseudoHolomorphicPathData.asymptoticBoundary_rweq := StripMapPathData.asymptoticBoundary_rweq
@[deprecated StripMapPathData.asymptoticBoundary_step (since := "2026-12-23"), reducible]
alias PseudoHolomorphicPathData.asymptoticBoundary_step := StripMapPathData.asymptoticBoundary_step
@[deprecated StripMapPathData.boundaryAfterCompactificationPath (since := "2026-12-23"), reducible]
alias PseudoHolomorphicPathData.boundaryAfterCompactificationPath := StripMapPathData.boundaryAfterCompactificationPath
@[deprecated StripMapPathData.boundaryAfterCompactification_rweq (since := "2026-12-23"), reducible]
alias PseudoHolomorphicPathData.boundaryAfterCompactification_rweq := StripMapPathData.boundaryAfterCompactification_rweq
@[deprecated StripMapPathData.boundaryAfterCompactification_step (since := "2026-12-23"), reducible]
alias PseudoHolomorphicPathData.boundaryAfterCompactification_step := StripMapPathData.boundaryAfterCompactification_step
@[deprecated StripMapPathData.cauchyRiemann_rweq (since := "2026-12-23"), reducible]
alias PseudoHolomorphicPathData.cauchyRiemann_rweq := StripMapPathData.cauchyRiemann_rweq
@[deprecated StripMapPathData.cauchyRiemann_step (since := "2026-12-23"), reducible]
alias PseudoHolomorphicPathData.cauchyRiemann_step := StripMapPathData.cauchyRiemann_step
@[deprecated StripMapPathData.compactification_of_laws (since := "2026-12-23")]
alias PseudoHolomorphicPathData.compactification_of_laws := StripMapPathData.compactification_of_laws
@[deprecated StripMapPathData.compactification_rweq (since := "2026-12-23"), reducible]
alias PseudoHolomorphicPathData.compactification_rweq := StripMapPathData.compactification_rweq
@[deprecated StripMapPathData.compactification_step (since := "2026-12-23"), reducible]
alias PseudoHolomorphicPathData.compactification_step := StripMapPathData.compactification_step
@[deprecated StripMapPathData.energyAction_rweq (since := "2026-12-23"), reducible]
alias PseudoHolomorphicPathData.energyAction_rweq := StripMapPathData.energyAction_rweq
@[deprecated StripMapPathData.energyAction_step (since := "2026-12-23"), reducible]
alias PseudoHolomorphicPathData.energyAction_step := StripMapPathData.energyAction_step

@[deprecated trivialStripMapPathData (since := "2026-12-23"), reducible]
alias trivialPseudoHolomorphicPathData := trivialStripMapPathData

end PseudoHolomorphicCurves
end Floer
end ComputationalPaths
