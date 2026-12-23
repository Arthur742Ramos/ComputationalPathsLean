import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Geometric Satake paths: spherical Hecke category

For the group `PGL₂` the dominant coweights are the natural numbers, and the simple objects of the
spherical Hecke category are the sheaves `IC n`. By the geometric Satake equivalence they
correspond to the representations `Vₙ` of `SL₂` of dimension `n + 1`, and the convolution to the
tensor product. This module works with classes of objects only: no sheaf and no category is
constructed, and the equivalence isn't proved.

`simpleClass` gives the classes of the `Vₙ` in the representation ring of `SL₂`, which is the
ring of polynomials in the class of `V₁`. Their products follow the rule of Clebsch and Gordan,
`Vₘ ⊗ Vₙ = Vₘ₊ₙ ⊕ Vₘ₊ₙ₋₂ ⊕ … ⊕ V_|m-n|` (`clebschGordan`).

`HeckeObject` is a single coweight with a multiplicity, and `leadingConvolution` on these
objects keeps only the summand of highest weight, `Vₘ₊ₙ`. This isn't the convolution of
the Hecke category (`leadingConvolution_not_product`). It is the leading term of it
(`leadingConvolution_add_lower_terms`).

## References

- Mirković and Vilonen, "Geometric Langlands duality and representations of algebraic groups over
  commutative rings"
- Fulton and Harris, "Representation Theory", Section 11.2
-/

namespace ComputationalPaths
namespace GeometricSatake
namespace SphericalHeckePaths

open Path

/-- Domain-specific rewrite tags for spherical Hecke coherence moves. -/
inductive SphericalHeckeStep : Type
  | leftUnit
  | rightUnit
  | associator
  | fusionNormalize

/-- A multiple of one simple object, given by its dominant coweight and the multiplicity. Direct
sums of different simple objects aren't of this form. -/
structure HeckeObject where
  dominantCoweight : Nat
  multiplicity : Nat
deriving Repr, DecidableEq

/-- The unit of `leadingConvolution`. -/
noncomputable def unitObj : HeckeObject :=
  { dominantCoweight := 0, multiplicity := 1 }

/-- The summand of highest weight of the convolution: the coweights are added and the
multiplicities multiplied. The other summands are lost; see
`leadingConvolution_add_lower_terms`. -/
noncomputable def leadingConvolution (X Y : HeckeObject) : HeckeObject :=
  { dominantCoweight := X.dominantCoweight + Y.dominantCoweight
    multiplicity := X.multiplicity * Y.multiplicity }

/-- The sum of the coweight and the multiplicity. -/
noncomputable def supportRadius (X : HeckeObject) : Nat :=
  X.dominantCoweight + X.multiplicity

/-- Left unit path for the highest summand of the convolution. -/
noncomputable def leftUnitPath (X : HeckeObject) :
    Path (leadingConvolution unitObj X) X := by
  refine Path.stepChain ?_
  cases X
  simp [unitObj, leadingConvolution]

/-- Right unit path for the highest summand of the convolution. -/
noncomputable def rightUnitPath (X : HeckeObject) :
    Path (leadingConvolution X unitObj) X := by
  refine Path.stepChain ?_
  cases X
  simp [unitObj, leadingConvolution]

/-- Associativity path for the highest summand of the convolution. -/
noncomputable def assocPath (X Y Z : HeckeObject) :
    Path (leadingConvolution (leadingConvolution X Y) Z)
      (leadingConvolution X (leadingConvolution Y Z)) := by
  refine Path.stepChain ?_
  cases X
  cases Y
  cases Z
  simp [leadingConvolution, Nat.add_assoc, Nat.mul_assoc]

/-- Fusion normalization path:
`((X ⋆ 1) ⋆ Y) ⟶ (X ⋆ Y)` using associativity and left-unit coherence. -/
noncomputable def fusionNormalizePath (X Y : HeckeObject) :
    Path (leadingConvolution (leadingConvolution X unitObj) Y) (leadingConvolution X Y) :=
  Path.trans (assocPath X unitObj Y)
    (Path.congrArg (fun T => leadingConvolution X T) (leftUnitPath Y))

/-- `supportRadius` of a leading convolution, unfolded. -/
noncomputable def supportRadiusLeadingConvolutionPath (X Y : HeckeObject) :
    Path (supportRadius (leadingConvolution X Y))
      ((X.dominantCoweight + Y.dominantCoweight) + (X.multiplicity * Y.multiplicity)) :=
  Path.stepChain rfl

/-- Domain-specific rewrite relation for spherical Hecke coherence. -/
inductive SphericalHeckeRewrite : HeckeObject → HeckeObject → Type
  | leftUnit (X : HeckeObject) :
      SphericalHeckeRewrite (leadingConvolution unitObj X) X
  | rightUnit (X : HeckeObject) :
      SphericalHeckeRewrite (leadingConvolution X unitObj) X
  | associator (X Y Z : HeckeObject) :
      SphericalHeckeRewrite (leadingConvolution (leadingConvolution X Y) Z)
        (leadingConvolution X (leadingConvolution Y Z))
  | fusionNormalize (X Y : HeckeObject) :
      SphericalHeckeRewrite (leadingConvolution (leadingConvolution X unitObj) Y)
        (leadingConvolution X Y)

namespace SphericalHeckeRewrite

/-- Interpret a domain-specific spherical rewrite as a computational path. -/
noncomputable def toPath {X Y : HeckeObject} : SphericalHeckeRewrite X Y → Path X Y
  | .leftUnit X => leftUnitPath X
  | .rightUnit X => rightUnitPath X
  | .associator X Y Z => assocPath X Y Z
  | .fusionNormalize X Y => fusionNormalizePath X Y

/-- Primitive right-unit normalization step for any spherical rewrite path. -/
noncomputable def normalizeStep {X Y : HeckeObject} (r : SphericalHeckeRewrite X Y) :
    Path.Step (Path.trans r.toPath (Path.refl Y)) r.toPath :=
  Path.Step.trans_refl_right r.toPath

noncomputable def normalize_rweq {X Y : HeckeObject} (r : SphericalHeckeRewrite X Y) :
    RwEq (Path.trans r.toPath (Path.refl Y)) r.toPath :=
  rweq_of_step (normalizeStep r)

noncomputable def cancel_rweq {X Y : HeckeObject} (r : SphericalHeckeRewrite X Y) :
    RwEq (Path.trans (Path.symm r.toPath) r.toPath) (Path.refl Y) :=
  rweq_cmpA_inv_left r.toPath

end SphericalHeckeRewrite

/-- A monoid structure on `HeckeObject` with explicit computational paths. The spherical
Hecke category has morphisms and direct sums as well, and they don't occur here. -/
structure HeckeObjectMonoidPathData where
  unitObj : HeckeObject
  mul : HeckeObject → HeckeObject → HeckeObject
  associatorPath :
    ∀ X Y Z : HeckeObject,
      Path (mul (mul X Y) Z) (mul X (mul Y Z))
  leftUnitPath :
    ∀ X : HeckeObject, Path (mul unitObj X) X
  rightUnitPath :
    ∀ X : HeckeObject, Path (mul X unitObj) X
  fusionNormalizePath :
    ∀ X Y : HeckeObject, Path (mul (mul X unitObj) Y) (mul X Y)

/-- The monoid structure given by the highest summand of the convolution. -/
noncomputable def leadingConvolutionMonoid : HeckeObjectMonoidPathData where
  unitObj := unitObj
  mul := leadingConvolution
  associatorPath := assocPath
  leftUnitPath := leftUnitPath
  rightUnitPath := rightUnitPath
  fusionNormalizePath := fusionNormalizePath

noncomputable def fusionNormalize_rweq (X Y : HeckeObject) :
    RwEq
      (Path.trans (leadingConvolutionMonoid.fusionNormalizePath X Y)
        (Path.refl (leadingConvolution X Y)))
      (leadingConvolutionMonoid.fusionNormalizePath X Y) :=
  rweq_cmpA_refl_right (leadingConvolutionMonoid.fusionNormalizePath X Y)

/-! ## The rule of Clebsch and Gordan -/

section RepresentationRing

variable {R : Type} [CommRing R] (x : R)

/-- The class of the representation `Vₙ` of `SL₂` as a polynomial in the class `x` of `V₁`. It is
determined by `V₀ = 1` and `V₁ ⊗ Vₙ₊₁ = Vₙ₊₂ ⊕ Vₙ`. -/
def simpleClass : Nat → R
  | 0 => 1
  | 1 => x
  | n + 2 => x * simpleClass (n + 1) - simpleClass n

/-- The product with `V₁` has two summands. -/
theorem mul_simpleClass (n : Nat) :
    x * simpleClass x (n + 1) = simpleClass x (n + 2) + simpleClass x n := by
  rw [simpleClass]
  ring

/-- The rule of Clebsch and Gordan: the product of `Vₙ₊d` and `Vₙ` is the sum of `V_d`, `V_{d+2}`,
…, `V_{d+2n}`. -/
theorem clebschGordan_eq : ∀ n d : Nat, simpleClass x (n + d) * simpleClass x n =
    ∑ i ∈ Finset.range (n + 1), simpleClass x (d + 2 * i)
  | 0, d => by
    rw [Nat.zero_add, simpleClass, mul_one, Finset.sum_range_one, Nat.mul_zero, Nat.add_zero]
  | 1, d => by
    rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.add_comm 1 d, mul_comm]
    exact (mul_simpleClass x d).trans (add_comm _ _)
  | n + 2, d => by
    have h1 := clebschGordan_eq (n + 1) (d + 1)
    have h2 := clebschGordan_eq n (d + 2)
    have h3 : x * ∑ i ∈ Finset.range (n + 1 + 1), simpleClass x (d + 1 + 2 * i) =
        ∑ i ∈ Finset.range (n + 1 + 1), simpleClass x (d + 2 + 2 * i) +
          ∑ i ∈ Finset.range (n + 1 + 1), simpleClass x (d + 2 * i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show d + 1 + 2 * i = d + 2 * i + 1 by omega, mul_simpleClass,
        show d + 2 * i + 2 = d + 2 + 2 * i by omega]
    have h4 : simpleClass x (n + 2 + d) * simpleClass x (n + 2) =
        x * (simpleClass x (n + 1 + (d + 1)) * simpleClass x (n + 1)) -
          simpleClass x (n + (d + 2)) * simpleClass x n := by
      rw [show n + 1 + (d + 1) = n + 2 + d by omega, show n + (d + 2) = n + 2 + d by omega,
        show simpleClass x (n + 2) = x * simpleClass x (n + 1) - simpleClass x n from rfl]
      ring
    rw [h4, h1, h3, h2, Finset.sum_range_succ (fun i => simpleClass x (d + 2 + 2 * i)) (n + 1),
      Finset.sum_range_succ (fun i => simpleClass x (d + 2 * i)) (n + 2),
      show d + 2 * (n + 2) = d + 2 + 2 * (n + 1) by omega]
    ring

/-- The rule of Clebsch and Gordan as a path. -/
noncomputable def clebschGordan (n d : Nat) :
    Path (simpleClass x (n + d) * simpleClass x n)
      (∑ i ∈ Finset.range (n + 1), simpleClass x (d + 2 * i)) :=
  Path.stepChain (clebschGordan_eq x n d)

/-- The dimension of `Vₙ` is `n + 1`: the class at `x = 2`, the dimension of `V₁`. -/
theorem simpleClass_two : ∀ n : Nat, simpleClass (2 : Int) n = n + 1
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    rw [simpleClass, simpleClass_two (n + 1), simpleClass_two n]
    push_cast
    ring

/-- The class of an object `HeckeObject`. -/
def classOf (X : HeckeObject) : R := (X.multiplicity : R) * simpleClass x X.dominantCoweight

/-- The product of the classes of two objects is the class of their `leadingConvolution`
plus the summands of lower weight. The first object has the coweight `n + d` and the
second one `n`. -/
theorem leadingConvolution_add_lower_terms (n d a b : Nat) :
    classOf x ⟨n + d, a⟩ * classOf x ⟨n, b⟩ =
      classOf x (leadingConvolution ⟨n + d, a⟩ ⟨n, b⟩) +
        (a * b : Nat) * ∑ i ∈ Finset.range n, simpleClass x (d + 2 * i) := by
  have h := clebschGordan_eq x n d
  rw [Finset.sum_range_succ, show d + 2 * n = n + d + n by omega] at h
  show (a : R) * simpleClass x (n + d) * ((b : R) * simpleClass x n) =
    ((a * b : Nat) : R) * simpleClass x (n + d + n) + _
  push_cast
  linear_combination (a * b : R) * h

end RepresentationRing

open Polynomial in
/-- `V₁ ⊗ V₁ = V₂ ⊕ V₀`, and in the representation ring `ℤ[X]` this isn't the class `V₂` that the
operation `leadingConvolution` gives. -/
theorem leadingConvolution_not_product :
    classOf (X : ℤ[X]) ⟨1, 1⟩ * classOf X ⟨1, 1⟩ = simpleClass X 2 + simpleClass X 0 ∧
      classOf (X : ℤ[X]) ⟨1, 1⟩ * classOf X ⟨1, 1⟩ ≠
        classOf X (leadingConvolution ⟨1, 1⟩ ⟨1, 1⟩) := by
  have h : classOf (X : ℤ[X]) ⟨1, 1⟩ * classOf X ⟨1, 1⟩ = simpleClass X 2 + simpleClass X 0 := by
    simp only [classOf, simpleClass, Nat.cast_one]
    ring
  refine ⟨h, fun h1 => ?_⟩
  have h2 : classOf (X : ℤ[X]) (leadingConvolution ⟨1, 1⟩ ⟨1, 1⟩) = simpleClass X 2 := by
    show ((1 * 1 : Nat) : ℤ[X]) * simpleClass X (1 + 1) = _
    rw [Nat.mul_one, Nat.cast_one, one_mul]
  rw [h, h2] at h1
  exact one_ne_zero (add_eq_left.1 h1 : (1 : ℤ[X]) = 0)

open Polynomial in
/-- The class of `Vₙ` in `ℤ[X]` has the leading term `Xⁿ`. So the classes of the simple objects are
linearly independent, and the multiplicities in a sum are determined by the class. -/
theorem simpleClass_coeff : ∀ n : Nat, (simpleClass (X : ℤ[X]) n).coeff n = 1 ∧
    ∀ k, n < k → (simpleClass (X : ℤ[X]) n).coeff k = 0
  | 0 => ⟨coeff_one_zero, fun k hk => by
      rw [simpleClass, coeff_one, if_neg (by omega)]⟩
  | 1 => ⟨coeff_X_one, fun k hk => by
      rw [simpleClass, coeff_X, if_neg (by omega)]⟩
  | n + 2 => by
    obtain ⟨h1, h2⟩ := simpleClass_coeff (n + 1)
    obtain ⟨_, h3⟩ := simpleClass_coeff n
    constructor
    · rw [simpleClass, coeff_sub, coeff_X_mul, h1, h3 _ (by omega), sub_zero]
    · intro k hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [simpleClass, coeff_sub, coeff_X_mul, h2 j (by omega), h3 _ (by omega), sub_zero]

/-! ## Former names -/

@[deprecated leadingConvolution (since := "2026-12-23"), reducible]
alias convolution := leadingConvolution

@[deprecated supportRadiusLeadingConvolutionPath (since := "2026-12-23"), reducible]
alias supportRadiusConvolutionPath := supportRadiusLeadingConvolutionPath

@[deprecated HeckeObjectMonoidPathData (since := "2026-12-23"), reducible]
alias SphericalHeckeCategoryPathData := HeckeObjectMonoidPathData

@[deprecated leadingConvolutionMonoid (since := "2026-12-23"), reducible]
alias natSphericalHeckeCategory := leadingConvolutionMonoid

@[deprecated leadingConvolution_add_lower_terms (since := "2026-12-23")]
alias convolution_leading_term := leadingConvolution_add_lower_terms

@[deprecated leadingConvolution_not_product (since := "2026-12-23")]
alias convolution_not_product := leadingConvolution_not_product

end SphericalHeckePaths
end GeometricSatake
end ComputationalPaths
