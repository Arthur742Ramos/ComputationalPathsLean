/-
# Deformation Quantization via Computational Paths

This module formalizes the first order of deformation quantization in the
computational paths framework: star products modulo ℏ², the Poisson bracket of a
star product, the brackets of commuting derivations, and the Weyl algebra. The
laws (associativity, Jacobi, Leibniz, the commutation relation) are stated as
computational paths between the two sides.

## Mathematical Background

Deformation quantization replaces the commutative algebra of functions on
a Poisson manifold by a non-commutative associative algebra (star product):
- **Poisson bracket**: {f, g} satisfying Jacobi and Leibniz
- **Star product**: f ★ g = fg + Σ ℏⁿ Bₙ(f, g), associative formal deformation
- **Moyal product**: explicit star product on ℝ²ⁿ; its first term is used here
- **Weyl algebra**: quantization of the polynomial algebra in 2n variables

## Main Results

- `star_assoc_iff`: a star product modulo ℏ² is associative exactly if its first term
  is a Hochschild cocycle.
- `StarProduct.bracket_leibniz`: then the commutator is a derivation in each argument.
- `StarProduct.gauge_bracket`: equivalent star products have the same bracket.
- `PoissonBracket.ofDerivations`: the bracket of two commuting derivations.
- `moyal_bracket`: it is the bracket of the star product with first term `Df · Eg`.
- `weyl`, `weyl_not_clifford`, `no_matrix_ccr`: the commutation relation.

## References

- Kontsevich, "Deformation Quantization of Poisson Manifolds"
- Bayen–Flato–Fronsdal–Lichnerowicz–Sternheimer, "Deformation theory and quantization"
- Cattaneo–Felder, "A path integral approach to the Kontsevich quantization formula"
-/

import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace DeformationQuantization

universe u

variable {A : Type u} [CommRing A]

/-! ## Star products modulo `ℏ²` -/

/-- The star product `(f₀ + ℏ f₁) ★ (g₀ + ℏ g₁)` with the first term `B`, modulo `ℏ²`. -/
def starMul (B : A → A → A) (f g : A × A) : A × A :=
  (f.1 * g.1, f.1 * g.2 + f.2 * g.1 + B f.1 g.1)

/-- The Hochschild coboundary of a bilinear map. -/
def hochschild (B : A → A → A) (f g h : A) : A :=
  f * B g h - B (f * g) h + B f (g * h) - B f g * h

/-- The star product is associative exactly if its first term is a Hochschild cocycle. -/
theorem star_assoc_iff (B : A → A → A) :
    (∀ f g h, starMul B (starMul B f g) h = starMul B f (starMul B g h)) ↔
      ∀ f g h, hochschild B f g h = 0 := by
  constructor
  · intro H f g h
    have h1 := _root_.congrArg Prod.snd (H (f, 0) (g, 0) (h, 0))
    simp only [starMul] at h1
    unfold hochschild
    linear_combination -h1
  · intro H f g h
    have h1 := H f.1 g.1 h.1
    unfold hochschild at h1
    refine Prod.ext (mul_assoc _ _ _) ?_
    simp only [starMul]
    linear_combination -h1

/-- A star product modulo `ℏ²`. -/
structure StarProduct (A : Type u) [CommRing A] where
  /-- The first term. -/
  term : A → A → A
  /-- It is associative. -/
  assoc : ∀ f g h, Path (starMul term (starMul term f g) h) (starMul term f (starMul term g h))

namespace StarProduct

/-- The bracket: the first term of the commutator. -/
def bracket (S : StarProduct A) (f g : A) : A := S.term f g - S.term g f

/-- It is the commutator divided by `ℏ`. -/
noncomputable def commutator (S : StarProduct A) (f g : A) :
    Path (starMul S.term (f, 0) (g, 0) - starMul S.term (g, 0) (f, 0)) (0, S.bracket f g) :=
  Path.stepChain (by
    refine Prod.ext ?_ ?_
    · show f * g - g * f = 0
      ring
    · show f * 0 + 0 * g + S.term f g - (g * 0 + 0 * f + S.term g f) = S.term f g - S.term g f
      ring)

/-- The cocycle condition. -/
theorem cocycle (S : StarProduct A) (f g h : A) : hochschild S.term f g h = 0 :=
  (star_assoc_iff S.term).1 (fun f g h => (S.assoc f g h).toEq) f g h

/-- Associativity implies the Leibniz rule for the bracket. -/
noncomputable def bracket_leibniz (S : StarProduct A) (f g h : A) :
    Path (S.bracket f (g * h)) (S.bracket f g * h + g * S.bracket f h) :=
  Path.stepChain (by
    have h1 := S.cocycle f g h
    have h2 := S.cocycle g f h
    have h3 := S.cocycle g h f
    unfold hochschild at h1 h2 h3
    rw [mul_comm g f] at h2
    rw [mul_comm h f] at h3
    unfold bracket
    linear_combination h1 - h2 + h3)

/-- The equivalent star product for the change of variables `f ↦ f + ℏ φ f`. -/
noncomputable def gauge (S : StarProduct A) (φ : A →+ A) : StarProduct A where
  term := fun f g => S.term f g + (f * φ g - φ (f * g) + φ f * g)
  assoc := fun f g h => Path.stepChain (by
    refine (star_assoc_iff _).2 (fun f g h => ?_) f g h
    have h1 := S.cocycle f g h
    unfold hochschild at h1 ⊢
    beta_reduce
    rw [mul_assoc f g h]
    linear_combination h1)

/-- The change of variables is an isomorphism of the two products. -/
noncomputable def gauge_iso (S : StarProduct A) (φ : A →+ A) (f g : A × A) :
    let T : A × A → A × A := fun x => (x.1, x.2 + φ x.1)
    Path (T (starMul (S.gauge φ).term f g)) (starMul S.term (T f) (T g)) :=
  Path.stepChain (by
    refine Prod.ext rfl ?_
    show f.1 * g.2 + f.2 * g.1 +
        (S.term f.1 g.1 + (f.1 * φ g.1 - φ (f.1 * g.1) + φ f.1 * g.1)) + φ (f.1 * g.1) =
      f.1 * (g.2 + φ g.1) + (f.2 + φ f.1) * g.1 + S.term f.1 g.1
    ring)

/-- Equivalent star products have the same bracket. -/
noncomputable def gauge_bracket (S : StarProduct A) (φ : A →+ A) (f g : A) :
    Path ((S.gauge φ).bracket f g) (S.bracket f g) :=
  Path.stepChain (by
    show S.term f g + (f * φ g - φ (f * g) + φ f * g) -
      (S.term g f + (g * φ f - φ (g * f) + φ g * f)) = S.term f g - S.term g f
    rw [mul_comm g f]
    ring)

end StarProduct

/-! ## Poisson brackets -/

/-- A Poisson bracket on a commutative ring. -/
structure PoissonBracket (A : Type u) [CommRing A] where
  /-- The bracket. -/
  bracket : A → A → A
  /-- Antisymmetry. -/
  antisymm : ∀ f g, Path (bracket f g) (-bracket g f)
  /-- The Leibniz rule. -/
  leibniz : ∀ f g h, Path (bracket f (g * h)) (bracket f g * h + g * bracket f h)
  /-- The Jacobi identity. -/
  jacobi : ∀ f g h, Path (bracket f (bracket g h) + bracket g (bracket h f) +
    bracket h (bracket f g)) 0

/-- The bracket `{f, g} = Df · Eg - Dg · Ef` of two commuting derivations. -/
noncomputable def PoissonBracket.ofDerivations (D E : Derivation Int A A)
    (hDE : ∀ f, D (E f) = E (D f)) : PoissonBracket A where
  bracket := fun f g => D f * E g - D g * E f
  antisymm := fun f g => Path.stepChain (by ring)
  leibniz := fun f g h => Path.stepChain (by
    simp only [Derivation.leibniz, smul_eq_mul]
    ring)
  jacobi := fun f g h => Path.stepChain (by
    simp only [map_sub, Derivation.leibniz, smul_eq_mul, hDE]
    ring)

/-- The star product modulo `ℏ²` with the first term `Df · Eg`. -/
noncomputable def moyal (D E : Derivation Int A A) : StarProduct A where
  term := fun f g => D f * E g
  assoc := fun f g h => Path.stepChain (by
    refine (star_assoc_iff _).2 (fun f g h => ?_) f g h
    unfold hochschild
    simp only [Derivation.leibniz, smul_eq_mul]
    ring)

/-- Its bracket is the Poisson bracket. -/
noncomputable def moyal_bracket (D E : Derivation Int A A) (hDE : ∀ f, D (E f) = E (D f))
    (f g : A) :
    Path ((moyal D E).bracket f g) ((PoissonBracket.ofDerivations D E hDE).bracket f g) :=
  Path.refl _

/-- For the partial derivatives of polynomials in `q` and `p` the bracket of `q` and `p` is 1,
so the star product isn't commutative. -/
noncomputable def canonical_bracket :
    Path ((moyal ((MvPolynomial.pderiv (R := Int) (0 : Fin 2)))
        (MvPolynomial.pderiv (1 : Fin 2))).bracket (MvPolynomial.X 0) (MvPolynomial.X 1)) 1 :=
  Path.stepChain (by
    show MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X 0) *
        MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X 1) -
      MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X 1) *
        MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X 0) = (1 : MvPolynomial (Fin 2) Int)
    rw [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide), zero_mul, sub_zero, mul_one])

/-! ## The Weyl algebra -/

/-- Generators of a Weyl algebra with the canonical commutation relations. -/
structure WeylAlgebra (n : Nat) (W : Type u) [Ring W] where
  /-- The positions. -/
  q : Fin n → W
  /-- The momenta. -/
  p : Fin n → W
  /-- The positions commute. -/
  q_comm : ∀ i j, Path (q i * q j) (q j * q i)
  /-- The momenta commute. -/
  p_comm : ∀ i j, Path (p i * p j) (p j * p i)
  /-- The canonical commutation relation. -/
  ccr : ∀ i j, Path (p i * q j - q j * p i) (if i = j then 1 else 0)

open Polynomial

/-- Polynomials in one variable with multiplication by the variable and the derivative. -/
noncomputable def weyl : WeylAlgebra 1 (AddMonoid.End (Polynomial Int)) where
  q := fun _ => AddMonoidHom.mulLeft X
  p := fun _ => derivative.toAddMonoidHom
  q_comm := fun _ _ => Path.refl _
  p_comm := fun _ _ => Path.refl _
  ccr := fun i j => Path.stepChain (by
    rw [if_pos (Subsingleton.elim i j)]
    ext1 f
    show derivative (X * f) - X * derivative f = f
    rw [derivative_mul, derivative_X, one_mul, add_sub_cancel_right])

/-- The generators don't satisfy the relation with a plus sign, which is that of a Clifford
algebra. -/
theorem weyl_not_clifford : weyl.p 0 * weyl.q 0 + weyl.q 0 * weyl.p 0 ≠ 1 := by
  intro h
  have h1 : derivative (X * X) + X * derivative X = (X : Polynomial Int) :=
    DFunLike.congr_fun h X
  have h2 := _root_.congrArg (Polynomial.eval 1) h1
  rw [derivative_mul, derivative_X] at h2
  simp at h2

/-- No matrices of finite size over the integers satisfy the commutation relation, because the
trace of a commutator is zero. -/
theorem no_matrix_ccr (n k : Nat) :
    IsEmpty (WeylAlgebra (n + 1) (Matrix (Fin (k + 1)) (Fin (k + 1)) Int)) := by
  constructor
  intro X
  have h := _root_.congrArg Matrix.trace (X.ccr 0 0).toEq
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, if_pos rfl, Matrix.trace_one,
    Fintype.card_fin] at h
  exact absurd h (by push_cast; omega)

end DeformationQuantization
end Algebra
end Path
end ComputationalPaths
