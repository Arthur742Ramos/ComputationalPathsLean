/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Deformation Quantization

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
- **Moyal product**: explicit star product on ℝ²ⁿ with the first term
  `½ (Df · Eg - Dg · Ef)`.  Here the standard-ordered product with the first term
  `Df · Eg` is used, which needs no division by 2 and has the same bracket
- **Weyl algebra**: quantization of the polynomial algebra in 2n variables

## Main Results

- `star_assoc_iff`: a star product modulo ℏ² is associative exactly if its first term
  is a Hochschild cocycle.
- `starMul_add`, `add_starMul`: it is distributive if the first term is additive.
- `StarProduct.bracket_leibniz`: then the commutator is a derivation in each argument.
- `StarProduct.gauge_bracket`: equivalent star products have the same bracket.
- `PoissonBracket.ofDerivations`: the bracket of two commuting derivations.
- `standardOrdered_bracket`: it is the bracket of the star product with first term
  `Df · Eg`.
- `weyl`, `weyl_not_clifford`, `no_matrix_ccr`: the commutation relation.

## References

- Kontsevich, "Deformation Quantization of Poisson Manifolds"
- Bayen–Flato–Fronsdal–Lichnerowicz–Sternheimer, "Deformation theory and quantization"
- Cattaneo–Felder, "A path integral approach to the Kontsevich quantization formula"
-/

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

/-- The Hochschild coboundary of a map of two arguments. -/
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

/-- The star product is distributive on the left if its first term is additive in the second
argument. -/
theorem starMul_add (B : A →+ A →+ A) (f g h : A × A) :
    starMul (fun a b => B a b) f (g + h) =
      starMul (fun a b => B a b) f g + starMul (fun a b => B a b) f h := by
  refine Prod.ext (mul_add _ _ _) ?_
  show f.1 * (g.2 + h.2) + f.2 * (g.1 + h.1) + B f.1 (g.1 + h.1) =
    f.1 * g.2 + f.2 * g.1 + B f.1 g.1 + (f.1 * h.2 + f.2 * h.1 + B f.1 h.1)
  rw [map_add]
  ring

/-- It is distributive on the right if its first term is additive in the first argument. -/
theorem add_starMul (B : A →+ A →+ A) (f g h : A × A) :
    starMul (fun a b => B a b) (f + g) h =
      starMul (fun a b => B a b) f h + starMul (fun a b => B a b) g h := by
  refine Prod.ext (add_mul _ _ _) ?_
  show (f.1 + g.1) * h.2 + (f.2 + g.2) * h.1 + B (f.1 + g.1) h.1 =
    f.1 * h.2 + f.2 * h.1 + B f.1 h.1 + (g.1 * h.2 + g.2 * h.1 + B g.1 h.1)
  rw [map_add, AddMonoidHom.add_apply]
  ring

/-- A map of two arguments that is additive in each, as a homomorphism. -/
def biadditive (B : A → A → A) (add_right : ∀ f g h, B f (g + h) = B f g + B f h)
    (add_left : ∀ f g h, B (f + g) h = B f h + B g h) : A →+ A →+ A :=
  AddMonoidHom.mk' (fun f => AddMonoidHom.mk' (B f) (add_right f))
    (fun f g => AddMonoidHom.ext (fun h => add_left f g h))

/-- A star product modulo `ℏ²`: an associative product that is distributive by `starMul_add`
and `add_starMul`. -/
structure StarProduct (A : Type u) [CommRing A] where
  /-- The first term.  It is additive in each argument. -/
  term : A →+ A →+ A
  /-- The product is associative. -/
  assoc : ∀ f g h, Path
    (starMul (fun a b => term a b) (starMul (fun a b => term a b) f g) h)
    (starMul (fun a b => term a b) f (starMul (fun a b => term a b) g h))

namespace StarProduct

/-- The product. -/
def mul (S : StarProduct A) (f g : A × A) : A × A := starMul (fun a b => S.term a b) f g

/-- The bracket: the first term of the commutator. -/
def bracket (S : StarProduct A) (f g : A) : A := S.term f g - S.term g f

/-- It is the commutator divided by `ℏ`. -/
noncomputable def commutator (S : StarProduct A) (f g : A) :
    Path (S.mul (f, 0) (g, 0) - S.mul (g, 0) (f, 0)) (0, S.bracket f g) :=
  Path.stepChain (by
    refine Prod.ext ?_ ?_
    · show f * g - g * f = 0
      ring
    · show f * 0 + 0 * g + S.term f g - (g * 0 + 0 * f + S.term g f) = S.term f g - S.term g f
      ring)

/-- The cocycle condition. -/
theorem cocycle (S : StarProduct A) (f g h : A) :
    f * S.term g h - S.term (f * g) h + S.term f (g * h) - S.term f g * h = 0 :=
  (star_assoc_iff (fun a b => S.term a b)).1 (fun f g h => (S.assoc f g h).toEq) f g h

/-- Associativity implies the Leibniz rule for the bracket. -/
noncomputable def bracket_leibniz (S : StarProduct A) (f g h : A) :
    Path (S.bracket f (g * h)) (S.bracket f g * h + g * S.bracket f h) :=
  Path.stepChain (by
    have h1 := S.cocycle f g h
    have h2 := S.cocycle g f h
    have h3 := S.cocycle g h f
    rw [mul_comm g f] at h2
    rw [mul_comm h f] at h3
    unfold bracket
    linear_combination h1 - h2 + h3)

/-- The equivalent star product for the change of variables `f ↦ f + ℏ φ f`. -/
noncomputable def gauge (S : StarProduct A) (φ : A →+ A) : StarProduct A where
  term := biadditive (fun f g => S.term f g + (f * φ g - φ (f * g) + φ f * g))
    (fun f g h => by
      simp only [map_add, mul_add]
      ring)
    (fun f g h => by
      simp only [map_add, add_mul, AddMonoidHom.add_apply]
      ring)
  assoc := fun f g h => Path.stepChain (by
    refine (star_assoc_iff _).2 (fun f g h => ?_) f g h
    have h1 := S.cocycle f g h
    show f * (S.term g h + (g * φ h - φ (g * h) + φ g * h)) -
        (S.term (f * g) h + (f * g * φ h - φ (f * g * h) + φ (f * g) * h)) +
        (S.term f (g * h) + (f * φ (g * h) - φ (f * (g * h)) + φ f * (g * h))) -
        (S.term f g + (f * φ g - φ (f * g) + φ f * g)) * h = 0
    rw [mul_assoc f g h]
    linear_combination h1)

/-- The change of variables is an isomorphism of the two products. -/
noncomputable def gauge_iso (S : StarProduct A) (φ : A →+ A) (f g : A × A) :
    let T : A × A → A × A := fun x => (x.1, x.2 + φ x.1)
    Path (T ((S.gauge φ).mul f g)) (S.mul (T f) (T g)) :=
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

/-- A Poisson bracket on a commutative ring: a Lie bracket that satisfies the Leibniz rule. -/
structure PoissonBracket (A : Type u) [CommRing A] where
  /-- The bracket. -/
  bracket : A → A → A
  /-- It is additive in the first argument. -/
  add_left : ∀ f g h, Path (bracket (f + g) h) (bracket f h + bracket g h)
  /-- It is additive in the second argument. -/
  add_right : ∀ f g h, Path (bracket f (g + h)) (bracket f g + bracket f h)
  /-- It is alternating.  In characteristic 2 this is stronger than `antisymm`. -/
  bracket_self : ∀ f, Path (bracket f f) 0
  /-- The Leibniz rule. -/
  leibniz : ∀ f g h, Path (bracket f (g * h)) (bracket f g * h + g * bracket f h)
  /-- The Jacobi identity. -/
  jacobi : ∀ f g h, Path (bracket f (bracket g h) + bracket g (bracket h f) +
    bracket h (bracket f g)) 0

/-- Antisymmetry. -/
noncomputable def PoissonBracket.antisymm (P : PoissonBracket A) (f g : A) :
    Path (P.bracket f g) (-P.bracket g f) :=
  Path.stepChain (by
    have h := (P.bracket_self (f + g)).toEq
    rw [(P.add_left f g (f + g)).toEq, (P.add_right f f g).toEq, (P.add_right g f g).toEq,
      (P.bracket_self f).toEq, (P.bracket_self g).toEq, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h)

/-- The bracket `{f, g} = Df · Eg - Dg · Ef` of two commuting derivations. -/
noncomputable def PoissonBracket.ofDerivations (D E : Derivation Int A A)
    (hDE : ∀ f, D (E f) = E (D f)) : PoissonBracket A where
  bracket := fun f g => D f * E g - D g * E f
  add_left := fun f g h => Path.stepChain (by
    simp only [map_add]
    ring)
  add_right := fun f g h => Path.stepChain (by
    simp only [map_add]
    ring)
  bracket_self := fun f => Path.stepChain (sub_self _)
  leibniz := fun f g h => Path.stepChain (by
    simp only [Derivation.leibniz, smul_eq_mul]
    ring)
  jacobi := fun f g h => Path.stepChain (by
    simp only [map_sub, Derivation.leibniz, smul_eq_mul, hDE]
    ring)

/-- The standard-ordered star product modulo `ℏ²`, with the first term `Df · Eg`.  The Moyal
product has the first term `½ (Df · Eg - Dg · Ef)` instead. -/
noncomputable def standardOrdered (D E : Derivation Int A A) : StarProduct A where
  term := biadditive (fun f g => D f * E g)
    (fun f g h => by simp only [map_add, mul_add])
    (fun f g h => by simp only [map_add, add_mul])
  assoc := fun f g h => Path.stepChain (by
    refine (star_assoc_iff _).2 (fun f g h => ?_) f g h
    show f * (D g * E h) - D (f * g) * E h + D f * E (g * h) - D f * E g * h = 0
    simp only [Derivation.leibniz, smul_eq_mul]
    ring)

/-- Its bracket is the Poisson bracket. -/
noncomputable def standardOrdered_bracket (D E : Derivation Int A A)
    (hDE : ∀ f, D (E f) = E (D f)) (f g : A) :
    Path ((standardOrdered D E).bracket f g) ((PoissonBracket.ofDerivations D E hDE).bracket f g) :=
  Path.refl _

/-- For the partial derivatives of polynomials in `q` and `p` the bracket of `q` and `p` is 1,
so the star product isn't commutative. -/
noncomputable def canonical_bracket :
    Path ((standardOrdered ((MvPolynomial.pderiv (R := Int) (0 : Fin 2)))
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
