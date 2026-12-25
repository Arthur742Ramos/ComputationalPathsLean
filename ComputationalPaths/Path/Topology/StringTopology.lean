/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# String Topology

This module formalizes string topology using the computational paths framework.
We define free loops as cyclic words in a group, the BV algebra of a circle and
its string bracket, and the Goldman bracket of the torus.

## Mathematical Background

String topology studies algebraic structures on H_*(LM):
- **Free loop space**: LM = Map(S¹, M), the space of free loops
- **Loop product**: H_*(LM) ⊗ H_*(LM) → H_{*-d}(LM) via intersection
- **Chas-Sullivan product**: combines intersection with loop composition
- **BV operator**: Δ : H_*(LM) → H_{*+1}(LM) from S¹ rotation
- **String bracket**: {a,b} = Δ(a·b) - Δ(a)·b - (-1)^|a| a·Δ(b)
- **BV algebra**: graded commutative algebra + BV operator + Leibniz rule

## Main results

- `StringStep.classPath`: moving the base point of a loop conjugates its class
- `delta_squared`, `delta_mul`: the BV operator squares to 0 and has order two, and
  `delta_not_derivation` shows that it is not a derivation
- `bracket_vector_fields`: the bracket of the BV algebra is that of vector fields
- `goldman_antisymm`, `goldman_jacobi`: the Goldman bracket of the torus, and
  `goldman_not_assoc` shows that it isn't associative

## References

- Chas-Sullivan, "String Topology"
- Cohen-Jones-Yan, "The loop homology algebra of spheres"
- Cohen-Voronov, "Notes on String Topology"
- Goldman, "Invariant functions on Lie groups and Hamiltonian flows of surface group
  representations"
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace StringTopologyPaths

universe u

/-! ## Free Loop Space -/

/-- A loop in a space with one point: a word in the elements of the fundamental group. -/
abbrev Loop (G : Type u) : Type u :=
  List G

/-- The class of a based loop. -/
def basedClass {G : Type u} [Group G] (γ : Loop G) : G :=
  γ.prod

/-- The class of a free loop: a conjugacy class. -/
def freeClass {G : Type u} [Group G] (γ : Loop G) : ConjClasses G :=
  ConjClasses.mk (basedClass γ)

/-- The base point moves along the first letter. -/
inductive StringStep {G : Type u} : Loop G → Loop G → Type u
  /-- The first letter moves to the end. -/
  | rotate (g : G) (γ : Loop G) : StringStep (g :: γ) (γ ++ [g])

/-- The class of the free loop doesn't change. -/
noncomputable def StringStep.classPath {G : Type u} [Group G] {γ δ : Loop G}
    (s : StringStep γ δ) : Path (freeClass γ) (freeClass δ) :=
  Path.stepChain (by
    cases s with
    | rotate g γ =>
        refine ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨g⁻¹, ?_⟩)
        simp [basedClass])

/-- The class of the based loop does: in the permutations of three points the products of two
transpositions in both orders are different. -/
theorem based_class_changes :
    ∃ γ δ : Loop (Equiv.Perm (Fin 3)), Nonempty (StringStep γ δ) ∧
      basedClass γ ≠ basedClass δ := by
  refine ⟨[Equiv.swap 0 1, Equiv.swap 1 2], [Equiv.swap 1 2, Equiv.swap 0 1],
    ⟨StringStep.rotate _ [_]⟩, fun h => ?_⟩
  have h1 := congrFun (_root_.congrArg (fun σ : Equiv.Perm (Fin 3) => (σ : Fin 3 → Fin 3)) h) 0
  exact absurd h1 (by decide)

/-! ## BV Algebra -/

/-- A derivation of a commutative ring.  For the loops of a circle the ring is that of Laurent
polynomials in `t`, whose power is the winding number, and the derivation is `t d/dt`. -/
structure LoopDerivation (R : Type u) [CommRing R] where
  /-- The map. -/
  toFun : R →+ R
  /-- The Leibniz rule. -/
  leibniz : ∀ f g, Path (toFun (f * g)) (toFun f * g + f * toFun g)

/-- An element of the loop homology: `even + odd a`, with a class `a` of degree -1 whose
square is 0. -/
@[ext] structure LoopHomology (R : Type u) where
  /-- The part of degree 0. -/
  even : R
  /-- The part of degree -1. -/
  odd : R

namespace LoopHomology

variable {R : Type u} [CommRing R]

/-- The loop product. -/
def mul (x y : LoopHomology R) : LoopHomology R :=
  ⟨x.even * y.even, x.even * y.odd + x.odd * y.even⟩

/-- The loop product is associative. -/
noncomputable def mul_assoc' (x y z : LoopHomology R) :
    Path (mul (mul x y) z) (mul x (mul y z)) :=
  Path.stepChain (by ext <;> simp only [mul] <;> ring)

/-- The unit: the constant loops. -/
noncomputable def one_mul' (x : LoopHomology R) : Path (mul ⟨1, 0⟩ x) x :=
  Path.stepChain (by ext <;> simp [mul])

/-- The BV operator: rotation of the loops. -/
def delta (D : LoopDerivation R) (x : LoopHomology R) : LoopHomology R :=
  ⟨D.toFun x.odd, 0⟩

/-- Its square is 0. -/
noncomputable def delta_squared (D : LoopDerivation R) (x : LoopHomology R) :
    Path (delta D (delta D x)) ⟨0, 0⟩ :=
  Path.stepChain (by
    show (⟨D.toFun 0, 0⟩ : LoopHomology R) = ⟨0, 0⟩
    rw [map_zero])

/-- The BV relation for an odd element and two even ones: the operator has order two. -/
noncomputable def delta_mul (D : LoopDerivation R) (f g h : R) :
    Path (D.toFun (f * g * h))
      (D.toFun (f * g) * h + g * D.toFun (f * h) - D.toFun f * g * h) :=
  Path.stepChain (by
    rw [(D.leibniz (f * g) h).toEq, (D.leibniz f g).toEq, (D.leibniz f h).toEq]
    ring)

/-- The bracket of an odd element `f a` with an even one `g`: the defect of the Leibniz
rule. -/
def bracketEven (D : LoopDerivation R) (f g : R) : R :=
  D.toFun (f * g) - D.toFun f * g

/-- The bracket of two odd elements `f a` and `g a`, as a multiple of `a`. -/
def bracketOdd (D : LoopDerivation R) (f g : R) : R :=
  f * D.toFun g - D.toFun f * g

/-- An odd element `f a` acts as the vector field `f D`. -/
noncomputable def bracketEven_eq (D : LoopDerivation R) (f g : R) :
    Path (bracketEven D f g) (f * D.toFun g) :=
  Path.stepChain (by
    unfold bracketEven
    rw [(D.leibniz f g).toEq]
    ring)

/-- The bracket of odd elements is the commutator of the vector fields. -/
noncomputable def bracket_vector_fields (D : LoopDerivation R) (f g h : R) :
    Path (bracketEven D (bracketOdd D f g) h)
      (bracketEven D f (bracketEven D g h) - bracketEven D g (bracketEven D f h)) :=
  Path.stepChain (by
    simp only [(bracketEven_eq D _ _).toEq]
    rw [(D.leibniz g _).toEq, (D.leibniz f _).toEq]
    unfold bracketOdd
    ring)

/-- The Jacobi identity. -/
noncomputable def bracket_jacobi (D : LoopDerivation R) (f g h : R) :
    Path (bracketOdd D f (bracketOdd D g h) + bracketOdd D g (bracketOdd D h f) +
      bracketOdd D h (bracketOdd D f g)) 0 :=
  Path.stepChain (by
    unfold bracketOdd
    simp only [map_sub, (D.leibniz _ _).toEq]
    ring)

end LoopHomology

/-- The derivation `t d/dt` on polynomials: loops with winding number at least 0. -/
noncomputable def windingDerivation : LoopDerivation (Polynomial Int) where
  toFun := AddMonoidHom.mk' (fun f => Polynomial.X * Polynomial.derivative f) (by
    intro f g
    rw [Polynomial.derivative_add, mul_add])
  leibniz := fun f g => Path.stepChain (by
    show Polynomial.X * Polynomial.derivative (f * g) =
      Polynomial.X * Polynomial.derivative f * g + f * (Polynomial.X * Polynomial.derivative g)
    rw [Polynomial.derivative_mul]
    ring)

/-- It multiplies a loop by its winding number. -/
theorem winding_number (n : Nat) :
    windingDerivation.toFun (Polynomial.X ^ n) = (n : Polynomial Int) * Polynomial.X ^ n := by
  show Polynomial.X * Polynomial.derivative (Polynomial.X ^ n) = _
  rw [Polynomial.derivative_X_pow]
  cases n with
  | zero => simp
  | succ n =>
      simp only [Nat.add_sub_cancel, pow_succ, Polynomial.C_eq_natCast]
      ring

/-- The bracket of loops with winding numbers `m` and `n`: the Witt algebra. -/
theorem witt_bracket (m n : Nat) :
    LoopHomology.bracketOdd windingDerivation (Polynomial.X ^ m) (Polynomial.X ^ n) =
      ((n : Polynomial Int) - (m : Polynomial Int)) * Polynomial.X ^ (m + n) := by
  unfold LoopHomology.bracketOdd
  rw [winding_number, winding_number, pow_add]
  ring

/-- The BV operator is not a derivation: on `t a` and `t` the defect is `t²`. -/
theorem delta_not_derivation :
    LoopHomology.bracketEven windingDerivation Polynomial.X Polynomial.X ≠ 0 := by
  rw [(LoopHomology.bracketEven_eq _ _ _).toEq]
  have h := winding_number 1
  rw [pow_one, Nat.cast_one, one_mul] at h
  rw [h]
  exact mul_ne_zero Polynomial.X_ne_zero Polynomial.X_ne_zero

/-! ## Goldman bracket -/

/-- The intersection number of two classes of loops on the torus. -/
def intersection (a b : Int × Int) : Int :=
  a.1 * b.2 - a.2 * b.1

/-- A multiple of a class of loops. -/
abbrev Term : Type := Int × (Int × Int)

/-- The Goldman bracket of two terms: the intersection number times the class of the product
loop. -/
def goldman (x y : Term) : Term :=
  (x.1 * y.1 * intersection x.2 y.2, x.2 + y.2)

/-- It is antisymmetric. -/
noncomputable def goldman_antisymm (x y : Term) :
    Path (goldman x y) (-(goldman y x).1, (goldman y x).2) :=
  Path.stepChain (Prod.ext (by
    show x.1 * y.1 * intersection x.2 y.2 = -(y.1 * x.1 * intersection y.2 x.2)
    unfold intersection
    ring) (add_comm x.2 y.2))

/-- The three terms of the Jacobi identity have the same class. -/
theorem goldman_jacobi_class (x y z : Term) :
    (goldman x (goldman y z)).2 = (goldman y (goldman z x)).2 ∧
      (goldman y (goldman z x)).2 = (goldman z (goldman x y)).2 := by
  constructor
  · show x.2 + (y.2 + z.2) = y.2 + (z.2 + x.2)
    rw [add_comm x.2, add_assoc]
  · show y.2 + (z.2 + x.2) = z.2 + (x.2 + y.2)
    rw [add_comm y.2, add_assoc]

/-- And their coefficients add up to 0. -/
noncomputable def goldman_jacobi (x y z : Term) :
    Path ((goldman x (goldman y z)).1 + (goldman y (goldman z x)).1 +
      (goldman z (goldman x y)).1) 0 :=
  Path.stepChain (by
    simp only [goldman, intersection, Prod.fst_add, Prod.snd_add]
    ring)

/-- The bracket isn't associative. -/
theorem goldman_not_assoc :
    goldman (1, (1, 0)) (goldman (1, (0, 1)) (1, (0, 1))) ≠
      goldman (goldman (1, (1, 0)) (1, (0, 1))) (1, (0, 1)) := by
  decide

/-- A power of a loop has bracket 0 with the loop. -/
theorem goldman_power (n : Int) (c d : Int) (a : Int × Int) :
    (goldman (c, a) (d, (n * a.1, n * a.2))).1 = 0 := by
  simp only [goldman, intersection]
  ring

end StringTopologyPaths
end Topology
end Path
end ComputationalPaths
