/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Algebra.OperadPaths
import ComputationalPaths.Path.Algebra.OperadTheory
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.BigOperators.Fin

/-!
# Algebras over operads

An algebra over an operad has an operation on `A` for each abstract operation, with a unit
law, an associativity law and equivariance. The symmetric groups act on the abstract operations
from the left, so the operation `σ θ` permutes the inputs by `σ`. Associativity says that a
composite operation acts by substitution.

## Key Results

- `endomorphismAlgebra`: the functions of several variables act on their domain
- `toEndomorphism`: an algebra is a morphism to the operad of these functions
- `commutativeAlgebra`: the sums in a commutative monoid, over the operad with one operation
  in each arity
- `subtraction_not_equivariant`: the difference of two integers isn't such an operation
- `inverse_convention_fails`: with the inverse permutation on the inputs, functions of three
  variables wouldn't act on their domain

## References

- Loday and Vallette, "Algebraic Operads", Chapter 5
-/

namespace ComputationalPaths
namespace OperadicAlgebra

open Path

universe u v w

/-- Domain-specific rewrite steps for operadic algebra coherence paths. -/
inductive OperadAlgebraStep {A : Type u} :
    {a b : A} → Path a b → Path a b → Type (u + 1) where
  | right_unit {a b : A} (p : Path a b) :
      OperadAlgebraStep (Path.trans p (Path.refl b)) p
  | left_unit {a b : A} (p : Path a b) :
      OperadAlgebraStep (Path.trans (Path.refl a) p) p
  | inverse_cancel {a b : A} (p : Path a b) :
      OperadAlgebraStep (Path.trans p (Path.symm p)) (Path.refl a)

/-- Interpret an operadic-algebra domain step as a primitive `Path.Step`. -/
noncomputable def OperadAlgebraStep.toStep {A : Type u} {a b : A} {p q : Path a b}
    (s : OperadAlgebraStep p q) : Path.Step p q :=
  match s with
  | .right_unit p => Path.Step.trans_refl_right p
  | .left_unit p => Path.Step.trans_refl_left p
  | .inverse_cancel p => Path.Step.trans_symm p

/-- Lift an operadic-algebra normalization step to rewrite equivalence. -/
noncomputable def rweq_of_operad_algebra_step {A : Type u} {a b : A}
    {p q : Path a b} (s : OperadAlgebraStep p q) : RwEq p q :=
  rweq_of_step (OperadAlgebraStep.toStep s)

/-- Algebra over an operad with path-preserving coherence witnesses. -/
structure AlgebraOverOperadPathData
    (O : Path.Algebra.OperadTheory.CleanOperad) (A : Type v) where
  /-- Operad action on arity-indexed tuples. -/
  act : {n : Nat} → O.ops n → (Fin n → A) → A
  /-- Action of the operadic unit. -/
  unitActionPath : ∀ x : A, Path (act O.unit (fun _ => x)) x
  /-- Equivariance under symmetric-group action. -/
  equivariantPath :
    {n : Nat} → ∀ (σ : Path.Algebra.OperadTheory.Perm n) (θ : O.ops n) (xs : Fin n → A),
      Path (act (O.action σ θ) xs) (act θ (xs ∘ σ.toFun))
  /-- A composite operation acts by substitution. -/
  compositionPath :
    {n N : Nat} → ∀ (θ : O.ops n) (k : Fin n → Nat) (φ : ∀ j, O.ops (k j))
      (e : Path.Algebra.OperadTheory.InputLabelling k N) (xs : Fin N → A),
      Path (act (O.comp θ k φ e) xs)
        (act θ (fun j => act (φ j) (fun i => xs (e.toFun j i))))
  /-- Right-unit normalization for unit action. -/
  unitActionStep :
    ∀ x : A,
      OperadAlgebraStep
        (Path.trans (unitActionPath x) (Path.refl x))
        (unitActionPath x)
  /-- Left-unit normalization for equivariance witness. -/
  equivariantStep :
    {n : Nat} → ∀ (σ : Path.Algebra.OperadTheory.Perm n) (θ : O.ops n) (xs : Fin n → A),
      OperadAlgebraStep
        (Path.trans (Path.refl (act (O.action σ θ) xs)) (equivariantPath σ θ xs))
        (equivariantPath σ θ xs)

namespace AlgebraOverOperadPathData

variable {O : Path.Algebra.OperadTheory.CleanOperad}
variable {A : Type v}
variable (D : AlgebraOverOperadPathData O A)

/-- The path `unitActionPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def unit_action_rweq (x : A) :
    RwEq
      (Path.trans (D.unitActionPath x) (Path.refl x))
      (D.unitActionPath x) :=
  rweq_of_operad_algebra_step (D.unitActionStep x)

/-- The reflexive path, composed with `equivariantPath`, reduces to `equivariantPath`. -/
noncomputable def equivariant_rweq
    {n : Nat} (σ : Path.Algebra.OperadTheory.Perm n) (θ : O.ops n) (xs : Fin n → A) :
    RwEq
      (Path.trans (Path.refl (D.act (O.action σ θ) xs)) (D.equivariantPath σ θ xs))
      (D.equivariantPath σ θ xs) :=
  rweq_of_operad_algebra_step (D.equivariantStep σ θ xs)

/-- Round-trip path for a symmetry action witness. -/
noncomputable def actionRoundTrip
    {n : Nat} (σ : Path.Algebra.OperadTheory.Perm n) (θ : O.ops n) (xs : Fin n → A) :
    Path (D.act (O.action σ θ) xs) (D.act (O.action σ θ) xs) :=
  Path.trans (D.equivariantPath σ θ xs) (Path.symm (D.equivariantPath σ θ xs))

/-- The loop that moves a permutation across the action and back is trivial. -/
noncomputable def action_roundtrip_rweq
    {n : Nat} (σ : Path.Algebra.OperadTheory.Perm n) (θ : O.ops n) (xs : Fin n → A) :
    RwEq (D.actionRoundTrip σ θ xs) (Path.refl (D.act (O.action σ θ) xs)) := by
  unfold actionRoundTrip
  exact rweq_cmpA_inv_right (D.equivariantPath σ θ xs)

/-- Transport operad action data along a map of carrier types. -/
noncomputable def mapPath {B : Type w} (f : A → B) {x y : A} (p : Path x y) : Path (f x) (f y) :=
  Path.congrArg f p

end AlgebraOverOperadPathData

/-- The trivial path-preserving algebra over any operad. -/
noncomputable def AlgebraOverOperadPathData.trivial (O : Path.Algebra.OperadTheory.CleanOperad) :
    AlgebraOverOperadPathData O Unit where
  act := fun _ _ => ()
  unitActionPath := fun _ => Path.refl ()
  equivariantPath := fun _ _ _ => Path.refl ()
  compositionPath := fun _ _ _ _ _ => Path.refl ()
  unitActionStep := fun _ => OperadAlgebraStep.right_unit (Path.refl ())
  equivariantStep := fun _ _ _ => OperadAlgebraStep.left_unit (Path.refl ())

/-- Upgrade an `OperadTheory.OperadAlgebra` to path-preserving coherence data.  The unit path
can be chosen; `Path.stepChain (alg.act_unit x)` is always one. -/
noncomputable def AlgebraOverOperadPathData.ofOperadAlgebra
    (O : Path.Algebra.OperadTheory.CleanOperad)
    (alg : Path.Algebra.OperadTheory.OperadAlgebra O)
    (unitPath : ∀ x : alg.carrier, Path (alg.act O.unit (fun _ => x)) x) :
    AlgebraOverOperadPathData O alg.carrier where
  act := alg.act
  unitActionPath := unitPath
  equivariantPath := fun σ θ xs => Path.stepChain (alg.equivariant σ θ xs)
  compositionPath := fun θ k φ e xs => Path.stepChain (alg.act_comp θ k φ e xs)
  unitActionStep := fun x => OperadAlgebraStep.right_unit (unitPath x)
  equivariantStep := fun σ θ xs =>
    OperadAlgebraStep.left_unit (Path.stepChain (alg.equivariant σ θ xs))

/-- Path-preserving morphism between operadic algebras. -/
structure OperadAlgebraMorphismPathData
    {O : Path.Algebra.OperadTheory.CleanOperad}
    {A B : Type v}
    (X : AlgebraOverOperadPathData O A)
    (Y : AlgebraOverOperadPathData O B) where
  /-- Underlying map of carriers. -/
  toFun : A → B
  /-- Compatibility with operad action, as a computational path. -/
  mapActionPath :
    {n : Nat} → ∀ (θ : O.ops n) (xs : Fin n → A),
      Path (toFun (X.act θ xs)) (Y.act θ (toFun ∘ xs))
  /-- Right-unit normalization for compatibility paths. -/
  mapActionStep :
    {n : Nat} → ∀ (θ : O.ops n) (xs : Fin n → A),
      OperadAlgebraStep
        (Path.trans (mapActionPath θ xs)
          (Path.refl (Y.act θ (toFun ∘ xs))))
        (mapActionPath θ xs)

namespace OperadAlgebraMorphismPathData

variable {O : Path.Algebra.OperadTheory.CleanOperad}
variable {A B : Type v}
variable {X : AlgebraOverOperadPathData O A}
variable {Y : AlgebraOverOperadPathData O B}
variable (f : OperadAlgebraMorphismPathData X Y)

/-- The path `mapActionPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def map_action_rweq
    {n : Nat} (θ : O.ops n) (xs : Fin n → A) :
    RwEq
      (Path.trans (f.mapActionPath θ xs)
        (Path.refl (Y.act θ (f.toFun ∘ xs))))
      (f.mapActionPath θ xs) :=
  rweq_of_operad_algebra_step (f.mapActionStep θ xs)

/-- Identity path-preserving operadic algebra morphism. -/
noncomputable def id (X : AlgebraOverOperadPathData O A) :
    OperadAlgebraMorphismPathData X X where
  toFun := _root_.id
  mapActionPath := fun _ _ => Path.refl _
  mapActionStep := fun _ _ => OperadAlgebraStep.right_unit (Path.refl _)

end OperadAlgebraMorphismPathData

/-! ## Examples -/

/-- The functions of several variables on `X` act on `X`. -/
noncomputable def endomorphismAlgebra (X : Type u) :
    AlgebraOverOperadPathData (Path.Algebra.OperadPaths.EndomorphismOperad X) X where
  act := fun f xs => f xs
  unitActionPath := fun x => Path.refl x
  equivariantPath := fun σ f xs => Path.refl (f (xs ∘ σ.toFun))
  compositionPath := fun _ _ _ _ _ => Path.refl _
  unitActionStep := fun _ => OperadAlgebraStep.right_unit _
  equivariantStep := fun _ _ _ => OperadAlgebraStep.left_unit _

/-- An algebra over `O` on the type `A` gives a morphism from `O` to the operad of functions of
several variables on `A`. -/
noncomputable def AlgebraOverOperadPathData.toEndomorphism
    {O : Path.Algebra.OperadTheory.CleanOperad.{u}} {A : Type u}
    (D : AlgebraOverOperadPathData O A) :
    Path.Algebra.OperadTheory.OperadMorphism O (Path.Algebra.OperadPaths.EndomorphismOperad A) where
  map := fun θ xs => D.act θ xs
  map_unit := by
    funext xs
    have h : xs = fun _ => xs 0 := funext fun i => _root_.congrArg xs (Subsingleton.elim i 0)
    rw [h]
    exact (D.unitActionPath (xs 0)).toEq
  map_equivariant := fun σ θ => funext fun xs => (D.equivariantPath σ θ xs).toEq
  map_comp := fun θ k φ e => funext fun xs => (D.compositionPath θ k φ e xs).toEq

/-- A permutation as an equivalence. -/
def permEquiv {n : Nat} (σ : Path.Algebra.OperadTheory.Perm n) : Fin n ≃ Fin n :=
  ⟨σ.toFun, σ.invFun, σ.left_inv, σ.right_inv⟩

/-- The sum over all inputs of a composite is the sum of the partial sums. -/
theorem sum_labelling {M : Type v} [AddCommMonoid M] {n N : Nat} {k : Fin n → Nat}
    (e : Path.Algebra.OperadTheory.InputLabelling k N) (xs : Fin N → M) :
    ∑ x, xs x = ∑ j, ∑ i, xs (e.toFun j i) := by
  have hb : Function.Bijective (fun z : Σ j, Fin (k j) => e.toFun z.1 z.2) :=
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h => e.inj h, fun x => by
      obtain ⟨j, i, h⟩ := e.surj x
      exact ⟨⟨j, i⟩, h⟩⟩
  rw [← hb.sum_comp xs, ← Finset.univ_sigma_univ, Finset.sum_sigma]

/-- In a commutative monoid the sum of `n` elements is the only operation of arity `n`. -/
noncomputable def commutativeAlgebra (M : Type v) [AddCommMonoid M] :
    AlgebraOverOperadPathData Path.Algebra.OperadTheory.CleanOperad.trivial M where
  act := fun _ xs => ∑ i, xs i
  unitActionPath := fun _ => Path.stepChain (Fin.sum_univ_one _)
  equivariantPath := fun σ _ xs => Path.stepChain (Equiv.sum_comp (permEquiv σ) xs).symm
  compositionPath := fun _ _ _ e xs => Path.stepChain (sum_labelling e xs)
  unitActionStep := fun _ => OperadAlgebraStep.right_unit _
  equivariantStep := fun _ _ _ => OperadAlgebraStep.left_unit _

/-- The exchange of two inputs. -/
def exchange : Path.Algebra.OperadTheory.Perm 2 :=
  ⟨![1, 0], ![1, 0], by decide, by decide⟩

/-- The difference of two integers isn't an operation over the operad with one operation in each
arity. -/
theorem subtraction_not_equivariant :
    ¬ ∃ D : AlgebraOverOperadPathData Path.Algebra.OperadTheory.CleanOperad.trivial Int,
      ∀ xs : Fin 2 → Int, D.act (n := 2) () xs = xs 0 - xs 1 := by
  rintro ⟨D, h⟩
  have h1 := (D.equivariantPath exchange () ![1, 0]).toEq
  have h2 : (![1, 0] : Fin 2 → Int) 0 - (![1, 0] : Fin 2 → Int) 1 =
      (![1, 0] : Fin 2 → Int) 1 - (![1, 0] : Fin 2 → Int) 0 :=
    (h _).symm.trans (h1.trans (h _))
  exact absurd h2 (by decide)

/-- The rotation of three inputs. -/
def rotation : Path.Algebra.OperadTheory.Perm 3 :=
  ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

/-- With the inverse permutation in the law of equivariance, the functions of three variables on
the integers wouldn't act on the integers. -/
theorem inverse_convention_fails :
    ¬ ∀ (f : (Fin 3 → Int) → Int) (xs : Fin 3 → Int),
      (Path.Algebra.OperadPaths.EndomorphismOperad Int).action rotation f xs =
        f (xs ∘ rotation.invFun) := by
  intro h
  have h1 : ![(1 : Int), 2, 3] (rotation.toFun 0) = ![(1 : Int), 2, 3] (rotation.invFun 0) :=
    h (fun v => v 0) ![1, 2, 3]
  exact absurd h1 (by decide)

end OperadicAlgebra
end ComputationalPaths
