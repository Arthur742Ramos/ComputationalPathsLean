/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.HomotopyTheory.OperadicAlgebra.AlgebrasOverOperadsPaths
import ComputationalPaths.HomotopyTheory.OperadicAlgebra.KoszulDualityPaths
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Exchange of inputs, and connectivity by rewrite steps

Two things that the modules on operadic algebras share.

The first is a consequence of equivariance: if a permutation fixes an operation, the value of the
operation on an algebra doesn't change when the inputs are permuted (`fixedOperationPath`). For
functions of two variables on a type, the exchange of the inputs fixes exactly the symmetric
functions (`exchange_fixes_iff`), so it doesn't fix the difference of two integers
(`exchange_moves_subtraction`).

The second are the rewrite steps: the two unit laws and the cancellation of a path with its
inverse on the right, at the root of a path only.

They generate a smaller relation than `RwEq`. The parity of the length of a trace doesn't
change in a step, so a reflexive path and a path with the same endpoints and one entry aren't
related by any chain of steps (`not_connected`). `RwEq` relates them, because it relates all
paths with the same endpoints.
-/

namespace ComputationalPaths
namespace OperadicAlgebra

open Path

universe u v

/-! ## Operations that a permutation fixes -/

/-- If `σ` fixes the operation `θ`, the value of `θ` doesn't change when `σ` permutes the inputs. -/
noncomputable def fixedOperationPath {O : Path.Algebra.OperadTheory.CleanOperad} {A : Type v}
    (D : AlgebraOverOperadPathData O A) {n : Nat} {σ : Path.Algebra.OperadTheory.Perm n}
    {θ : O.ops n} (h : O.action σ θ = θ) (xs : Fin n → A) :
    Path (D.act θ xs) (D.act θ (xs ∘ σ.toFun)) :=
  Path.trans (Path.stepChain (by rw [h])) (D.equivariantPath σ θ xs)

/-- The exchange of the inputs fixes a function of two variables exactly if it is symmetric. -/
theorem exchange_fixes_iff {X : Type u} (f : (Fin 2 → X) → X) :
    (Path.Algebra.OperadPaths.EndomorphismOperad X).action exchange f = f ↔
      ∀ x y, f ![x, y] = f ![y, x] := by
  have e : ∀ xs : Fin 2 → X, xs ∘ exchange.toFun = ![xs 1, xs 0] := fun xs => funext fun i =>
    match i with
    | 0 => rfl
    | 1 => rfl
  constructor
  · intro h x y
    have h1 := (fixedOperationPath (endomorphismAlgebra X) h ![x, y]).toEq
    rw [e] at h1
    exact h1
  · intro h
    funext xs
    show f (xs ∘ exchange.toFun) = f xs
    rw [e, h]
    exact _root_.congrArg f (funext fun i => match i with
      | 0 => rfl
      | 1 => rfl)

/-- The exchange of the inputs doesn't fix the difference of two integers. -/
theorem exchange_moves_subtraction :
    (Path.Algebra.OperadPaths.EndomorphismOperad Int).action exchange (fun xs => xs 0 - xs 1) ≠
      fun xs => xs 0 - xs 1 :=
  fun h => absurd ((exchange_fixes_iff _).1 h 1 0) (by decide)

/-! ## The steps -/

/-- Shared domain-specific rewrite steps for operadic algebra path modules. -/
inductive OperadicPathStep {A : Type u} :
    {a b : A} → Path a b → Path a b → Type (u + 1) where
  | right_unit {a b : A} (p : Path a b) :
      OperadicPathStep (Path.trans p (Path.refl b)) p
  | left_unit {a b : A} (p : Path a b) :
      OperadicPathStep (Path.trans (Path.refl a) p) p
  | inverse_cancel {a b : A} (p : Path a b) :
      OperadicPathStep (Path.trans p (Path.symm p)) (Path.refl a)

/-- Interpret an operadic infrastructure step as a primitive `Path.Step`. -/
noncomputable def OperadicPathStep.toStep {A : Type u} {a b : A} {p q : Path a b}
    (s : OperadicPathStep p q) : Path.Step p q :=
  match s with
  | .right_unit p => Path.Step.trans_refl_right p
  | .left_unit p => Path.Step.trans_refl_left p
  | .inverse_cancel p => Path.Step.trans_symm p

/-- Lift a shared operadic infrastructure step to rewrite equivalence. -/
noncomputable def rweq_of_operadic_step {A : Type u} {a b : A}
    {p q : Path a b} (s : OperadicPathStep p q) : RwEq p q :=
  rweq_of_step (OperadicPathStep.toStep s)

/-- Translate legacy operad-algebra steps to shared operadic infrastructure. -/
noncomputable def OperadicPathStep.ofOperadAlgebraStep {A : Type u} {a b : A} {p q : Path a b}
    (s : OperadAlgebraStep p q) : OperadicPathStep p q :=
  match s with
  | .right_unit p => OperadicPathStep.right_unit p
  | .left_unit p => OperadicPathStep.left_unit p
  | .inverse_cancel p => OperadicPathStep.inverse_cancel p

/-- Translate legacy Koszul steps to shared operadic infrastructure. -/
noncomputable def OperadicPathStep.ofKoszulStep {A : Type u} {a b : A} {p q : Path a b}
    (s : KoszulStep p q) : OperadicPathStep p q :=
  match s with
  | .right_unit p => OperadicPathStep.right_unit p
  | .left_unit p => OperadicPathStep.left_unit p
  | .inverse_cancel p => OperadicPathStep.inverse_cancel p

/-- Shared infrastructure recovers rewrite equivalence for legacy operad-algebra steps. -/
noncomputable def rweq_of_operad_algebra_step_infra {A : Type u} {a b : A}
    {p q : Path a b} (s : OperadAlgebraStep p q) : RwEq p q :=
  rweq_of_operadic_step (OperadicPathStep.ofOperadAlgebraStep s)

/-- Shared infrastructure recovers rewrite equivalence for legacy Koszul steps. -/
noncomputable def rweq_of_koszul_step_infra {A : Type u} {a b : A}
    {p q : Path a b} (s : KoszulStep p q) : RwEq p q :=
  rweq_of_operadic_step (OperadicPathStep.ofKoszulStep s)

/-! ## An invariant of the steps -/

/-- The relation between paths generated by the steps, forwards and backwards. -/
inductive OperadicConnected {A : Type u} {a b : A} : Path a b → Path a b → Prop
  | refl (p : Path a b) : OperadicConnected p p
  | step {p q r : Path a b} : OperadicPathStep p q → OperadicConnected q r → OperadicConnected p r
  | back {p q r : Path a b} : OperadicPathStep q p → OperadicConnected q r → OperadicConnected p r

/-- A step doesn't change the parity of the length of the trace. -/
theorem OperadicPathStep.parity {A : Type u} {a b : A} {p q : Path a b}
    (s : OperadicPathStep p q) : p.steps.length % 2 = q.steps.length % 2 := by
  cases s with
  | right_unit p => simp [Path.trans, Path.refl]
  | left_unit p => simp [Path.trans, Path.refl]
  | inverse_cancel p =>
    simp [Path.trans, Path.refl, Path.symm]
    omega

/-- Paths that are connected by steps have traces of the same parity. -/
theorem OperadicConnected.parity {A : Type u} {a b : A} {p q : Path a b}
    (h : OperadicConnected p q) : p.steps.length % 2 = q.steps.length % 2 := by
  induction h with
  | refl => rfl
  | step s _ ih => exact s.parity.trans ih
  | back s _ ih => exact s.parity.symm.trans ih

/-- The path with one entry from `a` to `a` isn't connected with the reflexive path. -/
theorem not_connected {A : Type u} (a : A) :
    ¬ OperadicConnected (Path.stepChain (rfl : a = a)) (Path.refl a) :=
  fun h => absurd h.parity (by simp [Path.stepChain, Path.refl])

end OperadicAlgebra
end ComputationalPaths
