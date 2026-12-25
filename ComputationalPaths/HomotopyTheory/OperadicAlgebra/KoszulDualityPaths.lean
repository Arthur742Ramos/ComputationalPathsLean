/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.HomotopyTheory.OperadicAlgebra.AlgebrasOverOperadsPaths
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Koszul duality

The data here are a bijection between two types, called the bar and the cobar map, and an
action of an operad on each side that the bar map preserves. In the theory of Koszul
duality the two maps are inverse only up to quasi-isomorphism, which isn't part of the data.

## Key Results

- `dualAlgebra`: the action on the second type is an algebra too
- `dualActPath`: it is determined by the action on the first type
- `deMorgan`: negation exchanges "all" and "some" on truth values
- `identity_not_duality`: the identity doesn't exchange them

## References

- Loday and Vallette, "Algebraic Operads", Chapter 7
-/

namespace ComputationalPaths
namespace OperadicAlgebra

open Path

universe u v w

/-- Domain-specific rewrite steps for Koszul duality path witnesses. -/
inductive KoszulStep {A : Type u} :
    {a b : A} → Path a b → Path a b → Type (u + 1) where
  | right_unit {a b : A} (p : Path a b) :
      KoszulStep (Path.trans p (Path.refl b)) p
  | left_unit {a b : A} (p : Path a b) :
      KoszulStep (Path.trans (Path.refl a) p) p
  | inverse_cancel {a b : A} (p : Path a b) :
      KoszulStep (Path.trans p (Path.symm p)) (Path.refl a)

/-- Interpret a Koszul-domain step as a primitive `Path.Step`. -/
noncomputable def KoszulStep.toStep {A : Type u} {a b : A} {p q : Path a b}
    (s : KoszulStep p q) : Path.Step p q :=
  match s with
  | .right_unit p => Path.Step.trans_refl_right p
  | .left_unit p => Path.Step.trans_refl_left p
  | .inverse_cancel p => Path.Step.trans_symm p

/-- Lift Koszul-domain steps to rewrite equivalence. -/
noncomputable def rweq_of_koszul_step {A : Type u} {a b : A}
    {p q : Path a b} (s : KoszulStep p q) : RwEq p q :=
  rweq_of_step (KoszulStep.toStep s)

/-- Bar/cobar duality package with path-preserving unit/counit witnesses. -/
structure BarCobarDualityPathData (A : Type u) (C : Type v) where
  /-- Bar map from algebra-side data to coalgebra-side data. -/
  bar : A → C
  /-- Cobar map back to the algebra side. -/
  cobar : C → A
  /-- Unit of the duality as a computational path. -/
  unitPath : ∀ a : A, Path (cobar (bar a)) a
  /-- Counit of the duality as a computational path. -/
  counitPath : ∀ c : C, Path (bar (cobar c)) c
  /-- Right-unit normalization on unit paths. -/
  unitStep :
    ∀ a : A,
      KoszulStep (Path.trans (unitPath a) (Path.refl a)) (unitPath a)
  /-- Left-unit normalization on counit paths. -/
  counitStep :
    ∀ c : C,
      KoszulStep
        (Path.trans (Path.refl (bar (cobar c))) (counitPath c))
        (counitPath c)

namespace BarCobarDualityPathData

variable {A : Type u} {C : Type v}
variable (D : BarCobarDualityPathData A C)

/-- The path `unitPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def unit_rweq (a : A) :
    RwEq (Path.trans (D.unitPath a) (Path.refl a)) (D.unitPath a) :=
  rweq_of_koszul_step (D.unitStep a)

/-- The reflexive path, composed with `counitPath`, reduces to `counitPath`. -/
noncomputable def counit_rweq (c : C) :
    RwEq
      (Path.trans (Path.refl (D.bar (D.cobar c))) (D.counitPath c))
      (D.counitPath c) :=
  rweq_of_koszul_step (D.counitStep c)

/-- Round-trip path at the algebra side. -/
noncomputable def algebraRoundTrip (a : A) : Path (D.cobar (D.bar a)) (D.cobar (D.bar a)) :=
  Path.trans (D.unitPath a) (Path.symm (D.unitPath a))

/-- The loop from the unit and its inverse is trivial. -/
noncomputable def algebra_roundtrip_rweq (a : A) :
    RwEq (D.algebraRoundTrip a) (Path.refl (D.cobar (D.bar a))) := by
  unfold algebraRoundTrip
  exact rweq_cmpA_inv_right (D.unitPath a)

/-- Transport a path through the bar map. -/
noncomputable def mapBar {x y : A} (p : Path x y) : Path (D.bar x) (D.bar y) :=
  Path.congrArg D.bar p

end BarCobarDualityPathData

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- Operadic algebra equipped with Koszul duality data and bar compatibility. -/
structure KoszulOperadicAlgebraPathData
    (O : Path.Algebra.OperadTheory.CleanOperad) where
  /-- Algebra carrier. -/
  carrier : Type v
  /-- Dual coalgebra carrier. -/
  dualCarrier : Type w
  /-- Path-preserving operad action on the algebra side. -/
  algebra : AlgebraOverOperadPathData O carrier
  /-- Path-preserving bar/cobar duality package. -/
  duality : BarCobarDualityPathData carrier dualCarrier
  /-- Action on the dual side induced by Koszul transfer data. -/
  dualAct : {n : Nat} → O.ops n → (Fin n → dualCarrier) → dualCarrier
  /-- Bar map preserves operadic action. -/
  barActionPath :
    {n : Nat} → ∀ (θ : O.ops n) (xs : Fin n → carrier),
      Path (duality.bar (algebra.act θ xs))
           (dualAct θ (fun i => duality.bar (xs i)))
  /-- Right-unit normalization of bar-action compatibility paths. -/
  barActionStep :
    {n : Nat} → ∀ (θ : O.ops n) (xs : Fin n → carrier),
      KoszulStep
        (Path.trans (barActionPath θ xs)
          (Path.refl (dualAct θ (fun i => duality.bar (xs i)))))
        (barActionPath θ xs)

namespace KoszulOperadicAlgebraPathData

variable {O : Path.Algebra.OperadTheory.CleanOperad}
variable (K : KoszulOperadicAlgebraPathData O)

/-- The path `barActionPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def bar_action_rweq
    {n : Nat} (θ : O.ops n) (xs : Fin n → K.carrier) :
    RwEq
      (Path.trans (K.barActionPath θ xs)
        (Path.refl (K.dualAct θ (fun i => K.duality.bar (xs i)))))
      (K.barActionPath θ xs) :=
  rweq_of_koszul_step (K.barActionStep θ xs)

/-- Unit action on a bar-cobar image in the underlying operadic algebra. -/
noncomputable def unitOnDualized (x : K.carrier) :
    Path
      (K.algebra.act O.unit (fun _ => K.duality.cobar (K.duality.bar x)))
      (K.duality.cobar (K.duality.bar x)) :=
  K.algebra.unitActionPath (K.duality.cobar (K.duality.bar x))

/-- The action on the dual type is determined by the action on the first type. -/
noncomputable def dualActPath {n : Nat} (θ : O.ops n) (ys : Fin n → K.dualCarrier) :
    Path (K.dualAct θ ys) (K.duality.bar (K.algebra.act θ (fun i => K.duality.cobar (ys i)))) :=
  Path.trans
    (Path.stepChain (_root_.congrArg (K.dualAct θ)
      (funext fun i => (K.duality.counitPath (ys i)).toEq.symm)))
    (Path.symm (K.barActionPath θ fun i => K.duality.cobar (ys i)))

/-- The dual type with its action is an algebra over the same operad. -/
noncomputable def dualAlgebra : AlgebraOverOperadPathData O K.dualCarrier where
  act := K.dualAct
  unitActionPath := fun y => Path.trans (K.dualActPath O.unit fun _ => y)
    (Path.trans (Path.congrArg K.duality.bar (K.algebra.unitActionPath (K.duality.cobar y)))
      (K.duality.counitPath y))
  equivariantPath := fun σ θ ys => Path.trans (K.dualActPath (O.action σ θ) ys)
    (Path.trans (Path.congrArg K.duality.bar (K.algebra.equivariantPath σ θ _))
      (Path.symm (K.dualActPath θ (ys ∘ σ.toFun))))
  compositionPath := fun θ k φ e ys => Path.trans (K.dualActPath (O.comp θ k φ e) ys)
    (Path.trans (Path.congrArg K.duality.bar (K.algebra.compositionPath θ k φ e _))
      (Path.trans (K.barActionPath θ _)
        (Path.stepChain (_root_.congrArg (K.dualAct θ)
          (funext fun j => (K.dualActPath (φ j) fun i => ys (e.toFun j i)).toEq.symm)))))
  unitActionStep := fun _ => OperadAlgebraStep.right_unit _
  equivariantStep := fun _ _ _ => OperadAlgebraStep.left_unit _

end KoszulOperadicAlgebraPathData

/-! ## Truth values -/

/-- Truth values with the operation "all" in each arity. -/
noncomputable def allAlgebra :
    AlgebraOverOperadPathData Path.Algebra.OperadTheory.CleanOperad.trivial Bool where
  act := fun _ xs => decide (∀ i, xs i = true)
  unitActionPath := fun x => Path.stepChain (by revert x; decide)
  equivariantPath := fun σ _ xs => Path.stepChain (decide_eq_decide.2
    ⟨fun h i => h (σ.toFun i), fun h i => by
      have h1 : xs (σ.toFun (σ.invFun i)) = true := h (σ.invFun i)
      rwa [σ.right_inv] at h1⟩)
  compositionPath := fun _ _ _ e xs => Path.stepChain (decide_eq_decide.2
    ⟨fun h j => decide_eq_true (fun i => h (e.toFun j i)), fun h x => by
      obtain ⟨j, i, hx⟩ := e.surj x
      rw [← hx]
      exact of_decide_eq_true (h j) i⟩)
  unitActionStep := fun _ => OperadAlgebraStep.right_unit _
  equivariantStep := fun _ _ _ => OperadAlgebraStep.left_unit _

/-- The laws of De Morgan: negation sends "all" to "some". -/
noncomputable def deMorgan :
    KoszulOperadicAlgebraPathData Path.Algebra.OperadTheory.CleanOperad.trivial where
  carrier := Bool
  dualCarrier := Bool
  algebra := allAlgebra
  duality :=
    { bar := not
      cobar := not
      unitPath := fun a => Path.stepChain (Bool.not_not a)
      counitPath := fun a => Path.stepChain (Bool.not_not a)
      unitStep := fun _ => KoszulStep.right_unit _
      counitStep := fun _ => KoszulStep.left_unit _ }
  dualAct := fun _ xs => decide (∃ i, xs i = true)
  barActionPath := fun _ xs => Path.stepChain (by
    show (!decide (∀ i, xs i = true)) = decide (∃ i, (!xs i) = true)
    rw [← decide_not]
    exact decide_eq_decide.2 (by simp))
  barActionStep := fun _ _ => KoszulStep.right_unit _

/-- The identity isn't a duality between "all" and "some": without inputs the first is true and
the second is false. -/
theorem identity_not_duality :
    ¬ ∀ (n : Nat) (xs : Fin n → Bool), decide (∀ i, xs i = true) = decide (∃ i, xs i = true) :=
  fun h => absurd (h 0 Fin.elim0) (by decide)

/-- Trivial bar/cobar duality package on `Unit`. -/
noncomputable def BarCobarDualityPathData.trivial : BarCobarDualityPathData Unit Unit where
  bar := _root_.id
  cobar := _root_.id
  unitPath := fun _ => Path.refl ()
  counitPath := fun _ => Path.refl ()
  unitStep := fun _ => KoszulStep.right_unit (Path.refl ())
  counitStep := fun _ => KoszulStep.left_unit (Path.refl ())

/-- Trivial Koszul-operadic algebra path data over any operad. -/
noncomputable def KoszulOperadicAlgebraPathData.trivial
    (O : Path.Algebra.OperadTheory.CleanOperad) :
    KoszulOperadicAlgebraPathData O where
  carrier := Unit
  dualCarrier := Unit
  algebra := AlgebraOverOperadPathData.trivial O
  duality := BarCobarDualityPathData.trivial
  dualAct := fun _ _ => ()
  barActionPath := fun _ _ => Path.refl ()
  barActionStep := fun _ _ => KoszulStep.right_unit (Path.refl ())

end OperadicAlgebra
end ComputationalPaths
