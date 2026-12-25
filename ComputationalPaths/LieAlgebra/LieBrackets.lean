/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Congruence.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Lie algebras: brackets, ideals, the Killing form, roots and the enveloping algebra

Lie brackets with the Jacobi identity, the adjoint action, ideals, homomorphisms, and the
standard notions that are built on them, with the laws as computational paths.

## Key Results

- `LieBracketData.LieDerivation`, `LieBracketData.innerDerivation`: derivations, and `ad x` is one
- `KillingData.killSymmProof` and `killAdInvariantProof`: the Killing form, the trace of
  `ad x ∘ ad y` in a basis, is symmetric and invariant
- `Derived` and `SolvableData`: the derived series and solvable algebras
- `RootData`: root systems, with `reflect_perm`: reflections permute the roots
- `UEAData`: the enveloping algebra with its universal property; `UEAData.exists_uea`: it exists
- `CartanData`: abelian subalgebras that are their own normalizer; `weightSpace_zero` and
  `weightSpace_bracket`: their weight spaces

`LieAlgebra/NilpotentSolvable.lean` has the examples. The Weyl group, the Serre relations, the
theorem of Poincaré, Birkhoff and Witt, the Levi decomposition and Chevalley bases are not treated.

## References

- Humphreys, "Introduction to Lie Algebras and Representation Theory"
- Bourbaki, "Lie Groups and Lie Algebras", Chapters 1, 6 and 7
-/

set_option linter.unusedVariables false

namespace ComputationalPaths
namespace Path
namespace LieAlgebra

open Path

universe u v w

noncomputable section

/-! ## Lie Algebra Rewrite Steps -/

/-- The rewrite steps that this file uses: units, inverses and associativity. -/
inductive LieStep {A : Type u} :
    {a b : A} → Path a b → Path a b → Type (u + 1) where
  | right_unit {a b : A} (p : Path a b) :
      LieStep (Path.trans p (Path.refl b)) p
  | left_unit {a b : A} (p : Path a b) :
      LieStep (Path.trans (Path.refl a) p) p
  | inverse_cancel {a b : A} (p : Path a b) :
      LieStep (Path.trans p (Path.symm p)) (Path.refl a)
  | inverse_cancel_left {a b : A} (p : Path a b) :
      LieStep (Path.trans (Path.symm p) p) (Path.refl b)
  | assoc {a b c d : A} (p : Path a b) (q : Path b c) (r : Path c d) :
      LieStep (Path.trans (Path.trans p q) r) (Path.trans p (Path.trans q r))

/-- A `LieStep` as a step of the full rewrite system. -/
noncomputable def LieStep.toStep {A : Type u} {a b : A} {p q : Path a b}
    (s : LieStep p q) : Step p q :=
  match s with
  | .right_unit p => Step.trans_refl_right p
  | .left_unit p => Step.trans_refl_left p
  | .inverse_cancel p => Step.trans_symm p
  | .inverse_cancel_left p => Step.symm_trans p
  | .assoc p q r => Step.trans_assoc p q r

/-- A `LieStep` gives an equivalence of paths. -/
noncomputable def rweq_of_lie_step {A : Type u} {a b : A}
    {p q : Path a b} (s : LieStep p q) : RwEq p q :=
  rweq_of_step (LieStep.toStep s)

/-! ## Lie Bracket Structure -/

/-- Lie bracket data: antisymmetric biadditive operation with Jacobi identity. The law `[x, x] = 0`
isn't a field. Antisymmetry gives `2 [x, x] = 0`, which is enough if no element has order 2. -/
structure LieBracketData (A : Type u) where
  bracket : A → A → A
  zero : A
  neg : A → A
  add : A → A → A
  antisymPath : ∀ x y : A, Path (bracket x y) (neg (bracket y x))
  jacobiPath : ∀ x y z : A,
    Path (add (add (bracket x (bracket y z)) (bracket y (bracket z x)))
              (bracket z (bracket x y))) zero
  bracketAddLeft : ∀ x y z : A, Path (bracket (add x y) z) (add (bracket x z) (bracket y z))
  bracketAddRight : ∀ x y z : A, Path (bracket x (add y z)) (add (bracket x y) (bracket x z))
  bracketZeroLeft : ∀ x : A, Path (bracket zero x) zero
  bracketZeroRight : ∀ x : A, Path (bracket x zero) zero
  addZeroLeft : ∀ x : A, Path (add zero x) x
  addZeroRight : ∀ x : A, Path (add x zero) x
  addAssoc : ∀ x y z : A, Path (add (add x y) z) (add x (add y z))
  negInv : ∀ x : A, Path (add x (neg x)) zero
  addComm : ∀ x y : A, Path (add x y) (add y x)

namespace LieBracketData

variable {A : Type u} (L : LieBracketData A)

/-! ### Basic bracket identities (theorems 1-10) -/

/-- Bracket with zero on the left. -/
noncomputable def bracket_zero_left (x : A) : Path (L.bracket L.zero x) L.zero :=
  L.bracketZeroLeft x

/-- Bracket with zero on the right. -/
noncomputable def bracket_zero_right (x : A) : Path (L.bracket x L.zero) L.zero :=
  L.bracketZeroRight x

/-- Antisymmetry of the bracket. -/
noncomputable def bracket_antisym (x y : A) : Path (L.bracket x y) (L.neg (L.bracket y x)) :=
  L.antisymPath x y

/-- Self-bracket vanishes via antisymmetry. -/
noncomputable def bracket_self_zero (x : A)
    (hNeg : Path (L.neg L.zero) L.zero)
    (hSelf : Path (L.bracket x x) (L.neg (L.bracket x x)))
    (hAddSelf : Path (L.add (L.bracket x x) (L.bracket x x)) L.zero →
                 Path (L.bracket x x) L.zero) :
    Path (L.bracket x x) L.zero := by
  apply hAddSelf
  exact Path.trans
    (Path.congrArg (L.add (L.bracket x x)) hSelf)
    (L.negInv (L.bracket x x))

/-- Jacobi identity as a path. -/
noncomputable def jacobi_identity (x y z : A) :
    Path (L.add (L.add (L.bracket x (L.bracket y z)) (L.bracket y (L.bracket z x)))
                (L.bracket z (L.bracket x y))) L.zero :=
  L.jacobiPath x y z

/-- Right unit for bracket composition path. -/
noncomputable def bracket_right_unit_rweq (x y : A) :
    RwEq (Path.trans (L.antisymPath x y) (Path.refl _))
         (L.antisymPath x y) :=
  rweq_of_lie_step (LieStep.right_unit _)

/-- Left unit for bracket composition path. -/
noncomputable def bracket_left_unit_rweq (x y : A) :
    RwEq (Path.trans (Path.refl _) (L.antisymPath x y))
         (L.antisymPath x y) :=
  rweq_of_lie_step (LieStep.left_unit _)

/-- Inverse cancel for antisymmetry path. -/
noncomputable def antisym_cancel_rweq (x y : A) :
    RwEq (Path.trans (L.antisymPath x y) (Path.symm (L.antisymPath x y)))
         (Path.refl _) :=
  rweq_of_lie_step (LieStep.inverse_cancel _)

/-- The reflexive path, composed with the Jacobi path, reduces to it. -/
noncomputable def jacobi_left_unit_rweq (x y z : A) :
    RwEq (Path.trans (Path.refl _) (L.jacobiPath x y z))
         (L.jacobiPath x y z) :=
  rweq_of_lie_step (LieStep.left_unit _)

/-- The Jacobi path, composed with the reflexive path, reduces to itself. -/
noncomputable def jacobi_right_unit_rweq (x y z : A) :
    RwEq (Path.trans (L.jacobiPath x y z) (Path.refl _))
         (L.jacobiPath x y z) :=
  rweq_of_lie_step (LieStep.right_unit _)

/-! ### Adjoint representation paths (theorems 11-20) -/

/-- Adjoint action: ad(x)(y) = [x,y]. -/
noncomputable def ad (x : A) : A → A := L.bracket x

/-- The adjoint map of zero is zero. -/
noncomputable def ad_zero (y : A) : Path (L.ad L.zero y) L.zero :=
  L.bracketZeroLeft y

/-- The adjoint map sends zero to zero. -/
noncomputable def ad_at_zero (x : A) : Path (L.ad x L.zero) L.zero :=
  L.bracketZeroRight x

/-- The adjoint map is antisymmetric. -/
noncomputable def ad_antisym (x y : A) : Path (L.ad x y) (L.neg (L.ad y x)) :=
  L.antisymPath x y

/-- The Jacobi identity in terms of the adjoint map. -/
noncomputable def ad_jacobi (x y z : A) :
    Path (L.add (L.add (L.ad x (L.ad y z)) (L.ad y (L.ad z x)))
                (L.ad z (L.ad x y))) L.zero :=
  L.jacobiPath x y z

/-- The path `ad_zero`, composed with the reflexive path, reduces to itself. -/
noncomputable def ad_zero_right_unit (y : A) :
    RwEq (Path.trans (L.ad_zero y) (Path.refl _))
         (L.ad_zero y) :=
  rweq_of_lie_step (LieStep.right_unit _)

/-- The reflexive path, composed with `ad_zero`, reduces to `ad_zero`. -/
noncomputable def ad_zero_left_unit (y : A) :
    RwEq (Path.trans (Path.refl _) (L.ad_zero y))
         (L.ad_zero y) :=
  rweq_of_lie_step (LieStep.left_unit _)

/-- The path `ad_zero`, composed with its inverse, is trivial. -/
noncomputable def ad_inverse_cancel (y : A) :
    RwEq (Path.trans (L.ad_zero y) (Path.symm (L.ad_zero y)))
         (Path.refl _) :=
  rweq_of_lie_step (LieStep.inverse_cancel _)

/-- The adjoint map respects paths in its first argument. -/
noncomputable def ad_congr {x₁ x₂ : A} (p : Path x₁ x₂) (y : A) :
    Path (L.ad x₁ y) (L.ad x₂ y) :=
  Path.congrArg (fun t => L.bracket t y) p

/-- The adjoint map respects paths in its second argument. -/
noncomputable def ad_congr_right (x : A) {y₁ y₂ : A} (q : Path y₁ y₂) :
    Path (L.ad x y₁) (L.ad x y₂) :=
  Path.congrArg (L.bracket x) q

/-- The adjoint map respects a composite of paths in its first argument. -/
noncomputable def ad_congr_trans {x₁ x₂ x₃ : A} (p : Path x₁ x₂) (q : Path x₂ x₃) (y : A) :
    Path (L.ad x₁ y) (L.ad x₃ y) :=
  Path.trans (L.ad_congr p y) (L.ad_congr q y)

/-- The additive group of a Lie algebra. -/
abbrev group : AddCommGroup A where
  zero := L.zero
  add := L.add
  neg := L.neg
  add_assoc := fun x y z => (L.addAssoc x y z).toEq
  add_comm := fun x y => (L.addComm x y).toEq
  zero_add := fun x => (L.addZeroLeft x).toEq
  add_zero := fun x => (L.addZeroRight x).toEq
  neg_add_cancel := fun x => (L.addComm (L.neg x) x).toEq.trans (L.negInv x).toEq
  nsmul := @nsmulRec A ⟨L.zero⟩ ⟨L.add⟩
  zsmul := @zsmulRec A ⟨L.zero⟩ ⟨L.add⟩ ⟨L.neg⟩ (@nsmulRec A ⟨L.zero⟩ ⟨L.add⟩)

/-- The Jacobi identity in the form `[[x, y], z] = [x, [y, z]] - [y, [x, z]]`. -/
theorem bracket_bracket (x y z : A) :
    L.bracket (L.bracket x y) z =
      L.add (L.bracket x (L.bracket y z)) (L.neg (L.bracket y (L.bracket x z))) := by
  let _ := L.group
  have hneg : ∀ a b : A, L.bracket a (-b) = -L.bracket a b := fun a b => by
    have h : L.bracket a (b + -b) = L.bracket a b + L.bracket a (-b) :=
      (L.bracketAddRight a b (-b)).toEq
    rw [add_neg_cancel, show L.bracket a 0 = 0 from (L.bracketZeroRight a).toEq] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have h : L.bracket x (L.bracket y z) + L.bracket y (L.bracket z x) +
      L.bracket z (L.bracket x y) = 0 := (L.jacobiPath x y z).toEq
  rw [show L.bracket z x = -L.bracket x z from (L.antisymPath z x).toEq, hneg,
    show L.bracket z (L.bracket x y) = -L.bracket (L.bracket x y) z from
      (L.antisymPath _ _).toEq] at h
  exact (add_neg_eq_zero.1 h).symm

/-! ### Derivations -/

/-- A derivation of a Lie algebra: an additive map `D` with `D [x, y] = [D x, y] + [x, D y]`. -/
structure LieDerivation (L : LieBracketData A) where
  toFun : A → A
  map_add : ∀ x y : A, Path (toFun (L.add x y)) (L.add (toFun x) (toFun y))
  leibniz : ∀ x y : A,
    Path (toFun (L.bracket x y)) (L.add (L.bracket (toFun x) y) (L.bracket x (toFun y)))

/-- The inner derivation `ad x`. -/
noncomputable def innerDerivation (x : A) : LieDerivation L where
  toFun := L.ad x
  map_add := L.bracketAddRight x
  leibniz := fun y z => Path.stepChain <| by
    let _ := L.group
    show L.bracket x (L.bracket y z) =
      L.bracket (L.bracket x y) z + L.bracket y (L.bracket x z)
    rw [show L.bracket (L.bracket x y) z =
      L.bracket x (L.bracket y z) + -L.bracket y (L.bracket x z) from L.bracket_bracket x y z,
      neg_add_cancel_right]

/-! ### Killing form paths (theorems 21-30) -/

/-- A basis of a Lie algebra that is free of finite rank over the integers: the Killing form is
computed in it. -/
structure KillingData where
  /-- The rank. -/
  rank : Nat
  /-- The basis. -/
  basis : Fin rank → A
  /-- The coordinates. -/
  coord : Fin rank → A → Int
  coord_add : ∀ i x y, coord i (L.add x y) = coord i x + coord i y
  coord_basis : ∀ i j, coord i (basis j) = if i = j then 1 else 0
  /-- An element is determined by its coordinates. -/
  coord_ext : ∀ x y, (∀ i, coord i x = coord i y) → x = y

namespace KillingData

variable (K : L.KillingData)

/-- The matrix of the adjoint action of `x`. -/
def adMatrix (x : A) : Matrix (Fin K.rank) (Fin K.rank) Int :=
  fun i j => K.coord i (L.bracket x (K.basis j))

/-- The Killing form: the trace of `ad x ∘ ad y`. -/
def kill (x y : A) : Int := (K.adMatrix L x * K.adMatrix L y).trace

/-- A coordinate is a homomorphism. -/
def coordHom (i : Fin K.rank) : letI := L.group; A →+ Int :=
  letI := L.group
  AddMonoidHom.mk' (K.coord i) (K.coord_add i)

/-- The coordinates of `[x, y]` in terms of the matrix of `x` and the coordinates of `y`. -/
theorem coord_bracket (i : Fin K.rank) (x y : A) :
    K.coord i (L.bracket x y) = ∑ j, K.adMatrix L x i j * K.coord j y := by
  let _ := L.group
  have hy : y = ∑ j, K.coord j y • K.basis j := by
    refine K.coord_ext _ _ fun k => ?_
    show _ = K.coordHom L k (∑ j, K.coord j y • K.basis j)
    rw [map_sum]
    simp only [map_zsmul]
    show _ = ∑ j, K.coord j y • K.coord k (K.basis j)
    simp [K.coord_basis]
  let ad : A →+ A := AddMonoidHom.mk' (L.bracket x) (fun a b => (L.bracketAddRight x a b).toEq)
  have h : K.coordHom L i (ad y) = K.coordHom L i (ad (∑ j, K.coord j y • K.basis j)) := by
    rw [← hy]
  rw [map_sum, map_sum] at h
  simp only [map_zsmul] at h
  refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
  exact (smul_eq_mul _ _).trans (mul_comm _ _)

/-- The adjoint action sends brackets to commutators. -/
theorem adMatrix_bracket (x y : A) :
    K.adMatrix L (L.bracket x y) =
      K.adMatrix L x * K.adMatrix L y - K.adMatrix L y * K.adMatrix L x := by
  let _ := L.group
  refine Matrix.ext fun i j => ?_
  show K.coord i (L.bracket (L.bracket x y) (K.basis j)) = _
  rw [L.bracket_bracket]
  refine (map_add (K.coordHom L i) _ _).trans ?_
  rw [show L.neg (L.bracket y (L.bracket x (K.basis j))) =
    -(L.bracket y (L.bracket x (K.basis j))) from rfl, map_neg]
  show K.coord i (L.bracket x _) + -K.coord i (L.bracket y _) = _
  rw [K.coord_bracket, K.coord_bracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  exact (sub_eq_add_neg _ _).symm

theorem adMatrix_zero : K.adMatrix L L.zero = 0 := by
  let _ := L.group
  refine Matrix.ext fun i j => ?_
  show K.coord i (L.bracket L.zero (K.basis j)) = 0
  rw [(L.bracketZeroLeft _).toEq]
  exact map_zero (K.coordHom L i)

theorem killSymmProof (x y : A) : K.kill L x y = K.kill L y x := Matrix.trace_mul_comm _ _

theorem killAdInvariantProof (x y z : A) :
    K.kill L (L.bracket x y) z + K.kill L y (L.bracket x z) = 0 := by
  unfold kill
  rw [K.adMatrix_bracket, K.adMatrix_bracket, ← Matrix.trace_add,
    show (K.adMatrix L x * K.adMatrix L y - K.adMatrix L y * K.adMatrix L x) * K.adMatrix L z +
      K.adMatrix L y * (K.adMatrix L x * K.adMatrix L z - K.adMatrix L z * K.adMatrix L x) =
      K.adMatrix L x * (K.adMatrix L y * K.adMatrix L z) -
        (K.adMatrix L y * K.adMatrix L z) * K.adMatrix L x by noncomm_ring,
    Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- Symmetry. -/
noncomputable def killSymm (x y : A) : Path (K.kill L x y) (K.kill L y x) :=
  Path.stepChain (K.killSymmProof L x y)

/-- Invariance under the adjoint action. -/
noncomputable def killAdInvariant (x y z : A) :
    Path (K.kill L (L.bracket x y) z + K.kill L y (L.bracket x z)) 0 :=
  Path.stepChain (K.killAdInvariantProof L x y z)

/-- The Killing form is zero if its first argument is. -/
noncomputable def killZeroLeft (x : A) : Path (K.kill L L.zero x) 0 :=
  Path.stepChain (by rw [kill, K.adMatrix_zero, Matrix.zero_mul, Matrix.trace_zero])

/-- The Killing form is zero if its second argument is. -/
noncomputable def killZeroRight (x : A) : Path (K.kill L x L.zero) 0 :=
  Path.stepChain (by rw [kill, K.adMatrix_zero, Matrix.mul_zero, Matrix.trace_zero])

/-- The Killing form is symmetric. -/
noncomputable def kill_symm (x y : A) : Path (K.kill L x y) (K.kill L y x) :=
  K.killSymm L x y

/-- The Killing form is invariant under the adjoint map. -/
noncomputable def kill_ad_inv (x y z : A) :
    Path (K.kill L (L.bracket x y) z + K.kill L y (L.bracket x z)) 0 :=
  K.killAdInvariant L x y z

/-- The Killing form is zero if its first argument is. -/
noncomputable def kill_zero_left (x : A) : Path (K.kill L L.zero x) 0 :=
  K.killZeroLeft L x

/-- The Killing form is zero if its second argument is. -/
noncomputable def kill_zero_right (x : A) : Path (K.kill L x L.zero) 0 :=
  K.killZeroRight L x

/-- The path `killSymm`, composed with the reflexive path, reduces to itself. -/
noncomputable def kill_symm_right_unit (x y : A) :
    RwEq (Path.trans (K.killSymm L x y) (Path.refl _))
         (K.killSymm L x y) :=
  rweq_of_lie_step (LieStep.right_unit _)

/-- The path `killSymm`, composed with its inverse, is trivial. -/
noncomputable def kill_symm_inverse_cancel (x y : A) :
    RwEq (Path.trans (K.killSymm L x y) (Path.symm (K.killSymm L x y)))
         (Path.refl _) :=
  rweq_of_lie_step (LieStep.inverse_cancel _)

/-- Killing form double symmetry roundtrip. -/
noncomputable def kill_double_symm (x y : A) : Path (K.kill L x y) (K.kill L x y) :=
  Path.trans (K.killSymm L x y) (K.killSymm L y x)

/-- The Killing form respects paths in its first argument. -/
noncomputable def kill_congr_left {x₁ x₂ : A} (p : Path x₁ x₂) (y : A) :
    Path (K.kill L x₁ y) (K.kill L x₂ y) :=
  Path.congrArg (fun t => K.kill L t y) p

/-- The Killing form respects paths in its second argument. -/
noncomputable def kill_congr_right (x : A) {y₁ y₂ : A} (q : Path y₁ y₂) :
    Path (K.kill L x y₁) (K.kill L x y₂) :=
  Path.congrArg (K.kill L x) q

/-- Killing form congruence both arguments. -/
noncomputable def kill_congr {x₁ x₂ y₁ y₂ : A} (p : Path x₁ x₂) (q : Path y₁ y₂) :
    Path (K.kill L x₁ y₁) (K.kill L x₂ y₂) :=
  Path.trans (Path.congrArg (fun t => K.kill L t y₁) p) (Path.congrArg (K.kill L x₂) q)

end KillingData

/-! ### Ideal and subalgebra paths (theorems 31-40) -/

end LieBracketData

/-- The derived series: step `n + 1` is generated by the brackets of elements of step `n`. -/
inductive Derived {A : Type u} (L : LieBracketData A) : Nat → A → Prop
  | all (x : A) : Derived L 0 x
  | zero (n : Nat) : Derived L n L.zero
  | add {n : Nat} {x y : A} : Derived L n x → Derived L n y → Derived L n (L.add x y)
  | neg {n : Nat} {x : A} : Derived L n x → Derived L n (L.neg x)
  | bracket {n : Nat} {x y : A} : Derived L n x → Derived L n y →
      Derived L (n + 1) (L.bracket x y)

namespace LieBracketData

variable {A : Type u} (L : LieBracketData A)

/-- Ideal data for a Lie algebra. -/
structure IdealData where
  isIdeal : A → Prop
  idealZero : isIdeal L.zero
  idealClosed : ∀ x y : A, isIdeal x → isIdeal y → isIdeal (L.add x y)
  idealBracket : ∀ x y : A, isIdeal x → isIdeal (L.bracket x y)
  idealNeg : ∀ x : A, isIdeal x → isIdeal (L.neg x)

namespace IdealData

variable (I : L.IdealData)

/-- Zero is in the ideal. -/
theorem ideal_has_zero : I.isIdeal L.zero := I.idealZero

/-- Bracket of ideal element stays in ideal. -/
theorem ideal_bracket_closed (x y : A) (hx : I.isIdeal x) :
    I.isIdeal (L.bracket x y) :=
  I.idealBracket x y hx

/-- Negation preserves ideal membership. -/
theorem ideal_neg_closed (x : A) (hx : I.isIdeal x) :
    I.isIdeal (L.neg x) :=
  I.idealNeg x hx

/-- Addition preserves ideal membership. -/
theorem ideal_add_closed (x y : A) (hx : I.isIdeal x) (hy : I.isIdeal y) :
    I.isIdeal (L.add x y) :=
  I.idealClosed x y hx hy

/-- Right bracket with ideal element via antisymmetry. -/
theorem ideal_bracket_right (x y : A) (hy : I.isIdeal y)
    (hNeg : ∀ z, I.isIdeal z → I.isIdeal (L.neg z)) :
    I.isIdeal (L.bracket x y) := by
  have hyx := I.idealBracket y x hy
  have hneg := hNeg _ hyx
  exact Path.transport (D := I.isIdeal) (Path.symm (L.antisymPath x y)) hneg

end IdealData

/-- A solvable Lie algebra: its derived series, the series of subgroups `Derived L n` in which each
is generated by the brackets of elements of the one before, reaches zero. -/
structure SolvableData where
  /-- A step at which the series is zero. -/
  length : Nat
  /-- All elements of that step are zero. -/
  terminates : ∀ x, Derived L length x → Path x L.zero

namespace SolvableData

variable (S : L.SolvableData)

/-- Step `k` of the derived series. -/
def derived (_ : L.SolvableData) (k : Nat) : A → Prop := Derived L k

/-- The derived series starts with the whole algebra. -/
theorem derived_zero_id (x : A) : S.derived L 0 x := .all x

/-- The bracket of two elements of a step is in the next step. -/
theorem derivedSucc (k : Nat) {x y : A} (hx : S.derived L k x) (hy : S.derived L k y) :
    S.derived L (k + 1) (L.bracket x y) := .bracket hx hy

/-- The path `terminates`, composed with the reflexive path, reduces to itself. -/
noncomputable def derived_zero_right_unit (x : A) (hx : S.derived L S.length x) :
    RwEq (Path.trans (S.terminates x hx) (Path.refl _))
         (S.terminates x hx) :=
  rweq_of_lie_step (LieStep.right_unit _)

/-- The last step is zero, inverse cancel. -/
noncomputable def derived_zero_inverse_cancel (x : A) (hx : S.derived L S.length x) :
    RwEq (Path.trans (S.terminates x hx) (Path.symm (S.terminates x hx)))
         (Path.refl _) :=
  rweq_of_lie_step (LieStep.inverse_cancel _)

/-- The reflexive path, composed with `terminates`, reduces to `terminates`. -/
noncomputable def derived_zero_left_unit (x : A) (hx : S.derived L S.length x) :
    RwEq (Path.trans (Path.refl _) (S.terminates x hx))
         (S.terminates x hx) :=
  rweq_of_lie_step (LieStep.left_unit _)

/-- Membership in a step goes along paths. -/
theorem derived_congr (k : Nat) {x₁ x₂ : A} (p : Path x₁ x₂) (h : S.derived L k x₁) :
    S.derived L k x₂ := p.toEq ▸ h

end SolvableData

/-! ### Root system paths (theorems 41-52) -/

/-- A root system in the additive group of `L`: a finite family of different elements, the roots,
with coroots, which are additive functions to the integers. A coroot has the value 2 at its root,
and the reflection `x ↦ x - ⟨x, α⟩ α` permutes the roots and their coroots. For a semisimple Lie
algebra the roots lie in the dual of a Cartan subalgebra; the bracket of `L` isn't used here. The
roots needn't generate the group, and `2α` may be a root together with `α`. -/
structure RootData where
  /-- The names of the roots. -/
  index : Type
  finite : Finite index
  root : index → A
  /-- The coroots. -/
  coroot : index → A → Int
  root_injective : Function.Injective root
  coroot_add : ∀ i x y, coroot i (L.add x y) = coroot i x + coroot i y
  coroot_root : ∀ i, coroot i (root i) = 2
  /-- The root to which the reflection in root `i` sends root `j`. -/
  perm : index → index → index
  root_perm : ∀ i j, root (perm i j) =
    L.add (root j) (L.group.zsmul (-coroot i (root j)) (root i))
  coroot_perm : ∀ i j x, coroot (perm i j) x = coroot j x - coroot i x * coroot j (root i)

namespace RootData

variable (R : L.RootData)

/-- The value of a coroot. -/
def weight (i : R.index) (x : A) : Int := R.coroot i x

/-- The reflection in the root `i`. -/
def reflect (i : R.index) (x : A) : A :=
  L.add x (L.group.zsmul (-R.coroot i x) (R.root i))

/-- A coroot is a homomorphism. -/
def corootHom (i : R.index) : letI := L.group; A →+ Int :=
  letI := L.group
  AddMonoidHom.mk' (R.coroot i) (R.coroot_add i)

/-- The coroot of the root changes its sign under the reflection. -/
theorem coroot_reflect (i : R.index) (x : A) : R.coroot i (R.reflect L i x) = -R.coroot i x := by
  let _ := L.group
  show R.corootHom L i (x + (-R.coroot i x) • R.root i) = _
  rw [map_add, map_zsmul]
  show R.coroot i x + (-R.coroot i x) • R.coroot i (R.root i) = _
  rw [R.coroot_root, smul_eq_mul]
  ring

/-- Reflections are involutions. -/
noncomputable def reflectPath (i : R.index) (x : A) : Path (R.reflect L i (R.reflect L i x)) x :=
  Path.stepChain (by
    let _ := L.group
    show x + (-R.coroot i x) • R.root i + (-R.coroot i (R.reflect L i x)) • R.root i = x
    rw [R.coroot_reflect, neg_neg, neg_smul, neg_add_cancel_right])

/-- Reflections permute the roots. -/
noncomputable def reflect_perm (i j : R.index) :
    Path (R.reflect L i (R.root j)) (R.root (R.perm i j)) :=
  Path.stepChain (R.root_perm i j).symm

/-- The reflection sends its root to the negative. -/
noncomputable def reflect_root (i : R.index) : Path (R.reflect L i (R.root i)) (L.neg (R.root i)) :=
  Path.stepChain (by
    let _ := L.group
    show R.root i + (-R.coroot i (R.root i)) • R.root i = -R.root i
    rw [R.coroot_root, neg_smul, two_zsmul]
    abel)

/-- A root isn't zero. -/
theorem root_ne_zero (i : R.index) : R.root i ≠ L.zero := by
  let _ := L.group
  intro h
  have h1 := R.coroot_root i
  rw [h] at h1
  have h2 : R.coroot i L.zero = 0 := map_zero (R.corootHom L i)
  omega

/-- The weight of zero is zero. -/
noncomputable def weightZero (i : R.index) : Path (R.weight L i L.zero) 0 :=
  letI := L.group
  Path.stepChain (map_zero (R.corootHom L i))

/-- A reflection fixes zero. -/
noncomputable def reflectZero (i : R.index) : Path (R.reflect L i L.zero) L.zero :=
  Path.stepChain (by
    let _ := L.group
    show (0 : A) + (-R.weight L i L.zero) • R.root i = 0
    rw [(R.weightZero L i).toEq, neg_zero, zero_smul, add_zero])

/-- A reflection is its own inverse. -/
noncomputable def reflect_invol (i : R.index) (x : A) : Path (R.reflect L i (R.reflect L i x)) x :=
  R.reflectPath L i x

/-- The weight of zero is zero. -/
noncomputable def weight_zero (i : R.index) : Path (R.weight L i L.zero) 0 :=
  R.weightZero L i

/-- A reflection fixes zero. -/
noncomputable def reflect_zero (i : R.index) : Path (R.reflect L i L.zero) L.zero :=
  R.reflectZero L i

/-- The path `reflectPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def reflect_invol_right_unit (i : R.index) (x : A) :
    RwEq (Path.trans (R.reflectPath L i x) (Path.refl _))
         (R.reflectPath L i x) :=
  rweq_of_lie_step (LieStep.right_unit _)

/-- The reflexive path, composed with `reflectPath`, reduces to `reflectPath`. -/
noncomputable def reflect_invol_left_unit (i : R.index) (x : A) :
    RwEq (Path.trans (Path.refl _) (R.reflectPath L i x))
         (R.reflectPath L i x) :=
  rweq_of_lie_step (LieStep.left_unit _)

/-- Reflection involution inverse cancel. -/
noncomputable def reflect_invol_inverse_cancel (i : R.index) (x : A) :
    RwEq (Path.trans (R.reflectPath L i x) (Path.symm (R.reflectPath L i x)))
         (Path.refl _) :=
  rweq_of_lie_step (LieStep.inverse_cancel _)

/-- A reflection respects paths. -/
noncomputable def reflect_congr (i : R.index) {x₁ x₂ : A} (p : Path x₁ x₂) :
    Path (R.reflect L i x₁) (R.reflect L i x₂) :=
  Path.congrArg (R.reflect L i) p

/-- The weight respects paths. -/
noncomputable def weight_congr (i : R.index) {x₁ x₂ : A} (p : Path x₁ x₂) :
    Path (R.weight L i x₁) (R.weight L i x₂) :=
  Path.congrArg (R.weight L i) p

/-- A reflection applied twice respects paths. -/
noncomputable def reflect_double_congr (i : R.index) {x₁ x₂ : A} (p : Path x₁ x₂) :
    Path (R.reflect L i (R.reflect L i x₁)) (R.reflect L i (R.reflect L i x₂)) :=
  Path.congrArg (fun t => R.reflect L i (R.reflect L i t)) p

/-- A reflection applied four times is the identity. -/
noncomputable def reflect_roundtrip (i : R.index) (x : A) :
    Path (R.reflect L i (R.reflect L i (R.reflect L i (R.reflect L i x)))) x :=
  Path.trans
    (Path.congrArg (R.reflect L i) (R.reflectPath L i (R.reflect L i x)))
    (R.reflectPath L i x)

/-- A reflection applied twice fixes zero. -/
noncomputable def reflect_zero_roundtrip (i : R.index) :
    Path (R.reflect L i (R.reflect L i L.zero)) L.zero :=
  Path.trans
    (Path.congrArg (R.reflect L i) (R.reflectZero L i))
    (R.reflectZero L i)

/-- The path `weightZero`, composed with the reflexive path, reduces to itself. -/
noncomputable def weight_zero_right_unit (i : R.index) :
    RwEq (Path.trans (R.weightZero L i) (Path.refl _))
         (R.weightZero L i) :=
  rweq_of_lie_step (LieStep.right_unit _)

end RootData

/-! ### Universal enveloping algebra paths (theorems 53-64) -/

/-- A homomorphism from the Lie algebra to a ring with the commutator as bracket. -/
def IsLieHom (L : LieBracketData A) {R : Type u} [Ring R] (f : A → R) : Prop :=
  (∀ x y, f (L.add x y) = f x + f y) ∧ ∀ x y, f (L.bracket x y) = f x * f y - f y * f x

/-- The universal enveloping algebra: a ring `U` with a homomorphism from the Lie algebra, through
which every homomorphism from the Lie algebra to a ring factors in exactly one way. -/
structure UEAData where
  /-- The ring. -/
  U : Type u
  [ring : Ring U]
  /-- The homomorphism from the Lie algebra. -/
  embed : A → U
  embedLie : IsLieHom L embed
  /-- Homomorphisms to rings factor through `embed`. -/
  exists_lift : ∀ {R : Type u} [Ring R] (f : A → R), IsLieHom L f →
    ∃ g : U →+* R, ∀ x, g (embed x) = f x
  /-- The factorization is unique. -/
  lift_unique : ∀ {R : Type u} [Ring R] (g h : U →+* R), (∀ x, g (embed x) = h (embed x)) → g = h

namespace UEAData

attribute [instance] UEAData.ring

section
variable (U : L.UEAData)

/-- The product. -/
def mul (x y : U.U) : U.U := x * y

/-- The unit. -/
def one : U.U := 1

/-- Multiplication in the enveloping algebra is associative. -/
noncomputable def mulAssoc (x y z : U.U) :
    Path (U.mul L (U.mul L x y) z) (U.mul L x (U.mul L y z)) := Path.stepChain (mul_assoc x y z)

/-- The unit is a left unit in the enveloping algebra. -/
noncomputable def mulOneLeft (x : U.U) : Path (U.mul L (U.one L) x) x :=
  Path.stepChain (one_mul x)

/-- The unit is a right unit in the enveloping algebra. -/
noncomputable def mulOneRight (x : U.U) : Path (U.mul L x (U.one L)) x :=
  Path.stepChain (mul_one x)

/-- The bracket becomes the commutator. -/
noncomputable def embedBracket (x y : A) :
    Path (U.embed (L.bracket x y))
      (U.mul L (U.embed x) (U.embed y) - U.mul L (U.embed y) (U.embed x)) :=
  Path.stepChain (U.embedLie.2 x y)

/-- UEA multiplication is associative path. -/
noncomputable def uea_assoc (x y z : U.U) :
    Path (U.mul L (U.mul L x y) z) (U.mul L x (U.mul L y z)) :=
  U.mulAssoc L x y z

/-- The unit is a left unit in the enveloping algebra. -/
noncomputable def uea_one_left (x : U.U) : Path (U.mul L (U.one L) x) x :=
  U.mulOneLeft L x

/-- The unit is a right unit in the enveloping algebra. -/
noncomputable def uea_one_right (x : U.U) : Path (U.mul L x (U.one L)) x :=
  U.mulOneRight L x

/-- The embedding sends the bracket to the commutator. -/
noncomputable def uea_embed_bracket (x y : A) :
    Path (U.embed (L.bracket x y))
      (U.mul L (U.embed x) (U.embed y) - U.mul L (U.embed y) (U.embed x)) :=
  U.embedBracket L x y

/-- The path `mulAssoc`, composed with the reflexive path, reduces to itself. -/
noncomputable def uea_assoc_right_unit (x y z : U.U) :
    RwEq (Path.trans (U.mulAssoc L x y z) (Path.refl _))
         (U.mulAssoc L x y z) :=
  rweq_of_lie_step (LieStep.right_unit _)

/-- The reflexive path, composed with `mulAssoc`, reduces to `mulAssoc`. -/
noncomputable def uea_assoc_left_unit (x y z : U.U) :
    RwEq (Path.trans (Path.refl _) (U.mulAssoc L x y z))
         (U.mulAssoc L x y z) :=
  rweq_of_lie_step (LieStep.left_unit _)

/-- The path `mulAssoc`, composed with its inverse, is trivial. -/
noncomputable def uea_assoc_inverse_cancel (x y z : U.U) :
    RwEq (Path.trans (U.mulAssoc L x y z) (Path.symm (U.mulAssoc L x y z)))
         (Path.refl _) :=
  rweq_of_lie_step (LieStep.inverse_cancel _)

/-- Multiplication respects paths in its first argument. -/
noncomputable def uea_mul_congr_left {x₁ x₂ : U.U} (p : Path x₁ x₂) (y : U.U) :
    Path (U.mul L x₁ y) (U.mul L x₂ y) :=
  Path.congrArg (fun t => U.mul L t y) p

/-- Multiplication respects paths in its second argument. -/
noncomputable def uea_mul_congr_right (x : U.U) {y₁ y₂ : U.U} (q : Path y₁ y₂) :
    Path (U.mul L x y₁) (U.mul L x y₂) :=
  Path.congrArg (U.mul L x) q

/-- Multiplication respects paths in both arguments. -/
noncomputable def uea_mul_congr {x₁ x₂ y₁ y₂ : U.U} (p : Path x₁ x₂) (q : Path y₁ y₂) :
    Path (U.mul L x₁ y₁) (U.mul L x₂ y₂) :=
  Path.trans (Path.congrArg (fun t => U.mul L t y₁) p) (Path.congrArg (U.mul L x₂) q)

/-- The embedding respects paths. -/
noncomputable def embed_congr {x₁ x₂ : A} (p : Path x₁ x₂) :
    Path (U.embed x₁) (U.embed x₂) :=
  Path.congrArg U.embed p

/-- A product of four elements can be bracketed from the right. -/
noncomputable def uea_assoc_four (x y z w : U.U) :
    Path (U.mul L (U.mul L (U.mul L x y) z) w) (U.mul L x (U.mul L y (U.mul L z w))) :=
  Path.trans
    (Path.trans
      (Path.congrArg (fun t => U.mul L t w) (U.mulAssoc L x y z))
      (U.mulAssoc L x (U.mul L y z) w))
    (Path.congrArg (U.mul L x) (U.mulAssoc L y z w))

/-- Two enveloping algebras are isomorphic, by an isomorphism that respects the embeddings. -/
theorem unique (V : L.UEAData) : ∃ e : U.U ≃+* V.U, ∀ x, e (U.embed x) = V.embed x := by
  obtain ⟨g, hg⟩ := U.exists_lift V.embed V.embedLie
  obtain ⟨h, hh⟩ := V.exists_lift U.embed U.embedLie
  refine ⟨RingEquiv.ofRingHom g h
    (V.lift_unique _ _ fun x => ?_) (U.lift_unique _ _ fun x => ?_), hg⟩
  · show g (h (V.embed x)) = V.embed x
    rw [hh, hg]
  · show h (g (U.embed x)) = U.embed x
    rw [hg, hh]

end

/-- The relations of the enveloping algebra, in the free ring on the elements of `L`. -/
inductive Rel (L : LieBracketData A) : FreeAlgebra Int A → FreeAlgebra Int A → Prop
  | add (x y : A) : Rel L (FreeAlgebra.ι Int (L.add x y))
      (FreeAlgebra.ι Int x + FreeAlgebra.ι Int y)
  | bracket (x y : A) : Rel L (FreeAlgebra.ι Int (L.bracket x y))
      (FreeAlgebra.ι Int x * FreeAlgebra.ι Int y - FreeAlgebra.ι Int y * FreeAlgebra.ι Int x)

/-- Every Lie algebra has an enveloping algebra: the quotient of the free ring by the
relations. -/
theorem exists_uea : Nonempty L.UEAData := by
  let c := ringConGen (Rel L)
  have hc : ∀ {a b}, Rel L a b → (a : c.Quotient) = b := fun h =>
    (RingCon.eq c).2 (RingConGen.Rel.of _ _ h)
  refine ⟨⟨c.Quotient, fun x => (FreeAlgebra.ι Int x : FreeAlgebra Int A),
    ⟨fun x y => hc (.add x y), fun x y => hc (.bracket x y)⟩, ?_, ?_⟩⟩
  · intro R _ f hf
    let g : FreeAlgebra Int A →+* R := (FreeAlgebra.lift Int f).toRingHom
    have hι : ∀ x, g (FreeAlgebra.ι Int x) = f x := fun x => FreeAlgebra.lift_ι_apply f x
    have hg : ∀ a b, c a b → g a = g b := by
      intro a b h
      change RingConGen.Rel (Rel L) a b at h
      induction h with
      | of a b h =>
        cases h with
        | add x y => rw [map_add, hι, hι, hι, hf.1]
        | bracket x y => rw [map_sub, map_mul, map_mul, hι, hι, hι, hf.2]
      | refl a => rfl
      | symm _ h => exact h.symm
      | trans _ _ h1 h2 => exact h1.trans h2
      | add _ _ h1 h2 => rw [map_add, map_add, h1, h2]
      | mul _ _ h1 h2 => rw [map_mul, map_mul, h1, h2]
    refine ⟨{ toFun := Quotient.lift g hg
              map_one' := map_one g
              map_zero' := map_zero g
              map_mul' := fun a b => Quotient.inductionOn₂ a b fun a b => map_mul g a b
              map_add' := fun a b => Quotient.inductionOn₂ a b fun a b => map_add g a b }, hι⟩
  · intro R _ g h hgh
    have key : ∀ a : FreeAlgebra Int A, g (a : c.Quotient) = h (a : c.Quotient) := by
      intro a
      induction a using FreeAlgebra.induction with
      | grade0 n =>
        have hn : ((algebraMap Int (FreeAlgebra Int A) n : FreeAlgebra Int A) : c.Quotient) =
            (n : c.Quotient) := by
          rw [eq_intCast]
          exact map_intCast c.mk' n
        rw [hn, map_intCast, map_intCast]
      | grade1 x => exact hgh x
      | mul a b ha hb => rw [RingCon.coe_mul, map_mul, map_mul, ha, hb]
      | add a b ha hb => rw [RingCon.coe_add, map_add, map_add, ha, hb]
    exact RingHom.ext fun a => Quotient.inductionOn a key

end UEAData

/-! ### Cartan subalgebra and weight space paths (theorems 65-75) -/

/-- An abelian Cartan subalgebra: a subalgebra on which the bracket is zero and which is its own
normalizer. In general a Cartan subalgebra is nilpotent and its own normalizer; for semisimple
algebras over a field of characteristic 0 it is abelian. -/
structure CartanData where
  isCartan : A → Prop
  cartanZero : isCartan L.zero
  cartanAdd : ∀ x y, isCartan x → isCartan y → isCartan (L.add x y)
  cartanNeg : ∀ x, isCartan x → isCartan (L.neg x)
  cartanComm : ∀ x y : A, isCartan x → isCartan y →
    Path (L.bracket x y) L.zero
  /-- An element whose brackets with the subalgebra lie in it belongs to it. -/
  selfNormalizing : ∀ x, (∀ h, isCartan h → isCartan (L.bracket h x)) → isCartan x

namespace CartanData

variable (C : L.CartanData)

/-- The adjoint action of an element `h` of the subalgebra. Its eigenvalues give the decomposition
into weight spaces. -/
def weightDecomp (_ : L.CartanData) (h x : A) : A := L.bracket h x

/-- The bracket of a Cartan element with zero is zero. -/
noncomputable def weightDecompZero (h : A) (_ : C.isCartan h) :
    Path (C.weightDecomp L h L.zero) L.zero := L.bracketZeroRight h

/-- The weight space of `χ`: the elements `x` with `[h, x] = χ(h) x` for all `h` in the
subalgebra. -/
def WeightSpace (χ : A → Int) (x : A) : Prop :=
  ∀ h, C.isCartan h → L.bracket h x = L.group.zsmul (χ h) x

/-- The weight space of zero is the subalgebra. -/
theorem weightSpace_zero (x : A) : C.WeightSpace L (fun _ => 0) x ↔ C.isCartan x := by
  let _ := L.group
  constructor
  · intro hx
    refine C.selfNormalizing x fun h hh => ?_
    rw [hx h hh]
    show C.isCartan ((0 : Int) • x)
    rw [zero_smul]
    exact C.cartanZero
  · intro hx h hh
    rw [(C.cartanComm h x hh hx).toEq]
    exact (zero_smul Int x).symm

/-- The bracket of elements of weights `χ` and `ψ` has weight `χ + ψ`. -/
theorem weightSpace_bracket {χ ψ : A → Int} {x y : A} (hx : C.WeightSpace L χ x)
    (hy : C.WeightSpace L ψ y) :
    C.WeightSpace L (fun h => χ h + ψ h) (L.bracket x y) := by
  let _ := L.group
  intro h hh
  have h1 : L.bracket h (L.bracket x y) =
      L.bracket (L.bracket h x) y + L.bracket x (L.bracket h y) := by
    rw [L.bracket_bracket h x y]
    show _ = L.bracket h (L.bracket x y) + -L.bracket x (L.bracket h y) + _
    rw [neg_add_cancel_right]
  let left : A →+ A := AddMonoidHom.mk' (fun a => L.bracket a y)
    (fun a b => (L.bracketAddLeft a b y).toEq)
  let right : A →+ A := AddMonoidHom.mk' (L.bracket x)
    (fun a b => (L.bracketAddRight x a b).toEq)
  rw [h1, hx h hh, hy h hh]
  show left (χ h • x) + right (ψ h • y) = (χ h + ψ h) • L.bracket x y
  rw [map_zsmul, map_zsmul, add_smul]
  rfl

/-- Cartan elements commute. -/
noncomputable def cartan_comm (x y : A) (hx : C.isCartan x) (hy : C.isCartan y) :
    Path (L.bracket x y) L.zero :=
  C.cartanComm x y hx hy

/-- Zero is Cartan. -/
theorem cartan_has_zero : C.isCartan L.zero := C.cartanZero

/-- A Cartan element sends zero to zero. -/
noncomputable def weight_decomp_zero (h : A) (hh : C.isCartan h) :
    Path (C.weightDecomp L h L.zero) L.zero :=
  C.weightDecompZero L h hh

/-- The path `cartanComm`, composed with the reflexive path, reduces to itself. -/
noncomputable def cartan_comm_right_unit (x y : A) (hx : C.isCartan x) (hy : C.isCartan y) :
    RwEq (Path.trans (C.cartanComm x y hx hy) (Path.refl _))
         (C.cartanComm x y hx hy) :=
  rweq_of_lie_step (LieStep.right_unit _)

/-- The path `cartanComm`, composed with its inverse, is trivial. -/
noncomputable def cartan_comm_inverse_cancel (x y : A) (hx : C.isCartan x) (hy : C.isCartan y) :
    RwEq (Path.trans (C.cartanComm x y hx hy) (Path.symm (C.cartanComm x y hx hy)))
         (Path.refl _) :=
  rweq_of_lie_step (LieStep.inverse_cancel _)

/-- The action of a Cartan element respects paths. -/
noncomputable def weight_decomp_congr (h : A) {x₁ x₂ : A} (p : Path x₁ x₂) :
    Path (C.weightDecomp L h x₁) (C.weightDecomp L h x₂) :=
  Path.congrArg (C.weightDecomp L h) p

/-- Weight decomposition congruence on Cartan element. -/
noncomputable def weight_decomp_congr_left {h₁ h₂ : A} (p : Path h₁ h₂) (x : A) :
    Path (C.weightDecomp L h₁ x) (C.weightDecomp L h₂ x) :=
  Path.congrArg (fun t => C.weightDecomp L t x) p

/-- Weight decomposition congruence both. -/
noncomputable def weight_decomp_congr_both {h₁ h₂ x₁ x₂ : A} (p : Path h₁ h₂) (q : Path x₁ x₂) :
    Path (C.weightDecomp L h₁ x₁) (C.weightDecomp L h₂ x₂) :=
  Path.trans (Path.congrArg (fun t => C.weightDecomp L t x₁) p) (Path.congrArg (C.weightDecomp L h₂) q)

/-- The reflexive path, composed with `cartanComm`, reduces to `cartanComm`. -/
noncomputable def cartan_comm_left_unit (x y : A) (hx : C.isCartan x) (hy : C.isCartan y) :
    RwEq (Path.trans (Path.refl _) (C.cartanComm x y hx hy))
         (C.cartanComm x y hx hy) :=
  rweq_of_lie_step (LieStep.left_unit _)

/-- The path `weightDecompZero`, composed with the reflexive path, reduces to itself. -/
noncomputable def weight_decomp_zero_right_unit (h : A) (hh : C.isCartan h) :
    RwEq (Path.trans (C.weightDecompZero L h hh) (Path.refl _))
         (C.weightDecompZero L h hh) :=
  rweq_of_lie_step (LieStep.right_unit _)

/-- The path `weightDecompZero`, composed with its inverse, is trivial. -/
noncomputable def weight_decomp_zero_inverse_cancel (h : A) (hh : C.isCartan h) :
    RwEq (Path.trans (C.weightDecompZero L h hh) (Path.symm (C.weightDecompZero L h hh)))
         (Path.refl _) :=
  rweq_of_lie_step (LieStep.inverse_cancel _)

end CartanData

end LieBracketData

/-! ### Lie algebra homomorphism paths (theorems 76-80) -/

/-- Lie algebra homomorphism data. -/
structure LieHomData (A : Type u) (B : Type v)
    (LA : LieBracketData A) (LB : LieBracketData B) where
  hom : A → B
  homZero : Path (hom LA.zero) LB.zero
  homBracket : ∀ x y : A,
    Path (hom (LA.bracket x y)) (LB.bracket (hom x) (hom y))
  homAdd : ∀ x y : A,
    Path (hom (LA.add x y)) (LB.add (hom x) (hom y))
  homNeg : ∀ x : A,
    Path (hom (LA.neg x)) (LB.neg (hom x))

namespace LieHomData

variable {A : Type u} {B : Type v}
variable {LA : LieBracketData A} {LB : LieBracketData B}
variable (φ : LieHomData A B LA LB)

/-- A homomorphism preserves zero. -/
noncomputable def hom_zero : Path (φ.hom LA.zero) LB.zero :=
  φ.homZero

/-- A homomorphism preserves the bracket. -/
noncomputable def hom_bracket (x y : A) :
    Path (φ.hom (LA.bracket x y)) (LB.bracket (φ.hom x) (φ.hom y)) :=
  φ.homBracket x y

/-- A homomorphism respects paths. -/
noncomputable def hom_congr {x₁ x₂ : A} (p : Path x₁ x₂) :
    Path (φ.hom x₁) (φ.hom x₂) :=
  Path.congrArg φ.hom p

/-- The path `homBracket`, composed with the reflexive path, reduces to itself. -/
noncomputable def hom_bracket_right_unit (x y : A) :
    RwEq (Path.trans (φ.homBracket x y) (Path.refl _))
         (φ.homBracket x y) :=
  rweq_of_lie_step (LieStep.right_unit _)

/-- The path `homZero`, composed with its inverse, is trivial. -/
noncomputable def hom_zero_inverse_cancel :
    RwEq (Path.trans φ.homZero (Path.symm φ.homZero))
         (Path.refl _) :=
  rweq_of_lie_step (LieStep.inverse_cancel _)

end LieHomData

end

end LieAlgebra
end Path
end ComputationalPaths
