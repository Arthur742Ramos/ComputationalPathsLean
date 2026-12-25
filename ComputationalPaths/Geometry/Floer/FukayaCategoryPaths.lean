/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Geometry.Floer.FloerHomologyPaths
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Fukaya categories

This module records the algebra of a Fukaya category up to the operation `μ₃`: groups of
morphisms between objects, and operations `μ₁`, `μ₂`, `μ₃` that satisfy the first three
A∞ relations. The coefficients have characteristic 2, so that there are no signs. The laws are
given by `Path`s, normalized by `Path.Step`, and compared by `RwEq`.

The composition is associative only up to the terms with `μ₃`. The operations `μ₄`, `μ₅`, … and
the relations that contain them are not recorded, and neither are gradings. The operations are
data: Lagrangian submanifolds and the discs that define the operations don't occur.

## Key Results

- `mu1_id`: the units are cycles; this follows from the Leibniz rule
- `mu2_cycle`: the composite of two cycles is a cycle
- `assoc_up_to_boundary`: on cycles the composition is associative up to a boundary
- `ofDifferentialRing`: a ring of characteristic 2 with an element `D` such that `D² = 0`;
  the differential is `f ↦ D f + f D`
- `matrix_leibniz_needs_both_terms`: `μ₁ (f g) = (μ₁ f) g` fails for `2 × 2` matrices

## References

- Seidel, "Fukaya Categories and Picard-Lefschetz Theory", Section 1
-/

namespace ComputationalPaths
namespace Floer
namespace FukayaCategoryPaths

open Path
open FloerHomologyPaths

universe u v w

/-- Domain-specific rewrite tags for Fukaya-category coherence moves. -/
inductive FukayaStep : Type
  | assoc
  | unitLeft
  | unitRight
  | differentialSquare
  | leibniz
  | bridge

/-- The operations `μ₁`, `μ₂`, `μ₃` of a Fukaya category with coefficients of characteristic 2,
and the first three A∞ relations. Composites are written in the order of the arrows. The units
are strict for `μ₂`. For strict units in the usual sense `μ₃` would also have to vanish if one of
its arguments is a unit; this isn't required. -/
structure FukayaCategoryPathData (Obj : Type v) (Mor : Obj → Obj → Type u)
    [∀ X Y, AddCommGroup (Mor X Y)] where
  idMor : (X : Obj) → Mor X X
  mu1 : {X Y : Obj} → Mor X Y →+ Mor X Y
  mu2 : {X Y Z : Obj} → Mor X Y →+ Mor Y Z →+ Mor X Z
  mu3 : {W X Y Z : Obj} → Mor W X →+ Mor X Y →+ Mor Y Z →+ Mor W Z
  /-- The coefficients have characteristic 2. -/
  addSelfPath : ∀ {X Y : Obj} (f : Mor X Y), Path (f + f) 0
  unitLeftPath :
    ∀ {X Y : Obj} (f : Mor X Y), Path (mu2 (idMor X) f) f
  unitRightPath :
    ∀ {X Y : Obj} (f : Mor X Y), Path (mu2 f (idMor Y)) f
  /-- The first relation. -/
  differentialSquarePath :
    ∀ {X Y : Obj} (f : Mor X Y), Path (mu1 (mu1 f)) 0
  /-- The second relation, which is the Leibniz rule. -/
  leibnizPath :
    ∀ {X Y Z : Obj} (f : Mor X Y) (g : Mor Y Z),
      Path (mu1 (mu2 f g)) (mu2 (mu1 f) g + mu2 f (mu1 g))
  /-- The third relation: `μ₃` is a homotopy between the two ways to compose. -/
  assocPath :
    ∀ {W X Y Z : Obj} (f : Mor W X) (g : Mor X Y) (h : Mor Y Z),
      Path (mu2 (mu2 f g) h + mu2 f (mu2 g h))
        (mu1 (mu3 f g h) + mu3 (mu1 f) g h + mu3 f (mu1 g) h + mu3 f g (mu1 h))

namespace FukayaCategoryPathData

variable {Obj : Type v} {Mor : Obj → Obj → Type u} [∀ X Y, AddCommGroup (Mor X Y)]
variable (F : FukayaCategoryPathData Obj Mor)

/-- The zero morphism. -/
def zeroMor (_F : FukayaCategoryPathData Obj Mor) (X Y : Obj) : Mor X Y := 0

/-- The object where a morphism starts. -/
def source (_F : FukayaCategoryPathData Obj Mor) {X Y : Obj} (_f : Mor X Y) : Obj := X

/-- The object where a morphism ends. -/
def target (_F : FukayaCategoryPathData Obj Mor) {X Y : Obj} (_f : Mor X Y) : Obj := Y

/-- The units are cycles. -/
theorem mu1_id (X : Obj) : F.mu1 (F.idMor X) = 0 := by
  have h := (F.leibnizPath (F.idMor X) (F.idMor X)).toEq
  rw [(F.unitLeftPath _).toEq, (F.unitRightPath _).toEq, (F.unitLeftPath _).toEq,
    (F.addSelfPath _).toEq] at h
  exact h

variable {W X Y Z : Obj}

/-- The composite of two cycles is a cycle. -/
theorem mu2_cycle {f : Mor X Y} {g : Mor Y Z} (hf : F.mu1 f = 0) (hg : F.mu1 g = 0) :
    F.mu1 (F.mu2 f g) = 0 := by
  rw [(F.leibnizPath f g).toEq, hf, hg]
  simp

/-- For three cycles, the two ways to compose differ by a boundary. -/
theorem assoc_up_to_boundary {f : Mor W X} {g : Mor X Y} {h : Mor Y Z} (hf : F.mu1 f = 0)
    (hg : F.mu1 g = 0) (hh : F.mu1 h = 0) :
    F.mu2 (F.mu2 f g) h + F.mu2 f (F.mu2 g h) = F.mu1 (F.mu3 f g h) := by
  rw [(F.assocPath f g h).toEq, hf, hg, hh]
  simp

/-- The class of a composite of cycles doesn't change if a boundary is added to a factor. -/
theorem mu2_boundary (f : Mor X Y) {g : Mor Y Z} (hg : F.mu1 g = 0) :
    F.mu2 (F.mu1 f) g = F.mu1 (F.mu2 f g) := by
  rw [(F.leibnizPath f g).toEq, hg, map_zero, add_zero]

/-- Compare left and right unit forms by an explicit composite path. -/
noncomputable def leftToRightUnitPath (f : Mor X Y) :
    Path (F.mu2 (F.idMor X) f) (F.mu2 f (F.idMor Y)) :=
  Path.trans (F.unitLeftPath f) (Path.symm (F.unitRightPath f))

/-- Step witness: right-unit normalization for associativity coherence. -/
noncomputable def assoc_step (f : Mor W X) (g : Mor X Y) (h : Mor Y Z) :
    Path.Step
      (Path.trans (F.assocPath f g h)
      (Path.refl (F.mu1 (F.mu3 f g h) + F.mu3 (F.mu1 f) g h + F.mu3 f (F.mu1 g) h +
        F.mu3 f g (F.mu1 h))))
      (F.assocPath f g h) :=
  Path.Step.trans_refl_right (F.assocPath f g h)

/-- The path `assocPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def assoc_rweq (f : Mor W X) (g : Mor X Y) (h : Mor Y Z) :
    RwEq
      (Path.trans (F.assocPath f g h)
      (Path.refl (F.mu1 (F.mu3 f g h) + F.mu3 (F.mu1 f) g h + F.mu3 f (F.mu1 g) h +
        F.mu3 f g (F.mu1 h))))
      (F.assocPath f g h) :=
  rweq_of_step (F.assoc_step f g h)

/-- Step witness: right-unit normalization for left-unit coherence. -/
noncomputable def unitLeft_step (f : Mor X Y) :
    Path.Step
      (Path.trans (F.unitLeftPath f) (Path.refl f))
      (F.unitLeftPath f) :=
  Path.Step.trans_refl_right (F.unitLeftPath f)

/-- The path `unitLeftPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def unitLeft_rweq (f : Mor X Y) :
    RwEq
      (Path.trans (F.unitLeftPath f) (Path.refl f))
      (F.unitLeftPath f) :=
  rweq_of_step (F.unitLeft_step f)

/-- Step witness: right-unit normalization for right-unit coherence. -/
noncomputable def unitRight_step (f : Mor X Y) :
    Path.Step
      (Path.trans (F.unitRightPath f) (Path.refl f))
      (F.unitRightPath f) :=
  Path.Step.trans_refl_right (F.unitRightPath f)

/-- The path `unitRightPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def unitRight_rweq (f : Mor X Y) :
    RwEq
      (Path.trans (F.unitRightPath f) (Path.refl f))
      (F.unitRightPath f) :=
  rweq_of_step (F.unitRight_step f)

/-- Step witness: right-unit normalization for differential-square coherence. -/
noncomputable def differentialSquare_step (f : Mor X Y) :
    Path.Step
      (Path.trans (F.differentialSquarePath f) (Path.refl (F.zeroMor X Y)))
      (F.differentialSquarePath f) :=
  Path.Step.trans_refl_right (F.differentialSquarePath f)

/-- The path `differentialSquarePath`, composed with the reflexive path, reduces to itself. -/
noncomputable def differentialSquare_rweq (f : Mor X Y) :
    RwEq
      (Path.trans (F.differentialSquarePath f) (Path.refl (F.zeroMor X Y)))
      (F.differentialSquarePath f) :=
  rweq_of_step (F.differentialSquare_step f)

/-- Step witness: right-unit normalization for Leibniz coherence. -/
noncomputable def leibniz_step (f : Mor X Y) (g : Mor Y Z) :
    Path.Step
      (Path.trans (F.leibnizPath f g) (Path.refl (F.mu2 (F.mu1 f) g + F.mu2 f (F.mu1 g))))
      (F.leibnizPath f g) :=
  Path.Step.trans_refl_right (F.leibnizPath f g)

/-- The path `leibnizPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def leibniz_rweq (f : Mor X Y) (g : Mor Y Z) :
    RwEq
      (Path.trans (F.leibnizPath f g) (Path.refl (F.mu2 (F.mu1 f) g + F.mu2 f (F.mu1 g))))
      (F.leibnizPath f g) :=
  rweq_of_step (F.leibniz_step f g)

/-- Step witness: right-unit normalization for unit-comparison path. -/
noncomputable def leftToRightUnit_step (f : Mor X Y) :
    Path.Step
      (Path.trans (F.leftToRightUnitPath f) (Path.refl (F.mu2 f (F.idMor Y))))
      (F.leftToRightUnitPath f) :=
  Path.Step.trans_refl_right (F.leftToRightUnitPath f)

/-- The path `leftToRightUnitPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def leftToRightUnit_rweq (f : Mor X Y) :
    RwEq
      (Path.trans (F.leftToRightUnitPath f) (Path.refl (F.mu2 f (F.idMor Y))))
      (F.leftToRightUnitPath f) :=
  rweq_of_step (F.leftToRightUnit_step f)

/-- The inverse of `assocPath`, composed with it, is trivial. -/
noncomputable def assoc_cancel_rweq (f : Mor W X) (g : Mor X Y) (h : Mor Y Z) :
    RwEq
      (Path.trans (Path.symm (F.assocPath f g h)) (F.assocPath f g h))
      (Path.refl (F.mu1 (F.mu3 f g h) + F.mu3 (F.mu1 f) g h + F.mu3 f (F.mu1 g) h +
        F.mu3 f g (F.mu1 h))) :=
  rweq_cmpA_inv_left (F.assocPath f g h)

/-- The inverse of `leftToRightUnitPath`, composed with it, is trivial. -/
noncomputable def leftToRightUnit_cancel_rweq (f : Mor X Y) :
    RwEq
      (Path.trans (Path.symm (F.leftToRightUnitPath f)) (F.leftToRightUnitPath f))
      (Path.refl (F.mu2 f (F.idMor Y))) :=
  rweq_cmpA_inv_left (F.leftToRightUnitPath f)

end FukayaCategoryPathData

/-- Homomorphisms from the groups of morphisms to the group of a Floer complex that commute with
the differentials. -/
structure FukayaToFloerBridge {Obj : Type v} {Mor : Obj → Obj → Type u}
    [∀ X Y, AddCommGroup (Mor X Y)] {Gen : Type w} [AddCommGroup Gen]
    (F : FukayaCategoryPathData Obj Mor)
    (H : FloerHomologyPathData Gen) where
  morphismToGenerator : {X Y : Obj} → Mor X Y →+ Gen
  mu1ToDifferentialPath :
    ∀ {X Y : Obj} (f : Mor X Y),
      Path (morphismToGenerator (F.mu1 f)) (H.differential (morphismToGenerator f))

namespace FukayaToFloerBridge

variable {Obj : Type v} {Mor : Obj → Obj → Type u} [∀ X Y, AddCommGroup (Mor X Y)]
variable {Gen : Type w} [AddCommGroup Gen]
variable {F : FukayaCategoryPathData Obj Mor}
variable {H : FloerHomologyPathData Gen}
variable (B : FukayaToFloerBridge F H)

/-- The image of a unit is a cycle, because the unit is one. -/
noncomputable def idToCyclePath (X : Obj) :
    Path (H.differential (B.morphismToGenerator (F.idMor X))) H.zero :=
  Path.trans (Path.symm (B.mu1ToDifferentialPath (F.idMor X)))
    (Path.stepChain (by rw [F.mu1_id, map_zero]; rfl))

/-- Step witness: right-unit normalization for μ₁/differential compatibility. -/
noncomputable def mu1ToDifferential_step {X Y : Obj} (f : Mor X Y) :
    Path.Step
      (Path.trans
        (B.mu1ToDifferentialPath f)
        (Path.refl (H.differential (B.morphismToGenerator f))))
      (B.mu1ToDifferentialPath f) :=
  Path.Step.trans_refl_right (B.mu1ToDifferentialPath f)

/-- The path `mu1ToDifferentialPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def mu1ToDifferential_rweq {X Y : Obj} (f : Mor X Y) :
    RwEq
      (Path.trans
        (B.mu1ToDifferentialPath f)
        (Path.refl (H.differential (B.morphismToGenerator f))))
      (B.mu1ToDifferentialPath f) :=
  rweq_of_step (B.mu1ToDifferential_step f)

/-- Step witness: right-unit normalization for identity-to-cycle transport. -/
noncomputable def idToCycle_step (X : Obj) :
    Path.Step
      (Path.trans (B.idToCyclePath X) (Path.refl H.zero))
      (B.idToCyclePath X) :=
  Path.Step.trans_refl_right (B.idToCyclePath X)

/-- The path `idToCyclePath`, composed with the reflexive path, reduces to itself. -/
noncomputable def idToCycle_rweq (X : Obj) :
    RwEq
      (Path.trans (B.idToCyclePath X) (Path.refl H.zero))
      (B.idToCyclePath X) :=
  rweq_of_step (B.idToCycle_step X)

/-- The inverse of `idToCyclePath`, composed with it, is trivial. -/
noncomputable def idToCycle_cancel_rweq (X : Obj) :
    RwEq
      (Path.trans (Path.symm (B.idToCyclePath X)) (B.idToCyclePath X))
      (Path.refl H.zero) :=
  rweq_cmpA_inv_left (B.idToCyclePath X)

end FukayaToFloerBridge

/-- The trivial model: one object, and the zero group of morphisms. -/
noncomputable def trivialFukayaCategoryPathData :
    FukayaCategoryPathData PUnit.{v + 1} (fun _ _ => PUnit.{u + 1}) where
  idMor := fun _ => PUnit.unit
  mu1 := 0
  mu2 := 0
  mu3 := 0
  addSelfPath := fun _ => Path.refl _
  unitLeftPath := fun _ => Path.refl _
  unitRightPath := fun _ => Path.refl _
  differentialSquarePath := fun _ => Path.refl _
  leibnizPath := fun _ _ => Path.refl _
  assocPath := fun _ _ _ => Path.refl _

/-- Trivial bridge instance between Fukaya and Floer path packages. -/
noncomputable def trivialFukayaToFloerBridge :
    FukayaToFloerBridge trivialFukayaCategoryPathData.{u, v}
      FloerHomologyPaths.trivialFloerHomologyPathData.{w} where
  morphismToGenerator := 0
  mu1ToDifferentialPath := fun _ => Path.refl _

/-! ## Rings with a differential -/

section DifferentialRing

variable {R : Type u} [Ring R] [CharP R 2]

/-- The endomorphisms of one object form a ring `R` of characteristic 2, and an element `D` with
square zero gives the differential `f ↦ D f + f D`. This is the ring of endomorphisms of a complex
with the differential `D`. The composition is associative, so `μ₃` is zero. -/
noncomputable def ofDifferentialRing (D : R) (hD : D * D = 0) :
    FukayaCategoryPathData PUnit.{v + 1} (fun _ _ => R) where
  idMor := fun _ => 1
  mu1 := AddMonoidHom.mulLeft D + AddMonoidHom.mulRight D
  mu2 := AddMonoidHom.mul
  mu3 := 0
  addSelfPath := fun f => Path.stepChain (CharTwo.add_self_eq_zero f)
  unitLeftPath := fun f => Path.stepChain (one_mul f)
  unitRightPath := fun f => Path.stepChain (mul_one f)
  differentialSquarePath := fun f => Path.stepChain (by
    show D * (D * f + f * D) + (D * f + f * D) * D = 0
    have h1 : D * (D * f + f * D) + (D * f + f * D) * D =
        D * D * f + (D * f * D + D * f * D) + f * (D * D) := by noncomm_ring
    rw [h1, hD, CharTwo.add_self_eq_zero, zero_mul, mul_zero, add_zero, add_zero])
  leibnizPath := fun f g => Path.stepChain (by
    show D * (f * g) + f * g * D = (D * f + f * D) * g + f * (D * g + g * D)
    have h1 : (D * f + f * D) * g + f * (D * g + g * D) =
        D * (f * g) + f * g * D + (f * D * g + f * D * g) := by noncomm_ring
    rw [h1, CharTwo.add_self_eq_zero, add_zero])
  assocPath := fun f g h => Path.stepChain (by
    show f * g * h + f * (g * h) = D * 0 + 0 * D + 0 + 0 + 0
    rw [mul_assoc, CharTwo.add_self_eq_zero, mul_zero, zero_mul]
    simp)

end DifferentialRing

/-- For the `2 × 2` matrices modulo 2 with `D = e₀₁` the rule `μ₁ (f g) = (μ₁ f) g`, without the
second term, is false: take `f = 1` and `g = e₁₀`. -/
theorem matrix_leibniz_needs_both_terms :
    let D : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![0, 1], ![0, 0]]
    let mu1 := fun f : Matrix (Fin 2) (Fin 2) (ZMod 2) => D * f + f * D
    D * D = 0 ∧ ¬ ∀ f g, mu1 (f * g) = mu1 f * g := by
  intro D mu1
  refine ⟨Matrix.ext fun i j => ?_, fun h => ?_⟩
  · show (D * D) i j = (0 : ZMod 2)
    revert i j
    decide
  have h1 := congrFun (congrFun (h 1 (Matrix.of ![![0, 0], ![1, 0]])) 0) 0
  revert h1
  decide

end FukayaCategoryPaths
end Floer
end ComputationalPaths
