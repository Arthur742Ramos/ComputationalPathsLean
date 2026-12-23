/- 
# Factorization-system path infrastructure

This module packages weak factorization systems and model structures in the
computational-path setting. Factorizations carry explicit `Path.Step` witnesses
so unit-normalization is available as `RwEq`.

The classes of a `WeakFactorizationSystemPaths` consist of paths with their traces, and
`composePath` is an equality of such paths. So a factorization splits the trace
(`trace_split`), and the classes can't be chosen freely (`no_factorization`).

`DividesFactorization` is a factorization system on the positive integers ordered by
divisibility: `a ∣ b` is in the left class if `b / a` is a power of 2 and in the right
class if `b / a` is odd. Every arrow factors in exactly one way, and the left class lifts
against the right one, but not against all arrows.
-/

import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

namespace ComputationalPaths
namespace Factorization

open Path

universe u

/-- A chosen factorization `f = right ∘ left` with explicit step witnesses. -/
structure FactorizationWitness (A : Type u)
    (L R : {a b : A} → Path a b → Prop) {a b : A} (f : Path a b) where
  mid : A
  left : Path a mid
  right : Path mid b
  left_mem : L left
  right_mem : R right
  composePath : Path (Path.trans left right) f
  rightUnitStep :
    Path.Step (Path.trans (Path.trans left right) (Path.refl b)) (Path.trans left right)
  leftUnitStep :
    Path.Step (Path.trans (Path.refl a) (Path.trans left right)) (Path.trans left right)

namespace FactorizationWitness

variable {A : Type u}
variable {L R : {a b : A} → Path a b → Prop}
variable {a b : A} {f : Path a b}

/-- The composite map produced by the factorization witness. -/
noncomputable def composite (F : FactorizationWitness A L R f) : Path a b :=
  Path.trans F.left F.right

noncomputable def right_unit_rweq (F : FactorizationWitness A L R f) :
    RwEq (Path.trans F.composite (Path.refl b)) F.composite :=
  rweq_of_step F.rightUnitStep

noncomputable def left_unit_rweq (F : FactorizationWitness A L R f) :
    RwEq (Path.trans (Path.refl a) F.composite) F.composite :=
  rweq_of_step F.leftUnitStep

/-- The trace of a path is the trace of the left factor followed by that of the right factor. -/
theorem trace_split (F : FactorizationWitness A L R f) :
    F.left.steps ++ F.right.steps = f.steps :=
  _root_.congrArg Path.steps F.composePath.toEq

end FactorizationWitness

/-- If the paths of the left class have a nonempty trace, a reflexive path has no factorization. -/
theorem no_factorization {A : Type u} {R : {a b : A} → Path a b → Prop} (a : A) :
    IsEmpty (FactorizationWitness A (fun p => p.steps ≠ []) R (Path.refl a)) :=
  ⟨fun F => F.left_mem (List.append_eq_nil_iff.1 F.trace_split).1⟩

/-- Weak factorization systems packaged with path-level factor data. -/
structure WeakFactorizationSystemPaths (A : Type u) where
  leftClass : {a b : A} → Path a b → Prop
  rightClass : {a b : A} → Path a b → Prop
  factor : ∀ {a b : A} (f : Path a b),
    FactorizationWitness A leftClass rightClass f
  left_closed_trans :
    ∀ {a b c : A} (f : Path a b) (g : Path b c),
      leftClass f → leftClass g → leftClass (Path.trans f g)
  right_closed_trans :
    ∀ {a b c : A} (f : Path a b) (g : Path b c),
      rightClass f → rightClass g → rightClass (Path.trans f g)

namespace WeakFactorizationSystemPaths

variable {A : Type u} (W : WeakFactorizationSystemPaths A)

/-- Composite associated to the chosen factorization of `f`. -/
noncomputable def factorComposite {a b : A} (f : Path a b) : Path a b :=
  (W.factor f).composite

noncomputable def factor_right_unit_step {a b : A} (f : Path a b) :
    Path.Step (Path.trans (W.factorComposite f) (Path.refl b)) (W.factorComposite f) :=
  (W.factor f).rightUnitStep

noncomputable def factor_left_unit_step {a b : A} (f : Path a b) :
    Path.Step (Path.trans (Path.refl a) (W.factorComposite f)) (W.factorComposite f) :=
  (W.factor f).leftUnitStep

noncomputable def factor_right_unit_rweq {a b : A} (f : Path a b) :
    RwEq (Path.trans (W.factorComposite f) (Path.refl b)) (W.factorComposite f) :=
  rweq_of_step (W.factor_right_unit_step f)

noncomputable def factor_left_unit_rweq {a b : A} (f : Path a b) :
    RwEq (Path.trans (Path.refl a) (W.factorComposite f)) (W.factorComposite f) :=
  rweq_of_step (W.factor_left_unit_step f)

end WeakFactorizationSystemPaths

/-- The trivial weak factorization system where every path lies in both classes. -/
noncomputable def trivialWeakFactorizationSystem (A : Type u) : WeakFactorizationSystemPaths A where
  leftClass := fun {a _} _ => a = a
  rightClass := fun {a _} _ => a = a
  factor := by
    intro a b f
    refine
      { mid := b
        left := f
        right := Path.refl b
        left_mem := rfl
        right_mem := rfl
        composePath := ?_
        rightUnitStep := ?_
        leftUnitStep := ?_ }
    · exact Path.stepChain (Path.trans_refl_right f)
    · exact Path.Step.trans_refl_right (Path.trans f (Path.refl b))
    · exact Path.Step.trans_refl_left (Path.trans f (Path.refl b))
  left_closed_trans := fun _ _ _ _ => rfl
  right_closed_trans := fun _ _ _ _ => rfl

/-- The factorization system whose left class are the paths with an empty trace. -/
noncomputable def traceFactorizationSystem (A : Type u) : WeakFactorizationSystemPaths A where
  leftClass := fun p => p.steps = []
  rightClass := fun _ => True
  factor := fun {a b} f =>
    { mid := a
      left := Path.refl a
      right := f
      left_mem := rfl
      right_mem := trivial
      composePath := Path.stepChain (Path.trans_refl_left f)
      rightUnitStep := Path.Step.trans_refl_right _
      leftUnitStep := Path.Step.trans_refl_left _ }
  left_closed_trans := fun f g hf hg => by
    show f.steps ++ g.steps = []
    rw [hf, hg, List.append_nil]
  right_closed_trans := fun _ _ _ _ => trivial

/-- Every other factorization for these classes has the same trace on the right. -/
theorem traceFactorization_right {A : Type u} {a b : A} {f : Path a b}
    (F : FactorizationWitness A (traceFactorizationSystem A).leftClass
      (traceFactorizationSystem A).rightClass f) : F.right.steps = f.steps := by
  have h : F.left.steps = [] := F.left_mem
  rw [← F.trace_split, h, List.nil_append]

/-! ## Divisibility -/

namespace DividesFactorization

/-- The left class: `b` is `a` times a power of 2. -/
def Left (a b : Nat) : Prop := ∃ k, b = a * 2 ^ k

/-- The right class: `b` is `a` times an odd number. -/
def Right (a b : Nat) : Prop := ∃ m, Odd m ∧ b = a * m

/-- Every divisibility factors into one of the left class and one of the right class. -/
theorem factor {a b : Nat} (hb : 0 < b) (h : a ∣ b) : ∃ c, Left a c ∧ Right c b := by
  obtain ⟨q, rfl⟩ := h
  have hq : q ≠ 0 := by
    rintro rfl
    exact absurd hb (by simp)
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hq
  exact ⟨a * 2 ^ k, ⟨k, rfl⟩, m, hm, (mul_assoc _ _ _).symm⟩

/-- The left class lifts against the right class: in a square with `a → b` on the left and
`c → d` on the right there is an arrow from `b` to `c`. -/
theorem lift {a b c d : Nat} (ha : 0 < a) (hab : Left a b) (hcd : Right c d) (hac : a ∣ c)
    (hbd : b ∣ d) : b ∣ c := by
  obtain ⟨k, rfl⟩ := hab
  obtain ⟨m, hm, rfl⟩ := hcd
  obtain ⟨q, rfl⟩ := hac
  refine Nat.mul_dvd_mul_left a ?_
  rw [mul_assoc] at hbd
  exact Nat.Coprime.dvd_of_dvd_mul_right (hm.coprime_two_left.pow_left k)
    (Nat.dvd_of_mul_dvd_mul_left ha hbd)

/-- The middle object of a factorization is determined. -/
noncomputable def uniqueMiddle {a b c c' : Nat} (ha : 0 < a) (h : Left a c) (h' : Right c b)
    (g : Left a c') (g' : Right c' b) : Path c c' :=
  Path.stepChain (by
    have d1 : ∀ {x y : Nat}, Left x y → x ∣ y := fun ⟨k, e⟩ => ⟨2 ^ k, e⟩
    have d2 : ∀ {x y : Nat}, Right x y → x ∣ y := fun ⟨m, _, e⟩ => ⟨m, e⟩
    exact Nat.dvd_antisymm (lift ha h g' (d1 g) (d2 h')) (lift ha g h' (d1 h) (d2 g')))

/-- The left class doesn't lift against the arrow from 1 to 2, which isn't in the right class. -/
theorem no_lift : Left 1 2 ∧ (1 : Nat) ∣ 1 ∧ (2 : Nat) ∣ 2 ∧ ¬ (2 : Nat) ∣ 1 :=
  ⟨⟨1, rfl⟩, by decide, by decide, by decide⟩

end DividesFactorization

/-- Model-structure data with factorization axioms tracked by explicit steps. -/
structure ModelStructurePaths (A : Type u) where
  weakEquivalence : {a b : A} → Path a b → Prop
  cofibration : {a b : A} → Path a b → Prop
  fibration : {a b : A} → Path a b → Prop
  cofTrivFib : WeakFactorizationSystemPaths A
  trivCofFib : WeakFactorizationSystemPaths A
  weq_refl : ∀ (a : A), weakEquivalence (Path.refl a)
  weq_trans :
    ∀ {a b c : A} (f : Path a b) (g : Path b c),
      weakEquivalence f → weakEquivalence g → weakEquivalence (Path.trans f g)
  cof_factor_step :
    ∀ {a b : A} (f : Path a b),
      Path.Step
        (Path.trans (cofTrivFib.factorComposite f) (Path.refl b))
        (cofTrivFib.factorComposite f)
  fib_factor_step :
    ∀ {a b : A} (f : Path a b),
      Path.Step
        (Path.trans (Path.refl a) (trivCofFib.factorComposite f))
        (trivCofFib.factorComposite f)

namespace ModelStructurePaths

variable {A : Type u} (M : ModelStructurePaths A)

noncomputable def cof_factor_rweq {a b : A} (f : Path a b) :
    RwEq
      (Path.trans (M.cofTrivFib.factorComposite f) (Path.refl b))
      (M.cofTrivFib.factorComposite f) :=
  rweq_of_step (M.cof_factor_step f)

noncomputable def fib_factor_rweq {a b : A} (f : Path a b) :
    RwEq
      (Path.trans (Path.refl a) (M.trivCofFib.factorComposite f))
      (M.trivCofFib.factorComposite f) :=
  rweq_of_step (M.fib_factor_step f)

end ModelStructurePaths

/-- The trivial model structure induced by the trivial weak factorization system. -/
noncomputable def trivialModelStructurePaths (A : Type u) : ModelStructurePaths A where
  weakEquivalence := fun _ => True
  cofibration := fun _ => True
  fibration := fun _ => True
  cofTrivFib := trivialWeakFactorizationSystem A
  trivCofFib := trivialWeakFactorizationSystem A
  weq_refl := fun _ => trivial
  weq_trans := fun _ _ _ _ => trivial
  cof_factor_step := by
    intro a b f
    exact (trivialWeakFactorizationSystem A).factor_right_unit_step f
  fib_factor_step := by
    intro a b f
    exact (trivialWeakFactorizationSystem A).factor_left_unit_step f

end Factorization
end ComputationalPaths
