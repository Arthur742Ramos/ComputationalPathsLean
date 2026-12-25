/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-!
# Weak factorization systems and model structures on paths

This module packages weak factorization systems and model structures in the
computational-path setting. Factorizations carry explicit `Path.Step` witnesses
so unit-normalization is available as `RwEq`.

The category is that of the paths in a type with their traces: composition is `Path.trans`, and
two arrows are equal if their traces are. Its isomorphisms are the paths with an empty trace.
A factorization splits the trace (`trace_split`), and so the classes can't be chosen freely
(`no_factorization`). A retract of a path has the same end points and the same trace
(`IsRetract.steps_eq`), so every class is closed under retracts (`IsRetract.closed`).

In a `WeakFactorizationSystemPaths` each of the two classes consists of the paths that lift
against the other one, and every path factors. Closure under composition is a theorem. The
paths can't all be in both classes (`not_all_all`). A `ModelStructurePaths` has two such systems,
made from the cofibrations, the fibrations and the weak equivalences, and the weak equivalences
satisfy 2-out-of-3. The paths can't all be in the three classes (`not_all_model`).

`DividesFactorization` is a factorization system on the positive integers ordered by
divisibility: `a ∣ b` is in the left class if `b / a` is a power of 2 and in the right
class if `b / a` is odd. Every arrow factors in exactly one way, and the left class lifts
against the right one, but not against all arrows.

## References

- Hovey, "Model Categories", Section 1.1
- Riehl, "Categorical Homotopy Theory", Chapter 11
-/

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

/-- The path `composite`, composed with the reflexive path, reduces to itself. -/
noncomputable def right_unit_rweq (F : FactorizationWitness A L R f) :
    RwEq (Path.trans F.composite (Path.refl b)) F.composite :=
  rweq_of_step F.rightUnitStep

/-- The reflexive path, composed with `composite`, reduces to `composite`. -/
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

/-- Two paths with the same trace are equal. -/
theorem path_eq_of_steps {A : Type u} {a b : A} {p q : Path a b} (h : p.steps = q.steps) :
    p = q := by
  cases p
  cases q
  cases h
  rfl

/-! ## Retracts -/

/-- A retract diagram: `f` is a retract of `g` in the arrow category. -/
structure IsRetract {A : Type u} {a b c d : A} (f : Path a b) (g : Path c d) where
  topSec  : Path a c
  topRet  : Path c a
  botSec  : Path b d
  botRet  : Path d b
  sec_ret_top : Path (Path.trans topSec topRet) (Path.refl a)
  sec_ret_bot : Path (Path.trans botSec botRet) (Path.refl b)
  sq_left  : Path (Path.trans topSec g) (Path.trans f botSec)
  sq_right : Path (Path.trans topRet f) (Path.trans g botRet)

/-- Every path is a retract of itself. -/
noncomputable def isRetract_self {A : Type u} {a b : A} (f : Path a b) : IsRetract f f where
  topSec  := Path.refl a
  topRet  := Path.refl a
  botSec  := Path.refl b
  botRet  := Path.refl b
  sec_ret_top := Path.stepChain (Path.trans_refl_left (Path.refl a))
  sec_ret_bot := Path.stepChain (Path.trans_refl_left (Path.refl b))
  sq_left  := Path.trans
    (Path.stepChain (Path.trans_refl_left f))
    (Path.symm (Path.stepChain (Path.trans_refl_right f)))
  sq_right := Path.trans
    (Path.stepChain (Path.trans_refl_left f))
    (Path.symm (Path.stepChain (Path.trans_refl_right f)))

/-- A retract of `g` has the same trace as `g`. The sections have empty traces, because a section
followed by its retraction is a reflexive path. -/
theorem IsRetract.steps_eq {A : Type u} {a b c d : A} {f : Path a b} {g : Path c d}
    (R : IsRetract f g) : f.steps = g.steps := by
  have htop : R.topSec.steps = [] :=
    (List.append_eq_nil_iff.1 (_root_.congrArg Path.steps R.sec_ret_top.toEq)).1
  have hbot : R.botSec.steps = [] :=
    (List.append_eq_nil_iff.1 (_root_.congrArg Path.steps R.sec_ret_bot.toEq)).1
  have h : R.topSec.steps ++ g.steps = f.steps ++ R.botSec.steps :=
    _root_.congrArg Path.steps R.sq_left.toEq
  rw [htop, hbot, List.nil_append, List.append_nil] at h
  exact h.symm

/-- Every class of paths is closed under retracts, so this holds for the classes of a weak
factorization system and for the weak equivalences of a model structure. In this category a
retract is trivial: it has the end points and the trace of the path it is a retract of. -/
theorem IsRetract.closed {A : Type u} (P : {a b : A} → Path a b → Prop) {a b c d : A}
    {f : Path a b} {g : Path c d} (R : IsRetract f g) (hg : P g) : P f := by
  obtain rfl : a = c := R.topSec.toEq
  obtain rfl : b = d := R.botSec.toEq
  rw [path_eq_of_steps R.steps_eq]
  exact hg

/-! ## Lifting -/

/-- The path `i` lifts against `p`: every commutative square with `i` on the left and `p` on the
right has a diagonal. -/
def Lifts {A : Type u} {a b c d : A} (i : Path a b) (p : Path c d) : Prop :=
  ∀ (top : Path a c) (bot : Path b d), Path.trans i bot = Path.trans top p →
    ∃ l : Path b c, Path.trans i l = top ∧ Path.trans l p = bot

/-- A path with an empty trace lifts against all paths. -/
theorem lifts_of_left_nil {A : Type u} {a b c d : A} {i : Path a b} (hi : i.steps = [])
    (p : Path c d) : Lifts i p := by
  intro top bot h
  have h1 : i.steps ++ bot.steps = top.steps ++ p.steps := _root_.congrArg Path.steps h
  have h2 : (Path.symm i).steps = [] := by
    show (i.steps.reverse.map _) = []
    rw [hi]
    rfl
  refine ⟨Path.trans (Path.symm i) top, path_eq_of_steps ?_, path_eq_of_steps ?_⟩
  · show i.steps ++ ((Path.symm i).steps ++ top.steps) = top.steps
    rw [hi, h2, List.nil_append, List.nil_append]
  · show (Path.symm i).steps ++ top.steps ++ p.steps = bot.steps
    rw [h2, List.nil_append, ← h1, hi, List.nil_append]

/-- All paths lift against a path with an empty trace. -/
theorem lifts_of_right_nil {A : Type u} {a b c d : A} (i : Path a b) {p : Path c d}
    (hp : p.steps = []) : Lifts i p := by
  intro top bot h
  have h1 : i.steps ++ bot.steps = top.steps ++ p.steps := _root_.congrArg Path.steps h
  have h2 : (Path.symm p).steps = [] := by
    show (p.steps.reverse.map _) = []
    rw [hp]
    rfl
  refine ⟨Path.trans bot (Path.symm p), path_eq_of_steps ?_, path_eq_of_steps ?_⟩
  · show i.steps ++ (bot.steps ++ (Path.symm p).steps) = top.steps
    rw [h2, List.append_nil, h1, hp, List.append_nil]
  · show bot.steps ++ (Path.symm p).steps ++ p.steps = bot.steps
    rw [h2, hp, List.append_nil, List.append_nil]

/-- A path that lifts against itself has an empty trace. -/
theorem steps_nil_of_lifts_self {A : Type u} {a b : A} {f : Path a b} (h : Lifts f f) :
    f.steps = [] := by
  obtain ⟨l, hl, _⟩ := h (Path.refl a) (Path.refl b)
    (by rw [Path.trans_refl_right, Path.trans_refl_left])
  exact (List.append_eq_nil_iff.1 (_root_.congrArg Path.steps hl)).1

/-- A weak factorization system: every path factors into one of the left class and one of the
right class, and each class consists of the paths that lift against the other one. -/
structure WeakFactorizationSystemPaths (A : Type u) where
  leftClass : {a b : A} → Path a b → Prop
  rightClass : {a b : A} → Path a b → Prop
  factor : ∀ {a b : A} (f : Path a b),
    FactorizationWitness A leftClass rightClass f
  left_iff : ∀ {a b : A} (i : Path a b),
    leftClass i ↔ ∀ {c d : A} (p : Path c d), rightClass p → Lifts i p
  right_iff : ∀ {c d : A} (p : Path c d),
    rightClass p ↔ ∀ {a b : A} (i : Path a b), leftClass i → Lifts i p

namespace WeakFactorizationSystemPaths

variable {A : Type u} (W : WeakFactorizationSystemPaths A)

/-- The left class is closed under composition. -/
theorem left_closed_trans {a b c : A} (f : Path a b) (g : Path b c) (hf : W.leftClass f)
    (hg : W.leftClass g) : W.leftClass (Path.trans f g) := by
  refine (W.left_iff _).2 fun p hp top bot h => ?_
  rw [Path.trans_assoc] at h
  obtain ⟨l, h1, h2⟩ := (W.left_iff f).1 hf p hp top (Path.trans g bot) h
  obtain ⟨m, h3, h4⟩ := (W.left_iff g).1 hg p hp l bot h2.symm
  exact ⟨m, by rw [Path.trans_assoc, h3, h1], h4⟩

/-- The right class is closed under composition. -/
theorem right_closed_trans {a b c : A} (f : Path a b) (g : Path b c) (hf : W.rightClass f)
    (hg : W.rightClass g) : W.rightClass (Path.trans f g) := by
  refine (W.right_iff _).2 fun i hi top bot h => ?_
  rw [← Path.trans_assoc] at h
  obtain ⟨l, h1, h2⟩ := (W.right_iff g).1 hg i hi (Path.trans top f) bot h
  obtain ⟨m, h3, h4⟩ := (W.right_iff f).1 hf i hi top l h1
  exact ⟨m, h3, by rw [← Path.trans_assoc, h4, h2]⟩

/-- The paths with an empty trace are in the left class. -/
theorem left_of_nil {a b : A} {f : Path a b} (hf : f.steps = []) : W.leftClass f :=
  (W.left_iff f).2 fun p _ => lifts_of_left_nil hf p

/-- The paths with an empty trace are in the right class. -/
theorem right_of_nil {a b : A} {f : Path a b} (hf : f.steps = []) : W.rightClass f :=
  (W.right_iff f).2 fun i _ => lifts_of_right_nil i hf

/-- A path is in both classes exactly if its trace is empty. -/
theorem left_and_right_iff {a b : A} (f : Path a b) :
    W.leftClass f ∧ W.rightClass f ↔ f.steps = [] :=
  ⟨fun h => steps_nil_of_lifts_self ((W.left_iff f).1 h.1 f h.2),
    fun h => ⟨W.left_of_nil h, W.right_of_nil h⟩⟩

/-- Composite associated to the chosen factorization of `f`. -/
noncomputable def factorComposite {a b : A} (f : Path a b) : Path a b :=
  (W.factor f).composite

/-- One step removes a reflexive path after the factored path. -/
noncomputable def factor_right_unit_step {a b : A} (f : Path a b) :
    Path.Step (Path.trans (W.factorComposite f) (Path.refl b)) (W.factorComposite f) :=
  (W.factor f).rightUnitStep

/-- One step removes a reflexive path before the factored path. -/
noncomputable def factor_left_unit_step {a b : A} (f : Path a b) :
    Path.Step (Path.trans (Path.refl a) (W.factorComposite f)) (W.factorComposite f) :=
  (W.factor f).leftUnitStep

/-- The path `factorComposite`, composed with the reflexive path, reduces to itself. -/
noncomputable def factor_right_unit_rweq {a b : A} (f : Path a b) :
    RwEq (Path.trans (W.factorComposite f) (Path.refl b)) (W.factorComposite f) :=
  rweq_of_step (W.factor_right_unit_step f)

/-- The reflexive path, composed with `factorComposite`, reduces to `factorComposite`. -/
noncomputable def factor_left_unit_rweq {a b : A} (f : Path a b) :
    RwEq (Path.trans (Path.refl a) (W.factorComposite f)) (W.factorComposite f) :=
  rweq_of_step (W.factor_left_unit_step f)

end WeakFactorizationSystemPaths

/-- On a type with an element `a`, in no weak factorization system all paths are in both classes,
because a path from `a` to `a` can have a trace with one step. -/
theorem not_all_all {A : Type u} (a : A) : ¬ ∃ W : WeakFactorizationSystemPaths A,
    (∀ {b c : A} (f : Path b c), W.leftClass f) ∧ ∀ {b c : A} (f : Path b c), W.rightClass f := by
  rintro ⟨W, h1, h2⟩
  exact List.cons_ne_nil _ _
    ((W.left_and_right_iff (Path.stepChain (rfl : a = a))).1 ⟨h1 _, h2 _⟩)

/-- The trivial weak factorization system: every path is in the left class, and the right class
consists of the isomorphisms, which are the paths with an empty trace. -/
noncomputable def trivialWeakFactorizationSystem (A : Type u) : WeakFactorizationSystemPaths A where
  leftClass := fun _ => True
  rightClass := fun p => p.steps = []
  factor := fun {_ b} f =>
    { mid := b
      left := f
      right := Path.refl b
      left_mem := trivial
      right_mem := rfl
      composePath := Path.stepChain (Path.trans_refl_right f)
      rightUnitStep := Path.Step.trans_refl_right _
      leftUnitStep := Path.Step.trans_refl_left _ }
  left_iff := fun i => ⟨fun _ _ _ _ hp => lifts_of_right_nil i hp, fun _ => trivial⟩
  right_iff := fun p =>
    ⟨fun hp _ _ i _ => lifts_of_right_nil i hp, fun h => steps_nil_of_lifts_self (h p trivial)⟩

/-- The other trivial system: the left class consists of the isomorphisms, which are the paths
with an empty trace, and every path is in the right class. -/
noncomputable def traceFactorizationSystem (A : Type u) : WeakFactorizationSystemPaths A where
  leftClass := fun p => p.steps = []
  rightClass := fun _ => True
  factor := fun {a _} f =>
    { mid := a
      left := Path.refl a
      right := f
      left_mem := rfl
      right_mem := trivial
      composePath := Path.stepChain (Path.trans_refl_left f)
      rightUnitStep := Path.Step.trans_refl_right _
      leftUnitStep := Path.Step.trans_refl_left _ }
  left_iff := fun i =>
    ⟨fun hi _ _ p _ => lifts_of_left_nil hi p, fun h => steps_nil_of_lifts_self (h i trivial)⟩
  right_iff := fun p => ⟨fun _ _ _ _ hi => lifts_of_left_nil hi p, fun _ => trivial⟩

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

/-- A model structure on the category of paths. The cofibrations and the trivial fibrations form
one weak factorization system, the trivial cofibrations and the fibrations the other one, and the
weak equivalences satisfy 2-out-of-3. In this formulation the closure of the weak equivalences
under retracts is a consequence: retracts are trivial in this category of traces, so every class of
paths is closed under them (`IsRetract.closed`). -/
structure ModelStructurePaths (A : Type u) where
  weakEquivalence : {a b : A} → Path a b → Prop
  cofibration : {a b : A} → Path a b → Prop
  fibration : {a b : A} → Path a b → Prop
  cofTrivFib : WeakFactorizationSystemPaths A
  trivCofFib : WeakFactorizationSystemPaths A
  cofibration_iff : ∀ {a b : A} (f : Path a b), cofTrivFib.leftClass f ↔ cofibration f
  trivialFibration_iff : ∀ {a b : A} (f : Path a b),
    cofTrivFib.rightClass f ↔ fibration f ∧ weakEquivalence f
  trivialCofibration_iff : ∀ {a b : A} (f : Path a b),
    trivCofFib.leftClass f ↔ cofibration f ∧ weakEquivalence f
  fibration_iff : ∀ {a b : A} (f : Path a b), trivCofFib.rightClass f ↔ fibration f
  weq_trans :
    ∀ {a b c : A} (f : Path a b) (g : Path b c),
      weakEquivalence f → weakEquivalence g → weakEquivalence (Path.trans f g)
  weq_cancel_left :
    ∀ {a b c : A} (f : Path a b) (g : Path b c),
      weakEquivalence f → weakEquivalence (Path.trans f g) → weakEquivalence g
  weq_cancel_right :
    ∀ {a b c : A} (f : Path a b) (g : Path b c),
      weakEquivalence g → weakEquivalence (Path.trans f g) → weakEquivalence f

namespace ModelStructurePaths

variable {A : Type u} (M : ModelStructurePaths A)

/-- The reflexive paths are weak equivalences, because they are trivial cofibrations. -/
theorem weq_refl (a : A) : M.weakEquivalence (Path.refl a) :=
  ((M.trivialCofibration_iff _).1 (M.trivCofFib.left_of_nil rfl)).2

/-- A path in all three classes has an empty trace. -/
theorem steps_nil_of_all {a b : A} {f : Path a b} (h1 : M.cofibration f) (h2 : M.fibration f)
    (h3 : M.weakEquivalence f) : f.steps = [] :=
  (M.cofTrivFib.left_and_right_iff f).1
    ⟨(M.cofibration_iff f).2 h1, (M.trivialFibration_iff f).2 ⟨h2, h3⟩⟩

/-- One step removes a reflexive path after the factorization into a cofibration and a trivial
fibration. -/
noncomputable def cof_factor_step {a b : A} (f : Path a b) :
    Path.Step
      (Path.trans (M.cofTrivFib.factorComposite f) (Path.refl b))
      (M.cofTrivFib.factorComposite f) :=
  M.cofTrivFib.factor_right_unit_step f

/-- One step removes a reflexive path before the factorization into a trivial cofibration and a
fibration. -/
noncomputable def fib_factor_step {a b : A} (f : Path a b) :
    Path.Step
      (Path.trans (Path.refl a) (M.trivCofFib.factorComposite f))
      (M.trivCofFib.factorComposite f) :=
  M.trivCofFib.factor_left_unit_step f

/-- The path `factorComposite`, composed with the reflexive path, reduces to itself. -/
noncomputable def cof_factor_rweq {a b : A} (f : Path a b) :
    RwEq
      (Path.trans (M.cofTrivFib.factorComposite f) (Path.refl b))
      (M.cofTrivFib.factorComposite f) :=
  rweq_of_step (M.cof_factor_step f)

/-- The reflexive path, composed with `factorComposite`, reduces to `factorComposite`. -/
noncomputable def fib_factor_rweq {a b : A} (f : Path a b) :
    RwEq
      (Path.trans (Path.refl a) (M.trivCofFib.factorComposite f))
      (M.trivCofFib.factorComposite f) :=
  rweq_of_step (M.fib_factor_step f)

end ModelStructurePaths

/-- On a type with an element, no model structure has all paths in all three classes. -/
theorem not_all_model {A : Type u} (a : A) : ¬ ∃ M : ModelStructurePaths A,
    (∀ {b c : A} (f : Path b c), M.cofibration f) ∧ (∀ {b c : A} (f : Path b c), M.fibration f) ∧
      ∀ {b c : A} (f : Path b c), M.weakEquivalence f := by
  rintro ⟨M, h1, h2, h3⟩
  exact List.cons_ne_nil _ _
    (M.steps_nil_of_all (h1 (Path.stepChain (rfl : a = a))) (h2 _) (h3 _))

/-- The trivial model structure: the weak equivalences are the isomorphisms, which are the paths
with an empty trace, and all paths are cofibrations and fibrations. Its two factorization systems
are the two trivial ones. -/
noncomputable def trivialModelStructurePaths (A : Type u) : ModelStructurePaths A where
  weakEquivalence := fun p => p.steps = []
  cofibration := fun _ => True
  fibration := fun _ => True
  cofTrivFib := trivialWeakFactorizationSystem A
  trivCofFib := traceFactorizationSystem A
  cofibration_iff := fun _ => Iff.rfl
  trivialFibration_iff := fun _ => ⟨fun h => ⟨trivial, h⟩, And.right⟩
  trivialCofibration_iff := fun _ => ⟨fun h => ⟨trivial, h⟩, And.right⟩
  fibration_iff := fun _ => Iff.rfl
  weq_trans := fun _ _ hf hg => List.append_eq_nil_iff.2 ⟨hf, hg⟩
  weq_cancel_left := fun _ _ _ h => (List.append_eq_nil_iff.1 h).2
  weq_cancel_right := fun _ _ _ h => (List.append_eq_nil_iff.1 h).1

end Factorization
end ComputationalPaths
