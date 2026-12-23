import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Categorification.CategorifiedQuantumGroupPaths

/-!
# Categorification paths: 2-representations

This module records a lightweight 2-representation interface with explicit
computational paths for horizontal composition, whiskering, and mate
coherences. It also adds bridge data from a `CommutingValuesPathData` to
2-representations, with `Path.Step` normalization witnesses.

The laws of the interface are about paths with their traces. Every function gives a
2-representation in this sense (`ofFunction`), and an action that records one more
step for each path gives none (`extra_step_not_functorial`). The cell `whisker2Cell`
leaves no choice for `id2Cell` (`id2Cell_eq_refl`). These results say nothing about
quantum groups.

The example from quantum groups is the action of `E` and `F` on the weight spaces of
the simple representation of dimension `n + 1` of quantum `sl₂`, in numbers.
Its coefficients are the quantum integers `1 + q + ... + qᵐ⁻¹`, the numbers of points
of projective spaces over a field with `q` elements. The relations
`E F = F E + qᵏ [n - 2k]` and `F E = E F + qⁿ⁻ᵏ [2k - n]` (`quantumRelation`,
`quantumRelation_upper`) are the equations of dimensions behind the isomorphisms of
functors in a categorical action. The functors themselves are not constructed. The
relation fails for the action without the coefficients
(`unweighted_not_quantum`).

`CommutingValuesTwoRepBridge` links a 2-representation with the older record
`CommutingValuesPathData`: the action on objects commutes with `e1`, `f1` and `tensor`,
and these comparisons carry the image of each crossing to the crossing of the images, as
paths with their traces. An action that erases all traces has no bridge to data with a
crossing whose trace isn't empty (`no_bridge_of_erased_crossing`). In the example with the
maximum of two numbers as `tensor`, exactly the monotone functions have a bridge
(`maxBridge_iff`).
-/

namespace ComputationalPaths
namespace Categorification
namespace TwoRepresentationPaths

open Path
open CategorifiedQuantumGroupPaths

universe u

/-- Domain-specific rewrite tags for 2-representation coherence moves. -/
inductive TwoRepStep : Type
  | identity
  | horizontal
  | vertical
  | mate
  | interchange

/-- Minimal computational-path interface for strict 2-representations. -/
structure TwoRepresentationPathData (Obj : Type u) where
  actObj : Obj → Obj
  actMor : {X Y : Obj} → Path X Y → Path (actObj X) (actObj Y)
  id2Cell :
    (X : Obj) →
      Path (actObj X) (actObj X)
  comp2Cell :
    {X Y Z : Obj} → (p : Path X Y) → (q : Path Y Z) →
      Path (Path.trans (actMor p) (actMor q))
        (actMor (Path.trans p q))
  whisker2Cell :
    {X Y : Obj} → (p : Path X Y) →
      Path (Path.trans (id2Cell X) (actMor p))
        (actMor p)
  mate2Cell :
    {X Y : Obj} → (p : Path X Y) →
      Path (Path.symm (actMor (Path.symm p)))
        (actMor p)

namespace TwoRepresentationPathData

variable {Obj : Type u}
variable (T : TwoRepresentationPathData Obj)

/-- Step witness: left-unit normalization for horizontal composition cells. -/
noncomputable def comp_step {X Y Z : Obj} (p : Path X Y) (q : Path Y Z) :
    Path.Step
      (Path.trans
        (Path.refl (Path.trans (T.actMor p) (T.actMor q)))
        (T.comp2Cell p q))
      (T.comp2Cell p q) :=
  Path.Step.trans_refl_left (T.comp2Cell p q)

noncomputable def comp_rweq {X Y Z : Obj} (p : Path X Y) (q : Path Y Z) :
    RwEq
      (Path.trans
        (Path.refl (Path.trans (T.actMor p) (T.actMor q)))
        (T.comp2Cell p q))
      (T.comp2Cell p q) :=
  rweq_of_step (T.comp_step p q)

/-- Step witness: right-unit normalization for whiskering cells. -/
noncomputable def whisker_step {X Y : Obj} (p : Path X Y) :
    Path.Step
      (Path.trans
        (T.whisker2Cell p)
        (Path.refl (T.actMor p)))
      (T.whisker2Cell p) :=
  Path.Step.trans_refl_right (T.whisker2Cell p)

noncomputable def whisker_rweq {X Y : Obj} (p : Path X Y) :
    RwEq
      (Path.trans
        (T.whisker2Cell p)
        (Path.refl (T.actMor p)))
      (T.whisker2Cell p) :=
  rweq_of_step (T.whisker_step p)

/-- Step witness: right-unit normalization for mate cells. -/
noncomputable def mate_step {X Y : Obj} (p : Path X Y) :
    Path.Step
      (Path.trans
        (T.mate2Cell p)
        (Path.refl (T.actMor p)))
      (T.mate2Cell p) :=
  Path.Step.trans_refl_right (T.mate2Cell p)

noncomputable def mate_rweq {X Y : Obj} (p : Path X Y) :
    RwEq
      (Path.trans
        (T.mate2Cell p)
        (Path.refl (T.actMor p)))
      (T.mate2Cell p) :=
  rweq_of_step (T.mate_step p)

/-- Two-step mate composite used in 2-representation coherence checks. -/
noncomputable def doubleMatePath {X Y : Obj} (p : Path X Y) :
    Path (Path.symm (Path.symm (T.actMor p)))
      (T.actMor p) :=
  Path.stepChain (Path.symm_symm (T.actMor p))

noncomputable def doubleMate_cancel_rweq {X Y : Obj} (p : Path X Y) :
    RwEq
      (Path.trans
        (Path.symm (T.doubleMatePath p))
        (T.doubleMatePath p))
      (Path.refl (T.actMor p)) :=
  rweq_cmpA_inv_left (T.doubleMatePath p)

/-- The identity cells have an empty trace: this follows from `whisker2Cell`. -/
theorem id2Cell_eq_refl (X : Obj) : T.id2Cell X = Path.refl (T.actObj X) := by
  have h := (T.whisker2Cell (Path.refl X)).toEq
  have h1 : (T.id2Cell X).steps ++ (T.actMor (Path.refl X)).steps =
      (T.actMor (Path.refl X)).steps := _root_.congrArg Path.steps h
  have h2 : (T.id2Cell X).steps = [] := by
    have h3 := _root_.congrArg List.length h1
    rw [List.length_append] at h3
    exact List.length_eq_zero_iff.1 (by omega)
  cases h4 : T.id2Cell X with
  | mk steps proof =>
      rw [h4] at h2
      cases h2
      rfl

/-- The action preserves reflexive paths: this follows from `comp2Cell`. -/
theorem actMor_refl (X : Obj) : T.actMor (Path.refl X) = Path.refl (T.actObj X) := by
  have h := (T.comp2Cell (Path.refl X) (Path.refl X)).toEq
  rw [Path.trans_refl_left] at h
  have h1 : (T.actMor (Path.refl X)).steps ++ (T.actMor (Path.refl X)).steps =
      (T.actMor (Path.refl X)).steps := _root_.congrArg Path.steps h
  have h2 : (T.actMor (Path.refl X)).steps = [] := by
    have h3 := _root_.congrArg List.length h1
    rw [List.length_append] at h3
    exact List.length_eq_zero_iff.1 (by omega)
  cases h4 : T.actMor (Path.refl X) with
  | mk steps proof =>
      rw [h4] at h2
      cases h2
      rfl

/-- A function acts on paths by `Path.congrArg`, and this is a 2-representation. -/
noncomputable def ofFunction (f : Obj → Obj) : TwoRepresentationPathData Obj where
  actObj := f
  actMor := fun p => Path.congrArg f p
  id2Cell := fun X => Path.refl (f X)
  comp2Cell := fun p q => Path.stepChain (Path.congrArg_trans f p q).symm
  whisker2Cell := fun p => Path.stepChain (Path.trans_refl_left (Path.congrArg f p))
  mate2Cell := fun p => Path.stepChain (by rw [Path.congrArg_symm, Path.symm_symm])

/-- The action that adds one step to the trace of every path isn't a 2-representation. -/
theorem extra_step_not_functorial (f : Obj → Obj) (X : Obj) :
    ¬ ∃ T : TwoRepresentationPathData Obj, ∃ h : T.actObj = f,
      ∀ (Y Z : Obj) (p : Path Y Z), (h ▸ T.actMor p : Path (f Y) (f Z)) =
        Path.trans (Path.congrArg f p) (Path.ofEq rfl) := by
  rintro ⟨T, rfl, h⟩
  have h1 := h X X (Path.refl X)
  have h2 : (T.actMor (Path.refl X)).steps.length = 1 := by
    rw [show T.actMor (Path.refl X) = _ from h1]
    simp [Path.trans, Path.congrArg, Path.ofEq, Path.refl]
  rw [T.actMor_refl] at h2
  exact absurd h2 (by simp [Path.refl])

end TwoRepresentationPathData

/-! ## The action of quantum `sl₂` on weight spaces -/

section QuantumAction

/-- The quantum integer `1 + q + ... + qᵐ⁻¹`. -/
def quantumInt (q : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => quantumInt q m + q ^ m

/-- The quantum integer of a sum. -/
theorem quantumInt_add (q a b : Nat) :
    quantumInt q (a + b) = quantumInt q a + q ^ a * quantumInt q b := by
  induction b with
  | zero => rfl
  | succ b ih =>
      show quantumInt q (a + b) + q ^ (a + b) = _ + q ^ a * (quantumInt q b + q ^ b)
      rw [ih, Nat.mul_add, Nat.pow_add, Nat.add_assoc]

/-- The generator `F` on the coordinates of a vector: `F x_k = [k + 1] x_{k+1}`. -/
def lower (q : Nat) (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => quantumInt q (k + 1) * v k

/-- The generator `E` on the coordinates of a vector: `E x_{k+1} = [n - k] x_k`. -/
def raise (q n : Nat) (v : Nat → Nat) (k : Nat) : Nat := quantumInt q (n - k) * v (k + 1)

/-- The identity of quantum integers behind the relation. -/
theorem quantumInt_exchange (q k m : Nat) :
    quantumInt q (k + m) * quantumInt q (k + 1) =
      quantumInt q k * quantumInt q (k + m + 1) + q ^ k * quantumInt q m := by
  have h1 : quantumInt q (k + m) = quantumInt q m + q ^ m * quantumInt q k := by
    rw [Nat.add_comm, quantumInt_add]
  have h2 : quantumInt q (k + m + 1) = quantumInt q (k + m) + q ^ k * q ^ m := by
    rw [← Nat.pow_add]
    rfl
  have h3 : quantumInt q (k + 1) = quantumInt q k + q ^ k := rfl
  rw [h2, h3, h1]
  grind

/-- The 2-representation, in the sense of the interface, on coordinate vectors given by `E`. -/
noncomputable def raiseRepresentation (q n : Nat) : TwoRepresentationPathData (Nat → Nat) :=
  TwoRepresentationPathData.ofFunction (raise q n)

/-- The one given by `F`. -/
noncomputable def lowerRepresentation (q : Nat) : TwoRepresentationPathData (Nat → Nat) :=
  TwoRepresentationPathData.ofFunction (lower q)

/-- The relation `E F = F E + qᵏ [n - 2k]` on the coordinate `k`, for `2k ≤ n`. -/
noncomputable def quantumRelation (q n : Nat) (v : Nat → Nat) (k : Nat) (h : 2 * k ≤ n) :
    Path ((raiseRepresentation q n).actObj ((lowerRepresentation q).actObj v) k)
      ((lowerRepresentation q).actObj ((raiseRepresentation q n).actObj v) k +
        q ^ k * quantumInt q (n - 2 * k) * v k) :=
  Path.stepChain (by
    show raise q n (lower q v) k = lower q (raise q n v) k + q ^ k * quantumInt q (n - 2 * k) * v k
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : 2 * k + m - k = k + m := by omega
    have h2 : 2 * k + m - 2 * k = m := by omega
    have h3 := quantumInt_exchange q k m
    show quantumInt q (2 * k + m - k) * (quantumInt q (k + 1) * v k) = _
    rw [h1, h2, ← Nat.mul_assoc, h3, Nat.add_mul]
    congr 1
    cases k with
    | zero => exact (_root_.congrArg (· * v 0) (Nat.zero_mul _)).trans (Nat.zero_mul _)
    | succ j =>
        have h4 : 2 * (j + 1) + m - j = j + 1 + m + 1 := by omega
        show _ = quantumInt q (j + 1) * (quantumInt q (2 * (j + 1) + m - j) * v (j + 1))
        rw [h4, Nat.mul_assoc])

/-- The relation `F E = E F + qⁿ⁻ᵏ [2k - n]` on the coordinate `k`, for `n ≤ 2k` and `k ≤ n`. -/
noncomputable def quantumRelation_upper (q n : Nat) (v : Nat → Nat) (k : Nat) (h : n ≤ 2 * k)
    (hk : k ≤ n) :
    Path ((lowerRepresentation q).actObj ((raiseRepresentation q n).actObj v) k)
      ((raiseRepresentation q n).actObj ((lowerRepresentation q).actObj v) k +
        q ^ (n - k) * quantumInt q (2 * k - n) * v k) :=
  Path.stepChain (by
    show lower q (raise q n v) k =
      raise q n (lower q v) k + q ^ (n - k) * quantumInt q (2 * k - n) * v k
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨m, rfl⟩ : ∃ m, k = j + m := ⟨k - j, by omega⟩
    have h1 : j + m + j - (j + m) = j := by omega
    have h2 : 2 * (j + m) - (j + m + j) = m := by omega
    have h3 := quantumInt_exchange q j m
    show _ = quantumInt q (j + m + j - (j + m)) * (quantumInt q (j + m + 1) * v (j + m)) + _
    rw [h1, h2, ← Nat.mul_assoc, ← Nat.add_mul, ← h3]
    cases h5 : j + m with
    | zero =>
        rw [show quantumInt q 0 = 0 from rfl, Nat.zero_mul, Nat.zero_mul]
        rfl
    | succ i =>
        have h4 : i + 1 + j - i = j + 1 := by omega
        show quantumInt q (i + 1) * (quantumInt q (i + 1 + j - i) * v (i + 1)) = _
        rw [h4, Nat.mul_assoc])

/-- The coordinate 1 for `n = 3` and `q = 2`: `E F` is multiplication by 9, `F E` is
multiplication by 7, and the difference is `2¹ [1] = 2`. -/
theorem quantumRelation_example :
    raise 2 3 (lower 2 (fun _ => 1)) 1 = 9 ∧ lower 2 (raise 2 3 (fun _ => 1)) 1 = 7 ∧
      2 ^ 1 * quantumInt 2 (3 - 2 * 1) = 2 := by
  decide

/-- The shifts of the coordinates without the quantum integers don't satisfy the relation. -/
theorem unweighted_not_quantum :
    let e : (Nat → Nat) → Nat → Nat := fun v k => v (k + 1)
    let f : (Nat → Nat) → Nat → Nat := fun v k => if k = 0 then 0 else v (k - 1)
    ¬ ∀ v : Nat → Nat, e (f v) 1 = f (e v) 1 + 2 ^ 1 * quantumInt 2 (3 - 2 * 1) * v 1 := by
  intro e f h
  exact absurd (h (fun _ => 1)) (by decide)

end QuantumAction

/-- Compatibility of the action `T` with the data `Q`: the action on objects commutes with `e1`,
`f1` and `tensor`, and it respects the crossing.

In `crossingCoherence` both sides go from `T (e1 X ⊗ f1 Y)` to `f1 (T Y) ⊗ e1 (T X)`. The left side
is the image of the crossing, followed by the comparisons. The right side is the comparisons,
followed by the crossing of the images. The same family `tensorPath` is used for both orders of the
factors. With a separate comparison for each order, traces could be chosen that always meet the
condition. -/
structure CommutingValuesTwoRepBridge (Obj : Type u)
    (Q : CommutingValuesPathData Obj)
    (T : TwoRepresentationPathData Obj) where
  eActionPath :
    ∀ X : Obj, Path (T.actObj (Q.e1 X)) (Q.e1 (T.actObj X))
  fActionPath :
    ∀ X : Obj, Path (T.actObj (Q.f1 X)) (Q.f1 (T.actObj X))
  tensorPath :
    ∀ X Y : Obj, Path (T.actObj (Q.tensor X Y)) (Q.tensor (T.actObj X) (T.actObj Y))
  crossingCoherence :
    ∀ X Y : Obj,
      Path
        (Path.trans (T.actMor (Q.crossingPath X Y))
          (Path.trans (tensorPath (Q.f1 Y) (Q.e1 X))
            (Path.map2 Q.tensor (fActionPath Y) (eActionPath X))))
        (Path.trans
          (Path.trans (tensorPath (Q.e1 X) (Q.f1 Y))
            (Path.map2 Q.tensor (eActionPath X) (fActionPath Y)))
          (Q.crossingPath (T.actObj X) (T.actObj Y)))

namespace CommutingValuesTwoRepBridge

variable {Obj : Type u}
variable {Q : CommutingValuesPathData Obj}
variable {T : TwoRepresentationPathData Obj}
variable (B : CommutingValuesTwoRepBridge Obj Q T)

/-- The action keeps products of the form `e1 X ⊗ f1 Y`. -/
noncomputable def tensorActionPath (X Y : Obj) :
    Path (T.actObj (Q.tensor (Q.e1 X) (Q.f1 Y)))
      (Q.tensor (Q.e1 (T.actObj X)) (Q.f1 (T.actObj Y))) :=
  Path.trans (B.tensorPath (Q.e1 X) (Q.f1 Y))
    (Path.map2 Q.tensor (B.eActionPath X) (B.fActionPath Y))

/-- The action keeps products of the form `f1 Y ⊗ e1 X`. -/
noncomputable def tensorActionPathSwapped (X Y : Obj) :
    Path (T.actObj (Q.tensor (Q.f1 Y) (Q.e1 X)))
      (Q.tensor (Q.f1 (T.actObj Y)) (Q.e1 (T.actObj X))) :=
  Path.trans (B.tensorPath (Q.f1 Y) (Q.e1 X))
    (Path.map2 Q.tensor (B.fActionPath Y) (B.eActionPath X))

/-- The path from `T (e1 X ⊗ f1 Y)` to `f1 (T Y) ⊗ e1 (T X)` through the crossing of the images. -/
noncomputable def crossingActionPath (X Y : Obj) :
    Path (T.actObj (Q.tensor (Q.e1 X) (Q.f1 Y)))
      (Q.tensor (Q.f1 (T.actObj Y)) (Q.e1 (T.actObj X))) :=
  Path.trans (B.tensorActionPath X Y) (Q.crossingPath (T.actObj X) (T.actObj Y))

/-- The path through the image of the crossing is `crossingActionPath`. -/
noncomputable def crossingImagePath (X Y : Obj) :
    Path (Path.trans (T.actMor (Q.crossingPath X Y)) (B.tensorActionPathSwapped X Y))
      (B.crossingActionPath X Y) :=
  B.crossingCoherence X Y

/-- Step witness: right-unit normalization for crossing-action transport. -/
noncomputable def crossingAction_step (X Y : Obj) :
    Path.Step
      (Path.trans
        (B.crossingActionPath X Y)
        (Path.refl (Q.tensor (Q.f1 (T.actObj Y)) (Q.e1 (T.actObj X)))))
      (B.crossingActionPath X Y) :=
  Path.Step.trans_refl_right (B.crossingActionPath X Y)

noncomputable def crossingAction_rweq (X Y : Obj) :
    RwEq
      (Path.trans
        (B.crossingActionPath X Y)
        (Path.refl (Q.tensor (Q.f1 (T.actObj Y)) (Q.e1 (T.actObj X)))))
      (B.crossingActionPath X Y) :=
  rweq_of_step (B.crossingAction_step X Y)

noncomputable def eAction_cancel_rweq (X : Obj) :
    RwEq
      (Path.trans (Path.symm (B.eActionPath X)) (B.eActionPath X))
      (Path.refl (Q.e1 (T.actObj X))) :=
  rweq_cmpA_inv_left (B.eActionPath X)

noncomputable def fAction_cancel_rweq (X : Obj) :
    RwEq
      (Path.trans (Path.symm (B.fActionPath X)) (B.fActionPath X))
      (Path.refl (Q.f1 (T.actObj X))) :=
  rweq_cmpA_inv_left (B.fActionPath X)

end CommutingValuesTwoRepBridge

/-- Trivial 2-representation used as a base computational-path model. -/
noncomputable def trivialTwoRepresentationPathData : TwoRepresentationPathData PUnit where
  actObj := fun _ => PUnit.unit
  actMor := fun {_ _} _ => Path.refl PUnit.unit
  id2Cell := fun _ => Path.refl PUnit.unit
  comp2Cell := fun _ _ => Path.refl (Path.refl PUnit.unit)
  whisker2Cell := fun _ => Path.refl (Path.refl PUnit.unit)
  mate2Cell := fun _ => Path.refl (Path.refl PUnit.unit)

/-- The bridge between `trivialCommutingValuesPathData` and the trivial 2-representation. -/
noncomputable def trivialCommutingValuesTwoRepBridge :
    CommutingValuesTwoRepBridge PUnit
      trivialCommutingValuesPathData
      trivialTwoRepresentationPathData where
  eActionPath := fun _ => Path.refl PUnit.unit
  fActionPath := fun _ => Path.refl PUnit.unit
  tensorPath := fun _ _ => Path.refl PUnit.unit
  crossingCoherence := fun _ _ => Path.refl _

/-- The action on `PUnit` that erases all traces has no bridge to data with a crossing whose trace
isn't empty: the two sides of `crossingCoherence` have traces of different lengths. -/
theorem no_bridge_of_erased_crossing (Q : CommutingValuesPathData PUnit)
    (hQ : (Q.crossingPath PUnit.unit PUnit.unit).steps ≠ []) :
    ¬ Nonempty (CommutingValuesTwoRepBridge PUnit Q trivialTwoRepresentationPathData) := by
  rintro ⟨B⟩
  have h := _root_.congrArg (fun p => p.steps.length)
    (B.crossingCoherence PUnit.unit PUnit.unit).toEq
  simp only [trivialTwoRepresentationPathData, Path.trans, Path.map2, Path.mapLeft, Path.mapRight,
    Path.congrArg, Path.refl, List.length_append, List.length_map, List.length_nil] at h
  have h' : (B.tensorPath PUnit.unit PUnit.unit).steps.length +
      ((B.fActionPath PUnit.unit).steps.length + (B.eActionPath PUnit.unit).steps.length) =
      (B.tensorPath PUnit.unit PUnit.unit).steps.length +
      ((B.eActionPath PUnit.unit).steps.length + (B.fActionPath PUnit.unit).steps.length) +
      (Q.crossingPath PUnit.unit PUnit.unit).steps.length := (Nat.zero_add _).symm.trans h
  exact hQ (List.length_eq_zero_iff.1 (by omega))

/-- Such data exist: the crossing on `PUnit` with one step. -/
theorem oneStepCrossing_no_bridge :
    ¬ Nonempty (CommutingValuesTwoRepBridge PUnit
      { trivialCommutingValuesPathData with crossingPath := fun _ _ => Path.stepChain rfl }
      trivialTwoRepresentationPathData) :=
  no_bridge_of_erased_crossing _ (by simp)

/-- The natural numbers with the maximum as `tensor` and the identity for the three maps. -/
noncomputable def maxCommutingValuesData : CommutingValuesPathData Nat where
  tensor := max
  shift := fun x => x
  e1 := fun x => x
  f1 := fun x => x
  crossingPath := fun x y => Path.stepChain (Nat.max_comm x y)
  selfLoopPath := fun _ => Path.refl _
  feCancelPath := fun x => Path.stepChain (Nat.max_self x)
  efIntroPath := fun x => Path.stepChain (Nat.max_self x).symm
  braidHexagonPath := fun x y z => Path.stepChain (Nat.max_assoc x y z)

/-- One-step paths along the two ways round a square have the same trace. -/
theorem stepChain_square {A : Type u} {a b c d : A} (h₁ : a = b) (h₂ : b = d) (h₃ : a = c)
    (h₄ : c = d) :
    Path.trans (Path.stepChain h₁) (Path.stepChain h₂) =
      Path.trans (Path.stepChain h₃) (Path.stepChain h₄) := by
  subst h₁ h₂ h₃
  rfl

/-- The action of a function `f` on the numbers has a bridge to `maxCommutingValuesData` exactly if `f` is
monotone. -/
theorem maxBridge_iff (f : Nat → Nat) :
    Nonempty (CommutingValuesTwoRepBridge Nat maxCommutingValuesData (TwoRepresentationPathData.ofFunction f)) ↔
      ∀ x y, x ≤ y → f x ≤ f y := by
  constructor
  · rintro ⟨B⟩ x y h
    have h1 : f (max x y) = max (f x) (f y) := (B.tensorPath x y).toEq
    rw [Nat.max_eq_right h] at h1
    omega
  · intro h
    have hf : ∀ x y, f (max x y) = max (f x) (f y) := by
      intro x y
      rcases Nat.le_total x y with h1 | h1
      · rw [Nat.max_eq_right h1, Nat.max_eq_right (h x y h1)]
      · rw [Nat.max_eq_left h1, Nat.max_eq_left (h y x h1)]
    exact ⟨{
      eActionPath := fun _ => Path.refl _
      fActionPath := fun _ => Path.refl _
      tensorPath := fun x y => Path.stepChain (hf x y)
      crossingCoherence := fun x y => Path.stepChain
        (stepChain_square (_root_.congrArg f (Nat.max_comm x y)) (hf y x) (hf x y)
          (Nat.max_comm (f x) (f y))) }⟩

/-! ## Former names -/

@[deprecated CommutingValuesTwoRepBridge (since := "2026-12-23"), reducible]
alias QuantumTwoRepBridge := CommutingValuesTwoRepBridge
@[deprecated CommutingValuesTwoRepBridge.tensorActionPath (since := "2026-12-23"), reducible]
alias QuantumTwoRepBridge.tensorActionPath := CommutingValuesTwoRepBridge.tensorActionPath
@[deprecated CommutingValuesTwoRepBridge.tensorActionPathSwapped (since := "2026-12-23"), reducible]
alias QuantumTwoRepBridge.tensorActionPathSwapped := CommutingValuesTwoRepBridge.tensorActionPathSwapped
@[deprecated CommutingValuesTwoRepBridge.crossingActionPath (since := "2026-12-23"), reducible]
alias QuantumTwoRepBridge.crossingActionPath := CommutingValuesTwoRepBridge.crossingActionPath
@[deprecated CommutingValuesTwoRepBridge.crossingImagePath (since := "2026-12-23"), reducible]
alias QuantumTwoRepBridge.crossingImagePath := CommutingValuesTwoRepBridge.crossingImagePath
@[deprecated CommutingValuesTwoRepBridge.crossingAction_step (since := "2026-12-23"), reducible]
alias QuantumTwoRepBridge.crossingAction_step := CommutingValuesTwoRepBridge.crossingAction_step
@[deprecated CommutingValuesTwoRepBridge.crossingAction_rweq (since := "2026-12-23"), reducible]
alias QuantumTwoRepBridge.crossingAction_rweq := CommutingValuesTwoRepBridge.crossingAction_rweq
@[deprecated CommutingValuesTwoRepBridge.eAction_cancel_rweq (since := "2026-12-23"), reducible]
alias QuantumTwoRepBridge.eAction_cancel_rweq := CommutingValuesTwoRepBridge.eAction_cancel_rweq
@[deprecated CommutingValuesTwoRepBridge.fAction_cancel_rweq (since := "2026-12-23"), reducible]
alias QuantumTwoRepBridge.fAction_cancel_rweq := CommutingValuesTwoRepBridge.fAction_cancel_rweq

@[deprecated trivialCommutingValuesTwoRepBridge (since := "2026-12-23"), reducible]
alias trivialQuantumTwoRepBridge := trivialCommutingValuesTwoRepBridge

@[deprecated maxCommutingValuesData (since := "2026-12-23"), reducible]
alias maxQuantumData := maxCommutingValuesData

end TwoRepresentationPaths
end Categorification
end ComputationalPaths
