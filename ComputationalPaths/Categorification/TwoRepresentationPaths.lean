import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Categorification.CategorifiedQuantumGroupPaths

/-!
# Categorification paths: 2-representations

This module records a lightweight 2-representation interface with explicit
computational paths for horizontal composition, whiskering, and mate
coherences. It also adds bridge data from categorified quantum groups to
2-representations, with `Path.Step` normalization witnesses.

The cells are equalities between paths with their traces, so they can fail. Every
function gives a 2-representation (`ofFunction`), and an action that records one
more step for each path gives none (`extra_step_not_functorial`). The cell
`whisker2Cell` leaves no choice for `id2Cell` (`id2Cell_eq_refl`).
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

/-- Compatibility data between categorified quantum groups and a 2-representation. -/
structure QuantumTwoRepBridge (Obj : Type u)
    (Q : CatQuantumGroupPathData Obj)
    (T : TwoRepresentationPathData Obj) where
  eActionPath :
    ∀ X : Obj, Path (T.actObj (Q.e1 X)) (Q.e1 (T.actObj X))
  fActionPath :
    ∀ X : Obj, Path (T.actObj (Q.f1 X)) (Q.f1 (T.actObj X))
  crossingActionPath :
    ∀ X Y : Obj,
      Path
        (Path.trans
          (T.actMor (Q.crossingPath X Y))
          (Path.refl (T.actObj (Q.tensor (Q.f1 Y) (Q.e1 X)))))
        (T.actMor (Q.crossingPath X Y))

namespace QuantumTwoRepBridge

variable {Obj : Type u}
variable {Q : CatQuantumGroupPathData Obj}
variable {T : TwoRepresentationPathData Obj}
variable (B : QuantumTwoRepBridge Obj Q T)

/-- Step witness: right-unit normalization for crossing-action transport. -/
noncomputable def crossingAction_step (X Y : Obj) :
    Path.Step
      (Path.trans
        (B.crossingActionPath X Y)
        (Path.refl (T.actMor (Q.crossingPath X Y))))
      (B.crossingActionPath X Y) :=
  Path.Step.trans_refl_right (B.crossingActionPath X Y)

noncomputable def crossingAction_rweq (X Y : Obj) :
    RwEq
      (Path.trans
        (B.crossingActionPath X Y)
        (Path.refl (T.actMor (Q.crossingPath X Y))))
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

end QuantumTwoRepBridge

/-- Trivial 2-representation used as a base computational-path model. -/
noncomputable def trivialTwoRepresentationPathData : TwoRepresentationPathData PUnit where
  actObj := fun _ => PUnit.unit
  actMor := fun {_ _} _ => Path.refl PUnit.unit
  id2Cell := fun _ => Path.refl PUnit.unit
  comp2Cell := fun _ _ => Path.refl (Path.refl PUnit.unit)
  whisker2Cell := fun _ => Path.refl (Path.refl PUnit.unit)
  mate2Cell := fun _ => Path.refl (Path.refl PUnit.unit)

/-- Trivial bridge between the trivial categorified quantum group and 2-representation. -/
noncomputable def trivialQuantumTwoRepBridge :
    QuantumTwoRepBridge PUnit
      trivialCatQuantumGroupPathData
      trivialTwoRepresentationPathData where
  eActionPath := fun _ => Path.refl PUnit.unit
  fActionPath := fun _ => Path.refl PUnit.unit
  crossingActionPath := fun _ _ => Path.refl (Path.refl PUnit.unit)

end TwoRepresentationPaths
end Categorification
end ComputationalPaths
