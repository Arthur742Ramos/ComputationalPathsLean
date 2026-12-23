/-
# Postnikov Tower via Computational Paths

This module develops the Postnikov tower for computational paths:

1. **n-truncation via quotient** – `τ n A a` identifies loops by `RwEq`-level
   truncation; at level 0 everything collapses, at level ≥ 1 we quotient by
   `RwEqProp`.
2. **Postnikov tower** – a sequence of stages `τ n A a` connected by bonding
   maps `τ (n+1) A a → τ n A a`.
3. **τ₁ recovers π₁** – `τ 1 A a ≃ π₁(A,a)` by `SimpleEquiv`, since both
   are `LoopQuot A a`.
4. **Functions on the stages** – `RwEq`-invariant loop data descends to maps on
   truncation stages (`StageFunction`).  These are not the
   classical k-invariants, which are cohomology classes of a stage with
   coefficients in the next homotopy group and determine the next stage; for
   those, on topological spaces, see
   `Topology.EilenbergMacLanePostnikov.KInvariantData`.

5. **Presented towers** – the same construction for loop expressions modulo any
   relation.

`RwEq` relates all parallel paths, so in 1–4 every stage has one element
(`tau_eq`) and every bonding map is a bijection.  A tower with content comes from
a presentation: for the circle's loop expressions stage 1 is ℤ, stage 0 is a
point, and the bonding map between them is not injective
(`circlePresented_proj_not_injective`).

All proofs use `Path`/`Step`/`RwEq` and are complete.
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Homotopy.FundamentalGroup
import ComputationalPaths.Path.Rewrite.Quot
import ComputationalPaths.Path.Rewrite.SimpleEquiv
import ComputationalPaths.Path.CompPath.CircleCompPath
import Batteries.Tactic.Alias

namespace ComputationalPaths.Path.Homotopy.PostnikovTower

open ComputationalPaths
open ComputationalPaths.Path

universe u

/-! ## Section 1 – n-truncation via quotient -/

/-- Based loops as computational paths. -/
abbrev Loop (A : Type u) (a : A) : Type u :=
  Path a a

/-- Quotient relation for the `n`-truncation of based loops.
    At level 0 everything is identified; at level ≥ 1 we use `RwEqProp`. -/
noncomputable def truncRel (A : Type u) (a : A) : Nat → Loop A a → Loop A a → Prop
  | 0, _, _ => True
  | _ + 1, p, q => RwEqProp p q

/-- `truncRel n` is an equivalence relation for every `n`. -/
noncomputable def truncSetoid (A : Type u) (a : A) (n : Nat) :
    Setoid (Loop A a) where
  r := truncRel A a n
  iseqv := by
    constructor
    · intro p
      cases n with
      | zero => trivial
      | succ n => exact ⟨rweq_trans (rweq_symm (rweq_cmpA_refl_right p)) (rweq_cmpA_refl_right p)⟩
    · intro p q hpq
      cases n with
      | zero => trivial
      | succ n =>
        obtain ⟨h⟩ := hpq
        exact ⟨rweq_symm h⟩
    · intro p q r hpq hqr
      cases n with
      | zero => trivial
      | succ n =>
        obtain ⟨h₁⟩ := hpq
        obtain ⟨h₂⟩ := hqr
        exact ⟨rweq_trans h₁ h₂⟩

/-- `τ n A a` – the `n`-truncation of loops at `a` via quotient. -/
abbrev τ (n : Nat) (A : Type u) (a : A) : Type u :=
  Quot (truncSetoid A a n).r

/-- Class of a loop in the `n`-truncation quotient. -/
noncomputable def truncClass (n : Nat) {A : Type u} {a : A} (p : Loop A a) : τ n A a :=
  Quot.mk _ p

/-- At positive levels, `RwEq`-related loops have equal classes. -/
theorem truncClass_sound {A : Type u} {a : A} {n : Nat} {p q : Loop A a}
    (h : RwEq p q) :
    truncClass (n + 1) p = truncClass (n + 1) q :=
  Quot.sound (⟨h⟩ : RwEqProp p q)

/-- In every positive stage, `p · refl` and `p` define the same class
    (witnessed by `Step.trans_refl_right`). -/
theorem truncClass_right_unit {A : Type u} {a : A}
    (n : Nat) (p : Loop A a) :
    truncClass (n + 1) (Path.trans p (Path.refl a)) = truncClass (n + 1) p :=
  truncClass_sound (rweq_of_step (Step.trans_refl_right p))

/-- Path witness for the right-unit law in positive truncation stages. -/
noncomputable def truncClass_right_unit_path {A : Type u} {a : A}
    (n : Nat) (p : Loop A a) :
    Path (truncClass (n + 1) (Path.trans p (Path.refl a))) (truncClass (n + 1) p) :=
  Path.stepChain (truncClass_right_unit n p)

/-- Symmetrically, `refl · p = p` in every positive stage. -/
theorem truncClass_left_unit {A : Type u} {a : A}
    (n : Nat) (p : Loop A a) :
    truncClass (n + 1) (Path.trans (Path.refl a) p) = truncClass (n + 1) p :=
  truncClass_sound (rweq_of_step (Step.trans_refl_left p))

/-- Path witness for the left-unit law in positive truncation stages. -/
noncomputable def truncClass_left_unit_path {A : Type u} {a : A}
    (n : Nat) (p : Loop A a) :
    Path (truncClass (n + 1) (Path.trans (Path.refl a) p)) (truncClass (n + 1) p) :=
  Path.stepChain (truncClass_left_unit n p)

/-! ## Section 2 – Postnikov tower -/

/-- Bonding map `τ (n+1) A a → τ n A a` for the Postnikov tower.
    At every level the canonical quotient map coarsens the relation. -/
noncomputable def postnikovProjection (A : Type u) (a : A) :
    (n : Nat) → τ (n + 1) A a → τ n A a
  | 0 =>
      Quot.lift (fun p => truncClass 0 p) (by
        intro _ _ _
        exact Quot.sound trivial)
  | n + 1 =>
      Quot.lift (fun p => truncClass (n + 1) p) (by
        intro _ _ hpq
        exact Quot.sound hpq)

/-- The Postnikov tower bundled as stages with bonding maps. -/
structure PostnikovTower (A : Type u) (a : A) where
  /-- Stage `n` of the tower. -/
  stage : Nat → Type u
  /-- Projection from stage `n + 1` to stage `n`. -/
  proj : (n : Nat) → stage (n + 1) → stage n

/-- Canonical Postnikov tower from quotient truncations. -/
noncomputable def postnikovTower (A : Type u) (a : A) : PostnikovTower A a where
  stage := fun n => τ n A a
  proj := postnikovProjection A a

/-- Projections transport the right-unit rewrite. -/
theorem projection_right_unit {A : Type u} {a : A}
    (n : Nat) (p : Loop A a) :
    postnikovProjection A a (n + 1)
        (truncClass (n + 2) (Path.trans p (Path.refl a))) =
      postnikovProjection A a (n + 1)
        (truncClass (n + 2) p) := by
  simp only [postnikovProjection]
  exact truncClass_right_unit (n + 1) p

/-- Path witness for projection compatibility with right-unit rewrites. -/
noncomputable def projection_right_unit_path {A : Type u} {a : A}
    (n : Nat) (p : Loop A a) :
    Path
      (postnikovProjection A a (n + 1) (truncClass (n + 2) (Path.trans p (Path.refl a))))
      (postnikovProjection A a (n + 1) (truncClass (n + 2) p)) :=
  Path.stepChain (projection_right_unit n p)

/-! ## Section 3 – τ₁(A) recovers π₁ -/

/-- First truncation stage. -/
abbrev τ₁ (A : Type u) (a : A) : Type u := τ 1 A a

/-- Map from `τ₁(A,a)` to the fundamental group `π₁(A,a)`.
    Both are `Quot (RwEqProp · ·)`, so the map lifts the identity on loops. -/
noncomputable def tau1ToPiOne (A : Type u) (a : A) :
    τ₁ A a → PiOne A a :=
  Quot.lift (fun p => (Quot.mk _ p : PiOne A a)) (by
    intro _ _ hpq
    exact Quot.sound hpq)

/-- Map from `π₁(A,a)` to `τ₁(A,a)`. -/
noncomputable def piOneToTau1 (A : Type u) (a : A) :
    PiOne A a → τ₁ A a :=
  Quot.lift (fun p => (Quot.mk _ p : τ₁ A a)) (by
    intro _ _ hpq
    exact Quot.sound hpq)

/-- Left inverse witness. -/
theorem tau1_pi1_left_inv {A : Type u} (a : A) (x : τ₁ A a) :
    piOneToTau1 A a (tau1ToPiOne A a x) = x := by
  exact Quot.inductionOn x (fun _ => rfl)

/-- Path witness for the left round-trip `τ₁(A,a) → π₁(A,a) → τ₁(A,a)`. -/
noncomputable def tau1_pi1_left_inv_path {A : Type u} (a : A) (x : τ₁ A a) :
    Path (piOneToTau1 A a (tau1ToPiOne A a x)) x :=
  Path.stepChain (tau1_pi1_left_inv a x)

/-- Right inverse witness. -/
theorem tau1_pi1_right_inv {A : Type u} (a : A) (x : PiOne A a) :
    tau1ToPiOne A a (piOneToTau1 A a x) = x := by
  exact Quot.inductionOn x (fun _ => rfl)

/-- Path witness for the right round-trip `π₁(A,a) → τ₁(A,a) → π₁(A,a)`. -/
noncomputable def tau1_pi1_right_inv_path {A : Type u} (a : A) (x : PiOne A a) :
    Path (tau1ToPiOne A a (piOneToTau1 A a x)) x :=
  Path.stepChain (tau1_pi1_right_inv a x)

/-- `τ₁(A,a) ≃ π₁(A,a)` as a `SimpleEquiv`. -/
noncomputable def tau1RecoversPiOne (A : Type u) (a : A) :
    SimpleEquiv (τ₁ A a) (PiOne A a) where
  toFun := tau1ToPiOne A a
  invFun := piOneToTau1 A a
  left_inv := fun x => tau1_pi1_left_inv a x
  right_inv := fun x => tau1_pi1_right_inv a x

/-- Stage 1 of the canonical Postnikov tower is `π₁`. -/
noncomputable def postnikovStageOneEquivPiOne (A : Type u) (a : A) :
    SimpleEquiv ((postnikovTower A a).stage 1) (PiOne A a) :=
  tau1RecoversPiOne A a

/-- Path witness for the backward-forward round-trip of stage 1 vs. `π₁`. -/
noncomputable def postnikovStageOneEquivPiOne_left_inv_path {A : Type u}
    (a : A) (x : (postnikovTower A a).stage 1) :
    Path
      ((postnikovStageOneEquivPiOne A a).invFun ((postnikovStageOneEquivPiOne A a).toFun x))
      x :=
  tau1_pi1_left_inv_path a x

/-- Path witness for the forward-backward round-trip of stage 1 vs. `π₁`. -/
noncomputable def postnikovStageOneEquivPiOne_right_inv_path {A : Type u}
    (a : A) (x : PiOne A a) :
    Path
      ((postnikovStageOneEquivPiOne A a).toFun ((postnikovStageOneEquivPiOne A a).invFun x))
      x :=
  tau1_pi1_right_inv_path a x

/-! ## Section 4 – functions on the stages

The structures below contain a function on a stage.  They are not k-invariants: they
contain no cohomology class and don't determine the next stage. -/

/-- An `RwEq`-invariant function on loops.  This is what is needed to define a function on the
stage `n+1`. -/
structure StageFunctionData (A : Type u) (a : A) (n : Nat) where
  /-- Coefficient type. -/
  coeff : Type u
  /-- The raw map on loops. -/
  onLoop : Loop A a → coeff
  /-- `onLoop` respects rewrite equality. -/
  respects_rweq : ∀ {p q : Loop A a}, RwEq p q → onLoop p = onLoop q

/-- A function on stage `n+1`, together with its compatibility with the right unit expressed as a
    `Path`.  Every function has this compatibility, because `[p · refl] = [p]` in the stage, and
    every such function is constant (`StageFunction.constant`). -/
structure StageFunction (A : Type u) (a : A) (n : Nat) where
  /-- Coefficient type. -/
  coeff : Type u
  /-- The descended map on the quotient stage. -/
  classMap : τ (n + 1) A a → coeff
  /-- Right-unit coherence: `classMap [p · refl] = classMap [p]`. -/
  rightUnitCompat :
    ∀ p : Loop A a,
      Path
        (classMap (truncClass (n + 1) (Path.trans p (Path.refl a))))
        (classMap (truncClass (n + 1) p))

/-- Any `RwEq`-invariant function on loops descends to a function on `τ_{n+1}`. -/
noncomputable def StageFunctionData.toStageFunction {A : Type u} {a : A} {n : Nat}
    (K : StageFunctionData A a n) : StageFunction A a n where
  coeff := K.coeff
  classMap := Quot.lift K.onLoop (by
    intro p q hpq
    exact K.respects_rweq (Classical.choice hpq))
  rightUnitCompat := by
    intro p
    exact Path.stepChain (K.respects_rweq (rweq_of_step (Step.trans_refl_right p)))

/-- The quotient map from loops to stage `n+1`, as data for a function on that stage. -/
noncomputable def canonicalStageFunctionData (A : Type u) (a : A) (n : Nat) :
    StageFunctionData A a n where
  coeff := τ (n + 1) A a
  onLoop := fun p => truncClass (n + 1) p
  respects_rweq := by
    intro p q hpq
    exact Quot.sound (⟨hpq⟩ : RwEqProp p q)

/-- The identity function of stage `n+1`. -/
noncomputable def canonicalStageFunction (A : Type u) (a : A) (n : Nat) :
    StageFunction A a n :=
  (canonicalStageFunctionData A a n).toStageFunction

/-- The bonding map from stage `n+2` to stage `n+1` as a function on stage `n+2`. -/
noncomputable def bondingStageFunction (A : Type u) (a : A) (n : Nat) :
    StageFunction A a (n + 1) where
  coeff := τ (n + 1) A a
  classMap := postnikovProjection A a (n + 1)
  rightUnitCompat := by
    intro p
    exact Path.stepChain (projection_right_unit (n + 1) p)

/-! ## Section 5 – towers from a presentation -/

/-- Every stage of the tower of a genuine loop space has at most one element. -/
theorem tau_eq {A : Type u} {a : A} (n : Nat) (x y : τ n A a) : x = y := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      cases n with
      | zero => exact Quot.sound trivial
      | succ n => exact Quot.sound (⟨QuotientPathInduction.rweqAny p q⟩ : RwEqProp p q)

/-- The function in a `StageFunction` is constant, because the stage has one element. -/
theorem StageFunction.constant {A : Type u} {a : A} {n : Nat} (K : StageFunction A a n)
    (x y : τ (n + 1) A a) : K.classMap x = K.classMap y :=
  _root_.congrArg K.classMap (tau_eq (n + 1) x y)

section Presented

variable {L : Type u} (R : L → L → Prop)

/-- The truncation relations of a presentation: everything is identified at level
0, and only related expressions are at higher levels. -/
def presentedRel : Nat → L → L → Prop
  | 0, _, _ => True
  | _ + 1, p, q => R p q

/-- Stage `n` of the tower of a presentation. -/
def PresentedStage (n : Nat) : Type u :=
  Quot (presentedRel R n)

/-- The bonding maps of the tower of a presentation. -/
def presentedProj : (n : Nat) → PresentedStage R (n + 1) → PresentedStage R n
  | 0 => Quot.lift (fun p => Quot.mk _ p) (fun _ _ _ => Quot.sound trivial)
  | _ + 1 => Quot.lift (fun p => Quot.mk _ p) (fun _ _ h => Quot.sound h)

/-- Above level 1 the bonding maps are injective: loops only have a fundamental
group. -/
theorem presentedProj_succ_injective (n : Nat) (x y : PresentedStage R (n + 2))
    (h : presentedProj R (n + 1) x = presentedProj R (n + 1) y) : x = y := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q => exact h

/-- The bottom bonding map is injective exactly when stage 1 has at most one
element. -/
theorem presentedProj_zero_injective_iff :
    (∀ x y, presentedProj R 0 x = presentedProj R 0 y → x = y) ↔
      ∀ x y : PresentedStage R 1, x = y := by
  constructor
  · intro h x y
    refine h x y ?_
    induction x using Quot.ind with
    | _ p =>
      induction y using Quot.ind with
      | _ q => exact Quot.sound trivial
  · intro h x y _
    exact h x y

end Presented

/-- Stage 1 of the tower of the circle's loop expressions is ℤ. -/
noncomputable def circlePresentedStageOne :
    SimpleEquiv (PresentedStage CompPath.circleCompPathRel.{u} 1) Int :=
  CompPath.circleCompPathPiOneEquivInt

/-- The class of the integer 1 in stage 1 is sent back to 1. -/
noncomputable def circlePresentedStageOne_one :
    Path (circlePresentedStageOne.{u}.toFun (circlePresentedStageOne.{u}.invFun 1)) 1 :=
  Path.stepChain (circlePresentedStageOne.{u}.right_inv 1)

/-- For the circle the bottom bonding map is not injective. -/
theorem circlePresented_proj_not_injective :
    ¬ ∀ x y, presentedProj CompPath.circleCompPathRel.{u} 0 x =
        presentedProj CompPath.circleCompPathRel.{u} 0 y → x = y := by
  rw [presentedProj_zero_injective_iff]
  intro h
  have h01 : (0 : Int) = 1 :=
    (circlePresentedStageOne.{u}.right_inv 0).symm.trans
      ((_root_.congrArg circlePresentedStageOne.{u}.toFun (h _ _)).trans
        (circlePresentedStageOne.{u}.right_inv 1))
  exact absurd h01 (by decide)

/-! ## Former names

None of these is a k-invariant.  For k-invariants of topological spaces see
`Topology.EilenbergMacLanePostnikov.KInvariantData`. -/

@[deprecated StageFunctionData (since := "2026-12-23"), reducible]
alias KInvariantData := StageFunctionData
@[deprecated StageFunctionData.toStageFunction (since := "2026-12-23"), reducible]
alias KInvariantData.toKInvariant := StageFunctionData.toStageFunction
@[deprecated StageFunction (since := "2026-12-23"), reducible]
alias KInvariant := StageFunction
@[deprecated StageFunction.constant (since := "2026-12-23")]
alias KInvariant.constant := StageFunction.constant
@[deprecated canonicalStageFunctionData (since := "2026-12-23"), reducible]
alias canonicalKInvariantData := canonicalStageFunctionData
@[deprecated canonicalStageFunction (since := "2026-12-23"), reducible]
alias canonicalKInvariant := canonicalStageFunction
@[deprecated bondingStageFunction (since := "2026-12-23"), reducible]
alias bondingKInvariant := bondingStageFunction

end ComputationalPaths.Path.Homotopy.PostnikovTower
