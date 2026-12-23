import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.RepStability.FIModulePaths

/-!
# Representation stability paths: stability patterns

This module records a formal pattern on a type: a map `shift`, an idempotent map
`detectStable` that commutes with it, and a number `period` such that `period` further
shifts change nothing. The laws are given by computational paths.

This isn't central stability of an FI-module, which says that `V (n + 1)` is determined by
`V n` and `V (n - 1)`; the field `centralStabilityPath` is only the commutation law. The
period may be 0, and then the law of periodicity is no condition. The pattern of an
FI-module is of this kind, and it can't be otherwise, since the shift raises the degree
(`period_eq_zero_of_shift_eq`). `bijective_shift` shows what a positive period means.
-/

namespace ComputationalPaths
namespace RepStability
namespace StabilityPatternPaths

open Path

universe u

/-- Domain-specific rewrite tags for stability-pattern coherence moves. -/
inductive StabilityPatternStep : Type
  | shift
  | detect
  | periodic
  | central

/-- Iterated application of an endomap. -/
noncomputable def stagedShift {Carrier : Type u} (f : Carrier → Carrier) : Nat → Carrier → Carrier
  | 0, x => x
  | n + 1, x => f (stagedShift f n x)

/-- A shift and an idempotent that commute, and a period of the shift. The period may be 0. -/
structure StabilityPatternPathData (Carrier : Type u) where
  shift : Carrier → Carrier
  detectStable : Carrier → Carrier
  period : Nat
  /-- The idempotent commutes with the shift. -/
  centralStabilityPath :
    ∀ x : Carrier, Path (detectStable (shift x)) (shift (detectStable x))
  detectIdempotentPath :
    ∀ x : Carrier, Path (detectStable (detectStable x)) (detectStable x)
  /-- `period` further shifts change nothing. For the period 0 this holds for every shift. -/
  periodicityPath :
    ∀ (n : Nat) (x : Carrier),
      Path (stagedShift shift (n + period) x) (stagedShift shift n x)

namespace StabilityPatternPathData

variable {Carrier : Type u}
variable (S : StabilityPatternPathData Carrier)

/-- Stage `n` of the shifted stability process. -/
noncomputable def stage (n : Nat) (x : Carrier) : Carrier :=
  stagedShift S.shift n x

@[simp] theorem stage_zero (x : Carrier) :
    S.stage 0 x = x := rfl

@[simp] theorem stage_succ (n : Nat) (x : Carrier) :
    S.stage (n + 1) x = S.shift (S.stage n x) := rfl

/-- The commutation of the idempotent and the shift at stage `n`. -/
noncomputable def centralAtStage (n : Nat) (x : Carrier) :
    Path (S.detectStable (S.shift (S.stage n x)))
      (S.shift (S.detectStable (S.stage n x))) :=
  S.centralStabilityPath (S.stage n x)

/-- Composite path: idempotence, followed by the commutation with the shift. -/
noncomputable def centralDetectPath (x : Carrier) :
    Path (S.detectStable (S.detectStable (S.shift x)))
      (S.shift (S.detectStable x)) :=
  Path.trans
    (S.detectIdempotentPath (S.shift x))
    (S.centralStabilityPath x)

noncomputable def centralDetect_rweq (x : Carrier) :
    RwEq
      (Path.trans
        (S.centralDetectPath x)
        (Path.refl (S.shift (S.detectStable x))))
      (S.centralDetectPath x) :=
  rweq_cmpA_refl_right (S.centralDetectPath x)

noncomputable def centralDetect_cancel_rweq (x : Carrier) :
    RwEq
      (Path.trans (Path.symm (S.centralDetectPath x)) (S.centralDetectPath x))
      (Path.refl (S.shift (S.detectStable x))) :=
  rweq_cmpA_inv_left (S.centralDetectPath x)

/-- Step witness: right-unit normalization for detector idempotence. -/
noncomputable def detectIdempotent_step (x : Carrier) :
    Path.Step
      (Path.trans (S.detectIdempotentPath x) (Path.refl (S.detectStable x)))
      (S.detectIdempotentPath x) :=
  Path.Step.trans_refl_right (S.detectIdempotentPath x)

noncomputable def detectIdempotent_rweq (x : Carrier) :
    RwEq
      (Path.trans (S.detectIdempotentPath x) (Path.refl (S.detectStable x)))
      (S.detectIdempotentPath x) :=
  rweq_of_step (S.detectIdempotent_step x)

/-- Step witness: left-unit normalization for periodicity coherence. -/
noncomputable def periodicity_step (n : Nat) (x : Carrier) :
    Path.Step
      (Path.trans (Path.refl (S.stage (n + S.period) x)) (S.periodicityPath n x))
      (S.periodicityPath n x) :=
  Path.Step.trans_refl_left (S.periodicityPath n x)

noncomputable def periodicity_rweq (n : Nat) (x : Carrier) :
    RwEq
      (Path.trans (Path.refl (S.stage (n + S.period) x)) (S.periodicityPath n x))
      (S.periodicityPath n x) :=
  rweq_of_step (S.periodicity_step n x)

/-- Two-period contraction obtained by composing periodicity twice. -/
noncomputable def periodicityDoublePath (n : Nat) (x : Carrier) :
    Path (S.stage ((n + S.period) + S.period) x) (S.stage n x) :=
  Path.trans (S.periodicityPath (n + S.period) x) (S.periodicityPath n x)

noncomputable def periodicityDouble_rweq (n : Nat) (x : Carrier) :
    RwEq
      (Path.trans
        (Path.refl (S.stage ((n + S.period) + S.period) x))
        (S.periodicityDoublePath n x))
      (S.periodicityDoublePath n x) :=
  rweq_cmpA_refl_left (S.periodicityDoublePath n x)

noncomputable def periodicityDouble_cancel_rweq (n : Nat) (x : Carrier) :
    RwEq
      (Path.trans
        (Path.symm (S.periodicityDoublePath n x))
        (S.periodicityDoublePath n x))
      (Path.refl (S.stage n x)) :=
  rweq_cmpA_inv_left (S.periodicityDoublePath n x)

noncomputable def periodicity_cancel_rweq (n : Nat) (x : Carrier) :
    RwEq
      (Path.trans (Path.symm (S.periodicityPath n x)) (S.periodicityPath n x))
      (Path.refl (S.stage n x)) :=
  rweq_cmpA_inv_left (S.periodicityPath n x)

/-- If the period is positive, the shift is a bijection. -/
theorem bijective_shift (h : 0 < S.period) :
    Function.Injective S.shift ∧ Function.Surjective S.shift := by
  obtain ⟨k, hk⟩ : ∃ k, S.period = k + 1 := ⟨S.period - 1, by omega⟩
  have h1 : ∀ x, stagedShift S.shift (k + 1) x = x := fun x => by
    have h2 := (S.periodicityPath 0 x).toEq
    rwa [hk, Nat.zero_add] at h2
  have h3 : ∀ n x, stagedShift S.shift n (S.shift x) = S.shift (stagedShift S.shift n x) := by
    intro n x
    induction n with
    | zero => rfl
    | succ n ih => exact _root_.congrArg S.shift ih
  refine ⟨fun x y hxy => ?_, fun x => ⟨stagedShift S.shift k x, h1 x⟩⟩
  have h4 : stagedShift S.shift (k + 1) x = stagedShift S.shift (k + 1) y := by
    show S.shift _ = S.shift _
    rw [← h3, ← h3, hxy]
  rwa [h1, h1] at h4

end StabilityPatternPathData

open FIModulePaths

/-- The pattern on all elements of the groups of an FI-module together whose shift is the
stabilization map. The detector is the identity and the period is 0, so the laws of the pattern
hold for any shift and say nothing about the FI-module. No other period is possible
(`period_eq_zero_of_shift_eq`). -/
noncomputable def coarsePatternOfFIModule {V : Nat → Type u} [∀ n, AddCommGroup (V n)]
    (F : FIModulePathData V) : StabilityPatternPathData (Σ n, V n) where
  shift := fun x => ⟨x.1 + 1, F.stabilize x.1 x.2⟩
  detectStable := fun x => x
  period := 0
  centralStabilityPath := fun _ => Path.refl _
  detectIdempotentPath := fun x => Path.refl x
  periodicityPath := fun _ _ => Path.refl _

/-- A pattern whose shift is the stabilization of an FI-module has period 0, because the shift
raises the degree. -/
theorem period_eq_zero_of_shift_eq {V : Nat → Type u} [∀ n, AddCommGroup (V n)]
    (F : FIModulePathData V) (S : StabilityPatternPathData (Σ n, V n))
    (h : S.shift = (coarsePatternOfFIModule F).shift) : S.period = 0 := by
  by_contra h0
  obtain ⟨x, hx⟩ := (S.bijective_shift (Nat.pos_of_ne_zero h0)).2 ⟨0, 0⟩
  rw [h] at hx
  exact absurd (_root_.congrArg Sigma.fst hx) (Nat.succ_ne_zero x.1)

/-- The pattern on a type with one element. -/
noncomputable def trivialStabilityPatternPathData : StabilityPatternPathData PUnit where
  shift := fun _ => PUnit.unit
  detectStable := fun _ => PUnit.unit
  period := 0
  centralStabilityPath := fun _ => Path.refl PUnit.unit
  detectIdempotentPath := fun _ => Path.refl PUnit.unit
  periodicityPath := fun _ _ => Path.refl PUnit.unit

end StabilityPatternPaths
end RepStability
end ComputationalPaths
