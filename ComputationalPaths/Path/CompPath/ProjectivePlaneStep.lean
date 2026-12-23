/-
# The projective plane: rewriting of loops, and the group ℤ/2

`RP2Step` writes the relator `loop² → refl` of RP² as a relation between raw paths of the
one-point type `RealProjective2`, and the file gives unit, inverse and associativity
rewrites for its loop.  These compute no group: all loops of that type are `RwEq`, with
or without `RP2Step`.

The group is `rp2PiOne` of `RealProjective.lean`, presented by one loop and the relator
`loop²`.  `rp2FundGroup` is its equivalence with ℤ/2, and `rp2CancellationHomotopy` is the
2-fold cancellation there.

## Key Results

- `RP2Step`: inductive encoding `loop² → refl`.
- `rp2LoopCancel`: `loop ⬝ loop⁻¹ → refl` via Step.
- `rp2Relation`: `loop² → refl` via RP2Step.
- `rp2Normalization_rweq`: `(refl · loop) · refl` is `RwEq` to `loop`.
- `rp2FundGroup`: the group presented by `⟨loop | loop²⟩` is ℤ/2.
- `rp2_loop_order_two`: its loop has order exactly two.

## References

- Hatcher, "Algebraic Topology", §1.2
- de Queiroz et al., "Propositional equality, identity types,
  and direct computational paths"
-/

import ComputationalPaths.Path.CompPath.RealProjective
import ComputationalPaths.Path.Rewrite.RwEq

set_option maxHeartbeats 400000

namespace ComputationalPaths
namespace Path
namespace CompPath
namespace ProjectivePlaneStep

open Step

/-! ## The RP² loop generator -/

/-- The basepoint of RP². -/
@[simp] abbrev rp2Base : RealProjective2 := realProjective2Base

/-- Loop space at the RP² basepoint. -/
abbrev rp2LoopSpace : Type := Path (A := RealProjective2) rp2Base rp2Base

/-- The fundamental loop. -/
@[simp] noncomputable def rp2Loop : rp2LoopSpace := Path.stepChain rfl

/-- Loop squared: `loop ⬝ loop`. -/
@[simp] noncomputable def rp2LoopSquared : rp2LoopSpace :=
  Path.trans rp2Loop rp2Loop

/-- Loop power. -/
@[simp] noncomputable def rp2LoopPow : Nat → rp2LoopSpace
  | 0 => Path.refl rp2Base
  | Nat.succ n => Path.trans (rp2LoopPow n) rp2Loop

/-! ## The RP2Step relation -/

/-- Atomic rewrite step for the RP² relation.
    Encodes `loop² = refl` for raw paths of a one-point type, where all loops are `RwEq`
    already.  Its quotient is therefore not the fundamental group of RP², which is
    `rp2PiOne`. -/
inductive RP2Step :
    rp2LoopSpace → rp2LoopSpace → Prop
  /-- The fundamental relation: `loop ⬝ loop → refl`. -/
  | relation : RP2Step (Path.trans rp2Loop rp2Loop) (Path.refl rp2Base)
  /-- Left congruence. -/
  | congr_left {p q : rp2LoopSpace} (r : rp2LoopSpace) :
      RP2Step p q → RP2Step (Path.trans p r) (Path.trans q r)
  /-- Right congruence. -/
  | congr_right (p : rp2LoopSpace) {q r : rp2LoopSpace} :
      RP2Step q r → RP2Step (Path.trans p q) (Path.trans p r)

/-! ## Basic Step-level rewrites -/

/-- `loop ⬝ loop⁻¹ → refl` via Step. -/
theorem rp2LoopCancel :
    Rw (Path.trans rp2Loop (Path.symm rp2Loop))
       (Path.refl rp2Base) :=
  rw_of_step (Step.trans_symm rp2Loop)

/-- `loop⁻¹ ⬝ loop → refl` via Step. -/
theorem rp2LoopCancelLeft :
    Rw (Path.trans (Path.symm rp2Loop) rp2Loop)
       (Path.refl rp2Base) :=
  rw_of_step (Step.symm_trans rp2Loop)

/-- Right unit: `loop ⬝ refl → loop`. -/
theorem rp2LoopRightUnit :
    Rw (Path.trans rp2Loop (Path.refl rp2Base))
       rp2Loop :=
  rw_of_step (Step.trans_refl_right rp2Loop)

/-- Left unit: `refl ⬝ loop → loop`. -/
theorem rp2LoopLeftUnit :
    Rw (Path.trans (Path.refl rp2Base) rp2Loop)
       rp2Loop :=
  rw_of_step (Step.trans_refl_left rp2Loop)

/-- `loop^2` contracts the leading `refl` by congruence and left unit. -/
noncomputable def rp2LoopPow_two_rweq :
    RwEq (rp2LoopPow 2) rp2LoopSquared := by
  simpa [rp2LoopPow, rp2LoopSquared] using
    (rweq_trans_congr_left rp2Loop (rweq_cmpA_refl_left rp2Loop))

/-! ## The 2-fold relation -/

/-- `loop² = refl` as an RP2Step. -/
def rp2Relation :
    RP2Step (Path.trans rp2Loop rp2Loop) (Path.refl rp2Base) :=
  RP2Step.relation

/-- Prefixing `loop² → refl` by any RP² loop preserves RP2Step rewriting. -/
def rp2Relation_congr_prefix (r : rp2LoopSpace) :
    RP2Step (Path.trans r (Path.trans rp2Loop rp2Loop))
      (Path.trans r (Path.refl rp2Base)) :=
  RP2Step.congr_right r rp2Relation

/-- Suffixing `loop² → refl` by any RP² loop preserves RP2Step rewriting. -/
def rp2Relation_congr_suffix (r : rp2LoopSpace) :
    RP2Step (Path.trans (Path.trans rp2Loop rp2Loop) r)
      (Path.trans (Path.refl rp2Base) r) :=
  RP2Step.congr_left r rp2Relation

/-- `loop² ⬝ refl → loop²` via Step.  -/
theorem rp2SquaredRightUnit :
    Rw (Path.trans (Path.trans rp2Loop rp2Loop) (Path.refl rp2Base))
       (Path.trans rp2Loop rp2Loop) :=
  rw_of_step (Step.trans_refl_right _)

/-! ## Explicit 2-fold cancellation -/

/-- Cancellation: `refl ⬝ loop² → loop²` via left unit. -/
theorem rp2TwofoldCancel_step1 :
    Rw (Path.trans (Path.refl rp2Base) (Path.trans rp2Loop rp2Loop))
       (Path.trans rp2Loop rp2Loop) :=
  rw_of_step (Step.trans_refl_left _)

/-! ## Normalization paths agree -/

/-- First normalization: `(refl ⬝ loop) ⬝ refl → loop` via right unit then left unit. -/
theorem rp2Norm1 :
    Rw (Path.trans (Path.trans (Path.refl rp2Base) rp2Loop) (Path.refl rp2Base))
       rp2Loop := by
  apply Rw.tail
  · exact rw_of_step (Step.trans_refl_right _)
  · exact Step.trans_refl_left _

/-- Second normalization: via congr_left + left unit, then right unit. -/
theorem rp2Norm2 :
    Rw (Path.trans (Path.trans (Path.refl rp2Base) rp2Loop) (Path.refl rp2Base))
       rp2Loop := by
  apply Rw.tail
  · exact rw_of_step (Step.trans_congr_left (Path.refl rp2Base) (Step.trans_refl_left _))
  · exact Step.trans_refl_right _

/-- First normalization path as RwEq. -/
noncomputable def rp2Norm1_rweq :
    RwEq (Path.trans (Path.trans (Path.refl rp2Base) rp2Loop) (Path.refl rp2Base))
      rp2Loop :=
  rweq_of_rw rp2Norm1

/-- Second normalization path as RwEq. -/
noncomputable def rp2Norm2_rweq :
    RwEq (Path.trans (Path.trans (Path.refl rp2Base) rp2Loop) (Path.refl rp2Base))
      rp2Loop :=
  rweq_of_rw rp2Norm2

/-- Coherence of the two one-step normal forms in the normalization peak. -/
noncomputable def rp2Normalization_peak_coherence :
    RwEq (Path.trans (Path.refl rp2Base) rp2Loop)
      (Path.trans rp2Loop (Path.refl rp2Base)) := by
  apply rweq_trans (rweq_cmpA_refl_left rp2Loop)
  exact rweq_symm (rweq_cmpA_refl_right rp2Loop)

/-- `(refl ⬝ loop) ⬝ refl` is `RwEq` to `loop`.  This uses only the unit laws and not the
relator. -/
noncomputable def rp2Normalization_rweq :
    RwEq (Path.trans (Path.trans (Path.refl rp2Base) rp2Loop) (Path.refl rp2Base))
         rp2Loop :=
  rp2Norm1_rweq

/-! ## ℤ/2 structure -/

/-- The involution: in ℤ/2, every element is its own inverse. -/
theorem rp2_z2_involution (x : Z2) : z2_add x x = z2_zero := by
  cases x <;> rfl

/-- The group table of ℤ/2. -/
theorem rp2_z2_table :
    z2_add z2_zero z2_zero = z2_zero ∧
    z2_add z2_zero z2_one = z2_one ∧
    z2_add z2_one z2_zero = z2_one ∧
    z2_add z2_one z2_one = z2_zero := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The group presented by `⟨loop | loop²⟩`, the presentation of the fundamental group of
RP², is ℤ/2.  A loop class goes to its parity. -/
noncomputable def rp2FundGroup :
    SimpleEquiv rp2PiOne Z2 :=
  rp2PiOneEquivZ2

/-- The equivalence takes composition of loops to addition in ℤ/2. -/
theorem rp2FundGroup_mul (x y : rp2PiOne) :
    rp2FundGroup (Presented.PiOne.mul x y) = z2_add (rp2FundGroup x) (rp2FundGroup y) :=
  rp2PiOneGroupEquivZ2.map_mul x y

/-- The loop of RP² has order exactly two. -/
theorem rp2_loop_order_two :
    Presented.PiOne.mul (rpnLoop (n := 2) (by decide)) (rpnLoop (by decide)) =
        (Presented.PiOne.id : rp2PiOne) ∧
      rpnLoop (n := 2) (by decide) ≠ Presented.PiOne.id :=
  ⟨rpnLoop_mul_self _ (Nat.le_refl 2), rp2_loop_ne_id⟩

/-! ## Associativity on RP² loops -/

/-- Associativity: `(loop ⬝ loop) ⬝ loop ▷ loop ⬝ (loop ⬝ loop)`. -/
theorem rp2Assoc :
    Rw (Path.trans (Path.trans rp2Loop rp2Loop) rp2Loop)
       (Path.trans rp2Loop (Path.trans rp2Loop rp2Loop)) :=
  rw_of_step (Step.trans_assoc rp2Loop rp2Loop rp2Loop)

/-- Associativity as RwEq. -/
noncomputable def rp2Assoc_rweq :
    RwEq (Path.trans (Path.trans rp2Loop rp2Loop) rp2Loop)
         (Path.trans rp2Loop (Path.trans rp2Loop rp2Loop)) :=
  rweq_of_rw rp2Assoc

/-! ## Symmetry on RP² loops -/

/-- Double symmetry cancellation: `(loop⁻¹)⁻¹ ▷ loop`. -/
theorem rp2DoubleSymm :
    Rw (Path.symm (Path.symm rp2Loop)) rp2Loop :=
  rw_of_step (Step.symm_symm rp2Loop)

/-- Symmetry distributes: `(loop ⬝ loop)⁻¹ ▷ loop⁻¹ ⬝ loop⁻¹`. -/
theorem rp2SymmTrans :
    Rw (Path.symm (Path.trans rp2Loop rp2Loop))
       (Path.trans (Path.symm rp2Loop) (Path.symm rp2Loop)) :=
  rw_of_step (Step.symm_trans_congr rp2Loop rp2Loop)

/-- Symmetry of refl: `refl⁻¹ ▷ refl`. -/
theorem rp2SymmRefl :
    Rw (Path.symm (Path.refl rp2Base)) (Path.refl rp2Base) :=
  rw_of_step (Step.symm_refl rp2Base)

/-! ## Trace of the RP² normalization -/

/-- The 2-fold cancellation `refl ⬝ loop² → loop² → refl` in the presented setting: the
first step is a groupoid law, and the second is the relator. -/
theorem rp2CancellationHomotopy :
    Presented.Homotopy (rpnPresentation 2)
      (Presented.RawPath.trans (Presented.RawPath.refl _)
        (Presented.RawPath.trans (rpnRawLoop (by decide)) (rpnRawLoop (by decide))))
      (Presented.RawPath.refl _) :=
  Presented.Homotopy.trans (Presented.Homotopy.refl_trans _)
    (Presented.Homotopy.relator (RPnRelator.square (by decide) (by decide)))

/-- Two lines of text that describe the 2-fold cancellation.  They are not checked against
anything; the derivation is `rp2CancellationHomotopy`. -/
noncomputable def rp2CancellationTrace : List String :=
  [ "Step 1: (refl ⬝ loop²) ▷ loop²  [trans_refl_left]"
  , "Step 2: loop² ▷ refl  [RP2Step.relation]"
  ]

theorem rp2CancellationTrace_length :
    rp2CancellationTrace.length = 2 := by rfl

end ProjectivePlaneStep
end CompPath
end Path
end ComputationalPaths
