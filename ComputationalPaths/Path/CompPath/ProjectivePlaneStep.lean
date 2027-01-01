/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.CompPath.RealProjective
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Rewrite.TraceCollapse

/-!
# The projective plane: rewriting of loops, and the group ℤ/2

`RP2Step` writes the relator `loop² → refl` of RP² as a relation between raw paths of the
one-point type `RP2TraceCarrier`, and the file gives unit, inverse and associativity
rewrites for its loop.

`RP2Step` and `RwEq` are different relations.  `RP2Step` keeps the parity of the length of the
trace, and the quotient by it is ℤ/2 (`rp2StepQuotEquivZ2`); in particular it separates the loop
from the constant path.  `RwEq` relates any two loops of this type, so the quotient `PathRwQuot`
has one element, and so has the quotient by both relations together.  A raw loop of a one-point
type is determined by the length of its trace, so the first quotient is a statement about
lengths and not a computation of a fundamental group. The theorem
`rp2StepParity_not_descend` shows that parity cannot factor through unrestricted `RwEq`.

The separate group `rp2PiOne` of `RealProjective.lean` is presented by one loop and the relator
`loop²`.  `rp2FundGroup` is its equivalence with ℤ/2, and `rp2CancellationHomotopy` is the
2-fold cancellation there.

## Key Results

- `RP2Step`: inductive encoding `loop² → refl`.
- `rp2LoopCancel`: `loop ⬝ loop⁻¹ → refl` via Step.
- `rp2Relation`: `loop² → refl` via RP2Step.
- `rp2StepQuotEquivZ2`: raw loops up to `RP2Step` are ℤ/2, by the parity of the trace.
- `rp2Normalization_rweq`: `(refl · loop) · refl` is `RwEq` to `loop`.
- `rp2FundGroup`: the group presented by `⟨loop | loop²⟩` is ℤ/2.
- `rp2_loop_order_two`: its loop has order exactly two.

## References

- Hatcher, "Algebraic Topology", §1.2
- de Queiroz et al., "Propositional equality, identity types,
  and direct computational paths"
-/


namespace ComputationalPaths
namespace Path
namespace CompPath
namespace ProjectivePlaneStep

open _root_.ComputationalPaths.Path.Step

/-! ## The RP² loop generator -/

/-- The trace-model basepoint, not a point in a topological realization. -/
@[simp] abbrev rp2Base : RP2TraceCarrier := rp2TraceBase

/-- Raw loop traces at the unique point of the trace carrier. -/
abbrev rp2LoopSpace : Type := Path (A := RP2TraceCarrier) rp2Base rp2Base

/-- The unit-length trace representing the generator in the parity quotient. -/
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
    Encodes `loop² = refl` for raw paths of a one-point type.  The unit, inverse and
    associativity laws up to `RwEq` are not part of it.  Its quotient is ℤ/2
    (`rp2StepQuotEquivZ2`).  The group of RP², defined by a presentation, is `rp2PiOne`. -/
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
theorem rp2Relation :
    RP2Step (Path.trans rp2Loop rp2Loop) (Path.refl rp2Base) :=
  RP2Step.relation

/-- Prefixing `loop² → refl` by any RP² loop preserves RP2Step rewriting. -/
theorem rp2Relation_congr_prefix (r : rp2LoopSpace) :
    RP2Step (Path.trans r (Path.trans rp2Loop rp2Loop))
      (Path.trans r (Path.refl rp2Base)) :=
  RP2Step.congr_right r rp2Relation

/-! ### Raw loops up to `RP2Step` -/

/-- A raw loop of the one-point type is determined by the length of its trace. -/
theorem rp2LoopSpace_ext {p q : rp2LoopSpace} (h : p.steps.length = q.steps.length) : p = q := by
  obtain ⟨s, hp⟩ := p
  obtain ⟨t, hq⟩ := q
  have key : s = t := by
    refine List.ext_getElem h fun i _ _ => ?_
    generalize s[i] = x
    generalize t[i] = y
    obtain ⟨⟨⟩, ⟨⟩, _⟩ := x
    obtain ⟨⟨⟩, ⟨⟩, _⟩ := y
    rfl
  subst key
  rfl

/-- `RP2Step` keeps the parity of the length of the trace. -/
theorem RP2Step.parity {p q : rp2LoopSpace} (h : RP2Step p q) :
    p.steps.length % 2 = q.steps.length % 2 := by
  induction h with
  | relation => rfl
  | congr_left r _ ih => simp only [Path.trans, List.length_append]; omega
  | congr_right r _ ih => simp only [Path.trans, List.length_append]; omega

/-- The parity of the trace, on classes of raw loops. -/
noncomputable def rp2StepParity : Quot RP2Step → Z2 :=
  Quot.lift (fun p => decide (p.steps.length % 2 = 1)) fun _ _ h =>
    decide_eq_decide.2 (by rw [h.parity])

/-- **Raw loops up to `RP2Step` are ℤ/2**, by the parity of the trace. -/
noncomputable def rp2StepQuotEquivZ2 : SimpleEquiv (Quot RP2Step) Z2 where
  toFun := rp2StepParity
  invFun := fun b => Quot.mk _ (if b then rp2Loop else Path.refl rp2Base)
  left_inv := by
    have key : ∀ (n : Nat) (p : rp2LoopSpace), p.steps.length = n →
        (Quot.mk RP2Step (if decide (p.steps.length % 2 = 1) then rp2Loop
          else Path.refl rp2Base)) = Quot.mk _ p := by
      intro n
      induction n using Nat.strongRecOn with
      | _ n ih =>
        intro p hp
        match n, ih, hp with
        | 0, _, hp => exact _root_.congrArg _ (rp2LoopSpace_ext (by rw [hp]; rfl))
        | 1, _, hp => exact _root_.congrArg _ (rp2LoopSpace_ext (by rw [hp]; rfl))
        | n + 2, ih, hp =>
          let q : rp2LoopSpace := Path.mk (p.steps.drop 2) rfl
          have hq : q.steps.length = n := by
            show (p.steps.drop 2).length = n
            rw [List.length_drop, hp]
            rfl
          have h1 : p = Path.trans rp2LoopSquared q := rp2LoopSpace_ext (by
            rw [hp]
            show _ = (rp2LoopSquared.steps ++ q.steps).length
            rw [List.length_append, hq]
            exact Nat.add_comm n 2)
          have h2 : q = Path.trans (Path.refl rp2Base) q := rp2LoopSpace_ext rfl
          have h3 : (Quot.mk RP2Step p) = Quot.mk _ q := by
            rw [h1, h2]
            exact Quot.sound (RP2Step.congr_left _ RP2Step.relation)
          rw [h3, ← ih n (by omega) q hq, hp, hq, Nat.add_mod_right]
    intro x
    induction x using Quot.ind with
    | _ p => exact key _ p rfl
  right_inv := fun b => by cases b <;> rfl

/-- The equivalence takes composition of raw loops to addition in ℤ/2. -/
theorem rp2StepQuotEquivZ2_trans (p q : rp2LoopSpace) :
    rp2StepQuotEquivZ2 (Quot.mk _ (Path.trans p q)) =
      z2_add (rp2StepQuotEquivZ2 (Quot.mk _ p)) (rp2StepQuotEquivZ2 (Quot.mk _ q)) := by
  show decide ((p.steps ++ q.steps).length % 2 = 1) =
    z2_add (decide (p.steps.length % 2 = 1)) (decide (q.steps.length % 2 = 1))
  rw [List.length_append]
  rcases Nat.mod_two_eq_zero_or_one p.steps.length with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one q.steps.length with h' | h' <;>
    simp [Nat.add_mod, h, h', z2_add]

/-- `RP2Step` separates the loop from the constant path, although the two are `RwEq`. -/
theorem rp2Loop_ne_refl_step :
    (Quot.mk RP2Step rp2Loop) ≠ Quot.mk _ (Path.refl rp2Base) := fun h =>
  Bool.noConfusion (_root_.congrArg rp2StepParity h : true = false)

/-- The parity invariant of the restricted rewrite relation cannot descend to
the full raw path quotient: the generator and constant path are identified by
`RwEq` but have opposite parities. -/
theorem rp2StepParity_not_descend :
    ¬ ∃ f : PathRwQuot RP2TraceCarrier rp2Base rp2Base → Z2,
      ∀ p : rp2LoopSpace, f (Quot.mk _ p) = rp2StepParity (Quot.mk RP2Step p) := by
  rintro ⟨f, h⟩
  have he : (Quot.mk _ rp2Loop : PathRwQuot RP2TraceCarrier rp2Base rp2Base) =
      Quot.mk _ (Path.refl rp2Base) :=
    Quot.sound (QuotientPathInduction.rweq_total _ _)
  have hp := (h rp2Loop).symm.trans
    ((_root_.congrArg f he).trans (h (Path.refl rp2Base)))
  exact Bool.noConfusion (show true = false from hp)

/-- Suffixing `loop² → refl` by any RP² loop preserves RP2Step rewriting. -/
theorem rp2Relation_congr_suffix (r : rp2LoopSpace) :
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

/-- There is no equivalence between the full raw rewrite quotient and the
nontrivial group presented by the RP² relator. This statement does not assume
or prove a comparison with a topological fundamental group. -/
theorem no_rp2_raw_quotient_equiv_presented :
    ¬ Nonempty (SimpleEquiv (PathRwQuot RP2TraceCarrier rp2Base rp2Base) rp2PiOne) := by
  rintro ⟨e⟩
  have he : ∀ x y : PathRwQuot RP2TraceCarrier rp2Base rp2Base, x = y := by
    intro x y
    induction x using Quot.ind
    induction y using Quot.ind
    exact Quot.sound (QuotientPathInduction.rweq_total _ _)
  let x := rpnLoop (n := 2) (by decide)
  let y : rp2PiOne := Presented.PiOne.id
  have hxy : x = y := (e.right_inv x).symm.trans
    ((_root_.congrArg e.toFun (he (e.invFun x) (e.invFun y))).trans (e.right_inv y))
  exact rp2_loop_ne_id hxy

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

end ProjectivePlaneStep
end CompPath
end Path
end ComputationalPaths
