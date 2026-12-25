/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.GroupoidConfluence
import ComputationalPaths.Path.Rewrite.HomotopyBases

/-!
# The critical pairs of the completed groupoid rules

`CStep` has ten rules, closed under `symm` and `trans`.  This file lists their
critical pairs and proves that the list is complete.

A *peak* is a pair of steps with the same source.  The list has 48 families
(`CPFamily`, `CriticalPeak`): 7 in which both rules apply at the root, and 41 in which
one applies at the root and the other strictly inside, at a position that is not a
variable of the first rule.

## Main results

1. `peak_cover`: every peak of two steps is trivial, disjoint, lies in a variable of a
   rule, or is a critical peak, up to swapping the steps and a common context.
2. `CriticalPeak.resolve`: two reductions that close each critical peak.
   `all_critical_pairs_joinable` and `cp_joining_depth_bounded` follow; four steps on
   each side are enough.
3. `local_confluence_from_critical_pairs`: local confluence, proved from 1 and 2 without
   the free-group interpretation of `GroupoidConfluence.lean`; and
   `confluence_from_critical_pairs`, by termination and Newman's lemma.
4. `knuth_bendix_complete`: the ten rules have the same equational theory as the eight
   rules of `GroupoidTRS.Expr.Step`.  The eight rules alone are not locally confluent.

The first part gives nine of the families by hand (`cp1a` to `cp3b`).

## References

- Knuth & Bendix, "Simple Word Problems in Universal Algebras" (1970)
- Huet, "Confluent Reductions" (1980)
- Baader & Nipkow, "Term Rewriting and All That", Section 6.2
-/

namespace ComputationalPaths.Path.Rewrite.CriticalPairEnum

open GroupoidTRS (Expr RTC)
open GroupoidConfluence (CStep CStepProp CRTC CRTCN ExprRwEq)
open Rewriting.AbstractRewriting (Reduction)

/-! ## Critical Pair Structure -/

/-- A peak: an expression with two one-step reducts.  Which peaks are critical is the
subject of `CriticalPeak` below. -/
structure CP where
  source : Expr
  left : Expr
  right : Expr
  step_left : CStep source left
  step_right : CStep source right

/-- A peak is joinable if both reducts reduce to a common expression. -/
noncomputable def Joinable (cp : CP) : Prop :=
  ∃ d, CRTC cp.left d ∧ CRTC cp.right d

/-! ## Type 1: Base Rule vs trans_assoc

These arise from `trans (trans X Y) Z` where:
- `trans_assoc` applies to the whole expression
- A base rule applies to the inner `trans X Y` (via `trans_congr_left Z`) -/

/-- CP1a: trans_refl_left vs trans_assoc on `trans (trans refl p) q` -/
noncomputable def cp1a (p q : Expr) : CP where
  source := .trans (.trans .refl p) q
  left := .trans p q
  right := .trans .refl (.trans p q)
  step_left := .trans_congr_left q (.trans_refl_left p)
  step_right := .trans_assoc .refl p q

theorem cp1a_joinable (p q : Expr) : Joinable (cp1a p q) :=
  ⟨.trans p q, .refl _, CRTC.single (.trans_refl_left _)⟩

/-- CP1b: trans_refl_right vs trans_assoc on `trans (trans p refl) q` -/
noncomputable def cp1b (p q : Expr) : CP where
  source := .trans (.trans p .refl) q
  left := .trans p q
  right := .trans p (.trans .refl q)
  step_left := .trans_congr_left q (.trans_refl_right p)
  step_right := .trans_assoc p .refl q

theorem cp1b_joinable (p q : Expr) : Joinable (cp1b p q) :=
  ⟨.trans p q, .refl _, CRTC.trans_congr_right p (CRTC.single (.trans_refl_left q))⟩

/-- CP1c: trans_symm vs trans_assoc on `trans (trans p (symm p)) q` -/
noncomputable def cp1c (p q : Expr) : CP where
  source := .trans (.trans p (.symm p)) q
  left := .trans .refl q
  right := .trans p (.trans (.symm p) q)
  step_left := .trans_congr_left q (.trans_symm p)
  step_right := .trans_assoc p (.symm p) q

theorem cp1c_joinable (p q : Expr) : Joinable (cp1c p q) :=
  ⟨q, CRTC.single (.trans_refl_left q), CRTC.single (.trans_cancel_left p q)⟩

/-- CP1d: symm_trans vs trans_assoc on `trans (trans (symm p) p) q` -/
noncomputable def cp1d (p q : Expr) : CP where
  source := .trans (.trans (.symm p) p) q
  left := .trans .refl q
  right := .trans (.symm p) (.trans p q)
  step_left := .trans_congr_left q (.symm_trans p)
  step_right := .trans_assoc (.symm p) p q

theorem cp1d_joinable (p q : Expr) : Joinable (cp1d p q) :=
  ⟨q, CRTC.single (.trans_refl_left q), CRTC.single (.trans_cancel_right p q)⟩

/-- CP1e: trans_assoc on nested trans: `trans (trans (trans p q) r) s`
    Two applications of trans_assoc overlap (Mac Lane pentagon). -/
noncomputable def cp1e (p q r s : Expr) : CP where
  source := .trans (.trans (.trans p q) r) s
  left := .trans (.trans p q) (.trans r s)
  right := .trans (.trans p (.trans q r)) s
  step_left := .trans_assoc (.trans p q) r s
  step_right := .trans_congr_left s (.trans_assoc p q r)

theorem cp1e_joinable (p q r s : Expr) : Joinable (cp1e p q r s) :=
  ⟨.trans p (.trans q (.trans r s)),
   CRTC.single (.trans_assoc p q (.trans r s)),
   (CRTC.single (.trans_assoc p (.trans q r) s)).trans
     (CRTC.trans_congr_right p (CRTC.single (.trans_assoc q r s)))⟩

/-! ## Type 2: Base Rule vs symm_trans_congr

These arise from `symm (trans X Y)` where both `symm_trans_congr`
and a congruence under `symm` might apply. -/

/-- CP2a: symm_trans_congr on `symm (trans refl p)` -/
noncomputable def cp2a (p : Expr) : CP where
  source := .symm (.trans .refl p)
  left := .trans (.symm p) (.symm .refl)
  right := .symm p
  step_left := .symm_trans_congr .refl p
  step_right := .symm_congr (.trans_refl_left p)

theorem cp2a_joinable (p : Expr) : Joinable (cp2a p) :=
  ⟨.symm p,
   (CRTC.trans_congr_right (.symm p) (CRTC.single .symm_refl)).trans
     (CRTC.single (.trans_refl_right _)),
   .refl _⟩

/-- CP2b: symm_trans_congr on `symm (trans p refl)` -/
noncomputable def cp2b (p : Expr) : CP where
  source := .symm (.trans p .refl)
  left := .trans (.symm .refl) (.symm p)
  right := .symm p
  step_left := .symm_trans_congr p .refl
  step_right := .symm_congr (.trans_refl_right p)

theorem cp2b_joinable (p : Expr) : Joinable (cp2b p) :=
  ⟨.symm p,
   (CRTC.trans_congr_left (.symm p) (CRTC.single .symm_refl)).trans
     (CRTC.single (.trans_refl_left _)),
   .refl _⟩

/-! ## Type 3: Cancellation rules vs trans_assoc

These arise from the interaction of `trans_cancel_left`/`trans_cancel_right`
with `trans_assoc`. -/

/-- CP3a: trans_cancel_left vs trans_assoc on `trans (trans p (trans (symm p) q)) r` -/
noncomputable def cp3a (p q r : Expr) : CP where
  source := .trans (.trans p (.trans (.symm p) q)) r
  left := .trans q r
  right := .trans p (.trans (.trans (.symm p) q) r)
  step_left := .trans_congr_left r (.trans_cancel_left p q)
  step_right := .trans_assoc p (.trans (.symm p) q) r

theorem cp3a_joinable (p q r : Expr) : Joinable (cp3a p q r) :=
  ⟨.trans q r, .refl _,
   (CRTC.trans_congr_right p
     (CRTC.single (.trans_assoc (.symm p) q r))).trans
     (CRTC.single (.trans_cancel_left p (.trans q r)))⟩

/-- CP3b: trans_cancel_right vs trans_assoc on `trans (trans (symm p) (trans p q)) r` -/
noncomputable def cp3b (p q r : Expr) : CP where
  source := .trans (.trans (.symm p) (.trans p q)) r
  left := .trans q r
  right := .trans (.symm p) (.trans (.trans p q) r)
  step_left := .trans_congr_left r (.trans_cancel_right p q)
  step_right := .trans_assoc (.symm p) (.trans p q) r

theorem cp3b_joinable (p q r : Expr) : Joinable (cp3b p q r) :=
  ⟨.trans q r, .refl _,
   (CRTC.trans_congr_right (.symm p)
     (CRTC.single (.trans_assoc p q r))).trans
     (CRTC.single (.trans_cancel_right p (.trans q r)))⟩

/-! ## The complete list -/

/-- The 48 families of critical pairs, each with the source of its peak. -/
inductive CPFamily where
  -- overlaps with `trans_assoc` or `symm_trans_congr`, defined one by one above
  | refl_left_assoc            -- (refl · p) · q
  | refl_right_assoc           -- (p · refl) · q
  | symm_assoc                 -- (p · p⁻¹) · q
  | symm_trans_assoc           -- (p⁻¹ · p) · q
  | assoc_assoc                -- ((p · q) · r) · s, the pentagon
  | symm_congr_refl_left       -- (refl · p)⁻¹
  | symm_congr_refl_right      -- (p · refl)⁻¹
  | cancel_left_assoc          -- (p · (p⁻¹ · q)) · r
  | cancel_right_assoc         -- (p⁻¹ · (p · q)) · r
  -- both rules apply at the root
  | refl_left_refl_right       -- refl · refl
  | refl_left_symm             -- refl · refl⁻¹
  | refl_left_cancel_left      -- refl · (refl⁻¹ · q)
  | refl_right_symm_trans      -- refl⁻¹ · refl
  | refl_right_assoc_root      -- (p · q) · refl
  | symm_assoc_root            -- (p · q) · (p · q)⁻¹
  | cancel_left_assoc_root     -- (p · q) · ((p · q)⁻¹ · r)
  -- inside `symm_symm`
  | symm_symm_refl             -- refl⁻¹⁻¹
  | symm_symm_symm             -- p⁻¹⁻¹⁻¹
  | symm_symm_congr            -- (p · q)⁻¹⁻¹
  -- inside `trans_symm`
  | symm_inner_refl            -- refl · refl⁻¹
  | symm_inner_symm            -- p⁻¹ · p⁻¹⁻¹
  | symm_inner_congr           -- (p · q) · (p · q)⁻¹
  -- inside `symm_trans`
  | symm_trans_inner_refl      -- refl⁻¹ · refl
  | symm_trans_inner_symm      -- p⁻¹⁻¹ · p⁻¹
  | symm_trans_inner_congr     -- (p · q)⁻¹ · (p · q)
  -- inside `symm_trans_congr`, with the two above
  | symm_congr_symm            -- (p · p⁻¹)⁻¹
  | symm_congr_symm_trans      -- (p⁻¹ · p)⁻¹
  | symm_congr_assoc           -- ((p · q) · r)⁻¹
  | symm_congr_cancel_left     -- (p · (p⁻¹ · q))⁻¹
  | symm_congr_cancel_right    -- (p⁻¹ · (p · q))⁻¹
  -- inside `trans_cancel_left`
  | cancel_left_symm_refl      -- refl · (refl⁻¹ · q)
  | cancel_left_symm_symm      -- p⁻¹ · (p⁻¹⁻¹ · q)
  | cancel_left_symm_congr     -- (p · q) · ((p · q)⁻¹ · r)
  | cancel_left_refl_right     -- p · (p⁻¹ · refl)
  | cancel_left_symm           -- p · (p⁻¹ · p⁻¹⁻¹)
  | cancel_left_symm_trans     -- p · (p⁻¹ · p)
  | cancel_left_cancel_left    -- p · (p⁻¹ · (p⁻¹⁻¹ · r))
  | cancel_left_cancel_right   -- p · (p⁻¹ · (p · r))
  -- inside `trans_cancel_right`
  | cancel_right_symm_refl     -- refl⁻¹ · (refl · q)
  | cancel_right_symm_symm     -- p⁻¹⁻¹ · (p⁻¹ · q)
  | cancel_right_symm_congr    -- (p · q)⁻¹ · ((p · q) · r)
  | cancel_right_refl_left     -- refl⁻¹ · (refl · q)
  | cancel_right_refl_right    -- p⁻¹ · (p · refl)
  | cancel_right_symm          -- p⁻¹ · (p · p⁻¹)
  | cancel_right_symm_trans    -- p⁻¹⁻¹ · (p⁻¹ · p)
  | cancel_right_assoc_inner   -- (p · q)⁻¹ · ((p · q) · r)
  | cancel_right_cancel_left   -- p⁻¹ · (p · (p⁻¹ · r))
  | cancel_right_cancel_right  -- p⁻¹⁻¹ · (p⁻¹ · (p · r))
  deriving DecidableEq, Repr

namespace CPFamily

/-- All families. -/
def all : List CPFamily :=
    [.refl_left_assoc, .refl_right_assoc, .symm_assoc, .symm_trans_assoc, .assoc_assoc,
    .symm_congr_refl_left, .symm_congr_refl_right, .cancel_left_assoc, .cancel_right_assoc,
    .refl_left_refl_right, .refl_left_symm, .refl_left_cancel_left, .refl_right_symm_trans,
    .refl_right_assoc_root, .symm_assoc_root, .cancel_left_assoc_root, .symm_symm_refl,
    .symm_symm_symm, .symm_symm_congr, .symm_inner_refl, .symm_inner_symm, .symm_inner_congr,
    .symm_trans_inner_refl, .symm_trans_inner_symm, .symm_trans_inner_congr, .symm_congr_symm,
    .symm_congr_symm_trans, .symm_congr_assoc, .symm_congr_cancel_left,
    .symm_congr_cancel_right, .cancel_left_symm_refl, .cancel_left_symm_symm,
    .cancel_left_symm_congr, .cancel_left_refl_right, .cancel_left_symm,
    .cancel_left_symm_trans, .cancel_left_cancel_left, .cancel_left_cancel_right,
    .cancel_right_symm_refl, .cancel_right_symm_symm, .cancel_right_symm_congr,
    .cancel_right_refl_left, .cancel_right_refl_right, .cancel_right_symm,
    .cancel_right_symm_trans, .cancel_right_assoc_inner, .cancel_right_cancel_left,
    .cancel_right_cancel_right]

theorem mem_all (f : CPFamily) : f ∈ all := by cases f <;> decide

theorem all_nodup : all.Nodup := by decide

end CPFamily

/-- `CriticalPeak f s t` says that the steps `s` and `t` form a critical peak of the family
`f`.  The variables stand for arbitrary expressions. -/
inductive CriticalPeak : CPFamily → {a b c : Expr} → CStep a b → CStep a c → Type where
  -- overlaps with `trans_assoc` or `symm_trans_congr`, defined one by one above
  | refl_left_assoc (p q : Expr) :
      CriticalPeak .refl_left_assoc (.trans_congr_left q (.trans_refl_left p))
        (.trans_assoc .refl p q)
  | refl_right_assoc (p q : Expr) :
      CriticalPeak .refl_right_assoc (.trans_congr_left q (.trans_refl_right p))
        (.trans_assoc p .refl q)
  | symm_assoc (p q : Expr) :
      CriticalPeak .symm_assoc (.trans_congr_left q (.trans_symm p))
        (.trans_assoc p (.symm p) q)
  | symm_trans_assoc (p q : Expr) :
      CriticalPeak .symm_trans_assoc (.trans_congr_left q (.symm_trans p))
        (.trans_assoc (.symm p) p q)
  | assoc_assoc (p q r s : Expr) :
      CriticalPeak .assoc_assoc (.trans_assoc (.trans p q) r s)
        (.trans_congr_left s (.trans_assoc p q r))
  | symm_congr_refl_left (p : Expr) :
      CriticalPeak .symm_congr_refl_left (.symm_trans_congr .refl p)
        (.symm_congr (.trans_refl_left p))
  | symm_congr_refl_right (p : Expr) :
      CriticalPeak .symm_congr_refl_right (.symm_trans_congr p .refl)
        (.symm_congr (.trans_refl_right p))
  | cancel_left_assoc (p q r : Expr) :
      CriticalPeak .cancel_left_assoc (.trans_congr_left r (.trans_cancel_left p q))
        (.trans_assoc p (.trans (.symm p) q) r)
  | cancel_right_assoc (p q r : Expr) :
      CriticalPeak .cancel_right_assoc (.trans_congr_left r (.trans_cancel_right p q))
        (.trans_assoc (.symm p) (.trans p q) r)
  -- both rules apply at the root
  | refl_left_refl_right :
      CriticalPeak .refl_left_refl_right (.trans_refl_left .refl)
        (.trans_refl_right .refl)
  | refl_left_symm :
      CriticalPeak .refl_left_symm (.trans_refl_left (.symm .refl))
        (.trans_symm .refl)
  | refl_left_cancel_left (q : Expr) :
      CriticalPeak .refl_left_cancel_left (.trans_refl_left (.trans (.symm .refl) q))
        (.trans_cancel_left .refl q)
  | refl_right_symm_trans :
      CriticalPeak .refl_right_symm_trans (.trans_refl_right (.symm .refl))
        (.symm_trans .refl)
  | refl_right_assoc_root (p q : Expr) :
      CriticalPeak .refl_right_assoc_root (.trans_refl_right (.trans p q))
        (.trans_assoc p q .refl)
  | symm_assoc_root (p q : Expr) :
      CriticalPeak .symm_assoc_root (.trans_symm (.trans p q))
        (.trans_assoc p q (.symm (.trans p q)))
  | cancel_left_assoc_root (p q r : Expr) :
      CriticalPeak .cancel_left_assoc_root (.trans_cancel_left (.trans p q) r)
        (.trans_assoc p q (.trans (.symm (.trans p q)) r))
  -- inside `symm_symm`
  | symm_symm_refl :
      CriticalPeak .symm_symm_refl (.symm_symm .refl)
        (.symm_congr .symm_refl)
  | symm_symm_symm (p : Expr) :
      CriticalPeak .symm_symm_symm (.symm_symm (.symm p))
        (.symm_congr (.symm_symm p))
  | symm_symm_congr (p q : Expr) :
      CriticalPeak .symm_symm_congr (.symm_symm (.trans p q))
        (.symm_congr (.symm_trans_congr p q))
  -- inside `trans_symm`
  | symm_inner_refl :
      CriticalPeak .symm_inner_refl (.trans_symm .refl)
        (.trans_congr_right .refl .symm_refl)
  | symm_inner_symm (p : Expr) :
      CriticalPeak .symm_inner_symm (.trans_symm (.symm p))
        (.trans_congr_right (.symm p) (.symm_symm p))
  | symm_inner_congr (p q : Expr) :
      CriticalPeak .symm_inner_congr (.trans_symm (.trans p q))
        (.trans_congr_right (.trans p q) (.symm_trans_congr p q))
  -- inside `symm_trans`
  | symm_trans_inner_refl :
      CriticalPeak .symm_trans_inner_refl (.symm_trans .refl)
        (.trans_congr_left .refl .symm_refl)
  | symm_trans_inner_symm (p : Expr) :
      CriticalPeak .symm_trans_inner_symm (.symm_trans (.symm p))
        (.trans_congr_left (.symm p) (.symm_symm p))
  | symm_trans_inner_congr (p q : Expr) :
      CriticalPeak .symm_trans_inner_congr (.symm_trans (.trans p q))
        (.trans_congr_left (.trans p q) (.symm_trans_congr p q))
  -- inside `symm_trans_congr`, with the two above
  | symm_congr_symm (p : Expr) :
      CriticalPeak .symm_congr_symm (.symm_trans_congr p (.symm p))
        (.symm_congr (.trans_symm p))
  | symm_congr_symm_trans (p : Expr) :
      CriticalPeak .symm_congr_symm_trans (.symm_trans_congr (.symm p) p)
        (.symm_congr (.symm_trans p))
  | symm_congr_assoc (p q r : Expr) :
      CriticalPeak .symm_congr_assoc (.symm_trans_congr (.trans p q) r)
        (.symm_congr (.trans_assoc p q r))
  | symm_congr_cancel_left (p q : Expr) :
      CriticalPeak .symm_congr_cancel_left (.symm_trans_congr p (.trans (.symm p) q))
        (.symm_congr (.trans_cancel_left p q))
  | symm_congr_cancel_right (p q : Expr) :
      CriticalPeak .symm_congr_cancel_right (.symm_trans_congr (.symm p) (.trans p q))
        (.symm_congr (.trans_cancel_right p q))
  -- inside `trans_cancel_left`
  | cancel_left_symm_refl (q : Expr) :
      CriticalPeak .cancel_left_symm_refl (.trans_cancel_left .refl q)
        (.trans_congr_right .refl (.trans_congr_left q .symm_refl))
  | cancel_left_symm_symm (p q : Expr) :
      CriticalPeak .cancel_left_symm_symm (.trans_cancel_left (.symm p) q)
        (.trans_congr_right (.symm p) (.trans_congr_left q (.symm_symm p)))
  | cancel_left_symm_congr (p q r : Expr) :
      CriticalPeak .cancel_left_symm_congr (.trans_cancel_left (.trans p q) r)
        (.trans_congr_right (.trans p q) (.trans_congr_left r (.symm_trans_congr p q)))
  | cancel_left_refl_right (p : Expr) :
      CriticalPeak .cancel_left_refl_right (.trans_cancel_left p .refl)
        (.trans_congr_right p (.trans_refl_right (.symm p)))
  | cancel_left_symm (p : Expr) :
      CriticalPeak .cancel_left_symm (.trans_cancel_left p (.symm (.symm p)))
        (.trans_congr_right p (.trans_symm (.symm p)))
  | cancel_left_symm_trans (p : Expr) :
      CriticalPeak .cancel_left_symm_trans (.trans_cancel_left p p)
        (.trans_congr_right p (.symm_trans p))
  | cancel_left_cancel_left (p r : Expr) :
      CriticalPeak .cancel_left_cancel_left (.trans_cancel_left p (.trans (.symm (.symm p)) r))
        (.trans_congr_right p (.trans_cancel_left (.symm p) r))
  | cancel_left_cancel_right (p r : Expr) :
      CriticalPeak .cancel_left_cancel_right (.trans_cancel_left p (.trans p r))
        (.trans_congr_right p (.trans_cancel_right p r))
  -- inside `trans_cancel_right`
  | cancel_right_symm_refl (q : Expr) :
      CriticalPeak .cancel_right_symm_refl (.trans_cancel_right .refl q)
        (.trans_congr_left (.trans .refl q) .symm_refl)
  | cancel_right_symm_symm (p q : Expr) :
      CriticalPeak .cancel_right_symm_symm (.trans_cancel_right (.symm p) q)
        (.trans_congr_left (.trans (.symm p) q) (.symm_symm p))
  | cancel_right_symm_congr (p q r : Expr) :
      CriticalPeak .cancel_right_symm_congr (.trans_cancel_right (.trans p q) r)
        (.trans_congr_left (.trans (.trans p q) r) (.symm_trans_congr p q))
  | cancel_right_refl_left (q : Expr) :
      CriticalPeak .cancel_right_refl_left (.trans_cancel_right .refl q)
        (.trans_congr_right (.symm .refl) (.trans_refl_left q))
  | cancel_right_refl_right (p : Expr) :
      CriticalPeak .cancel_right_refl_right (.trans_cancel_right p .refl)
        (.trans_congr_right (.symm p) (.trans_refl_right p))
  | cancel_right_symm (p : Expr) :
      CriticalPeak .cancel_right_symm (.trans_cancel_right p (.symm p))
        (.trans_congr_right (.symm p) (.trans_symm p))
  | cancel_right_symm_trans (p : Expr) :
      CriticalPeak .cancel_right_symm_trans (.trans_cancel_right (.symm p) p)
        (.trans_congr_right (.symm (.symm p)) (.symm_trans p))
  | cancel_right_assoc_inner (p q r : Expr) :
      CriticalPeak .cancel_right_assoc_inner (.trans_cancel_right (.trans p q) r)
        (.trans_congr_right (.symm (.trans p q)) (.trans_assoc p q r))
  | cancel_right_cancel_left (p r : Expr) :
      CriticalPeak .cancel_right_cancel_left (.trans_cancel_right p (.trans (.symm p) r))
        (.trans_congr_right (.symm p) (.trans_cancel_left p r))
  | cancel_right_cancel_right (p r : Expr) :
      CriticalPeak .cancel_right_cancel_right (.trans_cancel_right (.symm p) (.trans p r))
        (.trans_congr_right (.symm (.symm p)) (.trans_cancel_right p r))

/-- The two reducts of a critical peak. -/
def CriticalPeak.toCP {f : CPFamily} {a b c : Expr} {s : CStep a b} {t : CStep a c}
    (_ : CriticalPeak f s t) : CP := ⟨a, b, c, s, t⟩

/-- Two reductions to a common target. -/
structure Resolution (b c : Expr) where
  target : Expr
  left : Reduction CStep b target
  right : Reduction CStep c target

/-- A resolution of each critical peak. -/
def CriticalPeak.resolve {f : CPFamily} {a b c : Expr} {s : CStep a b} {t : CStep a c}
    (k : CriticalPeak f s t) : Resolution b c :=
  match k with
  | .refl_left_assoc p q =>
      ⟨_, .nil _,
        (.cons (.trans_refl_left _) <| .nil _)⟩
  | .refl_right_assoc p q =>
      ⟨_, .nil _,
        (.cons (.trans_congr_right p (.trans_refl_left q)) <| .nil _)⟩
  | .symm_assoc p q =>
      ⟨_, (.cons (.trans_refl_left q) <| .nil _),
        (.cons (.trans_cancel_left p q) <| .nil _)⟩
  | .symm_trans_assoc p q =>
      ⟨_, (.cons (.trans_refl_left q) <| .nil _),
        (.cons (.trans_cancel_right p q) <| .nil _)⟩
  | .assoc_assoc p q r s =>
      ⟨_, (.cons (.trans_assoc p q _) <| .nil _),
        (.cons (.trans_assoc p _ s) <| .cons (.trans_congr_right p (.trans_assoc q r s)) <|
        .nil _)⟩
  | .symm_congr_refl_left p =>
      ⟨_, (.cons (.trans_congr_right _ .symm_refl) <| .cons (.trans_refl_right _) <| .nil _),
        .nil _⟩
  | .symm_congr_refl_right p =>
      ⟨_, (.cons (.trans_congr_left _ .symm_refl) <| .cons (.trans_refl_left _) <| .nil _),
        .nil _⟩
  | .cancel_left_assoc p q r =>
      ⟨_, .nil _,
        (.cons (.trans_congr_right p (.trans_assoc _ q r)) <| .cons (.trans_cancel_left p _) <|
        .nil _)⟩
  | .cancel_right_assoc p q r =>
      ⟨_, .nil _,
        (.cons (.trans_congr_right _ (.trans_assoc p q r)) <| .cons (.trans_cancel_right p _) <|
        .nil _)⟩
  | .refl_left_refl_right =>
      ⟨_, .nil _,
        .nil _⟩
  | .refl_left_symm =>
      ⟨_, (.cons .symm_refl <| .nil _),
        .nil _⟩
  | .refl_left_cancel_left q =>
      ⟨_, (.cons (.trans_congr_left q .symm_refl) <| .cons (.trans_refl_left q) <| .nil _),
        .nil _⟩
  | .refl_right_symm_trans =>
      ⟨_, (.cons .symm_refl <| .nil _),
        .nil _⟩
  | .refl_right_assoc_root p q =>
      ⟨_, .nil _,
        (.cons (.trans_congr_right p (.trans_refl_right q)) <| .nil _)⟩
  | .symm_assoc_root p q =>
      ⟨_, .nil _,
        (.cons (.trans_congr_right p (.trans_congr_right q (.symm_trans_congr p q))) <|
        .cons (.trans_congr_right p (.trans_cancel_left q _)) <| .cons (.trans_symm p) <| .nil _)⟩
  | .cancel_left_assoc_root p q r =>
      ⟨_, .nil _,
        (
        .cons (.trans_congr_right p (.trans_congr_right q
          (.trans_congr_left r (.symm_trans_congr p q)))) <|
        .cons (.trans_congr_right p (.trans_congr_right q (.trans_assoc _ _ r))) <|
        .cons (.trans_congr_right p (.trans_cancel_left q _)) <| .cons (.trans_cancel_left p r) <|
        .nil _)⟩
  | .symm_symm_refl =>
      ⟨_, .nil _,
        (.cons .symm_refl <| .nil _)⟩
  | .symm_symm_symm p =>
      ⟨_, .nil _,
        .nil _⟩
  | .symm_symm_congr p q =>
      ⟨_, .nil _,
        (.cons (.symm_trans_congr _ _) <| .cons (.trans_congr_left _ (.symm_symm p)) <|
        .cons (.trans_congr_right p (.symm_symm q)) <| .nil _)⟩
  | .symm_inner_refl =>
      ⟨_, .nil _,
        (.cons (.trans_refl_left .refl) <| .nil _)⟩
  | .symm_inner_symm p =>
      ⟨_, .nil _,
        (.cons (.symm_trans p) <| .nil _)⟩
  | .symm_inner_congr p q =>
      ⟨_, .nil _,
        (.cons (.trans_assoc p q _) <| .cons (.trans_congr_right p (.trans_cancel_left q _)) <|
        .cons (.trans_symm p) <| .nil _)⟩
  | .symm_trans_inner_refl =>
      ⟨_, .nil _,
        (.cons (.trans_refl_left .refl) <| .nil _)⟩
  | .symm_trans_inner_symm p =>
      ⟨_, .nil _,
        (.cons (.trans_symm p) <| .nil _)⟩
  | .symm_trans_inner_congr p q =>
      ⟨_, .nil _,
        (.cons (.trans_assoc _ _ _) <| .cons (.trans_congr_right _ (.trans_cancel_right p q)) <|
        .cons (.symm_trans q) <| .nil _)⟩
  | .symm_congr_symm p =>
      ⟨_, (.cons (.symm_trans _) <| .nil _),
        (.cons .symm_refl <| .nil _)⟩
  | .symm_congr_symm_trans p =>
      ⟨_, (.cons (.trans_symm _) <| .nil _),
        (.cons .symm_refl <| .nil _)⟩
  | .symm_congr_assoc p q r =>
      ⟨_, (.cons (.trans_congr_right _ (.symm_trans_congr p q)) <| .nil _),
        (.cons (.symm_trans_congr p _) <| .cons (.trans_congr_left _ (.symm_trans_congr q r)) <|
        .cons (.trans_assoc _ _ _) <| .nil _)⟩
  | .symm_congr_cancel_left p q =>
      ⟨_, (.cons (.trans_congr_left _ (.symm_trans_congr _ q)) <| .cons (.trans_assoc _ _ _) <|
        .cons (.trans_congr_right _ (.symm_trans _)) <| .cons (.trans_refl_right _) <| .nil _),
        .nil _⟩
  | .symm_congr_cancel_right p q =>
      ⟨_, (.cons (.trans_congr_left _ (.symm_trans_congr p q)) <| .cons (.trans_assoc _ _ _) <|
        .cons (.trans_congr_right _ (.trans_symm _)) <| .cons (.trans_refl_right _) <| .nil _),
        .nil _⟩
  | .cancel_left_symm_refl q =>
      ⟨_, .nil _,
        (.cons (.trans_refl_left _) <| .cons (.trans_refl_left q) <| .nil _)⟩
  | .cancel_left_symm_symm p q =>
      ⟨_, .nil _,
        (.cons (.trans_cancel_right p q) <| .nil _)⟩
  | .cancel_left_symm_congr p q r =>
      ⟨_, .nil _,
        (.cons (.trans_assoc p q _) <|
        .cons (.trans_congr_right p (.trans_congr_right q (.trans_assoc _ _ r))) <|
        .cons (.trans_congr_right p (.trans_cancel_left q _)) <| .cons (.trans_cancel_left p r) <|
        .nil _)⟩
  | .cancel_left_refl_right p =>
      ⟨_, .nil _,
        (.cons (.trans_symm p) <| .nil _)⟩
  | .cancel_left_symm p =>
      ⟨_, (.cons (.symm_symm p) <| .nil _),
        (.cons (.trans_refl_right p) <| .nil _)⟩
  | .cancel_left_symm_trans p =>
      ⟨_, .nil _,
        (.cons (.trans_refl_right p) <| .nil _)⟩
  | .cancel_left_cancel_left p r =>
      ⟨_, (.cons (.trans_congr_left r (.symm_symm p)) <| .nil _),
        .nil _⟩
  | .cancel_left_cancel_right p r =>
      ⟨_, .nil _,
        .nil _⟩
  | .cancel_right_symm_refl q =>
      ⟨_, .nil _,
        (.cons (.trans_refl_left _) <| .cons (.trans_refl_left q) <| .nil _)⟩
  | .cancel_right_symm_symm p q =>
      ⟨_, .nil _,
        (.cons (.trans_cancel_left p q) <| .nil _)⟩
  | .cancel_right_symm_congr p q r =>
      ⟨_, .nil _,
        (.cons (.trans_assoc _ _ _) <|
        .cons (.trans_congr_right _ (.trans_congr_right _ (.trans_assoc p q r))) <|
        .cons (.trans_congr_right _ (.trans_cancel_right p _)) <|
        .cons (.trans_cancel_right q r) <| .nil _)⟩
  | .cancel_right_refl_left q =>
      ⟨_, .nil _,
        (.cons (.trans_congr_left q .symm_refl) <| .cons (.trans_refl_left q) <| .nil _)⟩
  | .cancel_right_refl_right p =>
      ⟨_, .nil _,
        (.cons (.symm_trans p) <| .nil _)⟩
  | .cancel_right_symm p =>
      ⟨_, .nil _,
        (.cons (.trans_refl_right _) <| .nil _)⟩
  | .cancel_right_symm_trans p =>
      ⟨_, .nil _,
        (.cons (.trans_refl_right _) <| .cons (.symm_symm p) <| .nil _)⟩
  | .cancel_right_assoc_inner p q r =>
      ⟨_, .nil _,
        (.cons (.trans_congr_left _ (.symm_trans_congr p q)) <| .cons (.trans_assoc _ _ _) <|
        .cons (.trans_congr_right _ (.trans_cancel_right p _)) <|
        .cons (.trans_cancel_right q r) <| .nil _)⟩
  | .cancel_right_cancel_left p r =>
      ⟨_, .nil _,
        .nil _⟩
  | .cancel_right_cancel_right p r =>
      ⟨_, .nil _,
        (.cons (.trans_congr_left r (.symm_symm p)) <| .nil _)⟩

/-! ## Every peak is covered -/

/-- The peaks that need no critical pair, together with the critical ones, closed under
swapping and contexts.  In the constructors named after a rule, one step applies that rule
at the root and the other rewrites inside a variable of the rule. -/
inductive Peak : {a b c : Expr} → CStep a b → CStep a c → Prop where
  | critical {f : CPFamily} {a b c : Expr} {s : CStep a b} {t : CStep a c} :
      CriticalPeak f s t → Peak s t
  | same {a b : Expr} (s : CStep a b) : Peak s s
  | swap {a b c : Expr} {s : CStep a b} {t : CStep a c} : Peak s t → Peak t s
  | under_symm {a b c : Expr} {s : CStep a b} {t : CStep a c} : Peak s t →
      Peak (.symm_congr s) (.symm_congr t)
  | under_left (r : Expr) {a b c : Expr} {s : CStep a b} {t : CStep a c} : Peak s t →
      Peak (.trans_congr_left r s) (.trans_congr_left r t)
  | under_right (p : Expr) {a b c : Expr} {s : CStep a b} {t : CStep a c} : Peak s t →
      Peak (.trans_congr_right p s) (.trans_congr_right p t)
  | disjoint {p p' q q' : Expr} (s : CStep p p') (t : CStep q q') :
      Peak (.trans_congr_left q s) (.trans_congr_right p t)
  | symm_symm {p p' : Expr} (s : CStep p p') :
      Peak (.symm_congr (.symm_congr s)) (.symm_symm p)
  | trans_refl_left {p p' : Expr} (s : CStep p p') :
      Peak (.trans_congr_right .refl s) (.trans_refl_left p)
  | trans_refl_right {p p' : Expr} (s : CStep p p') :
      Peak (.trans_congr_left .refl s) (.trans_refl_right p)
  | trans_symm₁ {p p' : Expr} (s : CStep p p') :
      Peak (.trans_congr_left (.symm p) s) (.trans_symm p)
  | trans_symm₂ {p p' : Expr} (s : CStep p p') :
      Peak (.trans_congr_right p (.symm_congr s)) (.trans_symm p)
  | symm_trans₁ {p p' : Expr} (s : CStep p p') :
      Peak (.trans_congr_left p (.symm_congr s)) (.symm_trans p)
  | symm_trans₂ {p p' : Expr} (s : CStep p p') :
      Peak (.trans_congr_right (.symm p) s) (.symm_trans p)
  | symm_trans_congr₁ {p p' : Expr} (q : Expr) (s : CStep p p') :
      Peak (.symm_congr (.trans_congr_left q s)) (.symm_trans_congr p q)
  | symm_trans_congr₂ (p : Expr) {q q' : Expr} (s : CStep q q') :
      Peak (.symm_congr (.trans_congr_right p s)) (.symm_trans_congr p q)
  | trans_assoc₁ {p p' : Expr} (q r : Expr) (s : CStep p p') :
      Peak (.trans_congr_left r (.trans_congr_left q s)) (.trans_assoc p q r)
  | trans_assoc₂ (p : Expr) {q q' : Expr} (r : Expr) (s : CStep q q') :
      Peak (.trans_congr_left r (.trans_congr_right p s)) (.trans_assoc p q r)
  | trans_assoc₃ (p q : Expr) {r r' : Expr} (s : CStep r r') :
      Peak (.trans_congr_right (.trans p q) s) (.trans_assoc p q r)
  | trans_cancel_left₁ {p p' : Expr} (q : Expr) (s : CStep p p') :
      Peak (.trans_congr_left (.trans (.symm p) q) s) (.trans_cancel_left p q)
  | trans_cancel_left₂ {p p' : Expr} (q : Expr) (s : CStep p p') :
      Peak (.trans_congr_right p (.trans_congr_left q (.symm_congr s))) (.trans_cancel_left p q)
  | trans_cancel_left₃ (p : Expr) {q q' : Expr} (s : CStep q q') :
      Peak (.trans_congr_right p (.trans_congr_right (.symm p) s)) (.trans_cancel_left p q)
  | trans_cancel_right₁ {p p' : Expr} (q : Expr) (s : CStep p p') :
      Peak (.trans_congr_left (.trans p q) (.symm_congr s)) (.trans_cancel_right p q)
  | trans_cancel_right₂ {p p' : Expr} (q : Expr) (s : CStep p p') :
      Peak (.trans_congr_right (.symm p) (.trans_congr_left q s)) (.trans_cancel_right p q)
  | trans_cancel_right₃ (p : Expr) {q q' : Expr} (s : CStep q q') :
      Peak (.trans_congr_right (.symm p) (.trans_congr_right p s)) (.trans_cancel_right p q)

section Cover

/-- Finds the constructor of `Peak` for a peak with one step at the root. -/
local macro "peak" : tactic => `(tactic| first
  | exact .same _
  | exact .critical (by constructor)
  | exact .swap (.critical (by constructor))
  | exact .symm_symm _ | exact .trans_refl_left _ | exact .trans_refl_right _
  | exact .trans_symm₁ _ | exact .trans_symm₂ _ | exact .symm_trans₁ _ | exact .symm_trans₂ _
  | exact .symm_trans_congr₁ _ _ | exact .symm_trans_congr₂ _ _
  | exact .trans_assoc₁ _ _ _ | exact .trans_assoc₂ _ _ _ | exact .trans_assoc₃ _ _ _
  | exact .trans_cancel_left₁ _ _ | exact .trans_cancel_left₂ _ _
  | exact .trans_cancel_left₃ _ _ | exact .trans_cancel_right₁ _ _
  | exact .trans_cancel_right₂ _ _ | exact .trans_cancel_right₃ _ _)

private theorem cover_symm_refl {b : Expr} (s : CStep (.symm .refl) b) :
    Peak s .symm_refl := by
  cases s with
  | symm_congr s => cases s
  | _ => peak

private theorem cover_symm_symm {p b : Expr} (s : CStep (.symm (.symm p)) b) :
    Peak s (.symm_symm p) := by
  cases s with
  | symm_congr s => cases s <;> peak
  | _ => peak

private theorem cover_trans_refl_left {p b : Expr} (s : CStep (.trans .refl p) b) :
    Peak s (.trans_refl_left p) := by
  cases s with
  | trans_congr_left _ s => cases s
  | _ => peak

private theorem cover_trans_refl_right {p b : Expr} (s : CStep (.trans p .refl) b) :
    Peak s (.trans_refl_right p) := by
  cases s with
  | trans_congr_right _ s => cases s
  | _ => peak

private theorem cover_trans_symm {p b : Expr} (s : CStep (.trans p (.symm p)) b) :
    Peak s (.trans_symm p) := by
  cases s with
  | trans_congr_right _ s => cases s <;> peak
  | _ => peak

private theorem cover_symm_trans {p b : Expr} (s : CStep (.trans (.symm p) p) b) :
    Peak s (.symm_trans p) := by
  cases s with
  | trans_congr_left _ s => cases s <;> peak
  | _ => peak

private theorem cover_symm_trans_congr {p q b : Expr} (s : CStep (.symm (.trans p q)) b) :
    Peak s (.symm_trans_congr p q) := by
  cases s with
  | symm_congr s => cases s <;> peak
  | _ => peak

private theorem cover_trans_assoc {p q r b : Expr} (s : CStep (.trans (.trans p q) r) b) :
    Peak s (.trans_assoc p q r) := by
  cases s with
  | trans_congr_left _ s => cases s <;> peak
  | _ => peak

private theorem cover_trans_cancel_left {p q b : Expr}
    (s : CStep (.trans p (.trans (.symm p) q)) b) : Peak s (.trans_cancel_left p q) := by
  cases s with
  | trans_congr_right _ s => cases s with
    | trans_congr_left _ s => cases s <;> peak
    | _ => peak
  | _ => peak

private theorem cover_trans_cancel_right {p q b : Expr}
    (s : CStep (.trans (.symm p) (.trans p q)) b) : Peak s (.trans_cancel_right p q) := by
  cases s with
  | trans_congr_right _ s => cases s <;> peak
  | trans_congr_left _ s => cases s <;> peak
  | _ => peak

/-- **The list of critical pairs is complete**: every peak of two steps is covered by
`Peak`. -/
theorem peak_cover {a b c : Expr} (s : CStep a b) (t : CStep a c) : Peak s t := by
  induction s generalizing c with
  | symm_refl => exact .swap (cover_symm_refl t)
  | symm_symm p => exact .swap (cover_symm_symm t)
  | trans_refl_left p => exact .swap (cover_trans_refl_left t)
  | trans_refl_right p => exact .swap (cover_trans_refl_right t)
  | trans_symm p => exact .swap (cover_trans_symm t)
  | symm_trans p => exact .swap (cover_symm_trans t)
  | symm_trans_congr p q => exact .swap (cover_symm_trans_congr t)
  | trans_assoc p q r => exact .swap (cover_trans_assoc t)
  | trans_cancel_left p q => exact .swap (cover_trans_cancel_left t)
  | trans_cancel_right p q => exact .swap (cover_trans_cancel_right t)
  | symm_congr s ih =>
      cases t with
      | symm_congr t => exact .under_symm (ih t)
      | symm_refl => exact cover_symm_refl _
      | symm_symm => exact cover_symm_symm _
      | symm_trans_congr => exact cover_symm_trans_congr _
  | trans_congr_left r s ih =>
      cases t with
      | trans_congr_left _ t => exact .under_left r (ih t)
      | trans_congr_right _ t => exact .disjoint s t
      | trans_refl_left => exact cover_trans_refl_left _
      | trans_refl_right => exact cover_trans_refl_right _
      | trans_symm => exact cover_trans_symm _
      | symm_trans => exact cover_symm_trans _
      | trans_assoc => exact cover_trans_assoc _
      | trans_cancel_left => exact cover_trans_cancel_left _
      | trans_cancel_right => exact cover_trans_cancel_right _
  | trans_congr_right p s ih =>
      cases t with
      | trans_congr_right _ t => exact .under_right p (ih t)
      | trans_congr_left _ t => exact .swap (.disjoint t s)
      | trans_refl_left => exact cover_trans_refl_left _
      | trans_refl_right => exact cover_trans_refl_right _
      | trans_symm => exact cover_trans_symm _
      | symm_trans => exact cover_symm_trans _
      | trans_assoc => exact cover_trans_assoc _
      | trans_cancel_left => exact cover_trans_cancel_left _
      | trans_cancel_right => exact cover_trans_cancel_right _

end Cover

/-! ## Counting and joining -/

/-- There are exactly 48 families: the list `CPFamily.all` has 48 entries, no repetition,
and contains every family. -/
theorem critical_pair_family_count :
    CPFamily.all.length = 48 ∧ CPFamily.all.Nodup ∧ ∀ f, f ∈ CPFamily.all :=
  ⟨rfl, CPFamily.all_nodup, CPFamily.mem_all⟩

/-- The number of steps of a reduction. -/
def reductionLength {a b : Expr} : Reduction CStep a b → Nat
  | .nil _ => 0
  | .cons _ p => reductionLength p + 1

theorem crtcn_of_reduction {a b : Expr} (p : Reduction CStep a b) :
    CRTCN (reductionLength p) a b := by
  induction p with
  | nil a => exact .refl a
  | cons s _ ih => exact .head s ih

/-- Each critical pair joins within four steps on each side. -/
theorem cp_joining_depth_bounded {f : CPFamily} {a b c : Expr} {s : CStep a b}
    {t : CStep a c} (k : CriticalPeak f s t) :
    ∃ d m n, m ≤ 4 ∧ n ≤ 4 ∧ CRTCN m b d ∧ CRTCN n c d := by
  refine ⟨_, _, _, ?_, ?_, crtcn_of_reduction k.resolve.left,
    crtcn_of_reduction k.resolve.right⟩ <;> cases k <;> exact Nat.le_of_ble_eq_true rfl

/-- All critical pairs are joinable. -/
theorem all_critical_pairs_joinable {f : CPFamily} {a b c : Expr} {s : CStep a b}
    {t : CStep a c} (k : CriticalPeak f s t) : Joinable k.toCP :=
  ⟨_, (crtcn_of_reduction k.resolve.left).toCRTC, (crtcn_of_reduction k.resolve.right).toCRTC⟩

/-- No family is empty, and no peak belongs to two families. -/
theorem total_cp_families :
    (∀ f : CPFamily, ∃ (a b c : Expr) (s : CStep a b) (t : CStep a c),
      Nonempty (CriticalPeak f s t)) ∧
    ∀ {f g : CPFamily} {a b c : Expr} {s : CStep a b} {t : CStep a c},
      CriticalPeak f s t → CriticalPeak g s t → f = g := by
  constructor
  · intro f
    have mk : ∀ {a b c : Expr} {s : CStep a b} {t : CStep a c}, CriticalPeak f s t →
        ∃ (a b c : Expr) (s : CStep a b) (t : CStep a c), Nonempty (CriticalPeak f s t) :=
      fun k => ⟨_, _, _, _, _, ⟨k⟩⟩
    cases f <;> apply mk <;> constructor <;> first | exact .refl | exact 0
  · intro f g a b c s t k k'
    cases k <;> cases k' <;> rfl

/-! ## Local confluence from the critical pairs -/

open GroupoidConfluence in
/-- The two ends of every peak have a common reduct. -/
theorem Peak.joinable {a b c : Expr} {s : CStep a b} {t : CStep a c} (h : Peak s t) :
    ∃ d, CRTC b d ∧ CRTC c d := by
  induction h with
  | critical k => exact all_critical_pairs_joinable k
  | same _ => exact ⟨_, .refl _, .refl _⟩
  | swap _ ih => obtain ⟨d, h₁, h₂⟩ := ih; exact ⟨d, h₂, h₁⟩
  | under_symm _ ih =>
      obtain ⟨d, h₁, h₂⟩ := ih; exact ⟨_, CRTC.symm_congr h₁, CRTC.symm_congr h₂⟩
  | under_left r _ ih =>
      obtain ⟨d, h₁, h₂⟩ := ih
      exact ⟨_, CRTC.trans_congr_left r h₁, CRTC.trans_congr_left r h₂⟩
  | under_right p _ ih =>
      obtain ⟨d, h₁, h₂⟩ := ih
      exact ⟨_, CRTC.trans_congr_right p h₁, CRTC.trans_congr_right p h₂⟩
  | disjoint s t =>
      exact ⟨_, CRTC.single (.trans_congr_right _ t), CRTC.single (.trans_congr_left _ s)⟩
  | symm_symm s => exact ⟨_, CRTC.single (.symm_symm _), CRTC.single s⟩
  | trans_refl_left s => exact ⟨_, CRTC.single (.trans_refl_left _), CRTC.single s⟩
  | trans_refl_right s => exact ⟨_, CRTC.single (.trans_refl_right _), CRTC.single s⟩
  | trans_symm₁ s =>
      exact ⟨_, (CRTC.single (.trans_congr_right _ (.symm_congr s))).trans
        (CRTC.single (.trans_symm _)), .refl _⟩
  | trans_symm₂ s =>
      exact ⟨_, (CRTC.single (.trans_congr_left _ s)).trans
        (CRTC.single (.trans_symm _)), .refl _⟩
  | symm_trans₁ s =>
      exact ⟨_, (CRTC.single (.trans_congr_right _ s)).trans
        (CRTC.single (.symm_trans _)), .refl _⟩
  | symm_trans₂ s =>
      exact ⟨_, (CRTC.single (.trans_congr_left _ (.symm_congr s))).trans
        (CRTC.single (.symm_trans _)), .refl _⟩
  | symm_trans_congr₁ q s =>
      exact ⟨_, CRTC.single (.symm_trans_congr _ _),
        CRTC.single (.trans_congr_right _ (.symm_congr s))⟩
  | symm_trans_congr₂ p s =>
      exact ⟨_, CRTC.single (.symm_trans_congr _ _),
        CRTC.single (.trans_congr_left _ (.symm_congr s))⟩
  | trans_assoc₁ q r s =>
      exact ⟨_, CRTC.single (.trans_assoc _ _ _), CRTC.single (.trans_congr_left _ s)⟩
  | trans_assoc₂ p r s =>
      exact ⟨_, CRTC.single (.trans_assoc _ _ _),
        CRTC.single (.trans_congr_right _ (.trans_congr_left _ s))⟩
  | trans_assoc₃ p q s =>
      exact ⟨_, CRTC.single (.trans_assoc _ _ _),
        CRTC.single (.trans_congr_right _ (.trans_congr_right _ s))⟩
  | trans_cancel_left₁ q s =>
      exact ⟨_, (CRTC.single (.trans_congr_right _ (.trans_congr_left _ (.symm_congr s)))).trans
        (CRTC.single (.trans_cancel_left _ _)), .refl _⟩
  | trans_cancel_left₂ q s =>
      exact ⟨_, (CRTC.single (.trans_congr_left _ s)).trans
        (CRTC.single (.trans_cancel_left _ _)), .refl _⟩
  | trans_cancel_left₃ p s =>
      exact ⟨_, CRTC.single (.trans_cancel_left _ _), CRTC.single s⟩
  | trans_cancel_right₁ q s =>
      exact ⟨_, (CRTC.single (.trans_congr_right _ (.trans_congr_left _ s))).trans
        (CRTC.single (.trans_cancel_right _ _)), .refl _⟩
  | trans_cancel_right₂ q s =>
      exact ⟨_, (CRTC.single (.trans_congr_left _ (.symm_congr s))).trans
        (CRTC.single (.trans_cancel_right _ _)), .refl _⟩
  | trans_cancel_right₃ p s =>
      exact ⟨_, CRTC.single (.trans_cancel_right _ _), CRTC.single s⟩

/-- Local confluence, from the complete list of critical pairs and their resolutions.  The
proof doesn't use the confluence theorem of `GroupoidConfluence.lean`. -/
theorem local_confluence_from_critical_pairs :
    ∀ a b c : Expr, CStepProp a b → CStepProp a c → ∃ d, CRTC b d ∧ CRTC c d := by
  rintro a b c ⟨s⟩ ⟨t⟩
  exact (peak_cover s t).joinable

/-- Confluence, from the critical pairs, termination and Newman's lemma. -/
theorem confluence_from_critical_pairs :
    ∀ a b c : Expr, CRTC a b → CRTC a c → ∃ d, CRTC b d ∧ CRTC c d :=
  GroupoidConfluence.confluence_of_locallyConfluent_of_termination
    GroupoidConfluence.cstep_termination local_confluence_from_critical_pairs

/-! ## The completed system

The two cancellation rules are the ones that completion adds to the eight rules of
`GroupoidTRS.Expr.Step`, to join `(p · p⁻¹) · q` and `(p⁻¹ · p) · q`. -/

/-- Equivalence generated by the eight rules of `GroupoidTRS.Expr.Step`. -/
inductive BaseRwEq : Expr → Expr → Prop where
  | refl (e : Expr) : BaseRwEq e e
  | step {e₁ e₂ : Expr} : Expr.Step e₁ e₂ → BaseRwEq e₁ e₂
  | symm {e₁ e₂ : Expr} : BaseRwEq e₁ e₂ → BaseRwEq e₂ e₁
  | trans {e₁ e₂ e₃ : Expr} : BaseRwEq e₁ e₂ → BaseRwEq e₂ e₃ → BaseRwEq e₁ e₃

namespace BaseRwEq

theorem map {F : Expr → Expr} (g : ∀ {p q}, Expr.Step p q → Expr.Step (F p) (F q))
    {p q : Expr} (h : BaseRwEq p q) : BaseRwEq (F p) (F q) := by
  induction h with
  | refl _ => exact .refl _
  | step s => exact .step (g s)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

end BaseRwEq

/-- Every step of the completed system is an equivalence of the eight rules. -/
theorem baseRwEq_of_cstep {p q : Expr} (s : CStep p q) : BaseRwEq p q := by
  induction s with
  | symm_refl => exact .step .symm_refl
  | symm_symm p => exact .step (.symm_symm p)
  | trans_refl_left p => exact .step (.trans_refl_left p)
  | trans_refl_right p => exact .step (.trans_refl_right p)
  | trans_symm p => exact .step (.trans_symm p)
  | symm_trans p => exact .step (.symm_trans p)
  | symm_trans_congr p q => exact .step (.symm_trans_congr p q)
  | trans_assoc p q r => exact .step (.trans_assoc p q r)
  | trans_cancel_left p q =>
      exact .trans (.symm (.step (.trans_assoc p (.symm p) q)))
        (.trans (.step (.trans_congr_left q (.trans_symm p))) (.step (.trans_refl_left q)))
  | trans_cancel_right p q =>
      exact .trans (.symm (.step (.trans_assoc (.symm p) p q)))
        (.trans (.step (.trans_congr_left q (.symm_trans p))) (.step (.trans_refl_left q)))
  | symm_congr _ ih => exact ih.map .symm_congr
  | trans_congr_left r _ ih => exact ih.map (F := fun x => .trans x r) (.trans_congr_left r)
  | trans_congr_right p _ ih => exact ih.map (F := fun x => .trans p x) (.trans_congr_right p)

/-- A step of the eight rules is a step of the completed system. -/
def cstepOfStep {p q : Expr} : Expr.Step p q → CStep p q
  | .symm_refl => .symm_refl
  | .symm_symm p => .symm_symm p
  | .trans_refl_left p => .trans_refl_left p
  | .trans_refl_right p => .trans_refl_right p
  | .trans_symm p => .trans_symm p
  | .symm_trans p => .symm_trans p
  | .symm_trans_congr p q => .symm_trans_congr p q
  | .trans_assoc p q r => .trans_assoc p q r
  | .symm_congr s => .symm_congr (cstepOfStep s)
  | .trans_congr_left r s => .trans_congr_left r (cstepOfStep s)
  | .trans_congr_right p s => .trans_congr_right p (cstepOfStep s)

/-- The two systems have the same equational theory. -/
theorem baseRwEq_iff_exprRwEq (p q : Expr) : BaseRwEq p q ↔ ExprRwEq p q := by
  constructor <;> intro h
  · induction h with
    | refl _ => exact .refl _
    | step s => exact .step (cstepOfStep s)
    | symm _ ih => exact .symm ih
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  · induction h with
    | refl _ => exact .refl _
    | step s => exact baseRwEq_of_cstep s
    | symm _ ih => exact .symm ih
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- The ten rules complete the eight rules: they terminate, all their critical pairs join,
and they have the same equational theory.  This is the specification of a completion; no
completion procedure is run here. -/
theorem knuth_bendix_complete :
    WellFounded (fun q p : Expr => CStepProp p q) ∧
    (∀ {f : CPFamily} {a b c : Expr} {s : CStep a b} {t : CStep a c},
      CriticalPeak f s t → ∃ d, CRTC b d ∧ CRTC c d) ∧
    ∀ p q : Expr, BaseRwEq p q ↔ ExprRwEq p q :=
  ⟨GroupoidConfluence.cstep_termination, all_critical_pairs_joinable, baseRwEq_iff_exprRwEq⟩

/-! ## Critical Pair Symmetry

Many critical pairs exhibit symmetry (e.g., `trans_symm` vs `symm_trans`
give dual critical pairs). We document this. -/

/-- CP1c and CP1d are dual: they arise from the dual cancellation rules. -/
theorem cp1c_cp1d_dual (p q : Expr) :
    (cp1c p q).source = .trans (.trans p (.symm p)) q ∧
    (cp1d p q).source = .trans (.trans (.symm p) p) q :=
  ⟨rfl, rfl⟩

/-- CP3a and CP3b are dual: they arise from the dual cancellation rules. -/
theorem cp3a_cp3b_dual (p q r : Expr) :
    (cp3a p q r).source = .trans (.trans p (.trans (.symm p) q)) r ∧
    (cp3b p q r).source = .trans (.trans (.symm p) (.trans p q)) r :=
  ⟨rfl, rfl⟩

/-- CP2a and CP2b are dual: symm_trans_congr interacting with left/right identity. -/
theorem cp2a_cp2b_dual (p : Expr) :
    (cp2a p).source = .symm (.trans .refl p) ∧
    (cp2b p).source = .symm (.trans p .refl) :=
  ⟨rfl, rfl⟩

end ComputationalPaths.Path.Rewrite.CriticalPairEnum
