/-
# Spectral sequence pages with computational paths

This module packages transition maps `E_{r+1} → E_r` between pages, with explicit
`Path.Step` witnesses and derived `RwEq` lemmas. The type of a term doesn't depend on the
page, and no field says that a page is the cohomology of the previous one. For that see
`SheafCohomology/SpectralSequencePaths`.

## Key Results

- `Pages.iterShift`: the map `E_{r+n} → E_r`
- `Pages.iterShiftPath`: the map for `m + n` steps is the composite of the maps for `m` and `n`
  steps, where the second one starts `m` pages later
- `affinePages`: an example on the integers
- `affinePages_order`: in this example the order of two transitions matters
-/

import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Towers of pages

`Pages` is a type for each bidegree with transition maps indexed by the page number. There
are no differentials, and pages are not related by cohomology.

* `Pages.iterShift`, `iterShiftPath`: the `n`-step transition and its composition law.
* `trivialPages`, `affinePages`: instances, the second on the integers.
* `affinePages_order`: there the two transitions do not compose in the other order.
* The `RwEq` lemmas are general groupoid laws of paths.
-/

namespace ComputationalPaths
namespace SpectralSequence

open Path

universe u

/-- Path-level data for spectral-sequence pages. -/
structure Pages where
  /-- Terms at each bidegree. -/
  term : Nat → Nat → Type u
  /-- Chosen base term at each bidegree. -/
  base : (p q : Nat) → term p q
  /-- Transition map `E_{r+1} → E_r`. -/
  shift : (r p q : Nat) → term p q → term p q
  /-- Chosen two-step transition map `E_{r+2} → E_r`. -/
  twoShift : (r p q : Nat) → term p q → term p q
  /-- Coherence of two-step transition with iterated transition. -/
  shiftPath :
    ∀ (r p q : Nat) (x : term p q),
      Path (twoShift r p q x) (shift r p q (shift (r + 1) p q x))
  /-- Primitive computational rewrite witness for right-unit normalization. -/
  shiftStep :
    ∀ (r p q : Nat) (x : term p q),
      Path.Step
        (Path.trans (shiftPath r p q x)
          (Path.refl (shift r p q (shift (r + 1) p q x))))
        (shiftPath r p q x)

namespace Pages

variable (E : Pages)

/-- One-step page advancement from the chosen base term. -/
noncomputable def advanceBase (r p q : Nat) : E.term p q :=
  E.shift r p q (E.base p q)

/-- Two-step page advancement from the chosen base term. -/
noncomputable def advanceBaseTwice (r p q : Nat) : E.term p q :=
  E.twoShift r p q (E.base p q)

/-- Coherence witness between chosen two-step and iterated one-step advancement. -/
noncomputable def advanceBasePath (r p q : Nat) :
    Path (E.advanceBaseTwice r p q)
      (E.shift r p q (E.advanceBase (r + 1) p q)) :=
  E.shiftPath r p q (E.base p q)

noncomputable def shift_rweq (r p q : Nat) (x : E.term p q) :
    RwEq
      (Path.trans (E.shiftPath r p q x)
        (Path.refl (E.shift r p q (E.shift (r + 1) p q x))))
      (E.shiftPath r p q x) :=
  rweq_of_step (E.shiftStep r p q x)

noncomputable def shift_cancel_left_rweq (r p q : Nat) (x : E.term p q) :
    RwEq
      (Path.trans (Path.symm (E.shiftPath r p q x)) (E.shiftPath r p q x))
      (Path.refl (E.shift r p q (E.shift (r + 1) p q x))) :=
  rweq_cmpA_inv_left (E.shiftPath r p q x)

noncomputable def shift_cancel_right_rweq (r p q : Nat) (x : E.term p q) :
    RwEq
      (Path.trans (E.shiftPath r p q x) (Path.symm (E.shiftPath r p q x)))
      (Path.refl (E.twoShift r p q x)) :=
  rweq_cmpA_inv_right (E.shiftPath r p q x)

/-- Composite loop induced by the chosen page-transition coherence witness. -/
noncomputable def transitionLoop (r p q : Nat) (x : E.term p q) :
    Path (E.twoShift r p q x) (E.twoShift r p q x) :=
  Path.trans (E.shiftPath r p q x) (Path.symm (E.shiftPath r p q x))

noncomputable def transitionLoop_contracts (r p q : Nat) (x : E.term p q) :
    RwEq (E.transitionLoop r p q x) (Path.refl (E.twoShift r p q x)) := by
  unfold transitionLoop
  exact rweq_cmpA_inv_right (E.shiftPath r p q x)

/-- The map from page `r + n` to page `r`. -/
def iterShift (p q : Nat) : (n r : Nat) → E.term p q → E.term p q
  | 0, _, x => x
  | n + 1, r, x => E.shift r p q (iterShift p q n (r + 1) x)

theorem iterShift_add (p q m n r : Nat) (x : E.term p q) :
    E.iterShift p q (m + n) r x = E.iterShift p q m r (E.iterShift p q n (r + m) x) := by
  induction m generalizing r with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add]
    show E.shift r p q _ = E.shift r p q _
    rw [ih, Nat.add_assoc r 1 m, Nat.add_comm 1 m]

/-- The map for `m + n` steps is the composite of the maps for `m` and for `n` steps. -/
noncomputable def iterShiftPath (p q m n r : Nat) (x : E.term p q) :
    Path (E.iterShift p q (m + n) r x) (E.iterShift p q m r (E.iterShift p q n (r + m) x)) :=
  Path.stepChain (E.iterShift_add p q m n r x)

/-- The chosen two-step transition is the map for two steps. -/
noncomputable def twoShiftPath (r p q : Nat) (x : E.term p q) :
    Path (E.twoShift r p q x) (E.iterShift p q 2 r x) :=
  E.shiftPath r p q x

end Pages

/-- Trivial page package. -/
noncomputable def trivialPages : Pages where
  term := fun _ _ => PUnit
  base := fun _ _ => PUnit.unit
  shift := fun _ _ _ _ => PUnit.unit
  twoShift := fun _ _ _ _ => PUnit.unit
  shiftPath := fun _ _ _ _ => Path.refl PUnit.unit
  shiftStep := fun _ _ _ _ => Path.Step.trans_refl_right (Path.refl PUnit.unit)

/-- The integers on every page. The transition to an even page doubles, and the transition to an
odd page adds 1. -/
noncomputable def affinePages : Pages.{0} where
  term := fun _ _ => Int
  base := fun _ _ => 0
  shift := fun r _ _ x => if r % 2 = 0 then 2 * x else x + 1
  twoShift := fun r _ _ x => if r % 2 = 0 then 2 * x + 2 else 2 * x + 1
  shiftPath := fun r _ _ x => Path.stepChain (by
    by_cases h : r % 2 = 0
    · rw [if_pos h, if_pos h, if_neg (by omega)]
      omega
    · rw [if_neg h, if_neg h, if_pos (by omega)])
  shiftStep := fun _ _ _ _ => Path.Step.trans_refl_right _

/-- The transitions can't be composed in the other order. -/
theorem affinePages_order :
    affinePages.twoShift 0 0 0 (0 : Int) ≠
      affinePages.shift 1 0 0 (affinePages.shift 0 0 0 (0 : Int)) := by
  show (2 * 0 + 2 : Int) ≠ 2 * 0 + 1
  decide

end SpectralSequence
end ComputationalPaths
