/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Rewrite.GroupoidConfluence

/-!
# Pentagon and triangle coherence, for equalities and for rewriting

The first four results compare proofs of equalities between raw paths.  Lean
identifies any two proofs of the same proposition, so those results hold for any
two composites with the same endpoints.  They would remain true for a wrong
diagram, and no stronger statement is available at that level.

The section "Coherence as rewriting" states the pentagon and the triangle on
abstract expressions, where different bracketings are different terms.  There
each edge is a rewrite step, the corners are distinct, and all corners have the
same reduced word in the free group.
-/

namespace ComputationalPaths.Path.OmegaGroupoidCompPaths

universe u

theorem pentagon_identity {A : Type u} {a b c d e : A}
    (p : ComputationalPaths.Path a b) (q : ComputationalPaths.Path b c)
    (r : ComputationalPaths.Path c d) (s : ComputationalPaths.Path d e) :
    Eq.trans
      (ComputationalPaths.Path.trans_assoc (ComputationalPaths.Path.trans p q) r s)
      (ComputationalPaths.Path.trans_assoc p q (ComputationalPaths.Path.trans r s)) =
      Eq.trans
        (_root_.congrArg (fun t => ComputationalPaths.Path.trans t s)
          (ComputationalPaths.Path.trans_assoc p q r))
        (Eq.trans
          (ComputationalPaths.Path.trans_assoc p (ComputationalPaths.Path.trans q r) s)
          (_root_.congrArg (fun t => ComputationalPaths.Path.trans p t)
            (ComputationalPaths.Path.trans_assoc q r s))) := by
  simp

theorem triangle_identity {A : Type u} {a b c : A}
    (p : ComputationalPaths.Path a b) (q : ComputationalPaths.Path b c) :
    Eq.trans
      (ComputationalPaths.Path.trans_assoc p (ComputationalPaths.Path.refl b) q)
      (_root_.congrArg (fun t => ComputationalPaths.Path.trans p t)
        (ComputationalPaths.Path.trans_refl_left q)) =
      _root_.congrArg (fun t => ComputationalPaths.Path.trans t q)
        (ComputationalPaths.Path.trans_refl_right p) := by
  rfl  -- both sides are proofs of the same Eq proposition; definitional proof irrelevance

theorem mac_lane_coherence_paths {A : Type u} {a b c d e : A}
    (p : ComputationalPaths.Path a b) (q : ComputationalPaths.Path b c)
    (r : ComputationalPaths.Path c d) (s : ComputationalPaths.Path d e)
    (h₁ h₂ :
      ComputationalPaths.Path.trans
          (ComputationalPaths.Path.trans (ComputationalPaths.Path.trans p q) r) s =
        ComputationalPaths.Path.trans p
          (ComputationalPaths.Path.trans q (ComputationalPaths.Path.trans r s))) :
    h₁ = h₂ := by
  exact ComputationalPaths.Path.mac_lane_coherence p q r s h₁ h₂

theorem eckmann_hilton_two_cells {A : Type u} {a b : A}
    {p : ComputationalPaths.Path a b} (α β : p = p) :
    Eq.trans α β = Eq.trans β α := by
  exact ComputationalPaths.Path.eckmann_hilton_two_paths α β

/-! ## Coherence as rewriting -/

section Rewriting

open Rewrite.GroupoidTRS (Expr)
open Rewrite.GroupoidConfluence (CStep Gen toRW)

/-- The five corners of the pentagon on the atoms `0, 1, 2, 3`: the start, the
corner on the short side, the two corners on the long side, and the end. -/
def pentagonCorners : List Expr :=
  let x := Expr.atom 0
  let y := Expr.atom 1
  let z := Expr.atom 2
  let w := Expr.atom 3
  [.trans (.trans (.trans x y) z) w,
   .trans (.trans x y) (.trans z w),
   .trans (.trans x (.trans y z)) w,
   .trans x (.trans (.trans y z) w),
   .trans x (.trans y (.trans z w))]

/-- The five corners are pairwise different expressions. -/
theorem pentagonCorners_nodup : pentagonCorners.Nodup := by decide

/-- Each edge of the pentagon is one rewrite step: two steps on the short side
and three on the long side. -/
theorem pentagon_edges (x y z w : Expr) :
    (Nonempty (CStep (.trans (.trans (.trans x y) z) w)
        (.trans (.trans x y) (.trans z w))) ∧
      Nonempty (CStep (.trans (.trans x y) (.trans z w))
        (.trans x (.trans y (.trans z w))))) ∧
    (Nonempty (CStep (.trans (.trans (.trans x y) z) w)
        (.trans (.trans x (.trans y z)) w)) ∧
      Nonempty (CStep (.trans (.trans x (.trans y z)) w)
        (.trans x (.trans (.trans y z) w))) ∧
      Nonempty (CStep (.trans x (.trans (.trans y z) w))
        (.trans x (.trans y (.trans z w))))) :=
  ⟨⟨⟨.trans_assoc _ _ _⟩, ⟨.trans_assoc _ _ _⟩⟩,
    ⟨.trans_congr_left _ (.trans_assoc _ _ _)⟩, ⟨.trans_assoc _ _ _⟩,
    ⟨.trans_congr_right _ (.trans_assoc _ _ _)⟩⟩

/-- Every corner of the pentagon has the reduced word `0, 1, 2, 3`. -/
theorem pentagonCorners_word :
    ∀ e ∈ pentagonCorners, toRW e = [Gen.pos 0, Gen.pos 1, Gen.pos 2, Gen.pos 3] := by
  decide

/-- The words computed at the two ends of the pentagon, as a path. -/
noncomputable def pentagonWordPath :
    ComputationalPaths.Path
      (toRW (.trans (.trans (.trans (.atom 0) (.atom 1)) (.atom 2)) (.atom 3)))
      (toRW (.trans (.atom 0) (.trans (.atom 1) (.trans (.atom 2) (.atom 3))))) :=
  ComputationalPaths.Path.stepChain (by decide)

/-- The order of the factors matters: exchanging two atoms changes the word. -/
theorem exchanged_factors_word_ne :
    toRW (.trans (.atom 0) (.atom 1)) ≠ toRW (.trans (.atom 1) (.atom 0)) := by
  decide

/-- The triangle: the direct edge and the detour through the associator both end
at `x · y`, and the middle corner is a different expression from the start. -/
theorem triangle_edges (x y : Expr) :
    Nonempty (CStep (.trans (.trans x .refl) y) (.trans x y)) ∧
      Nonempty (CStep (.trans (.trans x .refl) y) (.trans x (.trans .refl y))) ∧
      Nonempty (CStep (.trans x (.trans .refl y)) (.trans x y)) ∧
      Expr.trans (.trans x .refl) y ≠ .trans x (.trans .refl y) := by
  refine ⟨⟨.trans_congr_left _ (.trans_refl_right _)⟩, ⟨.trans_assoc _ _ _⟩,
    ⟨.trans_congr_right _ (.trans_refl_left _)⟩, fun h => ?_⟩
  injection h with h₁ _
  have := _root_.congrArg Expr.size h₁
  simp at this
  omega

end Rewriting

end ComputationalPaths.Path.OmegaGroupoidCompPaths
