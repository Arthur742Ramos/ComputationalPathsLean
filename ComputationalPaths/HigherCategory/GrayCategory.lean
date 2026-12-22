/-
# Gray-category coherence via computational paths

This module packages Gray-style coherence data by treating 3-cells as primitive
computational witnesses and 4-cells as higher contractions between them.

The contraction 4-cells are instances of the constructor
`MetaStep₄.diamond_filler`, which connects any two parallel 3-cells, so their
existence proves nothing about the pentagon or the triangle.  What separates a
Gray category from a strict 3-category is that interchange holds only up to an
invertible 3-cell.  `interchanger` gives that 3-cell, and
`interchanger_ends_ne` shows that its two ends are different 2-cells.
-/

import ComputationalPaths.HigherCategory.TwoCategory
import ComputationalPaths.Coherence.InterchangeLaw
import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths
namespace HigherCategory
namespace GrayCategory

open Path
open Path.OmegaGroupoid

universe u

variable {A : Type u}
variable {a b c d e : A}

/-- 1-cells in the Gray-category scaffold. -/
abbrev Hom (x y : A) : Type u := Path x y

/-- 2-cells in the Gray-category scaffold. -/
abbrev TwoCell {x y : A} (f g : Hom x y) : Type (u + 2) := Derivation₂ f g

/-- 3-cells in the Gray-category scaffold. -/
abbrev ThreeCell {x y : A} {f g : Hom x y} (α β : TwoCell f g) : Type (u + 2) := Derivation₃ α β

/-- 4-cells in the Gray-category scaffold. -/
abbrev FourCell {x y : A} {f g : Hom x y} {α β : TwoCell f g}
    (m₁ m₂ : ThreeCell α β) : Type (u + 2) := Derivation₄ m₁ m₂

/-- Pentagon 3-cell from the underlying bicategorical coherence. -/
noncomputable def pentagon3 (f : Hom a b) (g : Hom b c) (h : Hom c d) (k : Hom d e) :
    ThreeCell (Bicategory.pentagonLeftPath f g h k) (Bicategory.pentagonRightPath f g h k) :=
  TwoCategory.pentagonIdentity f g h k

/-- Triangle 3-cell from the underlying bicategorical coherence. -/
noncomputable def triangle3 (f : Hom a b) (g : Hom b c) :
    ThreeCell (Bicategory.triangleLeftPath f g) (Bicategory.triangleRightPath f g) :=
  TwoCategory.triangleIdentity f g

/-- Any pentagon 3-cell contracts to the canonical one by a computational 4-cell. -/
noncomputable def pentagonContraction (f : Hom a b) (g : Hom b c) (h : Hom c d) (k : Hom d e)
    (piCell : ThreeCell (Bicategory.pentagonLeftPath f g h k)
      (Bicategory.pentagonRightPath f g h k)) :
    FourCell (pentagon3 f g h k) piCell :=
  contractibility₄ (pentagon3 f g h k) piCell

/-- Any triangle 3-cell contracts to the canonical one by a computational 4-cell. -/
noncomputable def triangleContraction (f : Hom a b) (g : Hom b c)
    (tau : ThreeCell (Bicategory.triangleLeftPath f g) (Bicategory.triangleRightPath f g)) :
    FourCell (triangle3 f g) tau :=
  contractibility₄ (triangle3 f g) tau

/-! ## The interchanger -/

/-- The interchanger: rewriting the left factor first, or the right factor first. -/
noncomputable def interchanger {f f' : Hom a b} {g g' : Hom b c}
    (α : TwoCell f f') (β : TwoCell g g') :
    ThreeCell (Derivation₂.vcomp (whiskerRight α g) (whiskerLeft f' β))
      (Derivation₂.vcomp (whiskerLeft f β) (whiskerRight α g')) :=
  .step (.interchange α β)

/-- **Interchange is not strict**: for a step on each factor, the two ends of the
interchanger are different 2-cells. -/
theorem interchanger_ends_ne {f f' : Hom a b} {g g' : Hom b c}
    (s : Path.Step f f') (t : Path.Step g g') :
    Derivation₂.vcomp (whiskerRight (.step s) g) (whiskerLeft f' (.step t)) ≠
      Derivation₂.vcomp (whiskerLeft f (.step t)) (whiskerRight (.step s) g') :=
  Coherence.Interchange.whisker_orders_ne s t

end GrayCategory

-- ============================================================
-- SECTION Arithmetic paths on Nat
-- ============================================================
-- Paths between sums of natural numbers.  They do not concern Gray categories;
-- the result with content in this file is `interchanger_ends_ne` above.

/-- Associativity rewrite `(a + b) + c ⤳ a + (b + c)`: one genuine step. -/
noncomputable def higherCategoryGrayCategoryAssoc (a b c : Nat) : Path ((a + b) + c) (a + (b + c)) :=
  Path.ofEq (Nat.add_assoc a b c)

/-- Commutativity rewrite `a + b ⤳ b + a`: one genuine step. -/
noncomputable def higherCategoryGrayCategoryComm (a b : Nat) : Path (a + b) (b + a) :=
  Path.ofEq (Nat.add_comm a b)

/-- Inner commutativity `a + (b + c) ⤳ a + (c + b)` via congruence in the
    right argument (`_root_.congrArg`, since `congrArg` here is `Path.congrArg`). -/
noncomputable def higherCategoryGrayCategoryInner (a b c : Nat) : Path (a + (b + c)) (a + (c + b)) :=
  Path.ofEq (_root_.congrArg (fun t => a + t) (Nat.add_comm b c))

/-- A two-step path: reassociate, then commute the inner pair. -/
noncomputable def higherCategoryGrayCategoryTwoStep (a b c : Nat) : Path ((a + b) + c) (a + (c + b)) :=
  Path.trans (higherCategoryGrayCategoryAssoc a b c) (higherCategoryGrayCategoryInner a b c)

/-- The two-step path composed with its inverse cancels to the reflexive path,
    by the `trans_symm` rule. -/
noncomputable def higherCategoryGrayCategoryCancel (a b c : Nat) :
    Path.RwEq (Path.trans (higherCategoryGrayCategoryTwoStep a b c) (Path.symm (higherCategoryGrayCategoryTwoStep a b c)))
      (Path.refl ((a + b) + c)) :=
  Path.rweq_cmpA_inv_right (higherCategoryGrayCategoryTwoStep a b c)

/-- Associativity of composition (`trans_assoc`, the `tt` rewrite) on any three
    composable paths. -/
noncomputable def higherCategoryGrayCategoryAssocCoh {α : Type} {a b c d : α}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    Path.RwEq (Path.trans (Path.trans p q) r) (Path.trans p (Path.trans q r)) :=
  Path.rweq_tt p q r
end HigherCategory
end ComputationalPaths
