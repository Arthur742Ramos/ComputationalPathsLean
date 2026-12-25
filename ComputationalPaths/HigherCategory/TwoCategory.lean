/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.HigherCategory.Bicategory

/-!
# The 2-category of paths and derivations

This module builds a path-based 2-category interface on top of
`HigherCategory.Bicategory`, keeping coherence data as explicit derivations.
-/

namespace ComputationalPaths
namespace HigherCategory
namespace TwoCategory

open Path
open Path.OmegaGroupoid

universe u

variable {A : Type u}
variable {a b c d e : A}

/-- 1-cells in the path 2-category. -/
abbrev Hom (x y : A) : Type u := Path x y

/-- 2-cells in the path 2-category. -/
abbrev TwoCell {x y : A} (f g : Hom x y) : Type (u + 2) := Derivation₂ f g

/-- 3-cells in the path 2-category. -/
abbrev ThreeCell {x y : A} {f g : Hom x y} (α β : TwoCell f g) : Type (u + 2) := Derivation₃ α β

/-- Identity 2-cell. -/
noncomputable def id₂ (f : Hom a b) : TwoCell f f := Derivation₂.refl f

/-- Vertical composition of 2-cells. -/
noncomputable def vcomp {f g h : Hom a b} (α : TwoCell f g) (β : TwoCell g h) : TwoCell f h :=
  Derivation₂.vcomp α β

/-- Left whiskering of a 2-cell. -/
noncomputable def whiskerLeft (f : Hom a b) {g h : Hom b c} (α : TwoCell g h) :
    TwoCell (Path.trans f g) (Path.trans f h) :=
  OmegaGroupoid.whiskerLeft f α

/-- Right whiskering of a 2-cell. -/
noncomputable def whiskerRight {f g : Hom a b} (α : TwoCell f g) (h : Hom b c) :
    TwoCell (Path.trans f h) (Path.trans g h) :=
  OmegaGroupoid.whiskerRight α h

/-- Horizontal composition of 2-cells. -/
noncomputable def hcomp {f f' : Hom a b} {g g' : Hom b c}
    (α : TwoCell f f') (β : TwoCell g g') :
    TwoCell (Path.trans f g) (Path.trans f' g') :=
  OmegaGroupoid.hcomp α β

/-- Interchange as a computational 3-cell (Godement law). -/
noncomputable def interchangeIdentity {f f' : Hom a b} {g g' : Hom b c}
    (α : TwoCell f f') (β : TwoCell g g') :
    ThreeCell
      (Derivation₂.vcomp (whiskerRight α g) (whiskerLeft f' β))
      (Derivation₂.vcomp (whiskerLeft f β) (whiskerRight α g')) :=
  Derivation₃.step (MetaStep₃.interchange α β)

/-- Pentagon identity inherited as a computational 3-cell. -/
noncomputable def pentagonIdentity (f : Hom a b) (g : Hom b c) (h : Hom c d) (k : Hom d e) :
    ThreeCell (Bicategory.pentagonLeftPath f g h k) (Bicategory.pentagonRightPath f g h k) :=
  Bicategory.pentagonIdentity f g h k

/-- Triangle identity inherited as a computational 3-cell. -/
noncomputable def triangleIdentity (f : Hom a b) (g : Hom b c) :
    ThreeCell (Bicategory.triangleLeftPath f g) (Bicategory.triangleRightPath f g) :=
  Bicategory.triangleIdentity f g

theorem hom_eq_path (x y : A) : Hom x y = Path x y := by
  rfl

theorem twoCell_eq_derivation2 {x y : A} (f g : Hom x y) :
    TwoCell f g = Derivation₂ f g := by
  rfl

theorem threeCell_eq_derivation3 {x y : A} {f g : Hom x y} (α β : TwoCell f g) :
    ThreeCell α β = Derivation₃ α β := by
  rfl

theorem id₂_eq_refl (f : Hom a b) : id₂ f = Derivation₂.refl f := by
  rfl

theorem vcomp_eq_derivation {f g h : Hom a b} (α : TwoCell f g) (β : TwoCell g h) :
    vcomp α β = Derivation₂.vcomp α β := by
  rfl

theorem whiskerLeft_eq_omega (f : Hom a b) {g h : Hom b c} (α : TwoCell g h) :
    whiskerLeft f α = OmegaGroupoid.whiskerLeft f α := by
  rfl

theorem whiskerRight_eq_omega {f g : Hom a b} (α : TwoCell f g) (h : Hom b c) :
    whiskerRight α h = OmegaGroupoid.whiskerRight α h := by
  rfl

theorem hcomp_eq_omega {f f' : Hom a b} {g g' : Hom b c}
    (α : TwoCell f f') (β : TwoCell g g') :
    hcomp α β = OmegaGroupoid.hcomp α β := by
  rfl

theorem interchangeIdentity_eq_step {f f' : Hom a b} {g g' : Hom b c}
    (α : TwoCell f f') (β : TwoCell g g') :
    interchangeIdentity α β = Derivation₃.step (MetaStep₃.interchange α β) := by
  rfl

theorem pentagonIdentity_eq_bicategory (f : Hom a b) (g : Hom b c) (h : Hom c d) (k : Hom d e) :
    pentagonIdentity f g h k = Bicategory.pentagonIdentity f g h k := by
  rfl

theorem triangleIdentity_eq_bicategory (f : Hom a b) (g : Hom b c) :
    triangleIdentity f g = Bicategory.triangleIdentity f g := by
  rfl

theorem vcomp_id₂_left_explicit {f g : Hom a b} (α : TwoCell f g) :
    vcomp (id₂ f) α = Derivation₂.vcomp (Derivation₂.refl f) α := by
  rfl

theorem vcomp_id₂_right_explicit {f g : Hom a b} (α : TwoCell f g) :
    vcomp α (id₂ g) = Derivation₂.vcomp α (Derivation₂.refl g) := by
  rfl

theorem hcomp_id₂_components (f : Hom a b) (g : Hom b c) :
    hcomp (id₂ f) (id₂ g) =
      OmegaGroupoid.hcomp (Derivation₂.refl f) (Derivation₂.refl g) := by
  rfl

/-! ## The structure is weak

The unit and associativity laws of vertical composition hold up to a 3-cell.
None of them is an equality of derivations. -/

/-- The left unit law, as a 3-cell. -/
noncomputable def vcompLeftUnit {f g : Hom a b} (α : TwoCell f g) :
    ThreeCell (vcomp (id₂ f) α) α :=
  Derivation₃.step (MetaStep₃.vcomp_refl_left α)

/-- The right unit law, as a 3-cell. -/
noncomputable def vcompRightUnit {f g : Hom a b} (α : TwoCell f g) :
    ThreeCell (vcomp α (id₂ g)) α :=
  Derivation₃.step (MetaStep₃.vcomp_refl_right α)

/-- The associativity law, as a 3-cell. -/
noncomputable def vcompAssoc {f g h k : Hom a b} (α : TwoCell f g) (β : TwoCell g h)
    (γ : TwoCell h k) : ThreeCell (vcomp (vcomp α β) γ) (vcomp α (vcomp β γ)) :=
  Derivation₃.step (MetaStep₃.vcomp_assoc α β γ)

/-- Composing with an identity on the left gives a different derivation. -/
theorem vcomp_id₂_left_ne {f g : Hom a b} (α : TwoCell f g) : vcomp (id₂ f) α ≠ α := by
  intro h
  have h' := _root_.congrArg Derivation₂.depth h
  simp only [vcomp, id₂, Derivation₂.depth] at h'
  omega

/-- Composing with an identity on the right gives a different derivation. -/
theorem vcomp_id₂_right_ne {f g : Hom a b} (α : TwoCell f g) : vcomp α (id₂ g) ≠ α := by
  intro h
  have h' := _root_.congrArg Derivation₂.depth h
  simp only [vcomp, id₂, Derivation₂.depth] at h'
  omega

/-- The depth of the first factor of a composite, and zero for other derivations. -/
noncomputable def firstDepth {f g : Hom a b} : TwoCell f g → Nat
  | .vcomp α _ => α.depth
  | .refl _ => 0
  | .step _ => 0
  | .inv _ => 0

/-- The two ways of bracketing three derivations are always different. -/
theorem vcomp_assoc_ne {f g h k : Hom a b} (α : TwoCell f g) (β : TwoCell g h)
    (γ : TwoCell h k) : vcomp (vcomp α β) γ ≠ vcomp α (vcomp β γ) := by
  intro e
  have e' := _root_.congrArg firstDepth e
  simp only [vcomp, firstDepth, Derivation₂.depth] at e'
  omega

/-- Whiskering is strict on identities. -/
noncomputable def whiskerLeftId (f : Hom a b) (g : Hom b c) :
    Path (whiskerLeft f (id₂ g)) (id₂ (Path.trans f g)) :=
  Path.stepChain rfl

/-- Whiskering is strict on composites. -/
noncomputable def whiskerLeftVcomp (f : Hom a b) {g h k : Hom b c} (α : TwoCell g h)
    (β : TwoCell h k) :
    Path (whiskerLeft f (vcomp α β)) (vcomp (whiskerLeft f α) (whiskerLeft f β)) :=
  Path.stepChain rfl

/-- The horizontal composite of two identities is not the identity. -/
theorem hcomp_id₂_ne (f : Hom a b) (g : Hom b c) :
    hcomp (id₂ f) (id₂ g) ≠ id₂ (Path.trans f g) := by
  intro h
  have h' := _root_.congrArg Derivation₂.depth h
  simp only [hcomp, OmegaGroupoid.hcomp, id₂, Derivation₂.depth] at h'
  omega

end TwoCategory
end HigherCategory
end ComputationalPaths
