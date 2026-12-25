/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.OmegaGroupoid
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Higher Path Operations

This module records higher categorical operations for derivation-level 2-cells,
including Godement interchange, naturality squares for associator/unitors, and
the pentagon/triangle coherences at the 3-cell level.

## Key Results

- `godementInterchange`: Godement interchange for derivation-level 2-cells
- `associatorNatural`, `leftUnitorNatural`, `rightUnitorNatural`: naturality squares
- `associator_sides_ne`, `leftUnitor_sides_ne`, `rightUnitor_sides_ne`: the two
  sides of each square are different 2-cells when the first one is a single step,
  so the 3-cells that fill the squares are needed
- `pentagonIdentity`, `triangleIdentity`: 3-cell pentagon/triangle identities
-/

namespace ComputationalPaths
namespace Path
namespace HigherPathOperations

open OmegaGroupoid

universe u

variable {A : Type u}
variable {a b c d e : A}

/-! ## Godement Interchange -/

/-- Godement interchange for derivation-level 2-cells. -/
noncomputable def godementInterchange {f f' : Path a b} {g g' : Path b c}
    (alpha : Derivation₂ f f') (beta : Derivation₂ g g') :
    Derivation₃
      (Derivation₂.vcomp (OmegaGroupoid.whiskerRight alpha g) (OmegaGroupoid.whiskerLeft f' beta))
      (Derivation₂.vcomp (OmegaGroupoid.whiskerLeft f beta)
      (OmegaGroupoid.whiskerRight alpha g')) :=
  Derivation₃.step (MetaStep₃.interchange alpha beta)

/-! ## Naturality Squares -/

/-- Naturality of the associator at the 3-cell level. -/
noncomputable def associatorNatural {f f' : Path a b} {g g' : Path b c} {h h' : Path c d}
    (alpha : Derivation₂ f f') (beta : Derivation₂ g g') (gamma : Derivation₂ h h') :
    Derivation₃
      (Derivation₂.vcomp (OmegaGroupoid.hcomp (OmegaGroupoid.hcomp alpha beta) gamma)
      (associator f' g' h'))
      (Derivation₂.vcomp (associator f g h)
      (OmegaGroupoid.hcomp alpha (OmegaGroupoid.hcomp beta gamma))) :=
  contractibility₃ _ _

/-- Naturality of the left unitor at the 3-cell level. -/
noncomputable def leftUnitorNatural {f g : Path a b} (alpha : Derivation₂ f g) :
    Derivation₃
      (Derivation₂.vcomp
        (OmegaGroupoid.hcomp (Derivation₂.refl (Path.refl a)) alpha) (leftUnitor g))
      (Derivation₂.vcomp (leftUnitor f) alpha) :=
  contractibility₃ _ _

/-- Naturality of the right unitor at the 3-cell level. -/
noncomputable def rightUnitorNatural {f g : Path a b} (alpha : Derivation₂ f g) :
    Derivation₃
      (Derivation₂.vcomp
        (OmegaGroupoid.hcomp alpha (Derivation₂.refl (Path.refl b))) (rightUnitor g))
      (Derivation₂.vcomp (rightUnitor f) alpha) :=
  contractibility₃ _ _

/-! ## The squares do not commute on the nose

The 3-cells above fill squares whose two sides are 2-cells with the same ends.
The sides start with different rewrites, so they are different 2-cells. -/

/-- The rule of a rewrite: a congruence on the left or right factor, a unit law,
associativity, or another rule. -/
noncomputable def ruleOf {p q : Path a b} : Step p q → Nat
  | .trans_congr_left _ _ => 0
  | .trans_congr_right _ _ => 1
  | .trans_refl_left _ => 2
  | .trans_refl_right _ => 3
  | .trans_assoc _ _ _ => 4
  | _ => 5

/-- The rules of a 2-cell in the order in which its rewrites are used.  As in
`OmegaGroupoid.flatten`, an inverse uses them in reverse order. -/
noncomputable def rules {p q : Path a b} : Derivation₂ p q → List Nat
  | .refl _ => []
  | .step s => [ruleOf s]
  | .inv d => (rules d).reverse
  | .vcomp x y => rules x ++ rules y

/-- The rule used by the first rewrite of a 2-cell. -/
noncomputable def firstRule {p q : Path a b} (d : Derivation₂ p q) : Option Nat :=
  (rules d).head?

/-- An inverse starts with the last rule: removing a left unit and then a right
unit, inverted, starts with the right unit rule. -/
theorem firstRule_inv (p : Path a b) :
    firstRule (.inv (.vcomp
      (.step (Step.trans_refl_left (Path.trans p (Path.refl b))))
      (.step (Step.trans_refl_right p)))) = some 3 := rfl

/-- The two sides of the associator square are different when `alpha` is one step. -/
theorem associator_sides_ne {f f' : Path a b} {g g' : Path b c} {h h' : Path c d}
    (s : Step f f') (beta : Derivation₂ g g') (gamma : Derivation₂ h h') :
    Derivation₂.vcomp (OmegaGroupoid.hcomp (OmegaGroupoid.hcomp (.step s) beta) gamma)
        (associator f' g' h') ≠
      Derivation₂.vcomp (associator f g h)
        (OmegaGroupoid.hcomp (.step s) (OmegaGroupoid.hcomp beta gamma)) := by
  intro H
  have h' : some 0 = some 4 := _root_.congrArg firstRule H
  exact absurd h' (by decide)

/-- The two sides of the left unitor square are different when `alpha` is one step. -/
theorem leftUnitor_sides_ne {f g : Path a b} (s : Step f g) :
    Derivation₂.vcomp
        (OmegaGroupoid.hcomp (Derivation₂.refl (Path.refl a)) (.step s)) (leftUnitor g) ≠
      Derivation₂.vcomp (leftUnitor f) (.step s) := by
  intro H
  have h' : some 1 = some 2 := _root_.congrArg firstRule H
  exact absurd h' (by decide)

/-- The two sides of the right unitor square are different when `alpha` is one step. -/
theorem rightUnitor_sides_ne {f g : Path a b} (s : Step f g) :
    Derivation₂.vcomp
        (OmegaGroupoid.hcomp (.step s) (Derivation₂.refl (Path.refl b))) (rightUnitor g) ≠
      Derivation₂.vcomp (rightUnitor f) (.step s) := by
  intro H
  have h' : some 0 = some 3 := _root_.congrArg firstRule H
  exact absurd h' (by decide)

/-! ## Pentagon and Triangle Coherence -/

/-- Pentagon identity for associators as a 3-cell. -/
noncomputable def pentagonIdentity (f : Path a b) (g : Path b c) (h : Path c d) (k : Path d e) :
    Derivation₃ (pentagonLeft f g h k) (pentagonRight f g h k) :=
  pentagonCoherence f g h k

/-- Triangle identity for unitors as a 3-cell. -/
noncomputable def triangleIdentity (f : Path a b) (g : Path b c) :
    Derivation₃ (triangleLeft f g) (triangleRight f g) :=
  triangleCoherence f g

end HigherPathOperations
end Path
end ComputationalPaths
