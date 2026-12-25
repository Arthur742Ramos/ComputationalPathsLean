/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Weak groupoid operations on paths

In `WeakLayer`, `id`, `comp` and `inv` are `refl`, `trans` and `symm`, and `assoc`,
`id_left`, `id_right`, `inv_left` and `inv_right` are `RwEq` witnesses of the
groupoid laws.  `Cell1`, `Cell2` and `Cell3` iterate `Path`.  The `..._toEq`
theorems (pentagon, triangle, inverse-unit) compare only the underlying equality
proofs, so they hold by proof irrelevance and are not coherences between the
`RwEq` derivations.
-/

namespace ComputationalPaths
namespace OmegaGroupoid

open ComputationalPaths
open ComputationalPaths.Path

universe u

namespace WeakLayer

variable {X : Type u}

/-- The cells of a type: its computational paths. -/
abbrev Cell (x y : X) : Type u := Path x y

/-- The identity cell. -/
@[simp] noncomputable def id (x : X) : Cell x x := Path.refl x

/-- Composition of cells. -/
@[simp] noncomputable def comp {x y z : X} (p : Cell x y) (q : Cell y z) : Cell x z :=
  Path.trans p q

/-- The inverse of a cell. -/
@[simp] noncomputable def inv {x y : X} (p : Cell x y) : Cell y x :=
  Path.symm p

/-- Composition is associative, up to rewrite equivalence. -/
noncomputable def assoc {x y z w : X} (p : Cell x y) (q : Cell y z) (r : Cell z w) :
    RwEq (comp (comp p q) r) (comp p (comp q r)) :=
  rweq_tt p q r

/-- The identity is a left unit, up to rewrite equivalence. -/
noncomputable def id_left {x y : X} (p : Cell x y) :
    RwEq (comp (id x) p) p :=
  rweq_cmpA_refl_left p

/-- The identity is a right unit, up to rewrite equivalence. -/
noncomputable def id_right {x y : X} (p : Cell x y) :
    RwEq (comp p (id y)) p :=
  rweq_cmpA_refl_right p

/-- The inverse followed by the cell is the identity, up to rewrite equivalence. -/
noncomputable def inv_left {x y : X} (p : Cell x y) :
    RwEq (comp (inv p) p) (id y) :=
  rweq_cmpA_inv_left p

/-- A cell followed by its inverse is the identity, up to rewrite equivalence. -/
noncomputable def inv_right {x y : X} (p : Cell x y) :
    RwEq (comp p (inv p)) (id x) :=
  rweq_cmpA_inv_right p

/-- Two RwEq witnesses yield the same underlying equality (UIP). -/
theorem coherence_toEq {x y : X} {p q : Cell x y} (h₁ h₂ : RwEq p q) :
    rweq_toEq h₁ = rweq_toEq h₂ := by
  rfl

/-- Pentagon coherence at the toEq level (UIP). -/
theorem pentagonWitness_toEq {x y z w v : X}
    (p : Cell x y) (q : Cell y z) (r : Cell z w) (s : Cell w v) :
    rweq_toEq (RwEq.trans (assoc (comp p q) r s) (assoc p q (comp r s))) =
    rweq_toEq (RwEq.trans
        (rweq_trans_congr_left s (assoc p q r))
        (RwEq.trans (assoc p (comp q r) s)
          (rweq_trans_congr_right p (assoc q r s)))) := by
  rfl

/-- Triangle coherence at the toEq level (UIP). -/
theorem triangleWitness_toEq {x y z : X} (p : Cell x y) (q : Cell y z) :
    rweq_toEq (RwEq.trans (assoc p (id y) q) (rweq_trans_congr_right p (id_left q))) =
    rweq_toEq (rweq_trans_congr_left q (id_right p)) := by
  rfl

/-- Inverse-unit coherence at the toEq level (UIP). -/
theorem inverseUnitWitness_toEq {x y : X} (p : Cell x y) :
    rweq_toEq (RwEq.trans
      (assoc p (inv p) p)
      (RwEq.trans
        (rweq_trans_congr_right p (inv_left p))
        (id_right p))) =
    rweq_toEq (RwEq.trans
        (rweq_trans_congr_left p (inv_right p))
        (id_left p)) := by
  rfl

end WeakLayer

section Levels

variable {A : Type u}

/-- Paths between points. -/
abbrev Cell1 (a b : A) : Type u := WeakLayer.Cell (X := A) a b

/-- Paths between paths. -/
abbrev Cell2 {a b : A} (p q : Cell1 a b) : Type u :=
  WeakLayer.Cell (X := Cell1 a b) p q

/-- Paths between paths between paths. -/
abbrev Cell3 {a b : A} {p q : Cell1 a b} (α β : Cell2 p q) : Type u :=
  WeakLayer.Cell (X := Cell2 p q) α β

/-- Composition of paths is associative, up to rewrite equivalence. -/
noncomputable def level1_groupoid {a b c d : A}
    (p : Cell1 a b) (q : Cell1 b c) (r : Cell1 c d) :
    RwEq (WeakLayer.comp (WeakLayer.comp p q) r)
      (WeakLayer.comp p (WeakLayer.comp q r)) :=
  WeakLayer.assoc p q r

/-- Composition of paths between paths is associative, up to rewrite equivalence. -/
noncomputable def level2_groupoid {a b : A} {p q r s : Cell1 a b}
    (α : Cell2 p q) (β : Cell2 q r) (γ : Cell2 r s) :
    RwEq (WeakLayer.comp (WeakLayer.comp α β) γ)
      (WeakLayer.comp α (WeakLayer.comp β γ)) :=
  WeakLayer.assoc α β γ

/-- Composition of paths one dimension further up is associative, up to rewrite equivalence. -/
noncomputable def level3_groupoid {a b : A} {p q : Cell1 a b} {α β γ δ : Cell2 p q}
    (φ : Cell3 α β) (ψ : Cell3 β γ) (χ : Cell3 γ δ) :
    RwEq (WeakLayer.comp (WeakLayer.comp φ ψ) χ)
      (WeakLayer.comp φ (WeakLayer.comp ψ χ)) :=
  WeakLayer.assoc φ ψ χ

/-- Pentagon at level 1 (toEq-level coherence). -/
theorem level1_pentagon_toEq {a b c d e : A}
    (p : Cell1 a b) (q : Cell1 b c) (r : Cell1 c d) (s : Cell1 d e) :
    rweq_toEq (RwEq.trans (WeakLayer.assoc (WeakLayer.comp p q) r s)
      (WeakLayer.assoc p q (WeakLayer.comp r s))) =
    rweq_toEq (RwEq.trans
        (rweq_trans_congr_left s (WeakLayer.assoc p q r))
        (RwEq.trans (WeakLayer.assoc p (WeakLayer.comp q r) s)
          (rweq_trans_congr_right p (WeakLayer.assoc q r s)))) :=
  WeakLayer.pentagonWitness_toEq p q r s

/-- Triangle at level 1 (toEq-level coherence). -/
theorem level1_triangle_toEq {a b c : A} (p : Cell1 a b) (q : Cell1 b c) :
    rweq_toEq (RwEq.trans (WeakLayer.assoc p (WeakLayer.id b) q)
      (rweq_trans_congr_right p (WeakLayer.id_left q))) =
    rweq_toEq (rweq_trans_congr_left q (WeakLayer.id_right p)) :=
  WeakLayer.triangleWitness_toEq p q

/-- Inverse unit at level 1 (toEq-level coherence). -/
theorem level1_inverse_unit_toEq {a b : A} (p : Cell1 a b) :
    rweq_toEq (RwEq.trans
      (WeakLayer.assoc p (WeakLayer.inv p) p)
      (RwEq.trans
        (rweq_trans_congr_right p (WeakLayer.inv_left p))
        (WeakLayer.id_right p))) =
    rweq_toEq (RwEq.trans
        (rweq_trans_congr_left p (WeakLayer.inv_right p))
        (WeakLayer.id_left p)) :=
  WeakLayer.inverseUnitWitness_toEq p

end Levels

end OmegaGroupoid
end ComputationalPaths
