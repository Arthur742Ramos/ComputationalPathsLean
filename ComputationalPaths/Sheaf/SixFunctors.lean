/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Order.Basic
import Mathlib.Order.Lattice
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Lattice

/-!
# Six operations for subsets

The six operations are pullback, pushforward, tensor product, internal hom, and the
exceptional pushforward and pullback. Here they act on two partial orders, so isomorphisms
are equalities and adjunctions are equivalences between inequalities.

The example is a map between two sets, with the subsets as objects: the exceptional
pushforward is the image, and the pushforward contains the points whose whole fibre is in
the subset.

## Key Results

- `trianglePath` and `shriekTrianglePath`: the triangle identities
- `homFormulaPath`: `Hom (f_! a, b) = f_* Hom (a, f^! b)`, from the projection formula
- `subsets`: the example
- `pushforward_no_projection`: the projection formula fails for the pushforward `f_*`

## References

- Kashiwara and Schapira, "Sheaves on Manifolds", Chapters 2 and 3
-/

namespace ComputationalPaths
namespace Sheaf
namespace SixFunctors

open Path

universe u v

/-- The six operations for a map from `X` to `Y`, on partial orders of objects over `X` and `Y`. -/
structure SixFunctorData (ObjX : Type u) (ObjY : Type v) [PartialOrder ObjX]
    [PartialOrder ObjY] where
  pullback : ObjY → ObjX
  pushforward : ObjX → ObjY
  exceptionalPushforward : ObjX → ObjY
  exceptionalPullback : ObjY → ObjX
  tensorX : ObjX → ObjX → ObjX
  tensorY : ObjY → ObjY → ObjY
  internalHomX : ObjX → ObjX → ObjX
  internalHomY : ObjY → ObjY → ObjY
  /-- Pullback is left adjoint to pushforward. -/
  adjunction : ∀ b a, pullback b ≤ a ↔ b ≤ pushforward a
  /-- The exceptional pushforward is left adjoint to the exceptional pullback. -/
  shriekAdjunction : ∀ a b, exceptionalPushforward a ≤ b ↔ a ≤ exceptionalPullback b
  homAdjunctionX : ∀ c a b, tensorX c a ≤ b ↔ c ≤ internalHomX a b
  homAdjunctionY : ∀ c a b, tensorY c a ≤ b ↔ c ≤ internalHomY a b
  /-- The projection formula. -/
  projectionPath : ∀ b a, Path (exceptionalPushforward (tensorX (pullback b) a))
    (tensorY b (exceptionalPushforward a))

namespace SixFunctorData

variable {ObjX : Type u} {ObjY : Type v} [PartialOrder ObjX] [PartialOrder ObjY]
  (F : SixFunctorData ObjX ObjY)

/-- The triangle identity for pullback and pushforward. -/
noncomputable def trianglePath (b : ObjY) :
    Path (F.pullback (F.pushforward (F.pullback b))) (F.pullback b) :=
  Path.stepChain (le_antisymm ((F.adjunction _ _).2 le_rfl)
    ((F.adjunction _ _).2 (((F.adjunction _ _).1 le_rfl).trans
      ((F.adjunction _ _).1 le_rfl))))

/-- The triangle identity for the exceptional operations. -/
noncomputable def shriekTrianglePath (a : ObjX) :
    Path (F.exceptionalPushforward (F.exceptionalPullback (F.exceptionalPushforward a)))
      (F.exceptionalPushforward a) :=
  Path.stepChain (le_antisymm ((F.shriekAdjunction _ _).2 le_rfl)
    ((F.shriekAdjunction _ _).2 (((F.shriekAdjunction _ _).1 le_rfl).trans
      ((F.shriekAdjunction _ _).1 le_rfl))))

/-- The exceptional pushforward moves out of the internal hom. -/
noncomputable def homFormulaPath (a : ObjX) (b : ObjY) :
    Path (F.internalHomY (F.exceptionalPushforward a) b)
      (F.pushforward (F.internalHomX a (F.exceptionalPullback b))) :=
  Path.stepChain (eq_of_forall_le_iff fun c => by
    rw [← F.homAdjunctionY, ← (F.projectionPath c a).toEq, F.shriekAdjunction, F.homAdjunctionX,
      F.adjunction])

end SixFunctorData

/-! ## Subsets -/

variable {X : Type u} {Y : Type v}

/-- The points whose whole fibre is in the subset. -/
def fibrewise (f : X → Y) (a : Set X) : Set Y := { y | ∀ x, f x = y → x ∈ a }

/-- The operations on subsets for a map between sets. -/
noncomputable def subsets (f : X → Y) : SixFunctorData (Set X) (Set Y) where
  pullback := fun b => f ⁻¹' b
  pushforward := fibrewise f
  exceptionalPushforward := fun a => f '' a
  exceptionalPullback := fun b => f ⁻¹' b
  tensorX := fun a b => a ∩ b
  tensorY := fun a b => a ∩ b
  internalHomX := fun a b => { x | x ∈ a → x ∈ b }
  internalHomY := fun a b => { x | x ∈ a → x ∈ b }
  adjunction := fun _ _ =>
    ⟨fun h _ hy _ hx => h (show f _ ∈ _ from hx ▸ hy), fun h x hx => h hx x rfl⟩
  shriekAdjunction := fun _ _ => Set.image_subset_iff
  homAdjunctionX := fun _ _ _ => ⟨fun h _ hc ha => h ⟨hc, ha⟩, fun h _ hx => h hx.1 hx.2⟩
  homAdjunctionY := fun _ _ _ => ⟨fun h _ hc ha => h ⟨hc, ha⟩, fun h _ hx => h hx.1 hx.2⟩
  projectionPath := fun b a => Path.stepChain (Set.ext fun y =>
    ⟨fun ⟨x, hx, h⟩ => ⟨h ▸ hx.1, x, hx.2, h⟩, fun ⟨hy, x, hx, h⟩ => ⟨x, ⟨by
      show f x ∈ b
      rw [h]
      exact hy, hx⟩, h⟩⟩)

/-- The projection formula fails for the pushforward: a point with an empty fibre is in every
pushforward, but not in every subset. -/
theorem pushforward_no_projection : ¬ ∀ (f : Empty → Unit) (b : Set Unit) (a : Set Empty),
    fibrewise f (f ⁻¹' b ∩ a) = b ∩ fibrewise f a := by
  intro h
  have h1 : () ∈ fibrewise (fun _ : Empty => ()) ((fun _ => ()) ⁻¹' (∅ : Set Unit) ∩ ∅) :=
    fun x => nomatch x
  rw [h] at h1
  exact h1.1

end SixFunctors
end Sheaf
end ComputationalPaths
