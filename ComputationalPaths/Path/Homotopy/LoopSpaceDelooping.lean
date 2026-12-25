/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.CompPath.DeloopingConstruction
import ComputationalPaths.Path.Rewrite.SimpleEquiv
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# The bijection between the loop classes of `BG` and `G`

For a strict group `G`, this module wraps the equivalence `piOneBG ≃ G` from
`DeloopingConstruction` into a `PathSimpleEquiv`, with inverse laws given as `Path`s.

`piOneBG` is the quotient of formal loop expressions, labelled by elements of `G`, by
their value in `G`.  This is a bijection for one group at a time, not an adjunction: no
loop or delooping functor, no pointed maps and no naturality appear here.  The names
`loopDeloopAdjunction`, `unit` and `counit` refer to the bijection and its two
directions.

## Key Results

- `loopDeloopAdjunction`: Path-based equivalence `piOneBG ≃ G`
- `unit`, `counit`: the maps `G → piOneBG` and `piOneBG → G`, inverse to each other

## References

- HoTT Book, Chapter 6 (classifying spaces)
- `DeloopingConstruction` for the underlying equivalence
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace LoopSpaceDelooping

open Algebra
open CompPath

universe u v

/-! ## The bijection -/

noncomputable section

/-- Path-based equivalence structure (inverse laws witnessed by `Path`). -/
structure PathSimpleEquiv (α : Type u) (β : Type v) where
  /-- Forward map. -/
  toFun : α → β
  /-- Inverse map. -/
  invFun : β → α
  /-- Inverse after forward map is the identity, as a `Path`. -/
  left_inv : ∀ x : α, Path (invFun (toFun x)) x
  /-- Forward after inverse map is the identity, as a `Path`. -/
  right_inv : ∀ y : β, Path (toFun (invFun y)) y

/-- Convert a `SimpleEquiv` into a `PathSimpleEquiv`. -/
noncomputable def simpleEquivToPathSimpleEquiv {α : Type u} {β : Type v} (e : SimpleEquiv α β) :
    PathSimpleEquiv α β :=
  { toFun := e.toFun
    invFun := e.invFun
    left_inv := fun x => Path.stepChain (e.left_inv x)
    right_inv := fun y => Path.stepChain (e.right_inv y) }

/-- The bijection `piOneBG ≃ G`, with inverse laws as `Path`s.  Despite the name, it is not
an adjunction. -/
noncomputable def loopDeloopAdjunction {G : Type u} (S : StrictGroup G) :
    PathSimpleEquiv (piOneBG (S := S)) G :=
  simpleEquivToPathSimpleEquiv (piOneBGEquiv (S := S))

/-- The map `G → piOneBG` of the bijection `loopDeloopAdjunction`. -/
noncomputable def unit {G : Type u} (S : StrictGroup G) : G → piOneBG (S := S) :=
  (loopDeloopAdjunction (S := S)).invFun

/-- The map `piOneBG → G` of the bijection `loopDeloopAdjunction`. -/
noncomputable def counit {G : Type u} (S : StrictGroup G) : piOneBG (S := S) → G :=
  (loopDeloopAdjunction (S := S)).toFun

end

end LoopSpaceDelooping
end Homotopy
end Path
end ComputationalPaths
