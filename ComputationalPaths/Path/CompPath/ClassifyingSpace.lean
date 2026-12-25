/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.CompPath.DeloopingConstruction
import ComputationalPaths.Path.Algebra.GroupStructures
import ComputationalPaths.Path.Rewrite.SimpleEquiv
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Classifying space functor for strict groups

This module packages the delooping construction as a functor on groups.  The
type `B G` has one point, so on points `BMap` ignores the homomorphism.  The
group is carried by `piOneBG`, the words in elements of `G` modulo evaluation in
`G`.  So `piOneBGEquiv` is an equivalence between these classes of words and `G`,
and not a computation of the paths of the type `B G`.  The homomorphism acts on
the words, and `piOneBGEquiv_naturality` is about that action.

## Key Results

- `B`: the one-point carrier of the delooping
- `BMap`: the map between two such carriers
- `BMap_id`, `BMap_comp`: functoriality
- `piOneBGEquiv` (imported): loop words modulo evaluation are equivalent to `G`
- `piOneBGEquiv_naturality`: evaluation commutes with homomorphisms

## References

- HoTT Book, Chapter 6 (classifying spaces)
- de Queiroz et al., SAJL 2016 (computational paths)
-/

namespace ComputationalPaths
namespace Path
namespace CompPath

open Algebra

universe u

/-! ## Classifying space functor -/

/-- Classifying space functor on objects (alias of `BG`).  This is a one-point type for every
`G`; the group is only in the loop words `piOneBG`. -/
abbrev B (G : Type u) : Type u := BG G

/-- The map of carriers for a group homomorphism.  It sends the point to the point and doesn't
use the homomorphism, which acts on loop words by `piOneBGMap`. -/
noncomputable def BMap {G H : Type u} {S : StrictGroup G} {T : StrictGroup H}
    (_ : GroupHom G H S T) :
    B G → B H
  | Delooping.base => Delooping.base

/-- Identity homomorphisms act as the identity on classifying spaces. -/
theorem BMap_id {G : Type u} (S : StrictGroup G) :
    BMap (G := G) (H := G) (S := S) (T := S) (GroupHom.id S) = id := by
  funext x
  cases x
  rfl

/-- Composition of homomorphisms maps to composition of classifying space maps. -/
theorem BMap_comp {G H K : Type u} {S : StrictGroup G} {T : StrictGroup H} {U : StrictGroup K}
    (f : GroupHom G H S T) (g : GroupHom H K T U) :
    BMap (G := G) (H := K) (S := S) (T := U) (GroupHom.comp f g) =
      fun x =>
        BMap (G := H) (H := K) (S := T) (T := U) g
          (BMap (G := G) (H := H) (S := S) (T := T) f x) := by
  funext x
  cases x
  rfl

/-! ## Loop words of classifying spaces -/

/-- Naturality of `piOneBGEquiv`: evaluating the image of a class of loop words under `f` is
applying `f` to its value. -/
theorem piOneBGEquiv_naturality {G H : Type u} {S : StrictGroup G} {T : StrictGroup H}
    (f : GroupHom G H S T) (x : piOneBG (S := S)) :
    piOneBGEquiv (S := T) (piOneBGMap (S := S) (T := T) f x) =
      f (piOneBGEquiv (S := S) x) := by
  exact
    (deloopingOmegaEncode_map (S := S) (T := T) f x)

/-- Path witness for naturality of `piOneBGEquiv`. -/
noncomputable def piOneBGEquiv_naturality_path {G H : Type u} {S : StrictGroup G}
    {T : StrictGroup H} (f : GroupHom G H S T) (x : piOneBG (S := S)) :
    Path (piOneBGEquiv (S := T) (piOneBGMap (S := S) (T := T) f x))
      (f (piOneBGEquiv (S := S) x)) :=
  Path.stepChain (piOneBGEquiv_naturality f x)

end CompPath

end Path
end ComputationalPaths
