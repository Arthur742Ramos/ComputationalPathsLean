/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Numerals
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessMove

/-!
# No calculus is collapsed

The gluing over live worlds allows the case that a closed path connects zero with one
(`Collapsed`).  The groupoid model rules this case out (`not_collapsed`), and this file gives the
sharper forms of the lemmas of the gluing that follow.  The model uses choice, so the files of the
gluing do not import this one.
-/

namespace ComputationalPaths.DependentPath

attribute [local irreducible] World.path

open TypedPath Judgement LiveWorld
open World hiding Hom

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G} {Δ : LiveWorld S R}

/-- **No closed path connects zero with one.** -/
theorem not_collapsed : ¬Collapsed S R := fun h =>
  Nat.zero_ne_one (Connected.numeral_eq (m := 0) (n := 1) h)

/-- No two numerals are connected in a live world. -/
theorem LiveWorld.numeral_eq (Δ : LiveWorld S R) {m n : Nat}
    (h : Connected R Δ.ctx .nat (numeral S m) (numeral S n)) : m = n :=
  (Δ.numeral_eq_or h).resolve_right not_collapsed

theorem W.num_inj {m n : Nat} (h : (.num m : W Δ) = .num n) : m = n :=
  (W.num_eq_iff.1 h).resolve_right not_collapsed

/-- A path in the same class differs by a base path. -/
theorem of_cls_eq {u p p' : Tm S} {v v' : G.Vertex}
    (hp' : Δ.Has p' (.id .base u (.vertex v'))) (e : cls (R := R) Δ u v p = cls Δ u v' p') :
    ∃ r : BasePath G v v', Connected R Δ.ctx (.id .base u (.vertex v')) p'
      (Tm.trans .base u (.vertex v) (.vertex v') p (quote S r)) :=
  (of_cls_eq_or hp' e).resolve_right not_collapsed

end ComputationalPaths.DependentPath
