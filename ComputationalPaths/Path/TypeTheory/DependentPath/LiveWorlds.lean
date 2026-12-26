/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Worlds

/-!
# Worlds with closed points

A context can assume things that no closed term has, for example a path from `0` to `1`.  In
such a context a number can have paths to two numerals, so a witness of a number is not unique.
The gluing for dependent functions therefore looks only at the *live* worlds: the contexts whose
variables have closed values.

* `LiveWorld`: a world with a map from the closed terms.
* `LiveWorld.path`: one more end and one more path from `a` keep a world live.  The end `a` and
  the path `refl a` are closed as soon as the other variables are.
* `LiveWorld.closed`: the empty context.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-- The world without variables. -/
abbrev World.closed (S : Families.{u} G) (R : Relations G) : World S R := ⟨[], .nil⟩

/-- A world whose variables have closed values. -/
structure LiveWorld (S : Families.{u} G) (R : Relations G) extends World S R where
  /-- Closed values of the variables. -/
  live : Nonempty (World.Hom (World.closed S R) toWorld)

namespace LiveWorld

/-- The world without variables. -/
abbrev closed (S : Families.{u} G) (R : Relations G) : LiveWorld S R :=
  ⟨World.closed S R, ⟨.id _⟩⟩

/-- The world with one more end `y : A` and one more path from `a` to `y`. -/
abbrev path (Δ : LiveWorld S R) {A : Ty S} {a : Tm S} (h : Δ.Has a A) : LiveWorld S R :=
  ⟨World.path Δ.toWorld h, Δ.live.elim fun θ => ⟨(World.Hom.base h).comp θ⟩⟩

/-- A map of live worlds. -/
abbrev Hom (Δ' Δ : LiveWorld S R) : Type u := World.Hom Δ'.toWorld Δ.toWorld

/-- Read a world with one more end and path as a live world. -/
unif_hint path_hint (Δ Δ' : LiveWorld S R) (A : Ty S) (a : Tm S) (h : Δ.Has a A) where
  Δ' ≟ Δ.path h ⊢ Δ'.toWorld ≟ World.path Δ.toWorld h

variable {Δ : LiveWorld S R} {A B C : Ty S} {a d : Tm S}

/-- The beta step of a path induction over the world with one more end and path. -/
theorem jBeta_ok (h : Δ.Has a A) (hC : Derivable R (.ty (Δ.path h).ctx C))
    (hd : Δ.Has d (C.subst (inst₂ a (.refl a)))) :
    Δ.Has (.jBeta C a d) (.id (C.subst (inst₂ a (.refl a))) (.J C a d a (.refl a)) d) :=
  .jBeta h.regular.2 h hC hd

/-- A type over `A` is a type over the end of a path in `A`. -/
theorem wk_ty (h : Δ.Has a A) (hB : Derivable R (.ty (A :: Δ.ctx) B)) :
    Derivable R (.ty (Δ.path h).ctx B.wk) := hB.wk_ty (Δ.path h).ok

/-- A term over the end does not use the path. -/
theorem wk_tm (h : Δ.Has a A) (hb : Derivable R (.tm (A :: Δ.ctx) b B)) :
    (Δ.path h).Has b.wk B.wk := hb.wk_tm (Δ.path h).ok

end LiveWorld

end ComputationalPaths.DependentPath
