/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Leaves

/-!
# Every term has one type

`Derivable.unique`: in a given context a raw term has at most one type.  The calculus has no
rule that changes the type of a term, because equalities between types are never silent, and
each raw form carries what its type needs.  The two beta steps for pairs carry the family of
second components for this reason: the pair in the type of `fstBeta B a b` contains `B`.

The gluing over worlds (`WitnessLift.lean`, `WitnessMove.lean`) uses this to read off the
domain of a function and the type of the start of a path.
-/

-- Lean 4.37's sparse matcher depends on choice through core bitwise arithmetic.
-- Use ordinary constructor splitting to retain constructive axiom dependencies.
set_option backward.match.sparseCases false

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

theorem Lookup.unique {Γ : Ctx S} {i : Nat} {A A' : Ty S} (h : Lookup Γ i A)
    (h' : Lookup Γ i A') : A = A' := by
  induction h generalizing A' with
  | zero => cases h'; rfl
  | succ _ ih => cases h' with | succ h' => rw [ih h']

namespace Derivable

/-- The type of a term judgement is the only type of its term. -/
private def Unique (R : Relations G) : Judgement S → Prop
  | tm Γ a A => ∀ A', Derivable R (tm Γ a A') → A = A'
  | _ => True

private theorem unique_aux {j : Judgement S} (h : Derivable R j) : Unique R j := by
  induction h with
  | nil | cons | base | fam | sig | id | pi | univ | el | nat => trivial
  | var _ l => intro _ h; cases h with | var _ l' => exact l.unique l'
  | pair _ _ _ _ _ _ ia _ =>
      intro _ h
      cases h with | pair _ _ ha _ => rw [ia _ ha]
  | fst _ _ _ _ _ is => intro _ h; cases h with | fst _ _ hs => cases is _ hs; rfl
  | snd _ _ _ _ _ is => intro _ h; cases h with | snd _ _ hs => cases is _ hs; rfl
  | refl _ _ _ ia => intro _ h; cases h with | refl _ ha => cases ia _ ha; rfl
  | fstBeta _ _ _ _ _ _ ia _ => intro _ h; cases h with | fstBeta _ _ ha _ => cases ia _ ha; rfl
  | pairEta _ _ _ _ _ is => intro _ h; cases h with | pairEta _ _ hs => cases is _ hs; rfl
  | app _ _ _ _ _ _ _ ih _ => intro _ h; cases h with | app _ _ _ hf _ => cases ih _ hf; rfl
  | lamBeta _ _ _ _ _ _ _ ib ia =>
      intro _ h
      cases h with | lamBeta _ _ _ hb ha => cases ia _ ha; cases ib _ hb; rfl
  | isSet _ _ _ _ _ _ ip _ => intro _ h; cases h with | isSet _ _ _ hp _ => cases ip _ hp; rfl
  | natRec _ _ _ _ _ _ _ _ _ => intro _ h; cases h; rfl
  | _ => intro _ h; cases h; rfl

/-- **Uniqueness of types.**  A raw term has at most one type in a context. -/
theorem unique {Γ : Ctx S} {A A' : Ty S} {a : Tm S} (h : Derivable R (tm Γ a A))
    (h' : Derivable R (tm Γ a A')) : A = A' := h.unique_aux _ h'

end Derivable

end ComputationalPaths.DependentPath
