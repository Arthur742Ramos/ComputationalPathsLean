/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessSound
import ComputationalPaths.Path.TypeTheory.DependentPath.NumeralsNeedRules

/-!
# When every closed number has a path to a numeral

In a calculus with natural numbers and a universe, every closed number has a path to a numeral
**exactly when the calculus is coherent**: it has the triangle rule for pairs and, if it has
functions, a value rule for extensionality (`hasNumerals_iff`).

* `Families.Coherent.hasNumerals`: the two rules are enough, with a universe or without it, and
  with univalence.  This is the gluing of `WitnessSound.lean`: the witness of a closed number is a
  numeral with a path to it.
* `HasNumerals.coherent`: with a universe, both are needed.

The type of numbers has a code, so numbers can be moved along paths in the universe.  The
computation rules are paths, so a closed number need not be equal to a numeral.

All of this is about closed terms.  The proof that the two rules are enough does not use choice.
That the numeral is unique (`Families.Coherent.existsUnique_numeral`) and that both rules are needed
is proved with models that do.  `FindNumeral.lean` has a function that finds the numeral and the
path.  Without a universe the two rules are not needed (`hasNumerals_of_not_universe` in
`NumeralsWithoutUniverse.lean`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-- **Canonicity.**  In a calculus with the triangle rule for pairs and, if it has functions, a
value rule for extensionality, every closed number has a path to a numeral.  The proof does not use
choice. -/
theorem Families.Coherent.hasNumerals (hS : S.Coherent) (R : Relations G) : HasNumerals R S := by
  intro a h
  obtain ⟨k, -, e⟩ := Is.nat.1 ((h.respects hS).is
    (WEnv.nil (LiveWorld.closed S R) .var fun _ => .star))
  rw [a.subst_var] at e
  exact ⟨k, e⟩

/-- **When canonicity holds.**  In a calculus with numbers and a universe, every closed number has a
path to a numeral if and only if the calculus has the triangle rule for pairs and, if it has
functions, one of the two value rules for extensionality. -/
theorem hasNumerals_iff (hN : S.Numbers) (hU : S.Universe) : HasNumerals R S ↔ S.Coherent :=
  ⟨fun h => h.coherent hN hU, fun h => h.hasNumerals R⟩

/-- The numeral is unique. -/
theorem Families.Coherent.existsUnique_numeral (hS : S.Coherent) {a : Tm S}
    (h : Derivable R (tm [] a .nat)) : ∃! n, Connected R [] .nat a (numeral S n) :=
  let ⟨n, e⟩ := hS.hasNumerals R a h
  ⟨n, e, fun _ e' => Connected.numeral_eq
    ((Connected.flip (Δ := (LiveWorld.closed S R).toWorld) e').then e)⟩

end ComputationalPaths.DependentPath
