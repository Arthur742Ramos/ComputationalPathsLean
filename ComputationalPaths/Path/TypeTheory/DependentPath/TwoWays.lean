/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.PlotApart

/-!
# Two ways to simplify `a · a · a`

The projective plane has one vertex, one loop `a`, and one relation, which says that `a · a` is
trivial.  The path `a · a · a` becomes `a` in two ways: by the relation at the first two steps, or
at the last two.

* `uses_cancelFirst`, `uses_cancelLast`: the first way uses the relation once at the start, the
  second uses it once after `a`.
* `cancel_ne`: so they are different derivations, up to the laws of a 2-groupoid.
* `cancel_not_connected`: **their terms in the dependent calculus are not connected**: no term is a
  path between them.  The calculus may have dependent functions.  It has no universe, no natural
  numbers and no rule for sets, and it does not have the general triangle rule together with
  functions.
* `cancel_loop_not_connected`: going out by one way and back by the other is a path from the path
  `a · a · a` to itself that is not connected to the trivial one.

The complex is `projectivePlane`, the usual presentation from `Surfaces.lean`.  Its relation is
written `((a · a) · refl) · refl = refl`, which is `a · a = refl` up to the groupoid laws.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement TwoComplex

namespace TwoWays

/-- The loop of the projective plane. -/
abbrev a : BasePath projectivePlane.graph () () := .edge (.inl 0)

/-- The trivial path. -/
abbrev one : BasePath projectivePlane.graph () () := .refl (G := projectivePlane.graph) ()

/-- The path `a · a · a`. -/
abbrev aaa : BasePath projectivePlane.graph () () := (a.trans a).trans a

/-- The relation: `a · a` is trivial. -/
def cancel : Deriv projectivePlane (a.trans a) one :=
  .trans (.law (.tr (.sym (.trans_refl _)) (.sym (.trans_refl _))))
    (.cell (X := projectivePlane) (v := ()) (w := ()) ())

/-- The first way: `(a · a) · a = refl · a = a`. -/
def cancelFirst : Deriv projectivePlane aaa a :=
  .trans (.hcomp cancel (.law (.rfl a))) (.law (.refl_trans a))

/-- The second way: `(a · a) · a = a · (a · a) = a · refl = a`. -/
def cancelLast : Deriv projectivePlane aaa a :=
  .trans (.law (.assoc a a a)) (.trans (.hcomp (.law (.rfl a)) cancel) (.law (.trans_refl a)))

/-- The relation at a place. -/
abbrev place (p : BasePath projectivePlane.graph () ()) :
    projectivePlane.At projectivePlane.Cell () :=
  ⟨(), (), (), arr p⟩

/-- The first way uses the relation once, at the start. -/
theorem uses_cancelFirst : uses cancelFirst = Finsupp.single (place one) 1 := by
  simp [cancelFirst, cancel, uses]

/-- The second way uses the relation once, after `a`. -/
theorem uses_cancelLast : uses cancelLast = Finsupp.single (place a) 1 := by
  simp only [cancelLast, cancel, uses, zero_add, add_zero, shift_single]
  exact congrArg (fun k => Finsupp.single
    (⟨(), (), (), k⟩ : projectivePlane.At projectivePlane.Cell ()) (1 : ℤ))
    (arr_law (.trans_refl a))

/-- The two places are different: `a` runs through the loop once, the trivial path does not, and
the relation keeps this number modulo two. -/
theorem place_ne : place one ≠ place a := fun h => by
  have e : (arr one : projectivePlane.Arrow () ()) = arr a := by
    injection h with _ _ _ h
  exact absurd (weigh_eq (X := projectivePlane) (A := Fin 2) (fun _ => 1) (fun _ _ _ => by rfl) e)
    (by decide)

/-- The counts of the two ways are different. -/
theorem uses_ne : uses cancelFirst ≠ uses cancelLast := by
  rw [uses_cancelFirst, uses_cancelLast]
  exact fun h => place_ne (Finsupp.single_left_injective one_ne_zero h)

/-- **The two ways are different derivations.** -/
theorem cancel_ne : ¬ DerivEq cancelFirst cancelLast := fun h => uses_ne h.uses_eq

variable {S : Families.{0} projectivePlane.graph} (hU : ¬ S.Universe) (hs : ¬ S.Sets)
  (hA : S.TriangleAll → ¬ S.Functions) (hN : ¬ S.Numbers)
include hU hs hA hN

/-- **The terms of the two ways are not connected**, with functions or without. -/
theorem cancel_not_connected :
    ¬ Same₂ projectivePlane.rel (.vertex ()) (.vertex ()) (quote S aaa) (quote S a)
      (derivTerm S cancelFirst) (derivTerm S cancelLast) := fun h => cancel_ne <| by
  by_cases hT : S.TriangleAll
  · exact derivEq_of_connected (fun _ _ _ _ _ _ => rfl) ⟨hA hT, hU, hs, hN⟩ h
  · exact derivEq_of_same₂ hU hs hT hN (fun _ _ _ _ _ _ => rfl) h

/-- **Out by one way and back by the other** is a path from `a · a · a` to itself that is not
connected to the trivial one. -/
theorem cancel_loop_not_connected :
    ¬ Same₂ projectivePlane.rel (.vertex ()) (.vertex ()) (quote S aaa) (quote S aaa)
      (Tm.trans (.id .base (.vertex ()) (.vertex ())) (quote S aaa) (quote S a) (quote S aaa)
        (derivTerm S cancelFirst) (Tm.symm (.id .base (.vertex ()) (.vertex ())) (quote S aaa)
          (quote S a) (derivTerm S cancelLast))) (.refl (quote S aaa)) := fun h => by
  let Δ := World.empty S projectivePlane.rel
  have h₁ : Δ.Has (derivTerm S cancelFirst) _ := derivTerm_isPath cancelFirst
  have h₂ : Δ.Has (derivTerm S cancelLast) _ := derivTerm_isPath cancelLast
  refine cancel_not_connected hU hs hA hN ?_
  exact (Connected.trans_refl₂ h₁).flip.then ((Connected.trans₂ (Connected.self h₁)
    (Connected.symm_trans₂ h₂).flip).then ((Connected.assoc₂ h₁ h₂.symm₂ h₂).flip.then
      ((Connected.trans₂ (Δ := Δ) h (Connected.self h₂)).then (Connected.refl_trans₂ h₂))))

end TwoWays

end ComputationalPaths.DependentPath
