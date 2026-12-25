/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Conservative
import ComputationalPaths.Path.TypeTheory.TypedPath.Faithful
import ComputationalPaths.Path.TypeTheory.MetadataJ

/-!
# Examples and the limit of path induction

* `DoubleCover`: a family of two points over the circle that the loop swaps.
  Transport of `true` along the loop is connected to `false` and not to `true`
  (`transport_loop`, `not_transport_loop`), and `n` times around the loop carries
  `true` back to `true` exactly when `n` is even (`transport_circlePow_iff`).  In
  the total space the two points are connected (`total_connected`), as they
  should be in the connected double cover.
* `circleLoop_not_refl`, `figureEight_noncommuting`: loops that stay distinct next
  to dependent types and path induction.
* `based_paths_contract`: inside the calculus every pair of an end and a path from
  `a` is connected to `(a, refl a)`.  This is what path induction needs.
* `no_unrestricted_elimination`: outside the calculus this fails.  The arrows of
  the presented circle, taken as a Lean type with Lean equality, have no
  eliminator for all motives.  So `J` holds for the types of the calculus and not
  for arbitrary Lean predicates on its paths.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

/-! ## A twisted family over the circle -/

/-- Two points over the circle, which the loop swaps. -/
abbrev DoubleCover : Families.{0} circle where
  Sym := Unit
  Pt _ _ := Bool
  Over _ x y := y = !x

/-- The one family of `DoubleCover`, as a type with one variable. -/
abbrev sheets : Ty DoubleCover := famTy (S := DoubleCover) ()

/-- A point of the double cover. -/
abbrev sheet (x : Bool) : Tm DoubleCover := .point (S := DoubleCover) (F := ()) (v := ()) x

/-- The term for `x` transported along `p`. -/
abbrev carried (p : BasePath circle () ()) (x : Bool) : Tm DoubleCover :=
  Tm.transport sheets (.vertex ()) (.vertex ()) (quote DoubleCover p) (sheet x)

/-- The type of the points over the vertex. -/
abbrev sheetTy : Ty DoubleCover := .fam (S := DoubleCover) () (.vertex ())

/-- Swap the sheets once for each crossing of the loop. -/
def swapSheets : {v w : circle.Vertex} → BasePath circle v w → Bool → Bool
  | _, _, .edge _, x => !x
  | _, _, .refl _, x => x
  | _, _, .symm p, x => swapSheets p x
  | _, _, .trans p q, x => swapSheets q (swapSheets p x)

theorem swapSheets_eq {v w : circle.Vertex} (p : BasePath circle v w) (x : Bool) :
    swapSheets p x = if winding p % 2 = 0 then x else !x := by
  induction p generalizing x with
  | edge e => rfl
  | refl v => rfl
  | symm p ih =>
      have : -winding p % 2 = 0 ↔ winding p % 2 = 0 := by omega
      simp only [swapSheets, winding, ih, this]
  | trans p q ih ih' =>
      simp only [swapSheets, ih, ih']
      change _ = if (winding p + winding q) % 2 = 0 then x else !x
      by_cases h : winding p % 2 = 0 <;> by_cases h' : winding q % 2 = 0
      · rw [if_pos h, if_pos h', if_pos (by omega)]
      · rw [if_pos h, if_neg h', if_neg (by omega)]
      · rw [if_neg h, if_pos h', if_neg (by omega)]
      · rw [if_neg h, if_neg h', if_pos (by omega), Bool.not_not]

theorem carries_swapSheets {v w : circle.Vertex} (p : BasePath circle v w) (x : Bool) :
    Carries (S := DoubleCover) (F := ()) p x (swapSheets p x) := by
  induction p generalizing x with
  | edge e => exact .edge rfl
  | refl v => exact .refl _
  | symm p ih =>
      have h : swapSheets p (swapSheets p x) = x := by
        rw [swapSheets_eq, swapSheets_eq]; split <;> simp
      have := ih (swapSheets p x)
      rw [h] at this
      exact this.symm
  | trans p q ih ih' => exact (ih x).trans (ih' _)

theorem Carries.eq_swapSheets {F : DoubleCover.Sym} {v w : circle.Vertex}
    {p : BasePath circle v w} {x : DoubleCover.Pt F v} {y : DoubleCover.Pt F w}
    (h : Carries p x y) : y = swapSheets p x := by
  induction h with
  | edge h => exact h
  | refl => rfl
  | @symm v w p x y _ ih =>
      change x = swapSheets p y
      rw [ih, swapSheets_eq, swapSheets_eq]; split <;> simp
  | trans _ _ ih ih' => rw [ih', ih]; rfl

/-- **Transport in the double cover counts turns modulo two.** -/
theorem carried_connected_iff (p : BasePath circle () ()) (x y : Bool) :
    Connected (.none circle) [] sheetTy (carried p x) (sheet y) ↔
      y = if winding p % 2 = 0 then x else !x := by
  rw [← swapSheets_eq]
  refine transport_connected_iff.trans ⟨?_, ?_⟩
  · rintro ⟨r, h, e⟩
    rw [h.eq_swapSheets, swapSheets_eq, swapSheets_eq, winding_eq (baseEqR_none.1 e)]
  · rintro rfl
    exact ⟨p, carries_swapSheets p x, .law (.rfl p)⟩

/-- Around the loop, `true` becomes `false`. -/
theorem transport_loop : Connected (.none circle) [] sheetTy (carried circleLoop true)
    (sheet false) :=
  (carried_connected_iff _ _ _).2 (by decide)

/-- Around the loop, `true` does not come back to `true`. -/
theorem not_transport_loop : ¬ Connected (.none circle) [] sheetTy (carried circleLoop true)
    (sheet true) :=
  fun h => absurd ((carried_connected_iff _ _ _).1 h) (by decide)

/-- After `n` turns, `true` is back at `true` exactly when `n` is even. -/
theorem transport_circlePow_iff (n : Nat) :
    Connected (.none circle) [] sheetTy (carried (circlePow n) true) (sheet true) ↔
      n % 2 = 0 := by
  rw [carried_connected_iff, winding_circlePow]
  split <;> simp <;> omega

/-- The two sheets are not connected inside the fiber. -/
theorem sheets_not_connected :
    ¬ Connected (.none circle) [] sheetTy (carried (.refl (G := circle) ()) true) (sheet false) :=
  fun h => absurd ((carried_connected_iff _ _ _).1 h) (by decide)

/-- In the total space the two sheets are connected, by a lift of the loop. -/
theorem total_connected : Connected (.none circle) [] (.sig .base sheets)
    (.pair sheets (.vertex ()) (sheet true)) (.pair sheets (.vertex ()) (sheet false)) :=
  pair_connected_iff.2 ⟨circleLoop, .edge rfl⟩

/-! ## Loops that stay distinct -/

universe u

/-- The loop of the circle is not connected to reflexivity, whatever families there
are over the circle. -/
theorem circleLoop_not_refl (S : Families.{0} circle) :
    ¬ Connected (.none circle) [] (.id .base (.vertex ()) (.vertex ())) (quote S circleLoop)
      (quote S (.refl (G := circle) ())) :=
  fun h => absurd (winding_eq (baseEqR_none.1 (connected_quote_iff.1 h))) (by decide)

/-- The two loops of the figure eight do not commute, whatever families there are
over it. -/
theorem figureEight_noncommuting (S : Families.{0} figureEight) :
    ¬ Connected (.none figureEight) [] (.id .base (.vertex ()) (.vertex ()))
      (quote S ((side true).trans (side false))) (quote S ((side false).trans (side true))) :=
  fun h => TypedPath.figureEight_noncommuting (Γ := [])
    (pathEqR_none.1 (connected_quote_iff_embed.1 h))

/-! ## What path induction does and does not say -/

section Contract

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G} {Γ : Ctx S} {A : Ty S}
  {a b p : Tm S}

/-- The type of ends of paths from `a`, each with a path to it. -/
abbrev basedPaths (A : Ty S) (a : Tm S) : Ty S := .sig A (.id A.wk a.wk (.var 0))

/-- **Based paths contract, inside the calculus.**  Every end `b` with a path `p`
from `a` is connected to `a` with `refl a`.  The path may still be a loop that is
not connected to `refl a`: the end moves with the path. -/
theorem based_paths_contract (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A))
    (ha : Derivable R (tm Γ a A)) (hb : Derivable R (tm Γ b A))
    (hp : Derivable R (tm Γ p (.id A a b))) :
    Connected R Γ (basedPaths A a) (.pair (.id A.wk a.wk (.var 0)) a (.refl a))
      (.pair (.id A.wk a.wk (.var 0)) b p) := by
  have hc := hΓ.cons hA
  have hB : Derivable R (ty (A :: Γ) (.id A.wk a.wk (.var 0))) :=
    .id (hA.wk_ty hc) (ha.wk_tm hc) (.var hc .zero)
  have hΔ := Derivable.pathCtx hΓ hA ha
  have hr : Derivable R (tm Γ (.pair (.id A.wk a.wk (.var 0)) a (.refl a)) (basedPaths A a)) :=
    .pair hA hB ha (by simpa [Exp.subst] using .refl hA ha)
  have hs := Derivable.pair (Derivable.wk₂_ty hΓ hA ha hA) (Derivable.wkUnder₂ hΓ hA ha hB)
    (Derivable.endVar hΓ hA ha) (b := .var 0)
    (by rw [wkUnder_end]; exact Derivable.pathVar hΓ hA ha)
  have := Connected.ind hA ha hb hp (.wk₂_ty hΓ hA ha (.sig hA hB)) (.wk₂_tm hΓ hA ha hr) hs
    (by simpa [Exp.subst] using Connected.rfl (.sig hA hB) hr)
  simpa [Exp.subst] using this

end Contract

/-- **The limit.**  Take the arrows of the presented circle from its vertex as a
Lean type.  It has no eliminator for all motives, because an arrow is then compared
by Lean equality and the loop is not reflexivity.  So the path induction of the
calculus cannot be extended to arbitrary Lean predicates on its paths. -/
theorem no_unrestricted_elimination :
    ¬ Nonempty (Path.MetadataJ.UnrestrictedBasedEliminator.{0, 0}
      (X := Σ w, (Relations.none circle).Class () w) ⟨(), .mk (.refl (G := circle) ())⟩) := by
  rintro ⟨J⟩
  have h := Path.MetadataJ.contractionOfEliminator J ⟨(), .mk circleLoop⟩
  injection h with _ h
  exact absurd (winding_eq (baseEqR_none.1 (Relations.Class.mk_eq_iff.1 h)))
    (by decide)

end ComputationalPaths.DependentPath
