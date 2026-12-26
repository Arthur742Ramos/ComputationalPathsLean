/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.LiveWorlds
import ComputationalPaths.Path.TypeTheory.DependentPath.LoopsAtNumerals

/-!
# If zero and one were connected

No closed path connects zero with one.  The proof of this uses the groupoid model, and with it
choice (`Connected.numeral_eq` in `Numerals.lean`).  The gluing over live worlds has to work without
choice, so it does not use this fact.  It allows the case that there is such a path, which is the
proposition `Collapsed S R`.

* `LiveWorld.numeral_eq_or`: two connected numerals are equal, or the calculus is collapsed.
* `Collapsed.zero`: in a collapsed calculus every number, in every world, is connected to zero.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-- A closed path connects zero with one.  This never holds (`not_collapsed`). -/
def Collapsed (S : Families.{u} G) (R : Relations G) : Prop :=
  Connected R [] (.nat : Ty S) .zero (.succ .zero)

namespace Collapsed

variable {Δ : World S R} {a : Tm S}

theorem numbers (h : Collapsed S R) : S.Numbers :=
  (Connected.has (Δ := World.closed S R) h).1.regular.2.nat_inv

/-- Zero for zero, and `a` for a successor. -/
private abbrev pick (a y : Tm S) : Tm S := .natRec .nat .zero a.wk.wk y

private theorem pick_ok (hN : S.Numbers) (ha : Δ.Has a .nat) {y : Tm S} (hy : Δ.Has y .nat) :
    Δ.Has (pick a y) .nat ∧ Δ.Has (.zeroBeta .nat .zero a.wk.wk) (.id .nat (pick a .zero) .zero) ∧
      Δ.Has (.succBeta .nat .zero a.wk.wk y) (.id .nat (pick a (.succ y)) a) := by
  have hc := Loops.nat_ok hN (Loops.one hN Δ)
  have hz : Δ.Has .zero .nat := .zero hN Δ.ok
  have hs := Loops.step_ok hN ha
  refine ⟨.natRec (C := .nat) hN hc hz hs hy, .zeroBeta (C := .nat) hN hc hz hs, ?_⟩
  have := Derivable.succBeta (C := .nat) hN hc hz hs hy
  rwa [Exp.wk_wk_inst₂] at this

/-- **In a collapsed calculus every number is connected to zero.** -/
theorem zero (h : Collapsed S R) (ha : Δ.Has a .nat) : Connected R Δ.ctx .nat .zero a := by
  have hN := h.numbers
  have hY := Loops.nat_ok hN Δ
  let θ : Hom Δ (World.closed S R) := ⟨.var, fun _ _ l => nomatch l⟩
  obtain ⟨q, hq⟩ : Connected R Δ.ctx (.nat : Ty S) .zero (.succ .zero) :=
    Connected.sub (Δ := World.closed S R) h θ
  have hz : Δ.Has .zero .nat := .zero hN Δ.ok
  have hk : (Δ.more hY).Has (pick a.wk (.var 0)) .nat :=
    (pick_ok hN (ha.more hY) (more_var hY)).1
  have hap := World.Has.ap₁ (X := .nat) hY hk hq
  have e : ∀ u : Tm S, (pick a.wk (.var 0)).subst (inst u) = pick a u := fun u => by
    simp only [Exp.subst, wk_subst_lift, Exp.wk_inst]; rfl
  rw [e, e] at hap
  obtain ⟨-, h₀, h₁⟩ := pick_ok hN ha hz
  exact (Connected.flip ⟨_, h₀⟩).then (.then ⟨_, hap⟩ ⟨_, h₁⟩)

/-- In a collapsed calculus any two numbers are connected. -/
theorem connected (h : Collapsed S R) {b : Tm S} (ha : Δ.Has a .nat) (hb : Δ.Has b .nat) :
    Connected R Δ.ctx .nat a b := (h.zero ha).flip.then (h.zero hb)

end Collapsed

/-- Two numerals connected by a closed path are equal, or the calculus is collapsed. -/
theorem Connected.numeral_eq_or : ∀ {m n : Nat},
    Connected R [] .nat (numeral S m) (numeral S n) → m = n ∨ Collapsed S R
  | 0, 0, _ => .inl (Eq.refl _)
  | 0, n + 1, h => .inr (zero_succ h)
  | m + 1, 0, h => .inr (zero_succ (Connected.flip (Δ := World.closed S R) h))
  | m + 1, n + 1, h => by
      have hN := (Connected.has (Δ := World.closed S R) h).1.regular.2.nat_inv
      obtain ⟨q, hq⟩ := h
      have hq : (World.closed S R).Has q _ := hq
      have e : ∀ k, Connected R [] .nat (Loops.pr (numeral S (k + 1))) (numeral S k) := fun k =>
        ⟨_, Loops.pr_succ (Δ := World.closed S R) hN (.numeral hN .nil k)⟩
      have := (Connected.flip (Δ := World.closed S R) (e m)).then
        (.then ⟨_, Loops.ap_ok (Loops.Op.pr hN) hq⟩ (e n))
      exact (numeral_eq_or this).imp_left (congrArg Nat.succ)
where
  zero_succ {n : Nat} (h : Connected R [] .nat (.zero : Tm S) (.succ (numeral S n))) :
      Collapsed S R := by
    have hN := (Connected.has (Δ := World.closed S R) h).1.regular.2.nat_inv
    obtain ⟨q, hq⟩ := h
    have hq : (World.closed S R).Has q _ := hq
    have h₁ : (World.closed S R).Has (.succ .zero) .nat := .succ hN (.zero hN .nil)
    have hop : Loops.Op R fun y : Tm S => .natRec .nat .zero (.succ .zero) y :=
      ⟨fun _ _ => Eq.refl _, fun {Δ _} hy =>
        (Collapsed.pick_ok (a := .succ .zero) hN (.succ hN (.zero hN Δ.ok)) hy).1⟩
    obtain ⟨-, h₀, h₂⟩ := Collapsed.pick_ok hN h₁ (Derivable.numeral hN .nil n)
    exact (Connected.flip (Δ := World.closed S R) ⟨_, h₀⟩).then
      (.then ⟨_, Loops.ap_ok hop hq⟩ ⟨_, h₂⟩)

/-- Two numerals that are connected in a live world are equal, or the calculus is collapsed. -/
theorem LiveWorld.numeral_eq_or (Δ : LiveWorld S R) {m n : Nat}
    (h : Connected R Δ.ctx .nat (numeral S m) (numeral S n)) : m = n ∨ Collapsed S R := by
  obtain ⟨θ⟩ := Δ.live
  have := h.sub θ
  rw [numeral_subst, numeral_subst] at this
  exact this.numeral_eq_or

end ComputationalPaths.DependentPath
