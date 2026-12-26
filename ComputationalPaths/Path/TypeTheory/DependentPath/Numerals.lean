/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Conservative
import ComputationalPaths.Path.TypeTheory.DependentPath.LoopsAtNumerals

/-!
# Numerals

* `HasNumerals R`: **canonicity**, every closed number has a path to a numeral.
* `Connected.numeral_eq`: paths connect no two numerals, so there is at most one.
* `two`: the numbers whose predecessor is zero.  This type has a code in the universe, and in the
  groupoid model it has exactly the two points `twoPt 0` and `twoPt 1`.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-- **Canonicity**: every closed number has a path to a numeral. -/
def HasNumerals (R : Relations G) (S : Families.{u} G) : Prop :=
  ∀ t : Tm S, Derivable R (tm [] t .nat) → ∃ n, Connected R [] .nat t (numeral S n)

section Model

variable {M : Model S}

theorem eval_numeral (n : Nat) : (eval M (numeral S n) : SemTm M) = .const (.num n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [numeral, eval, ih]; rfl

/-- Connected closed numbers have the same value in every model. -/
theorem Connected.nat_eq (hM : M.Validates R) {a b : Tm S} (h : Connected R [] .nat a b) :
    (eval M a : SemTm M).obj (.nil M) = (eval M b : SemTm M).obj (.nil M) := by
  obtain ⟨t, ht⟩ := h
  exact ((ht.sound hM).2.2.ob _root_.rfl).2.2.2.1

theorem Connected.numeral_value (hM : M.Validates R) {a : Tm S} {n : Nat}
    (h : Connected R [] .nat a (numeral S n)) :
    (eval M a : SemTm M).obj (.nil M) = .num n := by
  rw [h.nat_eq hM, eval_numeral]; rfl

theorem Pt.num_inj {m n : Nat} (h : (Pt.num m : Pt M) = .num n) : m = n :=
  congrArg Pt.toNat h

end Model

/-- **No two numerals are connected.** -/
theorem Connected.numeral_eq {m n : Nat}
    (h : Connected R [] .nat (numeral S m) (numeral S n)) : m = n := by
  have := h.numeral_value (M := presentedModel S R) presentedModel_validates
  rw [eval_numeral] at this
  exact Pt.num_inj this

/-! ## A type with two points -/

/-- The predecessor of the number `n`. -/
abbrev Tm.pred (n : Tm S) : Tm S := .natRec .nat .zero (.var 1) n

/-- The numbers whose predecessor is zero. -/
def two (S : Families.{u} G) : Ty S := .sig .nat (.id .nat (Tm.pred (.var 0)) .zero)

theorem two_hasCode : (two S).HasCode := ⟨trivial, trivial⟩

theorem two_subst (σ : Nat → Tm S) : (two S).subst σ = two S := rfl

/-- The point of `two` for the number zero. -/
def twoZero (S : Families.{u} G) : Tm S :=
  .pair (.id .nat (Tm.pred (.var 0)) .zero) .zero (.zeroBeta .nat .zero (.var 1))

section Typing

variable (hN : S.Numbers) {Γ : Ctx S} (hΓ : Derivable R (ctx Γ))
include hN hΓ

theorem Derivable.pred {n : Tm S} (hn : Derivable R (tm Γ n .nat)) :
    Derivable R (tm Γ (Tm.pred n) .nat) :=
  have hc := hΓ.cons (.nat hN hΓ)
  .natRec (C := .nat) hN (.nat hN hc) (.zero hN hΓ) (.var (hc.cons (.nat hN hc)) (.succ .zero)) hn

private theorem two_snd : Derivable R (ty (.nat :: Γ) (.id .nat (Tm.pred (.var 0)) .zero)) :=
  have hc := hΓ.cons (.nat hN hΓ)
  .id (.nat hN hc) (.pred hN hc (.var hc .zero)) (.zero hN hc)

theorem Derivable.two : Derivable R (ty Γ (two S)) := .sig (.nat hN hΓ) (two_snd hN hΓ)

theorem Derivable.twoZero : Derivable R (tm Γ (twoZero S) (DependentPath.two S)) :=
  have hc := hΓ.cons (.nat hN hΓ)
  .pair (.nat hN hΓ) (two_snd hN hΓ) (.zero hN hΓ)
    (.zeroBeta (C := .nat) hN (.nat hN hc) (.zero hN hΓ)
      (.var (hc.cons (.nat hN hc)) (.succ .zero)))

theorem Derivable.twoFst {x : Tm S} (hx : Derivable R (tm Γ x (DependentPath.two S))) :
    Derivable R (tm Γ (.fst x) .nat) := .fst (.nat hN hΓ) (two_snd hN hΓ) hx

end Typing

/-- The point of `two` for the number `n`, in the model. -/
def twoPt (M : Model S) (n : Nat) : Pt M := (Pt.num n).pair (Pt.num 0).one.toPt

theorem eval_twoZero (M : Model S) (γ : Env M) :
    (eval M (twoZero S) : SemTm M).obj γ = twoPt M 0 := rfl

/-- **`two` has two points** in the model. -/
theorem eval_two_iff {M : Model S} {γ : Env M} {x : Pt M} :
    (eval M (two S) : SemTy M).Ob γ x ↔ x = twoPt M 0 ∨ x = twoPt M 1 := by
  constructor
  · rintro ⟨h, ⟨k, hk⟩, h', _, _, e, e'⟩
    rw [← Pt.pair_eta h, ← Pt.toPt_toAr h', hk]
    have e' : x.snd.toAr = (Pt.num 0).one := e'
    have e : (SemTm.recAt (.const (.num 0)) (.var M 1) x.fst.toNat).obj (.cons x.fst γ) =
      Pt.num 0 := e
    rw [hk] at e
    rw [e']
    match k with
    | 0 => exact .inl rfl
    | 1 => exact .inr rfl
    | k + 2 => cases Pt.num_inj e
  · rintro (rfl | rfl) <;>
      exact ⟨rfl, ⟨_, rfl⟩, rfl, ⟨0, rfl⟩, ⟨0, rfl⟩, rfl, rfl⟩

end ComputationalPaths.DependentPath
