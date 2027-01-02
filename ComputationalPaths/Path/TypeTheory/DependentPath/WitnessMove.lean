/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessLift

/-!
# Moving witnesses along paths

`Lifts.all` says that a witness over the start of a path has one lift along the path.  So a
path moves the witnesses of its start to witnesses of its end.

* `W Δ`: a witness of any form, and `Is s u x`: `x` has the form `s` and is a witness of `u`.
* `Moves u a b p x y`: over the path `p` from `a` to `b`, the witness `x` of `u[a, refl a]`
  moves to the witness `y` of `u[b, p]`.  Both determine each other (`Moves.right_unique`,
  `Moves.left_unique`), and moving commutes with maps of worlds (`Moves.res`).
* `W.desc s P`: the witness of the form `s` with the property `P`, if there is exactly one
  (`W.desc_eq`).  This is a unique description, so it needs no choice: a witness is a tuple of
  propositions, and each of them says that it holds for some witness with the property `P`.
* `tr`, `trI`: the two functions that moving gives, and `fwd`, `bwd` for a witness of the end
  itself.
* `Moves.congr`: connected paths move witnesses in the same way.
* `Moves.map`: moving along `map u p` is moving `u` along `p`.
* `Moves.cls`: a path from `a` to `b` in the base moves the class of `q` to that of `p⁻¹ ⬝ q`.
-/

-- Lean 4.37's sparse matcher depends on choice through core bitwise arithmetic.
-- Use ordinary constructor splitting to retain constructive axiom dependencies.
set_option backward.match.sparseCases false

namespace ComputationalPaths.DependentPath

attribute [local irreducible] World.path

open TypedPath Judgement LiveWorld
open World hiding Hom

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ Δ' Δ'' : LiveWorld S R} {A B T : Ty S} {a b c p q v : Tm S} {s t : Form}

/-- A witness of any form. -/
abbrev W (Δ : LiveWorld S R) : Type u := (s : Form) × Val s Δ

namespace W

/-- Restriction along a map of worlds. -/
def res (θ : Hom Δ' Δ) (x : W Δ) : W Δ' := ⟨x.1, DependentPath.res θ x.2⟩

/-- The witness without data. -/
def star : W Δ := ⟨.none, ⟨⟩⟩

/-- A pair of witnesses. -/
def pair (x y : W Δ) : W Δ := ⟨.pair x.1 y.1, (x.2, y.2)⟩

/-- The first component. -/
def fst : W Δ → W Δ
  | ⟨.pair s _, x⟩ => ⟨s, x.1⟩
  | _ => star

/-- The second component. -/
def snd : W Δ → W Δ
  | ⟨.pair _ t, x⟩ => ⟨t, x.2⟩
  | _ => star

/-- The witness of the number `k`. -/
def num (k : Nat) : W Δ := ⟨.nat, (⟨numSet S R k⟩ : ULift (Nat → Prop))⟩

/-- The witness of the successor. -/
def succ : W Δ → W Δ
  | ⟨.nat, N⟩ => ⟨.nat, (⟨fun j => (∃ i, N.down i ∧ j = i + 1) ∨ Collapsed S R⟩ :
      ULift (Nat → Prop))⟩
  | _ => star

/-- The function `z` sends the witness `x` of `a` to `y`. -/
def Rel (z : W Δ) (ρ : Hom Δ' Δ) (a : Tm S) (x y : W Δ') : Prop :=
  ∃ s t φ u v, z = ⟨.fn s t, φ⟩ ∧ x = ⟨s, u⟩ ∧ y = ⟨t, v⟩ ∧ φ Δ' ρ a u v

/-- The witness `z` of a point of the universe counts the element `t` as right. -/
def El (z : W Δ) (ρ : Hom Δ' Δ) (t : Tm S) : Prop := ∃ P, z = ⟨.univ, P⟩ ∧ P Δ' ρ t

theorem res_id (x : W Δ) : x.res (.id Δ.toWorld) = x := by
  rw [res, DependentPath.res_id]

theorem res_res (θ : Hom Δ' Δ) (ρ : Hom Δ'' Δ') (x : W Δ) :
    (x.res θ).res ρ = x.res (θ.comp ρ) := by
  simp only [res, DependentPath.res_res]

theorem res_star (θ : Hom Δ' Δ) : (star : W Δ).res θ = star := rfl

theorem res_pair (θ : Hom Δ' Δ) (x y : W Δ) : (pair x y).res θ = pair (x.res θ) (y.res θ) := rfl

theorem res_fst (θ : Hom Δ' Δ) : ∀ x : W Δ, x.fst.res θ = (x.res θ).fst
  | ⟨.leaf, _⟩ | ⟨.pair _ _, _⟩ | ⟨.fn _ _, _⟩ | ⟨.univ, _⟩ | ⟨.nat, _⟩ | ⟨.none, _⟩ => rfl

theorem res_snd (θ : Hom Δ' Δ) : ∀ x : W Δ, x.snd.res θ = (x.res θ).snd
  | ⟨.leaf, _⟩ | ⟨.pair _ _, _⟩ | ⟨.fn _ _, _⟩ | ⟨.univ, _⟩ | ⟨.nat, _⟩ | ⟨.none, _⟩ => rfl

theorem res_num (θ : Hom Δ' Δ) (k : Nat) : (num k : W Δ).res θ = num k := rfl

theorem num_eq_iff {m n : Nat} : (num m : W Δ) = num n ↔ m = n ∨ Collapsed S R := by
  rw [← numSet_eq_iff]
  refine ⟨fun h => ?_, fun h => by rw [num, num, h]⟩
  exact congrArg ULift.down (eq_of_heq (Sigma.mk.inj h).2)

theorem succ_num (k : Nat) : (num k : W Δ).succ = num (k + 1) := by
  refine congrArg (fun N : Nat → Prop => (⟨.nat, (⟨N⟩ : ULift (Nat → Prop))⟩ : W Δ)) ?_
  funext j
  refine propext ⟨?_, ?_⟩
  · rintro (⟨i, rfl | hc, rfl⟩ | hc)
    · exact .inl rfl
    · exact .inr hc
    · exact .inr hc
  · rintro (rfl | hc)
    · exact .inl ⟨k, .inl rfl, rfl⟩
    · exact .inr hc

theorem res_succ (θ : Hom Δ' Δ) : ∀ x : W Δ, x.succ.res θ = (x.res θ).succ
  | ⟨.leaf, _⟩ | ⟨.pair _ _, _⟩ | ⟨.fn _ _, _⟩ | ⟨.univ, _⟩ | ⟨.nat, _⟩ | ⟨.none, _⟩ => rfl

theorem rel_res {z : W Δ} {θ : Hom Δ' Δ} {ρ : Hom Δ'' Δ'} {x y : W Δ''} :
    (z.res θ).Rel ρ a x y ↔ z.Rel (θ.comp ρ) a x y := by
  constructor
  · rintro ⟨s, t, φ, u, v, e, ex, ey, h⟩
    obtain ⟨s', φ'⟩ := z
    simp only [res, Sigma.mk.injEq] at e
    obtain ⟨rfl, e⟩ := e
    obtain rfl := eq_of_heq e
    exact ⟨_, _, _, _, _, rfl, ex, ey, h⟩
  · rintro ⟨s, t, φ, u, v, rfl, ex, ey, h⟩
    exact ⟨_, _, _, _, _, rfl, ex, ey, h⟩

theorem el_res {z : W Δ} {θ : Hom Δ' Δ} {ρ : Hom Δ'' Δ'} :
    (z.res θ).El ρ a ↔ z.El (θ.comp ρ) a := by
  constructor
  · rintro ⟨P, e, h⟩
    obtain ⟨s, P'⟩ := z
    simp only [res, Sigma.mk.injEq] at e
    obtain ⟨rfl, e⟩ := e
    obtain rfl := eq_of_heq e
    exact ⟨_, rfl, h⟩
  · rintro ⟨P, rfl, h⟩
    exact ⟨_, rfl, h⟩

end W

/-- `x` has the form `s`, and it is a witness of `u`. -/
def Is (s : Form) (u : Tm S) (x : W Δ) : Prop := ∃ v, x = ⟨s, v⟩ ∧ Good s u v

namespace Is

variable {x y z : W Δ} {u f : Tm S}

theorem res (h : Is s u x) (θ : Hom Δ' Δ) : Is s (u.subst θ.sub) (x.res θ) :=
  let ⟨_, e, g⟩ := h
  ⟨_, e ▸ rfl, g.res θ⟩

theorem none : Is .none u x ↔ x = .star :=
  ⟨fun ⟨_, e, _⟩ => e, fun e => ⟨⟨⟩, e, trivial⟩⟩

/-- A witness of a number is a numeral with a path to it. -/
theorem nat : Is .nat u x ↔ ∃ k, x = .num k ∧ Connected R Δ.ctx .nat u (numeral S k) :=
  ⟨fun ⟨_, e, k, h, e'⟩ => ⟨k, by rw [e, e']; rfl, h⟩, fun ⟨k, e, h⟩ => ⟨_, e, k, h, rfl⟩⟩

theorem pair (h : Is s (.fst u) x) (h' : Is t (.snd u) y) : Is (.pair s t) u (.pair x y) := by
  obtain ⟨_, rfl, g⟩ := h
  obtain ⟨_, rfl, g'⟩ := h'
  exact ⟨_, rfl, g, g'⟩

theorem fst (h : Is (.pair s t) u x) : Is s (.fst u) x.fst := by
  obtain ⟨_, rfl, g⟩ := h; exact ⟨_, rfl, g.1⟩

theorem snd (h : Is (.pair s t) u x) : Is t (.snd u) x.snd := by
  obtain ⟨_, rfl, g⟩ := h; exact ⟨_, rfl, g.2⟩

theorem eta (h : Is (.pair s t) u x) : x = .pair x.fst x.snd := by
  obtain ⟨_, rfl, g⟩ := h; rfl

/-- What a value of a function is. -/
theorem rel (h : Is (.fn s t) f z) {ρ : Hom Δ' Δ} {x y : W Δ'} (H : z.Rel ρ a x y) :
    ((∃ T, Δ'.Has (.app (f.subst ρ.sub) a) T) ∧ Is s a x ∧ Is t (.app (f.subst ρ.sub) a) y) ∧
      ∀ {Δ''} (θ : Hom Δ'' Δ'), z.Rel (ρ.comp θ) (a.subst θ.sub) (x.res θ) (y.res θ) := by
  obtain ⟨φ, rfl, g⟩ := h
  obtain ⟨_, _, _, _, _, e, rfl, rfl, H⟩ := H
  simp only [Sigma.mk.injEq, Form.fn.injEq] at e
  obtain ⟨⟨rfl, rfl⟩, e⟩ := e
  obtain rfl := eq_of_heq e
  have := g.1 _ _ _ _ _ H
  exact ⟨⟨this.1.1, ⟨_, rfl, this.1.2.1⟩, _, rfl, this.1.2.2⟩,
    fun θ => ⟨_, _, _, _, _, rfl, rfl, rfl, this.2 _ θ⟩⟩

theorem rel_unique (h : Is (.fn s t) f z) {ρ : Hom Δ' Δ} {x y y' : W Δ'} (H : z.Rel ρ a x y)
    (H' : z.Rel ρ a x y') : y = y' := by
  obtain ⟨φ, rfl, g⟩ := h
  obtain ⟨_, _, _, _, _, e, rfl, rfl, H⟩ := H
  obtain ⟨_, _, _, _, _, e', ex, rfl, H'⟩ := H'
  simp only [Sigma.mk.injEq, Form.fn.injEq] at e e'
  obtain ⟨⟨rfl, rfl⟩, e⟩ := e
  obtain rfl := eq_of_heq e
  obtain ⟨⟨rfl, rfl⟩, e'⟩ := e'
  obtain rfl := eq_of_heq e'
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at ex
  subst ex
  rw [g.2.1 _ _ _ _ _ _ H H']

/-- A function that has a value at the start of a path has a value along the path. -/
theorem rel_path (h : Is (.fn s t) f z) (h' : Δ'.Has a A) {ρ : Hom (Δ'.path h') Δ}
    {x : W (Δ'.path h')} {y : W Δ'} (hT : ∃ T, (Δ'.path h').Has (.app (f.subst ρ.sub) c) T)
    (hx : Is s c x) (H : z.Rel (ρ.comp (Hom.base h')) (c.subst (Hom.base h').sub)
      (x.res (Hom.base h')) y) : ∃ y', z.Rel ρ c x y' := by
  obtain ⟨φ, rfl, g⟩ := h
  obtain ⟨_, rfl, gx⟩ := hx
  obtain ⟨_, _, _, _, _, e, ex, rfl, H⟩ := H
  simp only [Sigma.mk.injEq, Form.fn.injEq] at e
  obtain ⟨⟨rfl, rfl⟩, e⟩ := e
  obtain rfl := eq_of_heq e
  simp only [W.res, Sigma.mk.injEq, heq_eq_eq, true_and] at ex
  subst ex
  obtain ⟨y', hy'⟩ := g.2.2 _ _ _ h' ρ c _ _ hT gx H
  exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, hy'⟩

/-- Functions with the same values are equal. -/
theorem fn_ext (h : Is (.fn s t) f z) {f' : Tm S} {z' : W Δ} (h' : Is (.fn s t) f' z')
    (H : ∀ Δ' (ρ : Hom Δ' Δ) a x y, z.Rel ρ a x y ↔ z'.Rel ρ a x y) : z = z' := by
  obtain ⟨φ, rfl, g⟩ := h
  obtain ⟨φ', rfl, g'⟩ := h'
  congr 1
  funext Δ' ρ a x y
  have key : ∀ φ φ' : Val (.fn s t) Δ, (∀ Δ' (ρ : Hom Δ' Δ) a x y,
      W.Rel ⟨_, φ⟩ ρ a x y → W.Rel ⟨_, φ'⟩ ρ a x y) → φ Δ' ρ a x y → φ' Δ' ρ a x y := by
    intro φ φ' H h
    obtain ⟨_, _, _, _, _, e, ex, ey, H⟩ := H Δ' ρ a ⟨_, x⟩ ⟨_, y⟩ ⟨_, _, _, _, _, rfl, rfl, rfl, h⟩
    simp only [Sigma.mk.injEq, Form.fn.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, e⟩ := e
    obtain rfl := eq_of_heq e
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at ex ey
    subst ex ey
    exact H
  exact propext ⟨key φ φ' fun _ _ _ _ _ => (H _ _ _ _ _).1,
    key φ' φ fun _ _ _ _ _ => (H _ _ _ _ _).2⟩

/-! ### Points of the universe -/

/-- What a right element of a code is. -/
theorem el (h : Is .univ u z) {ρ : Hom Δ' Δ} (H : z.El ρ c) : Δ'.Has c (.el (u.subst ρ.sub)) ∧
    ∀ {Δ''} (θ : Hom Δ'' Δ'), z.El (ρ.comp θ) (c.subst θ.sub) := by
  obtain ⟨P, rfl, g⟩ := h
  obtain ⟨_, e, H⟩ := H
  obtain rfl := eq_of_heq (Sigma.mk.inj e).2
  exact ⟨(g.1 _ _ _ H).1, fun θ => ⟨_, rfl, (g.1 _ _ _ H).2 _ θ⟩⟩

/-- An element that is right at some end of a path is right along the path. -/
theorem el_of_end (h : Is .univ u z) (h' : Δ'.Has a A) (hp : Δ'.Has p (.id A a b))
    {ρ : Hom (Δ'.path h') Δ} (hc : (Δ'.path h').Has c (.el (u.subst ρ.sub)))
    (H : z.El (ρ.comp (Hom.at h' hp)) (c.subst (Hom.at h' hp).sub)) : z.El ρ c := by
  obtain ⟨P, rfl, g⟩ := h
  obtain ⟨_, e, H⟩ := H
  obtain rfl := eq_of_heq (Sigma.mk.inj e).2
  exact ⟨_, rfl, g.univ_of_end h' hp ρ hc H⟩

/-- In a collapsed calculus every element of a code is right. -/
theorem el_collapsed (hc : Collapsed S R) (h : Is .univ u z) {ρ : Hom Δ' Δ}
    (ht : Δ'.Has c (.el (u.subst ρ.sub))) : z.El ρ c := by
  obtain ⟨P, rfl, g⟩ := h
  exact ⟨_, rfl, g.2.2 hc _ ρ c ht⟩

/-- Elements that are connected to a right one are right. -/
theorem el_congr (h : Is .univ u z) {ρ : Hom Δ' Δ}
    (e : Connected R Δ'.ctx (.el (u.subst ρ.sub)) c c') (H : z.El ρ c) : z.El ρ c' := by
  obtain ⟨P, rfl, g⟩ := h
  obtain ⟨_, e', H⟩ := H
  obtain rfl := eq_of_heq (Sigma.mk.inj e').2
  exact ⟨_, rfl, g.univ_congr e H⟩

/-- Witnesses in the universe with the same right elements are equal. -/
theorem el_ext (h : Is .univ u z) {u' : Tm S} {z' : W Δ} (h' : Is .univ u' z')
    (H : ∀ Δ' (ρ : Hom Δ' Δ) c, z.El ρ c ↔ z'.El ρ c) : z = z' := by
  obtain ⟨P, rfl, g⟩ := h
  obtain ⟨P', rfl, g'⟩ := h'
  congr 1
  funext Δ' ρ c
  have key : ∀ P P' : Val .univ Δ, (W.El ⟨_, P⟩ ρ c → W.El ⟨_, P'⟩ ρ c) → P Δ' ρ c → P' Δ' ρ c := by
    intro P P' H h
    obtain ⟨_, e, H⟩ := H ⟨_, rfl, h⟩
    obtain rfl := eq_of_heq (Sigma.mk.inj e).2
    exact H
  exact propext ⟨key P P' (H _ _ _).1, key P' P (H _ _ _).2⟩

/-! ### Unique lifts -/

variable (h : Δ.Has a A) (hv : (Δ.path h).Has v T) {X X' : W (Δ.path h)}

include hv

theorem at_inj (hp : Δ.Has p (.id A a b)) (hX : Is (form T) v X) (hX' : Is (form T) v X')
    (E : X.res (Hom.at h hp) = X'.res (Hom.at h hp)) : X = X' := by
  obtain ⟨_, rfl, g⟩ := hX
  obtain ⟨_, rfl, g'⟩ := hX'
  simp only [W.res, Sigma.mk.injEq, heq_eq_eq, true_and] at E
  rw [Lifts.at_inj (Lifts.all _) h hv rfl hp g g' E]

theorem base_inj (hX : Is (form T) v X) (hX' : Is (form T) v X')
    (E : X.res (Hom.base h) = X'.res (Hom.base h)) : X = X' := at_inj h hv _ hX hX' E

theorem at_surj (hp : Δ.Has p (.id A a b)) (hx : Is (form T) (v.subst (Hom.at h hp).sub) x) :
    ∃ X, Is (form T) v X ∧ X.res (Hom.at h hp) = x := by
  obtain ⟨y, rfl, g⟩ := hx
  obtain ⟨X, hX, rfl⟩ := Lifts.at_surj (Lifts.all _) h hv rfl hp g
  exact ⟨_, ⟨_, rfl, hX⟩, rfl⟩

theorem base_surj (hx : Is (form T) (v.subst (Hom.base h).sub) x) :
    ∃ X, Is (form T) v X ∧ X.res (Hom.base h) = x := at_surj h hv _ hx

end Is

/-! ## Moving along a path -/

/-- Over the path `p` from `a` to `b`, the witness `x` of `v[a, refl a]` moves to the witness
`y` of `v[b, p]`: they are the two ends of a witness of `v`. -/
def Moves (Δ : LiveWorld S R) (v a b p : Tm S) (x y : W Δ) : Prop :=
  ∃ (A T : Ty S) (h : Δ.Has a A) (hp : Δ.Has p (.id A a b)) (_ : (Δ.path h).Has v T)
    (X : W (Δ.path h)), Is (form T) v X ∧ X.res (Hom.base h) = x ∧ X.res (Hom.at h hp) = y

namespace Moves

variable {x x' y y' : W Δ}

theorem right_unique (H : Moves Δ v a b p x y) (H' : Moves Δ v a b p x y') : y = y' := by
  obtain ⟨A, T, h, hp, hv, X, hX, rfl, rfl⟩ := H
  obtain ⟨A', T', h', hp', hv', X', hX', e, rfl⟩ := H'
  obtain rfl := h.unique h'
  obtain rfl := hv.unique hv'
  rw [Is.base_inj h hv hX' hX e]

theorem left_unique (H : Moves Δ v a b p x y) (H' : Moves Δ v a b p x' y) : x = x' := by
  obtain ⟨A, T, h, hp, hv, X, hX, rfl, rfl⟩ := H
  obtain ⟨A', T', h', hp', hv', X', hX', rfl, e⟩ := H'
  obtain rfl := h.unique h'
  obtain rfl := hv.unique hv'
  rw [Is.at_inj h hv hp hX' hX e]

theorem res (H : Moves Δ v a b p x y) (θ : Hom Δ' Δ) :
    Moves Δ' (v.subst (lift (lift θ.sub))) (a.subst θ.sub) (b.subst θ.sub) (p.subst θ.sub)
      (x.res θ) (y.res θ) := by
  obtain ⟨A, T, h, hp, hv, X, hX, rfl, rfl⟩ := H
  let m := Hom.over h θ (h.sub θ) rfl rfl
  have e : m.sub = lift (lift θ.sub) := Hom.over_sub h θ _ rfl rfl
  refine ⟨_, T.subst m.sub, h.sub θ, hp.sub' θ, ?_, X.res m, ?_, ?_, ?_⟩
  · rw [← e]; exact hv.sub m
  · rw [← e, form_subst]; exact hX.res m
  · rw [W.res_res, W.res_res, Hom.over_base_eq]
  · rw [W.res_res, W.res_res]
    exact congrArg (X.res ·) (Hom.over_at_eq h θ _ rfl rfl hp _ rfl rfl)

section Exists

variable (h : Δ.Has a A) (hp : Δ.Has p (.id A a b)) (hv : (Δ.path h).Has v T)
include h hp hv

theorem exists_right (hx : Is (form T) (v.subst (inst₂ a (.refl a))) x) :
    ∃ y, Moves Δ v a b p x y ∧ Is (form T) (v.subst (inst₂ b p)) y := by
  obtain ⟨X, hX, rfl⟩ := Is.base_surj h hv hx
  exact ⟨_, ⟨A, T, h, hp, hv, X, hX, rfl, rfl⟩, hX.res (Hom.at h hp)⟩

theorem exists_left (hy : Is (form T) (v.subst (inst₂ b p)) y) :
    ∃ x, Moves Δ v a b p x y ∧ Is (form T) (v.subst (inst₂ a (.refl a))) x := by
  obtain ⟨X, hX, rfl⟩ := Is.at_surj h hv hp hy
  exact ⟨_, ⟨A, T, h, hp, hv, X, hX, rfl, rfl⟩, hX.res (Hom.base h)⟩

end Exists

end Moves

/-- Moving keeps the form. -/
theorem Moves.form_eq {x y : W Δ} (H : Moves Δ v a b p x y) : x.1 = y.1 := by
  obtain ⟨_, _, _, _, _, _, _, rfl, rfl⟩ := H; rfl

/-- The data of the only witness with the property `P`. -/
def Val.desc : {s : Form} → (Val s Δ → Prop) → Val s Δ
  | .leaf, P => fun Δ' ρ v p => ∃ c, P c ∧ c Δ' ρ v p
  | .pair _ _, P => (desc fun x => ∃ y, P (x, y), desc fun y => ∃ x, P (x, y))
  | .fn _ _, P => fun Δ' ρ a x y => ∃ φ, P φ ∧ φ Δ' ρ a x y
  | .univ, P => fun Δ' ρ t => ∃ Q, P Q ∧ Q Δ' ρ t
  | .nat, P => ⟨fun j => ∃ N, P N ∧ N.down j⟩
  | .none, _ => ⟨⟩

theorem Val.desc_eq : ∀ {s : Form} {P : Val s Δ → Prop} {x : Val s Δ}, P x →
    (∀ x', P x' → x' = x) → desc P = x
  | .leaf, _, _, h, u => funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
      propext ⟨fun ⟨_, h', H⟩ => u _ h' ▸ H, fun H => ⟨_, h, H⟩⟩
  | .pair _ _, _, _, h, u => Prod.ext
      (desc_eq ⟨_, h⟩ fun _ ⟨_, h'⟩ => congrArg Prod.fst (u _ h'))
      (desc_eq ⟨_, h⟩ fun _ ⟨_, h'⟩ => congrArg Prod.snd (u _ h'))
  | .fn _ _, _, _, h, u => funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
      funext fun _ => propext ⟨fun ⟨_, h', H⟩ => u _ h' ▸ H, fun H => ⟨_, h, H⟩⟩
  | .univ, _, _, h, u => funext fun _ => funext fun _ => funext fun _ =>
      propext ⟨fun ⟨_, h', H⟩ => u _ h' ▸ H, fun H => ⟨_, h, H⟩⟩
  | .nat, _, _, h, u => congrArg ULift.up (funext fun _ =>
      propext ⟨fun ⟨_, h', H⟩ => u _ h' ▸ H, fun H => ⟨_, h, H⟩⟩)
  | .none, _, _, _, _ => rfl

/-- **Unique description.**  The only witness of the form `s` with the property `P`. -/
def W.desc (s : Form) (P : W Δ → Prop) : W Δ := ⟨s, Val.desc fun x => P ⟨s, x⟩⟩

theorem W.desc_eq {P : W Δ → Prop} {x : W Δ} (hs : x.1 = s) (h : P x)
    (u : ∀ x', P x' → x' = x) : desc s P = x := by
  subst hs
  exact congrArg (Sigma.mk x.1) (Val.desc_eq (x := x.2) h fun _ h' =>
    eq_of_heq (Sigma.mk.inj (u _ h')).2)

/-- Move a witness of `v[a, refl a]` along `p`. -/
def tr (Δ : LiveWorld S R) (v a b p : Tm S) (x : W Δ) : W Δ := .desc x.1 (Moves Δ v a b p x)

/-- Move a witness of `v[b, p]` back along `p`. -/
def trI (Δ : LiveWorld S R) (v a b p : Tm S) (y : W Δ) : W Δ :=
  .desc y.1 fun x => Moves Δ v a b p x y

/-- Move a witness of `a` along a path from `a` to `b`. -/
abbrev fwd (Δ : LiveWorld S R) (a b p : Tm S) : W Δ → W Δ := tr Δ (.var 1) a b p

/-- Move a witness of `b` back along a path from `a` to `b`. -/
abbrev bwd (Δ : LiveWorld S R) (a b p : Tm S) : W Δ → W Δ := trI Δ (.var 1) a b p

theorem Moves.tr_eq {x y : W Δ} (H : Moves Δ v a b p x y) : tr Δ v a b p x = y :=
  W.desc_eq H.form_eq.symm H fun _ H' => H'.right_unique H

theorem Moves.trI_eq {x y : W Δ} (H : Moves Δ v a b p x y) : trI Δ v a b p y = x :=
  W.desc_eq H.form_eq H fun _ H' => H'.left_unique H

section Ends

variable {x y : W Δ} (hp : Δ.Has p (.id A a b))
include hp

theorem exists_fwd (hx : Is (form A) a x) : ∃ y, Moves Δ (.var 1) a b p x y ∧ Is (form A) b y := by
  obtain ⟨_, h, _⟩ := hp.regular.2.id_inv
  have := Moves.exists_right h hp (Hom.end_ok h) (x := x) (by rwa [form_ren, form_ren])
  rwa [form_ren, form_ren] at this

theorem exists_bwd (hy : Is (form A) b y) : ∃ x, Moves Δ (.var 1) a b p x y ∧ Is (form A) a x := by
  obtain ⟨_, h, _⟩ := hp.regular.2.id_inv
  have := Moves.exists_left h hp (Hom.end_ok h) (y := y) (by rwa [form_ren, form_ren])
  rwa [form_ren, form_ren] at this

end Ends

theorem World.Hom.wk_at {k : Kind} (u : Exp S k) (h : Δ.Has a A) (hp : Δ.Has p (.id A a b)) :
    u.wk.wk.subst (Hom.at h hp).sub = u := Exp.wk_wk_inst₂ u b p

theorem World.Hom.wk_base {k : Kind} (u : Exp S k) (h : Δ.Has a A) :
    u.wk.wk.subst (Hom.base h).sub = u := Exp.wk_wk_inst₂ u a (.refl a)

theorem W.res_back_at (x : W Δ) (h : Δ.Has a A) (hp : Δ.Has p (.id A a b)) :
    (x.res (Hom.back h)).res (Hom.at h hp) = x := by
  rw [res_res, Hom.back_at, res_id]

theorem W.res_back_base (x : W Δ) (h : Δ.Has a A) :
    (x.res (Hom.back h)).res (Hom.base h) = x := res_back_at x h _

/-- A witness, over one more end and path. -/
theorem Is.back {u : Tm S} {x : W Δ} (hx : Is s u x) (h : Δ.Has a A) :
    Is s u.wk.wk (x.res (Hom.back h)) := by
  rw [← Hom.subst_back _ h]; exact hx.res _

/-- Moving along `refl a` changes nothing. -/
theorem Moves.refl (h : Δ.Has a A) (hv : (Δ.path h).Has v T) {x : W Δ}
    (hx : Is (form T) (v.subst (inst₂ a (.refl a))) x) : Moves Δ v a a (.refl a) x x := by
  obtain ⟨X, hX, rfl⟩ := Is.base_surj h hv hx
  exact ⟨A, T, h, .refl h.regular.2 h, hv, X, hX, rfl, rfl⟩

/-- Moving in a world with a path is determined at the start of the path. -/
theorem Moves.of_start {X : Ty S} {c q : Tm S} (h : Δ.Has c A)
    (hq : (Δ.path h).Has q (.id X a b)) {x y : W (Δ.path h)} (hx : Is (form X) a x)
    (hy : Is (form X) b y) (H : Moves Δ (.var 1) (a.subst (Hom.base h).sub)
      (b.subst (Hom.base h).sub) (q.subst (Hom.base h).sub) (x.res (Hom.base h))
      (y.res (Hom.base h))) : Moves (Δ.path h) (.var 1) a b q x y := by
  obtain ⟨y', H', hy'⟩ := exists_fwd hq hx
  have := (H'.res (Hom.base h)).right_unique H
  rwa [Is.base_inj h hq.regular.2.id_inv.2.2 hy' hy this] at H'

/-- **Connected paths move witnesses in the same way.** -/
theorem Moves.congr (e : Connected R Δ.ctx (.id A a b) p q) {x y : W Δ} (hx : Is (form A) a x)
    (H : Moves Δ (.var 1) a b p x y) : Moves Δ (.var 1) a b q x y := by
  obtain ⟨hp, hq⟩ := e.has
  obtain ⟨t, ht⟩ := e
  have w := Hom.end_ok hp
  obtain ⟨y', H', hy'⟩ := exists_fwd hp hx
  obtain rfl := H'.right_unique H
  have := Moves.of_start (X := A.wk.wk) hp w (x := x.res (Hom.back hp))
    (y := y'.res (Hom.back hp)) (by rw [form_ren, form_ren]; exact hx.back hp)
    (by rw [form_ren, form_ren]; exact hy'.back hp) (by
      rw [W.res_back_base, W.res_back_base, Hom.wk_base, Hom.wk_base]; exact H)
  have := this.res (Hom.at hp ht)
  rw [W.res_back_at, W.res_back_at, Hom.wk_at, Hom.wk_at] at this
  exact this

/-- A path that is connected to `refl a` moves nothing. -/
theorem Moves.of_refl (e : Connected R Δ.ctx (.id A a a) p (.refl a)) {x : W Δ}
    (hx : Is (form A) a x) : Moves Δ (.var 1) a a p x x := by
  obtain ⟨_, h, _⟩ := e.has.1.regular.2.id_inv
  exact (Moves.refl h (Hom.end_ok h) (by rwa [form_ren, form_ren])).congr e.flip hx

/-- **Moving along `map u p` is moving `u` along `p`.** -/
theorem Moves.map {X : Ty S} {u : Tm S} {x y : W Δ} (h : Δ.Has a A)
    (hu : (Δ.path h).Has u X.wk.wk) (H : Moves Δ u a b p x y) :
    Moves Δ (.var 1) (u.subst (inst₂ a (.refl a))) (u.subst (inst₂ b p)) (Tm.map X u a b p)
      x y := by
  obtain ⟨A', T, h', hp', hu', Y, hY, rfl, rfl⟩ := H
  obtain rfl := h.unique h'
  obtain rfl := hu.unique hu'
  have h₀ := hu.sub (Hom.base h)
  rw [Hom.wk_base] at h₀
  have hX := h₀.regular.2
  have hw : (Δ.path h).Has (u.subst (inst₂ a (.refl a))).wk.wk X.wk.wk :=
    h₀.wk₂ h
  obtain ⟨hq, e⟩ := jOver_spec h (.id hu.regular.2 hw hu)
    (d := .refl (u.subst (inst₂ a (.refl a)))) (by
      simp only [Exp.subst, Hom.wk_base]; exact .refl hX h₀)
  have hY₀ := hY.res (Hom.base h)
  rw [form_ren, form_ren] at hY₀
  simp only [Exp.subst, Hom.wk_base] at e
  have := (Moves.of_start h hq (x := (Y.res (Hom.base h)).res (Hom.back h))
    (by rw [form_ren, form_ren]; exact hY₀.back h) hY (by
      rw [W.res_back_base, Hom.wk_base]
      exact Moves.of_refl e hY₀)).res (Hom.at h hp')
  rw [W.res_back_at, Hom.wk_at] at this
  rw [Tm.map, ← jOver_inst₂]
  exact this

/-! ## Moving classes of paths in the base -/

theorem Is.cls {u : Tm S} {v : G.Vertex} (hp : Δ.Has p (.id .base u (.vertex v))) :
    Is .leaf u (⟨.leaf, cls Δ u v p⟩ : W Δ) := ⟨_, rfl, v, p, hp, rfl⟩

/-- Connected paths have the same class. -/
theorem cls_congr {u : Tm S} {v : G.Vertex}
    (e : Connected R Δ.ctx (.id .base u (.vertex v)) p q) : cls (R := R) Δ u v p = cls Δ u v q := by
  obtain ⟨hb, hu, hv⟩ := e.has.1.regular.2.id_inv
  exact cls_eq e.has.1 (.refl v)
    (e.flip.then (Connected.trans_refl Δ.ok hb hu hv e.has.1).flip)

/-- **A path from `a` to `b` in the base moves the class of `q` to that of `p⁻¹ ⬝ q`.** -/
theorem Moves.cls {v : G.Vertex} (hp : Δ.Has p (.id .base a b))
    (hq : Δ.Has q (.id .base a (.vertex v))) :
    Moves Δ (.var 1) a b p ⟨.leaf, cls Δ a v q⟩
      ⟨.leaf, cls Δ b v (Tm.trans .base b a (.vertex v) (Tm.symm .base a b p) q)⟩ := by
  obtain ⟨hb, h, hv⟩ := hq.regular.2.id_inv
  have ok := (Δ.path h).ok
  have hb' := Derivable.base (S := S) ok
  have hw : ∀ {t T}, Δ.Has t T → (Δ.path h).Has t.wk.wk T.wk.wk := (·.wk₂ h)
  have hv' := Derivable.vertex (R := R) (S := S) v ok
  have hr := Derivable.trans ok hb' (Hom.end_ok h) (hw h) hv'
    (.symm ok hb' (hw h) (Hom.end_ok h) (Hom.path_ok h)) (hw hq)
  refine ⟨_, _, h, hp, Hom.end_ok h, ⟨.leaf, DependentPath.cls _ _ v _⟩, Is.cls hr, ?_, ?_⟩
  · simp only [W.res, res_cls, Tm.trans_subst, Tm.symm_subst, Hom.wk_base]
    have hs := Connected.symm_refl Δ.ok hb h
    have hrf := Derivable.refl hb h
    refine congrArg _ (cls_congr (.then (.trans_congr Δ.ok hb h h hv hs.has.1 hs.has.2 hq hq hs
      (.rfl hq.regular.2 hq)) (.refl_trans Δ.ok hb h hv hq)))
  · simp only [W.res, res_cls, Tm.trans_subst, Tm.symm_subst, Hom.wk_at]
    rfl

end ComputationalPaths.DependentPath
