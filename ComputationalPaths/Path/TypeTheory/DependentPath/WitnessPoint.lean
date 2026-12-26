/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessTerm

/-!
# Points with their right witness

* `Point A Δ σ w t x`: `t : A[σ]` with its right witness `x`.
* `Point.fst`, `Point.snd`, `Point.app`, `Point.arg`: components, values and arguments.
* `Point.unique`: **a point of a type with a code has at most one right witness.**  Such a type
  has the base only in the arguments of functions and in the ends of paths.  In a collapsed calculus
  this holds for every type.  So a witness can be given by its properties, without choice: this is
  how `unpack` and recursion on numbers get theirs.
-/

namespace ComputationalPaths.DependentPath

attribute [local irreducible] World.path

open TypedPath Judgement LiveWorld
open World hiding Hom
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ Δ' Δ'' : LiveWorld S R} {A B T : Ty S} {a b c f p q t v : Tm S}
variable {σ : Nat → Tm S} {w : Nat → W Δ} {x x' y z z' : W Δ}

theorem _root_.ComputationalPaths.DependentPath.Exp.IsSmall.not_tm {t : Tm S} : ¬t.IsSmall := by
  cases t <;> exact fun h => h

theorem _root_.ComputationalPaths.DependentPath.Exp.IsSmall.of_subst : ∀ {k : Kind} {A : Exp S k}
    {σ : Nat → Tm S}, (A.subst σ).IsSmall → A.IsSmall := by
  intro k A
  induction A with
  | sig A B iA iB => exact fun h => ⟨iA h.1, iB h.2⟩
  | pi A B iA iB => exact fun h => ⟨iA h.1, iB h.2⟩
  | id A a b iA => exact fun h => iA (σ := _) h
  | base | fam | el | nat => intros; trivial
  | var i => intro σ h; exact h.not_tm.elim
  | _ => exact fun h => h.elim

/-- A type has a code if a type that it becomes by substitution has one. -/
theorem _root_.ComputationalPaths.DependentPath.Exp.HasCode.of_subst : ∀ {k : Kind} {A : Exp S k}
    {σ : Nat → Tm S}, (A.subst σ).HasCode → A.HasCode := by
  intro k A
  induction A with
  | sig A B iA iB => exact fun h => ⟨iA h.1, iB h.2⟩
  | pi A B _ iB => exact fun h => ⟨Exp.IsSmall.of_subst h.1, iB h.2⟩
  | id A a b => exact fun h => Exp.IsSmall.of_subst (A := A) h
  | fam | el | nat => intros; trivial
  | var i => intro σ h; exact h.isSmall.not_tm.elim
  | _ => exact fun h => h.elim

theorem thenSub_id (σ : Nat → Tm S) : thenSub σ (Hom.id Δ.toWorld).sub = σ :=
  funext fun _ => Exp.subst_var _

theorem resAll_id (w : Nat → W Δ) : resAll w (.id Δ.toWorld) = w := funext fun _ => W.res_id _

theorem subst_thenSub {k : Kind} (u : Exp S k) (σ τ : Nat → Tm S) :
    (u.subst σ).subst τ = u.subst (thenSub σ τ) := Exp.subst_subst u σ τ

theorem lift_cons {k : Kind} (u : Exp S k) (a : Tm S) (σ τ : Nat → Tm S) :
    (u.subst (lift σ)).subst (cons a τ) = u.subst (cons a (thenSub σ τ)) := by
  rw [Exp.subst_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | i)
  · rfl
  · exact Exp.subst_ren _ _ _

theorem lift_inst {k : Kind} (u : Exp S k) (a : Tm S) (σ : Nat → Tm S) :
    (u.subst (lift σ)).subst (inst a) = u.subst (cons a σ) := by
  rw [lift_cons, show thenSub σ .var = σ from funext fun _ => Exp.subst_var _]

theorem thenSub_assoc (τ σ ρ : Nat → Tm S) :
    thenSub (thenSub τ σ) ρ = thenSub τ (thenSub σ ρ) := funext fun _ => Exp.subst_subst _ _ _

theorem wit_subst (t : Tm S) {τ : Nat → Tm S} (h : ∀ i, Natural (τ i) Δ σ w) :
    wit (t.subst τ) Δ σ w = wit t Δ (thenSub τ σ) fun i => wit (τ i) Δ σ w := sem_subst t h

/-- `t : A[σ]` with its witness `x`, which is the right one. -/
structure Point (A : Ty S) (Δ : LiveWorld S R) (σ : Nat → Tm S) (w : Nat → W Δ) (t : Tm S)
    (x : W Δ) : Prop where
  /-- The term is typed. -/
  has : Δ.Has t (A.subst σ)
  /-- `x` is a witness. -/
  is : Is (form A) t x
  /-- It is the right one. -/
  fits : Fits A Δ σ w t x

/-! ## Functions given by their values -/

theorem W.fn_rel {s t : Form} {P : ∀ Δ' : LiveWorld S R, Hom Δ' Δ → Tm S → W Δ' → W Δ' → Prop}
    {ρ : Hom Δ' Δ} {x y : W Δ'} :
    (W.fn s t P).Rel ρ a x y ↔ x.1 = s ∧ y.1 = t ∧ P Δ' ρ a x y := by
  constructor
  · rintro ⟨s', t', φ, u, v, e, rfl, rfl, h⟩
    obtain ⟨e₁, e⟩ := Sigma.mk.inj e
    obtain ⟨rfl, rfl⟩ := Form.fn.inj e₁
    obtain rfl := eq_of_heq e
    exact ⟨rfl, rfl, h⟩
  · rintro ⟨rfl, rfl, h⟩
    exact ⟨_, _, _, _, _, rfl, rfl, rfl, h⟩

theorem Is.form_eq {s : Form} {u : Tm S} (h : Is s u x) : x.1 = s := by
  obtain ⟨_, rfl, _⟩ := h; rfl

/-! ## Components, values and arguments -/

theorem Point.fst (P : Point (.sig A B) Δ σ w t x) : Point A Δ σ w (.fst t) x.fst :=
  ⟨.fst P.has.regular.2.sig_inv.1 P.has.regular.2.sig_inv.2 P.has, P.is.fst, P.fits.1⟩

theorem Point.snd (P : Point (.sig A B) Δ σ w t x) :
    Point B Δ (cons (.fst t) σ) (cons x.fst w) (.snd t) x.snd := by
  refine ⟨?_, P.is.snd, P.fits.2⟩
  have := Derivable.snd P.has.regular.2.sig_inv.1 P.has.regular.2.sig_inv.2 P.has
  rwa [lift_inst] at this

/-- The argument of a function at which its witness has a value. -/
theorem Point.arg {ρ : Hom Δ' Δ} {x y : W Δ'} (P : Point (.pi A B) Δ σ w f z)
    (r : z.Rel ρ c x y) : Point A Δ' (thenSub σ ρ.sub) (resAll w ρ) c x := by
  obtain ⟨⟨⟨T, hT⟩, hx, _⟩, _⟩ := P.is.rel r
  refine ⟨?_, hx, P.fits.2 _ _ _ _ _ r⟩
  rw [← subst_thenSub]; exact Has.arg_ok (P.has.sub ρ) hT

/-- The value of a function at the right witness of an argument. -/
theorem Point.app {ρ : Hom Δ' Δ} {x : W Δ'} (P : Point (.pi A B) Δ σ w f z)
    (Q : Point A Δ' (thenSub σ ρ.sub) (resAll w ρ) c x) : ∃ y, z.Rel ρ c x y ∧
      Point B Δ' (cons c (thenSub σ ρ.sub)) (cons x (resAll w ρ)) (.app (f.subst ρ.sub) c) y := by
  obtain ⟨y, h, h'⟩ := P.fits.1 Δ' ρ c x Q.has Q.is Q.fits
  refine ⟨y, h, ?_, (P.is.rel h).1.2.2, h'⟩
  have := Has.ap (P.has.sub ρ) (c := c) (by rw [subst_thenSub]; exact Q.has)
  rwa [lift_inst, lift_cons] at this

/-- The value of a function in the world itself. -/
theorem Point.app' (P : Point (.pi A B) Δ σ w f z) (Q : Point A Δ σ w c x) :
    ∃ y, z.Rel (.id Δ.toWorld) c x y ∧ Point B Δ (cons c σ) (cons x w) (.app f c) y := by
  have := P.app (ρ := .id Δ.toWorld) (c := c) (x := x) (by rwa [thenSub_id, resAll_id])
  rwa [thenSub_id, resAll_id, show f.subst (Hom.id Δ.toWorld).sub = f from Exp.subst_var _] at this

/-! ## Right witnesses are unique -/

/-- **A point of a type with a code has at most one right witness.**  In a collapsed calculus this
holds for all types. -/
theorem Point.unique_or : ∀ {k : Kind} (A : Exp S k), A.HasCode ∨ Collapsed S R → match k, A with
    | .ty, A => ∀ {Δ : LiveWorld S R} {σ : Nat → Tm S} {w : Nat → W Δ} {t : Tm S} {x x' : W Δ},
        Point A Δ σ w t x → Point A Δ σ w t x' → x = x'
    | .tm, _ => True := by
  intro k A
  induction A with
  | fam => intro _ _ _ _ _ _ _ P P'; exact (Is.none.1 P.is).trans (Is.none.1 P'.is).symm
  | id => intro _ _ _ _ _ _ _ P P'; exact (Is.none.1 P.is).trans (Is.none.1 P'.is).symm
  | el => intro _ _ _ _ _ _ _ P P'; exact (Is.none.1 P.is).trans (Is.none.1 P'.is).symm
  | sig A B iA iB =>
      intro hc Δ σ w t x x' P P'
      have e := iA (hc.imp_left And.left) P.fst P'.fst
      have p := P'.snd
      rw [← e] at p
      rw [P.is.eta, P'.is.eta, e, iB (hc.imp_left And.right) P.snd p]
  | pi A B _ iB =>
      intro hc Δ σ w f z z' P P'
      have key : ∀ {z z' : W Δ}, Point (.pi A B) Δ σ w f z → Point (.pi A B) Δ σ w f z' →
          ∀ Δ' (ρ : Hom Δ' Δ) a x y, z.Rel ρ a x y → z'.Rel ρ a x y := by
        intro z z' P P' Δ' ρ a x y r
        obtain ⟨y₁, r₁, p₁⟩ := P.app (P.arg r)
        obtain ⟨y₂, r₂, p₂⟩ := P'.app (P.arg r)
        rwa [P.is.rel_unique r r₁, iB (hc.imp_left And.right) p₁ p₂]
      exact P.is.fn_ext P'.is fun Δ' ρ a x y => ⟨key P P' _ _ _ _ _, key P' P _ _ _ _ _⟩
  | nat =>
      intro _ Δ σ w t x x' P P'
      obtain ⟨k, rfl, e⟩ := Is.nat.1 P.is
      obtain ⟨k', rfl, e'⟩ := Is.nat.1 P'.is
      exact W.num_eq_iff.2 (Δ.numeral_eq_or (e.flip.then e'))
  | base =>
      intro hc Δ σ w t x x' P P'
      have hc := hc.resolve_left id
      obtain ⟨_, rfl, v, p, _, rfl⟩ := P.is
      obtain ⟨_, rfl, v', p', _, rfl⟩ := P'.is
      rw [hc.cls_eq t t v v' p p']
  | univ =>
      intro hc Δ σ w t x x' P P'
      have hc := hc.resolve_left id
      exact P.is.el_ext P'.is fun Δ' ρ c => ⟨fun h => P'.is.el_collapsed hc (P.is.el h).1,
        fun h => P.is.el_collapsed hc (P'.is.el h).1⟩
  | _ => intro; trivial

/-- **A point of a type with a code has at most one right witness.** -/
theorem Point.unique : ∀ {k : Kind} (A : Exp S k), A.HasCode → match k, A with
    | .ty, A => ∀ {Δ : LiveWorld S R} {σ : Nat → Tm S} {w : Nat → W Δ} {t : Tm S} {x x' : W Δ},
        Point A Δ σ w t x → Point A Δ σ w t x' → x = x'
    | .tm, _ => True := fun A hc => Point.unique_or A (.inl hc)

theorem Point.right_eq (hc : A.HasCode) (P : Point A Δ σ w t x) :
    W.right (form A) (sem A Δ σ w).down t = x :=
  W.desc_eq P.is.form_eq ⟨P.is, P.fits⟩ fun _ h => Point.unique A hc ⟨P.has, h.1, h.2⟩ P

end ComputationalPaths.DependentPath
