/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessPoint

/-!
# Right witnesses move along paths

* `WEnv Γ Δ σ w`: right witnesses `w` of the terms `σ` for the variables of `Γ`.
* `TyOk R Γ A`: the right witnesses of the points of `A` are stable under maps of worlds, and
  a witness over a path is right if it is right at the start.  `TyOk.of_end` says that it is
  enough to be right at any end.  In a collapsed calculus each point of a type with a code has a
  right witness (`TyOk.total`); this is a hypothesis that never holds, but the proof that it never
  holds uses choice, and this file does not.  Each form of type has this property (`TyOk.sig`,
  `TyOk.id`, `TyOk.pi`, `TyOk.fam`), and `WitnessUniverse.lean` has those of the universe.
* `TmOk R Γ t A`: the witness of `t` is a right one, and it commutes with maps of worlds.
* `Moves.fits_iff`: a path moves right witnesses to right witnesses, in both directions.
* `TyOk.subst`, `TmOk.subst`: both properties are stable under substitution.
-/

namespace ComputationalPaths.DependentPath

attribute [local irreducible] World.path

open TypedPath Judgement LiveWorld
open World hiding Hom
open DependentPath (cons)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ Δ' Δ'' : LiveWorld S R} {Γ : Ctx S} {A B T : Ty S} {a b c p q t v : Tm S}
variable {σ : Nat → Tm S} {w : Nat → W Δ} {x y : W Δ}

/-! ## Environments -/

/-- The terms `σ` for the variables of `Γ`, with their right witnesses `w`.  This holds in all
worlds over `Δ`. -/
def WEnv (Γ : Ctx S) (Δ : LiveWorld S R) (σ : Nat → Tm S) (w : Nat → W Δ) : Prop :=
  ∀ {Δ' : LiveWorld S R} (θ : Hom Δ' Δ) {i : Nat} {A : Ty S}, Lookup Γ i A →
    Point A Δ' (thenSub σ θ.sub) (resAll w θ) ((σ i).subst θ.sub) ((w i).res θ)

namespace WEnv

theorem point (e : WEnv Γ Δ σ w) {i : Nat} (l : Lookup Γ i A) : Point A Δ σ w (σ i) (w i) := by
  have := e (.id Δ.toWorld) l
  rwa [thenSub_id, resAll_id, W.res_id, Hom.id, Exp.subst_var] at this

theorem sub (e : WEnv Γ Δ σ w) : SubOk R Γ Δ.ctx σ := fun _ _ l => (e.point l).has

theorem res (e : WEnv Γ Δ σ w) (θ : Hom Δ' Δ) : WEnv Γ Δ' (thenSub σ θ.sub) (resAll w θ) := by
  intro Δ'' ρ i A l
  rw [thenSub_comp, resAll_comp, subst_thenSub, W.res_res]
  exact e (θ.comp ρ) l

theorem ty (e : WEnv Γ Δ σ w) (h : Derivable R (.ty Γ A)) : Derivable R (.ty Δ.ctx (A.subst σ)) :=
  h.subStable _ _ Δ.ok e.sub

theorem tm (e : WEnv Γ Δ σ w) (h : Derivable R (.tm Γ t A)) : Δ.Has (t.subst σ) (A.subst σ) :=
  h.subStable _ _ Δ.ok e.sub

theorem nil (Δ : LiveWorld S R) (σ : Nat → Tm S) (w : Nat → W Δ) : WEnv [] Δ σ w :=
  fun _ _ _ l => nomatch l

end WEnv

/-! ## What the gluing says about types and terms -/

/-- The right witnesses of the points of `A` are stable under maps of worlds, and a witness
over a path is right if it is right at the start. -/
structure TyOk (R : Relations G) (Γ : Ctx S) (A : Ty S) : Prop where
  /-- Stability. -/
  mono : ∀ {Δ : LiveWorld S R} {σ : Nat → Tm S} {w : Nat → W Δ} {t : Tm S} {x : W Δ}, WEnv Γ Δ σ w →
    Point A Δ σ w t x → ∀ {Δ' : LiveWorld S R} (θ : Hom Δ' Δ),
      Fits A Δ' (thenSub σ θ.sub) (resAll w θ) (t.subst θ.sub) (x.res θ)
  /-- From the start of a path to the path. -/
  start : ∀ {Δ : LiveWorld S R} {A' : Ty S} {a' : Tm S} (h : Δ.Has a' A') {σ : Nat → Tm S}
    {w : Nat → W (Δ.path h)} {t : Tm S} {x : W (Δ.path h)}, WEnv Γ (Δ.path h) σ w →
      (Δ.path h).Has t (A.subst σ) → Is (form A) t x →
      Fits A Δ (thenSub σ (Hom.base h).sub) (resAll w (Hom.base h)) (t.subst (Hom.base h).sub)
        (x.res (Hom.base h)) → Fits A (Δ.path h) σ w t x
  /-- In a collapsed calculus each point of a type with a code has a right witness. -/
  total : Collapsed S R → A.HasCode → ∀ {Δ : LiveWorld S R} {σ : Nat → Tm S} {w : Nat → W Δ}
    {t : Tm S}, WEnv Γ Δ σ w → Δ.Has t (A.subst σ) → ∃ x, Is (form A) t x ∧ Fits A Δ σ w t x

/-- The witness of `t` is a right witness, and it commutes with maps of worlds. -/
structure TmOk (R : Relations G) (Γ : Ctx S) (t : Tm S) (A : Ty S) : Prop where
  /-- It is a witness. -/
  is : ∀ {Δ : LiveWorld S R} {σ : Nat → Tm S} {w : Nat → W Δ}, WEnv Γ Δ σ w →
    Is (form A) (t.subst σ) (wit t Δ σ w)
  /-- It is the right one. -/
  fits : ∀ {Δ : LiveWorld S R} {σ : Nat → Tm S} {w : Nat → W Δ}, WEnv Γ Δ σ w →
    Fits A Δ σ w (t.subst σ) (wit t Δ σ w)
  /-- It commutes with maps of worlds. -/
  natural : ∀ {Δ : LiveWorld S R} {σ : Nat → Tm S} {w : Nat → W Δ}, WEnv Γ Δ σ w → Natural t Δ σ w

namespace TyOk

theorem point_res (hA : TyOk R Γ A) (e : WEnv Γ Δ σ w) (h : Point A Δ σ w t x) (θ : Hom Δ' Δ) :
    Point A Δ' (thenSub σ θ.sub) (resAll w θ) (t.subst θ.sub) (x.res θ) :=
  ⟨subst_thenSub A σ _ ▸ h.has.sub θ, h.is.res θ, hA.mono e h θ⟩

theorem _root_.ComputationalPaths.DependentPath.WEnv.cons (e : WEnv Γ Δ σ w) (hA : TyOk R Γ A)
    (h : Point A Δ σ w t x) : WEnv (A :: Γ) Δ (cons t σ) (cons x w) := by
  intro Δ' θ i B l
  rw [thenSub_cons, resAll_cons]
  have key : ∀ {B : Ty S} {s : Tm S} {y : W Δ'},
      Point B Δ' (thenSub σ θ.sub) (resAll w θ) s y →
      Point B.wk Δ' (DependentPath.cons (t.subst θ.sub) (thenSub σ θ.sub))
        (DependentPath.cons (x.res θ) (resAll w θ)) s y := fun h =>
    ⟨by rw [wk_subst_cons]; exact h.has, by rw [form_ren]; exact h.is, by
      rw [Fits, sem_wk]; exact h.fits⟩
  cases l with
  | zero => exact key (hA.point_res e h θ)
  | succ l => exact key (e θ l)

section Along

variable {A' : Ty S} {a' b' p' : Tm S} (h : Δ.Has a' A') (hp : Δ.Has p' (.id A' a' b'))
  {w : Nat → W (Δ.path h)} {x : W (Δ.path h)}

/-- A witness over a path is right if it is right at some end. -/
theorem of_end (hA : TyOk R Γ A) (e : WEnv Γ (Δ.path h) σ w) (ht : (Δ.path h).Has t (A.subst σ))
    (hx : Is (form A) t x) (H : Fits A Δ (thenSub σ (Hom.at h hp).sub) (resAll w (Hom.at h hp))
      (t.subst (Hom.at h hp).sub) (x.res (Hom.at h hp))) : Fits A (Δ.path h) σ w t x := by
  refine hA.start h e ht hx (Hom.chain h (fun θ => Fits A Δ (thenSub σ θ.sub) (resAll w θ)
    (t.subst θ.sub) (x.res θ)) (fun h' hp' m H => ?_) hp H)
  have hm : (Δ.path h').Has (t.subst m.sub) (A.subst (thenSub σ m.sub)) :=
    subst_thenSub A σ _ ▸ ht.sub m
  rw [← thenSub_comp, ← resAll_comp, ← W.res_res, Hom.subst_comp] at H ⊢
  exact hA.mono (e.res m) ⟨hm, hx.res m, hA.start h' (e.res m) hm (hx.res m) H⟩ _

end Along

/-! ### Types of the calculus -/

theorem base : TyOk R Γ .base :=
  ⟨by intros; trivial, by intros; trivial, fun _ h => h.elim⟩

theorem nat : TyOk R Γ .nat :=
  ⟨by intros; trivial, by intros; trivial, fun hc _ _ _ _ _ _ ht =>
    ⟨.num 0, Is.nat.2 ⟨0, rfl, (hc.zero ht).flip⟩, trivial⟩⟩

theorem sig (hA : TyOk R Γ A) (hB : TyOk R (A :: Γ) B) : TyOk R Γ (.sig A B) := by
  have split : ∀ {Δ : LiveWorld S R} {σ : Nat → Tm S} {w : Nat → W Δ} {t : Tm S} {x : W Δ},
      WEnv Γ Δ σ w → Δ.Has t ((Exp.sig A B).subst σ) → Is (form (Exp.sig A B)) t x →
        Fits A Δ σ w (.fst t) x.fst → Point A Δ σ w (.fst t) x.fst ∧
          Δ.Has (.snd t) (B.subst (DependentPath.cons (.fst t) σ)) := by
    intro Δ σ w t x e ht hx hf
    obtain ⟨tA, tB'⟩ := ht.regular.2.sig_inv
    refine ⟨⟨.fst tA tB' ht, hx.fst, hf⟩, ?_⟩
    have := Derivable.snd tA tB' ht
    rwa [lift_inst] at this
  constructor
  · intro Δ σ w t x e h Δ' θ
    obtain ⟨p₁, h₂⟩ := split e h.has h.is h.fits.1
    refine ⟨?_, ?_⟩
    · rw [← W.res_fst]; exact hA.mono e p₁ θ
    · have := hB.mono (e.cons hA p₁) ⟨h₂, h.is.snd, h.fits.2⟩ θ
      rwa [thenSub_cons, resAll_cons, W.res_fst, W.res_snd] at this
  · intro Δ A' a' h σ w t x e ht hx H
    have h₁ := hA.start h e (.fst ht.regular.2.sig_inv.1 ht.regular.2.sig_inv.2 ht) hx.fst (by
      rw [W.res_fst]; exact H.1)
    obtain ⟨p₁, h₂⟩ := split e ht hx h₁
    refine ⟨h₁, hB.start h (e.cons hA p₁) h₂ hx.snd ?_⟩
    rw [thenSub_cons, resAll_cons, W.res_fst, W.res_snd]; exact H.2
  · intro hcol hc Δ σ w t e ht
    obtain ⟨tA, tB⟩ := ht.regular.2.sig_inv
    obtain ⟨x, hx, fx⟩ := hA.total hcol hc.1 e (.fst tA tB ht)
    have ht' := Derivable.snd tA tB ht
    rw [lift_inst] at ht'
    obtain ⟨y, hy, fy⟩ := hB.total hcol hc.2 (e.cons hA ⟨.fst tA tB ht, hx, fx⟩) ht'
    exact ⟨.pair x y, .pair hx hy, fx, fy⟩

/-- A function that has a value at some end of a path has a value along the path. -/
theorem _root_.ComputationalPaths.DependentPath.Is.rel_of_end {s r : Form} {f z : _}
    {A' : Ty S} {a' b' p' : Tm S} (hz : Is (.fn s r) f z) (h : Δ'.Has a' A')
    (hp : Δ'.Has p' (.id A' a' b')) {ρ : Hom (Δ'.path h) Δ} {x : W (Δ'.path h)} {y : W Δ'}
    (hT : ∃ T, (Δ'.path h).Has (.app (f.subst ρ.sub) c) T) (hx : Is s c x)
    (H : z.Rel (ρ.comp (Hom.at h hp)) (c.subst (Hom.at h hp).sub) (x.res (Hom.at h hp)) y) :
    ∃ y', z.Rel ρ c x y' ∧ y'.res (Hom.at h hp) = y := by
  obtain ⟨y₀, H₀⟩ := Hom.chain h (fun θ => ∃ y, z.Rel (ρ.comp θ) (c.subst θ.sub) (x.res θ) y)
    (fun h' hp' m ⟨y, hy⟩ => by
      rw [← Hom.assoc, Hom.subst_comp, ← W.res_res] at hy ⊢
      obtain ⟨y', hy'⟩ := hz.rel_path h' (ρ := ρ.comp m) (by
        obtain ⟨T, hT⟩ := hT
        have := hT.sub m
        rw [Exp.subst, ← Hom.subst_comp] at this
        exact ⟨_, this⟩) (hx.res m) hy
      exact ⟨_, (hz.rel hy').2 (Hom.at h' hp')⟩) hp ⟨y, H⟩
  obtain ⟨y', hy'⟩ := hz.rel_path h hT hx H₀
  exact ⟨y', hy', hz.rel_unique ((hz.rel hy').2 (Hom.at h hp)) H⟩

theorem pi (hA : TyOk R Γ A) (hB : TyOk R (A :: Γ) B) : TyOk R Γ (.pi A B) := by
  constructor
  · intro Δ σ w f z e h Δ' θ
    obtain ⟨H, H'⟩ := h.fits
    constructor
    · intro Δ'' ρ c x hc hx hf
      rw [thenSub_comp, resAll_comp] at hf ⊢
      rw [thenSub_comp] at hc
      obtain ⟨y, hy, hy'⟩ := H Δ'' (θ.comp ρ) c x hc hx hf
      rw [Hom.subst_comp] at hy'
      exact ⟨y, W.rel_res.2 hy, hy'⟩
    · intro Δ'' ρ c x y hy
      rw [thenSub_comp, resAll_comp]
      exact H' _ _ _ _ _ (W.rel_res.1 hy)
  · intro Δ A' a' h σ w f z e hf hz ⟨H, H'⟩
    obtain ⟨_, hX, _⟩ := hf.regular.2.pi_inv
    obtain ⟨u, k, F⟩ := exists_universal_filler h hX
    have ty : ∀ {Δ'} {ρ : Hom Δ' (Δ.path h)} {c : Tm S}, Δ'.Has c ((A.subst σ).subst ρ.sub) →
        ∃ T, Δ'.Has (.app (f.subst ρ.sub) c) T := fun {_ ρ _} hc => ⟨_, Has.ap (hf.sub ρ) hc⟩
    have tB : ∀ {Δ'} {ρ : Hom Δ' (Δ.path h)} {c : Tm S}, Δ'.Has c ((A.subst σ).subst ρ.sub) →
        Δ'.Has (.app (f.subst ρ.sub) c) (B.subst (cons c (thenSub σ ρ.sub))) :=
      fun {Δ' ρ c} hc => by
        have := Has.ap (hf.sub ρ) hc
        rwa [lift_inst, lift_cons] at this
    -- the property of the points over the path
    let Q : ∀ {Δ' : LiveWorld S R}, Hom Δ' (Δ.path h) → Tm S → Val (form A) Δ' → Prop :=
      fun {Δ'} ρ c x => (Fits A Δ' (thenSub σ ρ.sub) (resAll w ρ) c ⟨_, x⟩ →
          ∃ y, z.Rel ρ c ⟨_, x⟩ y ∧ Fits B Δ' (cons c (thenSub σ ρ.sub))
            (cons ⟨_, x⟩ (resAll w ρ)) (.app (f.subst ρ.sub) c) y) ∧
        ∀ y, z.Rel ρ c ⟨_, x⟩ y → Fits A Δ' (thenSub σ ρ.sub) (resAll w ρ) c ⟨_, x⟩
    have key : ∀ {Δ'} {ρ : Hom Δ' (Δ.path h)} {c : Tm S} {x : Val (form A) Δ'},
        Δ'.Has c ((A.subst σ).subst ρ.sub) → Good (form A) c x → Q ρ c x := by
      refine points_ind F hX (Lifts.all _) (form_subst A σ) Q ?_ ?_ ?_
      · intro Δ' A' a' b' p' h' hp' ρ c x hc hx ⟨q, q'⟩
        have hc' := hc
        rw [subst_thenSub] at hc'
        have ex : Is (form A) c (⟨_, x⟩ : W (Δ'.path h')) := ⟨_, rfl, hx⟩
        have eρ : WEnv Γ (Δ'.path h') (thenSub σ ρ.sub) (resAll w ρ) := e.res ρ
        constructor
        · intro H
          have H : Fits A Δ' _ _ _ (W.res (Hom.at h' hp') ⟨_, x⟩) := H
          rw [← thenSub_comp, ← resAll_comp] at H
          have fA := hA.of_end h' hp' eρ hc' ex H
          obtain ⟨y, hy, fB⟩ := q fA
          obtain ⟨⟨_, _, iy⟩, n⟩ := hz.rel hy
          have := hB.mono (eρ.cons hA ⟨hc', ex, fA⟩) ⟨tB hc, iy, fB⟩ (Hom.at h' hp')
          rw [thenSub_cons, resAll_cons, thenSub_comp, resAll_comp, Exp.subst,
            ← Hom.subst_comp] at this
          exact ⟨_, n _, this⟩
        · intro y hy
          obtain ⟨y', hy', _⟩ := hz.rel_of_end h' hp' (ty hc) ex hy
          have := hA.mono eρ ⟨hc', ex, q' _ hy'⟩ (Hom.at h' hp')
          rwa [thenSub_comp, resAll_comp] at this
      · intro Δ' A' a' h' ρ c x hc hx ⟨q, q'⟩
        have hc' := hc
        rw [subst_thenSub] at hc'
        have ex : Is (form A) c (⟨_, x⟩ : W (Δ'.path h')) := ⟨_, rfl, hx⟩
        have eρ : WEnv Γ (Δ'.path h') (thenSub σ ρ.sub) (resAll w ρ) := e.res ρ
        constructor
        · intro fA
          have := hA.mono eρ ⟨hc', ex, fA⟩ (Hom.base h')
          rw [thenSub_comp, resAll_comp] at this
          obtain ⟨y₀, hy₀, fB⟩ := q this
          obtain ⟨y, hy⟩ := hz.rel_path h' (ty hc) ex hy₀
          obtain ⟨⟨_, _, iy⟩, n⟩ := hz.rel hy
          obtain rfl := hz.rel_unique hy₀ (n _)
          refine ⟨y, hy, hB.start h' (eρ.cons hA ⟨hc', ex, fA⟩) (tB hc) iy ?_⟩
          rw [thenSub_cons, resAll_cons, thenSub_comp, resAll_comp, Exp.subst,
            ← Hom.subst_comp]
          exact fB
        · intro y hy
          have := q' _ ((hz.rel hy).2 (Hom.base h'))
          rw [← thenSub_comp, ← resAll_comp] at this
          exact hA.start h' eρ hc' ex this
      · intro Δ' θ c x hc hx
        rw [subst_thenSub, ← thenSub_comp] at hc
        have H := H Δ' θ c ⟨_, x⟩ hc ⟨_, rfl, hx⟩
        have H' := H' Δ' θ c ⟨_, x⟩
        rw [thenSub_comp, resAll_comp, ← Hom.subst_comp] at H
        rw [thenSub_comp, resAll_comp] at H'
        exact ⟨fun h => let ⟨y, hy, f⟩ := H h; ⟨y, W.rel_res.1 hy, f⟩,
          fun y hy => H' y (W.rel_res.2 hy)⟩
    refine ⟨fun Δ' ρ c x hc hx hf => ?_, fun Δ' ρ c x y hy => ?_⟩
    · obtain ⟨x, rfl, hx⟩ := hx
      exact (key (by rwa [subst_thenSub]) hx).1 hf
    · obtain ⟨⟨T, hT⟩, ⟨x, rfl, hx⟩, _⟩ := (hz.rel hy).1
      exact (key (Has.arg_ok (hf.sub ρ) hT) hx).2 y hy
  · -- in a collapsed calculus, the function that sends right witnesses to right witnesses
    intro hcol hc Δ σ w f e hf
    let z : W Δ := W.fn (form A) (form B) fun Δ' ρ c x y =>
      Point A Δ' (thenSub σ ρ.sub) (resAll w ρ) c x ∧
        Point B Δ' (cons c (thenSub σ ρ.sub)) (cons x (resAll w ρ)) (.app (f.subst ρ.sub) c) y
    have tB : ∀ {Δ'} {ρ : Hom Δ' Δ} {c : Tm S}, Δ'.Has c (A.subst (thenSub σ ρ.sub)) →
        Δ'.Has (.app (f.subst ρ.sub) c) (B.subst (cons c (thenSub σ ρ.sub))) :=
      fun {Δ' ρ c} hc => by
        rw [← subst_thenSub] at hc
        have := Has.ap (hf.sub ρ) hc
        rwa [lift_inst, lift_cons] at this
    have ex : ∀ {Δ'} {ρ : Hom Δ' Δ} {c : Tm S} {x : W Δ'},
        Point A Δ' (thenSub σ ρ.sub) (resAll w ρ) c x → ∃ y,
          Point B Δ' (cons c (thenSub σ ρ.sub)) (cons x (resAll w ρ)) (.app (f.subst ρ.sub) c) y :=
      fun {Δ' ρ c x} P =>
        let ⟨y, hy, fy⟩ := hB.total hcol hc.2 (WEnv.cons (e.res ρ) hA P) (tB P.has)
        ⟨y, tB P.has, hy, fy⟩
    refine ⟨z, ⟨_, rfl, fun Δ' ρ a x y ⟨P, Q⟩ => ⟨⟨⟨_, Q.has⟩, ?_, ?_⟩, fun Δ'' θ => ⟨?_, ?_⟩⟩,
      fun Δ' ρ a x y y' ⟨_, Q⟩ ⟨_, Q'⟩ => ?_,
      fun Δ' A' a' h ρ c x y ⟨T, hT⟩ hx ⟨P, _⟩ => ?_⟩, ?_, ?_⟩
    · obtain ⟨_, e, g⟩ := P.is; obtain rfl := eq_of_heq (Sigma.mk.inj e).2; exact g
    · obtain ⟨_, e, g⟩ := Q.is; obtain rfl := eq_of_heq (Sigma.mk.inj e).2; exact g
    · have := hA.point_res (e.res ρ) P θ
      rwa [thenSub_comp, resAll_comp] at this
    · have := hB.point_res (WEnv.cons (e.res ρ) hA P) Q θ
      rwa [thenSub_cons, resAll_cons, thenSub_comp, resAll_comp, Exp.subst,
        ← Hom.subst_comp] at this
    · exact eq_of_heq (Sigma.mk.inj (Point.unique_or B (.inr hcol) Q Q')).2
    · have hc := Has.arg_ok (hf.sub ρ) hT
      rw [subst_thenSub] at hc
      have ix : Is (form A) c (⟨_, x⟩ : W (Δ'.path h)) := ⟨_, rfl, hx⟩
      have fx := P.fits
      rw [← thenSub_comp, ← resAll_comp] at fx
      have P' : Point A (Δ'.path h) (thenSub σ ρ.sub) (resAll w ρ) c ⟨_, x⟩ :=
        ⟨hc, ix, hA.start h (e.res ρ) hc ix fx⟩
      obtain ⟨y', Q⟩ := ex P'
      obtain ⟨y', rfl, _⟩ := Q.is
      exact ⟨y', P', Q⟩
    · intro Δ' ρ c x hc hx fx
      obtain ⟨y, Q⟩ := ex (ρ := ρ) ⟨hc, hx, fx⟩
      exact ⟨y, W.fn_rel.2 ⟨hx.form_eq, Q.is.form_eq, ⟨hc, hx, fx⟩, Q⟩, Q.fits⟩
    · intro Δ' ρ c x y h
      exact (W.fn_rel.1 h).2.2.1.fits

theorem fam {F : S.Sym} (ta : Derivable R (.tm Γ a .base)) : TyOk R Γ (.fam F a) := by
  constructor
  · intro Δ σ w t x e h Δ' θ
    refine h.fits.imp_left fun ⟨v, y, p, hp, H⟩ => ?_
    have := H.sub θ
    simp only [Exp.subst, Tm.transport_subst, subst_thenSub] at this
    exact ⟨v, y, _, subst_thenSub a σ _ ▸ hp.sub' θ, this⟩
  · intro Δ A' a' h σ w t x e ht hx
    refine Or.imp_left fun ⟨v, y, p, hp, H⟩ => ?_
    have ok := (Δ.path h).ok
    have ta' := e.tm ta
    have hb := Derivable.base (S := S) ok
    rw [← subst_thenSub] at hp H
    obtain ⟨hq, hq'⟩ := jOver_spec h (.id hb (.vertex v ok) ta') hp
    have hF : ∀ {Δ : LiveWorld S R}, Derivable R (.ty (.base :: Δ.ctx) (.fam F (.var 0))) :=
      fun {Δ} => .fam F (.var (Δ.ok.cons (.base Δ.ok)) .zero)
    have hy : ∀ {Δ : LiveWorld S R}, Δ.Has (.point y) ((Exp.fam F (.var 0)).subst
        (inst (.vertex v))) :=
      fun {Δ} => .point y Δ.ok
    refine ⟨v, y, _, hq, connected_of_base h (.transport ok hb hF (.vertex v ok) ta' hq hy) ht ?_⟩
    have c := Connected.transport_congr Δ.ok (.base Δ.ok) hF (.vertex v Δ.ok)
      (ta'.sub (Hom.base h)) hq'.has.1 hq'.has.2 hy hq'
    rw [Tm.transport_subst]
    exact c.then H
  · exact fun hcol _ _ _ _ _ _ _ => ⟨.star, Is.none.2 rfl, .inr hcol⟩

end TyOk

/-! ## Moving right witnesses -/

/-- A path moves right witnesses to right witnesses, also if the type depends on the end and
the path. -/
theorem Moves.fits_iff {A' : Ty S} (hB : TyOk R Γ B) (h : Δ.Has a A') (hp : Δ.Has p (.id A' a b))
    {w : Nat → W (Δ.path h)} (e : WEnv Γ (Δ.path h) σ w) (hv : (Δ.path h).Has v (B.subst σ))
    (H : Moves Δ v a b p x y) :
    Fits B Δ (thenSub σ (Hom.base h).sub) (resAll w (Hom.base h)) (v.subst (inst₂ a (.refl a))) x ↔
      Fits B Δ (thenSub σ (Hom.at h hp).sub) (resAll w (Hom.at h hp)) (v.subst (inst₂ b p)) y := by
  obtain ⟨A₁, T, h₁, hp₁, hv₁, X, hX, rfl, rfl⟩ := H
  obtain rfl := h.unique h₁
  obtain rfl := hv.unique hv₁
  rw [form_subst] at hX
  exact ⟨fun H => hB.mono e ⟨hv, hX, hB.start h e hv hX H⟩ _,
    fun H => hB.mono e ⟨hv, hX, hB.of_end h hp e hv hX H⟩ _⟩

theorem subst_back_env {k : Kind} (u : Exp S k) (h : Δ.Has a T) :
    u.subst (thenSub σ (Hom.back h).sub) = (u.subst σ).wk.wk := by
  rw [← Hom.subst_back _ h, subst_thenSub]

/-- The same in a type that does not depend on the end and the path. -/
theorem Moves.fits_iff' (hA : TyOk R Γ A) (e : WEnv Γ Δ σ w) (hp : Δ.Has p (.id (A.subst σ) a b))
    (H : Moves Δ (.var 1) a b p x y) : Fits A Δ σ w a x ↔ Fits A Δ σ w b y := by
  obtain ⟨_, h, _⟩ := hp.regular.2.id_inv
  have := Moves.fits_iff hA h hp (e.res (Hom.back h)) (v := .var 1) (by
    rw [subst_back_env]; exact Hom.end_ok h) H
  simp only [thenSub_comp, resAll_comp, Hom.base, Hom.back_at, thenSub_id, resAll_id] at this
  exact this

/-- A path is right if it moves the witness of its start to that of its end. -/
theorem TyOk.id (hA : TyOk R Γ A) (ha : TmOk R Γ a A) (hb : TmOk R Γ b A) :
    TyOk R Γ (.id A a b) := by
  constructor
  · intro Δ σ w t x e h Δ' θ
    have := Moves.res h.fits θ
    rw [← ha.natural e, ← hb.natural e, subst_thenSub, subst_thenSub] at this
    exact this
  · intro Δ A' a' h σ w t x e ht hx H
    refine Moves.of_start (X := A.subst σ) h ht (by rw [form_subst]; exact ha.is e)
      (by rw [form_subst]; exact hb.is e) ?_
    rw [← ha.natural e, ← hb.natural e, subst_thenSub, subst_thenSub]
    exact H
  · intro hcol _ Δ σ w t e ht
    obtain ⟨_, h₁, h₂⟩ := ht.regular.2.id_inv
    obtain ⟨y, M, i⟩ := exists_fwd ht (x := wit a Δ σ w) (by rw [form_subst]; exact ha.is e)
    rw [form_subst] at i
    have fy := (M.fits_iff' hA e ht).1 (ha.fits e)
    rw [Point.unique_or A (.inr hcol) ⟨h₂, i, fy⟩ ⟨h₂, hb.is e, hb.fits e⟩] at M
    exact ⟨.star, Is.none.2 rfl, M⟩

/-! ## Substitution -/

/-- The terms `τ` for the variables of `Γ'` have right witnesses. -/
structure SubstOk (R : Relations G) (Γ Γ' : Ctx S) (τ : Nat → Tm S) : Prop where
  /-- They give an environment. -/
  env : ∀ {Δ : LiveWorld S R} {σ : Nat → Tm S} {w : Nat → W Δ}, WEnv Γ Δ σ w →
    WEnv Γ' Δ (thenSub τ σ) fun i => wit (τ i) Δ σ w
  /-- Their witnesses commute with maps of worlds. -/
  natural : ∀ {Δ : LiveWorld S R} {σ : Nat → Tm S} {w : Nat → W Δ}, WEnv Γ Δ σ w →
    ∀ i, Natural (τ i) Δ σ w

theorem TmOk.point (ht : TmOk R Γ t A) (tt : Derivable R (.tm Γ t A)) (e : WEnv Γ Δ σ w) :
    Point A Δ σ w (t.subst σ) (wit t Δ σ w) := ⟨e.tm tt, ht.is e, ht.fits e⟩

theorem TmOk.var {i : Nat} (l : Lookup Γ i A) : TmOk R Γ (.var i) A :=
  ⟨fun e => (e.point l).is, fun e => (e.point l).fits, fun _ _ _ => rfl⟩

namespace SubstOk

variable {Γ' : Ctx S} {τ : Nat → Tm S}

theorem inst (hA : TyOk R Γ A) (ha : TmOk R Γ a A) (ta : Derivable R (.tm Γ a A)) :
    SubstOk R Γ (A :: Γ) (DependentPath.inst a) := by
  constructor
  · intro Δ σ w e
    have : WEnv (A :: Γ) Δ _ _ := WEnv.cons e hA (ha.point ta e)
    rwa [show thenSub (DependentPath.inst a) σ = DependentPath.cons (a.subst σ) σ by
        funext i; cases i <;> rfl,
      show (fun i => wit (DependentPath.inst a i) Δ σ w) = DependentPath.cons (wit a Δ σ w) w by
        funext i; cases i <;> rfl]
  · intro Δ σ w e i
    cases i with
    | zero => exact ha.natural e
    | succ i => exact fun _ => rfl

theorem wk (A : Ty S) : SubstOk R (A :: Γ) Γ fun i => .var (i + 1) :=
  ⟨fun e _ θ _ _ l => by
    have := e θ (.succ (B := A) l)
    obtain ⟨h₁, h₂, h₃⟩ := this
    rw [form_ren] at h₂
    rw [Exp.wk, Exp.subst_ren] at h₁
    rw [Fits, Exp.wk, sem_ren] at h₃
    exact ⟨h₁, h₂, h₃⟩, fun _ _ _ _ => rfl⟩

end SubstOk

section Subst

variable {Γ' : Ctx S} {τ : Nat → Tm S}

theorem fits_subst (h : SubstOk R Γ Γ' τ) (e : WEnv Γ Δ σ w) : Fits (A.subst τ) Δ σ w t x ↔
    Fits A Δ (thenSub τ σ) (fun i => wit (τ i) Δ σ w) t x := by
  rw [Fits, sem_subst A (h.natural e)]

theorem TyOk.subst (hA : TyOk R Γ' A) (h : SubstOk R Γ Γ' τ) : TyOk R Γ (A.subst τ) := by
  constructor
  · intro Δ σ w t x e ht Δ' θ
    have eτ : (fun i => wit (τ i) Δ' (thenSub σ θ.sub) (resAll w θ)) =
        resAll (fun i => wit (τ i) Δ σ w) θ := funext fun i => h.natural e i θ
    refine (fits_subst h (e.res θ)).2 ?_
    have := hA.mono (h.env e) ⟨subst_thenSub A τ σ ▸ ht.has, form_subst A τ ▸ ht.is,
      (fits_subst h e).1 ht.fits⟩ θ
    rwa [eτ, ← thenSub_assoc]
  · intro Δ A' a' h' σ w t x e ht hx H
    have eτ : (fun i => wit (τ i) Δ (thenSub σ (Hom.base h').sub) (resAll w (Hom.base h'))) =
        resAll (fun i => wit (τ i) _ σ w) (Hom.base h') := funext fun i => h.natural e i _
    refine (fits_subst h e).2 (hA.start h' (h.env e) (subst_thenSub A τ σ ▸ ht)
      (form_subst A τ ▸ hx) ?_)
    have := (fits_subst h (e.res (Hom.base h'))).1 H
    rwa [eτ, ← thenSub_assoc] at this
  · intro hcol hc Δ σ w t e ht
    rw [subst_thenSub] at ht
    obtain ⟨x, hx, fx⟩ := hA.total hcol hc.of_subst (h.env e) ht
    exact ⟨x, (form_subst A τ).symm ▸ hx, (fits_subst h e).2 fx⟩

theorem TmOk.subst (ht : TmOk R Γ' t A) (h : SubstOk R Γ Γ' τ) :
    TmOk R Γ (t.subst τ) (A.subst τ) := by
  constructor
  · intro Δ σ w e
    rw [form_subst, subst_thenSub, wit_subst t (h.natural e)]
    exact ht.is (h.env e)
  · intro Δ σ w e
    rw [subst_thenSub, wit_subst t (h.natural e), fits_subst h e]
    exact ht.fits (h.env e)
  · intro Δ σ w e Δ' θ
    have eτ : (fun i => wit (τ i) Δ' (thenSub σ θ.sub) (resAll w θ)) =
        resAll (fun i => wit (τ i) Δ σ w) θ := funext fun i => h.natural e i θ
    rw [wit_subst t (h.natural e), wit_subst t (h.natural (e.res θ)), eτ, ← thenSub_assoc]
    exact ht.natural (h.env e) θ

theorem TmOk.wk (ht : TmOk R Γ t A) (B : Ty S) : TmOk R (B :: Γ) t.wk A.wk := by
  rw [Exp.wk, Exp.wk, Exp.ren_eq_subst, Exp.ren_eq_subst]; exact ht.subst (.wk B)

theorem TyOk.wk (hA : TyOk R Γ A) (B : Ty S) : TyOk R (B :: Γ) A.wk := by
  rw [Exp.wk, Exp.ren_eq_subst]; exact hA.subst (.wk B)

end Subst

end ComputationalPaths.DependentPath
