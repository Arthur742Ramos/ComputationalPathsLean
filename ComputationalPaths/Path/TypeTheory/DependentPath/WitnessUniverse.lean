/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessFunction
import ComputationalPaths.Path.TypeTheory.DependentPath.Universe
import ComputationalPaths.Path.TypeTheory.DependentPath.Numerals

/-!
# The rules for the universe respect witnesses

The witness of a point `a` of the universe says which elements of `el a` are right, in every
world.  An element `t` of `code A` is right if `unpack A t` has a right witness for `A`.

* `Point.unique`: **a point of a type with a code has at most one right witness.**  Such a type
  has the base only in the arguments of functions and in the ends of paths.  So `unpack` can
  give the right witness, if there is one.
* `TyOk.univ`, `TyOk.el`, `TmOk.code`, `TmOk.pack`, `TmOk.unpack`, `TmOk.unpackPack`,
  `TmOk.packUnpack`: the rules for codes.
* `Moves.el_iff`: a path between two codes moves the right elements of the one to those of the
  other, by transport.
* `TmOk.ua`, `TmOk.uaBeta`: **univalence respects witnesses.**  A function with an inverse sends
  the right elements to the right elements, in both directions, and transport along `ua` is
  this function.
-/

namespace ComputationalPaths.DependentPath

attribute [local irreducible] World.path

open TypedPath Judgement LiveWorld
open World hiding Hom
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ Δ' Δ'' : LiveWorld S R} {Γ : Ctx S} {A B C X T : Ty S}
  {a a' b c d f g h h' p q s t : Tm S}
variable {σ τ : Nat → Tm S} {w : Nat → W Δ} {x x' y y' z z' : W Δ}

/-! ## Types with a code -/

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

/-- No two numerals are connected in a live world. -/
theorem LiveWorld.numeral_eq (Δ : LiveWorld S R) {m n : Nat}
    (h : Connected R Δ.ctx .nat (numeral S m) (numeral S n)) : m = n := by
  obtain ⟨θ⟩ := Δ.live
  have := h.sub θ
  rw [numeral_subst, numeral_subst] at this
  exact this.numeral_eq

/-- **A point of a type with a code has at most one right witness.** -/
theorem Point.unique : ∀ {k : Kind} (A : Exp S k), A.HasCode → match k, A with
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
      have e := iA hc.1 P.fst P'.fst
      have p := P'.snd
      rw [← e] at p
      rw [P.is.eta, P'.is.eta, e, iB hc.2 P.snd p]
  | pi A B _ iB =>
      intro hc Δ σ w f z z' P P'
      have key : ∀ {z z' : W Δ}, Point (.pi A B) Δ σ w f z → Point (.pi A B) Δ σ w f z' →
          ∀ Δ' (ρ : Hom Δ' Δ) a x y, z.Rel ρ a x y → z'.Rel ρ a x y := by
        intro z z' P P' Δ' ρ a x y r
        obtain ⟨y₁, r₁, p₁⟩ := P.app (P.arg r)
        obtain ⟨y₂, r₂, p₂⟩ := P'.app (P.arg r)
        rwa [P.is.rel_unique r r₁, iB hc.2 p₁ p₂]
      exact P.is.fn_ext P'.is fun Δ' ρ a x y => ⟨key P P' _ _ _ _ _, key P' P _ _ _ _ _⟩
  | nat =>
      intro _ Δ σ w t x x' P P'
      obtain ⟨k, rfl, e⟩ := Is.nat.1 P.is
      obtain ⟨k', rfl, e'⟩ := Is.nat.1 P'.is
      rw [Δ.numeral_eq (e.flip.then e')]
  | univ | base => intro h; exact h.elim
  | _ => intro; trivial

theorem Point.right_eq (hc : A.HasCode) (P : Point A Δ σ w t x) :
    W.right (form A) (sem A Δ σ w).down t = x := by
  have H : ∃ x, Is (form A) t x ∧ Fits A Δ σ w t x := ⟨x, P.is, P.fits⟩
  rw [W.right, dif_pos H]
  exact Point.unique A hc ⟨P.has, H.choose_spec.1, H.choose_spec.2⟩ P

/-! ## Codes -/

theorem W.el_res_id {z : W Δ} {θ : Hom Δ' Δ} :
    (z.res θ).El (.id Δ'.toWorld) t ↔ z.El ((Hom.id Δ.toWorld).comp θ) t := by
  rw [W.el_res, Hom.comp_id]; rfl

theorem TyOk.univ : TyOk R Γ .univ :=
  ⟨by intros; trivial, by intros; trivial⟩

theorem TyOk.el (ha : TmOk R Γ a .univ) : TyOk R Γ (.el a) := by
  constructor
  · intro Δ σ w t x e P Δ' θ
    change W.El _ _ _
    rw [show sem a Δ' (thenSub σ θ.sub) (resAll w θ) = _ from ha.natural e θ, W.el_res_id]
    exact ((ha.is e).el P.fits).2 θ
  · intro Δ A' a' h σ w t x e ht _ H
    change W.El _ _ _ at H
    rw [show sem a Δ (thenSub σ _) (resAll w _) = _ from ha.natural e (Hom.base h),
      W.el_res_id] at H
    refine (ha.is e).el_of_end h (.refl h.regular.2 h) (ρ := .id _) ?_ H
    rw [Hom.id, Exp.subst_var]; exact ht

/-- The right elements of a code. -/
theorem code_el {ρ : Hom Δ' Δ} : (wit (.code A) Δ σ w).El ρ t ↔
    Δ'.Has t (.el (.code (A.subst (thenSub σ ρ.sub)))) ∧
      ∃ x, Is (form A) (.unpack (A.subst (thenSub σ ρ.sub)) t) x ∧
        Fits A Δ' (thenSub σ ρ.sub) (resAll w ρ) (.unpack (A.subst (thenSub σ ρ.sub)) t) x := by
  constructor
  · rintro ⟨P, e, H⟩
    obtain rfl := eq_of_heq (Sigma.mk.inj e).2
    exact H
  · exact fun H => ⟨_, rfl, H⟩

/-- The right elements of a code in the world itself. -/
theorem code_el' : (wit (.code A) Δ σ w).El (.id Δ.toWorld) t ↔ Δ.Has t (.el (.code (A.subst σ))) ∧
    ∃ x, Is (form A) (.unpack (A.subst σ) t) x ∧ Fits A Δ σ w (.unpack (A.subst σ) t) x := by
  rw [code_el, thenSub_id, resAll_id]

theorem TmOk.code (hU : S.Universe) (hc : A.HasCode) (hA : TyOk R Γ A)
    (tA : Derivable R (.ty Γ A)) : TmOk R Γ (.code A) .univ := by
  constructor
  · intro Δ σ w e
    refine ⟨_, rfl, ?_, ?_⟩
    · intro Δ' ρ t ⟨ht, x, hx, hf⟩
      refine ⟨by rw [Exp.subst, Exp.subst, subst_thenSub]; exact ht, fun Δ'' θ => ?_⟩
      have P : Point A Δ' (thenSub σ ρ.sub) (resAll w ρ) _ x :=
        ⟨.unpack hU (hc.subst _) (WEnv.ty (e.res ρ) tA) ht, hx, hf⟩
      have P := hA.point_res (e.res ρ) P θ
      have ht := ht.sub θ
      rw [thenSub_comp, resAll_comp, Exp.subst, subst_thenSub, thenSub_comp] at P
      rw [Exp.subst, Exp.subst, subst_thenSub, thenSub_comp] at ht
      exact ⟨ht, _, P.is, P.fits⟩
    · intro Δ' A' a' h ρ t ht ⟨_, x, hx, hf⟩
      rw [Exp.subst, Exp.subst, subst_thenSub] at ht
      have hu : (Δ'.path h).Has _ _ :=
        .unpack hU (hc.subst (thenSub σ ρ.sub)) (WEnv.ty (e.res ρ) tA) ht
      rw [← thenSub_comp, ← resAll_comp, ← subst_thenSub] at hf
      rw [← thenSub_comp, ← subst_thenSub] at hx
      obtain ⟨X, hX, rfl⟩ := Is.base_surj h hu (x := x) (by rw [form_subst]; exact hx)
      rw [form_subst] at hX
      exact ⟨ht, X, hX, hA.start h (e.res ρ) hu hX hf⟩
  · intros; trivial
  · intro Δ σ w e Δ' θ
    simp only [wit, sem, thenSub_comp, resAll_comp]; rfl

/-- The witness of `unpack x` is the right one. -/
theorem TmOk.unpack_point (hU : S.Universe) (hc : A.HasCode) (tA : Derivable R (.ty Γ A))
    (hx : TmOk R Γ a (.el (.code A))) (e : WEnv Γ Δ σ w) :
    Point A Δ σ w ((Exp.unpack A a).subst σ) (wit (.unpack A a) Δ σ w) := by
  obtain ⟨ht, x, h₁, h₂⟩ := code_el'.1 (hx.fits e)
  have P : Point A Δ σ w _ x := ⟨.unpack hU (hc.subst σ) (e.ty tA) ht, h₁, h₂⟩
  have E : wit (.unpack A a) Δ σ w = x := P.right_eq hc
  rw [E]; exact P

theorem TmOk.unpack (hU : S.Universe) (hc : A.HasCode) (hA : TyOk R Γ A)
    (tA : Derivable R (.ty Γ A)) (hx : TmOk R Γ a (.el (.code A))) : TmOk R Γ (.unpack A a) A := by
  refine ⟨fun e => (unpack_point hU hc tA hx e).is, fun e => (unpack_point hU hc tA hx e).fits,
    fun e _ θ => ?_⟩
  have P := hA.point_res e (unpack_point hU hc tA hx e) θ
  rw [subst_thenSub] at P
  exact Point.unique A hc (unpack_point hU hc tA hx (e.res θ)) P

theorem TmOk.pack (hU : S.Universe) (hc : A.HasCode) (hA : TyOk R Γ A)
    (tA : Derivable R (.ty Γ A)) (ha : TmOk R Γ a A) (ta : Derivable R (.tm Γ a A)) :
    TmOk R Γ (.pack A a) (.el (.code A)) := by
  refine ⟨fun _ => Is.none.2 rfl, fun {Δ σ w} e => ?_, fun _ _ _ => rfl⟩
  have hu : Δ.Has _ _ := .unpackPack hU (hc.subst σ) (e.ty tA) (e.tm ta)
  obtain ⟨x, M, i⟩ := exists_bwd hu (y := wit a Δ σ w) (by rw [form_subst]; exact ha.is e)
  rw [form_subst] at i
  exact code_el'.2 ⟨.pack hU (hc.subst σ) (e.ty tA) (e.tm ta), x, i,
    (M.fits_iff' hA e hu).2 (ha.fits e)⟩

/-- **Every path in a type with a code respects witnesses**, since right witnesses are unique. -/
theorem TmOk.of_hasCode (hc : A.HasCode) (hA : TyOk R Γ A)
    (h : ∀ (Δ : LiveWorld S R) σ w, wit t Δ σ w = .star) (tt : Derivable R (.tm Γ t (.id A a b)))
    (ha : TmOk R Γ a A) (hb : TmOk R Γ b A) : TmOk R Γ t (.id A a b) := by
  refine .path h fun {Δ σ w} e => ?_
  have hq : Δ.Has (t.subst σ) (.id (A.subst σ) (a.subst σ) (b.subst σ)) := e.tm tt
  obtain ⟨_, h₁, h₂⟩ := hq.regular.2.id_inv
  obtain ⟨y, M, i⟩ := exists_fwd hq (x := wit a Δ σ w) (by rw [form_subst]; exact ha.is e)
  rw [form_subst] at i
  rwa [Point.unique A hc ⟨h₂, i, (M.fits_iff' hA e hq).1 (ha.fits e)⟩ ⟨h₂, hb.is e, hb.fits e⟩] at M

/-! ## Univalence -/

/-- **A path between codes moves right elements to right elements**, by transport. -/
theorem Moves.el_iff (hU : S.Universe) (hp : Δ.Has p (.id .univ a b))
    (M : Moves Δ (.var 1) a b p z z') (hs : Δ.Has s (.el a)) :
    z.El (.id Δ.toWorld) s ↔ z'.El (.id Δ.toWorld) (Tm.transport (.el (.var 0)) a b p s) := by
  obtain ⟨A₁, T, h, hp', hv, X, hX, rfl, rfl⟩ := M
  obtain rfl := (hp.regular.2.id_inv.2.1).unique h
  obtain rfl := (Hom.end_ok h).unique hv
  have hB : Derivable R (.ty (Δ.path h).ctx (.el (.var 1))) := .el hU (Hom.end_ok h)
  obtain ⟨hj, e⟩ := jOver_spec h hB (d := s) hs
  have hj' : (Δ.path h).Has (jOver (.el (.var 1)) a s)
      (.el ((Exp.var 1 : Tm S).subst (Hom.id (Δ.path h).toWorld).sub)) := hj
  have hX₀ := hX.res (Hom.base h)
  rw [show Tm.transport (.el (.var 0)) a b p s = (jOver (.el (.var 1)) a s).subst (inst₂ b p) from
    (jOver_inst₂ _ _ _ _ _).symm, W.el_res_id, W.el_res_id]
  have eb : (Exp.el (.var 1) : Ty S).subst (Hom.base h).sub =
      .el (((Exp.var 1 : Tm S).subst (Hom.base h).sub).subst (Hom.id Δ.toWorld).sub) := by
    rw [Hom.id, Exp.subst_var]; rfl
  rw [eb] at e
  constructor
  · intro H
    have H := W.el_res_id.1 (hX₀.el_congr (ρ := .id Δ.toWorld) e.flip (W.el_res_id.2 H))
    exact (hX.el (hX.el_of_end h (.refl h.regular.2 h) (ρ := .id _) hj' H)).2 (Hom.at h hp')
  · intro H
    have H := (hX.el (hX.el_of_end h hp' (ρ := .id _) hj' H)).2 (Hom.base h)
    exact W.el_res_id.1 (hX₀.el_congr (ρ := .id Δ.toWorld) e (W.el_res_id.2 H))

/-- A function between codes sends right elements to right elements. -/
theorem Point.maps_el (P : Point (.maps a b) Δ σ w f z) (hs : Δ.Has s (.el (a.subst σ)))
    (H : (wit a Δ σ w).El (.id Δ.toWorld) s) : (wit b Δ σ w).El (.id Δ.toWorld) (.app f s) := by
  obtain ⟨y, _, p⟩ := P.app' (A := .el a) (x := .star) ⟨hs, Is.none.2 rfl, H⟩
  have : W.El (wit b.wk Δ (cons s σ) (cons .star w)) (.id Δ.toWorld) (.app f s) := p.fits
  rwa [show wit b.wk Δ (cons s σ) (cons .star w) = wit b Δ σ w from sem_wk _ _ _ _ _] at this

/-- The premises of univalence. -/
structure UaData (R : Relations G) (Γ : Ctx S) (a b f g h h' : Tm S) : Prop where
  /-- The calculus has a universe. -/
  hU : S.Universe
  /-- The calculus has functions. -/
  hF : S.Functions
  /-- The first code. -/
  oka : TmOk R Γ a .univ
  /-- It is typed. -/
  ta : Derivable R (.tm Γ a .univ)
  /-- The second code. -/
  okb : TmOk R Γ b .univ
  /-- It is typed. -/
  tb : Derivable R (.tm Γ b .univ)
  /-- The function. -/
  okf : TmOk R Γ f (.maps a b)
  /-- It is typed. -/
  tf : Derivable R (.tm Γ f (.maps a b))
  /-- The inverse. -/
  okg : TmOk R Γ g (.maps b a)
  /-- It is typed. -/
  tg : Derivable R (.tm Γ g (.maps b a))
  /-- The first round trip. -/
  th : Derivable R (.tm Γ h (.retract a f g))
  /-- The second round trip. -/
  th' : Derivable R (.tm Γ h' (.retract b g f))

theorem maps_subst (a b : Tm S) (σ : Nat → Tm S) :
    (Ty.maps a b).subst σ = Ty.maps (a.subst σ) (b.subst σ) := by
  simp only [Exp.subst, wk_subst_lift]

theorem retract_subst (a f g : Tm S) (σ : Nat → Tm S) :
    (Ty.retract a f g).subst σ = Ty.retract (a.subst σ) (f.subst σ) (g.subst σ) := by
  simp only [Exp.subst, wk_subst_lift]; rfl

theorem World.Has.maps_app (hf : Δ.Has f (.maps a b)) (hs : Δ.Has s (.el a)) :
    Δ.Has (.app f s) (.el b) := by
  have := Has.ap hf hs
  rwa [Exp.subst, Exp.wk_inst] at this

/-- An element of the second code is right for the end of the path `ua` exactly when it is
right for the second code. -/
theorem UaData.el_iff (H : UaData R Γ a b f g h h') (e : WEnv Γ Δ σ w)
    (M : Moves Δ (.var 1) (a.subst σ) (b.subst σ) ((Exp.ua a b f g h h').subst σ) (wit a Δ σ w) z)
    (iz : Is .univ (b.subst σ) z) :
    z.El (.id Δ.toWorld) t ↔ (wit b Δ σ w).El (.id Δ.toWorld) t := by
  have ta : Δ.Has _ .univ := e.tm H.ta
  have tb : Δ.Has _ .univ := e.tm H.tb
  have tf := e.tm H.tf
  have tg := e.tm H.tg
  have th := e.tm H.th
  have th' := e.tm H.th'
  rw [maps_subst] at tf tg
  rw [retract_subst] at th th'
  have tu : Δ.Has _ (.id .univ (a.subst σ) (b.subst σ)) := .ua H.hU H.hF ta tb tf tg th th'
  have ib := H.okb.is e
  have key : ∀ {t}, Δ.Has t (.el (b.subst σ)) → Δ.Has (.app (g.subst σ) t) (.el (a.subst σ)) ∧
      Connected R Δ.ctx (.el (b.subst σ)) (.app (f.subst σ) (.app (g.subst σ) t)) t ∧
      Connected R Δ.ctx (.el (b.subst σ))
        (Tm.transport (.el (.var 0)) (a.subst σ) (b.subst σ) ((Exp.ua a b f g h h').subst σ)
          (.app (g.subst σ) t)) (.app (f.subst σ) (.app (g.subst σ) t)) := by
    intro t ht
    have hg := tg.maps_app ht
    have hr := Has.ap th' ht
    simp only [Exp.subst, Exp.wk_inst] at hr
    exact ⟨hg, ⟨_, hr⟩, _, .uaBeta H.hU H.hF ta tb tf tg th th' hg⟩
  have hid : ∀ u : Tm S, u = u.subst (Hom.id Δ.toWorld).sub := fun u => (Exp.subst_var u).symm
  constructor
  · intro h
    have ht := (iz.el h).1
    rw [← hid] at ht
    obtain ⟨hg, c, c'⟩ := key ht
    have h₁ := iz.el_congr (ρ := .id Δ.toWorld) (by rw [← hid]; exact c.flip.then c'.flip) h
    have h₂ := (H.okf.point H.tf e).maps_el hg ((M.el_iff H.hU tu hg).2 h₁)
    exact ib.el_congr (ρ := .id Δ.toWorld) (by rw [← hid]; exact c) h₂
  · intro h
    have ht := (ib.el h).1
    rw [← hid] at ht
    obtain ⟨hg, c, c'⟩ := key ht
    have h₁ := (H.okg.point H.tg e).maps_el ht h
    exact iz.el_congr (ρ := .id Δ.toWorld) (by rw [← hid]; exact c'.then c)
        ((M.el_iff H.hU tu hg).1 h₁)

/-- **Univalence respects witnesses.** -/
theorem TmOk.ua (H : UaData R Γ a b f g h h') : TmOk R Γ (.ua a b f g h h') (.id .univ a b) := by
  refine .path (fun _ _ _ => rfl) fun {Δ σ w} e => ?_
  have tu : Δ.Has _ (.id .univ (a.subst σ) (b.subst σ)) :=
    e.tm (.ua H.hU H.hF H.ta H.tb H.tf H.tg H.th H.th')
  obtain ⟨z, M, iz⟩ := exists_fwd tu (x := wit a Δ σ w) (H.oka.is e)
  have E : z = wit b Δ σ w := by
    refine iz.el_ext (H.okb.is e) fun Δ' ρ t => ?_
    have M' := M.res ρ
    have iz' := iz.res ρ
    rw [← H.oka.natural e, subst_thenSub, subst_thenSub, subst_thenSub] at M'
    rw [subst_thenSub] at iz'
    have := H.el_iff (e.res ρ) M' iz' (t := t)
    rwa [show wit b Δ' _ _ = _ from H.okb.natural e ρ, W.el_res, W.el_res, Hom.comp_id] at this
  rw [← E]; exact M

end ComputationalPaths.DependentPath
