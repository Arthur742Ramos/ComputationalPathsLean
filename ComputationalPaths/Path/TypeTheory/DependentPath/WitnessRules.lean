/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessTypes

/-!
# The rules for constants, paths and pairs respect witnesses

For each rule this file shows that the term of its conclusion satisfies `TmOk` if the terms
of its premises do.

* `Moves.quote`: a base path moves the witness of its start to that of its end.
* `TmOk.J`, `TmOk.jBeta`: path induction and its beta step.
* `TmOk.pair`, `TmOk.fstBeta`, `TmOk.sndBeta`: pairs and their beta steps.

`WitnessTriangle.lean` has the eta step for pairs and `WitnessFunction.lean` the functions.
-/

namespace ComputationalPaths.DependentPath

attribute [local irreducible] World.path

open TypedPath Judgement LiveWorld
open World hiding Hom
open DependentPath (cons)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ Δ' : LiveWorld S R} {Γ : Ctx S} {A B C T X : Ty S} {a b c d f f' p q s t v : Tm S}
variable {σ : Nat → Tm S} {w : Nat → W Δ} {x y : W Δ}

/-! ## Constants, projections and trivial paths -/

/-- The case of a path without data. -/
theorem TmOk.path (h : ∀ (Δ : LiveWorld S R) σ w, wit t Δ σ w = .star)
    (H : ∀ {Δ : LiveWorld S R} {σ : Nat → Tm S} {w : Nat → W Δ}, WEnv Γ Δ σ w →
      Moves Δ (.var 1) (a.subst σ) (b.subst σ) (t.subst σ) (wit a Δ σ w) (wit b Δ σ w)) :
    TmOk R Γ t (.id A a b) :=
  ⟨fun _ => Is.none.2 (h _ _ _), fun e => H e, fun _ _ θ => by rw [h, h]; rfl⟩

theorem Moves.star_right {x y : W Δ} (H : Moves Δ v a b p x y) (hx : x = .star) : y = .star := by
  obtain ⟨_, _, _, _, _, ⟨s, X⟩, _, rfl, rfl⟩ := H
  have : s = .none := congrArg Sigma.fst hx
  subst this; rfl

theorem Moves.star_left {x y : W Δ} (H : Moves Δ v a b p x y) (hy : y = .star) : x = .star := by
  obtain ⟨_, _, _, _, _, ⟨s, X⟩, _, rfl, rfl⟩ := H
  have : s = .none := congrArg Sigma.fst hy
  subst this; rfl

theorem tr_star : tr Δ v a b p .star = .star := by
  unfold tr; split
  · next H => exact H.choose_spec.star_right rfl
  · rfl

theorem trI_star : trI Δ v a b p .star = .star := by
  unfold trI; split
  · next H => exact H.choose_spec.star_left rfl
  · rfl

/-- Paths in the base have no data. -/
theorem wit_quote {v w : G.Vertex} (p : BasePath G v w) (σ : Nat → Tm S) (x : Nat → W Δ) :
    wit (quote S p) Δ σ x = .star := by
  induction p with
  | edge e => rfl
  | refl v => rfl
  | symm p ih => change witJ Δ _ _ _ _ _ .star = _; rw [witJ, bwd, trI_star, tr_star]
  | trans p q ih ih' =>
      change witJ Δ _ _ _ _ _ (wit (quote S p) Δ σ x) = _
      rw [ih, witJ, bwd, trI_star, tr_star]

/-- The witness of a vertex. -/
abbrev vertexW (Δ : LiveWorld S R) (v : G.Vertex) : W Δ :=
  ⟨.leaf, cls Δ (.vertex v) v (.refl (.vertex v))⟩

theorem TmOk.vertex (v : G.Vertex) : TmOk R Γ (.vertex v) .base :=
  ⟨fun {Δ} _ _ _ => Is.cls (.refl (.base Δ.ok) (.vertex v Δ.ok)), fun _ => trivial, fun _ _ θ => by
    simp only [wit, sem, W.res, res_cls]; rfl⟩

/-- **A base path moves the witnesses of its start to those of its end.** -/
theorem Moves.quote {v w : G.Vertex} (r : BasePath G v w) :
    Moves Δ (.var 1) (.vertex v) (.vertex w) (quote S r) (vertexW Δ v) (vertexW Δ w) := by
  have hb := Derivable.base (S := S) Δ.ok
  have hv := fun v => Derivable.vertex (R := R) (S := S) v Δ.ok
  have hq := Derivable.quote (S := S) (R := R) Δ.ok r
  have hs := Derivable.symm Δ.ok hb (hv v) (hv w) hq
  have hr := Derivable.refl hb (hv v)
  have H := Moves.cls hq hr
  have ht := Derivable.trans Δ.ok hb (hv w) (hv v) (hv v) hs hr
  rwa [cls_eq ht r (p' := .refl (.vertex w))] at H
  refine .then ?_ (.trans_congr Δ.ok hb (hv w) (hv v) (hv w) hs ht hq hq
    (Connected.trans_refl Δ.ok hb (hv w) (hv v) hs).flip (.rfl hq.regular.2 hq))
  exact (Connected.symm_trans Δ.ok hb (hv v) (hv w) hq).flip

theorem TmOk.quote {v w : G.Vertex} (r : BasePath G v w) :
    TmOk R Γ (quote S r) (.id .base (.vertex v) (.vertex w)) :=
  .path (fun _ σ x => wit_quote r σ x) fun _ => by rw [quote_subst]; exact Moves.quote r

theorem TmOk.given {F : S.Sym} {v : G.Vertex} (x : S.Pt F v) :
    TmOk R Γ (.point x) (.fam F (.vertex v)) :=
  ⟨fun _ => Is.none.2 rfl, fun {Δ} _ _ _ => ⟨v, x, _, .refl (.base Δ.ok) (.vertex v Δ.ok),
    .transport_refl (B := .fam F (.var 0)) Δ.ok (.base Δ.ok)
      (.fam F (.var (Δ.ok.cons (.base Δ.ok)) .zero)) (.vertex v Δ.ok) (.point x Δ.ok)⟩,
    fun _ _ _ => rfl⟩

theorem TmOk.fst (h : TmOk R Γ s (.sig A B)) : TmOk R Γ (.fst s) A :=
  ⟨fun e => (h.is e).fst, fun e => (h.fits e).1, fun e _ θ =>
    (congrArg W.fst (h.natural e θ)).trans (W.res_fst θ _).symm⟩

theorem TmOk.snd (h : TmOk R Γ s (.sig A B)) (hA : TyOk R Γ A)
    (ts : Derivable R (.tm Γ (.fst s) A)) : TmOk R Γ (.snd s) (B.subst (inst (.fst s))) :=
  ⟨fun e => by rw [form_subst]; exact (h.is e).snd, fun {Δ σ w} e => by
      refine (fits_subst (.inst hA h.fst ts) e).2 ?_
      have := (h.fits e).2
      rwa [show thenSub (inst (.fst s)) σ = cons (.fst (s.subst σ)) σ by
          funext i; cases i <;> rfl,
        show (fun i => wit (inst (.fst s) i) Δ σ w) = cons (W.fst (wit s Δ σ w)) w by
          funext i; cases i <;> rfl],
    fun e _ θ => (congrArg W.snd (h.natural e θ)).trans (W.res_snd θ _).symm⟩

theorem Is.moves_refl (h : Δ.Has a A) (hx : Is (form A) a x) :
    Moves Δ (.var 1) a a (.refl a) x x :=
  .of_refl (.rfl (.id h.regular.2 h h) (.refl h.regular.2 h)) hx

theorem TmOk.refl (h : TmOk R Γ a A) (ta : Derivable R (.tm Γ a A)) :
    TmOk R Γ (.refl a) (.id A a a) :=
  .path (fun _ _ _ => rfl) fun e => Is.moves_refl (e.tm ta) (by rw [form_subst]; exact h.is e)

/-! ## Path induction -/

section J

variable (h : Δ.Has a A) (hp : Δ.Has p (.id A a b)) (hC : Derivable R (.ty (Δ.path h).ctx C))
  (hd : Δ.Has d (C.subst (inst₂ a (.refl a)))) (hx : Is (form C) d x)

include h hp hC hd hx

/-- The two steps to the witness of `J`. -/
theorem witJ_spec : ∃ x₀, Is (form C) (.J C a d a (.refl a)) x₀ ∧
    Moves Δ (.var 1) (.J C a d a (.refl a)) d (.jBeta C a d) x₀ x ∧
    Moves Δ (jOver C a d) a b p x₀ (witJ Δ C a d b p x) ∧
    Is (form C) (.J C a d b p) (witJ Δ C a d b p x) := by
  have hβ : Δ.Has _ _ := LiveWorld.jBeta_ok h hC hd
  obtain ⟨x₀, H₀, i₀⟩ := exists_bwd hβ (y := x) (by rwa [form_subst])
  rw [form_subst] at i₀
  obtain ⟨y, H, iy⟩ := Moves.exists_right h hp (jOver_spec h hC hd).1 (x := x₀) (by
    rwa [jOver_inst₂])
  rw [jOver_inst₂] at iy
  have e : witJ Δ C a d b p x = y := by rw [witJ, bwd, H₀.trI_eq, H.tr_eq]
  exact ⟨x₀, i₀, H₀, e ▸ H, e ▸ iy⟩

theorem witJ_res (θ : Hom Δ' Δ) : (witJ Δ C a d b p x).res θ =
    witJ Δ' (C.subst (lift (lift θ.sub))) (a.subst θ.sub) (d.subst θ.sub) (b.subst θ.sub)
      (p.subst θ.sub) (x.res θ) := by
  obtain ⟨x₀, _, H₀, H, _⟩ := witJ_spec h hp hC hd hx
  have H₀ := H₀.res θ
  have H := H.res θ
  rw [jOver_subst] at H
  exact ((congrArg (tr Δ' _ _ _ _) H₀.trI_eq).trans H.tr_eq).symm

end J

theorem thenSub_lift₂_at (h : Δ.Has a A) (hp : Δ.Has p (.id A a b)) (σ : Nat → Tm S) :
    thenSub (lift (lift σ)) (Hom.at h hp).sub = cons p (cons b σ) := by
  funext i
  rcases i with _ | _ | i
  · rfl
  · rfl
  · exact Hom.wk_at _ h hp

theorem resAll_path_at (h : Δ.Has a A) (hp : Δ.Has p (.id A a b)) (X : W (Δ.path h))
    (w : Nat → W Δ) : resAll (cons .star (cons X (resAll w (Hom.back h)))) (Hom.at h hp) =
      cons .star (cons (X.res (Hom.at h hp)) w) := by
  funext i
  rcases i with _ | _ | i
  · rfl
  · rfl
  · exact W.res_back_at _ h hp

/-- The environment over an end and a path, for a type over the end. -/
theorem exists_endEnv (hA : TyOk R Γ A) (e : WEnv Γ Δ σ w) (h : Δ.Has s (A.subst σ))
    (hx : Is (form A) s x) (hf : Fits A Δ σ w s x) : ∃ X : W (Δ.path h), Is (form A) (.var 1) X ∧
      X.res (Hom.base h) = x ∧ WEnv (A :: Γ) (Δ.path h) (cons (.var 1) (thenSub σ (Hom.back h).sub))
        (cons X (resAll w (Hom.back h))) := by
  obtain ⟨X, hX, E⟩ := Is.base_surj h (Hom.end_ok h) (x := x) (by
    rwa [form_ren, form_ren, form_subst])
  rw [form_ren, form_ren, form_subst] at hX
  have eb : WEnv Γ (Δ.path h) (thenSub σ (Hom.back h).sub) (resAll w (Hom.back h)) :=
    e.res (Hom.back h)
  have hv : (Δ.path h).Has (.var 1) (A.subst (thenSub σ (Hom.back h).sub)) := by
    rw [subst_back_env]; exact Hom.end_ok h
  refine ⟨X, hX, E, WEnv.cons eb hA ⟨hv, hX, hA.start h eb hv hX ?_⟩⟩
  rw [thenSub_comp, resAll_comp, E, Hom.base, Hom.back_at, thenSub_id, resAll_id]
  exact hf

/-- **The environment over an end and a path**, for the motive of a path induction. -/
theorem exists_pathEnv (hA : TyOk R Γ A) (ha : TmOk R Γ a A) (ta : Derivable R (.tm Γ a A))
    (e : WEnv Γ Δ σ w) : ∃ X : W (Δ.path (e.tm ta)), Is (form A) (.var 1) X ∧
      X.res (Hom.base (e.tm ta)) = wit a Δ σ w ∧
      WEnv (pathCtx Γ A a) (Δ.path (e.tm ta)) (lift (lift σ))
        (cons .star (cons X (resAll w (Hom.back (e.tm ta))))) := by
  have h := e.tm ta
  obtain ⟨X, hX, E, e₁⟩ := exists_endEnv hA e h (ha.is e) (ha.fits e)
  refine ⟨X, hX, E, ?_⟩
  have h₀ : (Δ.path h).Has (.var 0) ((Exp.id A.wk a.wk (.var 0)).subst
      (cons (.var 1) (thenSub σ (Hom.back h).sub))) := by
    simp only [Exp.subst, wk_subst_cons]
    rw [subst_back_env, subst_back_env]; exact Hom.path_ok h
  have e₂ : WEnv (pathCtx Γ A a) (Δ.path h) _ _ := WEnv.cons e₁ (.id (ha.wk A) (.var .zero))
    (t := .var 0) (x := .star) ⟨h₀, Is.none.2 rfl, by
      change Moves _ _ (a.wk.subst _) (.var 1) (.var 0) (wit a.wk _ _ _) X
      rw [show wit a.wk _ _ _ = _ from sem_wk a _ _ _ _, wk_subst_cons, subst_back_env,
        show sem a _ _ _ = _ from ha.natural e (Hom.back h)]
      refine Moves.of_start h (Hom.path_ok h) (by
        rw [form_ren, form_ren, form_subst]; exact (ha.is e).back h) (by
        rw [form_ren, form_ren, form_subst]; exact hX) ?_
      rw [Hom.wk_base, W.res_back_base, E]
      exact Is.moves_refl h (by rw [form_subst]; exact ha.is e)⟩
  rwa [show lift (lift σ) = cons (.var 0) (cons (.var 1) (thenSub σ (Hom.back h).sub)) from ?_]
  funext i
  rcases i with _ | _ | i
  · rfl
  · rfl
  · exact (Hom.subst_back _ h).symm

/-- The premises of a path induction. -/
structure JData (R : Relations G) (Γ : Ctx S) (A C : Ty S) (a d b p : Tm S) : Prop where
  /-- The type of the ends. -/
  tyA : TyOk R Γ A
  /-- The start. -/
  okA : TmOk R Γ a A
  /-- The start is typed. -/
  ta : Derivable R (.tm Γ a A)
  /-- The end. -/
  okB : TmOk R Γ b A
  /-- The path. -/
  okP : TmOk R Γ p (.id A a b)
  /-- The path is typed. -/
  tp : Derivable R (.tm Γ p (.id A a b))
  /-- The motive. -/
  tyC : TyOk R (pathCtx Γ A a) C
  /-- The motive is typed. -/
  tC : Derivable R (.ty (pathCtx Γ A a) C)
  /-- The case of the trivial path. -/
  okD : TmOk R Γ d (C.subst (inst₂ a (.refl a)))
  /-- It is typed. -/
  td : Derivable R (.tm Γ d (C.subst (inst₂ a (.refl a))))

theorem thenSub_inst₂ (b p : Tm S) (σ : Nat → Tm S) :
    thenSub (inst₂ b p) σ = cons (p.subst σ) (cons (b.subst σ) σ) := by
  funext i; rcases i with _ | _ | i <;> rfl

theorem wit_inst₂ (b p : Tm S) (σ : Nat → Tm S) (w : Nat → W Δ) :
    (fun i => wit (inst₂ b p i) Δ σ w) = cons (wit p Δ σ w) (cons (wit b Δ σ w) w) := by
  funext i; rcases i with _ | _ | i <;> rfl

/-- An end and a path to it give an environment for the motive. -/
theorem SubstOk.inst₂ (hA : TyOk R Γ A) (ha : TmOk R Γ a A) (ta : Derivable R (.tm Γ a A))
    (hb : TmOk R Γ b A) (hp : TmOk R Γ p (.id A a b)) (tp : Derivable R (.tm Γ p (.id A a b))) :
    SubstOk R Γ (pathCtx Γ A a) (inst₂ b p) := by
  constructor
  · intro Δ σ w e
    obtain ⟨X, hX, E, eP⟩ := exists_pathEnv hA ha ta e
    have h := e.tm ta
    have hp' : Δ.Has (p.subst σ) (.id (A.subst σ) (a.subst σ) (b.subst σ)) := e.tm tp
    have : WEnv (pathCtx Γ A a) Δ _ _ := eP.res (Hom.at h hp')
    rw [thenSub_lift₂_at, resAll_path_at] at this
    have m : Moves Δ (.var 1) (a.subst σ) (b.subst σ) (p.subst σ) (wit a Δ σ w)
        (X.res (Hom.at h hp')) :=
      ⟨_, _, h, hp', Hom.end_ok h, X, by rwa [form_ren, form_ren, form_subst], E, rfl⟩
    rw [m.right_unique (hp.fits e), ← Is.none.1 (hp.is e)] at this
    rwa [thenSub_inst₂, wit_inst₂]
  · intro Δ σ w e i
    rcases i with _ | _ | i
    · exact hp.natural e
    · exact hb.natural e
    · exact fun _ => rfl

theorem TmOk.J (H : JData R Γ A C a d b p) : TmOk R Γ (.J C a d b p) (C.subst (inst₂ b p)) := by
  obtain ⟨hA, ha, ta, hb, hp, tp, hC, tC, hd, td⟩ := H
  have key : ∀ {Δ : LiveWorld S R} {σ : Nat → Tm S} {w : Nat → W Δ} (e : WEnv Γ Δ σ w),
      Δ.Has (p.subst σ) (.id (A.subst σ) (a.subst σ) (b.subst σ)) ∧
      Derivable R (.ty (Δ.path (e.tm ta)).ctx (C.subst (lift (lift σ)))) ∧
      Δ.Has (d.subst σ) ((C.subst (lift (lift σ))).subst (DependentPath.inst₂ (a.subst σ)
        (.refl (a.subst σ)))) ∧ Is (form (C.subst (lift (lift σ)))) (d.subst σ) (wit d Δ σ w) := by
    intro Δ σ w e
    obtain ⟨X, hX, E, eP⟩ := exists_pathEnv hA ha ta e
    have := e.tm td
    rw [Tm.subst_inst₂] at this
    have i := hd.is e
    rw [form_subst] at i ⊢
    exact ⟨e.tm tp, eP.ty tC, this, i⟩
  constructor
  · intro Δ σ w e
    obtain ⟨tp', tC', td', id'⟩ := key e
    obtain ⟨x₀, _, _, _, i⟩ := witJ_spec (e.tm ta) tp' tC' td' id'
    rw [form_subst] at i ⊢; exact i
  · intro Δ σ w e
    obtain ⟨tp', tC', td', id'⟩ := key e
    obtain ⟨x₀, _, H₀, H, i⟩ := witJ_spec (e.tm ta) tp' tC' td' id'
    obtain ⟨X, hX, E, eP⟩ := exists_pathEnv hA ha ta e
    have h := e.tm ta
    have tr := Derivable.refl ta.regular.2 ta
    have Sa := SubstOk.inst₂ hA ha ta ha (.refl ha ta) tr
    have hβ : Δ.Has _ _ := LiveWorld.jBeta_ok h tC' td'
    have eC := Tm.subst_inst₂ C a (.refl a) σ
    rw [show inst₂ (a.subst σ) (.refl (a.subst σ)) = inst₂ (a.subst σ) ((Exp.refl a).subst σ)
      from rfl, ← eC] at hβ
    have f₁ := (fits_subst Sa e).1 ((H₀.fits_iff' (hC.subst Sa) e hβ).2 (hd.fits e))
    have m := Moves.fits_iff hC h tp' eP (jOver_spec h tC' td').1 H
    rw [Hom.base, thenSub_lift₂_at, thenSub_lift₂_at, resAll_path_at, resAll_path_at, ← Hom.base, E,
      jOver_inst₂, jOver_inst₂] at m
    have mX : Moves Δ (.var 1) (a.subst σ) (b.subst σ) (p.subst σ) (wit a Δ σ w)
        (X.res (Hom.at h tp')) :=
      ⟨_, _, h, tp', Hom.end_ok h, X, by rwa [form_ren, form_ren, form_subst], E, rfl⟩
    refine (fits_subst (.inst₂ hA ha ta hb hp tp) e).2 ?_
    have eX : X.res (Hom.at h tp') = wit b Δ σ w := mX.right_unique (hp.fits e)
    rw [eX] at m
    rw [thenSub_inst₂, wit_inst₂, Is.none.1 (hp.is e)]
    rw [thenSub_inst₂, wit_inst₂] at f₁
    exact m.1 f₁
  · intro Δ σ w e Δ' θ
    obtain ⟨tp', tC', td', id'⟩ := key e
    have := witJ_res (e.tm ta) tp' tC' td' id' θ
    rw [← subst_lift₂_comp] at this
    simp only [subst_thenSub, ← hd.natural e θ] at this
    exact this.symm

theorem TmOk.jBeta (H : JData R Γ A C a d a (.refl a)) :
    TmOk R Γ (.jBeta C a d) (.id (C.subst (inst₂ a (.refl a))) (.J C a d a (.refl a)) d) := by
  refine .path (fun _ _ _ => rfl) fun {Δ σ w} e => ?_
  obtain ⟨hA, ha, ta, hb, hp, tp, hC, tC, hd, td⟩ := H
  obtain ⟨X, hX, E, eP⟩ := exists_pathEnv hA ha ta e
  have td' := e.tm td
  rw [Tm.subst_inst₂] at td'
  have h := e.tm ta
  have i := hd.is e
  rw [form_subst, ← form_subst C (lift (lift σ))] at i
  obtain ⟨x₀, i₀, H₀, H, _⟩ := witJ_spec h (e.tm tp) (eP.ty tC) td' i
  have := Moves.refl h (jOver_spec h (eP.ty tC) td').1 (x := x₀) (by rwa [jOver_inst₂])
  rw [this.right_unique H] at H₀
  exact H₀

/-! ## Pairs -/

section Pair

variable (hB : Derivable R (.ty (A :: Δ.ctx) B)) (ha : Δ.Has a A) (hb : Δ.Has b (B.subst (inst a)))
include hB ha hb

theorem fst_pair_ok : Δ.Has (.fst (.pair B a b)) A :=
  .fst ha.regular.2 hB (.pair ha.regular.2 hB ha hb)

theorem snd_pair_ok : Δ.Has (.snd (.pair B a b)) (B.wk.subst (inst₂ (.fst (.pair B a b))
    (.refl (.fst (.pair B a b))))) := by
  rw [Exp.wk_inst₂]; exact .snd ha.regular.2 hB (.pair ha.regular.2 hB ha hb)

theorem wk_pair_ok : Derivable R (.ty (Δ.path (fst_pair_ok hB ha hb)).ctx B.wk) :=
  LiveWorld.wk_ty _ hB

theorem fstBeta_ok : Δ.Has (.fstBeta B a b) (.id A (.fst (.pair B a b)) a) :=
  .fstBeta ha.regular.2 hB ha hb

theorem sndBeta_ok : Δ.Has (.sndBeta B a b) (.id (B.subst (inst a))
    (Tm.transport B (.fst (.pair B a b)) a (.fstBeta B a b) (.snd (.pair B a b))) b) :=
  .sndBeta ha.regular.2 hB ha hb

/-- The three steps to the witness of `snd (a, b)`. -/
theorem witSnd_spec (hy : Is (form B) b y) : ∃ y₁ y₂,
    Moves Δ (.var 1) (.J B.wk (.fst (.pair B a b)) (.snd (.pair B a b)) a (.fstBeta B a b)) b
      (.sndBeta B a b) y₁ y ∧
    Moves Δ (jOver B.wk (.fst (.pair B a b)) (.snd (.pair B a b))) (.fst (.pair B a b)) a
      (.fstBeta B a b) y₂ y₁ ∧
    Moves Δ (.var 1) (.J B.wk (.fst (.pair B a b)) (.snd (.pair B a b)) (.fst (.pair B a b))
      (.refl (.fst (.pair B a b)))) (.snd (.pair B a b))
      (.jBeta B.wk (.fst (.pair B a b)) (.snd (.pair B a b))) y₂ (witSnd Δ B a b y) ∧
    Is (form B) (.snd (.pair B a b)) (witSnd Δ B a b y) := by
  obtain ⟨y₁, H₁, i₁⟩ := exists_bwd (sndBeta_ok hB ha hb) (y := y) (by rwa [form_subst])
  rw [form_subst] at i₁
  have hf := fst_pair_ok hB ha hb
  have hz := snd_pair_ok hB ha hb
  have hw := wk_pair_ok hB ha hb
  obtain ⟨y₂, H₂, i₂⟩ := Moves.exists_left hf (fstBeta_ok hB ha hb) (jOver_spec hf hw hz).1
    (y := y₁) (by rw [jOver_inst₂, form_ren]; exact i₁)
  have hj : Δ.Has _ _ := LiveWorld.jBeta_ok hf hw hz
  rw [jOver_inst₂, form_ren] at i₂
  obtain ⟨y₃, H₃, i₃⟩ := exists_fwd hj (x := y₂) (by rwa [form_subst, form_ren])
  rw [form_subst, form_ren] at i₃
  have e : witSnd Δ B a b y = y₃ := by
    change fwd Δ _ _ _ (trI Δ _ _ _ _ (bwd Δ _ _ _ y)) = _
    rw [show bwd Δ (.J B.wk (.fst (.pair B a b)) (.snd (.pair B a b)) a (.fstBeta B a b)) b
      (.sndBeta B a b) y = y₁ from H₁.trI_eq, H₂.trI_eq]
    exact H₃.tr_eq
  exact ⟨y₁, y₂, H₁, H₂, e ▸ H₃, e ▸ i₃⟩

/-- The step to the witness of `fst (a, b)`. -/
theorem witFst_spec (hx : Is (form A) a x) :
    Moves Δ (.var 1) (.fst (.pair B a b)) a (.fstBeta B a b)
      (bwd Δ (.fst (.pair B a b)) a (.fstBeta B a b) x) x ∧
    Is (form A) (.fst (.pair B a b)) (bwd Δ (.fst (.pair B a b)) a (.fstBeta B a b) x) := by
  obtain ⟨x₁, H₁, i₁⟩ := exists_bwd (fstBeta_ok hB ha hb) hx
  rw [show bwd Δ _ _ _ x = x₁ from H₁.trI_eq]; exact ⟨H₁, i₁⟩

theorem witPair_res (hx : Is (form A) a x) (hy : Is (form B) b y) (θ : Hom Δ' Δ) :
    (witPair Δ B a b x y).res θ =
      witPair Δ' (B.subst (lift θ.sub)) (a.subst θ.sub) (b.subst θ.sub) (x.res θ) (y.res θ) := by
  obtain ⟨y₁, y₂, H₁, H₂, H₃, _⟩ := witSnd_spec hB ha hb hy
  have H := ((witFst_spec hB ha hb hx).1.res θ).trI_eq
  have H₁ := H₁.res θ
  have H₂ := H₂.res θ
  have H₃ := H₃.res θ
  rw [jOver_subst] at H₂
  simp only [Exp.subst, wk_subst_lift] at H₁ H₂ H₃
  have K : witSnd Δ' (B.subst (lift θ.sub)) (a.subst θ.sub) (b.subst θ.sub) (y.res θ) =
      (witSnd Δ B a b y).res θ := by
    simp only [witSnd]
    rw [show bwd Δ' _ _ _ (y.res θ) = _ from H₁.trI_eq, H₂.trI_eq]; exact H₃.tr_eq
  exact congr (congrArg W.pair H.symm) K.symm

end Pair

/-- The premises of a pair. -/
structure PairData (R : Relations G) (Γ : Ctx S) (A B : Ty S) (a b : Tm S) : Prop where
  /-- The type of the first component. -/
  tyA : TyOk R Γ A
  /-- The type of the second component. -/
  tyB : TyOk R (A :: Γ) B
  /-- It is typed. -/
  tB : Derivable R (.ty (A :: Γ) B)
  /-- The first component. -/
  okA : TmOk R Γ a A
  /-- It is typed. -/
  ta : Derivable R (.tm Γ a A)
  /-- The second component. -/
  okB : TmOk R Γ b (B.subst (inst a))
  /-- It is typed. -/
  tb : Derivable R (.tm Γ b (B.subst (inst a)))

theorem thenSub_inst (a : Tm S) (σ : Nat → Tm S) : thenSub (inst a) σ = cons (a.subst σ) σ := by
  funext i; cases i <;> rfl

theorem wit_inst (a : Tm S) (σ : Nat → Tm S) (w : Nat → W Δ) :
    (fun i => wit (inst a i) Δ σ w) = cons (wit a Δ σ w) w := by
  funext i; cases i <;> rfl

theorem subst_inst {k : Kind} (u : Exp S k) (a : Tm S) (σ : Nat → Tm S) :
    (u.subst (inst a)).subst σ = (u.subst (lift σ)).subst (inst (a.subst σ)) := by
  rw [subst_thenSub, thenSub_inst, lift_inst]

theorem WEnv.under (e : WEnv Γ Δ σ w) (hA : Derivable R (.ty Γ A))
    (hB : Derivable R (.ty (A :: Γ) B)) :
    Derivable R (.ty (A.subst σ :: Δ.ctx) (B.subst (lift σ))) :=
  hB.subStable _ _ (Δ.ok.cons (e.ty hA)) (e.sub.lift (Δ.ok.cons (e.ty hA)))

/-- The premises of a pair in a world. -/
theorem PairData.at (H : PairData R Γ A B a b) (e : WEnv Γ Δ σ w) :
    Derivable R (.ty (A.subst σ :: Δ.ctx) (B.subst (lift σ))) ∧ Δ.Has (a.subst σ) (A.subst σ) ∧
      Δ.Has (b.subst σ) ((B.subst (lift σ)).subst (inst (a.subst σ))) ∧
      Is (form (A.subst σ)) (a.subst σ) (wit a Δ σ w) ∧
      Is (form (B.subst (lift σ))) (b.subst σ) (wit b Δ σ w) :=
  ⟨e.under H.ta.regular.2 H.tB, e.tm H.ta, subst_inst B a σ ▸ e.tm H.tb,
    by rw [form_subst]; exact H.okA.is e, by
    have := H.okB.is e
    rwa [form_subst] at this ⊢⟩

/-- A type over the end of a path. -/
theorem subst_endEnv (B : Ty S) (h : Δ.Has s T) (σ : Nat → Tm S) :
    B.subst (cons (.var 1) (thenSub σ (Hom.back h).sub)) = (B.subst (lift σ)).wk := by
  rw [Exp.wk, Exp.ren_subst]
  congr 1; funext i
  cases i with
  | zero => rfl
  | succ i => exact Hom.subst_back _ h

theorem endEnv_at (h : Δ.Has s T) (hp : Δ.Has p (.id T s t)) (σ : Nat → Tm S) :
    thenSub (cons (.var 1) (thenSub σ (Hom.back h).sub)) (Hom.at h hp).sub = cons t σ := by
  rw [thenSub_cons, thenSub_comp, Hom.back_at, thenSub_id]; rfl

theorem endEnv_wit_at (h : Δ.Has s T) (hp : Δ.Has p (.id T s t)) (X : W (Δ.path h))
    (w : Nat → W Δ) :
    resAll (cons X (resAll w (Hom.back h))) (Hom.at h hp) = cons (X.res (Hom.at h hp)) w := by
  rw [resAll_cons, resAll_comp, Hom.back_at, resAll_id]

theorem TmOk.pair (H : PairData R Γ A B a b) : TmOk R Γ (.pair B a b) (.sig A B) := by
  constructor
  · intro Δ σ w e
    obtain ⟨hB, ha, hb, ia, ib⟩ := H.at e
    obtain ⟨_, _, _, _, _, i₂⟩ := witSnd_spec hB ha hb ib
    obtain ⟨_, i₁⟩ := witFst_spec hB ha hb ia
    rw [form_subst] at i₁ i₂
    exact Is.pair i₁ i₂
  · intro Δ σ w e
    obtain ⟨hB, ha, hb, ia, ib⟩ := H.at e
    obtain ⟨y₁, y₂, H₁, H₂, H₃, i₃⟩ := witSnd_spec hB ha hb ib
    obtain ⟨m, i₁⟩ := witFst_spec hB ha hb ia
    have hf := fst_pair_ok hB ha hb
    have hβ := fstBeta_ok hB ha hb
    rw [form_subst] at i₁ i₃
    have f₁ := (m.fits_iff' H.tyA e hβ).2 (H.okA.fits e)
    refine ⟨f₁, ?_⟩
    have Sa := SubstOk.inst H.tyA H.okA H.ta
    -- along `sndBeta`
    have hβ₂ := sndBeta_ok hB ha hb
    rw [← subst_inst B a σ] at hβ₂
    have g₁ := (fits_subst Sa e).1 ((H₁.fits_iff' (H.tyB.subst Sa) e hβ₂).2 (H.okB.fits e))
    rw [thenSub_inst, wit_inst] at g₁
    -- back over `fstBeta`
    obtain ⟨X, hX, E, eX⟩ := exists_endEnv H.tyA e hf i₁ f₁
    have hv := (jOver_spec hf (wk_pair_ok hB ha hb) (snd_pair_ok hB ha hb)).1
    rw [← subst_endEnv B hf σ] at hv H₂
    have mX : Moves Δ (.var 1) _ _ _ _ (X.res (Hom.at hf hβ)) :=
      ⟨_, _, hf, hβ, Hom.end_ok hf, X, by rwa [form_ren, form_ren, form_subst], E, rfl⟩
    have M := Moves.fits_iff H.tyB hf hβ eX hv H₂
    rw [Hom.base, endEnv_at, endEnv_at, endEnv_wit_at, endEnv_wit_at, ← Hom.base, E, jOver_inst₂,
      jOver_inst₂, mX.right_unique m, subst_endEnv B hf σ] at M
    have g₂ := M.2 g₁
    -- along `jBeta`
    have eB : WEnv (A :: Γ) Δ _ _ := WEnv.cons e H.tyA ⟨hf, i₁, f₁⟩
    have hj : Δ.Has _ _ := LiveWorld.jBeta_ok hf (wk_pair_ok hB ha hb) (snd_pair_ok hB ha hb)
    rw [Exp.wk_inst₂, lift_inst] at hj
    exact (H₃.fits_iff' H.tyB eB hj).1 g₂
  · intro Δ σ w e Δ' θ
    obtain ⟨hB, ha, hb, ia, ib⟩ := H.at e
    have := witPair_res hB ha hb ia ib θ
    rw [subst_thenSub, subst_thenSub, subst_thenSub, ← H.okA.natural e θ, ← H.okB.natural e θ,
      show thenSub (lift σ) (lift θ.sub) = lift (thenSub σ θ.sub) from Exp.lift_subst _ _] at this
    exact this.symm

theorem TmOk.fstBeta (H : PairData R Γ A B a b) :
    TmOk R Γ (.fstBeta B a b) (.id A (.fst (.pair B a b)) a) :=
  .path (fun _ _ _ => rfl) fun e =>
    let ⟨hB, ha, hb, ia, _⟩ := H.at e
    (witFst_spec hB ha hb ia).1

theorem TmOk.sndBeta (H : PairData R Γ A B a b) : TmOk R Γ (.sndBeta B a b)
    (.id (B.subst (inst a)) (Tm.transport B (.fst (.pair B a b)) a (.fstBeta B a b)
      (.snd (.pair B a b))) b) := by
  refine .path (fun _ _ _ => rfl) fun {Δ σ w} e => ?_
  obtain ⟨hB, ha, hb, ia, ib⟩ := H.at e
  obtain ⟨y₁, y₂, H₁, H₂, H₃, i₃⟩ := witSnd_spec hB ha hb ib
  obtain ⟨x₀, _, K₁, K₂, _⟩ := witJ_spec (fst_pair_ok hB ha hb) (fstBeta_ok hB ha hb)
    (wk_pair_ok hB ha hb) (snd_pair_ok hB ha hb) (by rwa [form_ren])
  obtain rfl := K₁.left_unique H₃
  have E : wit (Tm.transport B (.fst (.pair B a b)) a (.fstBeta B a b) (.snd (.pair B a b)))
      Δ σ w = y₁ := by
    refine Eq.trans ?_ (K₂.right_unique H₂)
    change witJ Δ (B.wk.subst (lift (lift σ))) _ _ _ _ _ = _
    rw [wk_subst_lift]; rfl
  rw [E, Tm.transport_subst]
  exact H₁

end ComputationalPaths.DependentPath
