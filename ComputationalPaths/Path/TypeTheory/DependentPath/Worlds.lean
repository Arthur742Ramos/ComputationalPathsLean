/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.UniqueTypes

/-!
# Contexts as worlds

The gluing for dependent functions looks at a term in all contexts at once.  A *world* is a
well-formed context, and a map of worlds is a typed substitution.  Substitution is strictly
functorial, so maps of worlds compose without any coherence paths.

* `World`, `World.Hom`: contexts and typed substitutions.
* `World.path`: a world with one more end `y` and one more path from `a` to `y`.
* `Hom.pt b p`: the map that fills in the end `b` and the path `p`, over a map `θ`.
  `Hom.at` and `Hom.base` are the cases over the identity, `(b, p)` and `(a, refl a)`.
* `Hom.chain`: **the end of a path leads back to its start.**  A property of the maps to
  `Δ.path a` that passes from `(a', refl a')` to `(b', p')` in every such square holds at
  `(a, refl a)` if it holds at some `(b, p)`.  The three steps go from `p` to `p ⬝ refl b`,
  from there to `p ⬝ p⁻¹`, and from there to `refl a`.
* `connected_of_at`, `exists_filler`: two terms over `Δ.path a` that are connected at `(b, p)`
  are connected at `(a, refl a)`, and every term at `(b, p)` is the end of a transport.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-- A well-formed context. -/
structure World (S : Families.{u} G) (R : Relations G) where
  /-- The context. -/
  ctx : Ctx S
  /-- It is well formed. -/
  ok : Derivable R (.ctx ctx)

namespace World

/-- A term `t` of type `T` in the world `Δ`. -/
abbrev Has (Δ : World S R) (t : Tm S) (T : Ty S) : Prop := Derivable R (tm Δ.ctx t T)

/-- A map of worlds: a typed substitution of the variables of `Δ` by terms in `Δ'`. -/
@[ext] structure Hom (Δ' Δ : World S R) where
  /-- The substitution. -/
  sub : Nat → Tm S
  /-- It is typed. -/
  ok : SubOk R Δ.ctx Δ'.ctx sub

variable {Δ Δ₁ Δ₂ Δ₃ : World S R}

theorem Has.sub {t : Tm S} {T : Ty S} (h : Δ.Has t T) (θ : Hom Δ₁ Δ) :
    Δ₁.Has (t.subst θ.sub) (T.subst θ.sub) := h.subStable _ _ Δ₁.ok θ.ok

theorem Has.sub' {t : Tm S} {T T' : Ty S} (h : Δ.Has t T) (θ : Hom Δ₁ Δ)
    (e : T.subst θ.sub = T' := by rfl) : Δ₁.Has (t.subst θ.sub) T' := e ▸ h.sub θ

namespace Hom

/-- The identity. -/
def id (Δ : World S R) : Hom Δ Δ := ⟨.var, .id Δ.ok⟩

/-- First substitute `θ`, then `ρ`. -/
def comp (θ : Hom Δ₁ Δ) (ρ : Hom Δ₂ Δ₁) : Hom Δ₂ Δ where
  sub i := (θ.sub i).subst ρ.sub
  ok i A l := by
    have := (θ.ok i A l).subStable _ _ Δ₂.ok ρ.ok
    rwa [Exp.subst_subst] at this

theorem comp_id (θ : Hom Δ₁ Δ) : θ.comp (id Δ₁) = θ :=
  Hom.ext (funext fun _ => Exp.subst_var _)

theorem id_comp (θ : Hom Δ₁ Δ) : (id Δ).comp θ = θ := rfl

theorem assoc (θ : Hom Δ₁ Δ) (ρ : Hom Δ₂ Δ₁) (τ : Hom Δ₃ Δ₂) :
    (θ.comp ρ).comp τ = θ.comp (ρ.comp τ) :=
  Hom.ext (funext fun _ => Exp.subst_subst _ _ _)

theorem subst_comp {k : Kind} (t : Exp S k) (θ : Hom Δ₁ Δ) (ρ : Hom Δ₂ Δ₁) :
    t.subst (θ.comp ρ).sub = (t.subst θ.sub).subst ρ.sub := (Exp.subst_subst t _ _).symm

end Hom

/-! ## One more end and path -/

/-- The world with one more end `y : A` and one more path from `a` to `y`. -/
def path (Δ : World S R) {A : Ty S} {a : Tm S} (h : Δ.Has a A) : World S R :=
  ⟨pathCtx Δ.ctx A a, .pathCtx Δ.ok h.regular.2 h⟩

variable {A A' : Ty S} {a a' b b' p p' : Tm S}

theorem Has.id_ty (h : Δ.Has p (.id A a b)) : Derivable R (ty Δ.ctx (.id A a b)) := h.regular.2

namespace Hom

/-- Fill in the end `b` and the path `p`, over the map `θ`. -/
def pt (h : Δ.Has a A) (θ : Hom Δ₁ Δ) (hp : Δ₁.Has p (.id (A.subst θ.sub) (a.subst θ.sub) b)) :
    Hom Δ₁ (Δ.path h) where
  sub := cons p (cons b θ.sub)
  ok := (θ.ok.cons hp.regular.2.id_inv.2.2).cons (A := .id A.wk a.wk (.var 0)) (by
    simp only [Exp.subst, wk_subst_cons]; exact hp)

/-- The map that fills in `b` and `p`. -/
def «at» (h : Δ.Has a A) (hp : Δ.Has p (.id A a b)) : Hom Δ (Δ.path h) :=
  pt h (id Δ) (by simpa only [id, Exp.subst_var] using hp)

/-- The map that fills in `a` and `refl a`. -/
def base (h : Δ.Has a A) : Hom Δ (Δ.path h) := .at h (.refl h.regular.2 h)

/-- Forget the end and the path. -/
def back (h : Δ.Has a A) : Hom (Δ.path h) Δ where
  sub i := .var (i + 2)
  ok i B l := by
    have := Derivable.var (R := R) (Δ.path h).ok (.succ (.succ l))
    rwa [show B.wk.wk = B.subst fun i => .var (i + 2) by
      rw [Exp.wk, Exp.wk, Exp.ren_ren, Exp.ren_eq_subst]] at this

theorem subst_back {k : Kind} (t : Exp S k) (h : Δ.Has a A) :
    t.subst (back h).sub = t.wk.wk := by
  rw [Exp.wk, Exp.wk, Exp.ren_ren, Exp.ren_eq_subst]; rfl

theorem back_pt (h : Δ.Has a A) (θ : Hom Δ₁ Δ)
    (hp : Δ₁.Has p (.id (A.subst θ.sub) (a.subst θ.sub) b)) : (back h).comp (pt h θ hp) = θ := rfl

theorem back_at (h : Δ.Has a A) (hp : Δ.Has p (.id A a b)) : (back h).comp (.at h hp) = id Δ := rfl

theorem pt_comp (h : Δ.Has a A) (θ : Hom Δ₁ Δ)
    (hp : Δ₁.Has p (.id (A.subst θ.sub) (a.subst θ.sub) b)) (ρ : Hom Δ₂ Δ₁)
    (hp' : Δ₂.Has (p.subst ρ.sub) (.id (A.subst (θ.comp ρ).sub) (a.subst (θ.comp ρ).sub)
      (b.subst ρ.sub))) : (pt h θ hp).comp ρ = pt h (θ.comp ρ) hp' :=
  Hom.ext (cons_subst₂ _ _ _ _)
where
  cons_subst₂ (p b : Tm S) (σ τ : Nat → Tm S) : (fun i => (cons p (cons b σ) i).subst τ) =
      cons (p.subst τ) (cons (b.subst τ) fun i => (σ i).subst τ) := by
    funext i; rcases i with _ | _ | i <;> rfl

theorem end_ok (h : Δ.Has a A) : (Δ.path h).Has (.var 1) A.wk.wk :=
  .endVar Δ.ok h.regular.2 h

theorem path_ok (h : Δ.Has a A) : (Δ.path h).Has (.var 0) (.id A.wk.wk a.wk.wk (.var 1)) :=
  .pathVar Δ.ok h.regular.2 h

theorem path_ok' (_h : Δ.Has a A) (θ : Hom Δ₁ Δ) (h' : Δ₁.Has a' A') (eA : A' = A.subst θ.sub)
    (ea : a' = a.subst θ.sub) : (Δ₁.path h').Has (.var 0)
      (.id (A.subst (θ.comp (back h')).sub) (a.subst (θ.comp (back h')).sub) (.var 1)) := by
  subst eA ea
  rw [subst_comp, subst_comp, subst_back, subst_back]; exact path_ok h'

/-- A map `θ`, with the new end and path sent to the new end and path. -/
def over (h : Δ.Has a A) (θ : Hom Δ₁ Δ) (h' : Δ₁.Has a' A') (eA : A' = A.subst θ.sub)
    (ea : a' = a.subst θ.sub) : Hom (Δ₁.path h') (Δ.path h) :=
  pt h (θ.comp (back h')) (path_ok' h θ h' eA ea)

theorem over_sub (h : Δ.Has a A) (θ : Hom Δ₁ Δ) (h' : Δ₁.Has a' A') (eA : A' = A.subst θ.sub)
    (ea : a' = a.subst θ.sub) : (over h θ h' eA ea).sub = lift (lift θ.sub) := by
  funext i
  rcases i with _ | _ | i
  · rfl
  · rfl
  · exact subst_back _ h'

theorem over_at (h : Δ.Has a A) (θ : Hom Δ₁ Δ) (h' : Δ₁.Has a' A') (eA : A' = A.subst θ.sub)
    (ea : a' = a.subst θ.sub) (hp' : Δ₁.Has p' (.id A' a' b')) :
    (over h θ h' eA ea).comp (.at h' hp') = pt h θ (by rw [← eA, ← ea]; exact hp') := by
  refine Hom.ext (funext fun i => ?_)
  rcases i with _ | _ | i
  · rfl
  · rfl
  · exact ((Exp.subst_subst _ _ _).trans (Exp.subst_var _))

/-- Every map to a world with an end and a path comes from `pt`. -/
theorem eq_pt (h : Δ.Has a A) (ρ : Hom Δ₁ (Δ.path h)) :
    ∃ hp, ρ = pt h ((back h).comp ρ) (p := ρ.sub 0) (b := ρ.sub 1) hp := by
  have hp := (path_ok h).sub ρ
  refine ⟨?_, Hom.ext (funext fun i => ?_)⟩
  · rw [subst_comp, subst_comp, subst_back, subst_back]; exact hp
  · rcases i with _ | _ | i <;> rfl

end Hom

/-! ## From the end of a path back to its start -/

open Hom in
/-- **The end of a path leads back to its start.**  Let `P` be a property of the maps from `Δ`
to `Δ.path a`.  Suppose that `P` passes from the start of a path to its end in every square
`m`.  If `P` holds at some `(b, p)`, then it holds at `(a, refl a)`. -/
theorem Hom.chain (h : Δ.Has a A) (P : Hom Δ (Δ.path h) → Prop)
    (step : ∀ {A' : Ty S} {a' b' p' : Tm S} (h' : Δ.Has a' A') (hp' : Δ.Has p' (.id A' a' b'))
      (m : Hom (Δ.path h') (Δ.path h)), P (m.comp (base h')) → P (m.comp (.at h' hp')))
    (hp : Δ.Has p (.id A a b)) (H : P (.at h hp)) : P (base h) := by
  obtain ⟨hA, _, hb⟩ := hp.regular.2.id_inv
  have hr : Δ.Has (.refl b) (.id A b b) := .refl hA hb
  have hs : Δ.Has (Tm.symm A a b p) (.id A b a) := .symm Δ.ok hA h hb hp
  have h₁ : Δ.Has (Tm.trans A a b b p (.refl b)) (.id A a b) := .trans Δ.ok hA h hb hb hp hr
  have h₂ : Δ.Has (Tm.trans A a b a p (Tm.symm A a b p)) (.id A a a) :=
    .trans Δ.ok hA h hb h hp hs
  have hI := hp.regular.2
  -- from `p` to `p ⬝ refl b`
  obtain ⟨t₁, ht₁⟩ := (Connected.trans_refl Δ.ok hA h hb hp).sym Δ.ok hI h₁ hp
  have H₁ : P (.at h h₁) := by
    have w := end_ok hp
    let m : Hom (Δ.path hp) (Δ.path h) := pt h (back hp) (p := .var 1) (b := b.wk.wk) (by
      rw [subst_back, subst_back]; exact w)
    have e : ∀ {p' : Tm S} (hp' : Δ.Has p' (.id A a b)) {t : Tm S}
        (ht : Δ.Has t (.id (.id A a b) p p')), m.comp (.at hp ht) = .at h hp' := by
      intro p' hp' t ht
      refine Hom.ext (funext fun i => ?_)
      rcases i with _ | _ | i
      · rfl
      · exact Exp.wk_wk_inst₂ _ _ _
      · rfl
    have := step hp ht₁ m
    rw [e h₁ ht₁, base, e hp] at this
    exact this H
  -- from `p ⬝ refl b` to `p ⬝ p⁻¹`
  have H₂ : P (.at h h₂) := by
    let m : Hom (Δ.path hb) (Δ.path h) := pt h (back hb) (b := .var 1)
      (p := Tm.trans A.wk.wk a.wk.wk b.wk.wk (.var 1) p.wk.wk (.var 0)) (by
        rw [subst_back, subst_back]
        exact .trans (Δ.path hb).ok (.wk₂_ty Δ.ok hA hb hA) (.wk₂_tm Δ.ok hA hb h)
          (.wk₂_tm Δ.ok hA hb hb) (end_ok hb) (.wk₂_tm Δ.ok hA hb hp) (path_ok hb))
    have e : ∀ {c q : Tm S} (hq : Δ.Has q (.id A b c))
        (hp' : Δ.Has (Tm.trans A a b c p q) (.id A a c)), m.comp (.at hb hq) = .at h hp' := by
      intro c q hq hp'
      refine Hom.ext (funext fun i => ?_)
      rcases i with _ | _ | i
      · change (Tm.trans A.wk.wk a.wk.wk b.wk.wk (.var 1) p.wk.wk (.var 0)).subst (inst₂ c q) = _
        simp only [Tm.trans_subst, Exp.wk_wk_inst₂]; rfl
      · rfl
      · rfl
    have := step hb hs m
    rw [e hs h₂, base, e hr h₁] at this
    exact this H₁
  -- from `p ⬝ p⁻¹` to `refl a`
  obtain ⟨t₃, ht₃⟩ := Connected.trans_symm Δ.ok hA h hb hp
  have w := end_ok h₂
  let m : Hom (Δ.path h₂) (Δ.path h) := pt h (back h₂) (p := .var 1) (b := a.wk.wk) (by
    rw [subst_back, subst_back]; exact w)
  have e : ∀ {p' : Tm S} (hp' : Δ.Has p' (.id A a a)) {t : Tm S}
      (ht : Δ.Has t (.id (.id A a a) (Tm.trans A a b a p (Tm.symm A a b p)) p')),
      m.comp (.at h₂ ht) = .at h hp' := by
    intro p' hp' t ht
    refine Hom.ext (funext fun i => ?_)
    rcases i with _ | _ | i
    · rfl
    · exact Exp.wk_wk_inst₂ _ _ _
    · rfl
  have := step h₂ ht₃ m
  rw [e (.refl hA h) ht₃, base, e h₂] at this
  exact this H₂

/-! ## Terms along a path -/

section Terms

variable {B : Ty S} {c d s t z : Tm S}

/-- Connected terms have the type. -/
theorem _root_.ComputationalPaths.DependentPath.Connected.has (h : Connected R Δ.ctx B s t) :
    Δ.Has s B ∧ Δ.Has t B :=
  let ⟨_, h⟩ := h
  h.regular.2.id_inv.2

theorem _root_.ComputationalPaths.DependentPath.Connected.flip (h : Connected R Δ.ctx B s t) :
    Connected R Δ.ctx B t s := h.sym Δ.ok h.has.1.regular.2 h.has.1 h.has.2

theorem _root_.ComputationalPaths.DependentPath.Connected.then (h : Connected R Δ.ctx B s t)
    (h' : Connected R Δ.ctx B t z) : Connected R Δ.ctx B s z :=
  h.tr Δ.ok h.has.1.regular.2 h.has.1 h.has.2 h'.has.2 h'

theorem _root_.ComputationalPaths.DependentPath.Connected.sub (h : Connected R Δ.ctx B s t)
    (θ : Hom Δ₁ Δ) :
    Connected R Δ₁.ctx (B.subst θ.sub) (s.subst θ.sub) (t.subst θ.sub) :=
  let ⟨_, h⟩ := h
  ⟨_, Has.sub h θ⟩

/-- A term at `(a, refl a)` extends along the path variable, up to a path. -/
theorem jOver_spec (h : Δ.Has a A) (hB : Derivable R (ty (Δ.path h).ctx B))
    (hd : Δ.Has d (B.subst (Hom.base h).sub)) : (Δ.path h).Has (jOver B a d) B ∧
      Connected R Δ.ctx (B.subst (Hom.base h).sub) ((jOver B a d).subst (Hom.base h).sub) d := by
  refine ⟨.jOver h hB hd, ?_⟩
  change Connected R Δ.ctx _ ((jOver B a d).subst (inst₂ a (.refl a))) d
  rw [jOver_inst₂]
  exact ⟨_, .jBeta h.regular.2 h hB hd⟩

/-- Terms that are connected at `(a, refl a)` are connected. -/
theorem connected_of_base (h : Δ.Has a A) (hs : (Δ.path h).Has s B) (ht : (Δ.path h).Has t B)
    (e : Connected R Δ.ctx (B.subst (Hom.base h).sub) (s.subst (Hom.base h).sub)
      (t.subst (Hom.base h).sub)) : Connected R (Δ.path h).ctx B s t :=
  let ⟨_, hd⟩ := e
  ⟨_, .jOver h (.id hs.regular.2 hs ht) hd⟩

/-- Terms that are connected at some `(b, p)` are connected at `(a, refl a)`. -/
theorem connected_of_at (h : Δ.Has a A) (hs : (Δ.path h).Has s B) (ht : (Δ.path h).Has t B)
    (hp : Δ.Has p (.id A a b))
    (e : Connected R Δ.ctx (B.subst (Hom.at h hp).sub) (s.subst (Hom.at h hp).sub)
      (t.subst (Hom.at h hp).sub)) : Connected R (Δ.path h).ctx B s t := by
  refine connected_of_base h hs ht (Hom.chain h (fun θ => Connected R Δ.ctx (B.subst θ.sub)
    (s.subst θ.sub) (t.subst θ.sub)) (fun h' hp' m e => ?_) hp e)
  simp only [Hom.subst_comp] at e ⊢
  exact (connected_of_base h' (hs.sub m) (ht.sub m) e).sub _

/-- **Every term at the end of a path is a transport.**  For `c` of type `B[b, p]` there is a
term `z` of type `B[a, refl a]` whose transport along `p` is connected to `c`. -/
theorem exists_filler (h : Δ.Has a A) (hB : Derivable R (ty (Δ.path h).ctx B))
    (hp : Δ.Has p (.id A a b)) (hc : Δ.Has c (B.subst (Hom.at h hp).sub)) :
    ∃ z, Δ.Has z (B.subst (Hom.base h).sub) ∧
      Connected R Δ.ctx (B.subst (Hom.at h hp).sub) (.J B a z b p) c := by
  obtain ⟨z, hz, H⟩ := Hom.chain h (fun θ => ∃ z, Δ.Has z (B.subst θ.sub) ∧
    ∀ t, (Δ.path h).Has t B → Connected R Δ.ctx (B.subst θ.sub) (t.subst θ.sub) z →
      Connected R Δ.ctx (B.subst (Hom.at h hp).sub) (t.subst (Hom.at h hp).sub) c)
    (fun {A' a' b' p'} h' hp' m ⟨z, hz, H⟩ => by
      simp only [Hom.subst_comp] at hz H ⊢
      have hBm : Derivable R (ty (Δ.path h').ctx (B.subst m.sub)) :=
        hB.subStable _ _ (Δ.path h').ok m.ok
      obtain ⟨hz', e⟩ := jOver_spec h' hBm hz
      refine ⟨_, hz'.sub _, fun t ht e' => H t ht ?_⟩
      exact ((connected_of_at h' (ht.sub m) hz' hp' e').sub _).then e)
    hp ⟨c, hc, fun _ _ e => e⟩
  obtain ⟨hz', e⟩ := jOver_spec h hB hz
  have := H _ hz' e
  refine ⟨z, hz, ?_⟩
  rwa [show (jOver B a z).subst (Hom.at h hp).sub = .J B a z b p from jOver_inst₂ _ _ _ _ _]
    at this

end Terms

end World

end ComputationalPaths.DependentPath
