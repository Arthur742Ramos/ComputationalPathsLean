/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Reach

/-!
# Witnesses of open terms

A term `t` in a context `Γ` turns closed terms `σ` for the variables, with witnesses
`w` of them, into witnesses of `t[σ]`.  This is `wit R t σ w`.  The computation
steps say how: a witness of `a` moves back along `fstBeta B a b` to a witness of
`fst (a, b)`, and so on.

* `Fits R A σ w t x`: the witnesses `x` of `t : A[σ]` are the right ones.  For an
  identity type this says that the path moves the witnesses of one end to those of
  the other, and for a family that `t` comes from a given point (`Reach`).
* `Closing`, `Link`: closed terms for a context with witnesses, and a change of them
  along one closed path.
* `TyOk`, `TmOk`: what a type and a term have to satisfy.
* `Fits.along`: moving along a path between two terms of the same type.

`GluingSound.lean` proves `TyOk` and `TmOk` for all derivable judgements.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-! ## Path induction along the path variable -/

/-- Path induction with an open end and path. -/
def jOver (C : Ty S) (a d : Tm S) : Tm S := .J C.wkOver a.wk.wk d.wk.wk (.var 1) (.var 0)

theorem jOver_inst₂ (C : Ty S) (a d b p : Tm S) :
    (jOver C a d).subst (inst₂ b p) = .J C a d b p := by
  simp only [jOver, Exp.subst, wkOver_lift_inst₂, Exp.wk_wk_inst₂]; rfl

theorem wkOver_subst {k : Kind} (u : Exp S k) (σ : Nat → Tm S) :
    u.wkOver.subst (lift (lift (lift (lift σ)))) = (u.subst (lift (lift σ))).wkOver := by
  rw [Exp.wkOver, Exp.wkOver, Exp.ren_ren, Exp.ren_ren, Exp.subst_ren, Exp.ren_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | _ | i)
  · rfl
  · rfl
  · simp only [liftRen_succ, lift_succ, Exp.wk, Exp.ren_ren]

theorem jOver_subst (C : Ty S) (a d : Tm S) (σ : Nat → Tm S) :
    (jOver C a d).subst (lift (lift σ)) =
      jOver (C.subst (lift (lift σ))) (a.subst σ) (d.subst σ) := by
  simp only [jOver, Exp.subst, wkOver_subst, wk_subst_lift]; rfl

theorem Derivable.jOver {Γ : Ctx S} {A C : Ty S} {a d : Tm S} (ha : Derivable R (tm Γ a A))
    (hC : Derivable R (ty (DependentPath.pathCtx Γ A a) C))
    (hd : Derivable R (tm Γ d (C.subst (inst₂ a (.refl a))))) :
    Derivable R (tm (DependentPath.pathCtx Γ A a) (jOver C a d) C) := by
  obtain ⟨hΓ, hA⟩ := ha.regular
  have hc := Derivable.pathCtx hΓ hA ha
  have h₁ := pathCtx_ren hA.renStable ha.renStable (hΓ.cons hA) (RenOk.wk Γ A)
  have h₂ := pathCtx_ren (hA.wk_ty (.cons hΓ hA)).renStable (ha.wk_tm (.cons hΓ hA)).renStable
    hc (RenOk.wk _ _)
  have hC' := (hC.renStable _ _ h₁.1 h₁.2).renStable _ _ h₂.1 h₂.2
  have := Derivable.J (.wk₂_ty hΓ hA ha hA) (.wk₂_tm hΓ hA ha ha) (.endVar hΓ hA ha)
    (.pathVar hΓ hA ha) hC' (d := d.wk.wk) (by
      rw [show (Exp.refl a.wk.wk) = (Exp.refl a).wk.wk from rfl, wkOver_inst₂]
      exact .wk₂_tm hΓ hA ha hd)
  rwa [wkOver_end] at this

/-! ## Witnesses of open terms -/

/-- Witnesses of `J C a d b p` from those of `d`: back along `jBeta`, then along `p`. -/
def witJ (R : Relations G) (C : Ty S) (a d b p : Tm S) (x : W S) : W S :=
  tr R (jOver C a d) a b p (bwd R (.J C a d a (.refl a)) d (.jBeta C a d) x)

/-- Witnesses of `snd (a, b)` from those of `b`: back along `sndBeta`, back along the
transport over `fstBeta`, and then along the computation of transport. -/
def witSnd (R : Relations G) (B : Ty S) (a b : Tm S) (y : W S) : W S :=
  let f := Exp.fst (.pair B a b)
  let z := Exp.snd (.pair B a b)
  fwd R (.J B.wk f z f (.refl f)) z (.jBeta B.wk f z) (trI R (jOver B.wk f z) f a (.fstBeta B a b)
    (bwd R (.J B.wk f z a (.fstBeta B a b)) b (.sndBeta B a b) y))

/-- Witnesses of `(a, b)` from those of `a` and `b`. -/
def witPair (R : Relations G) (B : Ty S) (a b : Tm S) (x y : W S) : W S :=
  .pair (bwd R (.fst (.pair B a b)) a (.fstBeta B a b) x) (witSnd R B a b y)

/-- The witnesses of an open term. -/
def wit (R : Relations G) : {k : Kind} → Exp S k → (Nat → Tm S) → (Nat → W S) → W S
  | _, .var i, _, w => w i
  | _, .vertex v, _, _ => .cls (vertexCls R v)
  | _, .pair B a b, σ, w =>
      witPair R (B.subst (lift σ)) (a.subst σ) (b.subst σ) (wit R a σ w) (wit R b σ w)
  | _, .fst s, σ, w => (wit R s σ w).fst
  | _, .snd s, σ, w => (wit R s σ w).snd
  | _, .J C a d b p, σ, w =>
      witJ R (C.subst (lift (lift σ))) (a.subst σ) (d.subst σ) (b.subst σ) (p.subst σ) (wit R d σ w)
  | _, _, _, _ => .star

theorem wit_subst {k : Kind} (t : Exp S k) (τ σ : Nat → Tm S) (w : Nat → W S) :
    wit R (t.subst τ) σ w =
      wit R t (fun i => (τ i).subst σ) (fun i => wit R (τ i) σ w) := by
  induction t <;> simp_all only [Exp.subst, wit, Exp.subst_subst, Exp.lift_subst]

theorem wit_wk {k : Kind} (t : Exp S k) (a : Tm S) (x : W S) (σ : Nat → Tm S) (w : Nat → W S) :
    wit R t.wk (cons a σ) (cons x w) = wit R t σ w := by
  rw [Exp.wk, Exp.ren_eq_subst, wit_subst]; rfl

/-- Paths in the base have no data. -/
theorem wit_quote {v w : G.Vertex} (p : BasePath G v w) (σ : Nat → Tm S) (x : Nat → W S) :
    wit R (quote S p) σ x = .star := by
  induction p with
  | edge e => rfl
  | refl v => rfl
  | symm p ih => rfl
  | trans p q ih ih' =>
      change witJ R _ _ _ _ _ (wit R (quote S p) σ x) = _
      rw [ih]; rfl

/-- The witnesses `x` of `t : A[σ]` are the right ones. -/
def Fits (R : Relations G) : {k : Kind} → Exp S k → (Nat → Tm S) → (Nat → W S) →
    Tm S → W S → Prop
  | _, .base, _, _, t, x => Good R .leaf t x
  | _, .sig A B, σ, w, t, z => ∃ x y, z = .pair x y ∧ Fits R A σ w (.fst t) x ∧
      Fits R B (cons (.fst t) σ) (cons x w) (.snd t) y
  | _, .fam F a, σ, _, t, x => x = .star ∧ Reach R F (a.subst σ) t
  | _, .id _ a b, σ, w, t, x => x = .star ∧
      fwd R (a.subst σ) (b.subst σ) t (wit R a σ w) = wit R b σ w
  | _, _, _, _, _, x => x = .star

theorem Fits.good {k : Kind} {A : Exp S k} {σ : Nat → Tm S} {w : Nat → W S} {t : Tm S} {x : W S}
    (h : Fits R A σ w t x) : Good R (shape A) t x := by
  induction A generalizing σ w t x with
  | base => exact h
  | sig A B iA iB => obtain ⟨x, y, rfl, hx, hy⟩ := h; exact ⟨x, y, rfl, iA hx, iB hy⟩
  | id => exact h.1
  | fam => exact h.1
  | _ => exact h

theorem cons_subst (a : Tm S) (σ τ : Nat → Tm S) :
    (fun i => (cons a σ i).subst τ) = cons (a.subst τ) fun i => (σ i).subst τ := by
  funext i; cases i <;> rfl

private theorem fits_tm (a : Tm S) {σ : Nat → Tm S} {w : Nat → W S} {t : Tm S} {x : W S} :
    Fits R a σ w t x ↔ x = .star := by cases a <;> exact Iff.rfl

theorem fits_subst {k : Kind} (A : Exp S k) : ∀ {τ σ : Nat → Tm S} {w : Nat → W S} {t : Tm S}
    {x : W S}, Fits R (A.subst τ) σ w t x ↔
      Fits R A (fun i => (τ i).subst σ) (fun i => wit R (τ i) σ w) t x := by
  induction A with
  | sig A B iA iB =>
      intro τ σ w t z
      refine exists_congr fun x => exists_congr fun y => and_congr_right fun _ =>
        and_congr iA (iB.trans ?_)
      have e : (fun i => (lift τ i).subst (cons (.fst t) σ)) =
          cons (.fst t) fun i => (τ i).subst σ := by
        funext i; cases i with
        | zero => rfl
        | succ i => exact wk_subst_cons _ _ _
      have e' : (fun i => wit R (lift τ i) (cons (.fst t) σ) (cons x w)) =
          cons x fun i => wit R (τ i) σ w := by
        funext i; cases i with
        | zero => rfl
        | succ i => exact wit_wk _ _ _ _ _
      rw [e, e']
  | id A a b _ _ _ =>
      intro τ σ w t x
      simp only [Exp.subst, Fits, Exp.subst_subst, wit_subst]
  | base => intros; exact Iff.rfl
  | pi => intros; exact Iff.rfl
  | univ => intros; exact Iff.rfl
  | el => intros; exact Iff.rfl
  | fam F a _ =>
      intro τ σ w t x
      simp only [Exp.subst, Fits, Exp.subst_subst]
  | _ => intros; exact (fits_tm _).trans (fits_tm _).symm

theorem fits_wk {k : Kind} (A : Exp S k) {a t : Tm S} {x y : W S} {σ : Nat → Tm S}
    {w : Nat → W S} : Fits R A.wk (cons a σ) (cons x w) t y ↔ Fits R A σ w t y := by
  rw [Exp.wk, Exp.ren_eq_subst, fits_subst]; exact Iff.rfl

theorem fits_inst {k : Kind} (A : Exp S k) {a t : Tm S} {y : W S} {σ : Nat → Tm S}
    {w : Nat → W S} : Fits R (A.subst (inst a)) σ w t y ↔
      Fits R A (cons (a.subst σ) σ) (cons (wit R a σ w) w) t y := by
  rw [fits_subst, cons_subst]
  have e : (fun i => wit R (inst a i) σ w) = cons (wit R a σ w) w := by
    funext i; cases i <;> rfl
  rw [e]; exact Iff.rfl

theorem fits_inst₂ {k : Kind} (A : Exp S k) {b p t : Tm S} {y : W S} {σ : Nat → Tm S}
    {w : Nat → W S} : Fits R (A.subst (inst₂ b p)) σ w t y ↔
      Fits R A (cons (p.subst σ) (cons (b.subst σ) σ))
        (cons (wit R p σ w) (cons (wit R b σ w) w)) t y := by
  rw [fits_subst, cons_subst, cons_subst]
  have e : (fun i => wit R (inst₂ b p i) σ w) =
      cons (wit R p σ w) (cons (wit R b σ w) w) := by
    funext i; rcases i with _ | _ | i <;> rfl
  rw [e]; exact Iff.rfl

/-! ## Closed terms with witnesses, and changes along a path -/

/-- Closed terms `σ` for the variables of `Γ`, with the right witnesses `w`. -/
structure Closing (R : Relations G) (Γ : Ctx S) (σ : Nat → Tm S) (w : Nat → W S) : Prop where
  /-- The terms are typed. -/
  sub : SubOk R Γ [] σ
  /-- The witnesses are the right ones. -/
  fits : ∀ i A, Lookup Γ i A → Fits R A σ w (σ i) (w i)

theorem Closing.nil (σ : Nat → Tm S) (w : Nat → W S) : Closing R [] σ w :=
  ⟨(fun _ _ l => nomatch l), (fun _ _ l => nomatch l)⟩

theorem Closing.cons {Γ : Ctx S} {A : Ty S} {σ : Nat → Tm S} {w : Nat → W S} (h : Closing R Γ σ w)
    {a : Tm S} {x : W S} (ha : Derivable R (tm [] a (A.subst σ))) (hx : Fits R A σ w a x) :
    Closing R (A :: Γ) (cons a σ) (cons x w) where
  sub := h.sub.cons ha
  fits i B l := by
    cases l with
    | zero => exact (fits_wk _).2 hx
    | succ l => exact (fits_wk _).2 (h.fits _ _ l)

/-- Terms `σ` that depend on an end and a path to it.  At `(a, refl a)` they have the
witnesses `w`, and at `(b, p)` the witnesses `w'`, which come from `w` along `p`. -/
structure Link (R : Relations G) (Γ : Ctx S) (A : Ty S) (a b p : Tm S) (σ : Nat → Tm S)
    (w w' : Nat → W S) : Prop where
  /-- The path is typed. -/
  step : Step R A a b p
  /-- The terms are typed. -/
  sub : SubOk R Γ (pathCtx [] A a) σ
  /-- The witnesses at the start are the right ones. -/
  env : Closing R Γ (fun i => (σ i).subst (inst₂ a (.refl a))) w
  /-- The witnesses at the end come from those at the start. -/
  tr : ∀ i B, Lookup Γ i B → w' i = tr R (σ i) a b p (w i)

theorem Link.cons {Γ : Ctx S} {A T : Ty S} {a b p u : Tm S} {σ : Nat → Tm S} {w w' : Nat → W S}
    {x : W S} (h : Link R Γ A a b p σ w w')
    (hu : Derivable R (tm (pathCtx [] A a) u (T.subst σ)))
    (hx : Fits R T (fun i => (σ i).subst (inst₂ a (.refl a))) w (u.subst (inst₂ a (.refl a))) x) :
    Link R (T :: Γ) A a b p (cons u σ) (cons x w) (cons (DependentPath.tr R u a b p x) w') where
  step := h.step
  sub := h.sub.cons hu
  env := by
    rw [cons_subst]
    refine h.env.cons ?_ hx
    have := hu.subStable [] _ .nil h.step.sub_start
    rwa [Exp.subst_subst] at this
  tr i B l := by
    cases l with
    | zero => rfl
    | succ l => exact h.tr _ _ l

theorem wk₂_ends (σ : Nat → Tm S) (b p : Tm S) :
    (fun i => (σ i).wk.wk.subst (inst₂ b p)) = σ := funext fun _ => Exp.wk_wk_inst₂ _ _ _

theorem wk₂_subst {k : Kind} (t : Exp S k) (σ : Nat → Tm S) :
    (t.subst σ).wk.wk = t.subst fun i => (σ i).wk.wk := by
  simp only [Exp.wk, Exp.ren_subst]

theorem SubOk.wk₂ {Γ : Ctx S} {A : Ty S} {a : Tm S} {σ : Nat → Tm S} (h : SubOk R Γ [] σ)
    (ha : Derivable R (tm [] a A)) : SubOk R Γ (pathCtx [] A a) (fun i => (σ i).wk.wk) := by
  intro i B l
  have := Derivable.wk₂_tm .nil ha.regular.2 ha (h i B l)
  rwa [wk₂_subst] at this

/-- Terms that do not depend on the path. -/
theorem Closing.link {Γ : Ctx S} {σ : Nat → Tm S} {w : Nat → W S} (h : Closing R Γ σ w) {A : Ty S}
    {a b p : Tm S} (s : Step R A a b p) : Link R Γ A a b p (fun i => (σ i).wk.wk) w w where
  step := s
  sub := h.sub.wk₂ s.start
  env := by rw [wk₂_ends]; exact h
  tr i B l := by
    have g := (h.fits i B l).good
    rw [← shape_subst B σ] at g
    exact (g.tr_const s (h.sub i B l)).symm

/-- The right witnesses of terms of type `T` move along paths to right witnesses. -/
def TyOk (R : Relations G) (Γ : Ctx S) (T : Ty S) : Prop :=
  ∀ {A : Ty S} {a b p u : Tm S} {σ : Nat → Tm S} {w w' : Nat → W S} {x : W S},
    Link R Γ A a b p σ w w' → Derivable R (tm (pathCtx [] A a) u (T.subst σ)) →
    Good R (shape T) (u.subst (inst₂ a (.refl a))) x →
    (Fits R T (fun i => (σ i).subst (inst₂ a (.refl a))) w (u.subst (inst₂ a (.refl a))) x ↔
      Fits R T (fun i => (σ i).subst (inst₂ b p)) w' (u.subst (inst₂ b p)) (tr R u a b p x))

/-- The witnesses of `t` are the right ones, and they move along paths to witnesses
of `t`. -/
structure TmOk (R : Relations G) (Γ : Ctx S) (t : Tm S) (T : Ty S) : Prop where
  /-- The witnesses are the right ones. -/
  fits : ∀ {σ : Nat → Tm S} {w : Nat → W S}, Closing R Γ σ w →
    Fits R T σ w (t.subst σ) (wit R t σ w)
  /-- They move along paths. -/
  tr : ∀ {A : Ty S} {a b p : Tm S} {σ : Nat → Tm S} {w w' : Nat → W S},
    Link R Γ A a b p σ w w' → wit R t (fun i => (σ i).subst (inst₂ b p)) w' =
      tr R (t.subst σ) a b p (wit R t (fun i => (σ i).subst (inst₂ a (.refl a))) w)

section Along

variable {Γ : Ctx S} {T : Ty S} {σ : Nat → Tm S} {w : Nat → W S} {a b p : Tm S} {x : W S}

/-- Moving along a path between two terms of the same type. -/
theorem Closing.along (h : Closing R Γ σ w) (hT : TyOk R Γ T) (s : Step R (T.subst σ) a b p)
    (hx : Good R (shape T) a x) :
    Fits R T σ w a x ↔ Fits R T σ w b (fwd R a b p x) := by
  have hu := s.endVar
  rw [wk₂_subst] at hu
  have := hT (x := x) (h.link s) hu hx
  rw [wk₂_ends, wk₂_ends] at this
  exact this

theorem Closing.fits_bwd (h : Closing R Γ σ w) (hT : TyOk R Γ T) (s : Step R (T.subst σ) a b p)
    (hx : Fits R T σ w b x) : Fits R T σ w a (bwd R a b p x) := by
  have g := hx.good
  rw [← shape_subst T σ] at g
  refine (h.along hT s ?_).2 ?_
  · have := g.bwd s; rwa [shape_subst] at this
  · rwa [g.fwd_bwd s]

theorem Closing.fits_fwd (h : Closing R Γ σ w) (hT : TyOk R Γ T) (s : Step R (T.subst σ) a b p)
    (hx : Fits R T σ w a x) : Fits R T σ w b (fwd R a b p x) :=
  (h.along hT s hx.good).1 hx

end Along

end ComputationalPaths.DependentPath
