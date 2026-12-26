/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessSteps

/-!
# Every term has the right witnesses

`Derivable.glued`: in a calculus with the triangle rule and no functions, every derivable type
satisfies `TyOk` and every derivable term satisfies `TmOk`.  The proof is an induction
over the rules.  The case of each rule is a lemma, and only `TmOk.pairEta` needs the
triangle rule: path induction and its computation rule are covered by the fact that
nothing moves along `refl`, and the witnesses of a pair are defined by the beta steps.
-/

namespace ComputationalPaths.DependentPath.ClosedTerms

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-! ## Types -/

section Types

variable {Γ : Ctx S} {A B X : Ty S} {a b : Tm S}

theorem _root_.ComputationalPaths.DependentPath.SubOk.apply
    {Δ Θ : Ctx S} {T : Ty S} {t : Tm S} {σ τ : Nat → Tm S}
    (hΘ : Derivable R (ctx Θ)) (hτ : SubOk R Δ Θ τ) (h : Derivable R (tm Δ t (T.subst σ))) :
    Derivable R (tm Θ (t.subst τ) (T.subst fun i => (σ i).subst τ)) := by
  have := h.subStable Θ τ hΘ hτ
  rwa [Exp.subst_subst] at this

theorem TyOk.wk (h : TyOk R Γ A) : TyOk R (X :: Γ) A.wk := by
  intro A' a b p u σ w w' x l hu hx
  have e : ∀ {σ : Nat → Tm S} {w : Nat → W S} {t : Tm S} {x : W S}, Fits R A.wk σ w t x ↔
      Fits R A (fun i => σ (i + 1)) (fun i => w (i + 1)) t x := by
    intro σ w t x
    rw [Exp.wk, Exp.ren_eq_subst, fits_subst]; exact Iff.rfl
  rw [e, e]
  have l' : Link R Γ A' a b p (fun i => σ (i + 1)) (fun i => w (i + 1)) (fun i => w' (i + 1)) :=
    { step := l.step
      sub := fun i B h => by
        have := l.sub _ _ (.succ (B := X) h)
        rwa [Exp.wk, Exp.subst_ren] at this
      env := ⟨fun i B h => by
          have := l.env.sub _ _ (.succ (B := X) h)
          rwa [Exp.wk, Exp.subst_ren] at this,
        fun i B h => by
          have := l.env.fits _ _ (.succ (B := X) h)
          rw [Exp.wk, Exp.ren_eq_subst, fits_subst] at this
          exact this⟩
      tr := fun i B h => l.tr _ _ (.succ (B := X) h) }
  refine h l' ?_ (by rwa [shape_ren] at hx)
  rwa [Exp.wk, Exp.subst_ren] at hu

theorem TyOk.base : TyOk R Γ .base := by
  intro A' a b p u σ w w' x l hu hx
  exact ⟨fun _ => hx.tr l.step (T := .base) hu, fun _ => hx⟩

theorem TyOk.fam {F : S.Sym} : TyOk R Γ (.fam F a) := by
  intro A' a b p u σ w w' x l hu hx
  cases hx
  refine and_congr Iff.rfl ?_
  have := Reach.iff l.step hu
  rwa [Exp.subst_subst, Exp.subst_subst] at this

theorem TyOk.sig (hA : TyOk R Γ A) (hB : TyOk R (A :: Γ) B) : TyOk R Γ (.sig A B) := by
  intro A' a b p u σ w w' z l hu hz
  obtain ⟨x, y, rfl, hx, hy⟩ := hz
  obtain ⟨tA, tB⟩ := Derivable.sig_inv hu.regular.2
  have h₁ := Derivable.fst tA tB hu
  have h₂ := Derivable.snd tA tB hu
  rw [lift_subst_inst] at h₂
  have eA := hA l h₁ hx
  have eB := fun (hx : Fits R A (fun i => (σ i).subst (inst₂ a (.refl a))) w
      ((Exp.fst u).subst (inst₂ a (.refl a))) x) => hB (l.cons h₁ hx) h₂ hy
  rw [cons_subst, cons_subst] at eB
  constructor
  · rintro ⟨_, _, e, k, k'⟩
    cases e
    exact ⟨_, _, rfl, eA.1 k, (eB k).1 k'⟩
  · rintro ⟨_, _, e, k, k'⟩
    cases e
    exact ⟨_, _, rfl, eA.2 k, (eB (eA.2 k)).2 k'⟩

/-- Witnesses of `t[σ]` have the shape of the type. -/
theorem TmOk.good {T : Ty S} {t : Tm S} (h : TmOk R Γ t T) {σ : Nat → Tm S} {w : Nat → W S}
    (e : Closing R Γ σ w) : Good R (shape T) (t.subst σ) (wit R t σ w) := (h.fits e).good

theorem TyOk.id (ha : TmOk R Γ a A) (hb : TmOk R Γ b A)
    (tb : Derivable R (tm Γ b A)) : TyOk R Γ (.id A a b) := by
  intro A' s t p u σ w w' z l hu hz
  cases hz
  have hc := l.step.endVar.regular.1
  have hb' := tb.subStable _ σ hc l.sub
  have ga := ha.good l.env
  have gb := hb.good l.env
  rw [← Exp.subst_subst] at ga gb
  have tu₀ := hu.subStable _ _ .nil l.step.sub_start
  have su : Step R _ _ _ _ := Step.of_path tu₀
  have n := fwd_natural l.step hu (by rwa [shape_subst])
  have gu := Good.fwd su (w := wit R a _ w) (by rwa [shape_subst, shape_subst])
  rw [shape_subst, shape_subst] at gu
  have e : ∀ τ : Nat → Tm S, ∀ t : Tm S, (t.subst σ).subst τ = t.subst fun i => (σ i).subst τ :=
    fun τ t => Exp.subst_subst _ _ _
  refine and_congr (Iff.intro (fun _ => rfl) fun _ => rfl) ?_
  rw [ha.tr l, hb.tr l, ← e, ← e, ← e, ← e, n]
  refine ⟨congrArg _, fun h => ?_⟩
  have h := congrArg (trI R (b.subst σ) s t p) h
  rwa [Good.trI_tr l.step hb' (by rwa [shape_subst]),
    Good.trI_tr l.step hb' (by rwa [shape_subst])] at h

/-- Links extend by typed terms. -/
theorem Link.term {A' : Ty S} {s t p : Tm S} {σ : Nat → Tm S} {w w' : Nat → W S}
    (l : Link R Γ A' s t p σ w w') (ha : TmOk R Γ a A) (ta : Derivable R (tm Γ a A)) :
    Link R (A :: Γ) A' s t p (DependentPath.cons (a.subst σ) σ)
      (DependentPath.cons (wit R a (fun i => (σ i).subst (inst₂ s (.refl s))) w) w)
      (DependentPath.cons (wit R a (fun i => (σ i).subst (inst₂ t p)) w') w') := by
  rw [ha.tr l]
  refine l.cons (ta.subStable _ σ l.step.endVar.regular.1 l.sub) ?_
  rw [Exp.subst_subst]
  exact ha.fits l.env

theorem TyOk.inst (hB : TyOk R (A :: Γ) B) (ha : TmOk R Γ a A) (ta : Derivable R (tm Γ a A)) :
    TyOk R Γ (B.subst (inst a)) := by
  intro A' s t p u σ w w' z l hu hz
  rw [Derivable.inst_subst, lift_subst_inst] at hu
  have := hB (l.term ha ta) hu (by rwa [shape_subst] at hz)
  rw [cons_subst, cons_subst, Exp.subst_subst, Exp.subst_subst] at this
  rwa [fits_inst, fits_inst]

theorem Closing.term {σ : Nat → Tm S} {w : Nat → W S} (e : Closing R Γ σ w) (ha : TmOk R Γ a A)
    (ta : Derivable R (tm Γ a A)) :
    Closing R (A :: Γ) (DependentPath.cons (a.subst σ) σ) (DependentPath.cons (wit R a σ w) w) :=
  e.cons (ta.subStable _ σ .nil e.sub) (ha.fits e)

/-- The type of the path variable, at given terms. -/
theorem fits_pathVar {σ : Nat → Tm S} {w : Nat → W S} {y t : Tm S} {v x : W S} :
    Fits R (.id A.wk a.wk (.var 0)) (cons y σ) (cons v w) t x ↔
      x = .star ∧ fwd R (a.subst σ) y t (wit R a σ w) = v := by
  simp only [Fits, wk_subst_cons, wit_wk]; exact Iff.rfl

end Types

/-! ## Terms -/

section Terms

variable {Γ : Ctx S} {A B C : Ty S} {a b d p s t : Tm S} {σ : Nat → Tm S} {w : Nat → W S}

/-- Terms without data. -/
private theorem TmOk.star {T : Ty S} (h : ∀ σ w, wit R t σ w = .star)
    (h' : ∀ {σ w}, Closing R Γ σ w → Fits R T σ w (t.subst σ) .star) : TmOk R Γ t T where
  fits e := by rw [h]; exact h' e
  tr l := by rw [h, h]; rfl

theorem TmOk.var {i : Nat} (h : Lookup Γ i A) : TmOk R Γ (.var i) A :=
  ⟨fun e => e.fits _ _ h, fun l => l.tr _ _ h⟩

theorem TmOk.vertex (v : G.Vertex) : TmOk R Γ (.vertex v) .base where
  fits _ := ⟨_, rfl, .vertex v⟩
  tr l := (Good.tr_const l.step (T := .base) (.vertex v .nil) ⟨_, rfl, .vertex v⟩).symm

theorem TmOk.fst (h : TmOk R Γ s (.sig A B)) : TmOk R Γ (.fst s) A where
  fits e := by
    obtain ⟨x, y, hw, hx, _⟩ := h.fits e
    simp only [wit, hw]; exact hx
  tr l := by
    obtain ⟨x, y, hw, _⟩ := h.fits l.env
    simp only [wit, h.tr l, hw]; rfl

theorem TmOk.snd (h : TmOk R Γ s (.sig A B)) : TmOk R Γ (.snd s) (B.subst (inst (.fst s))) where
  fits e := by
    obtain ⟨x, y, hw, _, hy⟩ := h.fits e
    rw [fits_inst]
    simp only [wit, hw]; exact hy
  tr l := by
    obtain ⟨x, y, hw, _⟩ := h.fits l.env
    simp only [wit, h.tr l, hw]; rfl

/-- A path of the base with a base path. -/
theorem TmOk.edge {v v' : G.Vertex} (e : G.Edge v v') :
    TmOk R Γ (.edge e) (.id .base (.vertex v) (.vertex v')) :=
  .star (fun _ _ => rfl) fun _ => ⟨rfl, congrArg W.cls (IsCls.act_quote (r := .edge e)
    (Same.map_end (.vertex v .nil) (.vertex v' .nil) (.edge e .nil)))⟩

/-- Moving along `refl` changes nothing. -/
theorem Good.fwd_refl {x : W S} (ha : Derivable R (tm [] a A)) (hx : Good R (shape A) a x) :
    ClosedTerms.fwd R a a (.refl a) x = x :=
  hx.mv_refl fun π h => by
    have hv := (Step.refl ha).endVar.leaf π (by rwa [shape_ren, shape_ren])
    have := Connected.map_refl .nil ha.regular.2 (.base .nil) ha hv
    rwa [app_subst] at this

theorem Good.tr_refl {u : Tm S} {x : W S} (ha : Derivable R (tm [] a A))
    (hu : Derivable R (tm (pathCtx [] A a) u C))
    (hx : Good R (shape C) (u.subst (inst₂ a (.refl a))) x) :
    ClosedTerms.tr R u a a (.refl a) x = x :=
  hx.mv_refl fun π h => by
    have := Connected.map_refl .nil ha.regular.2 (.base .nil) ha (hu.leaf π h)
    rwa [app_subst] at this

theorem TmOk.refl (h : TmOk R Γ a A) (ha : Derivable R (tm Γ a A)) :
    TmOk R Γ (.refl a) (.id A a a) :=
  .star (fun _ _ => rfl) fun e => ⟨rfl, Good.fwd_refl (ha.subStable _ _ .nil e.sub)
    (by rw [shape_subst]; exact h.good e)⟩

/-- The motive at the start and at the end of the path have the same witnesses. -/
private theorem J_env (e : Closing R Γ σ w) (h : JData R Γ A C a d b p) (ha : TmOk R Γ a A)
    (hp : TmOk R Γ p (.id A a b)) :
    Link R (pathCtx Γ A a) (A.subst σ) (a.subst σ) (b.subst σ) (p.subst σ)
      (cons (.var 0) (cons (.var 1) fun i => (σ i).wk.wk)) (cons .star (cons (wit R a σ w) w))
      (cons .star (cons (wit R b σ w) w)) := by
  have h' := h.subst .nil e.sub
  have st := Step.of_path h'.path
  have hv := st.endVar
  have hv₀ := Derivable.pathVar .nil h'.start.regular.2 h'.start
  rw [wk₂_subst] at hv
  have l := (e.link st).cons hv (x := wit R a σ w) (by rw [wk₂_ends]; exact ha.fits e)
  have l := l.cons (T := .id A.wk a.wk (.var 0)) (u := .var 0) (x := .star) (by
      simp only [Exp.subst, wk_subst_cons, ← wk₂_subst]; exact hv₀) (by
      rw [cons_subst, wk₂_ends, fits_pathVar]
      exact ⟨rfl, Good.fwd_refl h'.start (by rw [shape_subst]; exact ha.good e)⟩)
  have k : tr R (.var 1) (a.subst σ) (b.subst σ) (p.subst σ) (wit R a σ w) = wit R b σ w :=
    (hp.fits e).2
  rwa [k] at l

private theorem lift₂_eq (σ : Nat → Tm S) :
    lift (lift σ) = cons (.var 0) (cons (.var 1) fun i => (σ i).wk.wk) := by
  funext i; rcases i with _ | _ | i <;> rfl

private theorem lift₂_inst₂ {k : Kind} (t : Exp S k) (x y : Tm S) :
    (t.subst (lift (lift σ))).subst (inst₂ x y) = t.subst (cons y (cons x σ)) := by
  rw [Exp.subst_subst, lift₂_eq, cons_subst, cons_subst, wk₂_ends]; rfl

theorem TmOk.J (h : JData R Γ A C a d b p) (ha : TmOk R Γ a A) (hp : TmOk R Γ p (.id A a b))
    (hC : TyOk R (pathCtx Γ A a) C) (hd : TmOk R Γ d (C.subst (inst₂ a (.refl a)))) :
    TmOk R Γ (.J C a d b p) (C.subst (inst₂ b p)) where
  fits {σ w} e := by
    have h' := h.subst .nil e.sub
    have l := J_env e h ha hp
    have l₀ := l.env
    rw [cons_subst, cons_subst, wk₂_ends] at l₀
    have k := (fits_inst₂ C).1 (hd.fits e)
    have st := Step.of_path h'.beta
    rw [lift₂_inst₂] at st
    have k' := l₀.fits_bwd hC st k
    have hu := h'.over
    rw [lift₂_eq] at hu
    have g := k'.good
    have := (hC l hu (x := bwd R (.J (C.subst (lift (lift σ))) (a.subst σ) (d.subst σ) (a.subst σ)
      (.refl (a.subst σ))) (d.subst σ) (.jBeta (C.subst (lift (lift σ))) (a.subst σ) (d.subst σ))
      (wit R d σ w)) (by rw [← lift₂_eq, jOver_inst₂]; exact g))
    rw [← lift₂_eq, jOver_inst₂, jOver_inst₂, lift₂_eq, cons_subst, cons_subst, cons_subst,
      cons_subst, wk₂_ends, wk₂_ends] at this
    rw [fits_inst₂, (hp.fits e).1]
    rw [← lift₂_eq] at this
    exact this.1 k'
  tr {A' s t q σ w w'} l := by
    have h' := h.subst l.step.endVar.regular.1 l.sub
    have g := hd.good l.env
    rw [shape_subst, ← Exp.subst_subst] at g
    have e : ∀ τ : Nat → Tm S, C.subst (lift (lift fun i => (σ i).subst τ)) =
        (C.subst (lift (lift σ))).subst (lift (lift τ)) := fun τ => by
      rw [Exp.subst_subst, Exp.lift_subst, Exp.lift_subst]
    have := witJ_natural l.step h' (by rwa [shape_subst])
    simp only [Exp.subst_subst d, Exp.subst_subst a, Exp.subst_subst b, Exp.subst_subst p] at this
    simp only [wit, hd.tr l, e]
    exact this

theorem TmOk.jBeta (h : JData R Γ A C a d a (.refl a))
    (hd : TmOk R Γ d (C.subst (inst₂ a (.refl a)))) :
    TmOk R Γ (.jBeta C a d) (.id (C.subst (inst₂ a (.refl a))) (.J C a d a (.refl a)) d) :=
  .star (fun _ _ => rfl) fun {σ w} e => ⟨rfl, by
    have h' := h.subst .nil e.sub
    have g := hd.good e
    have st := Step.of_path h'.beta
    have g' := Good.bwd st (w := wit R d σ w) (by rwa [shape_subst, shape_subst] at *)
    refine Eq.trans (congrArg (fwd R _ _ _) ?_) (Good.fwd_bwd st
      (by rwa [shape_subst, shape_subst] at *))
    exact Good.tr_refl h'.start h'.over (by
      rw [jOver_inst₂]; rwa [shape_subst] at g')⟩

theorem TmOk.pair (h : PairData R Γ A B a b) (ha : TmOk R Γ a A)
    (hb : TmOk R Γ b (B.subst (inst a))) (hA : TyOk R Γ A) (hB : TyOk R (A :: Γ) B) :
    TmOk R Γ (.pair B a b) (.sig A B) where
  fits {σ w} e := by
    have h' := h.subst .nil e.sub
    have sf := Step.of_path h'.fstBeta
    have hx := e.fits_bwd hA sf (ha.fits e)
    refine ⟨_, _, rfl, hx, ?_⟩
    have e₁ := e.term ha h.fst
    have s₁ := Step.of_path h'.sndBeta
    rw [lift_subst_inst] at s₁
    have k₁ := e₁.fits_bwd hB s₁ ((fits_inst B).1 (hb.fits e))
    have hv := sf.endVar
    rw [wk₂_subst] at hv
    have l := (e.link sf).cons hv (by rw [wk₂_ends]; exact hx)
    have ef : ClosedTerms.tr R (.var 1)
        (.fst (.pair (B.subst (lift σ)) (a.subst σ) (b.subst σ))) (a.subst σ)
        (.fstBeta (B.subst (lift σ)) (a.subst σ) (b.subst σ)) (bwd R _ (a.subst σ)
          (.fstBeta (B.subst (lift σ)) (a.subst σ) (b.subst σ)) (wit R a σ w)) = wit R a σ w :=
      Good.fwd_bwd sf (by rw [shape_subst]; exact ha.good e)
    rw [ef] at l
    have hu := h'.jData.over
    have eB : (B.subst (lift σ)).wk = B.subst (cons (.var 1) fun i => (σ i).wk.wk) := by
      rw [Exp.wk, Exp.ren_subst]
      exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)
    have g₂ := h'.good_snd₂ (y := bwd R _ _ _ (wit R b σ w)) (by rw [shape_subst]; exact k₁.good)
    have := hB l (u := jOver (B.subst (lift σ)).wk _ _) (by rw [← eB]; exact hu)
      (by rw [jOver_inst₂]; rwa [shape_subst] at g₂)
    rw [Good.tr_trI sf hu (by rw [jOver_inst₂, shape_ren, shape_subst]; exact k₁.good),
      jOver_inst₂, jOver_inst₂, cons_subst, cons_subst, wk₂_ends, wk₂_ends] at this
    have k₂ := this.2 k₁
    have s₃ := Step.of_path h'.jData.beta
    rw [Exp.wk_inst₂, lift_subst_inst] at s₃
    exact (e.cons sf.start hx).fits_fwd hB s₃ k₂
  tr {A' s t q σ w w'} l := by
    have h' := h.subst l.step.endVar.regular.1 l.sub
    have ga := ha.good l.env
    have gb := hb.good l.env
    rw [← Exp.subst_subst] at ga gb
    have e : ∀ τ : Nat → Tm S, B.subst (lift fun i => (σ i).subst τ) =
        (B.subst (lift σ)).subst (lift τ) := fun τ => by
      rw [Exp.subst_subst, Exp.lift_subst]
    have := witPair_natural l.step h' (by rwa [shape_subst])
      (by rw [shape_subst]; rwa [shape_subst] at gb)
    simp only [Exp.subst_subst a, Exp.subst_subst b] at this
    simp only [wit, ha.tr l, hb.tr l, e]
    exact this

theorem TmOk.fstBeta (h : PairData R Γ A B a b) (ha : TmOk R Γ a A) :
    TmOk R Γ (.fstBeta B a b) (.id A (.fst (.pair B a b)) a) :=
  .star (fun _ _ => rfl) fun e => ⟨rfl, Good.fwd_bwd (Step.of_path (h.subst .nil e.sub).fstBeta)
    (by rw [shape_subst]; exact ha.good e)⟩

theorem TmOk.sndBeta (h : PairData R Γ A B a b) (hb : TmOk R Γ b (B.subst (inst a))) :
    TmOk R Γ (.sndBeta B a b) (.id (B.subst (inst a))
      (Tm.transport B (.fst (.pair B a b)) a (.fstBeta B a b) (.snd (.pair B a b))) b) :=
  .star (fun _ _ => rfl) fun {σ w} e => ⟨rfl, by
    have h' := h.subst .nil e.sub
    have g := hb.good e
    rw [shape_subst, ← shape_subst B (lift σ)] at g
    have g₁ := h'.good_snd₁ g
    have g₂ := h'.good_snd₂ g₁
    have e₃ := Good.bwd_fwd (Step.of_path h'.jData.beta) (by rwa [Exp.wk_inst₂, shape_subst])
    have e₂ := Good.tr_trI (Step.of_path h'.fstBeta) h'.jData.over
      (by rw [jOver_inst₂, shape_ren]; exact g₁)
    have e₁ := Good.fwd_bwd (Step.of_path h'.sndBeta) (w := wit R b σ w) (by rwa [shape_subst])
    have := (congrArg _ ((congrArg _ e₃).trans e₂)).trans e₁
    simp only [Tm.transport, wit, Exp.subst, witPair, W.snd, wk_subst_lift]
    exact this⟩

theorem TmOk.pairEta (hS : S.Triangle) (hs : TmOk R Γ s (.sig A B))
    (ts : Derivable R (tm Γ s (.sig A B))) :
    TmOk R Γ (.pairEta A B s) (.id (.sig A B) (.pair B (.fst s) (.snd s)) s) :=
  .star (fun _ _ => rfl) fun {σ w} e => ⟨rfl, by
    have ts' := ts.subStable _ _ .nil e.sub
    obtain ⟨x, y, hw, hx, hy⟩ := hs.good e
    simp only [wit, hw]
    exact congr2 W.pair (eta_fst hS ts' (by rwa [shape_subst])) (eta_snd hS ts'
      (by rwa [shape_subst]))⟩

/-! ## All derivable judgements -/

/-- What the gluing says about each judgement. -/
def Glued (R : Relations G) : Judgement S → Prop
  | ctx Γ => ∀ i A, Lookup Γ i A → TyOk R Γ A
  | ty Γ A => TyOk R Γ A
  | tm Γ a A => TyOk R Γ A ∧ TmOk R Γ a A

private theorem TyOk.inst₂ (hC : TyOk R (pathCtx Γ A a) C) (hb : TmOk R Γ b A)
    (hp : TmOk R Γ p (.id A a b)) (tp : Derivable R (tm Γ p (.id A a b))) :
    TyOk R Γ (C.subst (inst₂ b p)) := by
  intro A' s t q u σ w w' z l hu hz
  have tp' := tp.subStable _ σ l.step.endVar.regular.1 l.sub
  have l' := (l.term hb tp.regular.2.id_inv.2.2).cons (T := .id A.wk a.wk (.var 0))
    (u := p.subst σ) (x := .star) (by simpa [Exp.subst, wk_subst_cons] using tp') (by
      have := hp.fits l.env
      rw [(hp.fits l.env).1] at this
      rw [cons_subst, fits_pathVar, Exp.subst_subst, Exp.subst_subst]
      exact this)
  have e : ∀ {k : Kind} (t : Exp S k) (σ : Nat → Tm S),
      (t.subst (DependentPath.inst₂ b p)).subst σ =
        t.subst (DependentPath.cons (p.subst σ) (DependentPath.cons (b.subst σ) σ)) := fun t σ => by
    rw [Exp.subst_subst, cons_subst, cons_subst]; rfl
  rw [e] at hu
  have := hC l' hu (by rwa [shape_subst] at hz)
  simp only [cons_subst, Exp.subst_subst] at this
  rw [fits_inst₂, fits_inst₂, hp.tr l, (hp.fits l.env).1]
  exact this

private theorem TmOk.quote {v v' : G.Vertex} (r : BasePath G v v') :
    TmOk R Γ (quote S r) (.id .base (.vertex v) (.vertex v')) :=
  .star (fun _ _ => wit_quote r _ _) fun _ => ⟨rfl, congrArg W.cls (IsCls.act_quote (r := r) (by
    rw [quote_subst]
    exact Same.map_end (.vertex v .nil) (.vertex v' .nil) (Derivable.quote .nil r)))⟩

private theorem TmOk.point {F : S.Sym} {v : G.Vertex} (x : S.Pt F v) :
    TmOk R Γ (.point x) (.fam F (.vertex v)) :=
  .star (fun _ _ => rfl) fun _ => ⟨rfl, .point x⟩

private theorem TmOk.carried {F : S.Sym} {v w : G.Vertex} (e : G.Edge v w) (x : S.Pt F v) :
    TmOk R Γ (Tm.transport (famTy F) (.vertex v) (.vertex w) (.edge e) (.point x))
      (.fam F (.vertex w)) :=
  .star (fun _ _ => rfl) fun _ => ⟨rfl, by
    have h : IsPath (S := S) R (.vertex v) (.vertex w) (.edge e) := .edge e .nil
    have hx := h.transport (.point x .nil)
    rw [Derivable.transport_subst]
    exact ⟨v, x, _, h, .rfl hx.regular.2 hx⟩⟩

/-- The two sides of `sndBeta`. -/
private theorem TmOk.transport_snd (h : PairData R Γ A B a b) (ha : TmOk R Γ a A)
    (hb : TmOk R Γ b (B.subst (inst a))) (hA : TyOk R Γ A) (hB : TyOk R (A :: Γ) B) :
    TmOk R Γ (Tm.transport B (.fst (.pair B a b)) a (.fstBeta B a b) (.snd (.pair B a b)))
      (B.subst (inst a)) := by
  have hs := TmOk.pair h ha hb hA hB
  have := TmOk.J h.jData hs.fst (.fstBeta h ha) hB.wk (by rw [Exp.wk_inst₂]; exact hs.snd)
  rwa [Exp.wk_inst₂] at this

/-- **Every derivable judgement is glued.** -/
theorem _root_.ComputationalPaths.DependentPath.Derivable.glued
    (hS : S.PairsOnly) {j : Judgement S} (h : Derivable R j) :
    Glued R j := by
  induction h with
  | nil => exact fun _ _ l => nomatch l
  | cons _ _ ih ih' =>
      intro i B l
      cases l with
      | zero => exact TyOk.wk ih'
      | succ l => exact TyOk.wk (ih _ _ l)
  | base => exact TyOk.base
  | fam => exact TyOk.fam
  | sig _ _ iA iB => exact TyOk.sig iA iB
  | id _ _ tb _ ia ib => exact TyOk.id ia.2 ib.2 tb
  | var _ l ih => exact ⟨ih _ _ l, .var l⟩
  | vertex v => exact ⟨TyOk.base, .vertex v⟩
  | point x => exact ⟨TyOk.fam, .point x⟩
  | edge e hΓ => exact ⟨TyOk.id (.vertex _) (.vertex _) (.vertex _ hΓ), .edge e⟩
  | @rel Γ v w p q hΓ _ _ =>
      refine ⟨TyOk.id (.quote p) (.quote q) (.quote hΓ q),
        .star (fun _ _ => rfl) fun _ => ⟨rfl, ?_⟩⟩
      rw [wit_quote, wit_quote]; rfl
  | @over Γ F v w e x y hΓ _ _ =>
      exact ⟨TyOk.id (A := .fam F (.vertex w)) (.carried e x) (.point y) (.point _ hΓ),
        .star (fun _ _ => rfl) fun _ => ⟨rfl, rfl⟩⟩
  | pair _ tB ta tb iA iB ia ib =>
      exact ⟨TyOk.sig iA iB, .pair ⟨tB, ta, tb⟩ ia.2 ib.2 iA iB⟩
  | fst _ _ _ iA _ is => exact ⟨iA, is.2.fst⟩
  | snd tA tB ts _ iB is => exact ⟨TyOk.inst iB is.2.fst (.fst tA tB ts), is.2.snd⟩
  | refl _ ta _ ia => exact ⟨TyOk.id ia.2 ia.2 ta, .refl ia.2 ta⟩
  | J _ ta tb tp tC td _ ia ib ip iC id =>
      exact ⟨TyOk.inst₂ iC ib.2 ip.2 tp, .J ⟨ta, tp, tC, td⟩ ia.2 ip.2 iC id.2⟩
  | fstBeta _ tB ta tb iA iB ia ib =>
      exact ⟨TyOk.id (TmOk.pair ⟨tB, ta, tb⟩ ia.2 ib.2 iA iB).fst ia.2 ta,
        .fstBeta ⟨tB, ta, tb⟩ ia.2⟩
  | sndBeta _ tB ta tb iA iB ia ib =>
      exact ⟨TyOk.id (.transport_snd ⟨tB, ta, tb⟩ ia.2 ib.2 iA iB) ib.2 tb,
        .sndBeta ⟨tB, ta, tb⟩ ib.2⟩
  | pairEta tA tB ts iA iB is =>
      exact ⟨TyOk.id (.pair ⟨tB, .fst tA tB ts, .snd tA tB ts⟩ is.2.fst is.2.snd iA iB) is.2 ts,
        .pairEta hS.triangle is.2 ts⟩
  | jBeta tA ta tC td _ ia iC id =>
      have h := JData.mk ta (.refl tA ta) tC td
      exact ⟨TyOk.id (.J h ia.2 (.refl ia.2 ta) iC id.2) id.2 td, .jBeta h id.2⟩
  | triangle _ _ _ _ _ _ _ _ tE _ _ _ _ _ iE iE' =>
      refine ⟨TyOk.id iE.2 iE'.2 tE, .star (fun _ _ => rfl) fun e => ⟨rfl, ?_⟩⟩
      rw [(iE.2.fits e).1, (iE'.2.fits e).1]; rfl
  | pi hF => exact absurd hF hS.noFunctions
  | lam hF => exact absurd hF hS.noFunctions
  | app hF => exact absurd hF hS.noFunctions
  | lamBeta hF => exact absurd hF hS.noFunctions
  | fnExt hF => exact absurd hF hS.noFunctions
  | fnExtBeta hF => exact absurd hF hS.noFunctions
  | fnExtRefl hF => exact absurd hF hS.noFunctions
  | fnExtEta hF => exact absurd hF hS.noFunctions
  | fnExtTriangle hF => exact absurd hF hS.noFunctions
  | fnExtReflTriangle hF => exact absurd hF hS.noFunctions
  | univ hU => exact absurd hU hS.noUniverse
  | el hU => exact absurd hU hS.noUniverse
  | code hU => exact absurd hU hS.noUniverse
  | pack hU => exact absurd hU hS.noUniverse
  | unpack hU => exact absurd hU hS.noUniverse
  | unpackPack hU => exact absurd hU hS.noUniverse
  | packUnpack hU => exact absurd hU hS.noUniverse
  | codeTriangle hU => exact absurd hU hS.noUniverse
  | ua hU => exact absurd hU hS.noUniverse
  | uaBeta hU => exact absurd hU hS.noUniverse
  | isSet hT => exact absurd hT hS.noSets
  | nat hN => exact absurd hN hS.noNumbers
  | zero hN => exact absurd hN hS.noNumbers
  | succ hN => exact absurd hN hS.noNumbers
  | natRec hN => exact absurd hN hS.noNumbers
  | zeroBeta hN => exact absurd hN hS.noNumbers
  | succBeta hN => exact absurd hN hS.noNumbers
  | split hP => exact absurd hP hS.noSplit
  | splitBeta hP => exact absurd hP hS.noSplit

end Terms

end ComputationalPaths.DependentPath.ClosedTerms
