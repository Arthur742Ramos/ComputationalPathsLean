/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Gluing
import ComputationalPaths.Path.TypeTheory.DependentPath.TriangleAll

/-!
# Witnesses along the computation steps

The facts about closed terms that the induction of `GluingSound.lean` needs.

* `fwd_natural`, `witJ_natural`, `witPair_natural`: the witnesses of path induction and
  of pairs move along a path as they should.
* `JData`, `PairData`: the premises of path induction and of pairing, with the types
  of the steps that belong to them.
* `eta_fst`, `eta_snd`: the step `pairEta A B s` moves the witnesses of the pair of the
  projections of `s` to those of `s`.  Only these two use the triangle rule.
-/

namespace ComputationalPaths.DependentPath.ClosedTerms

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-! ## Naturality of the four ways to move -/

section Natural

private theorem tr_subst (u x y q : Tm S) (σ : Nat → Tm S) :
    tr R (u.subst (lift (lift σ))) (x.subst σ) (y.subst σ) (q.subst σ) =
      mv R ((u.subst (inst₂ x (.refl x))).subst σ) ((u.subst (inst₂ y q)).subst σ)
        (fun π => (ap u x y q π).subst σ) := by
  rw [funext (ap_subst u x y q σ), Tm.subst_inst₂, Tm.subst_inst₂]; rfl

private theorem trI_subst (u x y q : Tm S) (σ : Nat → Tm S) :
    trI R (u.subst (lift (lift σ))) (x.subst σ) (y.subst σ) (q.subst σ) =
      mv R ((u.subst (inst₂ y q)).subst σ) ((u.subst (inst₂ x (.refl x))).subst σ)
        (fun π => (inv (u.subst (inst₂ x (.refl x))) (u.subst (inst₂ y q)) (ap u x y q) π).subst
          σ) := by
  rw [funext (inv_subst _ _ _ σ), funext (ap_subst u x y q σ), Tm.subst_inst₂,
    Tm.subst_inst₂]; rfl

variable {A T C : Ty S} {a b p u x y q : Tm S} {v : W S} (s : Step R A a b p)
  (hq : Derivable R (tm (pathCtx [] A a) q (.id T x y)))
include s hq

private theorem tr_natural (hu : Derivable R (tm (pathCtx (pathCtx [] A a) T x) u C))
    (h : Good R (shape C) ((u.subst (inst₂ x (.refl x))).subst (inst₂ a (.refl a))) v) :
    tr R (u.subst (lift (lift (inst₂ b p)))) (x.subst (inst₂ b p)) (y.subst (inst₂ b p))
        (q.subst (inst₂ b p)) (tr R (u.subst (inst₂ x (.refl x))) a b p v) =
      tr R (u.subst (inst₂ y q)) a b p (tr R (u.subst (lift (lift (inst₂ a (.refl a)))))
        (x.subst (inst₂ a (.refl a))) (y.subst (inst₂ a (.refl a))) (q.subst (inst₂ a (.refl a)))
        v) := by
  obtain ⟨_, hx, hy⟩ := hq.regular.2.id_inv
  rw [tr_subst, tr_subst]
  exact h.mv_square s (IsFam.ap hx hy hq hu)

private theorem trI_natural (hu : Derivable R (tm (pathCtx (pathCtx [] A a) T x) u C))
    (h : Good R (shape C) ((u.subst (inst₂ y q)).subst (inst₂ a (.refl a))) v) :
    trI R (u.subst (lift (lift (inst₂ b p)))) (x.subst (inst₂ b p)) (y.subst (inst₂ b p))
        (q.subst (inst₂ b p)) (tr R (u.subst (inst₂ y q)) a b p v) =
      tr R (u.subst (inst₂ x (.refl x))) a b p (trI R (u.subst (lift (lift (inst₂ a (.refl a)))))
        (x.subst (inst₂ a (.refl a))) (y.subst (inst₂ a (.refl a))) (q.subst (inst₂ a (.refl a)))
        v) := by
  obtain ⟨_, hx, hy⟩ := hq.regular.2.id_inv
  rw [trI_subst, trI_subst]
  exact h.mv_square s (IsFam.ap hx hy hq hu).inv

/-- Moving along a path `q` that depends on an end and a path to it is natural. -/
theorem fwd_natural (h : Good R (shape T) (x.subst (inst₂ a (.refl a))) v) :
    fwd R (x.subst (inst₂ b p)) (y.subst (inst₂ b p)) (q.subst (inst₂ b p)) (tr R x a b p v) =
      tr R y a b p (fwd R (x.subst (inst₂ a (.refl a))) (y.subst (inst₂ a (.refl a)))
        (q.subst (inst₂ a (.refl a))) v) := by
  obtain ⟨hT, hx, _⟩ := hq.regular.2.id_inv
  exact tr_natural s hq (.endVar hq.regular.1 hT hx) (by rw [shape_ren, shape_ren]; exact h)

private theorem bwd_natural (h : Good R (shape T) (y.subst (inst₂ a (.refl a))) v) :
    bwd R (x.subst (inst₂ b p)) (y.subst (inst₂ b p)) (q.subst (inst₂ b p)) (tr R y a b p v) =
      tr R x a b p (bwd R (x.subst (inst₂ a (.refl a))) (y.subst (inst₂ a (.refl a)))
        (q.subst (inst₂ a (.refl a))) v) := by
  obtain ⟨hT, hx, _⟩ := hq.regular.2.id_inv
  exact trI_natural s hq (.endVar hq.regular.1 hT hx) (by rw [shape_ren, shape_ren]; exact h)

end Natural

/-! ## Path induction and pairs -/

/-- Substitution in the context of a motive. -/
theorem _root_.ComputationalPaths.DependentPath.SubOk.pathCtx
    {Γ Δ : Ctx S} {A : Ty S} {a : Tm S} {σ : Nat → Tm S}
    (ha : Derivable R (tm Γ a A)) (hΔ : Derivable R (ctx Δ)) (h : SubOk R Γ Δ σ) :
    SubOk R (DependentPath.pathCtx Γ A a) (DependentPath.pathCtx Δ (A.subst σ) (a.subst σ))
      (DependentPath.lift (DependentPath.lift σ)) := by
  have hA' := ha.regular.2.subStable Δ σ hΔ h
  have := (h.lift (hΔ.cons hA')).lift (A := .id A.wk a.wk (.var 0))
  simp only [Exp.subst, wk_subst_lift, lift_zero] at this
  exact this (.pathCtx hΔ hA' (ha.subStable Δ σ hΔ h))

/-- The premises of path induction. -/
structure JData (R : Relations G) (Γ : Ctx S) (A C : Ty S) (a d b p : Tm S) : Prop where
  /-- The start is typed. -/
  start : Derivable R (tm Γ a A)
  /-- The path is typed. -/
  path : Derivable R (tm Γ p (.id A a b))
  /-- The motive is a type. -/
  motive : Derivable R (ty (pathCtx Γ A a) C)
  /-- The case of `refl a` is typed. -/
  case : Derivable R (tm Γ d (C.subst (inst₂ a (.refl a))))

namespace JData

variable {Γ Δ : Ctx S} {A C : Ty S} {a d b p : Tm S} (h : JData R Γ A C a d b p)
include h

theorem subst {σ : Nat → Tm S} (hΔ : Derivable R (ctx Δ)) (hσ : SubOk R Γ Δ σ) :
    JData R Δ (A.subst σ) (C.subst (lift (lift σ))) (a.subst σ) (d.subst σ) (b.subst σ)
      (p.subst σ) where
  start := h.start.subStable Δ σ hΔ hσ
  path := h.path.subStable Δ σ hΔ hσ
  motive := h.motive.subStable _ _ (.pathCtx hΔ (h.start.regular.2.subStable Δ σ hΔ hσ)
    (h.start.subStable Δ σ hΔ hσ)) (hσ.pathCtx h.start hΔ)
  case := by
    have := h.case.subStable Δ σ hΔ hσ
    rwa [Tm.subst_inst₂] at this

theorem beta : Derivable R (tm Γ (.jBeta C a d)
    (.id (C.subst (inst₂ a (.refl a))) (.J C a d a (.refl a)) d)) :=
  .jBeta h.start.regular.2 h.start h.motive h.case

theorem over : Derivable R (tm (pathCtx Γ A a) (jOver C a d) C) :=
  .jOver h.start h.motive h.case

theorem result : Derivable R (tm Γ (.J C a d b p) (C.subst (inst₂ b p))) :=
  .J h.start.regular.2 h.start h.path.regular.2.id_inv.2.2 h.path h.motive h.case

end JData

/-- The premises of pairing. -/
structure PairData (R : Relations G) (Γ : Ctx S) (A B : Ty S) (a b : Tm S) : Prop where
  /-- The family of second components is a type. -/
  fam : Derivable R (ty (A :: Γ) B)
  /-- The first component is typed. -/
  fst : Derivable R (tm Γ a A)
  /-- The second component is typed. -/
  snd : Derivable R (tm Γ b (B.subst (inst a)))

namespace PairData

variable {Γ Δ : Ctx S} {A B : Ty S} {a b : Tm S} (h : PairData R Γ A B a b)
include h

theorem subst {σ : Nat → Tm S} (hΔ : Derivable R (ctx Δ)) (hσ : SubOk R Γ Δ σ) :
    PairData R Δ (A.subst σ) (B.subst (lift σ)) (a.subst σ) (b.subst σ) where
  fam :=
    let hc := hΔ.cons (h.fst.regular.2.subStable Δ σ hΔ hσ)
    h.fam.subStable _ _ hc (hσ.lift hc)
  fst := h.fst.subStable Δ σ hΔ hσ
  snd := by
    have := h.snd.subStable Δ σ hΔ hσ
    rwa [Derivable.inst_subst] at this

theorem pair : Derivable R (tm Γ (.pair B a b) (.sig A B)) :=
  .pair h.fst.regular.2 h.fam h.fst h.snd

theorem fstBeta : Derivable R (tm Γ (.fstBeta B a b) (.id A (.fst (.pair B a b)) a)) :=
  .fstBeta h.fst.regular.2 h.fam h.fst h.snd

/-- The transport in the type of `sndBeta`. -/
theorem jData : JData R Γ A B.wk (.fst (.pair B a b)) (.snd (.pair B a b)) a (.fstBeta B a b) where
  start := .fst h.fst.regular.2 h.fam h.pair
  path := h.fstBeta
  motive :=
    have hA := h.fst.regular.2
    h.fam.wk_ty (.pathCtx h.fst.regular.1 hA (.fst hA h.fam h.pair))
  case := by rw [Exp.wk_inst₂]; exact .snd h.fst.regular.2 h.fam h.pair

theorem sndBeta : Derivable R (tm Γ (.sndBeta B a b) (.id (B.subst (inst a))
    (.J B.wk (.fst (.pair B a b)) (.snd (.pair B a b)) a (.fstBeta B a b)) b)) :=
  .sndBeta h.fst.regular.2 h.fam h.fst h.snd

end PairData

section Closed

variable {A B C : Ty S} {a b d p : Tm S} {x y : W S}

theorem JData.good (h : JData R [] A C a d b p) (hx : Good R (shape C) d x) :
    Good R (shape C) (.J C a d b p) (witJ R C a d b p x) := by
  have g : Good R (shape C) (.J C a d a (.refl a)) (bwd R (.J C a d a (.refl a)) d
      (.jBeta C a d) x) := by
    have := Good.bwd (Step.of_path h.beta) (by rwa [shape_subst])
    rwa [shape_subst] at this
  have := Good.tr (Step.of_path h.path) h.over (by rw [jOver_inst₂]; exact g)
  rwa [jOver_inst₂] at this

theorem PairData.good_snd₁ (h : PairData R [] A B a b) (hy : Good R (shape B) b y) :
    Good R (shape B) (.J B.wk (.fst (.pair B a b)) (.snd (.pair B a b)) a (.fstBeta B a b))
      (bwd R (.J B.wk (.fst (.pair B a b)) (.snd (.pair B a b)) a (.fstBeta B a b)) b
        (.sndBeta B a b) y) := by
  have := Good.bwd (Step.of_path h.sndBeta) (by rwa [shape_subst])
  rwa [shape_subst] at this

theorem PairData.good_snd₂ (h : PairData R [] A B a b)
    (hy : Good R (shape B)
      (.J B.wk (.fst (.pair B a b)) (.snd (.pair B a b)) a (.fstBeta B a b)) y) :
    Good R (shape B) (.J B.wk (.fst (.pair B a b)) (.snd (.pair B a b)) (.fst (.pair B a b))
      (.refl (.fst (.pair B a b))))
      (trI R (jOver B.wk (.fst (.pair B a b)) (.snd (.pair B a b))) (.fst (.pair B a b)) a
        (.fstBeta B a b) y) := by
  rw [← jOver_inst₂] at hy ⊢
  have := Good.trI (Step.of_path h.fstBeta) h.jData.over (by rwa [shape_ren])
  rwa [shape_ren] at this

end Closed

section Natural

variable {A T B C : Ty S} {a b p x y d q : Tm S} {v w : W S} (s : Step R A a b p)
include s

/-- Witnesses of path induction are natural. -/
theorem witJ_natural (h : JData R (pathCtx [] A a) T C x d y q)
    (hv : Good R (shape C) (d.subst (inst₂ a (.refl a))) v) :
    witJ R (C.subst (lift (lift (inst₂ b p)))) (x.subst (inst₂ b p)) (d.subst (inst₂ b p))
        (y.subst (inst₂ b p)) (q.subst (inst₂ b p)) (tr R d a b p v) =
      tr R (.J C x d y q) a b p (witJ R (C.subst (lift (lift (inst₂ a (.refl a)))))
        (x.subst (inst₂ a (.refl a))) (d.subst (inst₂ a (.refl a))) (y.subst (inst₂ a (.refl a)))
        (q.subst (inst₂ a (.refl a))) v) := by
  have at₀ := s.sub_start
  have h₀ := h.subst .nil at₀
  have e₁ := bwd_natural s h.beta (v := v) (by rwa [shape_subst])
  have g : Good R (shape C) (((jOver C x d).subst (inst₂ x (.refl x))).subst (inst₂ a (.refl a)))
      (bwd R ((Exp.J C x d x (.refl x)).subst (inst₂ a (.refl a))) (d.subst (inst₂ a (.refl a)))
        ((Exp.jBeta C x d).subst (inst₂ a (.refl a))) v) := by
    have := Good.bwd (Step.of_path h₀.beta) (w := v) (by rwa [shape_subst, shape_subst])
    rw [shape_subst, shape_subst] at this
    rw [jOver_inst₂]; exact this
  have e₂ := tr_natural s h.path h.over g
  rw [jOver_subst, jOver_subst, jOver_inst₂, jOver_inst₂] at e₂
  exact (congrArg _ e₁).trans e₂

/-- Witnesses of pairs are natural. -/
theorem witPair_natural (h : PairData R (pathCtx [] A a) T B x y)
    (hv : Good R (shape T) (x.subst (inst₂ a (.refl a))) v)
    (hw : Good R (shape B) (y.subst (inst₂ a (.refl a))) w) :
    witPair R (B.subst (lift (inst₂ b p))) (x.subst (inst₂ b p)) (y.subst (inst₂ b p))
        (tr R x a b p v) (tr R y a b p w) =
      tr R (.pair B x y) a b p (witPair R (B.subst (lift (inst₂ a (.refl a))))
        (x.subst (inst₂ a (.refl a))) (y.subst (inst₂ a (.refl a))) v w) := by
  have h₀ := h.subst .nil s.sub_start
  refine congr2 W.pair (bwd_natural s h.fstBeta hv) ?_
  have hw' : Good R (shape (B.subst (lift (inst₂ a (.refl a))))) (y.subst (inst₂ a (.refl a))) w :=
    by rwa [shape_subst]
  have g₁ := h₀.good_snd₁ hw'
  have g₂ := h₀.good_snd₂ g₁
  have e₁ := bwd_natural s h.sndBeta (v := w) (by rwa [shape_subst])
  have e₂ := trI_natural s h.fstBeta h.jData.over (v := bwd R _ _ _ w) (by
    rw [jOver_inst₂, shape_ren]
    simp only [Exp.subst, wk_subst_lift]
    rwa [shape_subst] at g₁)
  have e₃ := fwd_natural s h.jData.beta (v := trI R _ _ _ _ _) (by
    rw [Exp.wk_inst₂, shape_subst]
    simp only [Exp.subst, wk_subst_lift]
    rwa [shape_subst] at g₂)
  rw [jOver_subst, jOver_subst, jOver_inst₂, jOver_inst₂] at e₂
  simp only [Exp.subst, wk_subst_lift] at e₁ e₂ e₃
  exact (congrArg _ ((congrArg _ e₁).trans e₂)).trans e₃

end Natural

/-! ## The eta step

This is the only place that uses the triangle rule. -/

section Eta

variable {A B : Ty S} {s : Tm S}

private theorem app_wk (π : List Bool) (a : Tm S) : (app π a).wk = app π a.wk := app_ren _ _ _

private theorem tr_jOver (C : Ty S) (a d b p : Tm S) : tr R (jOver C a d) a b p =
    mv R (.J C a d a (.refl a)) (.J C a d b p) (ap (jOver C a d) a b p) := by
  rw [tr, jOver_inst₂, jOver_inst₂]

private theorem onFst_var (B : Ty S) (π : List Bool) (f z : Tm S) :
    Tm.onFst B (app π (.var 0)) f z = app π (jOver B.wk f z) := by
  rw [Tm.onFst, app_subst, jOver, Exp.wkOver, Derivable.wk_ren, Derivable.wk_ren]; rfl

variable (hS : S.Triangle) (hs : Derivable R (tm [] s (.sig A B)))
include hS hs

omit hS in
private theorem etaData : PairData R [] A B (.fst s) (.snd s) :=
  let ⟨hA, hB⟩ := hs.regular.2.sig_inv
  ⟨hB, .fst hA hB hs, .snd hA hB hs⟩

private theorem same_triangle {h : Tm S} (hh : Derivable R (tm [B, A] h .base)) :
    Same R (Tm.at₂ h (.fst (Tm.eta B s)) (.snd (Tm.eta B s))) (Tm.at₂ h (.fst s) (.snd s))
      (Tm.obsEta A .base B h s) (Tm.obsBeta .base B h s) :=
  let ⟨hA, hB⟩ := hs.regular.2.sig_inv
  Connected.triangle .nil hA hB hh (.base .nil) hS hs

/-- The eta step undoes `fstBeta` on witnesses of the first component. -/
theorem eta_fst {x : W S} (hx : Good R (shape A) (.fst s) x) :
    mv R (.fst (Tm.eta B s)) (.fst s)
      (fun π => ap (.var 1) (Tm.eta B s) s (.pairEta A B s) (false :: π))
      (bwd R (.fst (Tm.eta B s)) (.fst s) (.fstBeta B (.fst s) (.snd s)) x) = x := by
  obtain ⟨hA, hB⟩ := hs.regular.2.sig_inv
  have d := etaData hs
  have st := Step.of_path d.fstBeta
  refine ((hx.bwd st).mv_congr fun π hπ => ?_).trans (hx.fwd_bwd st)
  have hc := Derivable.nil.cons hA |>.cons hB
  have hh := (Derivable.var hc (.succ .zero)).leaf π (by rwa [shape_ren, shape_ren])
  have t := same_triangle hS hs hh
  have ez : ∀ a : Tm S, Tm.onSnd (app π (.var 1)) a = (app π a).wk.wk := fun a => by
    rw [Tm.onSnd, app_subst, app_wk, app_wk]; rfl
  have es : ∀ a z : Tm S, Tm.at₂ (app π (.var 1)) a z = app π a := fun a z => app_subst _ _ _
  have ep : Tm.onPair (S := S) (app π (.var 1)) = app π (.fst (.var 1)) := app_subst _ _ _
  have ef : Tm.onFst B (app π (.var 1)) (.fst (Tm.eta B s)) (.snd (Tm.eta B s)) =
      app π (.var 1) := app_subst _ _ _
  simp only [Tm.obsEta, Tm.obsBeta, Tm.map₂, ez, es, ep, ef] at t
  refine t.trans ?_
  have hf := d.jData.start.leaf π hπ
  have ha := d.fst.leaf π hπ
  have j := d.jData
  have c₁ := Same.map_const j.beta.regular.2.id_inv.1 j.beta.regular.2.id_inv.2.1
    j.beta.regular.2.id_inv.2.2 j.beta hf
  have c₂ := Same.map_const d.sndBeta.regular.2.id_inv.1 d.sndBeta.regular.2.id_inv.2.1
    d.sndBeta.regular.2.id_inv.2.2 d.sndBeta ha
  have m : IsPath R _ _ _ := st.fam_end π hπ
  have c₁' := c₁.sy.trans (.symm_refl .nil (.base .nil) hf)
  exact (Same.tr c₁' (Same.tr_right m c₂)).trans
    ((Same.refl_tr (m.tr (.refl ha))).trans (Same.tr_refl m))

/-- The eta step undoes `witSnd`, the way back along the two beta steps, on witnesses
of the second component. -/
theorem eta_snd {y : W S} (hy : Good R (shape B) (.snd s) y) :
    mv R (.snd (Tm.eta B s)) (.snd s)
      (fun π => ap (.var 1) (Tm.eta B s) s (.pairEta A B s) (true :: π)) (witSnd R B (.fst s) (.snd s) y) = y := by
  obtain ⟨hA, hB⟩ := hs.regular.2.sig_inv
  have d := etaData hs
  have j := d.jData
  have g₁ := d.good_snd₁ hy
  have g₂ := d.good_snd₂ g₁
  have s₁ := Step.of_path d.sndBeta
  have s₂ := Step.of_path d.fstBeta
  have s₃ := Step.of_path j.beta
  have e₃ := Good.bwd_fwd s₃ (by rwa [Exp.wk_inst₂, shape_subst])
  have e₂ := Good.tr_trI s₂ j.over (by rw [jOver_inst₂, shape_ren]; exact g₁)
  have e₁ := Good.fwd_bwd s₁ (w := y) (by rwa [shape_subst])
  have f₁ := s₁.fam_end
  have f₂ := s₂.fam j.over
  have f₃ := s₃.fam_end
  rw [jOver_inst₂, jOver_inst₂, shape_ren] at f₂
  rw [shape_subst] at f₁ f₃
  rw [shape_ren] at f₃
  have g₃ := g₂.mv f₃
  refine Eq.trans ?_ ((congrArg _ ((congrArg _ e₃).trans e₂)).trans e₁)
  rw [tr_jOver]
  refine Eq.trans ?_ ((congrArg _ (g₃.mv_mv f₃.inv f₂)).trans (g₃.mv_mv (f₃.inv.tr f₂) f₁)).symm
  refine g₃.mv_congr fun π hπ => ?_
  have hc := Derivable.nil.cons hA |>.cons hB
  have hh := (Derivable.var hc .zero).leaf π (by rwa [shape_ren])
  have t := same_triangle hS hs hh
  have ez : ∀ a : Tm S, Tm.onSnd (app π (.var 0)) a = app π (.var 1) := fun a => app_subst _ _ _
  have es : ∀ a z : Tm S, Tm.at₂ (app π (.var 0)) a z = app π z := fun a z => app_subst _ _ _
  have ep : Tm.onPair (S := S) (app π (.var 0)) = app π (.snd (.var 1)) := app_subst _ _ _
  simp only [Tm.obsEta, Tm.obsBeta, Tm.map₂, ez, es, ep, onFst_var] at t
  exact t.trans (Same.assoc (f₃.inv π hπ) (f₂ π hπ) (f₁ π hπ)).sym

end Eta

end ComputationalPaths.DependentPath.ClosedTerms
