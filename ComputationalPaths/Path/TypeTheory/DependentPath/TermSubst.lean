/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.TermValue
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseSem

/-!
# Values and substitution

* `sem_ren`: the value of a renamed term.
* `sem_subst`: the value of `t.subst τ` is the value of `t` at the values of `τ`, if these commute
  with maps of stages (`Natural`).
* `sem_wk`, `sem_inst`, `sem_inst₂`: the substitutions that occur in the rules.

Both follow from one theorem, `sem_act`, about substitutions that commute with restriction and with
new variables.
-/

namespace ComputationalPaths.DependentPath

open TypedPath
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' c'' : Stage S}

/-- Induction on the depth and the size of a term. -/
theorem Exp.smaller_induction {P : ∀ {k : Kind}, Exp S k → Prop} (h : ∀ {k : Kind} (t : Exp S k),
    (∀ {k' : Kind} (t' : Exp S k'), t'.Smaller t → P t') → P t) {k : Kind} (t : Exp S k) : P t :=
  h t fun t' _ => Exp.smaller_induction h t'
termination_by (t.depth fun _ => 0, sizeOf t)
decreasing_by assumption

namespace Values

/-- A kind of substitutions, with the assignments before and after, that commute with restriction
and with new variables, and do the right thing on variables. -/
structure Acts (E : EdgeVals S)
    (M : (Nat → Tm S) → ∀ {c : Stage S}, Asg c → Asg c → Prop) : Prop where
  /-- The terms are the substituted ones. -/
  tm : ∀ {τ} {c : Stage S} {e e' : Asg c}, M τ e e' → ∀ i, (τ i).subst e.tm = e'.tm i
  /-- The values are those of the new terms. -/
  var : ∀ {τ} {c : Stage S} {e e' : Asg c}, M τ e e' → ∀ i, sem E (τ i) e = (e'.val i, e'.cod i)
  /-- Restriction. -/
  res : ∀ {τ} {c c' : Stage S} {e e' : Asg c}, M τ e e' → ∀ ρ : Map c' c, M τ (e.res ρ) (e'.res ρ)
  /-- One more variable. -/
  cons : ∀ {τ} {c : Stage S} {e e' : Asg c}, M τ e e' → ∀ (t : Tm S) (x : Value c) (T : Code c),
    M (lift τ) (e.cons t x T) (e'.cons t x T)

variable {E : EdgeVals S} {M : (Nat → Tm S) → ∀ {c : Stage S}, Asg c → Asg c → Prop}

section Act

variable (hM : Acts E M)
include hM

theorem Acts.subst {τ : Nat → Tm S} {e e' : Asg c} (h : M τ e e') {k : Kind} (t : Exp S k) :
    (t.subst τ).subst e.tm = t.subst e'.tm := by
  rw [Exp.subst_subst]; exact Exp.subst_congr _ (hM.tm h)

theorem Acts.subst₁ {τ : Nat → Tm S} {e e' : Asg c} (h : M τ e e') {k : Kind} (t : Exp S k) :
    (t.subst (lift τ)).subst (lift e.tm) = t.subst (lift e'.tm) := by
  rw [Exp.subst_subst, Exp.lift_subst]; congr 2; exact funext (hM.tm h)

theorem Acts.subst₂ {τ : Nat → Tm S} {e e' : Asg c} (h : M τ e e') {k : Kind} (t : Exp S k) :
    (t.subst (lift (lift τ))).subst (lift (lift e.tm)) = t.subst (lift (lift e'.tm)) := by
  rw [Exp.subst_subst, Exp.lift_subst, Exp.lift_subst]; congr 3; exact funext (hM.tm h)

theorem Acts.path {τ : Nat → Tm S} {e e' : Asg c} (h : M τ e e') (T : Code c) (a : Tm S)
    (x : Value c) (ρ : Map c' c) (y q : Tm S) (vy vq : Value c') :
    M (lift (lift τ)) (e.path T a x ρ y q vy vq) (e'.path T a x ρ y q vy vq) :=
  hM.cons (hM.cons (hM.res h ρ) _ _ _) _ _ _

/-- The value of `t` after substitution. -/
def SubstEq (E : EdgeVals S) (M : (Nat → Tm S) → ∀ {c : Stage S}, Asg c → Asg c → Prop) {k : Kind}
    (t : Exp S k) : Prop :=
  ∀ ⦃τ : Nat → Tm S⦄ ⦃c : Stage S⦄ ⦃e e' : Asg c⦄, M τ e e' → sem E (t.subst τ) e = sem E t e'

theorem SubstEq.snd {B : Ty S} (iB : SubstEq E M B) {τ : Nat → Tm S} {e e' : Asg c}
    (h : M τ e e') (T : Code c) : sndCode E (B.subst (lift τ)) T e = sndCode E B T e' := by
  funext c' ρ t x
  exact congrArg Prod.snd (iB (hM.cons (hM.res h ρ) _ _ _))

theorem SubstEq.family {C : Ty S} {a : Tm S} (iC : SubstEq E M C) (ia : SubstEq E M a)
    {τ : Nat → Tm S} {e e' : Asg c} (h : M τ e e') :
    semFamily E (C.subst (lift (lift τ))) (a.subst τ) e = semFamily E C a e' := by
  simp only [semFamily, code, val, ia h, hM.subst h, hM.subst₂ h]
  congr 1
  funext c' ρ y q vy vq
  exact congrArg Prod.snd (iC (hM.path h _ _ _ _ _ _ _ _))

theorem SubstEq.pair {B : Ty S} {a b : Tm S} (iB : SubstEq E M B) (ia : SubstEq E M a)
    (ib : SubstEq E M b) {τ : Nat → Tm S} {e e' : Asg c} (h : M τ e e') :
    semPair E (B.subst (lift τ)) (a.subst τ) (b.subst τ) e = semPair E B a b e' := by
  simp only [semPair, code, val, ia h, ib h, hM.subst h, hM.subst₁ h, iB.snd hM h]

theorem SubstEq.rec {C : Ty S} {z s : Tm S} (iC : SubstEq E M C) (iz : SubstEq E M z)
    (is : SubstEq E M s) {τ : Nat → Tm S} {e e' : Asg c} (h : M τ e e') :
    semRec E (C.subst (lift τ)) (z.subst τ) (s.subst (lift (lift τ))) e = semRec E C z s e' := by
  have eF := iC.snd hM h .nat
  simp only [semRec, val, iz h, hM.subst h, hM.subst₁ h, hM.subst₂ h, eF]
  congr 1
  funext c' ρ t x r v
  exact congrArg Prod.fst (is (hM.cons (hM.cons (hM.res h ρ) _ _ _) _ _ _))

theorem SubstEq.extAt {A B : Ty S} {f f' b : Tm S} (iC : SubstEq E M (Tm.mapMot B Tm.argApp f.wk))
    (i₁ : SubstEq E M f.wk) (i₂ : SubstEq E M (.refl (.app f.wk (.var 0))))
    (i₃ : SubstEq E M (.app b.wk (.var 0))) {τ : Nat → Tm S} {e e' : Asg c}
    (h : M (lift τ) e e') (z : Value c.sq) :
    ExtAt E (A.subst τ) (B.subst (lift τ)) (f.subst τ) (f'.subst τ) (b.subst τ) e z =
      ExtAt E A B f f' b e' z := by
  have w : ∀ {k} (t : Exp S k), (t.subst τ).wk = t.wk.subst (lift τ) := fun t =>
    (wk_subst_lift t τ).symm
  have wu : (B.subst (lift τ)).wkUnder = B.wkUnder.subst (lift (lift τ)) :=
    (Tm.wkUnder_subst B τ).symm
  have eC : Tm.mapMot (B.subst (lift τ)) Tm.argApp (f.subst τ).wk =
      (Tm.mapMot B Tm.argApp f.wk).subst (lift (lift (lift τ))) := by
    change Exp.id _ (Exp.app (f.subst τ).wk (.var 0)).wk.wk _ =
      .id (B.wk.wk.subst _) ((Exp.app f.wk (.var 0)).wk.wk.subst _) _
    simp only [wk_subst_lift, Exp.subst]; rfl
  have e₂ : Exp.refl (.app (f.subst τ).wk (.var 0)) =
      (Exp.refl (.app f.wk (.var 0))).subst (lift τ) := by rw [w]; rfl
  have e₃ : Exp.app (b.subst τ).wk (.var 0) = (Exp.app b.wk (.var 0)).subst (lift τ) := by
    rw [w]; rfl
  have e₄ : ∀ t, IsTri (A.subst τ) (B.subst (lift τ)) (f.subst τ) (f'.subst τ) (b.subst τ) e t =
      IsTri A B f f' b e' t := fun t => by
    have e₀ : e.tm 0 = e'.tm 0 := hM.subst h (.var 0)
    rw [IsTri, IsTri, w, w, w, w, wu, hM.subst h, hM.subst h, hM.subst h, hM.subst h,
      hM.subst₁ h, e₀]
  have e₅ : (Exp.fnExt (A.subst τ) (B.subst (lift τ)) (f.subst τ) (f'.subst τ) (b.subst τ)).wk =
      (Exp.fnExt A B f f' b).wk.subst (lift τ) := w (Exp.fnExt A B f f' b)
  rw [ExtAt, ExtAt, eC, e₂, e₃, e₅, w f, w f']
  simp only [e₄, iC.family hM i₁ h, hM.subst h, code, val, i₂ h, i₃ h]

theorem SubstEq.semSplit {A B C : Ty S} {b s : Tm S} (i : SubstEq E M (Tm.splitVal A B C b s))
    {τ : Nat → Tm S} {e e' : Asg c} (h : M τ e e') :
    semSplit E (A.subst τ) (B.subst (lift τ)) (C.subst (lift τ)) (b.subst (lift (lift τ)))
      (s.subst τ) e = semSplit E A B C b s e' := by
  have w := i h
  rw [Tm.splitVal_subst] at w
  have e₁ : Exp.split (A.subst τ) (B.subst (lift τ)) (C.subst (lift τ)) (b.subst (lift (lift τ)))
    (s.subst τ) = (Exp.split A B C b s).subst τ := rfl
  simp only [Values.semSplit, code, val, w]
  rw [e₁, ← Tm.splitVal_subst, ← Tm.splitPath_subst, hM.subst h, hM.subst h, hM.subst h]

theorem SubstEq.split {A B C : Ty S} {b s : Tm S} (i : SubstEq E M (Tm.splitVal A B C b s)) :
    SubstEq E M (.split A B C b s) := fun τ c e e' h => by
  have w := i h
  rw [Tm.splitVal_subst] at w
  rw [Exp.subst, sem_split, sem_split, i.semSplit hM h]
  simp only [code, w]

theorem SubstEq.splitAsg {A B C : Ty S} {b s : Tm S} (i : SubstEq E M (Tm.splitVal A B C b s))
    {τ : Nat → Tm S} {e e' : Asg c} (h : M τ e e') : M (lift (lift τ))
      (splitAsg E (A.subst τ) (B.subst (lift τ)) (C.subst (lift τ)) (b.subst (lift (lift τ)))
        (s.subst τ) e) (splitAsg E A B C b s e') := by
  have w := i h
  rw [Tm.splitVal_subst] at w
  have e₁ : Exp.split (A.subst τ) (B.subst (lift τ)) (C.subst (lift τ)) (b.subst (lift (lift τ)))
    (s.subst τ) = (Exp.split A B C b s).subst τ := rfl
  have : Values.splitAsg E (A.subst τ) (B.subst (lift τ)) (C.subst (lift τ))
      (b.subst (lift (lift τ))) (s.subst τ) e =
        (e.cons ((Exp.split A B C b s).subst e'.tm) (Values.semSplit E A B C b s e').1
          (code E (Tm.splitVal A B C b s) e')).cons ((Tm.splitPath A B C b s).subst e'.tm)
            (.path (Values.semSplit E A B C b s e').2) (splitCode E A B C b s e') := by
    simp only [Values.splitAsg, splitCode, i.semSplit hM h, code, val, w]
    rw [e₁, ← Tm.splitVal_subst, ← Tm.splitPath_subst, hM.subst h, hM.subst h, hM.subst h]
  rw [this]
  exact hM.cons (hM.cons h _ _ _) _ _ _

/-- **Substitution**, for all such substitutions. -/
theorem sem_act {k : Kind} (t : Exp S k) : SubstEq E M t := by
  induction t using Exp.smaller_induction with | h t ih => ?_
  intro τ c e e' h
  cases t with
  | base => exact (sem_base _ _).trans (sem_base _ _).symm
  | fam F a => simp only [Exp.subst, sem_fam, hM.subst h]
  | sig A B =>
      have iA := ih A (by smaller) h
      have iB := ih B (by smaller)
      simp only [Exp.subst, sem_sig, code, iA, hM.subst₁ h, iB.snd hM h]
  | id A a b =>
      have iA := ih A (by smaller) h
      have ia := ih a (by smaller) h
      have ib := ih b (by smaller) h
      simp only [Exp.subst, sem_id, code, val, iA, ia, ib, hM.subst h]
  | var i => exact (hM.var h i).trans (sem_var _ _ _).symm
  | vertex v => exact (sem_vertex _ _ _).trans (sem_vertex _ _ _).symm
  | refl a =>
      have ia := ih a (by smaller) h
      simp only [Exp.subst, sem_refl, code, val, ia, hM.subst h]
  | pair B a b =>
      have ia := ih a (by smaller)
      have iB := ih B (by smaller)
      have ib := ih b (by smaller)
      simp only [Exp.subst, sem_pair, code, ia h, hM.subst₁ h, iB.snd hM h, iB.pair hM ia ib h]
  | fst s =>
      have is := ih s (by smaller) h
      simp only [Exp.subst, sem_fst, code, val, is]
  | snd s =>
      have is := ih s (by smaller) h
      simp only [Exp.subst, sem_snd, code, val, is, hM.subst h]
  | J C a d b p =>
      have iC := ih C (by smaller)
      have ia := ih a (by smaller)
      have id := ih d (by smaller) h
      have ib := ih b (by smaller) h
      have ip := ih p (by smaller) h
      simp only [Exp.subst, sem_J, iC.family hM ia h, val, id, ib, ip, hM.subst h]
  | fstBeta B a b =>
      have ia := ih a (by smaller)
      have iB := ih B (by smaller)
      have ib := ih b (by smaller)
      simp only [Exp.subst, sem_fstBeta, code, val, ia h, hM.subst h, hM.subst₁ h,
        iB.pair hM ia ib h]
  | sndBeta B a b =>
      have ia := ih a (by smaller)
      have iB := ih B (by smaller)
      have ib := ih b (by smaller)
      simp only [Exp.subst, sem_sndBeta, code, val, ia h, ib h, hM.subst h, hM.subst₁ h,
        iB.pair hM ia ib h, iB.snd hM h, Tm.transport_subst]
  | jBeta C a d =>
      have iC := ih C (by smaller)
      have ia := ih a (by smaller)
      have id := ih d (by smaller) h
      simp only [Exp.subst, sem_jBeta, iC.family hM ia h, val, code, id, ia h, hM.subst h,
        hM.subst₂ h]
  | rel p q =>
      have ip := ih (quote S p) (by smaller) h
      have iq := ih (quote S q) (by smaller) h
      rw [quote_subst] at ip iq
      rw [Exp.subst, sem_rel, sem_rel]
      simp only [code, val, ip, iq]
  | fnExtRefl A B f =>
      have i₁ := ih (.fnExt A B f f (Tm.reflFam A B f)) (by smaller) h
      have i₂ := ih (.refl f) (by smaller) h
      have e : Exp.fnExt (A.subst τ) (B.subst (lift τ)) (f.subst τ) (f.subst τ)
          (Tm.reflFam (A.subst τ) (B.subst (lift τ)) (f.subst τ)) =
            (Exp.fnExt A B f f (Tm.reflFam A B f)).subst τ := by
        rw [Exp.subst, Tm.reflFam_subst]
      have e' : Exp.refl (f.subst τ) = (Exp.refl f).subst τ := rfl
      rw [Exp.subst, sem_fnExtRefl, sem_fnExtRefl, e, e', hM.subst h, hM.subst h]
      simp only [code, val, i₁, i₂]
  | triangle A P B h' s =>
      have i₁ := ih (Tm.obsEta A P B h' s) (by smaller) h
      have i₂ := ih (Tm.obsBeta P B h' s) (by smaller) h
      rw [Exp.subst, sem_triangle, sem_triangle, ← Tm.obsEta_subst, ← Tm.obsBeta_subst,
        hM.subst h, hM.subst h]
      simp only [code, val, i₁, i₂]
  | pairEta A B s =>
      have i₁ := ih (Tm.obsBeta (.sig A B) B (Tm.pairVars B) s) (by smaller) h
      have i₂ := ih (Tm.etaStart B s) (by smaller) h
      have i₃ := ih (Tm.eta B s) (by smaller)
      have i₄ := ih (Tm.mapMot (.sig A B) (Tm.onPair (Tm.pairVars B)) (Tm.eta B s)) (by smaller)
      have i₅ := ih (.sig A B) (by smaller) h
      have i₆ := ih s (by smaller) h
      have e₁ : Tm.obsBeta (.sig (A.subst τ) (B.subst (lift τ))) (B.subst (lift τ))
          (Tm.pairVars (B.subst (lift τ))) (s.subst τ) =
            (Tm.obsBeta (.sig A B) B (Tm.pairVars B) s).subst τ := by
        rw [Tm.obsBeta_subst, Tm.pairVars_subst]; rfl
      have e₂ : Tm.etaStart (B.subst (lift τ)) (s.subst τ) = (Tm.etaStart B s).subst τ := by
        simp only [Tm.etaStart, Exp.subst, Tm.subst_inst₂, Tm.onPair_subst, Tm.pairVars_subst]
      have e₃ : Tm.mapMot (.sig (A.subst τ) (B.subst (lift τ)))
          (Tm.onPair (Tm.pairVars (B.subst (lift τ)))) (Tm.eta (B.subst (lift τ)) (s.subst τ)) =
            (Tm.mapMot (.sig A B) (Tm.onPair (Tm.pairVars B)) (Tm.eta B s)).subst
              (lift (lift τ)) := by
        simp only [Tm.mapMot, Exp.subst, Tm.subst_inst₂, Tm.onPair_subst, Tm.pairVars_subst,
          wk_subst_lift]
      have e₄ : Exp.triangle (A.subst τ) (.sig (A.subst τ) (B.subst (lift τ))) (B.subst (lift τ))
          (Tm.pairVars (B.subst (lift τ))) (s.subst τ) =
            (Exp.triangle A (.sig A B) B (Tm.pairVars B) s).subst τ := by
        rw [Exp.subst, Tm.pairVars_subst]; rfl
      have F : etaFamily E (A.subst τ) (B.subst (lift τ)) (s.subst τ) e = etaFamily E A B s e' := by
        rw [etaFamily, e₃]; exact i₄.family hM i₃ h
      have e₅ : Exp.pairEta (A.subst τ) (B.subst (lift τ)) (s.subst τ) =
        (Exp.pairEta A B s).subst τ := rfl
      have e₆ : Exp.sig (A.subst τ) (B.subst (lift τ)) = (Exp.sig A B).subst τ := rfl
      have e₇ : Tm.eta (B.subst (lift τ)) (s.subst τ) = (Tm.eta B s).subst τ := rfl
      rw [Exp.subst, sem_pairEta, sem_pairEta, F, e₁, e₂, e₄, e₅, e₆, e₇]
      simp only [hM.subst h, code, val, i₁, i₂, i₃ h, i₅, i₆]
  | pi A B =>
      have iA := ih A (by smaller) h
      have iB := ih B (by smaller)
      simp only [Exp.subst, sem_pi, code, iA, hM.subst₁ h, iB.snd hM h]
  | lam A B b =>
      have iA := ih A (by smaller) h
      have iB := ih B (by smaller)
      have ib := ih b (by smaller)
      have ev : ∀ T : Code c, sndVal E (b.subst (lift τ)) T e = sndVal E b T e' := fun T => by
        funext c' ρ t x
        exact congrArg Prod.fst (ib (hM.cons (hM.res h ρ) _ _ _))
      simp only [Exp.subst, sem_lam, code, iA, hM.subst h, hM.subst₁ h, iB.snd hM h, ev]
  | app f a =>
      have i₁ := ih f (by smaller) h
      have i₂ := ih a (by smaller) h
      simp only [Exp.subst, sem_app, code, val, i₁, i₂, hM.subst h]
  | lamBeta b a =>
      have ia := ih a (by smaller) h
      have ib := ih b (by smaller) (hM.cons h (a.subst e'.tm) (sem E a e').1 (sem E a e').2)
      simp only [Exp.subst, sem_lamBeta, semBeta, instAsg, code, val, ia, ib, hM.subst h,
        hM.subst₁ h]
  | fnExt A B f f' b =>
      have iA := ih A (by smaller) h
      have iP := ih (.pi A B) (by smaller) h
      have i₁ := ih f (by smaller) h
      have i₂ := ih f' (by smaller) h
      have iC := ih (Tm.mapMot B Tm.argApp f.wk) (by smaller)
      have i₃ := ih f.wk (by smaller)
      have i₄ := ih (.refl (.app f.wk (.var 0))) (by smaller)
      have i₅ := ih (.app b.wk (.var 0)) (by smaller)
      have e₀ : ∀ z, ExtSpec E (A.subst τ) (B.subst (lift τ)) (f.subst τ) (f'.subst τ) (b.subst τ)
          e z = ExtSpec E A B f f' b e' z := fun z => by
        have eP : Exp.pi (A.subst τ) (B.subst (lift τ)) = (Exp.pi A B).subst τ := rfl
        have eq : Exp.fnExt (A.subst τ) (B.subst (lift τ)) (f.subst τ) (f'.subst τ) (b.subst τ) =
          (Exp.fnExt A B f f' b).subst τ := rfl
        rw [ExtSpec, ExtSpec, eP, eq]
        simp only [hM.subst h, code, val, iA, iP, i₁, i₂]
        refine congrArg (_ ∧ ·) (propext (forall_congr' fun c' => forall_congr' fun ρ =>
          forall_congr' fun a => forall_congr' fun v => imp_congr_right fun _ => ?_))
        exact iff_of_eq (iC.extAt hM i₃ i₄ i₅ (hM.cons (hM.res h ρ) _ _ _) _)
      rw [Exp.subst, sem_fnExt, sem_fnExt]
      simp only [e₀, hM.subst h, code, val, i₁, i₂]
      rw [show sem E (.pi (A.subst τ) (B.subst (lift τ))) e = _ from iP]
  | fnExtBeta A B f f' b a =>
      have i₁ := ih (.app b a) (by smaller) h
      have i₂ := ih (Tm.valueAt B f f' (.fnExt A B f f' b) a) (by smaller) h
      have e₁ : Exp.app (b.subst τ) (a.subst τ) = (Exp.app b a).subst τ := rfl
      have e₂ : Tm.valueAt (B.subst (lift τ)) (f.subst τ) (f'.subst τ) (.fnExt (A.subst τ)
          (B.subst (lift τ)) (f.subst τ) (f'.subst τ) (b.subst τ)) (a.subst τ) =
            (Tm.valueAt B f f' (.fnExt A B f f' b) a).subst τ :=
        (Tm.valueAt_subst B f f' (.fnExt A B f f' b) a τ).symm
      rw [Exp.subst, sem_fnExtBeta, sem_fnExtBeta, e₁, e₂, hM.subst h, hM.subst h]
      simp only [code, val, i₁, i₂]
  | fnExtEta A B f f' p =>
      have i₁ := ih p (by smaller) h
      have i₂ := ih (.fnExt A B f f' (Tm.values A B f f' p)) (by smaller) h
      have e₁ : Exp.fnExt (A.subst τ) (B.subst (lift τ)) (f.subst τ) (f'.subst τ)
          (Tm.values (A.subst τ) (B.subst (lift τ)) (f.subst τ) (f'.subst τ) (p.subst τ)) =
            (Exp.fnExt A B f f' (Tm.values A B f f' p)).subst τ := by
        rw [Exp.subst, Tm.values_subst]
      rw [Exp.subst, sem_fnExtEta, sem_fnExtEta, e₁, hM.subst h, hM.subst h]
      simp only [code, val, i₁, i₂]
  | fnExtTriangle A B f f' p a =>
      have i₁ := ih (Tm.extEta A B f f' p a) (by smaller) h
      have i₂ := ih (Tm.extEtaBeta A B f f' p a) (by smaller) h
      rw [Exp.subst, sem_fnExtTriangle, sem_fnExtTriangle, ← Tm.extEta_subst,
        ← Tm.extEtaBeta_subst, hM.subst h, hM.subst h]
      simp only [code, val, i₁, i₂]
  | fnExtReflTriangle A B f a =>
      have i₁ := ih (.fnExtBeta A B f f (Tm.reflFam A B f) a) (by smaller) h
      have i₂ := ih (Tm.valueRuleRefl A B f a) (by smaller) h
      have e₁ : Exp.fnExtBeta (A.subst τ) (B.subst (lift τ)) (f.subst τ) (f.subst τ)
          (Tm.reflFam (A.subst τ) (B.subst (lift τ)) (f.subst τ)) (a.subst τ) =
            (Exp.fnExtBeta A B f f (Tm.reflFam A B f) a).subst τ := by
        rw [Exp.subst, Tm.reflFam_subst]
      rw [Exp.subst, sem_fnExtReflTriangle, sem_fnExtReflTriangle, e₁, ← Tm.valueRuleRefl_subst,
        hM.subst h, hM.subst h]
      simp only [code, val, i₁, i₂]
  | point x => rw [Exp.subst, sem, sem]
  | edge p => rw [Exp.subst, sem, sem]
  | over p x y => rw [Exp.subst, sem, sem]
  | univ => exact (sem_univ _ _).trans (sem_univ _ _).symm
  | el a =>
      have ia := ih a (by smaller) h
      simp only [Exp.subst, sem_el, val, ia]
  | code A =>
      have iA := ih A (by smaller) h
      simp only [Exp.subst, sem_code, code, iA]
  | pack A a =>
      have iA := ih A (by smaller) h
      have ia := ih a (by smaller) h
      simp only [Exp.subst, sem_pack, code, val, iA, ia, hM.subst h]
  | unpack A a =>
      have iA := ih A (by smaller) h
      have ia := ih a (by smaller) h
      simp only [Exp.subst, sem_unpack, code, val, iA, ia, hM.subst h]
  | unpackPack A a =>
      have iA := ih A (by smaller) h
      have ia := ih a (by smaller) h
      simp only [Exp.subst, sem_unpackPack, code, val, iA, ia, hM.subst h]
  | packUnpack A a =>
      have iA := ih A (by smaller) h
      have ia := ih a (by smaller) h
      simp only [Exp.subst, sem_packUnpack, code, val, iA, ia, hM.subst h]
  | codeTriangle A a =>
      have iA := ih A (by smaller) h
      have ia := ih a (by smaller) h
      simp only [Exp.subst, sem_codeTriangle, semRound, code, val, iA, ia, hM.subst h]
  | ua a b f g h₁ h₂ =>
      have ia := ih a (by smaller) h
      have ib := ih b (by smaller) h
      have i₁ := ih f (by smaller) h
      simp only [Exp.subst, sem_ua, val, ia, ib, i₁, hM.subst h]
  | uaBeta a b f g h₁ h₂ x =>
      have ib := ih b (by smaller) h
      have i₁ := ih f (by smaller) h
      have ix := ih x (by smaller) h
      simp only [Exp.subst, sem_uaBeta, semUa, val, ib, i₁, ix, hM.subst h]
  | isSet p q => rw [Exp.subst, sem, sem]
  | nat => exact (sem_nat _ _).trans (sem_nat _ _).symm
  | zero => exact (sem_zero _ _).trans (sem_zero _ _).symm
  | succ n =>
      have i := ih n (by smaller) h
      simp only [Exp.subst, sem_succ, val, i]
  | natRec C z s n =>
      have iC := ih C (by smaller)
      have i := ih n (by smaller) h
      have iR := iC.rec hM (ih z (by smaller)) (ih s (by smaller)) h
      simp only [Exp.subst, sem_natRec, iR, iC.snd hM h, val, i, hM.subst h]
  | zeroBeta C z s =>
      have iC := ih C (by smaller)
      have iz := ih z (by smaller)
      have iR := iC.rec hM iz (ih s (by smaller)) h
      simp only [Exp.subst, sem_zeroBeta, iR, iC.snd hM h, val, iz h, hM.subst h, hM.subst₁ h,
        hM.subst₂ h]
  | succBeta C z s n =>
      have iC := ih C (by smaller)
      have i := ih n (by smaller) h
      have iR := iC.rec hM (ih z (by smaller)) (ih s (by smaller)) h
      simp only [Exp.subst, sem_succBeta, iR, iC.snd hM h, val, i, hM.subst h, hM.subst₁ h,
        hM.subst₂ h]
  | split A B C b s =>
      exact SubstEq.split hM (ih (Tm.splitVal A B C b s) (by smaller)) h
  | splitBeta A B C b a a' =>
      have i₁ := ih (Tm.splitVal A B C b (.pair B a a')) (by smaller)
      have i₂ := ih (Tm.at₂ b a a') (by smaller) h
      have i₃ := ih (Tm.splitMid A B C b a a') (by smaller) (SubstEq.splitAsg hM i₁ h)
      rw [Tm.splitMid_subst] at i₃
      rw [Tm.subst_inst₂] at i₂
      have e₁ := i₁.semSplit hM h
      have w := i₁ h
      rw [Tm.splitVal_subst] at w
      simp only [Exp.subst] at i₃ e₁ w
      rw [Exp.subst, sem_splitBeta, sem_splitBeta]
      simp only [splitBetaCode, val, code, e₁, w, i₂, i₃]
      simp only [← Tm.splitRound_subst, ← Tm.splitStep_subst, ← Tm.subst_inst₂, hM.subst h]
      simp only [Exp.subst, hM.subst h, hM.subst₁ h, hM.subst₂ h]

end Act

/-! ## Renaming and substitution -/

theorem ren_acts (E : EdgeVals S) : Acts E fun τ {_} e e' =>
    ∃ r : Nat → Nat, τ = (fun i => .var (r i)) ∧ e' = e.ren r where
  tm := by rintro _ _ _ _ ⟨r, rfl, rfl⟩ i; rfl
  var := by rintro _ _ _ _ ⟨r, rfl, rfl⟩ i; exact sem_var _ _ _
  res := by rintro _ _ _ _ _ ⟨r, rfl, rfl⟩ ρ; exact ⟨r, rfl, rfl⟩
  cons := by
    rintro _ _ _ _ ⟨r, rfl, rfl⟩ t x T
    exact ⟨liftRen r, Exp.lift_var_comp r, (Asg.ren_cons _ _ _ _ _).symm⟩

/-- **The value of a renamed term.** -/
theorem sem_ren (E : EdgeVals S) {k : Kind} (t : Exp S k) (r : Nat → Nat) (e : Asg c) :
    sem E (t.ren r) e = sem E t (e.ren r) := by
  rw [Exp.ren_eq_subst]; exact sem_act (ren_acts E) t ⟨r, rfl, rfl⟩

theorem sem_wk (E : EdgeVals S) {k : Kind} (t : Exp S k) (e : Asg c) (a : Tm S) (x : Value c)
    (T : Code c) : sem E t.wk (e.cons a x T) = sem E t e := sem_ren E t _ _

/-- The value and the code of `t` commute with maps of stages. -/
def Natural (E : EdgeVals S) {k : Kind} (t : Exp S k) (e : Asg c) : Prop :=
  ∀ ⦃c' : Stage S⦄ (ρ : Map c' c),
    sem E t (e.res ρ) = ((val E t e).res ρ, (code E t e).res ρ)

theorem Natural.res {k : Kind} {t : Exp S k} {e : Asg c} (h : Natural E t e) (ρ : Map c' c) :
    Natural E t (e.res ρ) := fun _ τ => by
  simp only [val, code, Asg.res_res, h _, Value.res_res, Code.res_res]

theorem Natural.var (E : EdgeVals S) (i : Nat) (e : Asg c) : Natural E (.var i) e := fun _ ρ => by
  simp only [val, code, sem_var]; rfl

theorem Natural.wk {k : Kind} {t : Exp S k} {e : Asg c} (h : Natural E t e) (a : Tm S)
    (x : Value c) (T : Code c) : Natural E t.wk (e.cons a x T) := fun _ ρ => by
  simp only [val, code, Asg.res_cons, sem_wk]; exact h ρ

/-- The assignment of the values of the terms `τ i`. -/
noncomputable def _root_.ComputationalPaths.DependentPath.Asg.sub (E : EdgeVals S) (e : Asg c)
    (τ : Nat → Tm S) : Asg c :=
  ⟨fun i => (τ i).subst e.tm, fun i => Values.val E (τ i) e, fun i => code E (τ i) e⟩

theorem sub_acts (E : EdgeVals S) : Acts E fun τ {_} e e' =>
    (∀ i, Natural E (τ i) e) ∧ e' = e.sub E τ where
  tm := by rintro _ _ _ _ ⟨-, rfl⟩ i; rfl
  var := by rintro _ _ _ _ ⟨-, rfl⟩ i; rfl
  res := by
    rintro τ _ _ e _ ⟨h, rfl⟩ ρ
    refine ⟨fun i => (h i).res ρ, Asg.ext (funext fun i => Exp.subst_subst _ _ _) ?_ ?_⟩
    · exact funext fun i => (congrArg Prod.fst (h i ρ)).symm
    · exact funext fun i => (congrArg Prod.snd (h i ρ)).symm
  cons := by
    rintro τ _ e _ ⟨h, rfl⟩ t x T
    refine ⟨?_, Asg.ext ?_ ?_ ?_⟩
    · rintro (_ | i)
      · exact .var _ _ _
      · exact (h i).wk _ _ _
    · funext i
      cases i with
      | zero => rfl
      | succ i => exact (Exp.subst_ren (τ i) Nat.succ (DependentPath.cons t e.tm)).symm
    · funext i
      cases i with
      | zero => exact (congrArg Prod.fst (sem_var E (e.cons t x T) 0)).symm
      | succ i => exact (congrArg Prod.fst (sem_wk E _ _ _ _ _)).symm
    · funext i
      cases i with
      | zero => exact (congrArg Prod.snd (sem_var E (e.cons t x T) 0)).symm
      | succ i => exact (congrArg Prod.snd (sem_wk E _ _ _ _ _)).symm

/-- **The value of a term after substitution.** -/
theorem sem_subst {k : Kind} (t : Exp S k) {τ : Nat → Tm S} {e : Asg c}
    (h : ∀ i, Natural E (τ i) e) : sem E (t.subst τ) e = sem E t (e.sub E τ) :=
  sem_act (sub_acts E) t ⟨h, rfl⟩

theorem sem_inst {k : Kind} (t : Exp S k) {a : Tm S} {e : Asg c} (h : Natural E a e) :
    sem E (t.subst (inst a)) e = sem E t (e.cons (a.subst e.tm) (val E a e) (code E a e)) := by
  refine (sem_subst t ?_).trans (congrArg (sem E t) (Asg.ext ?_ ?_ ?_))
  · rintro (_ | i)
    · exact h
    · exact .var _ _ _
  all_goals funext i; rcases i with _ | i
  all_goals first
    | rfl
    | exact congrArg Prod.fst (sem_var _ _ _)
    | exact congrArg Prod.snd (sem_var _ _ _)

theorem sem_inst₂ {k : Kind} (t : Exp S k) {a b : Tm S} {e : Asg c} (h : Natural E a e)
    (h' : Natural E b e) : sem E (t.subst (inst₂ a b)) e =
      sem E t ((e.cons (a.subst e.tm) (val E a e) (code E a e)).cons (b.subst e.tm) (val E b e)
        (code E b e)) := by
  refine (sem_subst t ?_).trans (congrArg (sem E t) (Asg.ext ?_ ?_ ?_))
  · rintro (_ | _ | i)
    · exact h'
    · exact h
    · exact .var _ _ _
  all_goals funext i; rcases i with _ | _ | i
  all_goals first
    | rfl
    | exact congrArg Prod.fst (sem_var _ _ _)
    | exact congrArg Prod.snd (sem_var _ _ _)

end Values

end ComputationalPaths.DependentPath
