/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Typing
import ComputationalPaths.Path.TypeTheory.DependentPath.Model

/-!
# Soundness of the groupoid model

* `eval`: the value of a raw expression in an environment.  It is defined for all
  raw expressions, typed or not, so no derivation is interpreted twice.
* `eval_subst`: substitution is a change of environment.
* `Derivable.sound`: every derivable judgement holds in every model that validates
  the relations.
* `eval_quote`: the term of a base path denotes its arrow.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G}

/-- What an expression of each kind denotes at an environment. -/
abbrev At (M : Model S) : Kind → Type u
  | .ty => TyAt M
  | .tm => TmAt M

/-- The value of a raw expression. -/
noncomputable def eval (M : Model S) : {k : Kind} → Exp S k → Env M → At M k
  | _, .base => SemTy.base M
  | _, .fam F a => SemTy.fam F (eval M a)
  | _, .sig A B => SemTy.sig (eval M A) (eval M B)
  | _, .id A a b => SemTy.id (eval M A) (eval M a) (eval M b)
  | _, .var i => SemTm.var M i
  | _, .vertex v => SemTm.const (.ob (M.vertex v))
  | _, .point x => SemTm.const (.el (M.pt x))
  | _, .edge e => SemTm.const (.ar (M.edge e))
  | _, .rel p _ => SemTm.const (Val.one (.ar (M.arrow p)))
  | _, .over _ _ y => SemTm.step (SemTm.const (.el (M.pt y)))
  | _, .refl a => SemTm.step (eval M a)
  | _, .pair a b => SemTm.pair (eval M a) (eval M b)
  | _, .fst s => SemTm.fst (eval M s)
  | _, .snd s => SemTm.snd (eval M s)
  | _, .J C _ d b p => SemTm.J (eval M C) (eval M d) (eval M b) (eval M p)
  | _, .fstBeta a _ => SemTm.step (eval M a)
  | _, .sndBeta _ b => SemTm.step (eval M b)
  | _, .pairEta s => SemTm.eta (eval M s)
  | _, .jBeta _ _ d => SemTm.step (eval M d)

/-! ## Substitution -/

section Subst

variable {M : Model S}

/-- Change the environment, for either kind. -/
def pullAt (σ : SemSub M) : {k : Kind} → (Env M → At M k) → Env M → At M k
  | .ty, T => SemTy.pull T σ
  | .tm, t => SemTm.pull t σ

/-- The semantic substitution of a syntactic one. -/
noncomputable def semSub (M : Model S) (σ : Nat → Tm S) : SemSub M where
  ob γ i := (eval M (σ i) γ).obj
  ar γ g i := (eval M (σ i) γ).arr g

/-- `σ` respects the identity arrow at `γ`.  Every typed substitution does. -/
def Unital (M : Model S) (σ : Nat → Tm S) (γ : Env M) : Prop :=
  ∀ i, (eval M (σ i) γ).arr γ.one = (eval M (σ i) γ).obj.one

theorem semSub_one {σ : Nat → Tm S} {γ : Env M} (h : Unital M σ γ) :
    (semSub M σ).ar γ γ.one = ((semSub M σ).ob γ).one := funext h

private theorem eval_subst_aux {k : Kind} (t : Exp S k) (P : (Nat → Tm S) → Prop)
    (hP : ∀ σ, P σ → P (lift σ))
    (hwk : ∀ σ, P σ → ∀ i (γ : Env M), eval M (σ i).wk γ = pullAt (.wk M) (eval M (σ i)) γ) :
    ∀ σ, P σ → ∀ γ : Env M, Unital M σ γ →
      eval M (t.subst σ) γ = pullAt (semSub M σ) (eval M t) γ := by
  have ob : ∀ σ, P σ → ∀ (γ : Env M) x,
      (semSub M (lift σ)).ob (cons x γ) = cons x ((semSub M σ).ob γ) := by
    intro σ hσ γ x; funext i
    cases i with
    | zero => rfl
    | succ i => exact (congrArg TmAt.obj (hwk σ hσ i (cons x γ)) :)
  have ar : ∀ σ, P σ → ∀ (γ : Env M) x r g,
      (semSub M (lift σ)).ar (cons x γ) (cons r g) = cons r ((semSub M σ).ar γ g) := by
    intro σ hσ γ x r g; funext i
    cases i with
    | zero => rfl
    | succ i => exact (congrArg (fun t => TmAt.arr t (cons r g)) (hwk σ hσ i (cons x γ)) :)
  have un : ∀ σ, P σ → ∀ (γ : Env M) x, Unital M σ γ → Unital M (lift σ) (cons x γ) := by
    intro σ hσ γ x h i
    cases i with
    | zero => rfl
    | succ i =>
        have := hwk σ hσ i (cons x γ)
        simp only [lift_succ, this]
        exact h i
  induction t with
  | base => intros; rfl
  | vertex => intros; rfl
  | point => intros; rfl
  | edge => intros; rfl
  | rel => intros; rfl
  | over => intros; rfl
  | var i => intros; rfl
  | fam F a ih =>
      intro σ hσ γ h
      have := ih σ hσ γ h
      simp only [pullAt] at this
      simp only [Exp.subst, eval, pullAt, SemTy.fam, SemTy.discrete, SemTy.pull, this]; rfl
  | id A a b iA ia ib =>
      intro σ hσ γ h
      have hA := iA σ hσ γ h
      have ha := ia σ hσ γ h
      have hb := ib σ hσ γ h
      simp only [pullAt] at hA ha hb
      simp only [Exp.subst, eval, pullAt, SemTy.id, SemTy.discrete, SemTy.pull, hA, ha, hb]; rfl
  | sig A B iA iB =>
      intro σ hσ γ h
      have hA := iA σ hσ γ h
      have hB := fun x => iB (lift σ) (hP σ hσ) (cons x γ) (un σ hσ γ x h)
      simp only [pullAt] at hA hB
      simp only [Exp.subst, eval, pullAt, SemTy.sig, SemTy.pull, hA, hB, ob σ hσ, ar σ hσ,
        semSub_one h]
  | refl a ih =>
      intro σ hσ γ h
      have := ih σ hσ γ h
      simp only [pullAt] at this
      simp only [Exp.subst, eval, pullAt, SemTm.step, SemTm.pull, this]
  | pair a b ia ib =>
      intro σ hσ γ h
      have ha := ia σ hσ γ h
      have hb := ib σ hσ γ h
      simp only [pullAt] at ha hb
      simp only [Exp.subst, eval, pullAt, SemTm.pair, SemTm.pull, ha, hb]
  | fst s ih =>
      intro σ hσ γ h
      have := ih σ hσ γ h
      simp only [pullAt] at this
      simp only [Exp.subst, eval, pullAt, SemTm.fst, SemTm.pull, this]
  | snd s ih =>
      intro σ hσ γ h
      have := ih σ hσ γ h
      simp only [pullAt] at this
      simp only [Exp.subst, eval, pullAt, SemTm.snd, SemTm.pull, this]
  | J C a d b p iC _ id ib ip =>
      intro σ hσ γ h
      have hd := id σ hσ γ h
      have hb := ib σ hσ γ h
      have hp := ip σ hσ γ h
      have hC := fun x y => iC (lift (lift σ)) (hP _ (hP σ hσ)) (cons y (cons x γ))
        (un _ (hP σ hσ) _ y (un σ hσ γ x h))
      simp only [pullAt] at hd hb hp hC
      simp only [Exp.subst, eval, pullAt, SemTm.J, SemTm.pull, SemTy.pull, hd, hb, hp, hC,
        ob _ (hP σ hσ), ob σ hσ, ar _ (hP σ hσ), ar σ hσ, semSub_one h]
  | fstBeta a b ia _ =>
      intro σ hσ γ h
      have := ia σ hσ γ h
      simp only [pullAt] at this
      simp only [Exp.subst, eval, pullAt, SemTm.step, SemTm.pull, this]
  | sndBeta a b _ ib =>
      intro σ hσ γ h
      have := ib σ hσ γ h
      simp only [pullAt] at this
      simp only [Exp.subst, eval, pullAt, SemTm.step, SemTm.pull, this]
  | pairEta s ih =>
      intro σ hσ γ h
      have := ih σ hσ γ h
      simp only [pullAt] at this
      simp only [Exp.subst, eval, pullAt, SemTm.eta, SemTm.pull, this]
  | jBeta C a d _ _ id =>
      intro σ hσ γ h
      have := id σ hσ γ h
      simp only [pullAt] at this
      simp only [Exp.subst, eval, pullAt, SemTm.step, SemTm.pull, this]

/-- Weakening forgets the most recent value. -/
theorem eval_wk {k : Kind} (t : Exp S k) (γ : Env M) :
    eval M t.wk γ = pullAt (.wk M) (eval M t) γ := by
  rw [Exp.wk, Exp.ren_eq_subst]
  refine (eval_subst_aux t (fun σ => ∃ ρ : Nat → Nat, σ = fun i => .var (ρ i)) ?_ ?_ _
    ⟨_, rfl⟩ γ fun _ => rfl).trans rfl
  · rintro _ ⟨ρ, rfl⟩; exact ⟨_, Exp.lift_var_comp ρ⟩
  · rintro _ ⟨ρ, rfl⟩ i γ; rfl

/-- **Substitution is a change of environment**, for substitutions that respect the
identity arrow. -/
theorem eval_subst {k : Kind} (t : Exp S k) {σ : Nat → Tm S} {γ : Env M} (h : Unital M σ γ) :
    eval M (t.subst σ) γ = pullAt (semSub M σ) (eval M t) γ :=
  eval_subst_aux t (fun _ => True) (fun _ _ => trivial) (fun _ _ _ _ => eval_wk _ _) σ trivial γ h

theorem eval_wk_ty (A : Ty S) : eval M A.wk = SemTy.pull (eval M A) (.wk M) := funext (eval_wk A)

theorem eval_wk_tm (a : Tm S) : eval M a.wk = SemTm.pull (eval M a) (.wk M) := funext (eval_wk a)

end Subst

/-! ## Soundness -/

section Sound

variable (M : Model S)

/-- The denotation of a context. -/
noncomputable def evalCtx : Ctx S → SemCtx M
  | [] => .nil M
  | A :: Γ => (evalCtx Γ).ext (eval M A)

/-- What a judgement says in the model. -/
def Holds : Judgement S → Prop
  | ctx Γ => GoodCtx (evalCtx M Γ) ∧ ∀ i A, Lookup Γ i A →
      GoodTy (evalCtx M Γ) (eval M A) ∧ GoodTm (evalCtx M Γ) (eval M A) (SemTm.var M i)
  | ty Γ A => GoodCtx (evalCtx M Γ) ∧ GoodTy (evalCtx M Γ) (eval M A)
  | tm Γ a A => GoodCtx (evalCtx M Γ) ∧ GoodTy (evalCtx M Γ) (eval M A) ∧
      GoodTm (evalCtx M Γ) (eval M A) (eval M a)

variable {M}

theorem eval_inst {C : SemCtx M} {A : SemTy M} (B : Ty S) {a : Tm S}
    (ha : GoodTm C A (eval M a)) {γ : Env M} (hγ : C.Ob γ) :
    eval M (B.subst (inst a)) γ = SemTy.pull (eval M B) (.cons (eval M a) (.id M)) γ := by
  refine (eval_subst B fun i => ?_).trans ?_
  · cases i with
    | zero => exact ha.one hγ
    | succ i => rfl
  · have e : (semSub M (inst a)).ob γ = (SemSub.cons (eval M a) (.id M)).ob γ := by
      funext i; cases i <;> rfl
    have e' : (semSub M (inst a)).ar γ = (SemSub.cons (eval M a) (.id M)).ar γ := by
      funext g i; cases i <;> rfl
    simp only [pullAt, SemTy.pull, e, e']

theorem eval_inst₂ {C : SemCtx M} {A B : SemTy M} (T : Ty S) {b p : Tm S}
    (hb : GoodTm C A (eval M b)) (hp : GoodTm C B (eval M p)) {γ : Env M} (hγ : C.Ob γ) :
    eval M (T.subst (inst₂ b p)) γ =
      SemTy.pull (eval M T) (.cons (eval M p) (.cons (eval M b) (.id M))) γ := by
  refine (eval_subst T fun i => ?_).trans ?_
  · rcases i with _ | _ | i
    · exact hp.one hγ
    · exact hb.one hγ
    · rfl
  · have e : (semSub M (inst₂ b p)).ob γ =
        (SemSub.cons (eval M p) (.cons (eval M b) (.id M))).ob γ := by
      funext i; rcases i with _ | _ | i <;> rfl
    have e' : (semSub M (inst₂ b p)).ar γ =
        (SemSub.cons (eval M p) (.cons (eval M b) (.id M))).ar γ := by
      funext g i; rcases i with _ | _ | i <;> rfl
    simp only [pullAt, SemTy.pull, e, e']

theorem evalCtx_pathCtx (Γ : Ctx S) (A : Ty S) (a : Tm S) :
    evalCtx M (pathCtx Γ A a) = ((evalCtx M Γ).ext (eval M A)).ext
      (.id (SemTy.pull (eval M A) (.wk M)) (SemTm.pull (eval M a) (.wk M)) (.var M 0)) := by
  simp only [evalCtx, eval, eval_wk_ty, eval_wk_tm]

/-- An arrow of the base, as a constant path. -/
theorem GoodTm.arrow {C : SemCtx M} {v w : G.Vertex} (p : M.B.Ar) (h : M.B.src p = M.vertex v)
    (h' : M.B.tgt p = M.vertex w) :
    GoodTm C (.id (.base M) (.const (.ob (M.vertex v))) (.const (.ob (M.vertex w))))
      (.const (.ar p)) := by
  have o : ((SemTy.base M) fun _ => .star).Hom (.ob (M.vertex v)) (.ob (M.vertex w)) (.ar p) :=
    ⟨p, by rw [h], by rw [h'], rfl⟩
  have hB : GoodTy (.nil M) (.base M) := .base
  have e : (Val.one (.ob (M.vertex v))).inv.mul
      ((Val.ar p).mul (Val.one (.ob (M.vertex w)))) = (.ar p : Val M) := by
    rw [hB.mul_one rfl o, Val.inv_one, hB.one_mul rfl o]
  refine ⟨fun _ => o, fun _ => ⟨?_, e, (congrArg Val.one e).symm⟩, fun _ => rfl, fun _ _ => rfl⟩
  change ((SemTy.base M) fun _ => .star).Hom (.ob (M.vertex v)) (.ob (M.vertex w))
    ((Val.one (.ob (M.vertex v))).inv.mul ((Val.ar p).mul (Val.one (.ob (M.vertex w)))))
  rw [e]; exact o

/-- **The term of a base path denotes its arrow.** -/
theorem eval_quote {v w : G.Vertex} (p : BasePath G v w) :
    eval M (quote S p) = SemTm.const (.ar (M.arrow p)) := by
  have hB : GoodTy (.nil M) (.base M) := .base
  have o : ∀ {v w : G.Vertex} (p : BasePath G v w), ((SemTy.base M) fun _ => .star).Hom
      (.ob (M.vertex v)) (.ob (M.vertex w)) (.ar (M.arrow p)) := fun p =>
    ⟨_, by rw [M.src_arrow], by rw [M.tgt_arrow], rfl⟩
  induction p with
  | edge e => rfl
  | refl v => rfl
  | symm p ih =>
      funext γ
      have hv := hB.one rfl (hB.src rfl (o p))
      refine TmAt.ext ?_ rfl
      change ((eval M (quote S p) γ).obj).inv.mul
        ((Val.one (.ob (M.vertex _))).mul (Val.one (.ob (M.vertex _)))) = _
      rw [ih, Val.one_mul_one]
      exact hB.mul_one rfl (hB.inv rfl (o p))
  | trans p q ih ih' =>
      funext γ
      refine TmAt.ext ?_ ?_
      · change (Val.one (.ob (M.vertex _))).inv.mul
          ((eval M (quote S p) γ).obj.mul (eval M (quote S q) γ).obj) = _
        rw [ih, ih', Val.inv_one]
        refine (hB.one_mul rfl (hB.mul rfl (o p) (o q))).trans ?_
        exact Val.mul_ar ((M.tgt_arrow p).trans (M.src_arrow q).symm)
      · change (eval M (quote S p) γ).arr = _
        rw [ih]; rfl

private theorem eval_over {F : S.Sym} {v w : G.Vertex} {e : G.Edge v w} {x : S.Pt F v}
    {y : S.Pt F w} (h : S.Over e x y) :
    eval M (Tm.transport (.fam F (.var 0)) (.vertex v) (.vertex w) (.edge e) (.point x)) =
      SemTm.const (.el (M.pt y)) := by
  funext γ
  exact TmAt.ext (congrArg Val.el (M.act_pt h)) rfl

/-- Transport denotes transport in the family, along the arrow of the path. -/
theorem eval_transport (B : Ty S) (a b p x : Tm S) (γ : Env M) :
    (eval M (Tm.transport B a b p x) γ).obj = (eval M B (cons (eval M b γ).obj γ)).tr
      (cons (eval M p γ).obj γ.one) (eval M x γ).obj := by
  change (eval M B.wk (cons _ (cons _ γ))).tr _ _ = _
  rw [eval_wk]; rfl

/-! ### The eta step

At a pair of base points the eta step may denote a loop, namely `M.turn`.  Only
the type `Σ base base` has such pairs, because no other type has base points as
values. -/

/-- An arrow of a type is not a base point. -/
theorem eval_hom_ne_ob (A : Ty S) : ∀ (γ : Env M) {x y r : Val M},
    (eval M A γ).Hom x y r → ∀ v, r ≠ .ob v := by
  have one : ∀ (x : Val M) v, x.one ≠ .ob v := by rintro (_ | _ | _ | _ | _) v ⟨⟩
  cases A with
  | base => rintro γ _ _ _ ⟨p, _, _, rfl⟩ v ⟨⟩
  | sig A B => rintro γ _ _ _ ⟨_, _, _, _, _, _, _, _, rfl, _⟩ v ⟨⟩
  | fam F a => rintro γ x _ _ ⟨_, _, rfl⟩ v; exact one x v
  | id A a b => rintro γ x _ _ ⟨_, _, rfl⟩ v; exact one x v

/-- Only the base type has base points as values. -/
theorem eval_ob_ne_ob {A : Ty S} (hA : A ≠ .base) {γ : Env M} {x : Val M}
    (hx : (eval M A γ).Ob x) (v : M.B.Ob) : x ≠ .ob v := by
  cases A with
  | base => exact absurd rfl hA
  | sig A B => obtain ⟨_, _, rfl, _⟩ := hx; rintro ⟨⟩
  | fam F a => obtain ⟨_, _, _, rfl, _⟩ := hx; rintro ⟨⟩
  | id A a b => exact eval_hom_ne_ob A γ hx v

/-- The eta step is a section, for every pair type of the calculus. -/
private theorem eval_eta {C : SemCtx M} (hC : GoodCtx C) {A B : Ty S} {s : SemTm M}
    (hA : GoodTy C (eval M A)) (hB : GoodTy (C.ext (eval M A)) (eval M B))
    (hs : GoodTm C (.sig (eval M A) (eval M B)) s) :
    GoodTm C (.id (.sig (eval M A) (eval M B)) (.pair (.fst s) (.snd s)) s) (.eta s) := by
  by_cases h : A = .base ∧ B = .base
  · obtain ⟨rfl, rfl⟩ := h
    exact .eta_base hC hs
  · refine .congr_tm hC (fun γ hγ => ?_) (.eta_step hC hA hB hs)
    obtain ⟨y, z, e, hy, hz⟩ := hs.ob hγ
    have : (s γ).obj.turn = (s γ).obj.one := by
      rw [e]
      by_cases hA' : A = .base
      · have ne := eval_ob_ne_ob (fun hB' => h ⟨hA', hB'⟩) hz
        cases y <;> cases z <;> first | rfl | exact absurd rfl (ne _)
      · have ne := eval_ob_ne_ob hA' hy
        cases y <;> first | rfl | exact absurd rfl (ne _)
    exact TmAt.ext this (congrArg (fun x => fun _ => Val.one x) this)

/-- **Soundness.**  Every derivable judgement holds in every model that validates
the relations. -/
theorem Derivable.sound {R : Relations G} (hR : M.Validates R) {j : Judgement S}
    (h : Derivable R j) : Holds M j := by
  induction h with
  | nil => exact ⟨.nil, fun _ _ l => nomatch l⟩
  | @cons Γ A _ _ ih ih' =>
      refine ⟨ih'.1.ext ih'.2, fun i B l => ?_⟩
      cases l with
      | zero => rw [eval_wk_ty]; exact ⟨ih'.2.pull .wk, .var_zero⟩
      | succ l =>
          rw [eval_wk_ty]
          exact ⟨(ih.2 _ _ l).1.pull .wk, (ih.2 _ _ l).2.pull .wk⟩
  | base _ ih => exact ⟨ih.1, .base⟩
  | fam F _ ih => exact ⟨ih.1, .fam ih.1 F ih.2.2⟩
  | sig _ _ iA iB => exact ⟨iA.1, .sig iA.1 iA.2 iB.2⟩
  | id _ _ _ iA ia ib => exact ⟨iA.1, .id iA.1 iA.2 ia.2.2 ib.2.2⟩
  | var _ l ih => exact ⟨ih.1, ih.2 _ _ l⟩
  | vertex v _ ih => exact ⟨ih.1, .base, .vertex v⟩
  | @point _ _ v x _ ih => exact ⟨ih.1, .fam ih.1 _ (.vertex v), .point x⟩
  | @edge _ v w e _ ih =>
      exact ⟨ih.1, .id ih.1 .base (.vertex v) (.vertex w), .arrow _ (M.src_edge e) (M.tgt_edge e)⟩
  | @rel Γ v w p q _ r ih =>
      have hB := GoodTy.id ih.1 .base (.vertex v) (.vertex w)
      have hq := GoodTm.arrow (C := evalCtx M Γ) (M.arrow q) (M.src_arrow q) (M.tgt_arrow q)
      have hp := GoodTm.arrow (C := evalCtx M Γ) (M.arrow p) (M.src_arrow p) (M.tgt_arrow p)
      have e := hR v w p q r
      refine ⟨ih.1, ?_⟩
      simp only [eval, eval_quote]
      exact ⟨.id ih.1 hB hp hq, .step ih.1 hB hq (fun _ _ => by rw [e]) fun _ _ _ _ => rfl⟩
  | @over Γ F v w e x y _ o ih =>
      have hF := GoodTy.fam ih.1 F (.vertex w)
      have hy := GoodTm.point (C := evalCtx M Γ) y
      refine ⟨ih.1, ?_⟩
      simp only [eval, eval_over o]
      exact ⟨.id ih.1 hF hy hy, .step ih.1 hF hy (fun _ _ => rfl) fun _ _ _ _ => rfl⟩
  | @pair _ _ B _ _ _ _ _ _ iA iB ia ib =>
      have hB := fun γ => eval_inst (M := M) (γ := γ) B ia.2.2
      exact ⟨iA.1, .sig iA.1 iA.2 iB.2, .pair iA.1 iA.2 iB.2 ia.2.2 (ib.2.2.congr iA.1 hB)⟩
  | fst _ _ _ iA iB is => exact ⟨iA.1, iA.2, is.2.2.fst⟩
  | @snd Γ A B s _ _ _ iA iB is =>
      have hf : GoodTm (evalCtx M Γ) (eval M A) (eval M (.fst s)) := is.2.2.fst
      have hB := fun γ hγ => (eval_inst (M := M) (γ := γ) B hf hγ).symm
      exact ⟨iA.1, .congr iA.1 hB (iB.2.pull (.cons iA.1 .id hf)),
        .congr iA.1 hB (.snd iA.1 iA.2 iB.2 is.2.2)⟩
  | refl _ _ iA ia =>
      exact ⟨iA.1, .id iA.1 iA.2 ia.2.2 ia.2.2,
        .step iA.1 iA.2 ia.2.2 (fun _ _ => rfl) fun _ _ _ _ => rfl⟩
  | @J Γ A C a b d p _ _ _ _ _ _ iA ia ib ip iC id =>
      have hr : GoodTm (evalCtx M Γ) (.id (eval M A) (eval M a) (eval M a)) (eval M (.refl a)) :=
        .step iA.1 iA.2 ia.2.2 (fun _ _ => rfl) fun _ _ _ _ => rfl
      have hC := iC.2
      rw [evalCtx_pathCtx] at hC
      have hd := fun γ => eval_inst₂ (M := M) (γ := γ) C ia.2.2 hr
      have hb := fun γ hγ => (eval_inst₂ (M := M) (γ := γ) C ib.2.2 ip.2.2 hγ).symm
      have hs : GoodSub (evalCtx M Γ) _ (.cons (eval M p) (.cons (eval M b) (.id M))) :=
        .cons (T := .id (SemTy.pull (eval M A) (.wk M)) (SemTm.pull (eval M a) (.wk M)) (.var M 0))
          iA.1 (.cons iA.1 .id ib.2.2) ip.2.2
      exact ⟨iA.1, .congr iA.1 hb (hC.pull hs),
        .congr iA.1 hb (.J iA.1 iA.2 ia.2.2 ib.2.2 ip.2.2 rfl hC (id.2.2.congr iA.1 hd))⟩
  | @fstBeta _ _ B _ _ _ _ _ _ iA iB ia ib =>
      have hB := fun γ => eval_inst (M := M) (γ := γ) B ia.2.2
      have hs := GoodTm.pair iA.1 iA.2 iB.2 ia.2.2 (ib.2.2.congr iA.1 hB)
      exact ⟨iA.1, .id iA.1 iA.2 hs.fst ia.2.2,
        .step iA.1 iA.2 ia.2.2 (fun _ _ => rfl) fun _ _ _ _ => rfl⟩
  | @sndBeta Γ A B a b _ _ _ _ iA iB ia ib =>
      have hB := fun γ => eval_inst (M := M) (γ := γ) B ia.2.2
      have hb := ib.2.2.congr iA.1 hB
      have e : ∀ γ, (evalCtx M Γ).Ob γ → eval M (Tm.transport B (.fst (.pair a b)) a (.fstBeta a b)
          (.snd (.pair a b))) γ = eval M b γ := fun γ hγ => by
        refine TmAt.ext ?_ rfl
        rw [eval_transport]
        have := iB.2.tr_one (γ := DependentPath.cons (eval M a γ).obj γ) ⟨hγ, ia.2.2.ob hγ⟩
          (hb.ob hγ)
        rwa [Env.one_cons] at this
      exact ⟨iA.1, .id iA.1 ib.2.1 (.congr_tm iA.1 e ib.2.2) ib.2.2,
        .step iA.1 ib.2.1 ib.2.2 (fun γ hγ => congrArg _ (e γ hγ)) fun _ _ _ _ => rfl⟩
  | pairEta _ _ _ iA iB is => exact ⟨iA.1, .id iA.1 (.sig iA.1 iA.2 iB.2)
      (.pair iA.1 iA.2 iB.2 is.2.2.fst (.snd iA.1 iA.2 iB.2 is.2.2)) is.2.2,
      eval_eta iA.1 iA.2 iB.2 is.2.2⟩
  | @jBeta Γ A C a d _ _ _ _ iA ia iC id =>
      have hr : GoodTm (evalCtx M Γ) (.id (eval M A) (eval M a) (eval M a)) (eval M (.refl a)) :=
        .step iA.1 iA.2 ia.2.2 (fun _ _ => rfl) fun _ _ _ _ => rfl
      have hC := iC.2
      rw [evalCtx_pathCtx] at hC
      have hd := fun γ => eval_inst₂ (M := M) (γ := γ) C ia.2.2 hr
      have hb := fun γ hγ => (hd γ hγ).symm
      have hd' := id.2.2.congr iA.1 hd
      have hs : GoodSub (evalCtx M Γ) _ (.cons (eval M (.refl a)) (.cons (eval M a) (.id M))) :=
        .cons (T := .id (SemTy.pull (eval M A) (.wk M)) (SemTm.pull (eval M a) (.wk M)) (.var M 0))
          iA.1 (.cons iA.1 .id ia.2.2) hr
      have hJ := GoodTm.J iA.1 iA.2 ia.2.2 ia.2.2 hr rfl hC hd'
      refine ⟨iA.1, .id iA.1 id.2.1 (.congr iA.1 hb hJ) id.2.2,
        .step iA.1 id.2.1 id.2.2 (fun γ hγ => ?_) fun _ _ _ _ => rfl⟩
      have := hC.tr_one (hs.ob hγ) (hd'.ob hγ)
      simp only [SemSub.cons, SemSub.id, Env.one_cons] at this
      exact this

end Sound

end ComputationalPaths.DependentPath
