/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.SplitModel
import ComputationalPaths.Path.TypeTheory.DependentPath.Typing
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseModel

/-!
# Soundness of the groupoid model

* `eval`: the denotation of a raw expression.  It is defined for all raw
  expressions, typed or not, so no derivation is interpreted twice.
* `eval_subst`: substitution is a change of environment.
* `Derivable.sound`: every derivable judgement holds in every model that validates
  the relations, with dependent functions, extensionality and the universe if the calculus
  has them.
* `eval_quote`: the term of a base path denotes its arrow.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G}

/-- What an expression of each kind denotes. -/
abbrev At (M : Model S) : Kind → Type (u + 1)
  | .ty => SemTy M
  | .tm => SemTm M

/-- An arrow of the base, as a constant path. -/
def SemTm.arrow {M : Model S} (p : M.B.Ar) : SemTm M := .const (Ar.ar p).toPt

/-- The denotation of a raw expression. -/
noncomputable def eval (M : Model S) : {k : Kind} → Exp S k → At M k
  | _, .base => SemTy.base M
  | _, .fam F a => SemTy.fam F (eval M a)
  | _, .sig A B => SemTy.sig (eval M A) (eval M B)
  | _, .id A a b => SemTy.id (eval M A) (eval M a) (eval M b)
  | _, .pi A B => SemTy.pi (eval M A) (eval M B)
  | _, .var i => SemTm.var M i
  | _, .vertex v => SemTm.const (.ob (M.vertex v))
  | _, .point x => SemTm.const (.el (M.pt x))
  | _, .edge e => SemTm.arrow (M.edge e)
  | _, .rel p _ => SemTm.step (SemTm.arrow (M.arrow p))
  | _, .over _ _ y => SemTm.step (SemTm.const (.el (M.pt y)))
  | _, .refl a => SemTm.step (eval M a)
  | _, .pair _ a b => SemTm.pair (eval M a) (eval M b)
  | _, .fst s => SemTm.fst (eval M s)
  | _, .snd s => SemTm.snd (eval M s)
  | _, .J C a d b p => SemTm.J (eval M C) (eval M a) (eval M d) (eval M b) (eval M p)
  | _, .fstBeta _ a _ => SemTm.step (eval M a)
  | _, .sndBeta _ _ b => SemTm.step (eval M b)
  | _, .pairEta _ _ s => SemTm.eta (eval M s)
  | _, .jBeta _ _ d => SemTm.step (eval M d)
  | _, .fnExtRefl _ _ f => SemTm.step (SemTm.step (eval M f))
  | _, .triangle _ _ _ h s => SemTm.triangle (eval M h) (eval M s)
  | _, .lam A B b => SemTm.lam (eval M A) (eval M B) (eval M b)
  | _, .app f a => SemTm.app (eval M f) (eval M a)
  | _, .lamBeta b a => SemTm.step (SemTm.pull (eval M b) (cons (eval M a) (SemTm.var M)))
  | _, .fnExt A B f f' h =>
      SemTm.fnExt (eval M A) (eval M B) (eval M f) (eval M f') (eval M h)
  | _, .fnExtBeta _ _ _ _ h a => SemTm.step (SemTm.app (eval M h) (eval M a))
  | _, .fnExtEta _ _ _ _ p => SemTm.step (eval M p)
  | _, .fnExtTriangle _ _ _ _ p a => SemTm.step (SemTm.step (SemTm.valueAt (eval M p) (eval M a)))
  | _, .fnExtReflTriangle _ _ f a =>
      SemTm.step (SemTm.step (SemTm.step (SemTm.app (eval M f) (eval M a))))
  | _, .univ => SemTy.univ M
  | _, .el a => SemTy.mem (eval M a)
  | _, .code A => SemTm.code (eval M A)
  | _, .pack A a => SemTm.pack (eval M A) (eval M a)
  | _, .unpack A x => SemTm.unpack (eval M A) (eval M x)
  | _, .unpackPack _ a => SemTm.step (eval M a)
  | _, .packUnpack _ x => SemTm.step (eval M x)
  | _, .codeTriangle A x => SemTm.step (SemTm.step (SemTm.unpack (eval M A) (eval M x)))
  | _, .ua a b f _ _ _ => SemTm.ua (eval M a) (eval M b) (eval M f)
  | _, .uaBeta _ _ f _ _ _ x => SemTm.step (SemTm.app (eval M f) (eval M x))
  | _, .isSet _ q => SemTm.step (eval M q)
  | _, .nat => SemTy.nat M
  | _, .zero => SemTm.const (.num 0)
  | _, .succ n => SemTm.succ (eval M n)
  | _, .natRec _ z s n => SemTm.natRec (eval M z) (eval M s) (eval M n)
  | _, .zeroBeta _ z _ => SemTm.step (eval M z)
  | _, .succBeta _ z s n => SemTm.step (SemTm.pull (eval M s)
      (cons (SemTm.natRec (eval M z) (eval M s) (eval M n)) (cons (eval M n) (SemTm.var M))))
  | _, .split _ _ _ c s => SemTm.split (eval M c) (eval M s)
  | _, .splitBeta _ _ _ c a b => SemTm.step (SemTm.pull (eval M c)
      (cons (eval M b) (cons (eval M a) (SemTm.var M))))

/-! ## Change of environment -/

section Pull

variable {M : Model S} (σ : SemSub M) {A B : SemTy M}

private theorem piOb_pull {γ : Env M} {f : Pt M} :
    PiOb (A.pull σ) (B.pull σ.up) γ f ↔ PiOb A B (σ.ob γ) f := by
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ <;>
    refine ⟨h₁, fun h => ?_, h₃, fun h => ?_, h₅, h₆, fun h h' e => (h₇ h h' e).trans ?_⟩
  · have := h₂ h; simpa only [SemTy.pull, SemSub.up_ob] using this
  · have := h₄ h; simp only [SemTy.pull, SemSub.up_hom] at this; exact this
  · simp only [SemTy.pull, SemTy.mul, SemSub.up_hom]; rfl
  · have := h₂ h; simpa only [SemTy.pull, SemSub.up_ob] using this
  · have := h₄ h; simp only [SemTy.pull, SemSub.up_hom]; exact this
  · simp only [SemTy.pull, SemTy.mul, SemSub.up_hom]; rfl

private theorem piHom_pull {g : EHom M} {α : Arrow M} :
    PiHom (A.pull σ) (B.pull σ.up) g α ↔ PiHom A B (σ.hom g) α := by
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  · refine ⟨(piOb_pull σ).1 h₁, (piOb_pull σ).1 h₂, h₃, fun h => ?_, h₅,
      fun h h' e => (h₆ h h' e).trans ?_, fun h h' e => (h₇ h h' e).trans ?_⟩
    · have := h₄ h; simp only [SemTy.pull, SemSub.up_hom] at this; exact this
    · simp only [SemTy.pull, SemTy.mul, SemSub.up_hom]; rfl
    · simp only [SemTy.pull, SemTy.mul, SemSub.up_hom]; rfl
  · refine ⟨(piOb_pull σ).2 h₁, (piOb_pull σ).2 h₂, h₃, fun h => ?_, h₅,
      fun h h' e => (h₆ h h' e).trans ?_, fun h h' e => (h₇ h h' e).trans ?_⟩
    · have := h₄ h; simp only [SemTy.pull, SemSub.up_hom]; exact this
    · simp only [SemTy.pull, SemTy.mul, SemSub.up_hom]; rfl
    · simp only [SemTy.pull, SemTy.mul, SemSub.up_hom]; rfl

private theorem sig_pull : SemTy.sig (A.pull σ) (B.pull σ.up) = (SemTy.sig A B).pull σ := by
  refine SemTy.ext rfl ?_ ?_ ?_
  · funext γ x; simp only [SemTy.sig, SemTy.pull, SemSub.up_ob]
  · funext g r; simp only [SemTy.sig, SemTy.pull, SemSub.up_hom]
  · funext g h r s; simp only [SemTy.sig, SemTy.pull, SemSub.up_hom]

private theorem pi_pull : SemTy.pi (A.pull σ) (B.pull σ.up) = (SemTy.pi A B).pull σ := by
  refine SemTy.ext rfl ?_ ?_ ?_
  · funext γ f; exact propext (piOb_pull σ)
  · funext g α; exact propext (piHom_pull σ)
  · funext g h α β
    refine congrArg (Ar.fn A.sk B.sk) (funext fun t => ?_)
    simp only [piMulAt, SemTy.pull, SemSub.up_hom]; rfl

private theorem lam_pull {b : SemTm M} : SemTm.lam (A.pull σ) (B.pull σ.up) (b.pull σ.up) =
    (SemTm.lam A B b).pull σ := by
  refine SemTm.ext ?_ ?_
  · funext γ; simp only [SemTm.lam, SemTy.pull, SemTm.pull, SemSub.up_hom, SemSub.up_ob]; rfl
  · funext g; simp only [SemTm.lam, SemTy.pull, SemTm.pull, SemSub.up_hom]; rfl

private theorem fnExt_pull {f f' h : SemTm M} :
    SemTm.fnExt (A.pull σ) (B.pull σ.up) (f.pull σ) (f'.pull σ) (h.pull σ) =
      (SemTm.fnExt A B f f' h).pull σ := by
  have e : ∀ (x : Pt M) (γ : Env M), σ.up.hom (Env.cons x γ).one = (Env.cons x (σ.ob γ)).one :=
    fun x γ => σ.up_hom (.one x) γ.one
  refine SemTm.ext ?_ ?_
  · funext γ
    simp only [SemTm.fnExt, SemTm.ofPath, SemTy.pull, SemTm.pull, SemSub.up_hom, e]; rfl
  · funext g
    simp only [SemTm.fnExt, SemTm.ofPath, SemTy.pull, SemTm.pull, SemSub.up_hom, e]; rfl

private theorem J_pull {T : SemTy M} {a d b p : SemTm M} :
    SemTm.J (T.pull σ.up.up) (a.pull σ) (d.pull σ) (b.pull σ) (p.pull σ) =
      (SemTm.J T a d b p).pull σ := by
  have e : ∀ γ, σ.up.up.hom (pathHom (a.pull σ) (b.pull σ) (p.pull σ) γ) =
      pathHom a b p (σ.ob γ) := fun γ => by
    unfold pathHom; rw [SemSub.up_hom, SemSub.up_hom]; rfl
  have e' : ∀ b p g, σ.up.up.hom (endHom (b.pull σ) (p.pull σ) g) = endHom b p (σ.hom g) :=
    fun b p γ => by unfold endHom; rw [SemSub.up_hom, SemSub.up_hom]; rfl
  have l : ∀ γ x, (T.pull σ.up.up).lift (pathHom (a.pull σ) (b.pull σ) (p.pull σ) γ) x =
      T.lift (pathHom a b p (σ.ob γ)) x := fun γ x => by rw [← e γ]; rfl
  refine SemTm.ext ?_ ?_
  · funext γ; exact congrArg Arrow.tgt (l γ _)
  · funext g
    simp only [SemTm.J, l]
    refine congrArg Classical.epsilon (funext fun x => ?_)
    simp only [SemTy.pull, SemTy.mul, e, e']
    rw [show endHom (a.pull σ) (.step (a.pull σ)) g =
      endHom (a.pull σ) ((SemTm.step a).pull σ) g from rfl, e']
    rfl

private theorem triangle_pull {h s : SemTm M} :
    SemTm.triangle (h.pull σ.up.up) (s.pull σ) = (SemTm.triangle h s).pull σ := by
  refine SemTm.ext ?_ ?_ <;> funext γ <;>
    simp only [SemTm.triangle, SemTm.ofPath, SemTm.pull, SemSub.up_ob]
  all_goals rfl

end Pull

/-! ## Substitution -/

section Subst

variable {M : Model S}

/-- Change the environment, for either kind. -/
def pullAt (σ : SemSub M) : {k : Kind} → At M k → At M k
  | .ty, T => SemTy.pull T σ
  | .tm, t => SemTm.pull t σ

/-- The semantic substitution of a syntactic one. -/
noncomputable def semSub (M : Model S) (σ : Nat → Tm S) : SemSub M := fun i => eval M (σ i)

private theorem eval_subst_aux {k : Kind} (t : Exp S k) (P : (Nat → Tm S) → Prop)
    (hP : ∀ σ, P σ → P (lift σ))
    (hwk : ∀ σ, P σ → ∀ i, eval M (σ i).wk = (eval M (σ i) : SemTm M).wk) :
    ∀ σ, P σ → eval M (t.subst σ) = pullAt (semSub M σ) (eval M t) := by
  have up : ∀ σ, P σ → semSub M (lift σ) = (semSub M σ).up := by
    intro σ hσ; funext i
    cases i with
    | zero => rfl
    | succ i => exact hwk σ hσ i
  induction t with
  | base => intros; rfl
  | vertex => intros; rfl
  | point => intros; rfl
  | edge => intros; rfl
  | rel => intros; rfl
  | over => intros; rfl
  | var i => intros; rfl
  | fam F a ih => intro σ hσ; simp only [Exp.subst, eval, ih σ hσ]; rfl
  | id A a b iA ia ib => intro σ hσ; simp only [Exp.subst, eval, iA σ hσ, ia σ hσ, ib σ hσ]; rfl
  | sig A B iA iB =>
      intro σ hσ
      simp only [Exp.subst, eval, iA σ hσ, iB _ (hP σ hσ), up σ hσ]
      exact sig_pull _
  | pi A B iA iB =>
      intro σ hσ
      simp only [Exp.subst, eval, iA σ hσ, iB _ (hP σ hσ), up σ hσ]
      exact pi_pull _
  | refl a ih => intro σ hσ; simp only [Exp.subst, eval, ih σ hσ]; rfl
  | pair B a b _ ia ib => intro σ hσ; simp only [Exp.subst, eval, ia σ hσ, ib σ hσ]; rfl
  | fst s ih => intro σ hσ; simp only [Exp.subst, eval, ih σ hσ]; rfl
  | snd s ih => intro σ hσ; simp only [Exp.subst, eval, ih σ hσ]; rfl
  | J C a d b p iC ia id ib ip =>
      intro σ hσ
      simp only [Exp.subst, eval, ia σ hσ, id σ hσ, ib σ hσ, ip σ hσ, iC _ (hP _ (hP σ hσ)),
        up _ (hP σ hσ), up σ hσ]
      exact J_pull _
  | fstBeta B a b _ ia _ => intro σ hσ; simp only [Exp.subst, eval, ia σ hσ]; rfl
  | sndBeta B a b _ _ ib => intro σ hσ; simp only [Exp.subst, eval, ib σ hσ]; rfl
  | pairEta _ _ s _ _ ih => intro σ hσ; simp only [Exp.subst, eval, ih σ hσ]; rfl
  | jBeta C a d _ _ id => intro σ hσ; simp only [Exp.subst, eval, id σ hσ]; rfl
  | fnExtRefl A B f _ _ ih => intro σ hσ; simp only [Exp.subst, eval, ih σ hσ]; rfl
  | triangle A X B h s _ _ _ ih is =>
      intro σ hσ
      simp only [Exp.subst, eval, is σ hσ, ih _ (hP _ (hP σ hσ)), up _ (hP σ hσ), up σ hσ]
      exact triangle_pull _
  | lam A B b iA iB ib =>
      intro σ hσ
      simp only [Exp.subst, eval, iA σ hσ, iB _ (hP σ hσ), ib _ (hP σ hσ), up σ hσ]
      exact lam_pull _
  | app f a ih ia => intro σ hσ; simp only [Exp.subst, eval, ih σ hσ, ia σ hσ]; rfl
  | lamBeta b a ib ia =>
      intro σ hσ
      simp only [Exp.subst, eval, ib _ (hP σ hσ), ia σ hσ, up σ hσ]
      have e : ∀ g, SemSub.hom (semSub M σ).up (SemSub.hom (cons
          (pullAt (semSub M σ) (eval M a)) (SemTm.var M)) g) =
          SemSub.hom (cons (eval M a) (SemTm.var M)) ((semSub M σ).hom g) := by
        intro g
        refine EHom.ext (Env.ext ?_ ?_) (Env.ext ?_ ?_) ?_ <;> funext i <;> cases i <;> rfl
      refine SemTm.ext ?_ ?_
      · funext γ; exact congrArg (fun k => ((eval M b : SemTm M).obj k.src).one.toPt) (e γ.one)
      · funext g
        exact congrArg (fun k => ((eval M b : SemTm M).obj k.tgt).one.toPt.one) (e g)
  | fnExt A B f f' h iA iB ih ih' ip =>
      intro σ hσ
      simp only [Exp.subst, eval, iA σ hσ, iB _ (hP σ hσ), ih σ hσ, ih' σ hσ, ip σ hσ, up σ hσ]
      exact fnExt_pull _
  | fnExtBeta A B f f' h a _ _ _ _ ih ia =>
      intro σ hσ; simp only [Exp.subst, eval, ih σ hσ, ia σ hσ]; rfl
  | fnExtEta A B f f' p _ _ _ _ ip => intro σ hσ; simp only [Exp.subst, eval, ip σ hσ]; rfl
  | fnExtTriangle A B f f' p a _ _ _ _ ip ia =>
      intro σ hσ; simp only [Exp.subst, eval, ip σ hσ, ia σ hσ]; rfl
  | fnExtReflTriangle A B f a _ _ ih ia =>
      intro σ hσ; simp only [Exp.subst, eval, ih σ hσ, ia σ hσ]; rfl
  | univ => intros; rfl
  | el a ih => intro σ hσ; simp only [Exp.subst, eval, ih σ hσ]; rfl
  | code A ih => intro σ hσ; simp only [Exp.subst, eval, ih σ hσ]; rfl
  | pack A a iA ia => intro σ hσ; simp only [Exp.subst, eval, iA σ hσ, ia σ hσ]; rfl
  | unpack A x iA ix => intro σ hσ; simp only [Exp.subst, eval, iA σ hσ, ix σ hσ]; rfl
  | unpackPack A a _ ia => intro σ hσ; simp only [Exp.subst, eval, ia σ hσ]; rfl
  | packUnpack A x _ ix => intro σ hσ; simp only [Exp.subst, eval, ix σ hσ]; rfl
  | codeTriangle A x iA ix => intro σ hσ; simp only [Exp.subst, eval, iA σ hσ, ix σ hσ]; rfl
  | ua a b f g h h' ia ib ih =>
      intro σ hσ; simp only [Exp.subst, eval, ia σ hσ, ib σ hσ, ih σ hσ]; rfl
  | uaBeta a b f g h h' x _ _ ih _ _ _ ix =>
      intro σ hσ; simp only [Exp.subst, eval, ih σ hσ, ix σ hσ]; rfl
  | isSet p q _ iq => intro σ hσ; simp only [Exp.subst, eval, iq σ hσ]; rfl
  | nat => intros; rfl
  | zero => intros; rfl
  | succ n ih => intro σ hσ; simp only [Exp.subst, eval, ih σ hσ]; rfl
  | natRec C z s n _ iz is ih =>
      intro σ hσ
      simp only [Exp.subst, eval, iz σ hσ, ih σ hσ, is _ (hP _ (hP σ hσ)), up _ (hP σ hσ), up σ hσ]
      exact SemTm.natRec_pull _
  | zeroBeta C z s _ iz _ => intro σ hσ; simp only [Exp.subst, eval, iz σ hσ]; rfl
  | succBeta C z s n _ iz is ih =>
      intro σ hσ
      simp only [Exp.subst, eval, iz σ hσ, ih σ hσ, is _ (hP _ (hP σ hσ)), up _ (hP σ hσ), up σ hσ]
      exact congrArg SemTm.step (SemTm.succ_pull _)
  | split A B C c s _ _ _ ic is =>
      intro σ hσ
      simp only [Exp.subst, eval, is σ hσ, ic _ (hP _ (hP σ hσ)), up _ (hP σ hσ), up σ hσ]
      exact SemTm.split_pull _
  | splitBeta A B C c a b _ _ _ ic ia ib =>
      intro σ hσ
      simp only [Exp.subst, eval, ia σ hσ, ib σ hσ, ic _ (hP _ (hP σ hσ)), up _ (hP σ hσ),
        up σ hσ]
      exact congrArg SemTm.step (SemTm.pull_cons₂ _)

/-- Renaming is a change of environment. -/
theorem eval_ren {k : Kind} (t : Exp S k) (ρ : Nat → Nat) :
    eval M (t.ren ρ) = pullAt (fun i => SemTm.var M (ρ i)) (eval M t) := by
  rw [Exp.ren_eq_subst]
  refine eval_subst_aux t (fun σ => ∃ ρ : Nat → Nat, σ = fun i => .var (ρ i)) ?_ ?_ _ ⟨_, rfl⟩
  · rintro _ ⟨ρ, rfl⟩; exact ⟨_, Exp.lift_var_comp ρ⟩
  · rintro _ ⟨ρ, rfl⟩ i; rfl

theorem eval_wk_ty (A : Ty S) : eval M A.wk = (eval M A : SemTy M).wk := eval_ren A _

theorem eval_wk_tm (a : Tm S) : eval M a.wk = (eval M a : SemTm M).wk := eval_ren a _

/-- **Substitution is a change of environment.** -/
theorem eval_subst {k : Kind} (t : Exp S k) (σ : Nat → Tm S) :
    eval M (t.subst σ) = pullAt (semSub M σ) (eval M t) :=
  eval_subst_aux t (fun _ => True) (fun _ _ => trivial) (fun _ _ _ => eval_wk_tm _) σ trivial

private theorem semSub_inst (a : Tm S) :
    semSub M (inst a) = cons (eval M a) (SemTm.var M) := by
  funext i; cases i <;> rfl

private theorem semSub_inst₂ (b p : Tm S) :
    semSub M (inst₂ b p) = cons (eval M p) (cons (eval M b) (SemTm.var M)) := by
  funext i; rcases i with _ | _ | i <;> rfl

theorem eval_inst (B : Ty S) (a : Tm S) :
    eval M (B.subst (inst a)) = SemTy.pull (eval M B) (cons (eval M a) (.var M)) := by
  rw [eval_subst, semSub_inst]; rfl

theorem eval_inst_tm (b a : Tm S) :
    eval M (b.subst (inst a)) = SemTm.pull (eval M b) (cons (eval M a) (.var M)) := by
  rw [eval_subst, semSub_inst]; rfl

theorem eval_inst₂ (T : Ty S) (b p : Tm S) : eval M (T.subst (inst₂ b p)) =
    SemTy.pull (eval M T) (cons (eval M p) (cons (eval M b) (.var M))) := by
  rw [eval_subst, semSub_inst₂]; rfl

theorem eval_inst₂_tm (t b p : Tm S) : eval M (t.subst (inst₂ b p)) =
    SemTm.pull (eval M t) (cons (eval M p) (cons (eval M b) (.var M))) := by
  rw [eval_subst, semSub_inst₂]; rfl

theorem eval_atSucc (T : Ty S) : eval M T.atSucc = (eval M T : SemTy M).atSucc := by
  rw [Ty.atSucc, eval_subst]
  refine congrArg (SemTy.pull _) (funext fun i => ?_)
  cases i <;> rfl

theorem eval_atPair (T : Ty S) (B : Ty S) : eval M (T.atPair B) = (eval M T : SemTy M).atPair := by
  rw [Exp.atPair, eval_subst]
  refine congrArg (SemTy.pull _) (funext fun i => ?_)
  cases i <;> rfl

end Subst

/-! ## Path induction in the base and in families

Path operations on constant arrows of the base are constant again. -/

section Base

variable {M : Model S}

/-- An arrow of the base with its ends. -/
def Arrow.base (p : M.B.Ar) : Arrow M := ⟨.ob (M.B.src p), .ob (M.B.tgt p), .ar p⟩

theorem Arrow.base_one (x : M.B.Ob) : Arrow.base (M.B.one x) = .one (.ob x) := by
  rw [Arrow.base, M.B.src_one, M.B.tgt_one]; rfl

theorem GoodTm.arrow {C : SemCtx M} (hC : GoodCtx C) {v w : M.B.Ob} (p : M.B.Ar)
    (h : M.B.src p = v) (h' : M.B.tgt p = w) :
    GoodTm C (.id (.base M) (.const (.ob v)) (.const (.ob w))) (.arrow p) := by
  subst h h'
  refine .ofPath hC .base (fun _ => rfl) (fun _ => ⟨p, rfl⟩) fun _ => Arrow.ext rfl rfl ?_
  change Ar.mul (.ar (M.B.one _)) (.ar p) = Ar.mul (.ar p) (.ar (M.B.one _))
  rw [Ar.mul_ar (by simp), Ar.mul_ar (by simp), M.B.one_mul, M.B.mul_one]

/-- Path induction in a type without loops, at terms that do not depend on the
environment. -/
private theorem J_const {sk : Skel} {Ob : Env M → Pt M → Prop} {Rel : EHom M → Pt M → Pt M → Prop}
    {a d b p : SemTm M} {x y : Pt M} (hd : ∀ γ, d.obj γ = x)
    (hx : ∀ γ, Ob (pathHom a b p γ).src x) (hy : ∀ γ, Ob (pathHom a b p γ).tgt y)
    (hxy : ∀ γ, Rel (pathHom a b p γ) x y)
    (uniq : ∀ γ z, Ob (pathHom a b p γ).tgt z → Rel (pathHom a b p γ) x z → z = y)
    (hyy : ∀ g, Rel (endHom b p g) y y) :
    SemTm.J (.discrete sk Ob Rel) a d b p = .const y := by
  have l : ∀ γ, ((SemTy.discrete sk Ob Rel).lift (pathHom a b p γ) (d.obj γ)).tgt = y := by
    intro γ
    rw [hd]
    have : (SemTy.discrete sk Ob Rel).Hom (pathHom a b p γ)
        ((SemTy.discrete sk Ob Rel).lift (pathHom a b p γ) x) ∧
        ((SemTy.discrete sk Ob Rel).lift (pathHom a b p γ) x).src = x := by
      unfold SemTy.lift
      split
      · exact ⟨‹_›, rfl⟩
      · exact Classical.epsilon_spec (p := fun r => (SemTy.discrete sk Ob Rel).Hom _ r ∧ r.src = x)
          ⟨⟨x, y, y.one⟩, ⟨hx γ, hy γ, hxy γ, rfl⟩, rfl⟩
    refine uniq γ _ this.1.2.1 ?_
    have k := this.1.2.2.1
    rwa [this.2] at k
  refine SemTm.ext (funext l) (funext fun g => ?_)
  simp only [SemTm.J, l]
  have := Classical.epsilon_spec (p := fun z => (SemTy.discrete sk Ob Rel).Hom (endHom b p g)
    ⟨y, y, z⟩ ∧ (SemTy.discrete sk Ob Rel).mul (pathHom a b p g.src) (endHom b p g)
      ((SemTy.discrete sk Ob Rel).lift (pathHom a b p g.src) (d.obj g.src)) ⟨y, y, z⟩ =
      (SemTy.discrete sk Ob Rel).mul (endHom a (.step a) g) (pathHom a b p g.tgt) (d.hom g)
        ((SemTy.discrete sk Ob Rel).lift (pathHom a b p g.tgt) (d.obj g.tgt)))
    ⟨y.one, ⟨hy g.src, hy g.tgt, hyy g, rfl⟩, ?_⟩
  · exact this.1.2.2.2
  · have e : ∀ γ, ((SemTy.discrete sk Ob Rel).lift (pathHom a b p γ) (d.obj γ)).src =
        ((SemTy.discrete sk Ob Rel).lift (pathHom a b p γ) (d.obj γ)).src := fun _ => rfl
    refine Arrow.ext ?_ (l g.tgt).symm (congrArg Pt.one (l g.tgt).symm)
    change ((SemTy.discrete sk Ob Rel).lift (pathHom a b p g.src) (d.obj g.src)).src = d.obj g.src
    unfold SemTy.lift
    split
    · rfl
    · refine (Classical.epsilon_spec
        (p := fun r => (SemTy.discrete sk Ob Rel).Hom _ r ∧ r.src = _) ?_).2
      rw [hd]
      exact ⟨⟨x, y, y.one⟩, ⟨hx _, hy _, hxy _, rfl⟩, rfl⟩

/-- Path induction in the paths of the base: the result `r` satisfies `q ∘ r = d ∘ q'`,
where `q` and `q'` are the actions of the two ends. -/
theorem J_base {u v a d b p : SemTm M} {q q' s r : M.B.Ar}
    (hu : ∀ γ, u.hom (pathHom a b p γ) = .base q) (hv : ∀ γ, v.hom (pathHom a b p γ) = .base q')
    (hd : ∀ γ, d.obj γ = (Ar.ar s).toPt) (h₁ : M.B.src s = M.B.src q)
    (h₂ : M.B.tgt s = M.B.src q') (h₃ : M.B.tgt q = M.B.src r) (h₄ : M.B.tgt r = M.B.tgt q')
    (h : M.B.mul q r h₃ = M.B.mul s q' h₂)
    (hu' : ∀ g, u.hom (endHom b p g) = .one (.ob (M.B.src r)))
    (hv' : ∀ g, v.hom (endHom b p g) = .one (.ob (M.B.tgt r))) :
    SemTm.J (.id (.base M) u v) a d b p = .arrow r := by
  have us : ∀ γ, u.obj (pathHom a b p γ).src = .ob (M.B.src q) := fun γ =>
    congrArg Arrow.src (hu γ)
  have ut : ∀ γ, u.obj (pathHom a b p γ).tgt = .ob (M.B.tgt q) := fun γ =>
    congrArg Arrow.tgt (hu γ)
  have vs : ∀ γ, v.obj (pathHom a b p γ).src = .ob (M.B.src q') := fun γ =>
    congrArg Arrow.src (hv γ)
  have vt : ∀ γ, v.obj (pathHom a b p γ).tgt = .ob (M.B.tgt q') := fun γ =>
    congrArg Arrow.tgt (hv γ)
  refine J_const hd (fun γ => ⟨rfl, s, ?_⟩) (fun γ => ⟨rfl, r, ?_⟩) (fun γ => ?_)
    (fun γ z hz k => ?_) fun g => ?_
  · simp only [SemTm.path, us, vs, h₁, h₂]; rfl
  · simp only [SemTm.path, ut, vt, h₃, h₄]; rfl
  · refine Arrow.ext ((us γ).trans (us γ).symm) rfl ?_
    change Ar.mul (u.hom (pathHom a b p γ)).ar (.ar r) =
      Ar.mul (.ar s) (v.hom (pathHom a b p γ)).ar
    rw [hu, hv]
    exact (Ar.mul_ar h₃).trans ((congrArg Ar.ar h).trans (Ar.mul_ar h₂).symm)
  · obtain ⟨hz, r', e⟩ := hz
    have ez : z.toAr = .ar r' := congrArg Arrow.ar e
    have es : M.B.tgt q = M.B.src r' := Pt.ob_inj ((ut γ).symm.trans (congrArg Arrow.src e))
    have k : Ar.mul (u.hom (pathHom a b p γ)).ar z.toAr =
      Ar.mul (.ar s) (v.hom (pathHom a b p γ)).ar := congrArg Arrow.ar k
    rw [hu, hv, ez] at k
    have k : M.B.mul q r' es = M.B.mul s q' h₂ := Ar.ar_inj
      ((Ar.mul_ar es).symm.trans (k.trans (Ar.mul_ar h₂)))
    have et : M.B.tgt r' = M.B.tgt r := by
      rw [← Pt.toPt_toAr hz] at e
      exact Pt.ob_inj ((congrArg Arrow.tgt e).symm.trans ((vt γ).trans (congrArg Pt.ob h₄.symm)))
    have c := (GoodTy.base (C := .nil M)).cancel (g := (Env.nil M).one) (h := (Env.nil M).one)
      (r := .base q) (s := .base r') (s' := .base r) rfl rfl rfl ⟨q, rfl⟩ ⟨r', rfl⟩ ⟨r, rfl⟩
      (congrArg Pt.ob es) (congrArg Pt.ob h₃) (Arrow.ext rfl (congrArg Pt.ob et)
        ((Ar.mul_ar es).trans ((congrArg Ar.ar (k.trans h.symm)).trans (Ar.mul_ar h₃).symm)))
    rw [← Pt.toPt_toAr hz, ez]
    exact congrArg (fun r => (Arrow.ar r).toPt) c
  · have e₁ := hu' g
    have e₂ := hv' g
    refine Arrow.ext rfl rfl ?_
    change Ar.mul (u.hom (endHom b p g)).ar (.ar r) = Ar.mul (.ar r) (v.hom (endHom b p g)).ar
    rw [e₁, e₂]
    change Ar.mul (.ar (M.B.one _)) (.ar r) = Ar.mul (.ar r) (.ar (M.B.one _))
    rw [Ar.mul_ar (by simp), Ar.mul_ar (by simp), M.B.one_mul, M.B.mul_one]

/-- Transport in a family along an arrow of the base. -/
theorem J_fam {F : S.Sym} {a d b p : SemTm M} {q : M.B.Ar} {x : M.El}
    (ha : a = .const (.ob (M.B.src q))) (hb : b = .const (.ob (M.B.tgt q))) (hp : p = .arrow q)
    (hd : ∀ γ, d.obj γ = .el x) (hx : M.Fib F (M.B.src q) x) :
    SemTm.J (.fam F (.var M 1)) a d b p = .const (.el (M.act q x)) := by
  subst ha hb hp
  exact J_const hd (fun γ => ⟨_, _, rfl, rfl, hx⟩) (fun γ => ⟨_, _, rfl, rfl, M.act_fib hx⟩)
    (fun γ => rfl) (fun γ z _ k => k.symm)
    fun g => congrArg Pt.el (M.act_one (M.act_fib hx))

/-- The inverse of a path that denotes an arrow. -/
theorem eval_symm_base {a b p : Tm S} {q : M.B.Ar} (ha : eval M a = .const (.ob (M.B.src q)))
    (hb : eval M b = .const (.ob (M.B.tgt q))) (hp : eval M p = .arrow q) :
    eval M (Tm.symm .base a b p) = SemTm.arrow (M.B.inv q) := by
  change SemTm.J (.id (.base M) (.var M 1) (eval M a.wk.wk)) (eval M a) (.step (eval M a))
    (eval M b) (eval M p) = _
  rw [eval_wk_tm, eval_wk_tm, ha, hb, hp]
  refine J_base (q := q) (q' := M.B.one (M.B.src q)) (s := M.B.one (M.B.src q))
    (fun γ => rfl) (fun γ => (Arrow.base_one _).symm) (fun γ => rfl) (by simp) (by simp) (by simp)
    (by simp) ?_ (fun g => ?_) fun g => ?_
  · rw [M.B.mul_inv, M.B.one_mul]
  · rw [M.B.src_inv]; rfl
  · rw [M.B.tgt_inv]; rfl

/-- The composite of paths that denote arrows. -/
theorem eval_trans_base {a b c p q : Tm S} {r s : M.B.Ar} (h : M.B.tgt r = M.B.src s)
    (ha : eval M a = .const (.ob (M.B.src r))) (hb : eval M b = .const (.ob (M.B.src s)))
    (hc : eval M c = .const (.ob (M.B.tgt s))) (hp : eval M p = .arrow r)
    (hq : eval M q = .arrow s) :
    eval M (Tm.trans .base a b c p q) = SemTm.arrow (M.B.mul r s h) := by
  change SemTm.J (.id (.base M) (eval M a.wk.wk) (.var M 1)) (eval M b) (eval M p)
    (eval M c) (eval M q) = _
  rw [eval_wk_tm, eval_wk_tm, ha, hb, hc, hp, hq]
  refine J_base (q := M.B.one (M.B.src r)) (q' := s) (s := r)
    (fun γ => (Arrow.base_one _).symm) (fun γ => rfl) (fun γ => rfl) (by simp) h (by simp)
    (by simp) ?_ (fun g => ?_) fun g => ?_
  · rw [M.B.one_mul]
  · rw [M.B.src_mul]; rfl
  · rw [M.B.tgt_mul]; rfl

/-- **The term of a base path denotes its arrow.** -/
theorem eval_quote {v w : G.Vertex} (p : BasePath G v w) :
    eval M (quote S p) = SemTm.arrow (M.arrow p) := by
  have k : ∀ {v x}, x = M.vertex v → eval M (.vertex v : Tm S) = SemTm.const (.ob x) :=
    fun h => h ▸ rfl
  induction p with
  | edge e => rfl
  | refl v => rfl
  | symm p ih => exact eval_symm_base (k (M.src_arrow p)) (k (M.tgt_arrow p)) ih
  | trans p q ih ih' =>
      exact eval_trans_base _ (k (M.src_arrow p)) (k (M.src_arrow q)) (k (M.tgt_arrow q)) ih ih'

/-- The transport of a given point along a base path denotes the action of its arrow. -/
theorem eval_transport_point {F : S.Sym} {v w : G.Vertex} (p : BasePath G v w) (x : S.Pt F v) :
    eval M (Tm.transport (.fam F (.var 0)) (.vertex v) (.vertex w) (quote S p) (.point x)) =
      SemTm.const (.el (M.act (M.arrow p) (M.pt x))) :=
  J_fam (by rw [M.src_arrow]; rfl) (by rw [M.tgt_arrow]; rfl) (eval_quote p) (fun _ => rfl)
    (by rw [M.src_arrow]; exact M.pt_fib x)

end Base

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
  | ty Γ A => GoodCtx (evalCtx M Γ) ∧ GoodTy (evalCtx M Γ) (eval M A) ∧
      (A.HasCode → SemTy.Flat (evalCtx M Γ) (eval M A))
  | tm Γ a A => GoodCtx (evalCtx M Γ) ∧ GoodTy (evalCtx M Γ) (eval M A) ∧
      GoodTm (evalCtx M Γ) (eval M A) (eval M a)

variable {M}

/-- The types with few points by their form have few points in the model. -/
theorem eval_isSmall : ∀ {A : Ty S}, A.IsSmall → (eval M A : SemTy M).IsSmall
  | .base, _ => .base
  | .fam _ _, _ => .fam
  | .sig _ _, h => .sig (eval_isSmall h.1) (eval_isSmall h.2)
  | .id A _ _, h => .id (eval_isSmall (A := A) h)
  | .pi _ _, h => .pi (eval_isSmall h.1) (eval_isSmall h.2)
  | .el _, _ => .mem
  | .nat, _ => .nat

theorem evalCtx_pathCtx (Γ : Ctx S) (A : Ty S) (a : Tm S) :
    evalCtx M (pathCtx Γ A a) = motiveCtx (evalCtx M Γ) (eval M A) (eval M a) := by
  simp only [evalCtx, eval, eval_wk_ty, eval_wk_tm]

/-! ### The eta step

At a pair of base points the eta step may denote a loop, namely `M.turn`.  Only
the type `Σ base base` has such pairs, because no other type has their shape. -/

private theorem eval_sk {A : Ty S} (h : (eval M A : SemTy M).sk = .base) : A = .base := by
  cases A with
  | base => rfl
  | _ => cases h

private theorem eval_sk' {A : Ty S} (h : (eval M A : SemTy M).sk = .set) : A = .univ := by
  cases A with
  | univ => rfl
  | _ => cases h

/-- The arrows of every type of the calculus can bend. -/
private theorem eval_bends {C : SemCtx M} {B : Ty S} (hB : GoodTy C (eval M B)) :
    (eval M B : SemTy M).Bends C := by
  by_cases h : (eval M B : SemTy M).sk = .base
  · obtain rfl := eval_sk h; exact .base
  by_cases h' : (eval M B : SemTy M).sk = .set
  · obtain rfl := eval_sk' h'; exact .univ
  exact .of_ne hB h h'

/-- The eta step is a section, for every pair type of the calculus. -/
private theorem eval_eta {C : SemCtx M} (hC : GoodCtx C) {A B : Ty S} {s : SemTm M}
    (hA : GoodTy C (eval M A)) (hB : GoodTy (C.ext (eval M A)) (eval M B))
    (hs : GoodTm C (.sig (eval M A) (eval M B)) s) :
    GoodTm C (.id (.sig (eval M A) (eval M B)) (.pair (.fst s) (.snd s)) s) (.eta s) := by
  by_cases h : (eval M A : SemTy M).sk = .base ∧ (eval M B : SemTy M).sk = .base
  · obtain rfl := eval_sk h.1
    obtain rfl := eval_sk h.2
    exact .eta_base hC hs
  by_cases h' : (eval M A : SemTy M).sk = .set ∧ (eval M B : SemTy M).sk = .set
  · obtain rfl := eval_sk' h'.1
    obtain rfl := eval_sk' h'.2
    exact .eta_univ hC hs
  · have e : ∀ {γ}, C.Ob γ → (s.obj γ).turn = (s.obj γ).one := fun hγ =>
      Pt.turn_of_ne h h' (hs.ob hγ).1
    refine .congr hC (.eta_step hC hA hB hs) fun {g} hg => ?_
    simp only [SemTm.hom, SemTm.eta, SemTm.step, SemTm.ofPath, e (hC.src hg), e (hC.tgt hg)]

/-! ### The triangle

Without turns, every computation step denotes an identity path.  So do the paths
that `map`, `symm` and `trans` build from such steps. -/

/-- `u` denotes the identity arrow of `x` at the identity arrow of `γ`. -/
private def Unit₁ (M : Model S) (u : Tm S) (γ : Env M) (x : Pt M) : Prop :=
  (eval M u : SemTm M).hom γ.one = .one x

private theorem Unit₁.obj {u : Tm S} {γ : Env M} {x : Pt M} (h : Unit₁ M u γ x) :
    (eval M u : SemTm M).obj γ = x := congrArg Arrow.src h

private theorem Unit₁.mk {u : Tm S} {γ : Env M} {x : Pt M} (h : (eval M u : SemTm M).obj γ = x)
    (h' : (eval M u : SemTm M).arr γ.one = x.one) : Unit₁ M u γ x := Arrow.ext h h h'

private theorem Unit₁.wk {u : Tm S} {γ : Env M} {x : Pt M} (h : Unit₁ M u γ x) (y : Pt M) :
    Unit₁ M u.wk (.cons y γ) x := by
  rw [Unit₁, eval_wk_tm]; exact h

private theorem Unit₁.subst {u : Tm S} {σ : Nat → Tm S} {γ δ : Env M} {x : Pt M}
    (hσ : ∀ i, (eval M (σ i) : SemTm M).hom γ.one = ⟨δ.pt i, δ.pt i, δ.id i⟩)
    (hu : Unit₁ M u δ x) : Unit₁ M (u.subst σ) γ x := by
  have e : (semSub M σ).ob γ = δ :=
    Env.ext (funext fun i => congrArg Arrow.src (hσ i)) (funext fun i => congrArg Arrow.ar (hσ i))
  have e' : (semSub M σ).hom γ.one = δ.one :=
    EHom.ext e e (funext fun i => congrArg Arrow.ar (hσ i))
  rw [Unit₁, eval_subst]
  change (eval M u : SemTm M).hom ((semSub M σ).hom γ.one) = _
  rw [e']; exact hu

private theorem Unit₁.var_zero (x : Pt M) (γ : Env M) : Unit₁ M (.var 0) (.cons x γ) x := rfl

private theorem Unit₁.var_one (x y : Pt M) (γ : Env M) :
    Unit₁ M (.var 1) (.cons y (.cons x γ)) x := rfl

private theorem Unit₁.inst₂ {a b : Tm S} {γ : Env M} {x y : Pt M} (ha : Unit₁ M a γ x)
    (hb : Unit₁ M b γ y) (i : Nat) : (eval M (DependentPath.inst₂ a b i) : SemTm M).hom γ.one =
      ⟨(Env.cons y (.cons x γ)).pt i, (Env.cons y (.cons x γ)).pt i,
        (Env.cons y (.cons x γ)).id i⟩ :=
  match i with
  | 0 => hb
  | 1 => ha
  | _ + 2 => rfl

section Step

variable {C : SemCtx M} {X : Ty S} (hX : GoodTy C (eval M X)) {γ : Env M} (hγ : C.Ob γ)
include hX hγ

/-- Path induction in an identity type, along an identity path. -/
private theorem J_id_obj {u v a d b p : Tm S} {x y : Pt M} (hy : (eval M X : SemTy M).Ob γ y)
    (ha : (eval M a : SemTm M).obj γ = x) (hb : (eval M b : SemTm M).obj γ = x)
    (hp : (eval M p : SemTm M).obj γ = x.one.toPt) (hu : Unit₁ M u (.cons x.one.toPt (.cons x γ)) y)
    (hv : Unit₁ M v (.cons x.one.toPt (.cons x γ)) y)
    (hd : (eval M d : SemTm M).obj γ = y.one.toPt) :
    (eval M (.J (.id X.wk.wk u v) a d b p) : SemTm M).obj γ = y.one.toPt := by
  have e : pathHom (eval M a) (eval M b) (eval M p) γ =
      (Env.cons x.one.toPt (.cons x γ)).one := by
    simp only [pathHom, SemTm.step, SemTm.ofPath, SemTm.path, ha, hb, hp]; rfl
  have hyy := hX.one hγ hy
  have k : (SemTy.id (eval M X : SemTy M).wk.wk (eval M u) (eval M v)).Hom
      (Env.cons x.one.toPt (.cons x γ)).one (.one y.one.toPt) := by
    have o : (SemTy.id (eval M X : SemTy M).wk.wk (eval M u) (eval M v)).Ob
        (Env.cons x.one.toPt (.cons x γ)) y.one.toPt := by
      refine ⟨congrArg Skel.id (hX.ob_sk hγ hy), ?_⟩
      change (eval M X : SemTy M).Hom γ.one _
      rw [SemTm.path, hu.obj, hv.obj]; exact hyy
    refine ⟨o, o, ?_, rfl⟩
    change SemTy.mul _ _ _ ((eval M u : SemTm M).hom (Env.cons _ (.cons _ _)).one)
      ⟨(eval M u : SemTm M).obj (.cons _ (.cons _ _)),
        (eval M v : SemTm M).obj (.cons _ (.cons _ _)), _⟩ = SemTy.mul _ _ _
      ⟨(eval M u : SemTm M).obj (.cons _ (.cons _ _)),
        (eval M v : SemTm M).obj (.cons _ (.cons _ _)), _⟩
      ((eval M v : SemTm M).hom (Env.cons _ (.cons _ _)).one)
    rw [hu, hv, hu.obj, hv.obj]; rfl
  change ((eval M (.id X.wk.wk u v) : SemTy M).lift (pathHom (eval M a) (eval M b) (eval M p) γ)
    ((eval M d : SemTm M).obj γ)).tgt = _
  simp only [eval, eval_wk_ty, e, hd]
  rw [SemTy.lift, if_pos k]; rfl

private theorem symm_obj {a b p : Tm S} {x : Pt M} (hx : (eval M X : SemTy M).Ob γ x)
    (ha : Unit₁ M a γ x) (hb : (eval M b : SemTm M).obj γ = x)
    (hp : (eval M p : SemTm M).obj γ = x.one.toPt) :
    (eval M (Tm.symm X a b p) : SemTm M).obj γ = x.one.toPt :=
  J_id_obj hX hγ hx ha.obj hb hp (.var_one _ _ _) ((ha.wk _).wk _)
    (congrArg (fun x => (Pt.one x).toPt) ha.obj)

private theorem trans_obj {a b c p q : Tm S} {x : Pt M} (hx : (eval M X : SemTy M).Ob γ x)
    (ha : Unit₁ M a γ x) (hb : (eval M b : SemTm M).obj γ = x)
    (hc : (eval M c : SemTm M).obj γ = x) (hp : (eval M p : SemTm M).obj γ = x.one.toPt)
    (hq : (eval M q : SemTm M).obj γ = x.one.toPt) :
    (eval M (Tm.trans X a b c p q) : SemTm M).obj γ = x.one.toPt :=
  J_id_obj hX hγ hx hb hc hq ((ha.wk _).wk _) (.var_one _ _ _) hp

private theorem map_obj {u a b p : Tm S} {x y : Pt M} (hy : (eval M X : SemTy M).Ob γ y)
    (ha : Unit₁ M a γ x) (hb : (eval M b : SemTm M).obj γ = x)
    (hp : (eval M p : SemTm M).obj γ = x.one.toPt)
    (hu : Unit₁ M u (.cons x.one.toPt (.cons x γ)) y) :
    (eval M (Tm.map X u a b p) : SemTm M).obj γ = y.one.toPt := by
  have hr : Unit₁ M (.refl a) γ x.one.toPt :=
    .mk (congrArg (fun x => (Pt.one x).toPt) ha.obj)
      (congrArg (fun x => (Pt.one x).toPt.one) ha.obj)
  have h₀ := Unit₁.subst (ha.inst₂ hr) hu
  exact J_id_obj hX hγ hy ha.obj hb hp ((h₀.wk _).wk _) hu
    (congrArg (fun x => (Pt.one x).toPt) h₀.obj)

end Step

/-- `z` is a point of `T` at `γ`, and its identity arrow is an identity. -/
private def Neutral (T : SemTy M) (γ : Env M) (z : Pt M) : Prop :=
  T.Hom γ.one (.one z) ∧ ∀ r, T.Hom γ.one r → r.src = z → T.mul γ.one γ.one (.one z) r = r

private theorem Neutral.pull {T : SemTy M} {σ : SemSub M} {γ δ : Env M} {z : Pt M}
    (h : σ.hom γ.one = δ.one) (hz : Neutral T δ z) : Neutral (T.pull σ) γ z := by
  unfold Neutral
  simp only [SemTy.pull, SemTy.mul, h]; exact hz

/-- Transport along an identity path. -/
private theorem Unit₁.transport {B : Ty S} {a b p w : Tm S} {γ : Env M} {y z : Pt M}
    (hB : Neutral (eval M B) (.cons y γ) z) (ha : Unit₁ M a γ y) (hb : Unit₁ M b γ y)
    (hp : Unit₁ M p γ y.one.toPt) (hw : Unit₁ M w γ z) :
    Unit₁ M (Tm.transport B a b p w) γ z := by
  have eP : pathHom (eval M a) (eval M b) (eval M p) γ =
      (Env.cons y.one.toPt (.cons y γ)).one := by
    simp only [pathHom, SemTm.step, SemTm.ofPath, SemTm.path, ha.obj, hb.obj, hp.obj]; rfl
  have eB : endHom (eval M b) (eval M p) γ.one = (Env.cons y.one.toPt (.cons y γ)).one := by
    unfold endHom; rw [show SemTm.hom (eval M b) _ = _ from hb,
      show SemTm.hom (eval M p) _ = _ from hp]; rfl
  have eA : endHom (eval M a) (.step (eval M a)) γ.one =
      (Env.cons y.one.toPt (.cons y γ)).one := by
    have h : (SemTm.step (eval M a)).hom γ.one = .one y.one.toPt := by
      have := ha.obj
      simp only [SemTm.hom, SemTm.step, SemTm.ofPath, Env.one, this]; rfl
    unfold endHom; rw [show SemTm.hom (eval M a) _ = _ from ha, h]; rfl
  have l : (eval M B : SemTy M).wk.lift (pathHom (eval M a) (eval M b) (eval M p) γ)
      ((eval M w : SemTm M).obj γ) = .one z := by
    rw [eP, hw.obj, SemTy.lift]; exact if_pos hB.1
  have o : (eval M (Tm.transport B a b p w) : SemTm M).obj γ = z := by
    simp only [Tm.transport, eval, eval_wk_ty]
    exact congrArg Arrow.tgt l
  refine .mk o ?_
  simp only [Tm.transport, eval, eval_wk_ty]
  have E := Classical.epsilon_spec (p := fun x =>
    (eval M B : SemTy M).wk.Hom (Env.cons y.one.toPt (.cons y γ)).one ⟨z, z, x⟩ ∧
      (eval M B : SemTy M).wk.mul (Env.cons y.one.toPt (.cons y γ)).one
        (Env.cons y.one.toPt (.cons y γ)).one (.one z) ⟨z, z, x⟩ =
      (eval M B : SemTy M).wk.mul (Env.cons y.one.toPt (.cons y γ)).one
        (Env.cons y.one.toPt (.cons y γ)).one (.one z) (.one z)) ⟨z.one, hB.1, rfl⟩
  have k := (hB.2 _ E.1 rfl).symm.trans (E.2.trans (hB.2 _ hB.1 rfl))
  refine Eq.trans (congrArg Classical.epsilon (funext fun x => ?_)) (congrArg Arrow.ar k)
  change ((eval M B : SemTy M).wk.Hom _ ⟨Arrow.tgt (SemTy.lift _ (pathHom _ _ _ γ) _),
    Arrow.tgt (SemTy.lift _ (pathHom _ _ _ γ) _), x⟩ ∧
    SemTy.mul _ (pathHom _ _ _ γ) _ (SemTy.lift _ (pathHom _ _ _ γ) _)
      ⟨Arrow.tgt (SemTy.lift _ (pathHom _ _ _ γ) _),
        Arrow.tgt (SemTy.lift _ (pathHom _ _ _ γ) _), x⟩ =
    SemTy.mul _ _ (pathHom _ _ _ γ) _ (SemTy.lift _ (pathHom _ _ _ γ) _)) = _
  have l' : ∀ δ : Env M, δ = γ → (eval M B : SemTy M).wk.lift
      (pathHom (eval M a) (eval M b) (eval M p) γ) ((eval M w : SemTm M).obj δ) = .one z :=
    fun _ h => h ▸ l
  rw [l' γ.one.src rfl, l' γ.one.tgt rfl, eP, eB, eA,
    show SemTm.hom (eval M w) γ.one = _ from hw]; rfl

section Triangle

variable {C : SemCtx M} {X : Ty S} (hX : GoodTy C (eval M X)) {γ : Env M} (hγ : C.Ob γ)
include hX hγ

private theorem map₂_obj {B : Ty S} {h a a' p z z' q : Tm S} {v w x : Pt M}
    (hx : (eval M X : SemTy M).Ob γ x) (hh : Unit₁ M h (.cons w (.cons v γ)) x)
    (ha : Unit₁ M a γ v) (ha' : Unit₁ M a' γ v)
    (hz : Unit₁ M z γ w) (hz' : Unit₁ M z' γ w) (hp : Unit₁ M p γ v.one.toPt)
    (hq : Unit₁ M q γ w.one.toPt) (hB : Neutral (eval M B) (.cons v γ) w) :
    (eval M (Tm.map₂ X B h a a' p z z' q) : SemTm M).obj γ = x.one.toPt := by
  have hr : ∀ {a : Tm S} {γ : Env M} {v : Pt M}, Unit₁ M a γ v →
      Unit₁ M (.refl a) γ v.one.toPt := fun ha =>
    .mk (congrArg (fun x => (Pt.one x).toPt) ha.obj)
      (congrArg (fun x => (Pt.one x).toPt.one) ha.obj)
  have t₀ := Unit₁.transport hB ha ha (hr ha) hz
  have t₁ := Unit₁.transport hB ha ha' hp hz
  have at' : ∀ {b c : Tm S}, Unit₁ M b γ v → Unit₁ M c γ w → Unit₁ M (Tm.at₂ h b c) γ x :=
    fun hb hc => .subst (hb.inst₂ hc) hh
  have on : ∀ {b : Tm S}, Unit₁ M b γ v →
      Unit₁ M (Tm.onSnd h b) (.cons w.one.toPt (.cons w γ)) x :=
    fun hb => .subst (δ := .cons w (.cons v γ)) (fun
      | 0 => rfl
      | 1 => (hb.wk _).wk _
      | i + 2 => rfl) hh
  have hB' : ∀ c c' : Pt M, Neutral (eval M ((B.ren (liftRen Nat.succ)).ren (liftRen Nat.succ)))
      (.cons v (.cons c (.cons c' γ))) w := by
    intro c c'
    rw [eval_ren, eval_ren]
    refine .pull (δ := .cons v (.cons c' γ)) ?_ (.pull (δ := .cons v γ) ?_ hB)
    · refine EHom.ext (Env.ext ?_ ?_) (Env.ext ?_ ?_) ?_ <;> funext i <;> cases i <;> rfl
    · refine EHom.ext (Env.ext ?_ ?_) (Env.ext ?_ ?_) ?_ <;> funext i <;> cases i <;> rfl
  have on' : Unit₁ M (Tm.onFst B h a z) (.cons v.one.toPt (.cons v γ)) x :=
    .subst (δ := .cons w (.cons v γ)) (fun
      | 0 => Unit₁.transport (hB' _ _) ((ha.wk _).wk _) rfl rfl ((hz.wk _).wk _)
      | 1 => rfl
      | i + 2 => rfl) hh
  exact trans_obj hX hγ hx (at' ha hz) (at' ha t₀).obj (at' ha' hz').obj
    (symm_obj hX hγ hx (at' ha t₀) (at' ha hz).obj
      (map_obj hX hγ hx t₀ hz.obj (congrArg (fun x => (Pt.one x).toPt) hz.obj) (on ha)))
    (trans_obj hX hγ hx (at' ha t₀) (at' ha' t₁).obj (at' ha' hz').obj
      (map_obj hX hγ hx ha ha'.obj hp.obj on')
      (map_obj hX hγ hx t₁ hz'.obj hq.obj (on ha')))

/-- Both computations denote the identity path at the value of `h`. -/
private theorem obs_obj (hC : GoodCtx C) (ht : S.Triangle) {A : SemTy M} {A' B : Ty S} {h s : Tm S}
    (hA : GoodTy C A) (hB : GoodTy (C.ext A) (eval M B))
    (hs : GoodTm C (.sig A (eval M B)) (eval M s))
    (hh : GoodTm ((C.ext A).ext (eval M B)) (eval M X.wk.wk) (eval M h)) :
    let x := (eval M h : SemTm M).obj
      (.cons ((eval M s : SemTm M).obj γ).snd (.cons ((eval M s : SemTm M).obj γ).fst γ))
    (eval M (Tm.obsEta A' X B h s) : SemTm M).obj γ = x.one.toPt ∧
      (eval M (Tm.obsBeta X B h s) : SemTm M).obj γ = x.one.toPt := by
  obtain ⟨sk, hy, hz⟩ := hs.ob hγ
  have e₀ := hs.hom_one hγ
  generalize ey : ((eval M s : SemTm M).obj γ).fst = y at hy hz ⊢
  generalize ez : ((eval M s : SemTm M).obj γ).snd = z at hz ⊢
  have e : (eval M s : SemTm M).obj γ = y.pair z := by rw [← Pt.pair_eta sk, ey, ez]
  have o : (C.ext A).Ob (.cons y γ) := ⟨_, _, rfl, hγ, hy⟩
  have o' : ((C.ext A).ext (eval M B)).Ob (.cons z (.cons y γ)) := ⟨_, _, rfl, o, hz⟩
  have ps : Unit₁ M s γ (y.pair z) := e₀.trans (congrArg Arrow.one e)
  have p₁ : Unit₁ M (.fst s) γ y := .mk ey (congrArg (fun r => Ar.fst (Arrow.ar r)) ps)
  have p₂ : Unit₁ M (.snd s) γ z := .mk ez (congrArg (fun r => Ar.snd (Arrow.ar r)) ps)
  have pe : Unit₁ M (Tm.eta B s) γ (y.pair z) :=
    .mk (congr2 Pt.pair p₁.obj p₂.obj)
      (congr2 Ar.pair (congrArg Arrow.ar p₁) (congrArg Arrow.ar p₂))
  have hu : Unit₁ M h (.cons z (.cons y γ)) _ := hh.hom_one o'
  have hx : (eval M X : SemTy M).Ob γ ((eval M h : SemTm M).obj (.cons z (.cons y γ))) := by
    have := hh.ob o'
    rwa [eval_wk_ty, eval_wk_ty] at this
  constructor
  · refine map_obj hX hγ hx pe ps.obj ?_ (.subst (δ := .cons z (.cons y γ)) (fun
      | 0 => rfl
      | 1 => rfl
      | i + 2 => rfl) hu)
    exact (congrArg Ar.toPt (Pt.turn_eq_one ht _)).trans (congrArg (fun x => (Pt.one x).toPt) e)
  · have st : ∀ {t : Tm S} {x}, Unit₁ M t γ x → (SemTm.step (eval M t)).hom γ.one =
        .one x.one.toPt := fun {t x} h => by
      have := h.obj
      simp only [SemTm.hom, SemTm.step, SemTm.ofPath, Env.one, this]; rfl
    exact map₂_obj hX hγ hx hu p₁ p₁ p₂ p₂ (st p₁) (st p₂)
      ⟨hB.one o hz, fun r hr k => k ▸ hB.one_mul (hC.ext hA |>.one o) hr⟩

end Triangle

/-- Transport along a path between two terms that denote the same: nothing changes. -/
theorem eval_transport_refl {C : SemCtx M} (hC : GoodCtx C) {A : SemTy M} (hA : GoodTy C A)
    {B : Ty S} (hB : GoodTy (C.ext A) (eval M B)) {a b p w : Tm S} (ha : GoodTm C A (eval M a))
    (hp : GoodTm C (.id A (eval M a) (eval M b)) (eval M p))
    (hw : GoodTm C ((eval M B : SemTy M).pull (cons (eval M a) (.var M))) (eval M w))
    (h : ∀ {g}, C.Hom g → (eval M b : SemTm M).hom g = (eval M a : SemTm M).hom g)
    (h' : ∀ {γ}, C.Ob γ → (eval M p : SemTm M).obj γ =
      ((eval M a : SemTm M).obj γ).one.toPt) {g : EHom M} (hg : C.Hom g) :
    (eval M (Tm.transport B a b p w) : SemTm M).hom g = (eval M w : SemTm M).hom g := by
  simp only [Tm.transport, eval, eval_wk_ty]
  exact J_refl (T := (eval M B : SemTy M).wk) hC hA ha hp hB.wk hw h h' hg

/-- The value of a path between functions at `a`: the value of the denoted arrow at `a`. -/
private theorem valueAt_arr {C : SemCtx M} (hC : GoodCtx C) {A B : Ty S}
    {f f' p a : Tm S} (hA : GoodTy C (eval M A)) (hB : GoodTy (C.ext (eval M A)) (eval M B))
    (hf : GoodTm C (.pi (eval M A) (eval M B)) (eval M f))
    (hp : GoodTm C (.id (.pi (eval M A) (eval M B)) (eval M f) (eval M f')) (eval M p))
    (ha : GoodTm C (eval M A) (eval M a)) {γ : Env M} (hγ : C.Ob γ) :
    ((eval M (Tm.valueAt B f f' p a) : SemTm M).obj γ).toAr =
      ((eval M p : SemTm M).obj γ).toAr.app (.one ((eval M a : SemTm M).obj γ)) := by
  have hP := GoodTy.pi hC hA hB
  have hX := hB.pull (.inst hC ha)
  let σ : SemSub M := fun i => .var M (i + 2)
  have hσ : GoodSub (motiveCtx C (.pi (eval M A) (eval M B)) (eval M f)) C σ :=
    ⟨fun h => GoodSub.wk.ob (GoodSub.wk.ob h), fun h => GoodSub.wk.hom (GoodSub.wk.hom h),
      fun _ _ _ => rfl⟩
  have hc := GoodCtx.motive hC hP hf
  have hA' := hA.pull hσ
  have hu : GoodTm (motiveCtx C (.pi (eval M A) (eval M B)) (eval M f))
      ((eval M B : SemTy M).pull (DependentPath.cons (eval M a) (.var M))).wk.wk
      (.app (.var M 1) (eval M a : SemTm M).wk.wk) := by
    have h := GoodTm.app hc hA' (hB.pull hσ.up) (f := .var M 1) (by
      rw [pi_pull]; exact (GoodTm.var_zero (T := .pi (eval M A) (eval M B))).wk) (ha.pull hσ)
    have e : ((eval M B : SemTy M).pull σ.up).pull (DependentPath.cons ((eval M a : SemTm M).pull σ)
        (.var M)) = ((eval M B : SemTy M).pull (DependentPath.cons (eval M a) (.var M))).wk.wk := by
      have o : ∀ γ : Env M, σ.up.ob (SemSub.ob (DependentPath.cons ((eval M a : SemTm M).pull σ)
          (.var M)) γ) = SemSub.ob (DependentPath.cons (eval M a) (.var M)) γ.tail.tail := by
        intro γ; refine Env.ext ?_ ?_ <;> funext i <;> cases i <;> rfl
      have h : ∀ g : EHom M, σ.up.hom (SemSub.hom (DependentPath.cons
          ((eval M a : SemTm M).pull σ) (.var M)) g) =
            SemSub.hom (DependentPath.cons (eval M a) (.var M)) g.tail.tail := by
        intro g; refine EHom.ext (o _) (o _) ?_; funext i; cases i <;> rfl
      refine SemTy.ext rfl ?_ ?_ ?_
      · funext γ x; exact congrArg (fun δ => (eval M B : SemTy M).Ob δ x) (o γ)
      · funext g r; exact congrArg (fun δ => (eval M B : SemTy M).Hom δ r) (h g)
      · funext g k r s
        exact congr2 (fun δ δ' => (eval M B : SemTy M).mulAr δ δ' r s) (h g) (h k)
    rw [e] at h; exact h
  have k := map_path hC hP hf hp hX (.app hC hA hB hf ha) hu hγ rfl
  have e : (eval M (Tm.valueAt B f f' p a) : SemTm M) =
      .J (.id ((eval M B : SemTy M).pull (DependentPath.cons (eval M a) (.var M))).wk.wk
        (SemTm.app (eval M f) (eval M a)).wk.wk (.app (.var M 1) (eval M a : SemTm M).wk.wk))
          (eval M f) (.step (.app (eval M f) (eval M a))) (eval M f') (eval M p) := by
    simp only [Tm.valueAt, Tm.map, eval, eval_wk_ty, eval_wk_tm, Exp.subst, Exp.wk_wk_inst₂,
      eval_inst]; rfl
  rw [e]
  refine k.trans ?_
  change Ar.app ((eval M p : SemTm M).obj γ).toAr ((eval M a : SemTm M).hom γ.one) = _
  rw [ha.hom_one hγ]

/-- The value of an extensionality path at `a` denotes `h a`. -/
private theorem value_obj {C : SemCtx M} (ht : S.ExtBeta ∨ S.ExtRefl) (hC : GoodCtx C) {A B : Ty S}
    {f f' h a : Tm S} (hA : GoodTy C (eval M A)) (hB : GoodTy (C.ext (eval M A)) (eval M B))
    (hf : GoodTm C (.pi (eval M A) (eval M B)) (eval M f))
    (hf' : GoodTm C (.pi (eval M A) (eval M B)) (eval M f'))
    (hh : GoodTm C (.pi (eval M A) (.id (eval M B) (.app (eval M f : SemTm M).wk (.var M 0))
      (.app (eval M f' : SemTm M).wk (.var M 0)))) (eval M h))
    (ha : GoodTm C (eval M A) (eval M a))
    (hv : GoodTm C (.id (eval M (B.subst (inst a))) (eval M (.app f a)) (eval M (.app f' a)))
      (eval M (Tm.valueAt B f f' (.fnExt A B f f' h) a)))
    (hv' : GoodTm C (.id (eval M (B.subst (inst a))) (eval M (.app f a)) (eval M (.app f' a)))
      (eval M (.app h a))) {γ : Env M} (hγ : C.Ob γ) :
    (eval M (Tm.valueAt B f f' (.fnExt A B f f' h) a) : SemTm M).obj γ =
      (eval M (.app h a) : SemTm M).obj γ := by
  have hE := GoodTm.fnExt hC hA hB (eval_bends hB) hf hf' hh
  have P : ∀ {γ x}, C.Ob γ → (eval M A : SemTy M).Ob γ x → (eval M B : SemTy M).Hom
      (Env.cons x γ).one ((eval M f : SemTm M).pathAt (eval M f') (eval M h) γ x) := by
    intro γ x hγ hx
    have := ((hh.ob hγ).ob hx).2
    rw [SemTm.pathAt, Arrow.bend]
    simp only [Ar.bend_eq_self ht]
    exact this
  have l := fnExt_one hC hA hB hf P hγ (ha.ob hγ)
  have s := (hv.ob hγ).1
  have s' := (hv'.ob hγ).1
  rw [← Pt.toPt_toAr s, ← Pt.toPt_toAr s']
  refine congrArg Ar.toPt ((valueAt_arr (p := .fnExt A B f f' h) hC hA hB hf hE ha hγ).trans ?_)
  exact l.trans (Ar.bend_eq_self ht _)

/-- The value of the family of the trivial paths. -/
private theorem reflFam_app {C : SemCtx M} {A B : Ty S} {f : Tm S} (hA : GoodTy C (eval M A))
    (hB : GoodTy (C.ext (eval M A)) (eval M B))
    (hf : GoodTm C (.pi (eval M A) (eval M B)) (eval M f))
    {γ : Env M} (hγ : C.Ob γ) {x : Pt M} (hx : (eval M A : SemTy M).Ob γ x) :
    ((eval M (Tm.reflFam A B f) : SemTm M).obj γ).app x =
      (((eval M f : SemTm M).obj γ).app x).one.toPt := by
  have k := hB.ob_sk ⟨_, _, rfl, hγ, hx⟩ ((hf.ob hγ).ob hx)
  simp only [Tm.reflFam, eval, eval_wk_tm]
  exact SemTm.lam_app_obj (hA.ob_sk hγ hx) hx (congrArg Skel.id k)

/-- Extensionality of the trivial family denotes the identity. -/
private theorem trivial_obj {C : SemCtx M} (ht : S.ExtBeta ∨ S.ExtRefl) (hC : GoodCtx C)
    {A B : Ty S} {f : Tm S} (hA : GoodTy C (eval M A)) (hB : GoodTy (C.ext (eval M A)) (eval M B))
    (hf : GoodTm C (.pi (eval M A) (eval M B)) (eval M f))
    (hv : GoodTm C (.id (.pi (eval M A) (eval M B)) (eval M f) (eval M f))
      (eval M (.fnExt A B f f (Tm.reflFam A B f))))
    (hv' : GoodTm C (.id (.pi (eval M A) (eval M B)) (eval M f) (eval M f)) (eval M (.refl f)))
    {γ : Env M} (hγ : C.Ob γ) :
    (eval M (.fnExt A B f f (Tm.reflFam A B f)) : SemTm M).obj γ =
      (eval M (.refl f) : SemTm M).obj γ := by
  refine fnExt_trivial hC hA hB hf hv hv' (fun {γ x} hγ hx => ?_) hγ
  rw [SemTm.pathAt, reflFam_app hA hB hf hγ hx]
  exact Arrow.ext rfl rfl (Ar.bend_eq_self ht _)

/-- The path that extensionality gives for the values of `p` denotes `p`. -/
private theorem fnExt_values_obj {C : SemCtx M} (ht : S.ExtBeta ∨ S.ExtRefl)
    (hC : GoodCtx C) {A B : Ty S} {f f' p : Tm S} (hA : GoodTy C (eval M A))
    (hB : GoodTy (C.ext (eval M A)) (eval M B))
    (hf : GoodTm C (.pi (eval M A) (eval M B)) (eval M f))
    (hp : GoodTm C (.id (.pi (eval M A) (eval M B)) (eval M f) (eval M f')) (eval M p))
    (hv : GoodTm (C.ext (eval M A)) (.id (eval M B) (.app (eval M f : SemTm M).wk (.var M 0))
      (.app (eval M f' : SemTm M).wk (.var M 0))) (eval M (Tm.valueVar B f f' p)))
    (hq : GoodTm C (.id (.pi (eval M A) (eval M B)) (eval M f) (eval M f'))
      (eval M (.fnExt A B f f' (Tm.values A B f f' p)))) {γ : Env M} (hγ : C.Ob γ) :
    (eval M (.fnExt A B f f' (Tm.values A B f f' p)) : SemTm M).obj γ =
      (eval M p : SemTm M).obj γ := by
  have s := hq.ob hγ
  have s' := hp.ob hγ
  rw [← Pt.toPt_toAr s.1, ← Pt.toPt_toAr s'.1]
  refine congrArg Ar.toPt (fnExt_eta hC hA hB s.2 s'.2 (fun {x} hx => ?_) hγ)
  have o : (C.ext (eval M A)).Ob (.cons x γ) := ⟨_, _, rfl, hγ, hx⟩
  have e : ((eval M (Tm.values A B f f' p) : SemTm M).obj γ).app x =
      (eval M (Tm.valueVar B f f' p) : SemTm M).obj (.cons x γ) :=
    SemTm.lam_app_obj (hA.ob_sk hγ hx) hx (hv.ob o).1
  have hA' : GoodTy (C.ext (eval M A)) (eval M A.wk) := by rw [eval_wk_ty]; exact hA.wk
  have eB : eval M (B.ren (liftRen Nat.succ)) =
      (eval M B : SemTy M).pull (SemSub.up fun i => .var M (i + 1)) := by
    rw [eval_ren]
    refine congrArg (SemTy.pull (eval M B)) (funext fun i => ?_)
    cases i <;> rfl
  have hB' : GoodTy ((C.ext (eval M A)).ext (eval M A.wk)) (eval M (B.ren (liftRen Nat.succ))) := by
    rw [eB, eval_wk_ty]; exact hB.pull (GoodSub.up .wk)
  have eP : SemTy.pi (eval M A.wk) (eval M (B.ren (liftRen Nat.succ))) =
      (SemTy.pi (eval M A) (eval M B)).wk := eval_wk_ty (.pi A B)
  refine (Ar.bend_eq_self ht _).trans ?_
  change (((eval M (Tm.values A B f f' p) : SemTm M).obj γ).app x).toAr = _
  rw [e]
  refine (valueAt_arr (A := A.wk) (B := B.ren (liftRen Nat.succ)) (f := f.wk) (f' := f'.wk)
    (p := p.wk) (a := .var 0) (hC.ext hA) hA' hB' ?_ ?_ ?_ o).trans ?_
  · rw [eP, eval_wk_tm]; exact hf.wk
  · rw [eP, eval_wk_tm, eval_wk_tm, eval_wk_tm]; exact hp.wk
  · rw [eval_wk_ty]; exact .var_zero
  · rw [eval_wk_tm]; rfl

/-- Any two paths between the same paths denote the same. -/
private theorem path₂_hom {C : SemCtx M} (hC : GoodCtx C) {T : SemTy M} {u v x y p q : SemTm M}
    (hp : GoodTm C (.id (.id T u v) x y) p) (hq : GoodTm C (.id (.id T u v) x y) q) {g : EHom M}
    (hg : C.Hom g) : p.hom g = q.hom g := by
  have o : ∀ {γ}, C.Ob γ → p.obj γ = q.obj γ := fun {γ} hγ => by
    have s := hp.ob hγ
    have s' := hq.ob hγ
    rw [← Pt.toPt_toAr s.1, ← Pt.toPt_toAr s'.1]
    exact congrArg Ar.toPt (s.2.2.2.2.trans s'.2.2.2.2.symm)
  refine Arrow.ext (o (hC.src hg)) (o (hC.tgt hg)) ?_
  have h := hp.arr_id hg
  rw [o (hC.tgt hg)] at h
  exact h.trans (hq.arr_id hg).symm

/-- **Soundness.**  Every derivable judgement holds in every model that validates
the relations. -/
theorem Derivable.sound {R : Relations G} (hR : M.Validates R) {j : Judgement S}
    (h : Derivable R j) : Holds M j := by
  induction h with
  | nil => exact ⟨.nil, fun _ _ l => nomatch l⟩
  | @cons Γ A _ _ ih ih' =>
      refine ⟨ih'.1.ext ih'.2.1, fun i B l => ?_⟩
      cases l with
      | zero => rw [eval_wk_ty]; exact ⟨ih'.2.1.wk, .var_zero⟩
      | succ l =>
          rw [eval_wk_ty]
          exact ⟨(ih.2 _ _ l).1.wk, (ih.2 _ _ l).2.wk⟩
  | base _ ih => exact ⟨ih.1, .base, fun h => h.elim⟩
  | fam F _ ih => exact ⟨ih.1, .fam ih.1 F ih.2.2, fun _ => .fam ih.2.2⟩
  | sig _ _ iA iB =>
      exact ⟨iA.1, .sig iA.1 iA.2.1 iB.2.1,
        fun h => .sig iA.1 iA.2.1 (iA.2.2 h.1) (iB.2.2 h.2)⟩
  | id _ _ _ iA ia ib =>
      exact ⟨iA.1, .id iA.1 iA.2.1 ia.2.2 ib.2.2, fun _ => .id iA.1 iA.2.1 ia.2.2 ib.2.2⟩
  | var _ l ih => exact ⟨ih.1, ih.2 _ _ l⟩
  | vertex v _ ih => exact ⟨ih.1, .base, .vertex v⟩
  | @point _ _ v x _ ih => exact ⟨ih.1, .fam ih.1 _ (.vertex v), .point ih.1 x⟩
  | @edge _ v w e _ ih =>
      exact ⟨ih.1, .id ih.1 .base (.vertex v) (.vertex w),
        .arrow ih.1 _ (M.src_edge e) (M.tgt_edge e)⟩
  | @rel Γ v w p q _ r ih =>
      have hB := GoodTy.id ih.1 .base (.vertex v) (.vertex w)
      have hp := GoodTm.arrow ih.1 (M.arrow p) (M.src_arrow p) (M.tgt_arrow p)
      have e := hR v w p q r
      refine ⟨ih.1, ?_⟩
      simp only [eval, eval_quote]
      rw [← e]
      exact ⟨.id ih.1 hB hp hp, .step ih.1 hB hp (fun _ => rfl) fun _ => rfl⟩
  | @over Γ F v w e x y _ o ih =>
      have hF := GoodTy.fam ih.1 F (.vertex w)
      have hy := GoodTm.point ih.1 y
      have k := eval_transport_point (M := M) (.edge e) x
      rw [show M.act (M.arrow (.edge e)) (M.pt x) = M.pt y from M.act_pt o] at k
      refine ⟨ih.1, ?_⟩
      simp only [eval]
      rw [show eval M (Tm.transport _ _ _ (.edge e) _) = _ from k]
      exact ⟨.id ih.1 hF hy hy, .step ih.1 hF hy (fun _ => rfl) fun _ => rfl⟩
  | pair _ _ _ _ iA iB ia ib =>
      have hb := ib.2.2
      rw [eval_inst] at hb
      exact ⟨iA.1, .sig iA.1 iA.2.1 iB.2.1, .pair iA.1 iA.2.1 iB.2.1 ia.2.2 hb⟩
  | fst _ _ _ iA iB is => exact ⟨iA.1, iA.2.1, is.2.2.fst⟩
  | snd _ _ _ iA iB is =>
      refine ⟨iA.1, ?_⟩
      rw [eval_inst]
      exact ⟨iB.2.1.pull (.inst iA.1 is.2.2.fst), .snd iA.1 is.2.2⟩
  | refl _ _ iA ia => exact ⟨iA.1, .id iA.1 iA.2.1 ia.2.2 ia.2.2, .refl iA.1 iA.2.1 ia.2.2⟩
  | J _ _ _ _ _ _ iA ia ib ip iC id =>
      have hC := iC.2.1
      have hd := id.2.2
      rw [evalCtx_pathCtx] at hC
      rw [eval_inst₂] at hd
      refine ⟨iA.1, ?_⟩
      rw [eval_inst₂]
      exact ⟨hC.pull (.motive iA.1 ib.2.2 ip.2.2),
        .J iA.1 iA.2.1 ia.2.2 ib.2.2 ip.2.2 hC hd⟩
  | fstBeta _ _ _ _ iA iB ia ib =>
      exact ⟨iA.1, .id iA.1 iA.2.1 (.congr iA.1 ia.2.2 fun _ => rfl) ia.2.2,
        .step iA.1 iA.2.1 ia.2.2 (fun _ => rfl) fun _ => rfl⟩
  | @sndBeta Γ A B a b _ _ _ _ iA iB ia ib =>
      have hf : GoodTm (evalCtx M Γ) (eval M A) (eval M (.fst (.pair B a b))) :=
        .congr iA.1 ia.2.2 fun _ => rfl
      have hs : GoodTm (evalCtx M Γ) ((eval M B : SemTy M).pull
          (DependentPath.cons (eval M (.fst (.pair B a b))) (SemTm.var M)))
            (eval M (.snd (.pair B a b))) := by
        have := ib.2.2
        rw [eval_inst] at this
        exact this
      have e : ∀ {g}, (evalCtx M Γ).Hom g → (eval M (Tm.transport B
          (.fst (.pair B a b)) a (.fstBeta B a b) (.snd (.pair B a b))) : SemTm M).hom g =
            (eval M b : SemTm M).hom g := fun hg =>
        eval_transport_refl (b := a) (p := .fstBeta B a b) iA.1 iA.2.1 iB.2.1 hf
          (.step iA.1 iA.2.1 ia.2.2 (fun _ => rfl) fun _ => rfl) hs (fun _ => rfl)
          (fun _ => rfl) hg
      exact ⟨iA.1, .id iA.1 ib.2.1 (.congr iA.1 ib.2.2 e) ib.2.2,
        .step iA.1 ib.2.1 ib.2.2 e fun _ => rfl⟩
  | pairEta _ _ _ iA iB is => exact ⟨iA.1, .id iA.1 (.sig iA.1 iA.2.1 iB.2.1)
      (.pair iA.1 iA.2.1 iB.2.1 is.2.2.fst (.snd iA.1 is.2.2)) is.2.2,
      eval_eta iA.1 iA.2.1 iB.2.1 is.2.2⟩
  | @triangle _ A _ X _ _ ht _ _ _ _ _ _ _ _ iA iB is iX ih iE iE' =>
      have o := fun {γ} hγ => obs_obj (γ := γ) (X := X) (A' := A) iX.2.1 hγ iA.1 ht iA.2.1
        iB.2.1 is.2.2 ih.2.2
      refine ⟨iA.1, .id iA.1 iE.2.1 iE.2.2 iE'.2.2, .congr iA.1
        (.step iA.1 iE.2.1 iE'.2.2 (fun {g} hg => ?_) fun _ => rfl) fun {g} hg => ?_⟩
      · refine Arrow.ext ((o (iA.1.src hg)).1.trans (o (iA.1.src hg)).2.symm)
          ((o (iA.1.tgt hg)).1.trans (o (iA.1.tgt hg)).2.symm) ?_
        have h := iE.2.2.arr_id hg
        have h' := iE'.2.2.arr_id hg
        rw [(o (iA.1.tgt hg)).1] at h
        rw [(o (iA.1.tgt hg)).2] at h'
        exact h.trans h'.symm
      · simp only [SemTm.hom, eval, SemTm.triangle, SemTm.step, SemTm.ofPath,
          (o (iA.1.src hg)).2, (o (iA.1.tgt hg)).2]
  | fnExtRefl _ ht _ _ _ _ _ iA iB ih iv iv' =>
      have o := fun {γ} hγ => trivial_obj (γ := γ) (.inr ht) iA.1 iA.2.1 iB.2.1 ih.2.2 iv.2.2
        iv'.2.2 hγ
      refine ⟨iA.1, .id iA.1 iv.2.1 iv.2.2 iv'.2.2, .step iA.1 iv.2.1 iv'.2.2 (fun {g} hg => ?_)
        fun _ => rfl⟩
      refine Arrow.ext (o (iA.1.src hg)) (o (iA.1.tgt hg)) ?_
      have h := iv.2.2.arr_id hg
      rw [o (iA.1.tgt hg)] at h
      exact h.trans (iv'.2.2.arr_id hg).symm
  | jBeta _ _ _ _ iA ia iC id =>
      have hC := iC.2.1
      have hd := id.2.2
      rw [evalCtx_pathCtx] at hC
      rw [eval_inst₂] at hd
      have e := fun {g} hg => J_refl (g := g) iA.1 iA.2.1 ia.2.2 (.refl iA.1 iA.2.1 ia.2.2) hC hd
        (fun _ => rfl) (fun _ => rfl) hg
      exact ⟨iA.1, .id iA.1 id.2.1 (.congr iA.1 id.2.2 e) id.2.2,
        .step iA.1 id.2.1 id.2.2 e fun _ => rfl⟩
  | pi _ _ _ iA iB =>
      exact ⟨iA.1, .pi iA.1 iA.2.1 iB.2.1, fun h => .pi iA.2.1 (iB.2.2 h.2)⟩
  | lam _ _ _ _ iA iB ib => exact ⟨iA.1, .pi iA.1 iA.2.1 iB.2.1, .lam iA.1 iA.2.1 iB.2.1 ib.2.2⟩
  | app _ _ _ _ _ iA iB ih ia =>
      refine ⟨iA.1, ?_⟩
      rw [eval_inst]
      exact ⟨iB.2.1.pull (.inst iA.1 ia.2.2), .app iA.1 iA.2.1 iB.2.1 ih.2.2 ia.2.2⟩
  | lamBeta _ _ _ _ _ iA iB ib ia =>
      refine ⟨iA.1, ?_⟩
      simp only [eval, eval_inst, eval_inst_tm]
      have hσ := GoodSub.inst iA.1 ia.2.2
      have e := fun {g} hg => app_lam (g := g) iA.1 iA.2.1 iB.2.1 ib.2.2 ia.2.2 hg
      have hT := iB.2.1.pull hσ
      have ht := ib.2.2.pull hσ
      exact ⟨.id iA.1 hT (.congr iA.1 ht e) ht, .step iA.1 hT ht e fun _ => rfl⟩
  | fnExt _ _ _ _ _ _ iA iB ih ih' ip =>
      have hp := ip.2.2
      simp only [eval, eval_wk_tm] at hp
      exact ⟨iA.1, .id iA.1 (.pi iA.1 iA.2.1 iB.2.1) ih.2.2 ih'.2.2,
        .fnExt iA.1 iA.2.1 iB.2.1 (eval_bends iB.2.1) ih.2.2 ih'.2.2 hp⟩
  | fnExtBeta _ ht _ _ _ _ _ _ _ _ iA iB ih ih' ip ia iv iv' =>
      have hp := ip.2.2
      simp only [eval, eval_wk_tm] at hp
      have o := fun {γ} hγ => value_obj (γ :=
          γ) (.inl ht) iA.1 iA.2.1 iB.2.1 ih.2.2 ih'.2.2 hp ia.2.2
        iv.2.2 iv'.2.2 hγ
      refine ⟨iA.1, .id iA.1 iv.2.1 iv.2.2 iv'.2.2, .step iA.1 iv.2.1 iv'.2.2 (fun {g} hg => ?_)
        fun _ => rfl⟩
      refine Arrow.ext (o (iA.1.src hg)) (o (iA.1.tgt hg)) ?_
      have h := iv.2.2.arr_id hg
      rw [o (iA.1.tgt hg)] at h
      exact h.trans (iv'.2.2.arr_id hg).symm
  | @fnExtEta Γ A B f f' p _ ht _ _ _ _ _ _ _ iA iB ih ih' ip iv =>
      have hw := iv.2.1
      have hv := iv.2.2
      simp only [eval, eval_wk_tm] at hw hv
      have hP := GoodTy.id iA.1 (.pi iA.1 iA.2.1 iB.2.1) ih.2.2 ih'.2.2
      have hq : GoodTm (evalCtx M Γ) (.id (.pi (eval M A) (eval M B)) (eval M f) (eval M f'))
          (eval M (.fnExt A B f f' (Tm.values A B f f' p))) := by
        have := GoodTm.fnExt iA.1 iA.2.1 iB.2.1 (eval_bends iB.2.1) ih.2.2 ih'.2.2
          (.lam iA.1 iA.2.1 hw hv)
        simpa only [Tm.values, eval, eval_wk_tm] using this
      have o := fun {γ} hγ => fnExt_values_obj (γ := γ) (.inl ht) iA.1 iA.2.1 iB.2.1 ih.2.2 ip.2.2
        hv hq hγ
      refine ⟨iA.1, .id iA.1 hP hq ip.2.2, .step iA.1 hP ip.2.2 (fun {g} hg => ?_) fun _ => rfl⟩
      refine Arrow.ext (o (iA.1.src hg)) (o (iA.1.tgt hg)) ?_
      have h := hq.arr_id hg
      rw [o (iA.1.tgt hg)] at h
      exact h.trans (ip.2.2.arr_id hg).symm
  | @fnExtTriangle Γ A B f f' p a _ _ _ _ _ _ _ _ _ _ _ _ iA iB ih ih' ip ia iv iv' =>
      have o : ∀ {γ}, (evalCtx M Γ).Ob γ → (eval M (Tm.extEtaBeta A B f f' p a) : SemTm M).obj γ =
          ((SemTm.valueAt (eval M p) (eval M a)).obj γ).one.toPt := fun {γ} hγ => by
        have s := iv'.2.2.ob hγ
        have e := valueAt_arr iA.1 iA.2.1 iB.2.1 ih.2.2 ip.2.2 ia.2.2 hγ
        have k := (Pt.toPt_toAr s.2.2.1.1).symm.trans (congrArg Ar.toPt e)
        rw [← Pt.toPt_toAr s.1]
        exact congrArg Ar.toPt (s.2.2.2.2.trans (congrArg Pt.one k))
      refine ⟨iA.1, .id iA.1 iv.2.1 iv.2.2 iv'.2.2, .congr iA.1 (.step iA.1 iv.2.1 iv'.2.2
        (path₂_hom iA.1 iv.2.2 iv'.2.2) fun _ => rfl) fun {g} hg => ?_⟩
      have h₁ := congrArg (fun x : Pt M => x.one.toPt) (o (iA.1.src hg))
      have h₂ := congrArg (fun x : Pt M => x.one.toPt) (o (iA.1.tgt hg))
      exact Arrow.ext h₁.symm h₂.symm (congrArg Pt.one h₂.symm)
  | @fnExtReflTriangle Γ A B f a _ _ _ _ _ _ _ _ _ _ iA iB ih ia iv iv' =>
      have o : ∀ {γ}, (evalCtx M Γ).Ob γ →
          (eval M (.fnExtReflTriangle A B f a) : SemTm M).obj γ =
            ((eval M (.fnExtBeta A B f f (Tm.reflFam A B f) a) : SemTm M).obj γ).one.toPt :=
        fun {γ} hγ => (congrArg (fun x : Pt M => x.one.toPt.one.toPt)
          (reflFam_app iA.2.1 iB.2.1 ih.2.2 hγ (ia.2.2.ob hγ))).symm
      refine ⟨iA.1, .id iA.1 iv.2.1 iv.2.2 iv'.2.2, .congr iA.1 (.step iA.1 iv.2.1 iv'.2.2
        (path₂_hom iA.1 iv.2.2 iv'.2.2) fun _ => rfl) fun {g} hg => ?_⟩
      have k := path₂_hom iA.1 iv.2.2 iv'.2.2 hg
      have h₁ := (o (iA.1.src hg)).trans (congrArg (fun x => x.src.one.toPt) k)
      have h₂ := (o (iA.1.tgt hg)).trans (congrArg (fun x => x.tgt.one.toPt) k)
      exact Arrow.ext h₁ h₂ (congrArg Pt.one h₂)
  | univ _ _ ih => exact ⟨ih.1, .univ, fun h => h.elim⟩
  | el _ _ ih => exact ⟨ih.1, .mem ih.1 ih.2.2, fun _ => .mem ih.2.2⟩
  | code _ s _ iA =>
      exact ⟨iA.1, .univ, .code iA.1 iA.2.1 (eval_isSmall s.isSmall) (iA.2.2 s)⟩
  | pack _ s _ _ iA ia =>
      have h := eval_isSmall (M := M) s.isSmall
      exact ⟨iA.1, .mem iA.1 (.code iA.1 iA.2.1 h (iA.2.2 s)),
        .pack iA.1 iA.2.1 h (iA.2.2 s) ia.2.2⟩
  | unpack _ s _ _ iA ix =>
      exact ⟨iA.1, iA.2.1, .unpack iA.1 iA.2.1 (eval_isSmall s.isSmall) (iA.2.2 s) ix.2.2⟩
  | unpackPack _ s _ _ iA ia =>
      have e := fun {g} hg => unpack_pack (g := g) iA.1 iA.2.1 (eval_isSmall s.isSmall)
        (iA.2.2 s) ia.2.2 hg
      exact ⟨iA.1, .id iA.1 iA.2.1 (.congr iA.1 ia.2.2 e) ia.2.2,
        .step iA.1 iA.2.1 ia.2.2 e fun _ => rfl⟩
  | packUnpack _ s _ _ iA ix =>
      have e := fun {g} hg => pack_unpack (g := g) iA.1 iA.2.1 (eval_isSmall s.isSmall)
        (iA.2.2 s) ix.2.2 hg
      exact ⟨iA.1, .id iA.1 ix.2.1 (.congr iA.1 ix.2.2 e) ix.2.2,
        .step iA.1 ix.2.1 ix.2.2 e fun _ => rfl⟩
  | codeTriangle _ _ s _ _ _ _ iA _ iv iv' =>
      have e := fun {g} hg => (iA.2.2 s).path_hom (g := g) iA.1 iA.2.1 iv.2.2 iv'.2.2 hg
      exact ⟨iA.1, .id iA.1 iv'.2.1 iv.2.2 iv'.2.2, .step iA.1 iv'.2.1 iv'.2.2 e fun _ => rfl⟩
  | ua _ _ _ _ _ _ _ _ ia ib ih ig ip iq =>
      have hf := ih.2.2
      have hg := ig.2.2
      have hp := ip.2.2
      have hq := iq.2.2
      simp only [eval, eval_wk_tm] at hf hg hp hq
      exact ⟨ia.1, .id ia.1 .univ ia.2.2 ib.2.2, .ua ia.1 ia.2.2 ib.2.2 hf hg hp hq⟩
  | uaBeta _ _ _ _ _ _ _ _ _ ia ib ih ig ip iq ix =>
      have hf := ih.2.2
      have hg := ig.2.2
      have hp := ip.2.2
      have hq := iq.2.2
      simp only [eval, eval_wk_tm] at hf hg hp hq
      have hA := GoodTy.mem ia.1 ia.2.2
      have hB := GoodTy.mem ia.1 ib.2.2
      have hy := GoodTm.app ia.1 hA (.mem (ia.1.ext hA) ib.2.2.wk) hf ix.2.2
      have e := fun {g} hk => transport_ua (k := g) ia.1 ia.2.2 ib.2.2 hf hg hp hq ix.2.2 hk
      exact ⟨ia.1, .id ia.1 hB (.congr ia.1 hy e) hy, .step ia.1 hB hy e fun _ => rfl⟩
  | isSet _ s _ _ _ iA ip iq =>
      have e := fun {g} hg => (iA.2.2 s).path_hom (g := g) iA.1 iA.2.1 ip.2.2 iq.2.2 hg
      exact ⟨iA.1, .id iA.1 iq.2.1 ip.2.2 iq.2.2, .step iA.1 iq.2.1 iq.2.2 e fun _ => rfl⟩
  | nat _ _ ih => exact ⟨ih.1, .nat ih.1, fun _ => .nat⟩
  | zero _ _ ih => exact ⟨ih.1, .nat ih.1, .num ih.1 0⟩
  | succ _ _ ih => exact ⟨ih.1, ih.2.1, .succ ih.1 ih.2.2⟩
  | natRec _ _ _ _ _ iC iz is ih =>
      have hz := iz.2.2
      have hs := is.2.2
      rw [eval_inst] at hz
      rw [eval_atSucc] at hs
      refine ⟨ih.1, ?_⟩
      rw [eval_inst]
      exact ⟨iC.2.1.pull (.inst ih.1 ih.2.2), .natRec ih.1 hz hs ih.2.2⟩
  | zeroBeta _ _ _ _ iC iz is =>
      have hz := iz.2.2
      exact ⟨iz.1, .id iz.1 iz.2.1 (.congr iz.1 hz fun _ => rfl) hz,
        .step iz.1 iz.2.1 hz (fun _ => rfl) fun _ => rfl⟩
  | @succBeta _ C _ _ n _ _ _ _ _ iC iz is ih =>
      have hz := iz.2.2
      have hs := is.2.2
      rw [eval_inst] at hz
      rw [eval_atSucc] at hs
      have hr := GoodTm.natRec ih.1 hz hs ih.2.2
      have hT := iC.2.1.pull (.inst ih.1 (.succ ih.1 ih.2.2))
      have ht := atSucc_pull ih.1
        (hs.pull (.cons (T := (eval M C : SemTy M)) ih.1 (.inst ih.1 ih.2.2) hr))
      have e := fun {g} hg => natRec_succ (g := g) ih.1 hz hs ih.2.2 hg
      refine ⟨ih.1, ?_⟩
      simp only [eval, eval_inst, eval_inst₂_tm]
      exact ⟨.id ih.1 hT (.congr ih.1 ht e) ht, .step ih.1 hT ht e fun _ => rfl⟩
  | split _ _ _ _ _ _ iA iB iC ic is =>
      have hc := ic.2.2
      rw [eval_atPair] at hc
      refine ⟨iA.1, ?_⟩
      rw [eval_inst]
      exact ⟨iC.2.1.pull (.inst iA.1 is.2.2), .split iA.1 iA.2.1 iB.2.1 hc is.2.2⟩
  | splitBeta _ _ _ _ _ _ _ iA iB iC ic ia ib =>
      have hc := ic.2.2
      have hb := ib.2.2
      rw [eval_atPair] at hc
      rw [eval_inst] at hb
      have ht := GoodTm.split_pair iA.1 hc ia.2.2 hb
      have hT := iC.2.1.pull (.inst iA.1 (.pair iA.1 iA.2.1 iB.2.1 ia.2.2 hb))
      refine ⟨iA.1, ?_⟩
      simp only [eval, eval_inst, eval_inst₂_tm]
      exact ⟨.id iA.1 hT (.congr iA.1 ht fun _ => rfl) ht,
        .step iA.1 hT ht (fun _ => rfl) fun _ => rfl⟩

end Sound

end ComputationalPaths.DependentPath
