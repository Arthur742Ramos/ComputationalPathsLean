/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.OperationValues
import ComputationalPaths.Path.TypeTheory.DependentPath.TermSubst

/-!
# The rules respect the values

A type respects the values (`TyOk`) if, at every assignment of right values to the variables, its
code is good and commutes with restriction.  A term respects the values (`TmOk`) if in addition its
value is right for that code.  A judgement is about raw terms, so this is a property that has to be
proved for every rule.  Here it is done for variables, the types, path induction, pairs, and their
computation rules.

Two things are used in every proof: the values commute with substitution (`TermSubst.lean`), and a
value of `J` or of a pair is unique, so that it commutes with restriction (`OperationValues.lean`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' c'' : Stage S}

namespace Values

variable {E : EdgeVals S}

/-- At the assignment `e`, the type `A` has a good code, which commutes with restriction. -/
structure TyAt (E : EdgeVals S) (A : Ty S) (e : Asg c) : Prop where
  /-- The code is good. -/
  good : (code E A e).Good
  /-- It is a code of `A`. -/
  ty : (code E A e).ty = A.subst e.tm
  /-- It commutes with restriction. -/
  res : ∀ ⦃c' : Stage S⦄ (ρ : Map c' c), code E A (e.res ρ) = (code E A e).res ρ

/-- At the assignment `e`, the term `a` of type `A` has a right value, which commutes with
restriction. -/
structure TmAt (E : EdgeVals S) (a : Tm S) (A : Ty S) (e : Asg c) : Prop where
  /-- The type is a type. -/
  ty : TyAt E A e
  /-- The value is right. -/
  right : (code E A e).Rt c (.id c) (a.subst e.tm) (val E a e)
  /-- The term carries the code of its type. -/
  code_eq : code E a e = code E A e
  /-- The value and the code commute with restriction. -/
  res : Natural E a e

theorem TyAt.at_res {A : Ty S} {e : Asg c} (h : TyAt E A e) (ρ : Map c' c) :
    TyAt E A (e.res ρ) where
  good := by rw [h.res]; exact h.good.res ρ
  ty := by rw [h.res, Code.ty_res, h.ty, Exp.subst_subst]; rfl
  res _ τ := by rw [Asg.res_res, h.res, h.res, Code.res_res]

/-- `e` gives right values to the variables of `Γ`. -/
def Fits (E : EdgeVals S) : Ctx S → Asg c → Prop
  | [], _ => True
  | A :: Γ, e => Fits E Γ (e.ren Nat.succ) ∧ TyAt E A (e.ren Nat.succ) ∧
      e.cod 0 = code E A (e.ren Nat.succ) ∧ (e.cod 0).Rt c (.id c) (e.tm 0) (e.val 0)

theorem Fits.at_res {Γ : Ctx S} : ∀ {e : Asg c}, Fits E Γ e → ∀ ρ : Map c' c,
    Fits E Γ (e.res ρ) := by
  induction Γ with
  | nil => intros; trivial
  | cons A Γ ih =>
      rintro e ⟨h, hA, e₀, r⟩ ρ
      refine ⟨ih h ρ, hA.at_res ρ, ?_, ?_⟩
      · exact (congrArg (Code.res · ρ) e₀).trans (hA.res ρ).symm
      · exact (e₀ ▸ hA.good : (e.cod 0).Good).res_right r ρ

theorem Fits.cons {Γ : Ctx S} {A : Ty S} {e : Asg c} (h : Fits E Γ e) (hA : TyAt E A e) {t : Tm S}
    {x : Value c} (hx : (code E A e).Rt c (.id c) t x) :
    Fits E (A :: Γ) (e.cons t x (code E A e)) := ⟨h, hA, rfl, hx⟩

theorem TyAt.ren {A : Ty S} {r : Nat → Nat} {e : Asg c} (h : TyAt E A (e.ren r)) :
    TyAt E (A.ren r) e where
  good := by rw [code, sem_ren]; exact h.good
  ty := by rw [code, sem_ren, Exp.subst_ren]; exact h.ty
  res _ ρ := by simp only [code, sem_ren]; exact h.res ρ

theorem TyAt.wk {A : Ty S} {e : Asg c} (h : TyAt E A (e.ren Nat.succ)) : TyAt E A.wk e := h.ren

theorem TmAt.wk {A : Ty S} {a : Tm S} {e : Asg c} (h : TmAt E a A (e.ren Nat.succ)) :
    TmAt E a.wk A.wk e where
  ty := h.ty.wk
  right := by simp only [code, val, Exp.wk, sem_ren, Exp.subst_ren]; exact h.right
  code_eq := by simp only [code, Exp.wk, sem_ren]; exact h.code_eq
  res _ ρ := by simp only [val, code, Exp.wk, sem_ren]; exact h.res ρ

/-- A variable. -/
theorem Fits.lookup {Γ : Ctx S} {i : Nat} {A : Ty S} (l : Lookup Γ i A) : ∀ {e : Asg c},
    Fits E Γ e → TmAt E (.var i) A e := by
  induction l with
  | zero =>
      rintro e ⟨-, hA, e₀, r⟩
      refine ⟨hA.wk, ?_, ?_, .var _ _ _⟩
      · simp only [code, val, Exp.wk, sem_ren, sem_var]; rw [e₀] at r; exact r
      · simp only [code, Exp.wk, sem_ren, sem_var]; exact e₀
  | succ _ ih => rintro e ⟨h, -⟩; exact (ih h).wk

theorem Fits.subOk {Γ : Ctx S} {e : Asg c} (h : Fits E Γ e) :
    SubOk X.rel Γ c.world.ctx e.tm := fun i A l => by
  have t := h.lookup l
  have := t.right.has
  rwa [Map.subst_id, t.ty.ty] at this

theorem TmAt.has {A : Ty S} {a : Tm S} {e : Asg c} (h : TmAt E a A e) :
    c.world.Has (a.subst e.tm) (A.subst e.tm) := by
  have := h.right.has; rwa [Map.subst_id, h.ty.ty] at this

theorem TmAt.val_res {A : Ty S} {a : Tm S} {e : Asg c} (h : TmAt E a A e) (ρ : Map c' c) :
    val E a (e.res ρ) = (val E a e).res ρ := congrArg Prod.fst (h.res ρ)

/-- The type `A` respects values. -/
def TyOk (E : EdgeVals S) (Γ : Ctx S) (A : Ty S) : Prop :=
  ∀ ⦃c : Stage S⦄ ⦃e : Asg c⦄, Fits E Γ e → TyAt E A e

/-- The term `a : A` respects values. -/
def TmOk (E : EdgeVals S) (Γ : Ctx S) (a : Tm S) (A : Ty S) : Prop :=
  ∀ ⦃c : Stage S⦄ ⦃e : Asg c⦄, Fits E Γ e → TmAt E a A e

theorem TmOk.mk {Γ : Ctx S} {a : Tm S} {A : Ty S} (hA : TyOk E Γ A)
    (h : ∀ ⦃c : Stage S⦄ ⦃e : Asg c⦄, Fits E Γ e →
      (code E A e).Rt c (.id c) (a.subst e.tm) (val E a e) ∧ code E a e = code E A e ∧
        ∀ ⦃c' : Stage S⦄ (ρ : Map c' c), val E a (e.res ρ) = (val E a e).res ρ) :
    TmOk E Γ a A := fun _ _ f =>
  ⟨hA f, (h f).1, (h f).2.1, fun _ ρ => Prod.ext ((h f).2.2 ρ)
    ((h (f.at_res ρ)).2.1.trans (((hA f).res ρ).trans (congrArg (Code.res · ρ) (h f).2.1.symm)))⟩

variable {Γ : Ctx S} {A B C P : Ty S} {a b d p s : Tm S}

theorem TyOk.base : TyOk E Γ .base := fun c e _ => by
  refine ⟨?_, ?_, fun _ ρ => ?_⟩ <;> simp only [code, sem_base] <;> trivial

theorem TyOk.fam {F : S.Sym} : TyOk E Γ (.fam F a) := fun c e _ => by
  refine ⟨?_, ?_, fun _ ρ => ?_⟩ <;> simp only [code, sem_fam]
  · trivial
  · rfl
  · exact congrArg (Code.fam F) (Exp.subst_subst _ _ _).symm

theorem TyOk.id (ha : TmOk E Γ a A) (hb : TmOk E Γ b A) : TyOk E Γ (.id A a b) := fun c e f => by
  have a₁ := ha f
  have b₁ := hb f
  refine ⟨?_, ?_, fun _ ρ => ?_⟩ <;> simp only [code, sem_id]
  · exact ⟨a₁.ty.good, a₁.right, b₁.right⟩
  · exact congrArg (Exp.id · _ _) a₁.ty.ty
  · change Code.id (code E A (e.res ρ)) _ _ (val E a (e.res ρ)) (val E b (e.res ρ)) = _
    rw [a₁.ty.res, a₁.val_res, b₁.val_res, Code.res, Exp.subst_subst, Exp.subst_subst]; rfl

theorem TyOk.wk (hA : TyOk E Γ A) : TyOk E (B :: Γ) A.wk := fun _ _ f => (hA f.1).wk

theorem TyOk.wkUnder (hA : TyOk E Γ A) (hB : TyOk E (A :: Γ) B) :
    TyOk E (A.wk :: P :: Γ) B.wkUnder := fun _ _ f =>
  TyAt.ren (hB ⟨f.1.1, hA f.1.1, f.2.2.1.trans (congrArg Prod.snd (sem_ren E A _ _)), f.2.2.2⟩)

theorem TmOk.wk (ha : TmOk E Γ a A) : TmOk E (B :: Γ) a.wk A.wk := fun _ _ f => (ha f.1).wk

theorem TmOk.var {i : Nat} (l : Lookup Γ i A) : TmOk E Γ (.var i) A := fun _ _ f => f.lookup l

/-! ## Substitution -/

/-- The terms `τ i` have right values for the variables of `Γ`. -/
def SubFits (E : EdgeVals S) (Γ Δ : Ctx S) (τ : Nat → Tm S) : Prop :=
  ∀ ⦃c : Stage S⦄ ⦃e : Asg c⦄, Fits E Δ e →
    (∀ i, Natural E (τ i) e) ∧ Fits E Γ (e.sub E τ)

theorem SubFits.id (E : EdgeVals S) (Γ : Ctx S) : SubFits E Γ Γ .var := fun c e f => by
  refine ⟨fun i => .var _ _ _, ?_⟩
  have : e.sub E .var = e := Asg.ext rfl (funext fun i => congrArg Prod.fst (sem_var _ _ _))
    (funext fun i => congrArg Prod.snd (sem_var _ _ _))
  rwa [this]

theorem SubFits.shift₂ (E : EdgeVals S) (Γ : Ctx S) (A B : Ty S) :
    SubFits E Γ (B :: A :: Γ) (fun i => .var (i + 2)) := fun c e f => by
  refine ⟨fun i => .var _ _ _, ?_⟩
  have : e.sub E (fun i => .var (i + 2)) = (e.ren Nat.succ).ren Nat.succ :=
    Asg.ext rfl (funext fun i => congrArg Prod.fst (sem_var _ _ _))
      (funext fun i => congrArg Prod.snd (sem_var _ _ _))
  rw [this]; exact f.1.1

theorem TyOk.subst {Δ : Ctx S} {τ : Nat → Tm S} (hA : TyOk E Γ A) (h : SubFits E Γ Δ τ) :
    TyOk E Δ (A.subst τ) := fun c e f => by
  obtain ⟨n, g⟩ := h f
  have a₁ := hA g
  refine ⟨?_, ?_, fun c' ρ => ?_⟩
  · rw [code, sem_subst A n]; exact a₁.good
  · rw [code, sem_subst A n, Exp.subst_subst]; exact a₁.ty
  · rw [code, code, sem_subst A n, sem_subst A fun i => (n i).res ρ]
    exact (congrArg (code E A) ((sub_acts E).res ⟨n, rfl⟩ ρ).2.symm).trans (a₁.res ρ)

theorem TmOk.subst {Δ : Ctx S} {τ : Nat → Tm S} (ha : TmOk E Γ a A) (h : SubFits E Γ Δ τ) :
    TmOk E Δ (a.subst τ) (A.subst τ) := by
  refine .mk (.subst (fun _ _ f => (ha f).ty) h) fun c e f => ?_
  obtain ⟨n, g⟩ := h f
  have a₁ := ha g
  refine ⟨?_, ?_, fun c' ρ => ?_⟩
  · rw [code, val, sem_subst A n, sem_subst a n, Exp.subst_subst]; exact a₁.right
  · rw [code, code, sem_subst A n, sem_subst a n]; exact a₁.code_eq
  · rw [val, val, sem_subst a n, sem_subst a fun i => (n i).res ρ]
    exact (congrArg (val E a) ((sub_acts E).res ⟨n, rfl⟩ ρ).2.symm).trans (a₁.val_res ρ)

theorem SubFits.cons {Δ : Ctx S} {τ : Nat → Tm S} (h : SubFits E Γ Δ τ) (hA : TyOk E Γ A)
    (ha : TmOk E Δ a (A.subst τ)) : SubFits E (A :: Γ) Δ (cons a τ) := fun c e f => by
  obtain ⟨n, g⟩ := h f
  have a₁ := ha f
  have eA : code E (A.subst τ) e = code E A (e.sub E τ) := congrArg Prod.snd (sem_subst A n)
  refine ⟨?_, g, hA g, a₁.code_eq.trans eA, ?_⟩
  · rintro (_ | i)
    · exact a₁.res
    · exact n i
  · have r := a₁.right
    rw [← a₁.code_eq] at r; exact r

theorem inst_ok (hB : TyOk E (A :: Γ) B) (hA : TyOk E Γ A) (ha : TmOk E Γ a A) :
    TyOk E Γ (B.subst (inst a)) :=
  hB.subst ((SubFits.id E Γ).cons hA (by rwa [A.subst_var]))

theorem SubFits.inst₂ (hA : TyOk E Γ A) (hB : TyOk E (A :: Γ) B) (ha : TmOk E Γ a A)
    (hb : TmOk E Γ b (B.subst (inst a))) : SubFits E (B :: A :: Γ) Γ (inst₂ a b) :=
  ((SubFits.id E Γ).cons hA (by rwa [A.subst_var])).cons hB hb

theorem SubFits.path (hA : TyOk E Γ A) (ha : TmOk E Γ a A) (hb : TmOk E Γ b A)
    (hp : TmOk E Γ p (.id A a b)) : SubFits E (pathCtx Γ A a) Γ (DependentPath.inst₂ b p) :=
  .inst₂ hA (.id ha.wk (.var .zero)) hb (by
    simpa only [Exp.subst, Exp.wk_inst, inst, cons_zero] using hp)

/-! ## Pairs -/

theorem Asg.lift_res (e : Asg c) (ρ : Map c' c) {k : Kind} (t : Exp S k) :
    t.subst (lift (e.res ρ).tm) = (t.subst (lift e.tm)).subst (lift ρ.sub) := by
  rw [Exp.subst_subst, Exp.lift_subst]; rfl

theorem sndCode_res (e : Asg c) (T : Code c) (ρ : Map c' c) :
    sndCode E B (T.res ρ) (e.res ρ) = fun _ τ => sndCode E B T e _ (ρ.comp τ) := by
  funext c'' τ t x
  simp only [sndCode, Asg.res_res, Code.res_res]

/-- What the values of the parts of a pair type satisfy. -/
theorem sig_good (hA : TyOk E Γ A) (hB : TyOk E (A :: Γ) B) {e : Asg c} (f : Fits E Γ e) :
    (Code.sig (code E A e) (B.subst (lift e.tm)) (sndCode E B (code E A e) e)).Good := by
  have a₁ := hA f
  refine ⟨a₁.good, fun c' ρ t x hx => ?_⟩
  have g : Fits E (A :: Γ) ((e.res ρ).cons t x ((code E A e).res ρ)) := by
    rw [← a₁.res]
    exact (f.at_res ρ).cons (a₁.at_res ρ) (by rw [a₁.res, Code.rt_res_id]; exact hx)
  have b₁ := hB g
  refine ⟨b₁.good, b₁.ty.trans ?_, fun c'' τ => ?_⟩
  · rw [Exp.subst_subst]
    refine Exp.subst_congr _ ?_
    rintro (_ | i)
    · rfl
    · exact (Exp.subst_ren (e.tm i) Nat.succ (DependentPath.cons t ρ.sub)).symm
  · refine Eq.trans ?_ (b₁.res τ)
    simp only [sndCode, Asg.res_cons, Asg.res_res, Code.res_res]

theorem TyOk.sig (hA : TyOk E Γ A) (hB : TyOk E (A :: Γ) B) : TyOk E Γ (.sig A B) := fun c e f => by
  have a₁ := hA f
  refine ⟨?_, ?_, fun _ ρ => ?_⟩ <;> simp only [code, sem_sig]
  · exact sig_good hA hB f
  · exact congrArg (Exp.sig · _) a₁.ty
  · change Code.sig (code E A (e.res ρ)) _ (sndCode E B (code E A (e.res ρ)) _) = _
    rw [a₁.res, sndCode_res, Asg.lift_res]; rfl

theorem TmOk.fst (hA : TyOk E Γ A) (hs : TmOk E Γ s (.sig A B)) : TmOk E Γ (.fst s) A := by
  refine .mk hA fun c e f => ?_
  have s₁ := hs f
  have r := s₁.right
  have e₁ := s₁.code_eq
  simp only [code, sem_sig] at r e₁
  obtain ⟨-, y, z, ev, hy, -⟩ := Code.right_sig.1 r
  simp only [code, val, sem_fst, e₁, ev]
  refine ⟨hy, rfl, fun c' ρ => ?_⟩
  exact (congrArg Value.fst (s₁.val_res ρ)).trans ((Value.res_fst ρ _).symm.trans
    (congrArg (fun v => v.fst.res ρ) ev))

theorem TmOk.snd (hA : TyOk E Γ A) (hB : TyOk E (A :: Γ) B) (hs : TmOk E Γ s (.sig A B)) :
    TmOk E Γ (.snd s) (B.subst (inst (.fst s))) := by
  have hf := TmOk.fst hA hs
  refine .mk (inst_ok hB hA hf) fun c e f => ?_
  have s₁ := hs f
  have f₁ := hf f
  have r := s₁.right
  have e₁ := s₁.code_eq
  simp only [code, sem_sig] at r e₁
  obtain ⟨-, y, z, ev, hy, hz⟩ := Code.right_sig.1 r
  have ec : code E (B.subst (inst (.fst s))) e =
      sndCode E B (code E A e) e c (.id c) (.fst (s.subst e.tm)) y := by
    rw [code, sem_inst B f₁.res, sndCode, Asg.res_id, Code.res_id, f₁.code_eq]
    simp only [val, sem_fst, ev]; rfl
  rw [ec]
  simp only [code, val, sem_snd, e₁, ev]
  refine ⟨hz, rfl, fun c' ρ => ?_⟩
  exact (congrArg Value.snd (s₁.val_res ρ)).trans ((Value.res_snd ρ _).symm.trans
    (congrArg (fun v => v.snd.res ρ) ev))

/-! ## Path induction -/

theorem TmOk.refl (ha : TmOk E Γ a A) : TmOk E Γ (.refl a) (.id A a a) := by
  refine .mk (.id ha ha) fun c e f => ?_
  have a₁ := ha f
  have r := a₁.right
  simp only [code, val, sem_id, sem_refl]
  rw [show (sem E a e).2 = _ from a₁.code_eq]
  refine ⟨reflVal_right a₁.ty.good r, rfl, fun c' ρ => ?_⟩
  have h : code E a (e.res ρ) = (code E A e).res ρ := by
    rw [code, a₁.res ρ, a₁.code_eq]
  rw [show (sem E a (e.res ρ)).2 = _ from h, show (sem E a (e.res ρ)).1 = _ from a₁.val_res ρ,
    ← reflVal_res a₁.ty.good r ρ, Exp.subst_subst]
  rfl

section Family

variable (ha : TmOk E Γ a A) (hC : TyOk E (pathCtx Γ A a) C) {e : Asg c} (f : Fits E Γ e)
include ha f

/-- An assignment with an end and a path is right if the end and the path are. -/
theorem Fits.path {ρ : Map c' c} {y q : Tm S} {vy vq : Value c'}
    (H : (semFamily E C a e).At ρ y q vy vq) : Fits E (pathCtx Γ A a)
      (e.path (code E a e) (a.subst e.tm) (val E a e) ρ y q vy vq) := by
  have a₁ := ha f
  have a₂ := ha (f.at_res ρ)
  obtain ⟨H₁, H₂⟩ := H
  have hT : code E A (e.res ρ) = (code E a e).res ρ := by rw [a₁.ty.res, a₁.code_eq]
  have g : Fits E (A :: Γ) ((e.res ρ).cons y vy ((code E a e).res ρ)) := by
    rw [← hT]; exact (f.at_res ρ).cons a₂.ty (by rw [hT]; exact H₁)
  have hI : TyOk E (A :: Γ) (.id A.wk a.wk (.var 0)) := .id ha.wk (.var .zero)
  have ec : code E (.id A.wk a.wk (.var 0)) ((e.res ρ).cons y vy ((code E a e).res ρ)) =
      .id ((code E a e).res ρ) ((a.subst e.tm).subst ρ.sub) y ((val E a e).res ρ) vy := by
    simp only [code, val, sem_id, sem_wk, sem_var]
    rw [show (sem E A (e.res ρ)).2 = _ from hT, show (sem E a (e.res ρ)).1 = _ from a₁.val_res ρ,
      Exp.subst_subst]
    congr 1
    exact Exp.subst_ren _ _ _
  have := g.cons (hI g) (t := q) (x := vq) (by rw [ec]; exact H₂)
  rw [ec] at this
  exact this

theorem semFamily_res (ρ : Map c' c) :
    semFamily E C a (e.res ρ) = (semFamily E C a e).res ρ := by
  have a₁ := ha f
  simp only [semFamily, jFamily, Family.res, code, val, a₁.res ρ, Code.ty_res]
  congr 1
  · exact (Exp.subst_subst _ _ _).symm
  · rw [Exp.subst_subst, Exp.lift_subst, Exp.lift_subst]; rfl
  · funext c'' τ y q vy vq
    simp only [Asg.path, Asg.res_res, Code.res_res, Value.res_res]
    rw [Map.subst_comp, show a.subst (e.res ρ).tm = _ from (Exp.subst_subst _ _ _).symm]

include hC

theorem semFamily_good (ta : Derivable X.rel (.tm Γ a A))
    (tC : Derivable X.rel (.ty (pathCtx Γ A a) C)) : (semFamily E C a e).Good where
  code := by change (code E a e).Good; rw [(ha f).code_eq]; exact (ha f).ty.good
  ty := rfl
  val := by
    change (code E a e).Rt _ _ _ _; rw [(ha f).code_eq]; exact (ha f).right
  mot h := by
    let Δ : World S X.rel := ⟨Γ, ta.regular.1⟩
    let θ : World.Hom c.world Δ := ⟨e.tm, f.subOk⟩
    have eA : (code E a e).ty = A.subst e.tm := by rw [(ha f).code_eq]; exact (ha f).ty.ty
    have := tC.subStable _ _ (c.world.path h).ok (World.Hom.over (Δ := Δ) ta θ h eA rfl).ok
    rw [show (World.Hom.over (Δ := Δ) ta θ h eA rfl).sub = _ from
      World.Hom.over_sub (Δ := Δ) ta θ h eA rfl] at this
    exact this
  fam H := (hC (Fits.path ha f H)).good
  fam_ty H := (hC (Fits.path ha f H)).ty.trans (by
    change _ = (C.subst (lift (lift e.tm))).subst _
    rw [Exp.subst_subst]
    refine Exp.subst_congr _ ?_
    rintro (_ | _ | i)
    · rfl
    · rfl
    · exact (wk_subst_cons _ _ _).trans (wk_subst_cons _ _ _) |>.symm)
  fam_res H _ τ := by
    refine Eq.trans ?_ ((hC (Fits.path ha f H)).res τ)
    change code E C _ = _
    congr 1
    simp only [Asg.path, Asg.res_cons, Asg.res_res, Code.res, Code.res_res, Value.res_res,
      Map.subst_comp]

end Family

/-- Filling in an end and a path. -/
theorem path_eq (ha : TmOk E Γ a A) (hb : TmOk E Γ b A) (hp : TmOk E Γ p (.id A a b)) {e : Asg c}
    (f : Fits E Γ e) :
    (e.cons (b.subst e.tm) (val E b e) (code E b e)).cons (p.subst e.tm) (val E p e)
        (code E p e) = e.path (code E a e) (a.subst e.tm) (val E a e) (.id c) (b.subst e.tm)
          (p.subst e.tm) (val E b e) (val E p e) := by
  have ep := (hp f).code_eq
  rw [show code E (.id A a b) e = _ from congrArg Prod.snd (sem_id E e A a b)] at ep
  rw [ep, (hb f).code_eq, (ha f).code_eq, Asg.path, Asg.res_id, Code.res_id, Value.res_id,
    Map.subst_id]

theorem sem_path (ha : TmOk E Γ a A) (hb : TmOk E Γ b A) (hp : TmOk E Γ p (.id A a b)) {e : Asg c}
    (f : Fits E Γ e) {k : Kind} (t : Exp S k) : sem E (t.subst (inst₂ b p)) e =
      sem E t (e.path (code E a e) (a.subst e.tm) (val E a e) (.id c) (b.subst e.tm) (p.subst e.tm)
        (val E b e) (val E p e)) := by
  rw [sem_inst₂ t (hb f).res (hp f).res, path_eq ha hb hp f]

theorem path_right (ha : TmOk E Γ a A) (hp : TmOk E Γ p (.id A a b)) {e : Asg c}
    (f : Fits E Γ e) : (Code.id (semFamily E C a e).code (semFamily E C a e).pt (b.subst e.tm)
      (semFamily E C a e).val (val E b e)).Rt c (.id c) (p.subst e.tm) (val E p e) := by
  have := (hp f).right
  rw [show code E (.id A a b) e = _ from congrArg Prod.snd (sem_id E e A a b),
    ← (ha f).code_eq] at this
  exact this

theorem start_ok (ha : TmOk E Γ a A) (hd : TmOk E Γ d (C.subst (inst₂ a (.refl a)))) {e : Asg c}
    (f : Fits E Γ e) :
    (semFamily E C a e).Start (d.subst e.tm) (val E d e) := by
  have := (hd f).right
  rw [code, sem_path ha ha (.refl ha) f C] at this
  simp only [val, sem_refl] at this
  exact this

section J

variable (ha : TmOk E Γ a A) (hb : TmOk E Γ b A) (hp : TmOk E Γ p (.id A a b))
  (hC : TyOk E (pathCtx Γ A a) C) (ta : Derivable X.rel (.tm Γ a A))
  (tC : Derivable X.rel (.ty (pathCtx Γ A a) C))
include ha hb hp hC ta tC

/-- **Path induction.** -/
theorem TmOk.J (hd : TmOk E Γ d (C.subst (inst₂ a (.refl a)))) :
    TmOk E Γ (.J C a d b p) (C.subst (inst₂ b p)) := by
  refine .mk (hC.subst (.path (fun _ _ f => (ha f).ty) ha hb hp)) fun c e f => ?_
  have hD := semFamily_good ha hC f ta tC
  have r := path_right (C := C) ha hp f
  have hq := r
  rw [r.path_link] at hq
  have hx := start_ok ha hd f
  have ec : code E (C.subst (inst₂ b p)) e =
      (semFamily E C a e).fam c (.id c) (b.subst e.tm) (p.subst e.tm) (val E b e) (val E p e) := by
    rw [code, sem_path ha hb hp f C]; rfl
  obtain ⟨-, k⟩ := jVal_spec hD hq hx
  rw [ec]
  refine ⟨?_, ?_, fun c' ρ => ?_⟩
  · rw [show val E (.J C a d b p) e = _ from congrArg Prod.fst (sem_J E e C a d b p)]
    rw [← r.path_link] at k; exact k
  · rw [code, sem_J]
  · simp only [val, sem_J, semFamily_res ha f, (hd f).res ρ, (hp f).res ρ, Value.link_res]
    refine Eq.trans ?_ (jVal_res hD hq hx ρ)
    simp only [Exp.subst_subst]; rfl

omit hb hp in
/-- The computation rule of path induction. -/
theorem TmOk.jBeta (hd : TmOk E Γ d (C.subst (inst₂ a (.refl a)))) :
    TmOk E Γ (.jBeta C a d) (.id (C.subst (inst₂ a (.refl a))) (.J C a d a (.refl a)) d) := by
  have hj := TmOk.J ha ha (.refl ha) hC ta tC hd
  refine .mk (.id hj hd) fun c e f => ?_
  have hD := semFamily_good ha hC f ta tC
  have hx := start_ok ha hd f
  obtain ⟨ζ, -, eζ, r⟩ := jBetaVal_spec hD hx
  have ec : code E (.id (C.subst (inst₂ a (.refl a))) (.J C a d a (.refl a)) d) e =
      code E (.jBeta C a d) e := by
    simp only [code, sem_id, sem_jBeta, sem_path ha ha (.refl ha) f C, val, sem_J, sem_refl]
    rfl
  have ev : val E (.jBeta C a d) e = _ := congrArg Prod.fst (sem_jBeta E e C a d)
  refine ⟨?_, ec.symm, fun c' ρ => ?_⟩
  · rw [ec, ev, show code E (.jBeta C a d) e = _ from congrArg Prod.snd (sem_jBeta E e C a d), eζ]
    exact r
  · simp only [val, sem_jBeta, semFamily_res ha f, (hd f).res ρ]
    refine Eq.trans ?_ (jBetaVal_res hD hx ρ)
    simp only [Exp.subst_subst]; rfl

end J

/-! ## Transport -/

/-- The family of a transport does not use the path. -/
theorem semFamily_wk (E : EdgeVals S) (B : Ty S) (a : Tm S) (e : Asg c) : semFamily E B.wk a e =
    sndFamily (code E a e) (B.subst (lift e.tm)) (sndCode E B (code E a e) e) (a.subst e.tm)
      (val E a e) := by
  simp only [semFamily, sndFamily, jFamily, wk_subst_lift]
  congr 1
  funext c' ρ y q vy vq
  exact congrArg Prod.snd (sem_wk E B _ _ _ _)

theorem TmOk.transport {x : Tm S} (hB : TyOk E (A :: Γ) B) (ha : TmOk E Γ a A) (hb : TmOk E Γ b A)
    (hp : TmOk E Γ p (.id A a b)) (hx : TmOk E Γ x (B.subst (inst a)))
    (tB : Derivable X.rel (.ty (A :: Γ) B)) (ta : Derivable X.rel (.tm Γ a A)) :
    TmOk E Γ (Tm.transport B a b p x) (B.subst (inst b)) := by
  have := TmOk.J ha hb hp hB.wk ta (tB.wk_ty (.pathCtx ta.regular.1 ta.regular.2 ta)) (d := x)
    (by rw [Exp.wk_inst₂]; exact hx)
  rwa [Exp.wk_inst₂] at this

/-! ## Pairs and their computation rules -/

section Pair

variable (hA : TyOk E Γ A) (hB : TyOk E (A :: Γ) B) (ha : TmOk E Γ a A)
  (hb : TmOk E Γ b (B.subst (inst a))) (tA : Derivable X.rel (.ty Γ A))
  (tB : Derivable X.rel (.ty (A :: Γ) B)) {e : Asg c} (f : Fits E Γ e)
include hA hB ha hb tA tB f

theorem pair_parts :
    (Code.sig (code E a e) (B.subst (lift e.tm)) (sndCode E B (code E a e) e)).Good ∧
    Derivable X.rel (.ty ((code E a e).ty :: c.world.ctx) (B.subst (lift e.tm))) ∧
    (code E a e).Rt c (.id c) (a.subst e.tm) (val E a e) ∧
    (sndCode E B (code E a e) e c (.id c) (a.subst e.tm) (val E a e)).Rt c (.id c) (b.subst e.tm)
      (val E b e) := by
  have a₁ := ha f
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [a₁.code_eq]; exact sig_good hA hB f
  · rw [a₁.code_eq, a₁.ty.ty]
    have ok := Derivable.cons c.world.ok (tA.subStable _ _ c.world.ok f.subOk)
    exact tB.subStable _ _ ok (f.subOk.lift ok)
  · rw [a₁.code_eq]; exact a₁.right
  · have := (hb f).right
    rw [code, sem_inst B a₁.res] at this
    rw [sndCode, Asg.res_id, Code.res_id]; exact this

theorem semPair_res (ρ : Map c' c) : semPair E B a b (e.res ρ) = (semPair E B a b e).res ρ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := pair_parts hA hB ha hb tA tB f
  refine Eq.trans ?_ (pairVals_res h₁ h₂ h₃ h₄ ρ)
  simp only [semPair, code, val, (ha f).res ρ, (hb f).res ρ]
  rw [sndCode_res, Asg.lift_res]
  simp only [Exp.subst_subst]; rfl

end Pair

section PairRules

variable (hA : TyOk E Γ A) (hB : TyOk E (A :: Γ) B) (ha : TmOk E Γ a A)
  (hb : TmOk E Γ b (B.subst (inst a))) (tA : Derivable X.rel (.ty Γ A))
  (tB : Derivable X.rel (.ty (A :: Γ) B))
include hA hB ha hb tA tB

/-- **Pairs.** -/
theorem TmOk.pair : TmOk E Γ (.pair B a b) (.sig A B) := by
  refine .mk (.sig hA hB) fun c e f => ?_
  obtain ⟨h₁, h₂, h₃, h₄⟩ := pair_parts hA hB ha hb tA tB f
  obtain ⟨x', y', l, ζ, eq, -, r, -⟩ := pairVals_spec h₁ h₂ h₃ h₄
  have ep : semPair E B a b e = ⟨x', y', l, ζ⟩ := eq
  have ec : code E (.sig A B) e = code E (.pair B a b) e := by
    have := (ha f).code_eq
    simp only [code] at this
    simp only [code, sem_sig, sem_pair, this]
  refine ⟨?_, ec.symm, fun c' ρ => ?_⟩
  · rw [ec]; simp only [code, val, sem_pair, ep]; exact r
  · simp only [val, sem_pair, semPair_res hA hB ha hb tA tB f ρ]; rfl

/-- The computation rule of the first component. -/
theorem TmOk.fstBeta : TmOk E Γ (.fstBeta B a b) (.id A (.fst (.pair B a b)) a) := by
  have hp := TmOk.pair hA hB ha hb tA tB
  refine .mk (.id (.fst hA hp) ha) fun c e f => ?_
  obtain ⟨h₁, h₂, h₃, h₄⟩ := pair_parts hA hB ha hb tA tB f
  obtain ⟨x', y', l, ζ, eq, -, -, r, -⟩ := pairVals_spec h₁ h₂ h₃ h₄
  have ep : semPair E B a b e = ⟨x', y', l, ζ⟩ := eq
  have ec : code E (.id A (.fst (.pair B a b)) a) e = code E (.fstBeta B a b) e := by
    have := (ha f).code_eq
    simp only [code] at this
    simp only [code, sem_id, sem_fstBeta, this, val, sem_fst, sem_pair]; rfl
  refine ⟨?_, ec.symm, fun c' ρ => ?_⟩
  · rw [ec]; simp only [code, val, sem_fstBeta, ep]; exact r
  · simp only [val, sem_fstBeta, semPair_res hA hB ha hb tA tB f ρ]; rfl

/-- The computation rule of the second component. -/
theorem TmOk.sndBeta (ta : Derivable X.rel (.tm Γ a A))
    (tb : Derivable X.rel (.tm Γ b (B.subst (inst a)))) :
    TmOk E Γ (.sndBeta B a b) (.id (B.subst (inst a))
      (Tm.transport B (.fst (.pair B a b)) a (.fstBeta B a b) (.snd (.pair B a b))) b) := by
  have hp := TmOk.pair hA hB ha hb tA tB
  have hf := TmOk.fst hA hp
  have ht := TmOk.transport hB hf ha (.fstBeta hA hB ha hb tA tB) (.snd hA hB hp) tB
    (.fst tA tB (.pair tA tB ta tb))
  refine .mk (.id ht hb) fun c e f => ?_
  obtain ⟨h₁, h₂, h₃, h₄⟩ := pair_parts hA hB ha hb tA tB f
  obtain ⟨x', y', l, ζ, eq, H, r, r', k⟩ := pairVals_spec h₁ h₂ h₃ h₄
  have ep : semPair E B a b e = ⟨x', y', l, ζ⟩ := eq
  have eF : semFamily E B.wk (.fst (.pair B a b)) e = sndFamily (code E a e) (B.subst (lift e.tm))
      (sndCode E B (code E a e) e) ((Exp.fst (.pair B a b)).subst e.tm) x' := by
    rw [semFamily_wk]
    simp only [code, val, sem_fst, sem_pair, ep]; rfl
  have et : val E (Tm.transport B (.fst (.pair B a b)) a (.fstBeta B a b) (.snd (.pair B a b))) e =
      jVal (sndFamily (code E a e) (B.subst (lift e.tm)) (sndCode E B (code E a e) e)
        ((Exp.fst (.pair B a b)).subst e.tm) x') ((Exp.snd (.pair B a b)).subst e.tm) y'
        (a.subst e.tm) ((Exp.fstBeta B a b).subst e.tm) l := by
    rw [← eF, Tm.transport, val, sem_J]
    simp only [val, sem_snd, sem_pair, sem_fstBeta, ep]; rfl
  have eb : code E (B.subst (inst a)) e =
      sndCode E B (code E a e) e c (.id c) (a.subst e.tm) (val E a e) := by
    rw [code, sem_inst B (ha f).res, sndCode, Asg.res_id, Code.res_id]
  have ec : code E (.id (B.subst (inst a)) (Tm.transport B (.fst (.pair B a b)) a (.fstBeta B a b)
      (.snd (.pair B a b))) b) e = code E (.sndBeta B a b) e := by
    simp only [code, val] at eb et
    simp only [code, sem_id, sem_sndBeta, eb, val, et, ep]
  refine ⟨?_, ec.symm, fun c' ρ => ?_⟩
  · have tf : Derivable X.rel (.tm Γ (.fst (.pair B a b)) A) := .fst tA tB (.pair tA tB ta tb)
    have tC := tB.wk_ty (.pathCtx tf.regular.1 tA tf)
    have hD := semFamily_good hf hB.wk f tf tC
    have hx := start_ok (C := B.wk) hf (d := .snd (.pair B a b))
      (by rw [Exp.wk_inst₂]; exact .snd hA hB hp) f
    have es : val E (.snd (.pair B a b)) e = y' := by simp only [val, sem_snd, sem_pair, ep]; rfl
    rw [eF] at hD hx
    rw [es] at hx
    have := k (jVal_spec hD r' hx).1
    rw [ec, show code E (.sndBeta B a b) e = _ from congrArg Prod.snd (sem_sndBeta E e B a b),
      show val E (.sndBeta B a b) e = _ from congrArg Prod.fst (sem_sndBeta E e B a b), ep,
      Tm.transport_subst]
    exact this
  · simp only [val, sem_sndBeta, semPair_res hA hB ha hb tA tB f ρ]; rfl

end PairRules

end Values

end ComputationalPaths.DependentPath
