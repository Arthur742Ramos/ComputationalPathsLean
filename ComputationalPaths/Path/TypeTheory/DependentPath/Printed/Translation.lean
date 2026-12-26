/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Printed.Typing
import ComputationalPaths.Path.TypeTheory.DependentPath.Printed.Terms

/-!
# The printed rules, translated into our calculus

`Exp.tr` sends the types and terms of the printed rules to the calculus of
`DependentPath/Typing.lean`, over the same graph.  The target is `target G`: dependent functions,
the value rule and the expansion path for extensionality, and the elimination rule for pairs, next
to the projections.  It has none of the laws that relate the computation paths.

`Derivable.tr` proves that the translation keeps every rule, for both printed forms of the rules
for pairs.  So whatever is shown not to be a path in the target is not a path by the printed rules
either.
-/

namespace ComputationalPaths.DependentPath.Printed

open TypedPath

universe u

variable {G : Graph.{u}} {k : Kind}

/-- The calculus with the features that the printed rules use, and with no law between the
computation paths. -/
def target (G : Graph.{u}) : Families.{u} G where
  Sym := PEmpty
  Pt F _ := F.elim
  Over _ _ _ := False
  Functions := True
  ExtBeta := True
  ExtEta := True
  Split := True

/-- The translation of types and terms. -/
def Exp.tr : {k : Kind} → Exp G k → DependentPath.Exp (target G) k
  | _, base => .base
  | _, sig A B => .sig A.tr B.tr
  | _, id A a b => .id A.tr a.tr b.tr
  | _, pi A B => .pi A.tr B.tr
  | _, var i => .var i
  | _, vertex v => .vertex v
  | _, edge e => .edge e
  | _, refl a => .refl a.tr
  | _, J C q a b p => DependentPath.Tm.twoEnds C.tr q.tr a.tr b.tr p.tr
  | _, jBeta C q a => DependentPath.Tm.twoEndsBeta C.tr q.tr a.tr
  | _, lam A B b => .lam A.tr B.tr b.tr
  | _, app f a => .app f.tr a.tr
  | _, lamBeta b a => .lamBeta b.tr a.tr
  | _, funext A B f g h => .fnExt A.tr B.tr f.tr g.tr h.tr
  | _, funextBeta A B f g h => DependentPath.Tm.extFamily A.tr B.tr f.tr g.tr h.tr
  | _, funextEta A B f g p => DependentPath.Tm.symm (.id (.pi A.tr B.tr) f.tr g.tr)
      (.fnExt A.tr B.tr f.tr g.tr (DependentPath.Tm.values A.tr B.tr f.tr g.tr p.tr)) p.tr
      (.fnExtEta A.tr B.tr f.tr g.tr p.tr)
  | _, pair B a b => .pair B.tr a.tr b.tr
  | _, split A B C c s => .split A.tr B.tr C.tr c.tr s.tr
  | _, splitBeta A B C c a b => .splitBeta A.tr B.tr C.tr c.tr a.tr b.tr
  | _, fst s => .fst s.tr
  | _, snd s => .snd s.tr
  | _, fstBeta B a b => .fstBeta B.tr a.tr b.tr
  | _, sndBeta B a b => DependentPath.Tm.sndBack B.tr a.tr b.tr
  | _, pairEta A B s => DependentPath.Tm.symm (.sig A.tr B.tr) (DependentPath.Tm.eta B.tr s.tr) s.tr
      (.pairEta A.tr B.tr s.tr)

/-! ## Renaming and substitution -/

namespace Exp

theorem tr_ren_var (t : Exp G k) : ∀ ρ : Nat → Nat,
    (t.ren ρ).tr = t.tr.subst fun i => .var (ρ i) := by
  induction t <;> intro ρ <;>
    simp_all only [ren, tr, DependentPath.Exp.subst, DependentPath.Exp.lift_var_comp,
      DependentPath.Tm.twoEnds_subst, DependentPath.Tm.twoEndsBeta_subst,
      DependentPath.Tm.extFamily_subst, DependentPath.Tm.sndBack_subst,
      DependentPath.Tm.symm_subst, DependentPath.Tm.values_subst]

theorem tr_ren (t : Exp G k) (ρ : Nat → Nat) : (t.ren ρ).tr = t.tr.ren ρ := by
  rw [tr_ren_var, DependentPath.Exp.ren_eq_subst]

theorem tr_lift (σ : Nat → Tm G) :
    (fun i => (lift σ i).tr) = DependentPath.lift fun i => (σ i).tr := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact tr_ren _ _

theorem tr_subst (t : Exp G k) : ∀ σ : Nat → Tm G,
    (t.subst σ).tr = t.tr.subst fun i => (σ i).tr := by
  induction t <;> intro σ <;>
    simp_all only [subst, tr, DependentPath.Exp.subst, tr_lift,
      DependentPath.Tm.twoEnds_subst, DependentPath.Tm.twoEndsBeta_subst,
      DependentPath.Tm.extFamily_subst, DependentPath.Tm.sndBack_subst,
      DependentPath.Tm.symm_subst, DependentPath.Tm.values_subst]

theorem tr_wk (t : Exp G k) : t.wk.tr = t.tr.wk := tr_ren _ _

theorem tr_inst (t : Exp G k) (a : Tm G) :
    (t.subst (inst a)).tr = t.tr.subst (DependentPath.inst a.tr) := by
  rw [tr_subst]
  exact DependentPath.Exp.subst_congr _ (by rintro (_ | i) <;> rfl)

theorem tr_inst₂ (t : Exp G k) (a b : Tm G) :
    (t.subst (inst₂ a b)).tr = t.tr.subst (DependentPath.inst₂ a.tr b.tr) := by
  rw [tr_subst]
  exact DependentPath.Exp.subst_congr _ (by rintro (_ | _ | i) <;> rfl)

theorem tr_inst₃ (t : Exp G k) (a b p : Tm G) :
    (t.subst (inst₃ a b p)).tr = t.tr.subst (DependentPath.inst₃ a.tr b.tr p.tr) := by
  rw [tr_subst]
  exact DependentPath.Exp.subst_congr _ (by rintro (_ | _ | _ | i) <;> rfl)

end Exp

theorem Ty.tr_onRefl (C : Ty G) : (Ty.onRefl C).tr = DependentPath.Ty.onRefl C.tr := by
  rw [Ty.onRefl, Exp.tr_subst]
  exact DependentPath.Exp.subst_congr _ (by rintro (_ | _ | _ | i) <;> rfl)

theorem Ty.tr_onPair (B C : Ty G) : (Ty.onPair B C).tr = C.tr.atPair B.tr := by
  rw [Ty.onPair, Exp.tr_subst]
  refine DependentPath.Exp.subst_congr _ ?_
  rintro (_ | i)
  · simp only [DependentPath.cons_zero, Exp.tr, Exp.tr_ren, DependentPath.Tm.pairVars]
  · rfl

/-! ## The defined operations -/

section Fix

variable {S : Families.{u} G}

theorem wk₃_fixStart (t : DependentPath.Exp S k) (a : DependentPath.Tm S) :
    t.wk.wk.wk.fixStart a = t.wk.wk := by
  rw [DependentPath.Exp.fixStart, wk_subst_lift, wk_subst_lift, DependentPath.Exp.wk_inst]

theorem start_fixStart (t : DependentPath.Exp S k) (a : DependentPath.Tm S) :
    t.wk.wk.fixStart a = (t.subst (DependentPath.inst a)).wk.wk := by
  rw [DependentPath.Exp.fixStart, wk_subst_lift, wk_subst_lift]

theorem end_fixStart (t : DependentPath.Exp S k) (a : DependentPath.Tm S) :
    (t.ren (liftRen Nat.succ)).wk.fixStart a = t.wk := by
  rw [DependentPath.Exp.fixStart, wk_subst_lift, DependentPath.Exp.subst_ren]
  refine congrArg DependentPath.Exp.wk ((DependentPath.Exp.subst_congr _ ?_).trans t.subst_var)
  rintro (_ | i) <;> rfl

end Fix

namespace Tm

theorem tr_symm (A : Ty G) (a b p : Tm G) :
    (symm A a b p).tr = DependentPath.Tm.symm A.tr a.tr b.tr p.tr := by
  simp only [symm, Exp.tr, DependentPath.Tm.twoEnds, Exp.tr_ren, DependentPath.Exp.fixStart,
    DependentPath.Exp.subst]
  rw [← DependentPath.Exp.fixStart, wk₃_fixStart]
  rfl

theorem tr_ap (X : Ty G) (u a b p : Tm G) :
    (ap X u a b p).tr = DependentPath.Tm.ap X.tr u.tr a.tr b.tr p.tr := by
  simp only [ap, Exp.tr, DependentPath.Tm.twoEnds, Exp.tr_ren, DependentPath.Exp.fixStart,
    DependentPath.Exp.subst, DependentPath.Tm.ap, DependentPath.Tm.map,
    DependentPath.Exp.wk_inst₂]
  rw [← DependentPath.Exp.fixStart, ← DependentPath.Exp.fixStart, ← DependentPath.Exp.fixStart,
    wk₃_fixStart, start_fixStart, end_fixStart]

theorem tr_valueAt (B : Ty G) (f g p a : Tm G) :
    (valueAt B f g p a).tr = DependentPath.Tm.valueAt B.tr f.tr g.tr p.tr a.tr := by
  rw [valueAt, tr_ap, Exp.tr_inst]
  simp only [Exp.tr, Exp.tr_ren]
  rfl

theorem tr_values (A B : Ty G) (f g p : Tm G) :
    (values A B f g p).tr = DependentPath.Tm.values A.tr B.tr f.tr g.tr p.tr := by
  simp only [values, Exp.tr, tr_valueAt, Exp.tr_ren, DependentPath.Tm.values]

theorem tr_pullFn (B : Ty G) (a b p : Tm G) :
    (pullFn B a b p).tr = DependentPath.Tm.pullFn B.tr a.tr b.tr p.tr := by
  simp only [pullFn, Exp.tr, DependentPath.Tm.twoEnds, Exp.tr_ren, DependentPath.Exp.fixStart,
    DependentPath.Exp.subst, DependentPath.Tm.pullFn, DependentPath.Ty.arr]
  rw [← DependentPath.Exp.fixStart, end_fixStart, wk_subst_lift, ← DependentPath.Exp.fixStart,
    start_fixStart, wk_subst_lift]
  rfl

theorem tr_pull (B : Ty G) (a b p y : Tm G) :
    (pull B a b p y).tr = DependentPath.Tm.pull B.tr a.tr b.tr p.tr y.tr := by
  rw [pull, Exp.tr, tr_pullFn]; rfl

end Tm

theorem Ty.tr_pointwise (A B : Ty G) (f g : Tm G) :
    (Ty.pointwise A B f g).tr = DependentPath.Ty.pointwise A.tr B.tr f.tr g.tr := by
  simp only [Exp.tr, Exp.tr_ren]

/-! ## The translation keeps the rules -/

/-- The translation of a context. -/
def Ctx.tr (Γ : Ctx G) : DependentPath.Ctx (target G) := Γ.map Exp.tr

theorem Lookup.tr {Γ : Ctx G} {i : Nat} {A : Ty G} (h : Lookup Γ i A) :
    DependentPath.Lookup Γ.tr i A.tr := by
  induction h with
  | zero => rw [Exp.tr_wk]; exact .zero
  | succ _ ih => rw [Exp.tr_wk]; exact .succ ih

/-- The translation of a judgement. -/
def Judgement.tr : Judgement G → DependentPath.Judgement (target G)
  | .ctx Γ => .ctx Γ.tr
  | .ty Γ A => .ty Γ.tr A.tr
  | .tm Γ a A => .tm Γ.tr a.tr A.tr

/-- **The translation keeps every printed rule.** -/
theorem Derivable.tr {P : PairForm} (R : Relations G) {j : Judgement G} (h : Derivable P j) :
    DependentPath.Derivable R j.tr := by
  have hF : (target G).Functions := trivial
  have hE : (target G).ExtBeta := trivial
  have hη : (target G).ExtEta := trivial
  have hS : (target G).Split := trivial
  induction h with
  | nil => exact .nil
  | cons _ _ ih ih' => exact .cons ih ih'
  | var _ l ih => exact .var ih l.tr
  | base _ ih => exact .base ih
  | vertex v _ ih => exact .vertex v ih
  | edge e _ ih => exact .edge e ih
  | id _ _ _ iA ia ib => exact .id iA ia ib
  | refl _ _ iA ia => exact .refl iA ia
  | @J Γ A C q a b p _ _ _ _ _ _ iA iC iq ia ib ip =>
    simp only [Judgement.tr, Ctx.tr, List.map, Exp.tr, Exp.tr_ren, Ty.tr_onRefl] at iC iq
    simp only [Judgement.tr, Exp.tr_inst₃]
    exact .twoEnds iA iC iq ia ip
  | @jBeta Γ A C q a _ _ _ _ iA iC iq ia =>
    simp only [Judgement.tr, Ctx.tr, List.map, Exp.tr, Exp.tr_ren, Ty.tr_onRefl] at iC iq
    simp only [Judgement.tr, Exp.tr, Exp.tr_inst₃, Exp.tr_inst]
    exact .twoEndsBeta iA iC iq ia
  | pi _ _ iA iB => exact .pi hF iA iB
  | app _ _ _ _ iA iB ih ia =>
    simp only [Judgement.tr, Exp.tr_inst]
    exact .app hF iA iB ih ia
  | lam _ _ _ iA iB ib => exact .lam hF iA iB ib
  | lamBeta _ _ _ _ iA iB ib ia =>
    simp only [Judgement.tr, Exp.tr, Exp.tr_inst]
    exact .lamBeta hF iA iB ib ia
  | funext _ _ _ _ _ iA iB ih ig ip =>
    simp only [Judgement.tr, Ty.tr_pointwise] at ip
    exact .fnExt hF iA iB ih ig ip
  | @funextBeta Γ A B f g h _ _ _ _ _ iA iB ih ig ip =>
    simp only [Judgement.tr, Ty.tr_pointwise] at ip
    simp only [Judgement.tr, Exp.tr, Exp.tr_ren, Tm.tr_values]
    exact World.Has.extFamily (Δ := ⟨_, iA.ctx_of_ty⟩) hE ih ig ip
  | @funextEta Γ A B f g p _ _ _ _ _ iA iB ih ig ip =>
    simp only [Judgement.tr, Exp.tr, Tm.tr_values]
    exact World.Has.symm₂ (Δ := ⟨_, iA.ctx_of_ty⟩) (World.Has.fnExtEta₁ hE hη ip)
  | sig _ _ iA iB => exact .sig iA iB
  | pair _ _ _ _ iA iB ia ib =>
    simp only [Judgement.tr, Exp.tr_inst] at ib
    exact .pair iA iB ia ib
  | split _ _ _ _ _ _ iA iB iC ic is =>
    simp only [Judgement.tr, Ty.tr_onPair] at ic
    simp only [Judgement.tr, Exp.tr_inst]
    exact .split hS iA iB iC ic is
  | splitBeta _ _ _ _ _ _ _ iA iB iC ic ia ib =>
    simp only [Judgement.tr, Ty.tr_onPair, Exp.tr_inst] at ic ib
    simp only [Judgement.tr, Exp.tr, Exp.tr_inst, Exp.tr_inst₂]
    exact .splitBeta hS iA iB iC ic ia ib
  | fst _ _ _ _ iA iB is => exact .fst iA iB is
  | snd _ _ _ _ iA iB is =>
    simp only [Judgement.tr, Exp.tr_inst]
    exact .snd iA iB is
  | fstBeta _ _ _ _ _ iA iB ia ib =>
    simp only [Judgement.tr, Exp.tr_inst] at ib
    exact .fstBeta iA iB ia ib
  | sndBeta _ _ _ _ _ iA iB ia ib =>
    simp only [Judgement.tr, Exp.tr_inst] at ib
    simp only [Judgement.tr, Exp.tr, Exp.tr_inst, Tm.tr_pull]
    exact World.Has.sndBack (Δ := ⟨_, iA.ctx_of_ty⟩) hF iB ia ib
  | pairEta _ _ _ _ iA iB is =>
    exact World.Has.symm₂ (Δ := ⟨_, iA.ctx_of_ty⟩) (.pairEta iA iB is)

/-- A path by the printed rules is a path in the target. -/
theorem Connected.tr {P : PairForm} (R : Relations G) {Γ : Ctx G} {A : Ty G} {a b : Tm G}
    (h : Connected P Γ A a b) : DependentPath.Connected R Γ.tr A.tr a.tr b.tr :=
  let ⟨_, h⟩ := h
  ⟨_, h.tr R⟩

end ComputationalPaths.DependentPath.Printed
