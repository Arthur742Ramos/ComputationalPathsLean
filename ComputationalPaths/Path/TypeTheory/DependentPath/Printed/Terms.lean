/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.ExpansionPath
import ComputationalPaths.Path.TypeTheory.DependentPath.Inverses
import ComputationalPaths.Path.TypeTheory.DependentPath.SplitProjectionsTyping
import ComputationalPaths.Path.TypeTheory.DependentPath.ValueRulePath

/-!
# The printed rules, defined in our calculus

Four of the rules in `Printed/Typing.lean` have no literal counterpart in the calculus of
`DependentPath/Typing.lean`.  This file defines their terms there, for any families `S` with
dependent functions, and proves that they have the printed types.

* `Tm.twoEnds`, `Tm.twoEndsBeta`: path induction with two free ends and its computation path.
* `Tm.extFamily`: the path from the family of the values of `fnExt h` to `h`.  The value rule
  `fnExtBeta` of the calculus gives one path for each argument, and extensionality makes one path
  of them.
* `Tm.pull`: transport back along a path, as in the paper, by path induction for functions.
* `Tm.pushFn`: transport along a path, by path induction for functions, and `Connected.pushFn`: it
  is connected to the transport of the calculus.
* `Tm.sndBack`: the path from the second projection of a pair to the second component, transported
  back along `fstBeta`.

The two other differences are directions only: the calculus has the steps `pairEta` and `fnExtEta`
from the expanded term, and the printed rules have them to it.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-! ## Path induction with two free ends -/

/-- Fix the first of three variables, two ends and a path, under the two others. -/
abbrev Exp.fixStart {k : Kind} (t : Exp S k) (a : Tm S) : Exp S k := t.subst (lift (lift (inst a)))

/-- Substitute two ends and a path between them. -/
abbrev inst₃ (a b p : Tm S) : Nat → Tm S := cons p (cons b (cons a .var))

theorem Exp.fixStart_inst₂ {k : Kind} (t : Exp S k) (a b p : Tm S) :
    (t.fixStart a).subst (inst₂ b p) = t.subst (inst₃ a b p) := by
  rw [Exp.subst_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | _ | _ | i)
  · rfl
  · rfl
  · exact Exp.wk_wk_inst₂ a b p
  · rfl

theorem Exp.fixStart_subst {k : Kind} (t : Exp S k) (a : Tm S) (σ : Nat → Tm S) :
    (t.fixStart a).subst (lift (lift σ)) = (t.subst (lift (lift (lift σ)))).fixStart (a.subst σ) := by
  rw [Exp.fixStart, Exp.fixStart, Exp.subst_subst, Exp.lift_subst, Exp.lift_subst, Exp.subst_subst,
    Exp.lift_subst, Exp.lift_subst]
  refine Exp.subst_congr _ fun i => congrFun (congrArg lift (congrArg lift (funext ?_))) i
  rintro (_ | i)
  · rfl
  · exact (Exp.wk_inst (σ i) _).symm

/-- The motive of path induction with two free ends, at the trivial path of a variable. -/
def Ty.onRefl (C : Ty S) : Ty S :=
  C.subst (cons (.refl (.var 0)) (cons (.var 0) (cons (.var 0) fun i => .var (i + 1))))

theorem Ty.onRefl_inst (C : Ty S) (a : Tm S) :
    C.onRefl.subst (inst a) = C.subst (inst₃ a a (.refl a)) := by
  rw [Ty.onRefl, Exp.subst_subst]
  exact Exp.subst_congr _ (by rintro (_ | _ | _ | i) <;> rfl)

namespace Tm

/-- Path induction with two free ends.  The motive `C` has three more variables, two ends and a path
between them, and the case `q` of the trivial path has one more variable. -/
def twoEnds (C : Ty S) (q a b p : Tm S) : Tm S := .J (C.fixStart a) a (q.subst (inst a)) b p

/-- The computation path of `twoEnds`. -/
def twoEndsBeta (C : Ty S) (q a : Tm S) : Tm S := .jBeta (C.fixStart a) a (q.subst (inst a))

@[simp] theorem twoEnds_subst (C : Ty S) (q a b p : Tm S) (σ : Nat → Tm S) :
    (twoEnds C q a b p).subst σ = twoEnds (C.subst (lift (lift (lift σ)))) (q.subst (lift σ))
      (a.subst σ) (b.subst σ) (p.subst σ) := by
  simp only [twoEnds, Exp.subst, Exp.fixStart_subst, inst_subst₁]

@[simp] theorem twoEndsBeta_subst (C : Ty S) (q a : Tm S) (σ : Nat → Tm S) :
    (twoEndsBeta C q a).subst σ =
      twoEndsBeta (C.subst (lift (lift (lift σ)))) (q.subst (lift σ)) (a.subst σ) := by
  simp only [twoEndsBeta, Exp.subst, Exp.fixStart_subst, inst_subst₁]

end Tm

namespace Derivable

variable {Γ : Ctx S} {A C : Ty S} {q a b p : Tm S}

theorem fixStart (hA : Derivable R (ty Γ A)) (ha : Derivable R (tm Γ a A))
    (hC : Derivable R (ty (.id A.wk.wk (.var 1) (.var 0) :: A.wk :: A :: Γ) C)) :
    Derivable R (ty (DependentPath.pathCtx Γ A a) (C.fixStart a)) := by
  have hΓ := hA.ctx_of_ty
  have hσ : SubOk R (A :: Γ) Γ (inst a) := (SubOk.id hΓ).cons (by simpa [Exp.subst_var] using ha)
  have h₁ := hσ.lift (A := A.wk) (by rw [Exp.wk_inst]; exact hΓ.cons hA)
  have h₂ := h₁.lift (A := .id A.wk.wk (.var 1) (.var 0)) (by
    simp only [Exp.subst, wk_subst_lift, Exp.wk_inst]
    exact .pathCtx hΓ hA ha)
  simp only [Exp.subst, wk_subst_lift, Exp.wk_inst] at h₂
  exact hC.subStable _ _ (.pathCtx hΓ hA ha) h₂

variable (hA : Derivable R (ty Γ A))
  (hC : Derivable R (ty (.id A.wk.wk (.var 1) (.var 0) :: A.wk :: A :: Γ) C))
  (hq : Derivable R (tm (A :: Γ) q C.onRefl)) (ha : Derivable R (tm Γ a A))
include hA hC hq ha

omit hC in
private theorem case_ok :
    Derivable R (tm Γ (q.subst (inst a)) ((C.fixStart a).subst (inst₂ a (.refl a)))) := by
  rw [Exp.fixStart_inst₂, ← Ty.onRefl_inst]
  exact .inst_tm hA.ctx_of_ty hq ha

/-- **Path induction with two free ends.** -/
theorem twoEnds (hp : Derivable R (tm Γ p (.id A a b))) :
    Derivable R (tm Γ (Tm.twoEnds C q a b p) (C.subst (inst₃ a b p))) := by
  have := Derivable.J hA ha hp.regular.2.id_inv.2.2 hp (.fixStart hA ha hC) (case_ok hA hq ha)
  rwa [Exp.fixStart_inst₂] at this

theorem twoEndsBeta : Derivable R (tm Γ (Tm.twoEndsBeta C q a) (.id (C.subst (inst₃ a a (.refl a)))
    (Tm.twoEnds C q a a (.refl a)) (q.subst (inst a)))) := by
  have := Derivable.jBeta hA ha (.fixStart hA ha hC) (case_ok hA hq ha)
  rwa [Exp.fixStart_inst₂] at this

end Derivable

/-! ## The value rule as one path between families -/

namespace Tm

/-- The value of `values (fnExt h)` at a new variable, compared with the value of `h`. -/
def extFamilyVar (A B : Ty S) (f g h : Tm S) : Tm S :=
  trans (Ty.valuePath B f g) (.app (values A B f g (.fnExt A B f g h)).wk (.var 0))
    (valueVar B f g (.fnExt A B f g h)) (.app h.wk (.var 0))
    (.lamBeta (valueVar B.wkUnder f.wk g.wk (Exp.fnExt A B f g h).wk) (.var 0))
    (.fnExtBeta A.wk B.wkUnder f.wk g.wk h.wk (.var 0))

/-- The path from the family of the values of `fnExt h` to `h`. -/
def extFamily (A B : Ty S) (f g h : Tm S) : Tm S :=
  .fnExt A (Ty.valuePath B f g) (values A B f g (.fnExt A B f g h)) h
    (.lam A (Ty.valuePath (Ty.valuePath B f g) (values A B f g (.fnExt A B f g h)) h)
      (extFamilyVar A B f g h))

theorem extFamilyVar_subst (A B : Ty S) (f g h : Tm S) (σ : Nat → Tm S) :
    (extFamilyVar A B f g h).subst (lift σ) = extFamilyVar (A.subst σ) (B.subst (lift σ))
      (f.subst σ) (g.subst σ) (h.subst σ) := by
  simp only [extFamilyVar, trans_subst, valueVar_subst, Exp.subst,
    wk_subst_lift, values_subst, wkUnder_subst, lift_zero]

@[simp] theorem extFamily_subst (A B : Ty S) (f g h : Tm S) (σ : Nat → Tm S) :
    (extFamily A B f g h).subst σ = extFamily (A.subst σ) (B.subst (lift σ))
      (f.subst σ) (g.subst σ) (h.subst σ) := by
  simp only [extFamily, Exp.subst, extFamilyVar_subst, values_subst, wk_subst_lift, lift_zero]

end Tm

section Family

variable {Δ : World S R} {A B : Ty S} {f g h : Tm S}

theorem World.Has.extFamilyVar (hE : S.ExtBeta) (hf : Δ.Has f (.pi A B)) (hg : Δ.Has g (.pi A B))
    (hh : Δ.Has h (Ty.pointwise A B f g)) :
    Derivable R (tm (A :: Δ.ctx) (Tm.extFamilyVar A B f g h) (Ty.valuePath (Ty.valuePath B f g)
      (Tm.values A B f g (.fnExt A B f g h)) h)) := by
  obtain ⟨hF, hA, hB⟩ := hf.regular.2.pi_inv
  let Δ' : World S R := Δ.more hA
  have hc : Derivable R (.ctx (A :: Δ.ctx)) := Δ'.ok
  have hf' : Δ'.Has f.wk (.pi A.wk B.wkUnder) := hf.wk_tm hc
  have hg' : Δ'.Has g.wk (.pi A.wk B.wkUnder) := hg.wk_tm hc
  have hh' : Δ'.Has h.wk (Ty.pointwise A.wk B.wkUnder f.wk g.wk) := by
    have := hh.wk_tm hc
    rwa [Exp.wk, Exp.wk, Exp.ren, ← Exp.wkUnder, Ty.valuePath_wkUnder] at this
  have hx : Δ'.Has (.var 0) A.wk := .var hc .zero
  have e := hf'.fnExt₁ hg' hh'
  have h₁ := World.Has.valuesBeta₂ e hx
  have h₂ := e.values
  have h₃ := hh'.family_app hx
  have h₄ : Δ'.Has (.fnExtBeta A.wk B.wkUnder f.wk g.wk h.wk (.var 0)) _ :=
    .fnExtBeta hF hE (hA.wk_ty hc) (.wkUnder hc hA hB) hf' hg' hh' hx (e.valueAt₁ hx) h₃
  have := h₁.trans₂ h₄
  rw [wkUnder_inst_zero] at this
  have ev : (Tm.values A B f g (.fnExt A B f g h)).wk =
      Tm.values A.wk B.wkUnder f.wk g.wk (.fnExt A.wk B.wkUnder f.wk g.wk h.wk) := Tm.values_ren ..
  change Derivable R (tm _ _ (.id (Ty.valuePath B f g)
    (.app (Tm.values A B f g (.fnExt A B f g h)).wk (.var 0)) (.app h.wk (.var 0))))
  rw [Tm.extFamilyVar, ev]
  exact this

theorem World.Has.extFamily (hE : S.ExtBeta) (hf : Δ.Has f (.pi A B)) (hg : Δ.Has g (.pi A B))
    (hh : Δ.Has h (Ty.pointwise A B f g)) : Δ.Has (Tm.extFamily A B f g h)
      (.id (Ty.pointwise A B f g) (Tm.values A B f g (.fnExt A B f g h)) h) := by
  obtain ⟨hF, hA, -⟩ := hf.regular.2.pi_inv
  have hv := (hf.fnExt₁ hg hh).values
  exact hv.fnExt₁ hh (.lam hF hA (Ty.valuePath_ok hv hh)
    (World.Has.extFamilyVar hE hf hg hh))

/-- The value of `extFamily` at `a` is made of the computation of a function and the value rule. -/
theorem Connected.extFamily_at (hE : S.ExtBeta) (hf : Δ.Has f (.pi A B)) (hg : Δ.Has g (.pi A B))
    (hh : Δ.Has h (Ty.pointwise A B f g)) {a : Tm S} (ha : Δ.Has a A) :
    Connected R Δ.ctx (.id (.id (B.subst (inst a)) (.app f a) (.app g a))
        (.app (Tm.values A B f g (.fnExt A B f g h)) a) (.app h a))
      (Tm.valueAt (Ty.valuePath B f g) (Tm.values A B f g (.fnExt A B f g h)) h
        (Tm.extFamily A B f g h) a)
      (Tm.trans (.id (B.subst (inst a)) (.app f a) (.app g a))
        (.app (Tm.values A B f g (.fnExt A B f g h)) a)
        (Tm.valueAt B f g (.fnExt A B f g h) a) (.app h a)
        (.lamBeta (Tm.valueVar B f g (.fnExt A B f g h)) a) (.fnExtBeta A B f g h a)) := by
  obtain ⟨hF, hA, -⟩ := hf.regular.2.pi_inv
  have hv := (hf.fnExt₁ hg hh).values
  have hk := World.Has.extFamilyVar hE hf hg hh
  have hl := Derivable.lam hF hA (Ty.valuePath_ok hv hh) hk
  have e₁ := Connected.fnExtBeta hF Δ.ok hA (Ty.valuePath_ok hf hg) hE hv hh hl ha
  have e₂ := World.lam_app hF hA hk ha
  have eT : (Ty.valuePath B f g).subst (inst a) = .id (B.subst (inst a)) (.app f a) (.app g a) := by
    simp only [Exp.subst, Exp.wk_inst]; rfl
  have eU : (Ty.valuePath (Ty.valuePath B f g) (Tm.values A B f g (.fnExt A B f g h)) h).subst
      (inst a) = .id (.id (B.subst (inst a)) (.app f a) (.app g a))
        (.app (Tm.values A B f g (.fnExt A B f g h)) a) (.app h a) := by
    rw [Exp.subst, eT]; simp only [Exp.subst, Exp.wk_inst]; rfl
  rw [eT] at e₁
  rw [eU] at e₂
  have e₃ : (Tm.extFamilyVar A B f g h).subst (inst a) = Tm.trans
      (.id (B.subst (inst a)) (.app f a) (.app g a))
        (.app (Tm.values A B f g (.fnExt A B f g h)) a)
        (Tm.valueAt B f g (.fnExt A B f g h) a) (.app h a)
        (.lamBeta (Tm.valueVar B f g (.fnExt A B f g h)) a) (.fnExtBeta A B f g h a) := by
    have ev : ∀ q : Tm S, (Tm.valueVar B f g q).subst (inst a) = Tm.valueAt B f g q a := fun q => by
      rw [Tm.valueVar, Tm.valueAt_subst]
      simp only [Exp.wk_inst, wkUnder_lift_inst, Exp.subst]
      rfl
    rw [Tm.extFamilyVar, Tm.trans_subst, eT, ev]
    simp only [Exp.subst, Exp.wk_inst, wkUnder_lift_inst, Tm.valueVar_subst]
    rfl
  rw [e₃] at e₂
  exact e₁.then e₂

end Family

/-! ## Transport back along a path -/

namespace Tm

/-- Transport back along a path `p` from `x` to `y`, as a function from `B[y]` to `B[x]`. -/
def pullFn (B : Ty S) (x y p : Tm S) : Tm S :=
  .J (Ty.arr B.wk (B.subst (inst x)).wk.wk) x
    (.lam (B.subst (inst x)) (B.subst (inst x)).wk (.var 0)) y p

/-- Transport `w : B[y]` back along a path `p` from `x` to `y`. -/
def pull (B : Ty S) (x y p w : Tm S) : Tm S := .app (pullFn B x y p) w

/-- `pullPush` for the trivial path. -/
def pullPushRefl (B : Ty S) (x z : Tm S) : Tm S :=
  let K := B.subst (inst x)
  let t := transport B x x (.refl x) z
  symm K (pull B x x (.refl x) t) z
    (trans K (pull B x x (.refl x) t) (.app (.lam K K.wk (.var 0)) t) z
      (happly K (pullFn B x x (.refl x)) (.lam K K.wk (.var 0))
        (.jBeta (Ty.arr B.wk K.wk.wk) x (.lam K K.wk (.var 0))) t)
      (trans K (.app (.lam K K.wk (.var 0)) t) t z (.lamBeta (.var 0) t) (.jBeta B.wk x z)))

/-- The path from `z : B[x]` to its transport along a path `p` from `x` to `y` and back. -/
def pullPush (B : Ty S) (x y p z : Tm S) : Tm S :=
  .J (.id (B.subst (inst x)).wk.wk z.wk.wk (pull B.wkUnder.wkUnder x.wk.wk (.var 1) (.var 0)
    (transport B.wkUnder.wkUnder x.wk.wk (.var 1) (.var 0) z.wk.wk))) x (pullPushRefl B x z) y p

/-- The path from the second projection of a pair to the second component, transported back along
the step `fstBeta`. -/
def sndBack (B : Ty S) (a b : Tm S) : Tm S :=
  let c := Exp.fst (.pair B a b)
  let s := Exp.snd (.pair B a b)
  trans (B.subst (inst c)) s
    (pull B c a (.fstBeta B a b) (transport B c a (.fstBeta B a b) s))
    (pull B c a (.fstBeta B a b) b) (pullPush B c a (.fstBeta B a b) s)
    (cong (B.subst (inst c)) (pullFn B c a (.fstBeta B a b))
      (transport B c a (.fstBeta B a b) s) b (.sndBeta B a b))

@[simp] theorem pullFn_subst (B : Ty S) (x y p : Tm S) (σ : Nat → Tm S) :
    (pullFn B x y p).subst σ =
      pullFn (B.subst (lift σ)) (x.subst σ) (y.subst σ) (p.subst σ) := by
  simp only [pullFn, Exp.subst, Ty.arr_subst, wk_subst_lift, inst_subst₁]; rfl

@[simp] theorem pull_subst (B : Ty S) (x y p w : Tm S) (σ : Nat → Tm S) :
    (pull B x y p w).subst σ =
      pull (B.subst (lift σ)) (x.subst σ) (y.subst σ) (p.subst σ) (w.subst σ) := by
  simp only [pull, Exp.subst, pullFn_subst]

@[simp] theorem pullPushRefl_subst (B : Ty S) (x z : Tm S) (σ : Nat → Tm S) :
    (pullPushRefl B x z).subst σ = pullPushRefl (B.subst (lift σ)) (x.subst σ) (z.subst σ) := by
  simp only [pullPushRefl, symm_subst, trans_subst, happly_subst, pull_subst, pullFn_subst,
    transport_subst, Exp.subst, Ty.arr_subst, wk_subst_lift, inst_subst₁]
  rfl

@[simp] theorem pullPush_subst (B : Ty S) (x y p z : Tm S) (σ : Nat → Tm S) :
    (pullPush B x y p z).subst σ = pullPush (B.subst (lift σ)) (x.subst σ) (y.subst σ)
      (p.subst σ) (z.subst σ) := by
  simp only [pullPush, Exp.subst, pull_subst, transport_subst, pullPushRefl_subst, wk_subst_lift,
    wkUnder₂_subst, inst_subst₁]
  rfl

@[simp] theorem sndBack_subst (B : Ty S) (a b : Tm S) (σ : Nat → Tm S) :
    (sndBack B a b).subst σ = sndBack (B.subst (lift σ)) (a.subst σ) (b.subst σ) := by
  simp only [sndBack, trans_subst, pull_subst, transport_subst, pullPush_subst, cong_subst,
    pullFn_subst, Exp.subst, inst_subst₁]

end Tm

section Pull

variable {Δ : World S R} {A B : Ty S} {a b p w x y z : Tm S}

theorem Ty.pull_motive_inst (B : Ty S) (x b q : Tm S) :
    (Ty.arr B.wk (B.subst (inst x)).wk.wk).subst (inst₂ b q) =
      Ty.arr (B.subst (inst b)) (B.subst (inst x)) := by
  rw [Ty.arr_subst, Exp.wk_inst₂, Exp.wk_wk_inst₂]

variable (hF : S.Functions) (hB : Derivable R (ty (A :: Δ.ctx) B))
include hF hB

private theorem idFn_ok (hx : Δ.Has x A) :
    Δ.Has (.lam (B.subst (inst x)) (B.subst (inst x)).wk (.var 0))
      (Ty.arr (B.subst (inst x)) (B.subst (inst x))) :=
  have hK := Derivable.inst_ty Δ.ok hB hx
  have hc := Δ.ok.cons hK
  .lam hF hK (hK.wk_ty hc) (.var hc .zero)

private theorem pull_motive_ok (hx : Δ.Has x A) :
    Derivable R (ty (Δ.path hx).ctx (Ty.arr B.wk (B.subst (inst x)).wk.wk)) := by
  have hA := hx.regular.2
  have hK := Derivable.inst_ty Δ.ok hB hx
  have h₁ : Derivable R (ty (Δ.path hx).ctx B.wk) := hB.wk_ty (Δ.path hx).ok
  have h₂ : Derivable R (ty (Δ.path hx).ctx (B.subst (inst x)).wk.wk) := .wk₂_ty Δ.ok hA hx hK
  exact .pi hF h₁ (h₂.wk_ty ((Δ.path hx).ok.cons h₁))

theorem World.Has.pullFn (hp : Δ.Has p (.id A x y)) :
    Δ.Has (Tm.pullFn B x y p) (Ty.arr (B.subst (inst y)) (B.subst (inst x))) := by
  obtain ⟨hA, hx, hy⟩ := hp.regular.2.id_inv
  have := Derivable.J hA hx hy hp (pull_motive_ok hF hB hx) (d := .lam (B.subst (inst x))
    (B.subst (inst x)).wk (.var 0)) (by rw [Ty.pull_motive_inst]; exact idFn_ok hF hB hx)
  rwa [Ty.pull_motive_inst] at this

theorem World.Has.pull (hp : Δ.Has p (.id A x y)) (hw : Δ.Has w (B.subst (inst y))) :
    Δ.Has (Tm.pull B x y p w) (B.subst (inst x)) := (hp.pullFn hF hB).arr_app hw

omit hF in
theorem World.Has.push (hp : Δ.Has p (.id A x y)) (hz : Δ.Has z (B.subst (inst x))) :
    Δ.Has (Tm.transport B x y p z) (B.subst (inst y)) :=
  let ⟨hA, hx, hy⟩ := hp.regular.2.id_inv
  .transport Δ.ok hA hB hx hy hp hz

theorem World.Has.pullPushRefl (hx : Δ.Has x A) (hz : Δ.Has z (B.subst (inst x))) :
    Δ.Has (Tm.pullPushRefl B x z) (.id (B.subst (inst x)) z
      (Tm.pull B x x (.refl x) (Tm.transport B x x (.refl x) z))) := by
  have hA := hx.regular.2
  have hK := hz.regular.2
  have hr : Δ.Has (.refl x) (.id A x x) := .refl hA hx
  have ht := hr.push hB hz
  have h₁ := Derivable.jBeta hA hx (pull_motive_ok hF hB hx) (d := .lam (B.subst (inst x))
    (B.subst (inst x)).wk (.var 0)) (by rw [Ty.pull_motive_inst]; exact idFn_ok hF hB hx)
  rw [Ty.pull_motive_inst] at h₁
  have h₂ := Derivable.lamBeta hF hK (hK.wk_ty (Δ.ok.cons hK)) (.var (Δ.ok.cons hK) .zero) ht
  rw [Exp.wk_inst] at h₂
  have h₃ := Derivable.jBeta hA hx (C := B.wk) (hB.wk_ty (Δ.path hx).ok) (d := z) (by
    rw [Exp.wk_inst₂]; exact hz)
  rw [Exp.wk_inst₂] at h₃
  exact ((World.Has.happly h₁ ht).trans₂ (World.Has.trans₂ h₂ h₃)).symm₂

theorem World.Has.pullPush (hp : Δ.Has p (.id A x y)) (hz : Δ.Has z (B.subst (inst x))) :
    Δ.Has (Tm.pullPush B x y p z) (.id (B.subst (inst x)) z
      (Tm.pull B x y p (Tm.transport B x y p z))) := by
  obtain ⟨hA, hx, hy⟩ := hp.regular.2.id_inv
  have hq := Hom.path_ok hx
  have hB' : Derivable R (ty (A.wk.wk :: (Δ.path hx).ctx) B.wkUnder.wkUnder) :=
    .wkUnder₂ Δ.ok hA hx hB
  have hz' := hz.wk₂ hx
  have eK : B.wkUnder.wkUnder.subst (inst x.wk.wk) = (B.subst (inst x)).wk.wk := by
    rw [wkUnder_inst, wkUnder_inst]
  have ht := World.Has.pull hF hB' hq (hq.push hB' (by rwa [eK]))
  rw [eK] at ht
  have hM := Derivable.id hz'.regular.2 hz' ht
  have eM : ∀ b q : Tm S, (Exp.id (B.subst (inst x)).wk.wk z.wk.wk
      (Tm.pull B.wkUnder.wkUnder x.wk.wk (.var 1) (.var 0)
        (Tm.transport B.wkUnder.wkUnder x.wk.wk (.var 1) (.var 0) z.wk.wk))).subst (inst₂ b q) =
      .id (B.subst (inst x)) z (Tm.pull B x b q (Tm.transport B x b q z)) := fun b q => by
    simp only [Exp.subst, Tm.pull_subst, Tm.transport_subst, Exp.wk_wk_inst₂,
      wkUnder_lift_inst₂]
    rfl
  have := Derivable.J hA hx hy hp hM (d := Tm.pullPushRefl B x z) (by
    rw [eM]; exact World.Has.pullPushRefl hF hB hx hz)
  rw [eM] at this
  exact this

theorem World.Has.sndBack (ha : Δ.Has a A) (hb : Δ.Has b (B.subst (inst a))) :
    Δ.Has (Tm.sndBack B a b) (.id (B.subst (inst (.fst (.pair B a b)))) (.snd (.pair B a b))
      (Tm.pull B (.fst (.pair B a b)) a (.fstBeta B a b) b)) := by
  have hA := ha.regular.2
  have hs : Δ.Has (.pair B a b) (.sig A B) := .pair hA hB ha hb
  have h₁ : Δ.Has (.fstBeta B a b) _ := .fstBeta hA hB ha hb
  have h₂ : Δ.Has (.sndBeta B a b) _ := .sndBeta hA hB ha hb
  exact (h₁.pullPush hF hB (.snd hA hB hs)).trans₂ (World.Has.cong (h₁.pullFn hF hB) h₂)

end Pull

/-! ## Transport as a function, and the comparison with our operations -/

/-- Transport along a path `p` from `x` to `y`, as a function from `B[x]` to `B[y]`. -/
def Tm.pushFn (B : Ty S) (x y p : Tm S) : Tm S :=
  .J (Ty.arr (B.subst (inst x)).wk.wk B.wk) x
    (.lam (B.subst (inst x)) (B.subst (inst x)).wk (.var 0)) y p

theorem Tm.pushFn_subst (B : Ty S) (x y p : Tm S) (σ : Nat → Tm S) :
    (pushFn B x y p).subst σ =
      pushFn (B.subst (lift σ)) (x.subst σ) (y.subst σ) (p.subst σ) := by
  simp only [pushFn, Exp.subst, Ty.arr_subst, wk_subst_lift, inst_subst₁]; rfl

section Push

variable {Δ : World S R} {A B : Ty S} {a b p q x y z : Tm S}

private theorem push_motive_inst (B : Ty S) (x b q : Tm S) :
    (Ty.arr (B.subst (inst x)).wk.wk B.wk).subst (inst₂ b q) =
      Ty.arr (B.subst (inst x)) (B.subst (inst b)) := by
  rw [Ty.arr_subst, Exp.wk_wk_inst₂, Exp.wk_inst₂]

variable (hF : S.Functions) (hB : Derivable R (ty (A :: Δ.ctx) B))
include hF hB

private theorem push_motive_ok (hx : Δ.Has x A) :
    Derivable R (ty (Δ.path hx).ctx (Ty.arr (B.subst (inst x)).wk.wk B.wk)) := by
  have h₁ : Derivable R (ty (Δ.path hx).ctx B.wk) := hB.wk_ty (Δ.path hx).ok
  have h₂ : Derivable R (ty (Δ.path hx).ctx (B.subst (inst x)).wk.wk) :=
    .wk₂_ty Δ.ok hx.regular.2 hx (.inst_ty Δ.ok hB hx)
  exact .pi hF h₂ (h₁.wk_ty ((Δ.path hx).ok.cons h₂))

theorem World.Has.pushFn (hp : Δ.Has p (.id A x y)) :
    Δ.Has (Tm.pushFn B x y p) (Ty.arr (B.subst (inst x)) (B.subst (inst y))) := by
  obtain ⟨hA, hx, hy⟩ := hp.regular.2.id_inv
  have := Derivable.J hA hx hy hp (push_motive_ok hF hB hx) (d := .lam (B.subst (inst x))
    (B.subst (inst x)).wk (.var 0)) (by rw [push_motive_inst]; exact idFn_ok hF hB hx)
  rwa [push_motive_inst] at this

/-- **Transport as a function is transport.** -/
theorem Connected.pushFn (hp : Δ.Has p (.id A x y)) (hz : Δ.Has z (B.subst (inst x))) :
    Connected R Δ.ctx (B.subst (inst y)) (.app (Tm.pushFn B x y p) z)
      (Tm.transport B x y p z) := by
  obtain ⟨hA, hx, hy⟩ := hp.regular.2.id_inv
  have hK := hz.regular.2
  have hq := Hom.path_ok hx
  have hB' : Derivable R (ty (A.wk.wk :: (Δ.path hx).ctx) B.wkUnder.wkUnder) :=
    .wkUnder₂ Δ.ok hA hx hB
  have eK : B.wkUnder.wkUnder.subst (inst x.wk.wk) = (B.subst (inst x)).wk.wk := by
    rw [wkUnder_inst, wkUnder_inst]
  have hz' : (Δ.path hx).Has z.wk.wk (B.wkUnder.wkUnder.subst (inst x.wk.wk)) := by
    rw [eK]; exact hz.wk₂ hx
  have h₁ := (World.Has.pushFn hF hB' hq).arr_app hz'
  have h₂ := hq.push hB' hz'
  have := along hp hx h₁ h₂ (by
    simp only [wkUnder_end, Exp.subst, Tm.pushFn_subst, Tm.transport_subst, Exp.wk_wk_inst₂,
      wkUnder_lift_inst₂, inst₂_one, inst₂_zero]
    rw [Exp.wk_inst₂]
    have e₁ := Derivable.jBeta hA hx (push_motive_ok hF hB hx) (d := .lam (B.subst (inst x))
      (B.subst (inst x)).wk (.var 0)) (by rw [push_motive_inst]; exact idFn_ok hF hB hx)
    rw [push_motive_inst] at e₁
    have e₂ := Derivable.lamBeta hF hK (hK.wk_ty (Δ.ok.cons hK)) (.var (Δ.ok.cons hK) .zero) hz
    rw [Exp.wk_inst] at e₂
    have e₃ := Derivable.jBeta hA hx (C := B.wk) (hB.wk_ty (Δ.path hx).ok) (d := z) (by
      rw [Exp.wk_inst₂]; exact hz)
    rw [Exp.wk_inst₂] at e₃
    have e₀ : Connected R Δ.ctx (Ty.arr (B.subst (inst x)) (B.subst (inst x)))
      (Tm.pushFn B x x (.refl x)) _ := ⟨_, e₁⟩
    have e₀ := e₀.fn_app hz
    rw [Exp.wk_inst] at e₀
    exact (e₀.then ⟨_, e₂⟩).then (Connected.flip ⟨_, e₃⟩))
  simp only [wkUnder_end, Exp.subst, Tm.pushFn_subst, Tm.transport_subst, Exp.wk_wk_inst₂,
    wkUnder_lift_inst₂, inst₂_one, inst₂_zero] at this
  rwa [Exp.wk_inst₂] at this

end Push

/-- The inverse of the inverse of a path. -/
theorem Connected.symm_symm₂ {Δ : World S R} {A : Ty S} {a b p : Tm S}
    (hp : Δ.Has p (.id A a b)) : Connected R Δ.ctx (.id A a b)
      (Tm.symm A b a (Tm.symm A a b p)) p :=
  ⟨_, hp.symmSymm⟩

end ComputationalPaths.DependentPath
