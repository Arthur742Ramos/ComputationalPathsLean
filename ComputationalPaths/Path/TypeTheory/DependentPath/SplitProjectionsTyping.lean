/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.EtaCorrected
import ComputationalPaths.Path.TypeTheory.DependentPath.SplitProjections

/-!
# The projections from the elimination rule have the right types

Each term of `SplitProjections.lean` has the type that the rule for the projections with the same
name asks for, with the new projections in place of the old ones.  So a calculus with the
elimination rule of pairs has projections, their computations, the eta step and the triangle rule,
and needs no rule of its own for the triangle.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G} {Δ : World S R}
variable {A B C X Y : Ty S} {a b c e k m n p p' q s : Tm S}

namespace World.Has

/-! ## Paths -/

theorem symmSymm (hp : Δ.Has p (.id A a b)) : Δ.Has (Tm.symmSymm A a b p)
    (.id (.id A a b) (Tm.symm A b a (Tm.symm A a b p)) p) := by
  have ha : Δ.Has a A := hp.regular.2.id_inv.2.1
  have h₂ := Hom.path_ok ha
  have := (World.exists_J ha h₂.symm₂.symm₂ h₂ (e := Tm.symmSymmRefl A a) (by
    simpa [Exp.subst, Tm.symmSymmRefl] using (srefl ha).compI.trans₂ (srefl ha))).1 hp
  simpa [Exp.subst, Tm.symmSymm] using this

theorem forthBack (hC : Derivable R (ty (A :: Δ.ctx) C)) (hp : Δ.Has p (.id A a b))
    (hn : Δ.Has n (C.subst (inst b))) : Δ.Has (Tm.forthBack A C a b p n)
      (.id (C.subst (inst b)) (Tm.transport C a b p (Tm.transportBack A C a b p n)) n) := by
  have M := PairRules.derivable (S := S) R
  obtain ⟨_, ha, hb⟩ := hp.regular.2.id_inv
  have hm := M.transportBack hC ha hb hp hn
  have hp' : Δ.Has _ _ := hp.symm₂.symm₂
  have hu : Derivable R (tm (pathCtx Δ.ctx (.id A a b) (Tm.symm A b a (Tm.symm A a b p)))
      (Tm.transport C.wkUnder.wkUnder a.wk.wk b.wk.wk (.var 1) (Tm.transportBack A C a b p n).wk.wk)
        (C.subst (inst b)).wk.wk) := by
    have := M.transport (M.ty_wkUnder₂ hC ha hp') (M.wk₂ ha hp') (M.wk₂ hb hp') (M.endVar hp')
      (z := (Tm.transportBack A C a b p n).wk.wk)
      (by rw [wkUnder_inst, wkUnder_inst]; exact M.wk₂ hm hp')
    rwa [wkUnder_inst, wkUnder_inst] at this
  have h₁ := M.map hp' hp hp.symmSymm hu
  simp only [Derivable.transport_subst, wkUnder_lift_inst₂, Exp.wk_wk_inst₂, Exp.subst,
    inst₂_one] at h₁
  have h₁ : Δ.Has _ _ := h₁
  have h₂ : Δ.Has _ _ := M.backForth hC hb ha hp.symm₂ hn
  exact h₁.symm₂.trans₂ h₂

theorem apRefl {hY : Derivable R (ty Δ.ctx Y)}
    (hk : (Δ.more hY).Has k X.wk) (ha : Δ.Has a Y) : Δ.Has (Tm.apRefl X k a)
      (.id (.id X (k.subst (inst a)) (k.subst (inst a))) (Tm.ap X k a a (.refl a))
        (.refl (k.subst (inst a)))) := by
  have M := PairRules.derivable (S := S) R
  have h₀ := World.Has.at₁ hk ha
  have hu : Derivable R (tm (pathCtx Δ.ctx Y a) k.wk X.wk.wk) := hk.wk_tm (Δ.path ha).ok
  have := M.jBeta ha (M.ty_id (M.wk₂ h₀ ha) hu) (d := .refl (k.subst (inst a)))
    (by simpa [Exp.subst, Exp.wk_inst₂] using M.refl h₀)
  simpa [Exp.subst, Tm.apRefl, Tm.ap, Tm.map, Exp.wk_inst₂] using this

section Natural

variable {hA : Derivable R (ty Δ.ctx A)} (hk : (Δ.more hA).Has k A.wk)
  (hm : (Δ.more hA).Has m (.id A.wk k (.var 0)))
include hm

theorem familyAt (ha : Δ.Has a A) : Δ.Has (m.subst (inst a)) (.id A (k.subst (inst a)) a) := by
  have := Derivable.inst_tm Δ.ok hm ha
  simpa only [Exp.subst, Exp.wk_inst, inst_zero] using this

include hk

theorem natural (hq : Δ.Has q (.id A a b)) : Δ.Has (Tm.natural A k m a b q)
    (.id (.id A (k.subst (inst a)) b)
      (Tm.trans A (k.subst (inst a)) (k.subst (inst b)) b (Tm.ap A k a b q) (m.subst (inst b)))
      (Tm.trans A (k.subst (inst a)) a b (m.subst (inst a)) q)) := by
  have ha := hq.regular.2.id_inv.2.1
  have hx := World.Has.at₁ hk ha
  have hn := familyAt hm ha
  have hc := (Δ.path ha).ok
  have h₂ := Hom.path_ok ha
  have e₀ : ∀ {i : Kind} (t : Exp S i), t.subst (Hom.back ha).sub = t.wk.wk :=
    fun t => Hom.subst_back t ha
  have h₃ := h₂
  rw [← e₀, ← e₀] at h₃
  have h₁ := World.Has.ap_over hA hk ha h₃
  have e₁ : k.subst (lift (Hom.back ha).sub) = k.subst (lift fun i => .var (i + 2)) := rfl
  have e₂ : (k.subst (lift fun i => .var (i + 2))).subst (inst (.var 1)) = k.wk := by
    rw [Exp.subst_subst, Exp.wk, Exp.ren_eq_subst]
    exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)
  have e₃ : (k.subst (lift fun i => .var (i + 2))).subst (inst a.wk.wk) =
      (k.subst (inst a)).wk.wk := by
    rw [← subst_shift₂ (k.subst (inst a)), inst_subst₁, subst_shift₂]
  rw [e₁, e₀, e₀, e₂, e₃] at h₁
  have hm' : (Δ.path ha).Has m.wk (.id A.wk.wk k.wk (.var 1)) := hm.wk_tm hc
  have e₄ : ∀ a b p : Tm S, (k.subst (lift fun i => .var (i + 2))).subst (lift (inst₂ b p)) =
      k := fun a b p => by
    rw [Exp.subst_subst, Exp.lift_subst]
    refine (Exp.subst_congr _ ?_).trans k.subst_var
    rintro (_ | i) <;> rfl
  have r₁ : Δ.Has _ _ := apRefl hk ha
  have := (World.exists_J ha (h₁.trans₂ hm') ((hn.wk₂ ha).trans₂ h₂)
    (e := Tm.naturalRefl A k m a) (by
      simp only [Exp.subst, Tm.trans_subst, Tm.ap_subst, Exp.wk_inst₂, Exp.wk_inst, e₄ a,
        inst₂_one, inst₂_zero]
      exact ((hn.compR r₁).trans₂ hn.lunit).trans₂ hn.runit.symm₂)).1 hq
  rw [Tm.natural]
  simpa only [Exp.subst, Tm.trans_subst, Tm.ap_subst, Exp.wk_inst₂, Exp.wk_inst, e₄ a,
        inst₂_one, inst₂_zero] using this

end Natural

theorem cancelInv (hp : Δ.Has p (.id A a b)) (hq : Δ.Has q (.id A b c)) :
    Δ.Has (Tm.cancelInv A a b c p q) (.id (.id A a b)
      (Tm.trans A a c b (Tm.trans A a b c p q) (Tm.symm A b c q)) p) :=
  (hp.assoc hq hq.symm₂).trans₂ ((hp.compL hq.rinv).trans₂ hp.runit)

theorem cancelRight (hp : Δ.Has p (.id A a b)) (hp' : Δ.Has p' (.id A a b))
    (hq : Δ.Has q (.id A b c))
    (he : Δ.Has e (.id (.id A a c) (Tm.trans A a b c p q) (Tm.trans A a b c p' q))) :
    Δ.Has (Tm.cancelRight A a b c p p' q e) (.id (.id A a b) p p') :=
  (hp.cancelInv hq).symm₂.trans₂ ((hq.symm₂.compR he).trans₂ (hp'.cancelInv hq))

end World.Has

/-! ## The terms after filling in -/

section Subst

variable (A B : Ty S) (a b s : Tm S)

theorem Tm.splitSndTy_inst : (Tm.splitSndTy A B).subst (inst s) =
    B.subst (inst (Tm.splitFst A B s)) := by
  simp only [Tm.splitSndTy, Derivable.inst_subst, Tm.splitFst_subst, wkUnder_lift_inst,
    Exp.wk_inst, Exp.subst, inst_zero]

theorem Tm.splitSndTy_atPair : (Tm.splitSndTy A B).atPair B =
    B.wkUnder.wkUnder.subst (inst (Tm.splitFst A.wk.wk B.wkUnder.wkUnder (Tm.pairVars B))) := by
  rw [Tm.splitSndTy, Exp.atPair, Derivable.inst_subst, wkUnder_atPair, Tm.splitFst_subst,
    wkUnder_atPair, wk_subst_cons, subst_shift₂]; rfl

theorem Tm.splitSndCase_inst₂ : (Tm.splitSndCase A B).subst (inst₂ a b) =
    Tm.transportBack A B (Tm.splitFst A B (.pair B a b)) a (Tm.splitFstBeta A B a b) b := by
  simp only [Tm.splitSndCase, Tm.transportBack_subst, Tm.splitFst_subst, Tm.splitFstBeta_subst,
    wkUnder_lift_inst₂, Exp.wk_wk_inst₂, Exp.subst, inst₂_one, inst₂_zero, Tm.pairVars]

theorem Tm.splitPairTy_inst : (Tm.splitPairTy A B).subst (inst s) =
    .id (.sig A B) (Tm.splitPair A B s) s := by
  simp only [Tm.splitPairTy, Tm.splitFst_subst, Tm.splitSnd_subst, wkUnder_lift_inst,
    Exp.wk_inst, Exp.subst, inst_zero]

theorem Tm.splitPairTy_atPair : (Tm.splitPairTy A B).atPair B = .id (.sig A.wk.wk B.wkUnder.wkUnder)
    (Tm.splitPair A.wk.wk B.wkUnder.wkUnder (Tm.pairVars B)) (Tm.pairVars B) := by
  simp only [Tm.splitPairTy, Exp.atPair, Exp.subst, Tm.splitFst_subst, Tm.splitSnd_subst,
    wkUnder_atPair, wk_subst_cons, subst_shift₂]; rfl

theorem Tm.splitPairCase_inst₂ : (Tm.splitPairCase A B).subst (inst₂ a b) =
    Tm.splitPairBeta A B a b := by
  simp only [Tm.splitPairCase, Tm.splitPairBeta_subst, wkUnder_lift_inst₂, Exp.wk_wk_inst₂,
    Exp.subst, inst₂_one, inst₂_zero]

theorem Tm.splitPairVar_inst : (Tm.splitPair A.wk B.wkUnder (.var 0)).subst (inst s) =
    Tm.splitPair A B s := by
  simp only [Tm.splitFst_subst, Tm.splitSnd_subst, wkUnder_lift_inst, Exp.wk_inst, Exp.subst,
    inst_zero]

theorem Tm.splitPairEtaVar_inst : (Tm.splitPairEta A.wk B.wkUnder (.var 0)).subst (inst s) =
    Tm.splitPairEta A B s := by
  simp only [Tm.splitPairEta_subst, wkUnder_lift_inst, Exp.wk_inst, Exp.subst, inst_zero]

end Subst

/-! ## The projections -/

namespace Derivable

variable {Γ : Ctx S} (hP : S.Split) (hA : Derivable R (ty Γ A)) (hB : Derivable R (ty (A :: Γ) B))
include hP hA hB

theorem splitFst (hs : Derivable R (tm Γ s (.sig A B))) :
    Derivable R (tm Γ (Tm.splitFst A B s) A) := by
  have M := PairRules.derivable (S := S) R
  have := Derivable.split hP hA hB (M.ty_wk hA (M.ty_sig hA hB))
    (by rw [wk_atPair]; exact M.var_one hA hB) hs
  rwa [Exp.wk_inst] at this

theorem splitFstBeta (ha : Derivable R (tm Γ a A)) (hb : Derivable R (tm Γ b (B.subst (inst a)))) :
    Derivable R (tm Γ (Tm.splitFstBeta A B a b)
      (.id A (Tm.splitFst A B (.pair B a b)) a)) := by
  have M := PairRules.derivable (S := S) R
  have := Derivable.splitBeta hP hA hB (M.ty_wk hA (M.ty_sig hA hB))
    (by rw [wk_atPair]; exact M.var_one hA hB) ha hb
  rwa [Exp.wk_inst] at this

theorem splitSndTy : Derivable R (ty (.sig A B :: Γ) (Tm.splitSndTy A B)) := by
  have M := PairRules.derivable (S := S) R
  have hZ := M.ty_sig hA hB
  have hA' := M.ty_wk hA hZ
  have hB' := M.ty_wkUnder hB hA hZ
  exact M.ty_inst hB' (splitFst hP hA' hB' (M.var_zero hZ))

theorem splitSndCase : Derivable R (tm (B :: A :: Γ) (Tm.splitSndCase A B)
    ((Tm.splitSndTy A B).atPair B)) := by
  have M := PairRules.derivable (S := S) R
  have hA' := M.ty_wk (M.ty_wk hA hA) hB
  have hB' := M.ty_wkUnder (M.ty_wkUnder hB hA hA) (M.ty_wk hA hA) hB
  have h₁ := M.var_one hA hB
  have h₀ : Derivable R (tm (B :: A :: Γ) (.var 0) (B.wkUnder.wkUnder.subst (inst (.var 1)))) := by
    rw [wkUnder_end]; exact M.var_zero hB
  rw [Tm.splitSndTy_atPair]
  exact M.transportBack hB' (splitFst hP hA' hB' (M.pairVars hA hB)) h₁
    (splitFstBeta hP hA' hB' h₁ h₀) h₀

theorem splitSnd (hs : Derivable R (tm Γ s (.sig A B))) :
    Derivable R (tm Γ (Tm.splitSnd A B s) (B.subst (inst (Tm.splitFst A B s)))) := by
  have := Derivable.split hP hA hB (splitSndTy hP hA hB) (splitSndCase hP hA hB) hs
  rwa [Tm.splitSndTy_inst] at this

theorem splitSndBeta (ha : Derivable R (tm Γ a A)) (hb : Derivable R (tm Γ b (B.subst (inst a)))) :
    Derivable R (tm Γ (Tm.splitSndBeta A B a b) (.id (B.subst (inst a))
      (Tm.transport B (Tm.splitFst A B (.pair B a b)) a (Tm.splitFstBeta A B a b)
        (Tm.splitSnd A B (.pair B a b))) b)) := by
  have M := PairRules.derivable (S := S) R
  let Δ : World S R := ⟨Γ, hA.ctx_of_ty⟩
  have hp := M.pair hB ha hb
  have h₁ := splitFst hP hA hB hp
  have hq := splitFstBeta hP hA hB ha hb
  have hn := M.transportBack hB h₁ ha hq hb
  have h₂ := splitSnd hP hA hB hp
  have k := Derivable.splitBeta hP hA hB (splitSndTy hP hA hB) (splitSndCase hP hA hB) ha hb
  rw [Tm.splitSndTy_inst, Tm.splitSndCase_inst₂] at k
  have k₁ : Δ.Has _ _ := M.transportMap hB h₁ ha hq h₂ hn k
  have hq : Δ.Has _ _ := hq
  exact k₁.trans₂ (hq.forthBack hB hb)

theorem splitPair (hs : Derivable R (tm Γ s (.sig A B))) :
    Derivable R (tm Γ (Tm.splitPair A B s) (.sig A B)) :=
  .pair hA hB (splitFst hP hA hB hs) (splitSnd hP hA hB hs)

theorem splitPairBeta (ha : Derivable R (tm Γ a A)) (hb : Derivable R (tm Γ b (B.subst (inst a)))) :
    Derivable R (tm Γ (Tm.splitPairBeta A B a b)
      (.id (.sig A B) (Tm.splitPair A B (.pair B a b)) (.pair B a b))) := by
  have M := PairRules.derivable (S := S) R
  have hp := M.pair hB ha hb
  have := Derivable.map₂ hA.ctx_of_ty hA hB (M.pairVars hA hB) (.sig hA hB)
    (splitFst hP hA hB hp) ha (splitFstBeta hP hA hB ha hb) (splitSnd hP hA hB hp) hb
    (splitSndBeta hP hA hB ha hb)
  rwa [at₂_pairVars_eq, at₂_pairVars_eq] at this

theorem splitPairTy : Derivable R (ty (.sig A B :: Γ) (Tm.splitPairTy A B)) := by
  have M := PairRules.derivable (S := S) R
  have hZ := M.ty_sig hA hB
  have hv := M.var_zero hZ
  exact M.ty_id (splitPair hP (M.ty_wk hA hZ) (M.ty_wkUnder hB hA hZ) hv) hv

theorem splitPairCase : Derivable R (tm (B :: A :: Γ) (Tm.splitPairCase A B)
    ((Tm.splitPairTy A B).atPair B)) := by
  have M := PairRules.derivable (S := S) R
  have hA' := M.ty_wk (M.ty_wk hA hA) hB
  have hB' := M.ty_wkUnder (M.ty_wkUnder hB hA hA) (M.ty_wk hA hA) hB
  rw [Tm.splitPairTy_atPair]
  exact splitPairBeta hP hA' hB' (M.var_one hA hB) (by rw [wkUnder_end]; exact M.var_zero hB)

theorem splitPairEta (hs : Derivable R (tm Γ s (.sig A B))) :
    Derivable R (tm Γ (Tm.splitPairEta A B s) (.id (.sig A B) (Tm.splitPair A B s) s)) := by
  have := Derivable.split hP hA hB (splitPairTy hP hA hB) (splitPairCase hP hA hB) hs
  rwa [Tm.splitPairTy_inst] at this

/-- The eta step computes at a pair as the two projections do. -/
theorem splitPairStep (ha : Derivable R (tm Γ a A))
    (hb : Derivable R (tm Γ b (B.subst (inst a)))) :
    Derivable R (tm Γ (.splitBeta A B (Tm.splitPairTy A B) (Tm.splitPairCase A B) a b)
      (.id (.id (.sig A B) (Tm.splitPair A B (.pair B a b)) (.pair B a b))
        (Tm.splitPairEta A B (.pair B a b)) (Tm.splitPairBeta A B a b))) := by
  have := Derivable.splitBeta hP hA hB (splitPairTy hP hA hB) (splitPairCase hP hA hB) ha hb
  rwa [Tm.splitPairTy_inst, Tm.splitPairCase_inst₂] at this

/-- **The triangle rule holds for the projections that the elimination rule gives.** -/
theorem splitTriangle (hs : Derivable R (tm Γ s (.sig A B))) :
    Derivable R (tm Γ (Tm.splitTriangle A B s)
      (.id (.id (.sig A B) (Tm.splitPair A B (Tm.splitPair A B s)) (Tm.splitPair A B s))
        (Tm.ap (.sig A B) (Tm.splitPair A.wk B.wkUnder (.var 0)) (Tm.splitPair A B s) s
          (Tm.splitPairEta A B s))
        (Tm.splitPairBeta A B (Tm.splitFst A B s) (Tm.splitSnd A B s)))) := by
  have M := PairRules.derivable (S := S) R
  let Δ : World S R := ⟨Γ, hA.ctx_of_ty⟩
  have hZ := M.ty_sig hA hB
  have hA' := M.ty_wk hA hZ
  have hB' := M.ty_wkUnder hB hA hZ
  have hv := M.var_zero hZ
  have hk : (Δ.more hZ).Has _ (Exp.sig A B).wk := splitPair hP hA' hB' hv
  have hm : (Δ.more hZ).Has _ (.id (Exp.sig A B).wk _ (.var 0)) := splitPairEta hP hA' hB' hv
  have he : Δ.Has _ _ := splitPairEta hP hA hB hs
  have he' : Δ.Has _ _ := splitPairEta hP hA hB (splitPair hP hA hB hs)
  have hq := World.Has.ap₁ hZ hk he
  have hn := World.Has.natural hk hm he
  have hβ : Δ.Has _ _ := splitPairStep hP hA hB (splitFst hP hA hB hs) (splitSnd hP hA hB hs)
  rw [Tm.splitPairVar_inst, Tm.splitPairVar_inst] at hq
  rw [Tm.splitPairVar_inst, Tm.splitPairVar_inst, Tm.splitPairEtaVar_inst,
    Tm.splitPairEtaVar_inst] at hn
  exact (World.Has.cancelRight hq he' he hn).trans₂ hβ

end Derivable

end ComputationalPaths.DependentPath
