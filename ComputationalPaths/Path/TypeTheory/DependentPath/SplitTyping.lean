/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.PairRules

/-!
# The path from the elimination rule of pairs to the derived one

* `Derivable.splitPath`: a path from `split A B C c s` to the derived rule `Tm.splitVal A B C c s`.
* `Derivable.splitRound`, `Derivable.splitStep`: at a pair, this path followed by the computation of
  the derived rule is connected to the computation of the elimination rule.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Γ : Ctx S} {A B C : Ty S} {a b c s : Tm S}

/-! ## The terms after filling in -/

section Subst

variable (A B C : Ty S) (a b c s : Tm S)

theorem wk_atPair {k : Kind} (t : Exp S k) : t.wk.atPair B = t.wk.wk := by
  rw [Exp.atPair, wk_subst_cons, subst_shift₂]

theorem wkUnder_atPair (t : Ty S) (p : Tm S) :
    t.wkUnder.subst (lift (cons p fun i => .var (i + 2))) = t.wkUnder.wkUnder := by
  rw [Exp.wkUnder, Exp.wkUnder, Exp.subst_ren, Exp.ren_ren, Exp.ren_eq_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | i) <;> rfl

theorem wkCase_atPair (t p : Tm S) :
    t.wkCase.subst (lift (lift (cons p fun i => .var (i + 2)))) = t.wkCase.wkCase := by
  rw [Exp.wkCase, Exp.wkCase, Exp.subst_ren, Exp.ren_ren, Exp.ren_eq_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | _ | i) <;> rfl

theorem wkUnder_wkUnder_inst (t : Ty S) (p : Tm S) :
    t.wkUnder.wkUnder.subst (inst p) = t.subst (cons p fun i => .var (i + 2)) := by
  rw [Exp.wkUnder, Exp.wkUnder, Exp.ren_ren, Exp.subst_ren]
  refine Exp.subst_congr _ ?_
  rintro (_ | i) <;> rfl

theorem wkCase_wkCase_inst₂ (t : Tm S) :
    t.wkCase.wkCase.subst (inst₂ (.var 1) (.var 0)) = t := by
  rw [Exp.wkCase, Exp.wkCase, Exp.ren_ren, Exp.subst_ren]
  refine (Exp.subst_congr _ ?_).trans t.subst_var
  rintro (_ | _ | i) <;> rfl

/-- The elimination rule at a new variable. -/
abbrev Tm.splitAtVar : Tm S := .split A.wk B.wkUnder C.wkUnder c.wkCase (.var 0)

theorem Tm.splitAtVar_inst : (Tm.splitAtVar A B C c).subst (inst s) = .split A B C c s := by
  rw [Tm.splitAtVar, Exp.subst, Exp.wk_inst, wkUnder_lift_inst, wkUnder_lift_inst,
    wkCase_lift_inst]; rfl

theorem Tm.splitAtVar_atPair : (Tm.splitAtVar A B C c).atPair B =
    .split A.wk.wk B.wkUnder.wkUnder C.wkUnder.wkUnder c.wkCase.wkCase (Tm.pairVars B) := by
  rw [Tm.splitAtVar, Exp.atPair, Exp.subst, wkUnder_atPair, wkUnder_atPair, wkCase_atPair,
    wk_subst_cons, subst_shift₂]; rfl

theorem Tm.splitVar_atPair : (Tm.splitVar A B C c).atPair B =
    Tm.splitVal A.wk.wk B.wkUnder.wkUnder C.wkUnder.wkUnder c.wkCase.wkCase (Tm.pairVars B) := by
  rw [Tm.splitVar, Exp.atPair, Tm.splitVal_subst, wkUnder_atPair, wkUnder_atPair, wkCase_atPair,
    wk_subst_cons, subst_shift₂]; rfl

theorem Tm.splitTy_inst : (Tm.splitTy A B C c).subst (inst s) =
    .id (C.subst (inst s)) (.split A B C c s) (Tm.splitVal A B C c s) := by
  rw [Tm.splitTy, Exp.subst, Tm.splitVar_inst]
  exact congrArg (fun t => Exp.id _ t _) (Tm.splitAtVar_inst A B C c s)

theorem Tm.splitCase_inst₂ : (Tm.splitCase A B C c).subst (inst₂ a b) =
    Tm.trans (C.subst (inst (.pair B a b))) (.split A B C c (.pair B a b)) (Tm.at₂ c a b)
      (Tm.splitVal A B C c (.pair B a b)) (.splitBeta A B C c a b)
      (Tm.symm (C.subst (inst (.pair B a b))) (Tm.splitVal A B C c (.pair B a b)) (Tm.at₂ c a b)
        (Tm.splitBetaVal A B C c a b)) := by
  have e₁ : ∀ t : Ty S, t.wkUnder.wkUnder.subst (lift (inst₂ a b)) = t :=
    fun t => wkUnder_lift_inst₂ t _ _
  have e₂ : c.wkCase.wkCase.subst (lift (lift (inst₂ a b))) = c := by
    rw [Exp.wkCase, Exp.wkCase, Exp.ren_ren, Exp.subst_ren]
    refine (Exp.subst_congr _ ?_).trans c.subst_var
    rintro (_ | _ | i) <;> rfl
  have e₃ := (Exp.atPair_inst₂ (Tm.splitAtVar A B C c) B a b).trans
    (Tm.splitAtVar_inst A B C c (.pair B a b))
  have e₄ := (Exp.atPair_inst₂ (Tm.splitVar A B C c) B a b).trans
    (Tm.splitVar_inst A B C c (.pair B a b))
  rw [Tm.splitCase, Tm.trans_subst, Tm.symm_subst, Tm.splitBetaVal_subst, Exp.atPair_inst₂, e₃, e₄,
    Exp.wk_wk_inst₂, e₁, e₁, e₂]
  simp only [Exp.subst, Exp.wk_wk_inst₂, e₁, e₂]; rfl

end Subst

/-! ## Typing -/

namespace Derivable

variable (hP : S.Split) (hA : Derivable R (ty Γ A)) (hB : Derivable R (ty (A :: Γ) B))
  (hC : Derivable R (ty (.sig A B :: Γ) C)) (hc : Derivable R (tm (B :: A :: Γ) c (C.atPair B)))
include hP hA hB hC hc

theorem splitAtVar : Derivable R (tm (.sig A B :: Γ) (Tm.splitAtVar A B C c) C) := by
  have M := PairRules.derivable (S := S) R
  have hZ := M.ty_sig hA hB
  have := Derivable.split hP (M.ty_wk hA hZ) (M.ty_wkUnder hB hA hZ) (M.ty_wkUnder hC hZ hZ)
    (M.splitCaseWk hA hB hc hZ) (M.var_zero hZ)
  rwa [wkUnder_inst_zero] at this

theorem splitTy : Derivable R (ty (.sig A B :: Γ) (Tm.splitTy A B C c)) :=
  (PairRules.derivable R).ty_id (splitAtVar hP hA hB hC hc)
    ((PairRules.derivable R).splitVar hA hB hC hc)

theorem splitCase :
    Derivable R (tm (B :: A :: Γ) (Tm.splitCase A B C c) ((Tm.splitTy A B C c).atPair B)) := by
  have M := PairRules.derivable (S := S) R
  have hA₂ := M.ty_wk (M.ty_wk hA hA) hB
  have hB₂ := M.ty_wkUnder (M.ty_wkUnder hB hA hA) (M.ty_wk hA hA) hB
  have hZ := M.ty_sig hA hB
  have hC₂ := M.ty_wkUnder (M.ty_wkUnder hC hZ hA) (M.ty_wk hZ hA) hB
  have hc₂ := M.splitCaseWk (M.ty_wk hA hA) (M.ty_wkUnder hB hA hA) (M.splitCaseWk hA hB hc hA) hB
  have h₁ := M.var_one hA hB
  have h₀ : Derivable R (tm (B :: A :: Γ) (.var 0) (B.wkUnder.wkUnder.subst (inst (.var 1)))) := by
    rw [wkUnder_end]; exact M.var_zero hB
  have k₁ := Derivable.splitBeta hP hA₂ hB₂ hC₂ hc₂ h₁ h₀
  have k₂ := M.splitBetaVal hA₂ hB₂ hC₂ hc₂ h₁ h₀
  have e₁ : C.wkUnder.wkUnder.subst (inst (Tm.pairVars B)) = C.atPair B :=
    wkUnder_wkUnder_inst C _
  have e₂ : Tm.at₂ c.wkCase.wkCase (.var 1) (.var 0) = c := wkCase_wkCase_inst₂ c
  change Derivable R (tm _ _ (.id (C.wkUnder.wkUnder.subst (inst (Tm.pairVars B)))
    (.split _ _ _ _ (Tm.pairVars B)) (Tm.at₂ c.wkCase.wkCase (.var 1) (.var 0)))) at k₁
  change Derivable R (tm _ _ (.id (C.wkUnder.wkUnder.subst (inst (Tm.pairVars B)))
    (Tm.splitVal _ _ _ _ (Tm.pairVars B)) _)) at k₂
  rw [e₁, e₂, ← Tm.splitAtVar_atPair] at k₁
  rw [e₁, e₂, ← Tm.splitVar_atPair] at k₂
  obtain ⟨_, t₁, t₂⟩ := k₁.regular.2.id_inv
  obtain ⟨_, t₃, _⟩ := k₂.regular.2.id_inv
  exact M.trans t₁ t₂ t₃ k₁ (M.symm t₃ t₂ k₂)

/-- The path from the elimination rule to the derived one. -/
theorem splitPath (hs : Derivable R (tm Γ s (.sig A B))) :
    Derivable R (tm Γ (Tm.splitPath A B C c s)
      (.id (C.subst (inst s)) (.split A B C c s) (Tm.splitVal A B C c s))) := by
  have := Derivable.split hP hA hB (splitTy hP hA hB hC hc) (splitCase hP hA hB hC hc) hs
  rwa [Tm.splitTy_inst] at this

section AtPair

variable (ha : Derivable R (tm Γ a A)) (hb : Derivable R (tm Γ b (B.subst (inst a))))
include ha hb

theorem splitRound : Derivable R (tm Γ (Tm.splitRound A B C c a b)
    (.id (C.subst (inst (.pair B a b))) (.split A B C c (.pair B a b)) (Tm.at₂ c a b))) := by
  have M := PairRules.derivable (S := S) R
  have k₁ := splitPath hP hA hB hC hc (M.pair hB ha hb)
  have k₂ := M.splitBetaVal hA hB hC hc ha hb
  obtain ⟨_, t₁, t₂⟩ := k₁.regular.2.id_inv
  exact M.trans t₁ t₂ k₂.regular.2.id_inv.2.2 k₁ k₂

/-- The elimination rule computes at a pair as the derived rule does, up to `splitPath`. -/
theorem splitStep : Derivable R (tm Γ (Tm.splitStep A B C c a b)
    (.id (.id (C.subst (inst (.pair B a b))) (.split A B C c (.pair B a b)) (Tm.at₂ c a b))
      (Tm.splitRound A B C c a b) (.splitBeta A B C c a b))) := by
  have M := PairRules.derivable (S := S) R
  let Δ : World S R := ⟨Γ, hA.ctx_of_ty⟩
  have k₁ : Δ.Has _ _ := splitPath hP hA hB hC hc (M.pair hB ha hb)
  have k₂ : Δ.Has _ _ := M.splitBetaVal hA hB hC hc ha hb
  have k₃ : Δ.Has _ _ := Derivable.splitBeta hP hA hB hC hc ha hb
  have k₄ := Derivable.splitBeta hP hA hB (splitTy hP hA hB hC hc) (splitCase hP hA hB hC hc) ha hb
  rw [Tm.splitTy_inst, Tm.splitCase_inst₂] at k₄
  obtain ⟨_, tx, ty⟩ := k₁.regular.2.id_inv
  obtain ⟨_, _, tz⟩ := k₂.regular.2.id_inv
  have k₂' : Δ.Has _ _ := M.symm ty tz k₂
  have k₅ : Δ.Has _ _ := M.trans tx tz ty k₃ k₂'
  have k₆ : Δ.Has _ _ := M.trans tz ty tz k₂' k₂
  have c₁ := World.Has.compR k₂
    (s := .splitBeta A B (Tm.splitTy A B C c) (Tm.splitCase A B C c) a b)
    (by exact k₄)
  have c₂ := World.Has.assoc k₃ k₂' k₂
  have c₃ := World.Has.compL k₃ (World.Has.linv k₂)
  have c₄ := World.Has.runit k₃
  obtain ⟨_, u₁, u₂⟩ := c₁.regular.2.id_inv
  obtain ⟨_, _, u₃⟩ := c₂.regular.2.id_inv
  obtain ⟨_, _, u₄⟩ := c₃.regular.2.id_inv
  exact M.trans u₁ u₂ k₃ c₁ (M.trans u₂ u₃ k₃ c₂ (M.trans u₃ u₄ k₃ c₃ c₄))

end AtPair

end Derivable

end ComputationalPaths.DependentPath
