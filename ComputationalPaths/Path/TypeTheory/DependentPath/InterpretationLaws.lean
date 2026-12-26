/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Interpretation
import ComputationalPaths.Path.TypeTheory.DependentPath.PathCells

/-!
# Replacing constants in the groupoid laws

The translation `Exp.tr` of the terms for the groupoid laws of `PathCells.lean`.
-/

namespace ComputationalPaths.DependentPath

universe u

variable {G G' : TypedPath.Graph.{u}} {S : Families.{u} G} {S' : Families.{u} G'}

namespace Tm

variable (I : Interp S S') (σ : Nat → Tm S') (A X : Ty S) (a b c d k p p' q q' r s : Tm S)

theorem ap_tr : Exp.tr (ap X k a b q) I σ =
    ap (Exp.tr X I σ) (Exp.tr k I.wk (lift σ)) (Exp.tr a I σ) (Exp.tr b I σ) (Exp.tr q I σ) := by
  simp only [ap, map_tr, Exp.wk_tr_lift]

theorem compI_tr : Exp.tr (compI A a b p p' s) I σ =
    compI (Exp.tr A I σ) (Exp.tr a I σ) (Exp.tr b I σ)
      (Exp.tr p I σ) (Exp.tr p' I σ) (Exp.tr s I σ) := by
  simp only [compI, ap_tr, onI, symm_tr, Exp.wk_tr_lift, Exp.tr, lift_zero]

theorem compL_tr : Exp.tr (compL A a b c p q q' s) I σ =
    compL (Exp.tr A I σ) (Exp.tr a I σ) (Exp.tr b I σ)
      (Exp.tr c I σ) (Exp.tr p I σ) (Exp.tr q I σ) (Exp.tr q' I σ) (Exp.tr s I σ) := by
  simp only [compL, ap_tr, onL, trans_tr, Exp.wk_tr_lift, Exp.tr, lift_zero]

theorem compR_tr : Exp.tr (compR A a b c q p p' s) I σ =
    compR (Exp.tr A I σ) (Exp.tr a I σ) (Exp.tr b I σ)
      (Exp.tr c I σ) (Exp.tr q I σ) (Exp.tr p I σ) (Exp.tr p' I σ) (Exp.tr s I σ) := by
  simp only [compR, ap_tr, onR, trans_tr, Exp.wk_tr_lift, Exp.tr, lift_zero]

theorem runit_tr : Exp.tr (runit A a b p) I σ =
    runit (Exp.tr A I σ) (Exp.tr a I σ) (Exp.tr b I σ) (Exp.tr p I σ) := by
  simp only [runit, Exp.tr, Exp.wk_tr_lift, lift_succ, lift_zero]; rfl

theorem srefl_tr : Exp.tr (srefl A a) I σ = srefl (Exp.tr A I σ) (Exp.tr a I σ) := by
  simp only [srefl, Exp.tr, Exp.wk_tr_lift, lift_succ, lift_zero]; rfl

theorem lunit_tr : Exp.tr (lunit A a b p) I σ =
    lunit (Exp.tr A I σ) (Exp.tr a I σ) (Exp.tr b I σ) (Exp.tr p I σ) := by
  simp only [lunit, trans_tr, runit_tr, Exp.tr, Exp.wk_tr_lift, lift_succ, lift_zero]; rfl

theorem assoc_tr : Exp.tr (assoc A a b c d p q r) I σ =
    assoc (Exp.tr A I σ) (Exp.tr a I σ) (Exp.tr b I σ)
      (Exp.tr c I σ) (Exp.tr d I σ) (Exp.tr p I σ) (Exp.tr q I σ) (Exp.tr r I σ) := by
  simp only [assoc, assocRefl, trans_tr, symm_tr, compL_tr, runit_tr, Exp.tr, Exp.wk_tr_lift,
    lift_succ, lift_zero]
  rfl

theorem rinv_tr : Exp.tr (rinv A a b p) I σ =
    rinv (Exp.tr A I σ) (Exp.tr a I σ) (Exp.tr b I σ) (Exp.tr p I σ) := by
  simp only [rinv, rinvRefl, trans_tr, symm_tr, compL_tr, runit_tr, srefl_tr, Exp.tr,
    Exp.wk_tr_lift, lift_succ, lift_zero]
  rfl

theorem linv_tr : Exp.tr (linv A a b p) I σ =
    linv (Exp.tr A I σ) (Exp.tr a I σ) (Exp.tr b I σ) (Exp.tr p I σ) := by
  simp only [linv, linvRefl, trans_tr, symm_tr, runit_tr, srefl_tr, Exp.tr, Exp.wk_tr_lift,
    lift_succ, lift_zero]
  rfl

end Tm

end ComputationalPaths.DependentPath
