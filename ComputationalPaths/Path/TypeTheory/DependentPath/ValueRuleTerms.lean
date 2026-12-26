/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Syntax

/-!
# The terms of the value rules

* `Ty.valueRule`: the type of the value rule for extensionality.
* `Tm.valueRefl`: the value of `refl f` at `a` is connected to that of the family of trivial paths.
* `Tm.valueCenter`: a path from `q` to `refl f` gives a path of the value rule for `q`.
* `Tm.valueRuleRefl`: the path of the value rule for the family of trivial paths that comes from the
  simple value rule `fnExtRefl`.
-/

namespace ComputationalPaths.DependentPath

open TypedPath

universe u

variable {G : Graph.{u}} {S : Families.{u} G}

/-- Weaken a type with one more variable, under that variable. -/
abbrev Exp.wkUnder (B : Ty S) : Ty S := B.ren (liftRen Nat.succ)

theorem inst_subst₁ {i : Kind} (t : Exp S i) (a : Tm S) (σ : Nat → Tm S) :
    (t.subst (inst a)).subst σ = (t.subst (lift σ)).subst (inst (a.subst σ)) := by
  rw [Exp.subst_subst, Exp.subst_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | i)
  · rfl
  · exact (Exp.wk_inst (σ i) _).symm

/-! ## The terms -/

/-- The paths from `f a` to `g a`. -/
def Ty.pathsAt (B : Ty S) (f g a : Tm S) : Ty S := .id (B.subst (inst a)) (.app f a) (.app g a)

/-- The type of the value rule for `k` at `a`. -/
abbrev Ty.valueRule (A B : Ty S) (f g k a : Tm S) : Ty S :=
  .id (Ty.pathsAt B f g a) (Tm.valueAt B f g (.fnExt A B f g k) a) (.app k a)

/-- The type of the value rule for a variable function and a variable family of paths. -/
abbrev Ty.valueRuleVar (A B : Ty S) (f a : Tm S) : Ty S :=
  Ty.valueRule A.wk.wk B.wkUnder.wkUnder f.wk.wk (.var 1) (.var 0) a.wk.wk

/-- The path from the value of `refl f` at `a` to the value of the family of trivial paths. -/
def Tm.valueRefl (A B : Ty S) (f a : Tm S) : Tm S :=
  Tm.trans (Ty.pathsAt B f f a) (Tm.valueAt B f f (.refl f) a) (.refl (.app f a))
    (.app (Tm.reflFam A B f) a)
    (.jBeta (.id (B.subst (inst a)).wk.wk (Exp.app f a).wk.wk (.app (.var 1) a.wk.wk)) f
      (.refl (.app f a)))
    (Tm.symm (Ty.pathsAt B f f a) (.app (Tm.reflFam A B f) a) (.refl (.app f a))
      (.lamBeta (.refl (.app f.wk (.var 0))) a))

/-- The value at `a` of a path `q` from `f` to `f`, along a path `s` from `q` to `refl f`. -/
def Tm.valueAlong (B : Ty S) (f a q s : Tm S) : Tm S :=
  Tm.map (Ty.pathsAt B f f a) (Tm.valueAt B.wkUnder.wkUnder f.wk.wk f.wk.wk (.var 1) a.wk.wk) q
    (.refl f) s

/-- The path from the value at `a` of a path `q` to the value of the family of trivial paths that
comes from a path `s` from `q` to `refl f`. -/
def Tm.valueCenter (A B : Ty S) (f a q s : Tm S) : Tm S :=
  Tm.trans (Ty.pathsAt B f f a) (Tm.valueAt B f f q a) (Tm.valueAt B f f (.refl f) a)
    (.app (Tm.reflFam A B f) a) (Tm.valueAlong B f a q s) (Tm.valueRefl A B f a)

theorem Ty.pathsAt_subst (B : Ty S) (f g a : Tm S) (σ : Nat → Tm S) :
    (Ty.pathsAt B f g a).subst σ =
      Ty.pathsAt (B.subst (lift σ)) (f.subst σ) (g.subst σ) (a.subst σ) := by
  rw [Ty.pathsAt, Exp.subst, inst_subst₁]; rfl

theorem Ty.valueRule_subst (A B : Ty S) (f g k a : Tm S) (σ : Nat → Tm S) :
    (Ty.valueRule A B f g k a).subst σ = Ty.valueRule (A.subst σ) (B.subst (lift σ)) (f.subst σ)
      (g.subst σ) (k.subst σ) (a.subst σ) := by
  rw [Exp.subst, Ty.pathsAt_subst, Tm.valueAt_subst]; rfl

theorem Tm.valueRefl_subst (A B : Ty S) (f a : Tm S) (σ : Nat → Tm S) :
    (Tm.valueRefl A B f a).subst σ =
      Tm.valueRefl (A.subst σ) (B.subst (lift σ)) (f.subst σ) (a.subst σ) := by
  simp only [Tm.valueRefl, Tm.trans_subst, Tm.symm_subst, Ty.pathsAt_subst, Tm.valueAt_subst,
    Tm.reflFam_subst, Exp.subst, wk_subst_lift, inst_subst₁]
  rfl

theorem wkUnder₂_subst (B : Ty S) (σ : Nat → Tm S) :
    B.wkUnder.wkUnder.subst (lift (lift (lift σ))) = (B.subst (lift σ)).wkUnder.wkUnder := by
  rw [Exp.wkUnder, Exp.wkUnder, Exp.wkUnder, Exp.wkUnder, Exp.ren_ren, Exp.ren_ren,
    Exp.subst_ren, Exp.ren_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | i)
  · rfl
  · change (σ i).wk.wk.wk = ((σ i).wk).ren _
    rw [Exp.wk, Exp.wk, Exp.wk, Exp.ren_ren, Exp.ren_ren, Exp.ren_ren]; rfl

theorem wkUnder₂_inst₂ (B : Ty S) (b p : Tm S) :
    B.wkUnder.wkUnder.subst (lift (inst₂ b p)) = B := by
  rw [Exp.wkUnder, Exp.wkUnder, Exp.ren_ren, Exp.subst_ren]
  refine (Exp.subst_congr _ ?_).trans B.subst_var
  rintro (_ | i) <;> rfl

theorem Tm.valueAlong_subst (B : Ty S) (f a q s : Tm S) (σ : Nat → Tm S) :
    (Tm.valueAlong B f a q s).subst σ =
      Tm.valueAlong (B.subst (lift σ)) (f.subst σ) (a.subst σ) (q.subst σ) (s.subst σ) := by
  simp only [Tm.valueAlong, Tm.map_subst, Ty.pathsAt_subst, Tm.valueAt_subst, wkUnder₂_subst,
    wk_subst_lift, Exp.subst]
  rfl

theorem Tm.valueCenter_subst (A B : Ty S) (f a q s : Tm S) (σ : Nat → Tm S) :
    (Tm.valueCenter A B f a q s).subst σ = Tm.valueCenter (A.subst σ) (B.subst (lift σ))
      (f.subst σ) (a.subst σ) (q.subst σ) (s.subst σ) := by
  simp only [Tm.valueCenter, Tm.trans_subst, Ty.pathsAt_subst, Tm.valueAt_subst,
    Tm.valueAlong_subst, Tm.valueRefl_subst, Tm.reflFam_subst, Exp.subst]

theorem Ty.valueRuleVar_subst (A B : Ty S) (f a : Tm S) (σ : Nat → Tm S) :
    (Ty.valueRuleVar A B f a).subst (lift (lift σ)) =
      Ty.valueRuleVar (A.subst σ) (B.subst (lift σ)) (f.subst σ) (a.subst σ) := by
  simp only [Ty.valueRuleVar, Ty.valueRule_subst, wkUnder₂_subst, wk_subst_lift]; rfl

theorem Ty.valueRuleVar_inst₂ (A B : Ty S) (f a g k : Tm S) :
    (Ty.valueRuleVar A B f a).subst (inst₂ g k) = Ty.valueRule A B f g k a := by
  simp only [Ty.valueRuleVar, Ty.valueRule_subst, wkUnder₂_inst₂, Exp.wk_wk_inst₂]; rfl

/-- The path for the family of trivial paths that comes from the simple value rule. -/
abbrev Tm.valueRuleRefl (A B : Ty S) (f a : Tm S) : Tm S :=
  Tm.valueCenter A B f a (.fnExt A B f f (Tm.reflFam A B f)) (.fnExtRefl A B f)

theorem Tm.valueRuleRefl_subst (A B : Ty S) (f a : Tm S) (σ : Nat → Tm S) :
    (Tm.valueRuleRefl A B f a).subst σ =
      Tm.valueRuleRefl (A.subst σ) (B.subst (lift σ)) (f.subst σ) (a.subst σ) := by
  simp only [Tm.valueCenter_subst, Exp.subst, Tm.reflFam_subst]

theorem Tm.valueRuleRefl_ren (A B : Ty S) (f a : Tm S) (ρ : Nat → Nat) :
    (Tm.valueRuleRefl A B f a).ren ρ =
      Tm.valueRuleRefl (A.ren ρ) (B.ren (liftRen ρ)) (f.ren ρ) (a.ren ρ) := by
  simp only [Exp.ren_eq_subst _ ρ, Exp.ren_eq_subst _ (liftRen _), ← Exp.lift_var_comp,
    Tm.valueRuleRefl_subst]

theorem Ty.valueRule_ren (A B : Ty S) (f g k a : Tm S) (ρ : Nat → Nat) :
    (Ty.valueRule A B f g k a).ren ρ = Ty.valueRule (A.ren ρ) (B.ren (liftRen ρ)) (f.ren ρ)
      (g.ren ρ) (k.ren ρ) (a.ren ρ) := by
  simp only [Exp.ren_eq_subst _ ρ, Exp.ren_eq_subst _ (liftRen _), ← Exp.lift_var_comp,
    Ty.valueRule_subst]

end ComputationalPaths.DependentPath
