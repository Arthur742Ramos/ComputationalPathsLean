/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.HomotopyInduction

/-!
# The path of the value rule, with either rule

Let `k x` be a path from `f x` to `g x` for each `x`.  The value rule is a path from the value of
`fnExt k` at an argument `a` to `k a`.  A calculus with the constant `fnExtBeta` has such a path at
once.  In a calculus with only the simple value rule `fnExtRefl` there are such paths too
(`ValueRuleEnough.lean`), but they can differ.  This file singles out one of them, up to paths
(`World.ValueRule`): it is given for all `g` and `k` together, and for `f` with the family of
trivial paths it is the path that comes from `fnExtRefl`.  By induction on `g` and `k`
(`HomotopyInduction.lean`) there is such a path (`World.ValueRule.exists`) and only one
(`World.ValueRule.unique`), and substitution keeps it (`World.ValueRule.sub`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World CategoryTheory
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ Δ' : World S R} {A B : Ty S} {a f g k q s t t' : Tm S}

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

/-! ## Typing -/

theorem World.Has.pathsAt (hf : Δ.Has f (.pi A B)) (hg : Δ.Has g (.pi A B)) (ha : Δ.Has a A) :
    Derivable R (ty Δ.ctx (Ty.pathsAt B f g a)) := by
  obtain ⟨hF, hA, hB⟩ := hf.regular.2.pi_inv
  exact .id (.inst_ty Δ.ok hB ha) (.app hF hA hB hf ha) (.app hF hA hB hg ha)

theorem World.Has.valueAt (hq : Δ.Has q (.id (.pi A B) f g)) (ha : Δ.Has a A) :
    Δ.Has (Tm.valueAt B f g q a) (Ty.pathsAt B f g a) := by
  obtain ⟨hP, hf, hg⟩ := hq.regular.2.id_inv
  obtain ⟨hF, hA, hB⟩ := hP.pi_inv
  exact Derivable.valueAt hF Δ.ok hA hB hf hg ha hq

theorem World.Has.family_app (hk : Δ.Has k (Ty.pointwise A B f g)) (ha : Δ.Has a A) :
    Δ.Has (.app k a) (Ty.pathsAt B f g a) := by
  obtain ⟨hF, hA, hB⟩ := hk.regular.2.pi_inv
  have := Derivable.app hF hA hB hk ha
  simp only [Exp.subst, Exp.wk_inst, inst_zero] at this
  exact this

theorem World.Has.valueRule_ok (hf : Δ.Has f (.pi A B)) (hg : Δ.Has g (.pi A B))
    (hk : Δ.Has k (Ty.pointwise A B f g)) (ha : Δ.Has a A) :
    Derivable R (ty Δ.ctx (Ty.valueRule A B f g k a)) :=
  .id (hf.pathsAt hg ha) ((hf.fnExt₁ hg hk).valueAt ha) (hk.family_app ha)

/-- The path from the value of `refl f` at `a` to the trivial path. -/
theorem World.Has.valueAt_refl (hf : Δ.Has f (.pi A B)) (ha : Δ.Has a A) :
    Δ.Has (.jBeta (.id (B.subst (inst a)).wk.wk (Exp.app f a).wk.wk (.app (.var 1) a.wk.wk)) f
      (.refl (.app f a))) (.id (Ty.pathsAt B f f a) (Tm.valueAt B f f (.refl f) a)
        (.refl (.app f a))) := by
  obtain ⟨hF, hA, hB⟩ := hf.regular.2.pi_inv
  have hP := hf.regular.2
  have hfa := Derivable.app hF hA hB hf ha
  have hBa := hfa.regular.2
  have hu : (Δ.path hf).Has (.app (.var 1) a.wk.wk) (B.subst (inst a)).wk.wk := by
    have hc := (Δ.path hf).ok
    have := Derivable.app hF (.wk₂_ty Δ.ok hP hf hA)
      (.wkUnder hc (hA.wk_ty (Δ.ok.cons hP)) (.wkUnder (Δ.ok.cons hP) hA hB))
      (.endVar Δ.ok hP hf) (.wk₂_tm Δ.ok hP hf ha)
    rwa [wkUnder_inst, wkUnder_inst] at this
  have := Derivable.jBeta hP hf (.id (.wk₂_ty Δ.ok hP hf hBa) (.wk₂_tm Δ.ok hP hf hfa) hu)
    (d := .refl (.app f a)) (by
      simp only [Exp.subst, Exp.wk_wk_inst₂]
      exact .refl hBa hfa)
  simp only [Exp.subst, Exp.wk_wk_inst₂] at this
  have e : Tm.valueAt B f f (.refl f) a = .J (.id (B.subst (inst a)).wk.wk (Exp.app f a).wk.wk
      (.app (.var 1) a.wk.wk)) f (.refl (.app f a)) f (.refl f) := by
    simp only [Tm.valueAt, Tm.map, Exp.subst, Exp.wk_wk_inst₂]; rfl
  rw [e]; exact this

theorem World.Has.valueRefl (hf : Δ.Has f (.pi A B)) (ha : Δ.Has a A) :
    Δ.Has (Tm.valueRefl A B f a) (.id (Ty.pathsAt B f f a) (Tm.valueAt B f f (.refl f) a)
      (.app (Tm.reflFam A B f) a)) := by
  obtain ⟨hF, hA, hB⟩ := hf.regular.2.pi_inv
  refine World.Has.trans₂ (b := .refl (.app f a)) (hf.valueAt_refl ha) (World.Has.symm₂ ?_)
  have := Derivable.lamBeta hF hA (Ty.valuePath_ok hf hf) (.refl hB hf.app_var₁) ha
  simp only [Exp.subst, Exp.wk_inst, inst_zero] at this
  exact this

theorem World.Has.valueAlong (hs : Δ.Has s (.id (.id (.pi A B) f f) q (.refl f)))
    (ha : Δ.Has a A) : Δ.Has (Tm.valueAlong B f a q s) (.id (Ty.pathsAt B f f a)
      (Tm.valueAt B f f q a) (Tm.valueAt B f f (.refl f) a)) := by
  obtain ⟨hY, hq, hr⟩ := hs.regular.2.id_inv
  have hq : Δ.Has q _ := hq
  obtain ⟨hP, hf, -⟩ := hY.id_inv
  have hf : Δ.Has f _ := hf
  have hu : (Δ.path hq).Has (Tm.valueAt B.wkUnder.wkUnder f.wk.wk f.wk.wk (.var 1) a.wk.wk)
      (Ty.pathsAt B f f a).wk.wk := by
    have e : ∀ {i : Kind} (t : Exp S i), t.wk.wk = t.subst (Hom.back hq).sub := fun t =>
      (Hom.subst_back t hq).symm
    have eB : B.wkUnder.wkUnder = B.subst (lift (Hom.back hq).sub) := by
      rw [Exp.wkUnder, Exp.wkUnder, Exp.ren_ren, Exp.ren_eq_subst]
      exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)
    have h₁ := Hom.end_ok hq
    rw [e, Exp.subst] at h₁
    rw [e, e, e, eB, Ty.pathsAt_subst]
    exact World.Has.valueAt h₁ (ha.sub (Hom.back hq))
  have := Derivable.map Δ.ok hY (hf.pathsAt hf ha) hq hr hs hu
  simp only [Tm.valueAt_subst, wkUnder₂_inst₂, Exp.wk_wk_inst₂] at this
  exact this

theorem World.Has.valueCenter (hs : Δ.Has s (.id (.id (.pi A B) f f) q (.refl f)))
    (ha : Δ.Has a A) : Δ.Has (Tm.valueCenter A B f a q s) (.id (Ty.pathsAt B f f a)
      (Tm.valueAt B f f q a) (.app (Tm.reflFam A B f) a)) :=
  (hs.valueAlong ha).trans₂ (World.Has.valueRefl hs.regular.2.id_inv.1.id_inv.2.1 ha)

/-- The path for the family of trivial paths that comes from the simple value rule. -/
abbrev Tm.valueRuleRefl (A B : Ty S) (f a : Tm S) : Tm S :=
  Tm.valueCenter A B f a (.fnExt A B f f (Tm.reflFam A B f)) (.fnExtRefl A B f)

theorem World.Has.valueRuleRefl (hE : S.ExtRefl) (hf : Δ.Has f (.pi A B)) (ha : Δ.Has a A) :
    Δ.Has (Tm.valueRuleRefl A B f a) (Ty.valueRule A B f f (Tm.reflFam A B f) a) := by
  obtain ⟨hF, hA, hB⟩ := hf.regular.2.pi_inv
  exact World.Has.valueCenter (.fnExtRefl hF hE hA hB hf (hf.fnExt₁ hf hf.reflFam)
    (.refl hf.regular.2 hf)) ha

/-! ## The path -/

/-- `t` is a path of the value rule, for `f`, a variable function and a variable family of paths,
that comes from the simple value rule. -/
def World.ValueRuleVar (Δ : World S R) (A B : Ty S) (f a t : Tm S) : Prop :=
  Derivable R (tm (familyCtx Δ.ctx A B f) t (Ty.valueRuleVar A B f a)) ∧
    Connected R Δ.ctx (Ty.valueRule A B f f (Tm.reflFam A B f) a)
      (t.subst (inst₂ f (Tm.reflFam A B f))) (Tm.valueRuleRefl A B f a)

/-- **`t` is the path of the value rule** for `k` at `a`.  With the constant `fnExtBeta` it is this
constant.  With only the simple value rule it is one of a family of paths for all functions `g` and
all families `k`, and this family is fixed by its member for `f` and the trivial paths. -/
def World.ValueRule (Δ : World S R) (A B : Ty S) (f g k a t : Tm S) : Prop :=
  S.ExtBeta ∧ t = .fnExtBeta A B f g k a ∨
    ¬ S.ExtBeta ∧ ∃ t₀, Δ.ValueRuleVar A B f a t₀ ∧ t = t₀.subst (inst₂ g k)

/-- **A loop at a path comes from a loop at every path** with the same start. -/
theorem World.exists_loops {A : Ty S} {a b v w : Tm S} (hw : Δ.Has w (.id (.id A a b) v v))
    (ha : Δ.Has a A := hw.regular.2.id_inv.1.id_inv.2.1) :
    ∃ l, (Δ.path ha).Has l (.id (.id A.wk.wk a.wk.wk (.var 1)) (.var 0) (.var 0)) ∧
      Connected R Δ.ctx (.id (.id A a b) v v) (l.subst (inst₂ b v)) w := by
  have hv : Δ.Has v _ := hw.regular.2.id_inv.2.1
  have hp := Hom.path_ok ha
  have hL : Derivable R (ty (Δ.path ha).ctx
    (.id (.id A.wk.wk a.wk.wk (.var 1)) (.var 0) (.var 0))) := .id hp.regular.2 hp hp
  have e : ∀ b p : Tm S, (Exp.id (.id A.wk.wk a.wk.wk (.var 1)) (.var 0) (.var 0)).subst
      (inst₂ b p) = .id (.id A a b) p p := fun b p => by
    simp only [Exp.subst, Exp.wk_wk_inst₂]; rfl
  obtain ⟨z, hz, c⟩ := World.exists_filler ha hL hv (c := w) ((e b v).symm ▸ hw)
  refine ⟨_, .jOver ha hL hz, ?_⟩
  rw [jOver_inst₂]
  exact (e b v) ▸ c

/-- With the simple value rule there is such a path. -/
theorem World.exists_valueRuleVar (hE : S.ExtRefl) (hf : Δ.Has f (.pi A B)) (ha : Δ.Has a A) :
    ∃ t, Δ.ValueRuleVar A B f a t := by
  let Ω := Δ.family hf
  let γ := Hom.unfill hf
  let ρ := Tm.reflFam A B f
  have hρ : Δ.Has ρ _ := hf.reflFam
  have hN := hf.valueRuleRefl hE ha
  have hg := Hom.fn_ok hf
  have hk := Hom.family_var hf
  have hf' := hf.sub γ
  have hT := hf'.valueRule_ok hg hk (ha.sub γ)
  have eT : Ty.valueRule (A.subst γ.sub) (B.subst (lift γ.sub)) (f.subst γ.sub) (.var 1) (.var 0)
      (a.subst γ.sub) = Ty.valueRuleVar A B f a := by
    simp only [γ, Hom.subst_unfill, Hom.lift_unfill]
  have eP : Ty.pathsAt (B.subst (lift γ.sub)) (f.subst γ.sub) (.var 1) (a.subst γ.sub) =
      Ty.pathsAt B.wkUnder.wkUnder f.wk.wk (.var 1) a.wk.wk := by
    simp only [γ, Hom.subst_unfill, Hom.lift_unfill]
  -- some path for all functions and families
  have hd : Δ.Has (Tm.valueRuleRefl A B f a) ((Ty.valueRuleVar A B f a).subst (inst₂ f ρ)) := by
    rw [Ty.valueRuleVar_inst₂]; exact hN
  obtain ⟨s, hs⟩ := World.exists_over_family hf (eT ▸ hT) hd
  -- its difference from the wanted path, at the trivial family
  let φ : Hom Δ Ω := Hom.fill₁ hf hf hρ
  have hs₀ := hs.sub φ
  change Δ.Has (s.subst (inst₂ f ρ)) ((Ty.valueRuleVar A B f a).subst (inst₂ f ρ)) at hs₀
  rw [Ty.valueRuleVar_inst₂] at hs₀
  have hs₀ : Δ.Has _ (.id _ _ _) := hs₀
  have hN : Δ.Has _ (.id _ _ _) := hN
  have hw := hN.trans₂ hs₀.symm₂
  -- this loop, for a variable path from `f a`
  have hfa : Δ.Has (.app f a) (B.subst (inst a)) := hw.regular.2.id_inv.1.id_inv.2.1
  obtain ⟨l, hl, e⟩ := World.exists_loops hw hfa
  let V : Tm S := Tm.valueAt B.wkUnder.wkUnder f.wk.wk (.var 1)
    (.fnExt A.wk.wk B.wkUnder.wkUnder f.wk.wk (.var 1) (.var 0)) a.wk.wk
  rw [eT] at hT
  have hV : Ω.Has V (Ty.pathsAt B.wkUnder.wkUnder f.wk.wk (.var 1) a.wk.wk) := hT.id_inv.2.1
  have eB : B.wkUnder.wkUnder.subst (inst a.wk.wk) = (B.subst (inst a)).wk.wk := by
    rw [wkUnder_inst, wkUnder_inst]
  have hl' := hl.sub (Hom.pt hfa γ (p := V) (b := .app (.var 1) a.wk.wk) (by
    rw [Hom.subst_unfill, Hom.subst_unfill, ← eB]; exact hV))
  let L : Tm S := l.subst (cons V (cons (.app (.var 1) a.wk.wk) γ.sub))
  have hL : Ω.Has L (.id (Ty.pathsAt B.wkUnder.wkUnder f.wk.wk (.var 1) a.wk.wk) V V) := by
    rw [Ty.pathsAt, eB]
    refine (congrArg (Ω.Has L) ?_).mp hl'
    simp only [Exp.subst, Hom.pt, wk_subst_cons, γ, Hom.subst_unfill]; rfl
  have hs' : Ω.Has s (.id (Ty.pathsAt B.wkUnder.wkUnder f.wk.wk (.var 1) a.wk.wk) V
    (.app (.var 0) a.wk.wk)) := hs
  refine ⟨_, hL.trans₂ hs', ?_⟩
  have eV : V.subst (inst₂ f ρ) = Tm.valueAt B f f (.fnExt A B f f ρ) a := by
    simp only [V, Tm.valueAt_subst, wkUnder₂_inst₂, Exp.wk_wk_inst₂, Exp.subst]; rfl
  have eL : L.subst (inst₂ f ρ) =
      l.subst (inst₂ (.app f a) (Tm.valueAt B f f (.fnExt A B f f ρ) a)) := by
    rw [Exp.subst_subst]
    refine Exp.subst_congr _ ?_
    rintro (_ | _ | i)
    · exact eV
    · change Exp.app f (a.wk.wk.subst _) = Exp.app f a
      rw [Exp.wk_wk_inst₂]
    · rfl
  have eP : (Ty.pathsAt B.wkUnder.wkUnder f.wk.wk (.var 1) a.wk.wk).subst (inst₂ f ρ) =
      Ty.pathsAt B f f a := by
    rw [Ty.pathsAt_subst, wkUnder₂_inst₂, Exp.wk_wk_inst₂, Exp.wk_wk_inst₂]; rfl
  rw [Tm.trans_subst, eL, eP, eV, show (Exp.app (.var 0) a.wk.wk).subst (inst₂ f ρ) = .app ρ a by
    rw [Exp.subst, Exp.wk_wk_inst₂]; rfl]
  -- the difference and the path itself compose to the wanted path
  have k₁ := e.has.1
  refine Connected.then (Connected.trans₂ e (.self hs₀)) ?_
  refine (Connected.assoc₂ hN hs₀.symm₂ hs₀).then ?_
  exact (Connected.trans₂ (.self hN) (.symm_trans₂ hs₀)).then (.trans_refl₂ hN)

/-- **There is a path of the value rule.** -/
theorem World.ValueRule.exists (hE : S.ExtBeta ∨ S.ExtRefl) (hf : Δ.Has f (.pi A B))
    (ha : Δ.Has a A) (g k : Tm S) : ∃ t, Δ.ValueRule A B f g k a t := by
  by_cases h : S.ExtBeta
  · exact ⟨_, .inl ⟨h, rfl⟩⟩
  · obtain ⟨t, ht⟩ := World.exists_valueRuleVar (hE.resolve_left h) hf ha
    exact ⟨_, .inr ⟨h, t, ht, rfl⟩⟩

/-- It is typed. -/
theorem World.ValueRule.has (H : Δ.ValueRule A B f g k a t) (hf : Δ.Has f (.pi A B))
    (hg : Δ.Has g (.pi A B)) (hk : Δ.Has k (Ty.pointwise A B f g)) (ha : Δ.Has a A) :
    Δ.Has t (Ty.valueRule A B f g k a) := by
  obtain ⟨hF, hA, hB⟩ := hf.regular.2.pi_inv
  obtain ⟨h, rfl⟩ | ⟨-, t₀, ⟨h, -⟩, rfl⟩ := H
  · exact .fnExtBeta hF h hA hB hf hg hk ha ((hf.fnExt₁ hg hk).valueAt ha) (hk.family_app ha)
  · have : Δ.Has _ _ := World.Has.sub (Δ := Δ.family hf) h (Hom.fill₁ hf hg hk)
    change Δ.Has _ ((Ty.valueRuleVar A B f a).subst (inst₂ g k)) at this
    rwa [Ty.valueRuleVar_inst₂] at this

/-- **It is the only one**, up to paths. -/
theorem World.ValueRule.unique (H : Δ.ValueRule A B f g k a t) (H' : Δ.ValueRule A B f g k a t')
    (hf : Δ.Has f (.pi A B)) (hg : Δ.Has g (.pi A B)) (hk : Δ.Has k (Ty.pointwise A B f g))
    (ha : Δ.Has a A) : Connected R Δ.ctx (Ty.valueRule A B f g k a) t t' := by
  have ht := H.has hf hg hk ha
  obtain ⟨h, rfl⟩ | ⟨h, t₀, ⟨h₀, e₀⟩, rfl⟩ := H
  · obtain ⟨-, rfl⟩ | ⟨h', -⟩ := H'
    · exact .self ht
    · exact absurd h h'
  · obtain ⟨h', -⟩ | ⟨-, t₁, ⟨h₁, e₁⟩, rfl⟩ := H'
    · exact absurd h' h
    · have := Connected.over_family hf (s := t₀) (t := t₁) h₀ h₁ (by
        rw [Ty.valueRuleVar_inst₂]; exact e₀.then e₁.flip)
      have := Connected.sub (Δ := Δ.family hf) this (Hom.fill₁ hf hg hk)
      change Connected R Δ.ctx ((Ty.valueRuleVar A B f a).subst (inst₂ g k)) _ _ at this
      rwa [Ty.valueRuleVar_inst₂] at this

/-- **Substitution keeps it.** -/
theorem World.ValueRule.sub (H : Δ.ValueRule A B f g k a t) (hf : Δ.Has f (.pi A B))
    (θ : Hom Δ' Δ) : Δ'.ValueRule (A.subst θ.sub) (B.subst (lift θ.sub)) (f.subst θ.sub)
      (g.subst θ.sub) (k.subst θ.sub) (a.subst θ.sub) (t.subst θ.sub) := by
  obtain ⟨h, rfl⟩ | ⟨h, t₀, ⟨h₀, e₀⟩, rfl⟩ := H
  · exact .inl ⟨h, rfl⟩
  refine .inr ⟨h, t₀.subst (lift (lift θ.sub)), ⟨?_, ?_⟩, Tm.subst_inst₂ _ _ _ _⟩
  · have hP := hf.regular.2.subStable _ _ Δ'.ok θ.ok
    have hc := World.Has.family_ok (Δ := Δ') (hf.sub θ)
    have hl := θ.ok.lift (Δ'.ok.cons hP)
    have := h₀.subStable (familyCtx Δ'.ctx (A.subst θ.sub) (B.subst (lift θ.sub)) (f.subst θ.sub))
      (lift (lift θ.sub)) hc (by
        have := hl.lift (A := Ty.familyTo A B f) (by rw [Ty.familyTo_subst]; exact hc)
        rwa [Ty.familyTo_subst] at this)
    rwa [Ty.valueRuleVar_subst] at this
  · have := Connected.sub e₀ θ
    rwa [Ty.valueRule_subst, Tm.valueCenter_subst, Tm.reflFam_subst, Tm.subst_inst₂,
      Tm.reflFam_subst, Exp.subst, Exp.subst, Tm.reflFam_subst] at this

/-- With only the simple value rule, the path for the trivial family comes from this rule. -/
theorem World.ValueRule.refl (H : Δ.ValueRule A B f f (Tm.reflFam A B f) a t) (h : ¬ S.ExtBeta) :
    Connected R Δ.ctx (Ty.valueRule A B f f (Tm.reflFam A B f) a) t (Tm.valueRuleRefl A B f a) := by
  obtain ⟨h', -⟩ | ⟨-, t₀, ⟨-, e₀⟩, rfl⟩ := H
  · exact absurd h' h
  · exact e₀

end ComputationalPaths.DependentPath
