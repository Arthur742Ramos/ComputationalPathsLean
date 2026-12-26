/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.ValueRuleEnough

/-!
# Induction on a function with a family of paths

Fix a function `f`.  A function `g` with a family of paths `k x : f x = g x` is a path from `f` to
`g`, up to paths, so a statement about `g` and `k` has to be shown only for `f` with the family of
trivial paths (`World.exists_over_family`, `Connected.over_family`).  This holds in every calculus
with functions, because every family of paths is the family of the values of some path
(`ValueRuleEnough.lean`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ Δ' : World S R} {A B C : Ty S} {a d f g h k k' s t : Tm S}

/-- The type of the families of paths from `f x` to `g x`, for a new variable `g`. -/
abbrev Ty.familyTo (A B : Ty S) (f : Tm S) : Ty S := Ty.pointwise A.wk B.wkUnder f.wk (.var 0)

/-- The context with a new function `g` and a new family of paths `k x : f x = g x`. -/
abbrev familyCtx (Γ : Ctx S) (A B : Ty S) (f : Tm S) : Ctx S := Ty.familyTo A B f :: .pi A B :: Γ

theorem Ty.pointwise_subst (A B : Ty S) (f g : Tm S) (σ : Nat → Tm S) :
    (Ty.pointwise A B f g).subst σ =
      Ty.pointwise (A.subst σ) (B.subst (lift σ)) (f.subst σ) (g.subst σ) := by
  rw [Exp.subst, Ty.valuePath_subst]

theorem Ty.familyTo_subst (A B : Ty S) (f : Tm S) (σ : Nat → Tm S) :
    (Ty.familyTo A B f).subst (lift σ) =
      Ty.familyTo (A.subst σ) (B.subst (lift σ)) (f.subst σ) := by
  rw [Ty.pointwise_subst, wk_subst_lift, wk_subst_lift, Exp.wkUnder, Tm.wkUnder_subst]; rfl

theorem Ty.familyTo_cons (A B : Ty S) (f g : Tm S) (σ : Nat → Tm S) :
    (Ty.familyTo A B f).subst (cons g σ) =
      Ty.pointwise (A.subst σ) (B.subst (lift σ)) (f.subst σ) g := by
  rw [Ty.pointwise_subst, wk_subst_cons, wk_subst_cons]
  have : B.wkUnder.subst (lift (cons g σ)) = B.subst (lift σ) := by
    rw [Exp.wkUnder, Exp.subst_ren]
    exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)
  rw [this]; rfl

theorem Ty.familyTo_inst (A B : Ty S) (f g : Tm S) :
    (Ty.familyTo A B f).subst (inst g) = Ty.pointwise A B f g := by
  have := Ty.familyTo_cons A B f g .var
  rw [Exp.subst_var, Exp.subst_var] at this
  rw [show inst g = cons g .var from rfl, this]
  congr 2; exact (Exp.subst_congr _ (by rintro (_ | i) <;> rfl)).trans B.subst_var

/-- The context of a function and a family of paths from `f`. -/
theorem World.Has.family_ok (hf : Δ.Has f (.pi A B)) :
    Derivable R (.ctx (familyCtx Δ.ctx A B f)) := by
  have hP := hf.regular.2
  have hc := Δ.ok.cons hP
  have hf' : (Δ.more hP).Has f.wk (.pi A.wk B.wkUnder) := hf.wk_tm hc
  exact hc.cons (Ty.pointwise_ok hf' (more_var hP))

/-- The world with a function and a family of paths from `f`. -/
abbrev World.family (Δ : World S R) (hf : Δ.Has f (.pi A B)) : World S R :=
  ⟨_, hf.family_ok⟩

/-- Fill in a function `g` and a family `k`. -/
def World.Hom.fill (hf : Δ.Has f (.pi A B)) (θ : Hom Δ' Δ)
    (hg : Δ'.Has g ((Exp.pi A B).subst θ.sub))
    (hk : Δ'.Has k (Ty.pointwise (A.subst θ.sub) (B.subst (lift θ.sub)) (f.subst θ.sub) g)) :
    Hom Δ' (Δ.family hf) where
  sub := cons k (cons g θ.sub)
  ok := (θ.ok.cons hg).cons (by rw [Ty.familyTo_cons]; exact hk)

/-- Fill in a function `g` and a family `k` in the same world. -/
def World.Hom.fill₁ (hf : Δ.Has f (.pi A B)) (hg : Δ.Has g (.pi A B))
    (hk : Δ.Has k (Ty.pointwise A B f g)) : Hom Δ (Δ.family hf) where
  sub := inst₂ g k
  ok := by
    refine ((Hom.id Δ).ok.cons (a := g) (A := .pi A B) ?_).cons ?_
    · rw [show (Exp.pi A B).subst (Hom.id Δ).sub = _ from Exp.subst_var _]; exact hg
    · have := Ty.familyTo_inst A B f g
      exact this ▸ hk

/-- Forget the function and the family. -/
def World.Hom.unfill (hf : Δ.Has f (.pi A B)) : Hom (Δ.family hf) Δ where
  sub i := .var (i + 2)
  ok i B l := by
    have := Derivable.var (R := R) (Δ.family hf).ok (.succ (.succ l))
    rwa [show B.wk.wk = B.subst fun i => .var (i + 2) by
      rw [Exp.wk, Exp.wk, Exp.ren_ren, Exp.ren_eq_subst]] at this

theorem World.Hom.subst_unfill {i : Kind} (t : Exp S i) (hf : Δ.Has f (.pi A B)) :
    t.subst (Hom.unfill hf).sub = t.wk.wk := by
  rw [Exp.wk, Exp.wk, Exp.ren_ren, Exp.ren_eq_subst]; rfl

theorem World.Hom.lift_unfill {i : Kind} (t : Exp S i) (hf : Δ.Has f (.pi A B)) :
    t.subst (lift (Hom.unfill hf).sub) =
      (t.ren (liftRen Nat.succ)).ren (liftRen Nat.succ) := by
  rw [Exp.ren_ren, Exp.ren_eq_subst]
  exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)

/-- The variable for the function. -/
theorem World.Hom.fn_ok (hf : Δ.Has f (.pi A B)) :
    (Δ.family hf).Has (.var 1) ((Exp.pi A B).subst (Hom.unfill hf).sub) := by
  rw [Hom.subst_unfill]; exact .var (Δ.family hf).ok (.succ .zero)

/-- The variable for the family of paths. -/
theorem World.Hom.family_var (hf : Δ.Has f (.pi A B)) :
    (Δ.family hf).Has (.var 0) (Ty.pointwise (A.subst (Hom.unfill hf).sub)
      (B.subst (lift (Hom.unfill hf).sub)) (f.subst (Hom.unfill hf).sub) (.var 1)) := by
  have := Derivable.var (Δ.family hf).ok (.zero (Γ := .pi A B :: Δ.ctx) (A := Ty.familyTo A B f))
  rw [← Ty.familyTo_cons, show (Ty.familyTo A B f).subst (cons (.var 1) (Hom.unfill hf).sub) =
    (Ty.familyTo A B f).wk from ?_]
  · exact this
  · rw [Exp.wk, Exp.ren_eq_subst]
    exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)

/-- A term of the type `C[g, k]` gives one of the type `C[g, k']`, if there is a path from `k` to
`k'`. -/
theorem World.Has.carry_family (hf : Δ.Has f (.pi A B))
    (hC : Derivable R (ty (familyCtx Δ.ctx A B f) C)) (θ : Hom Δ' Δ)
    (hg : Δ'.Has g ((Exp.pi A B).subst θ.sub)) (e : Connected R Δ'.ctx
      (Ty.pointwise (A.subst θ.sub) (B.subst (lift θ.sub)) (f.subst θ.sub) g) k k')
    (ht : Δ'.Has t (C.subst (cons k (cons g θ.sub)))) :
    ∃ t', Δ'.Has t' (C.subst (cons k' (cons g θ.sub))) := by
  obtain ⟨r, hr⟩ := e
  obtain ⟨hK, hk, hk'⟩ := hr.regular.2.id_inv
  let Ξ := Δ'.more hK
  let δ : Hom Ξ Δ' := Hom.drop hK
  let C₁ : Ty S := C.subst (cons (.var 0) fun i => (cons g θ.sub i).wk)
  have hC₁ : Derivable R (ty Ξ.ctx C₁) := by
    have hg' := hg.sub δ
    rw [← Hom.subst_comp] at hg'
    have hk₀ := more_var hK
    rw [← subst_drop _ hK, Ty.pointwise_subst, ← Hom.subst_comp] at hk₀
    have := hC.subStable _ _ Ξ.ok (Hom.fill hf (θ.comp δ) hg' (k := .var 0) (by
      have e : (B.subst (lift θ.sub)).subst (lift δ.sub) = B.subst (lift (θ.comp δ).sub) := by
        rw [Exp.subst_subst, Exp.lift_subst]; rfl
      rw [← e, Hom.subst_comp f]; exact hk₀)).ok
    refine (congrArg (fun T => Derivable R (ty Ξ.ctx T)) ?_).mp this
    refine Exp.subst_congr _ ?_
    rintro (_ | _ | i)
    · rfl
    · exact subst_drop _ hK
    · exact subst_drop _ hK
  have eC : ∀ x : Tm S, C₁.subst (inst x) = C.subst (cons x (cons g θ.sub)) := fun x => by
    rw [Exp.subst_subst]
    refine Exp.subst_congr _ ?_
    rintro (_ | i)
    · rfl
    · exact Exp.wk_inst _ _
  have := Derivable.transport Δ'.ok hK hC₁ hk hk' hr (x := t) (by rw [eC]; exact ht)
  exact ⟨_, by rwa [eC] at this⟩

private theorem lift_vars : lift (S := S) (fun i => .var i) = fun i => .var i := by
  funext i; cases i <;> rfl

/-- **A term of the type `C[f, refl]` gives a term of the type `C[g, k]`.** -/
theorem World.exists_over_family (hf : Δ.Has f (.pi A B))
    (hC : Derivable R (ty (familyCtx Δ.ctx A B f) C))
    (hd : Δ.Has d (C.subst (inst₂ f (Tm.reflFam A B f)))) : ∃ s, (Δ.family hf).Has s C := by
  obtain ⟨hF, hA, hB⟩ := hf.regular.2.pi_inv
  -- the statement along a path from `f`
  let Θ := Δ.path hf
  let β := Hom.back hf
  have hv := Hom.path_ok hf
  rw [← Hom.subst_back _ hf, ← Hom.subst_back _ hf] at hv
  let θ : Hom Θ (Δ.family hf) := Hom.fill hf β hv.regular.2.id_inv.2.2 (World.Has.values hv)
  have hC' : Derivable R (ty Θ.ctx (C.subst θ.sub)) := hC.subStable _ _ Θ.ok θ.ok
  obtain ⟨d', hd'⟩ := World.Has.carry_family (Δ' := Δ) (g := f) hf hC (Hom.id Δ)
    (by rw [show (Exp.pi A B).subst (Hom.id Δ).sub = _ from Exp.subst_var _]; exact hf)
    (k := Tm.reflFam A B f) (k' := Tm.values A B f f (.refl f)) (by
      have := (Connected.values_refl hf).flip
      change Connected R Δ.ctx (Ty.pointwise (A.subst .var) (B.subst (lift .var)) (f.subst .var) f)
        _ _
      rw [show lift (S := S) .var = .var from lift_vars, Exp.subst_var, Exp.subst_var,
        Exp.subst_var]
      exact this) hd
  have es : (cons (Tm.values A B f f (.refl f)) (cons f (Hom.id Δ).sub) : Nat → Tm S) =
      fun i => (θ.sub i).subst (inst₂ f (.refl f)) := by
    funext i
    rcases i with _ | _ | i
    · change _ = (Tm.values (A.subst β.sub) (B.subst (lift β.sub)) (f.subst β.sub) (.var 1)
        (.var 0)).subst _
      simp only [Tm.values_subst, β, back_inst₂, back_inst₂_lift, Exp.subst, inst₂_one,
        inst₂_zero]
      rfl
    · rfl
    · rfl
  rw [es, ← Exp.subst_subst] at hd'
  have hs : Θ.Has _ _ := .jOver hf hC' hd'
  -- every family is the family of the values of a path
  let Ω := Δ.family hf
  let γ := Hom.unfill hf
  have hg := Hom.fn_ok hf
  have hk := Hom.family_var hf
  have hf' := hf.sub γ
  obtain ⟨p, hp, e⟩ := World.exists_hasValues hf' hg hk
  have hs' := hs.sub (Hom.pt hf γ hp)
  have es' : (fun i => (θ.sub i).subst (Hom.pt hf γ hp).sub) =
      cons (Tm.values (A.subst γ.sub) (B.subst (lift γ.sub)) (f.subst γ.sub) (.var 1) p)
        (cons (.var 1) γ.sub) := by
    funext i
    rcases i with _ | _ | i
    · change (Tm.values (A.subst β.sub) (B.subst (lift β.sub)) (f.subst β.sub) (.var 1)
        (.var 0)).subst _ = Tm.values _ _ _ _ _
      simp only [Tm.values_subst, ← Hom.subst_comp, Exp.subst]
      rw [Exp.subst_subst, Exp.lift_subst]
      rfl
    · rfl
    · rfl
  rw [Exp.subst_subst, es'] at hs'
  obtain ⟨t, ht⟩ := World.Has.carry_family hf hC γ hg (k' := .var 0) (by
    obtain ⟨-, hA', hB'⟩ := hf'.regular.2.pi_inv
    exact (connected_pi_iff hF Ω.ok hA' (Ty.valuePath_ok hf' hg) hp.values hk).2
      (Connected.then (Δ := Ω.more hA') (Connected.flip (Δ := Ω.more hA') hp.hasValues) e)) hs'
  refine ⟨t, (congrArg (fun T => Ω.Has t T) ?_).mp ht⟩
  refine (Exp.subst_congr _ ?_).trans C.subst_var
  rintro (_ | _ | i) <;> rfl

/-- **Terms over a function and a family of paths are connected** if they are for `f` and the
family of trivial paths. -/
theorem Connected.over_family (hf : Δ.Has f (.pi A B)) (hs : (Δ.family hf).Has s C)
    (ht : (Δ.family hf).Has t C) (e : Connected R Δ.ctx (C.subst (inst₂ f (Tm.reflFam A B f)))
      (s.subst (inst₂ f (Tm.reflFam A B f))) (t.subst (inst₂ f (Tm.reflFam A B f)))) :
    Connected R (Δ.family hf).ctx C s t := by
  obtain ⟨r, hr⟩ := e
  exact World.exists_over_family hf (.id hs.regular.2 hs ht) hr

end ComputationalPaths.DependentPath
