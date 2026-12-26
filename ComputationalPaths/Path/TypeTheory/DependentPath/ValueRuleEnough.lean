/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.ValueRuleLoops

/-!
# The first half of the value rule for extensionality is enough

The value rule says that the path which extensionality gives for a family `h x : f x = g x` has the
values `h`.  Its first half is the case of the trivial family: extensionality of `refl` is `refl`.
This file proves that the first half implies the whole rule, in every calculus with functions
(`extBeta_iff_refl`).

* `World.Realised.all`, `World.exists_hasValues`: every family of paths between the values of two
  functions is the family of the values of some path.
* `World.HasValues.extCorrected`: so extensionality can always be corrected such that the value rule
  holds.

For a type theory where the beta rule of functions is an equation this is a theorem of Voevodsky,
written up by Lumsdaine in "Strong functional extensionality from weak"
(https://homotopytypetheory.org/2011/12/19/strong-funext-from-weak/, 2011).  That argument makes the
type of functions with a family of paths from `f` a retract of a type of functions into pairs.
Here every beta rule is only a path, and extensionality with unknown values is the only way to use
such a path under a `λ`, so the retraction is not available as it stands.  The proof goes like this.

1. Extensionality into pairs gives a loop at a function with the right value at a single point `z`,
   up to conjugation by a path that does not depend on the family (`ValueRuleLoops.lean`).
2. Do this for all `z` together.  The values at `z` of the loop for `z` are again the values of one
   loop (`World.Lifts.diagonal` in `ValueRuleDiagonal.lean`).
3. So every family of loops is realised up to a fixed conjugation (`World.Lifts.exists_conj`).
   Since the family was arbitrary, the conjugation can be undone (`World.Lifts.loops`).

The proof uses pairs, identity types and functions in all contexts.  It does not say that
extensionality for one type of functions alone has this property.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World CategoryTheory
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ Δ' : World S R} {A B : Ty S} {a f g h k m p s t : Tm S}

/-- Up to conjugation by a fixed family of loops, every family of loops lifts. -/
theorem World.Lifts.exists_conj (hF : S.Functions) (hA : Derivable R (ty Δ.ctx A))
    (hs : (Δ.more hA).Has s B) : ∃ k, (Δ.more hA).Has k (.id B s s) ∧
      ∀ h, (Δ.more hA).Has h (.id B s s) →
        Δ.Lifts A B s s (Tm.trans B s s s k (Tm.trans B s s s h (Tm.symm B s s k))) := by
  have hB := hs.regular.2
  let Θ := Δ.more hA
  have hA' : Derivable R (ty Θ.ctx A.wk) := hA.wk_ty Θ.ok
  have up : ∀ {t : Tm S} {T : Ty S}, Θ.Has t T →
      (Θ.more hA').Has (t.ren (liftRen Nat.succ)) (T.ren (liftRen Nat.succ)) := fun ht =>
    ht.renStable _ _ (Θ.more hA').ok ((RenOk.wk Δ.ctx A).lift A)
  obtain ⟨w, hw, H⟩ := World.Lifts.exists_local hF hA' (up hs) (more_var hA)
  have hl : Δ.Has (.lam A B s) (.pi A B) := .lam hF hA hB hs
  have hβ := World.Has.betaVar hF hA hs
  -- the value of `w` where both variables are equal
  have hd : Θ.Has (w.subst (inst (.var 0))) (.id B s s) := by
    have := World.Has.sub hw (Hom.put (more_var hA))
    change Θ.Has _ (Exp.subst (.id _ _ _) (inst (.var 0))) at this
    rwa [Exp.subst, wkUnder_inst_zero, wkUnder_inst_zero] at this
  obtain ⟨n, hn, N⟩ := World.Lifts.exists_lift hF hA hβ
  have hv : Θ.Has (.app (Exp.lam A B s).wk (.var 0)) B := World.Has.app_var₁ hl
  refine ⟨_, hn.symm₂.trans₂ (hβ.trans₂ hd.symm₂), fun h hh => ?_⟩
  obtain ⟨g, hg, eg, p, hp, ep⟩ := H _ (up hh)
  rw [wkUnder_inst_zero, wkUnder_inst_zero, wkUnder_inst_zero] at eg
  have D := World.Lifts.diagonal hl (r := p) hp
  have hg₀ : Θ.Has (g.subst (inst (.var 0))) (.id B s s) := (Connected.has (Δ := Θ) eg).1
  -- the values of the path for `x`, at `x`
  have e : Connected R Θ.ctx (.id B (.app (Exp.lam A B s).wk (.var 0))
      (.app (Exp.lam A B s).wk (.var 0)))
      (Tm.ap B Tm.evalVar (Exp.lam A B s).wk (Exp.lam A B s).wk p)
      (Tm.trans B (.app (Exp.lam A B s).wk (.var 0)) s (.app (Exp.lam A B s).wk (.var 0))
        (Tm.betaVar s) (Tm.trans B s s (.app (Exp.lam A B s).wk (.var 0))
          (Tm.trans B s s s (Tm.symm B s s (w.subst (inst (.var 0))))
            (Tm.trans B s s s (g.subst (inst (.var 0))) (w.subst (inst (.var 0)))))
          (Tm.symm B (.app (Exp.lam A B s).wk (.var 0)) s (Tm.betaVar s)))) := by
    have := Connected.sub (Δ := Θ.more hA') ep (Hom.put (more_var hA))
    change Connected R Θ.ctx (Exp.subst _ (inst (.var 0))) (Exp.subst _ (inst (.var 0)))
      (Exp.subst _ (inst (.var 0))) at this
    have eb : (Tm.betaVar (s.ren (liftRen Nat.succ))).subst (inst (.var 0)) = Tm.betaVar s := by
      rw [Tm.betaVar, Exp.subst]
      refine congrArg (fun t => Exp.lamBeta t (.var 0)) ?_
      rw [Exp.subst_ren, Exp.subst_ren, Exp.ren_eq_subst]
      exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)
    have ev : (Exp.lam A.wk (B.ren (liftRen Nat.succ)) (s.ren (liftRen Nat.succ))).wk.subst
        (inst (.var 0)) = (Exp.lam A B s).wk := Exp.wk_inst _ _
    rw [Tm.valueVar_eq_ap, Tm.ap_subst] at this
    simp only [Tm.around, Tm.trans_subst, Tm.symm_subst, eb, Exp.subst, ev, wkUnder_inst_zero,
      Exp.wk_inst, inst_zero] at this
    exact this
  have L := D.congr hF hA e
  have hw₀ := hd.symm₂.trans₂ (hg₀.trans₂ hd)
  have hc := hβ.trans₂ (hw₀.trans₂ hβ.symm₂)
  have ehg : cl hg₀ = cl hh := Connected.cl_eq (Δ := Θ) eg
  have L' := (N.symm hF hA hn).trans hF hA hn.symm₂ (hc.trans₂ hn) (L.trans hF hA hc hn N)
  have hk := hn.symm₂.trans₂ (hβ.trans₂ hd.symm₂)
  refine L'.congr hF hA ((cl_eq_iff (hn.symm₂.trans₂ (hc.trans₂ hn))
    (hk.trans₂ (hh.trans₂ hk.symm₂))).1 ?_)
  rw [cl_trans hn.symm₂ (hc.trans₂ hn), cl_trans hc hn, cl_trans hβ (hw₀.trans₂ hβ.symm₂),
    cl_trans hw₀ hβ.symm₂, cl_trans hd.symm₂ (hg₀.trans₂ hd), cl_trans hg₀ hd, ehg,
    cl_trans hk (hh.trans₂ hk.symm₂), cl_trans hh hk.symm₂, cl_symm hk,
    cl_trans hn.symm₂ (hβ.trans₂ hd.symm₂), cl_trans hβ hd.symm₂, cl_symm hn, cl_symm hβ,
    cl_symm hd]
  simp [Groupoid.inv_eq_inv]

/-- **Every family of loops lifts.** -/
theorem World.Lifts.loops (hF : S.Functions) (hA : Derivable R (ty Δ.ctx A))
    (hh : (Δ.more hA).Has h (.id B s s)) : Δ.Lifts A B s s h := by
  obtain ⟨-, hs, -⟩ := hh.regular.2.id_inv
  obtain ⟨k, hk, H⟩ := World.Lifts.exists_conj hF hA hs
  have hk' := hk.symm₂
  have hc := hk'.trans₂ (hh.trans₂ hk)
  refine (H _ hc).congr hF hA ((cl_eq_iff (hk.trans₂ (hc.trans₂ hk')) hh).1 ?_)
  rw [cl_trans hk (hc.trans₂ hk'), cl_trans hc hk', cl_trans hk' (hh.trans₂ hk), cl_trans hh hk,
    cl_symm hk]
  simp [Groupoid.inv_eq_inv]

/-- **Every family of paths lifts.** -/
theorem World.Lifts.all (hF : S.Functions) (hA : Derivable R (ty Δ.ctx A))
    (hm : (Δ.more hA).Has m (.id B s t)) : Δ.Lifts A B s t m := by
  obtain ⟨m', hm', M⟩ := World.Lifts.exists_lift hF hA hm
  have hl := hm.trans₂ hm'.symm₂
  refine ((World.Lifts.loops hF hA hl).trans hF hA hl hm' M).congr hF hA
    ((cl_eq_iff (hl.trans₂ hm') hm).1 ?_)
  rw [cl_trans hl hm', cl_trans hm hm'.symm₂, cl_symm hm']
  simp [Groupoid.inv_eq_inv]

/-- **Every family of paths between the values of two functions is the family of the values of some
path between the functions.** -/
theorem World.Realised.all (hf : Δ.Has f (.pi A B)) (hg : Δ.Has g (.pi A B))
    (hm : Derivable R (tm (A :: Δ.ctx) m (Ty.valuePath B f g))) : Δ.Realised A B f g m := by
  obtain ⟨hF, hA, hB⟩ := hf.regular.2.pi_inv
  have hm : (Δ.more hA).Has m (.id B (.app f.wk (.var 0)) (.app g.wk (.var 0))) := hm
  obtain ⟨-, hfv, hgv⟩ := hm.regular.2.id_inv
  have hfl : Δ.Has (.lam A B (.app f.wk (.var 0))) (.pi A B) := .lam hF hA hB hfv
  have hgl : Δ.Has (.lam A B (.app g.wk (.var 0))) (.pi A B) := .lam hF hA hB hgv
  have bf := World.Has.betaVar hF hA hfv
  have bg := World.Has.betaVar hF hA hgv
  obtain ⟨a, ha, Ha⟩ := World.Realised.exists_family hf hfl bf.symm₂
  obtain ⟨b, hb, Hb⟩ := World.Realised.exists_family hg hgl bg.symm₂
  have ha : (Δ.more hA).Has a (.id B _ _) := ha
  have hb : (Δ.more hA).Has b (.id B _ _) := hb
  have hx := bf.symm₂.trans₂ (ha.symm₂.trans₂ (hm.trans₂ (hb.trans₂ bg)))
  have H := Ha.trans (World.Realised.trans (World.Lifts.all hF hA hx) Hb.symm)
  have hr := World.Has.around hF hA hx
  refine H.congr ((cl_eq_iff (Δ := Δ.more hA) (ha.trans₂ (hr.trans₂ hb.symm₂)) hm).1 ?_)
  have hr' : (Δ.more hA).Has _ (.id B _ _) := hr
  rw [cl_trans ha (hr'.trans₂ hb.symm₂), cl_trans hr' hb.symm₂,
    show cl hr' = _ from World.cl_around hF hA hx,
    cl_trans bf.symm₂ (ha.symm₂.trans₂ (hm.trans₂ (hb.trans₂ bg))),
    cl_trans ha.symm₂ (hm.trans₂ (hb.trans₂ bg)), cl_trans hm (hb.trans₂ bg), cl_trans hb bg,
    cl_symm bf, cl_symm ha, cl_symm hb]
  simp [Groupoid.inv_eq_inv]

/-- Every family of paths `h x : f x = g x` gives the values of a path from `f` to `g`. -/
theorem World.exists_hasValues (hf : Δ.Has f (.pi A B)) (hg : Δ.Has g (.pi A B))
    (hh : Δ.Has h (Ty.pointwise A B f g)) :
    ∃ p, Δ.Has p (.id (.pi A B) f g) ∧ Δ.HasValues A B f g p h :=
  World.Realised.all hf hg (World.Has.app_var₁ hh)

/-- **The corrected extensionality satisfies the value rule**, in every calculus with functions. -/
theorem World.HasValues.extCorrected (hf : Δ.Has f (.pi A B)) (hg : Δ.Has g (.pi A B))
    (hh : Δ.Has h (Ty.pointwise A B f g)) :
    Δ.HasValues A B f g (Tm.extCorrected A B f g h) h :=
  (extCorrected_hasValues_iff hf hg hh).2 (World.exists_hasValues hf hg hh)

/-- **The first half of the value rule is enough.**  For one type of functions in one context, the
value rule for extensionality holds if and only if extensionality of `refl` is `refl`. -/
theorem extBeta_iff_refl :
    (∀ f g h, Δ.Has f (.pi A B) → Δ.Has g (.pi A B) → Δ.Has h (Ty.pointwise A B f g) →
      Δ.HasValues A B f g (.fnExt A B f g h) h) ↔
    ∀ f, Δ.Has f (.pi A B) →
      Connected R Δ.ctx (.id (.pi A B) f f) (.fnExt A B f f (Tm.reflFam A B f)) (.refl f) := by
  refine extBeta_iff.trans (and_iff_left_of_imp fun _ f g h hf hg hh => ?_)
  exact World.exists_hasValues hf hg hh

/-- **Each of the two value rules gives the values of the paths of extensionality**, the rule for
every family of paths and the simple rule for the trivial family. -/
theorem World.HasValues.fnExt (hE : S.ExtBeta ∨ S.ExtRefl) (hf : Δ.Has f (.pi A B))
    (hg : Δ.Has g (.pi A B)) (hh : Δ.Has h (Ty.pointwise A B f g)) :
    Δ.HasValues A B f g (.fnExt A B f g h) h := by
  rcases hE with hE | hE
  · exact World.Has.fnExt_hasValues hE hf hg hh
  refine extBeta_iff_refl.2 (fun f hf => ?_) f g h hf hg hh
  obtain ⟨hF, hA, hB⟩ := hf.regular.2.pi_inv
  exact ⟨_, .fnExtRefl hF hE hA hB hf (hf.fnExt₁ hf hf.reflFam) (.refl hf.regular.2 hf)⟩

/-- The same at an argument. -/
theorem World.Has.fnExt_app (hE : S.ExtBeta ∨ S.ExtRefl) (hf : Δ.Has f (.pi A B))
    (hg : Δ.Has g (.pi A B)) (hh : Δ.Has h (Ty.pointwise A B f g)) (ha : Δ.Has a A) :
    Connected R Δ.ctx (.id (B.subst (inst a)) (.app f a) (.app g a))
      (Tm.valueAt B f g (.fnExt A B f g h) a) (.app h a) := by
  have hA := hf.regular.2.pi_inv.2.1
  have := Connected.sub (Δ := Δ.more hA) (World.HasValues.fnExt hE hf hg hh) (Hom.put ha)
  change Connected R Δ.ctx (Exp.subst (.id _ _ _) (inst a)) (Exp.subst _ (inst a))
    (Exp.subst (.app _ _) (inst a)) at this
  simpa only [Exp.subst, Tm.valueAt_subst, wkUnder_lift_inst, Exp.wk_inst, inst_zero] using this

end ComputationalPaths.DependentPath
