/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.PathCells
import ComputationalPaths.Path.TypeTheory.DependentPath.SoundRules

/-!
# The laws of paths respect the values

The terms of the laws of `PathCells.lean` are built from path induction, so they respect the values
because its rules do.  Only the laws that are needed for the values of base paths are treated:
`Tm.runit`, `Tm.srefl`, `Tm.compL` and `Tm.rinv`.
-/

namespace ComputationalPaths.DependentPath.Values.TmSound

open TypedPath Judgement
open DependentPath (cons inst inst₂)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {E : EdgeVals S} {Γ : Ctx S} {A : Ty S}
  {a b d p q q' s : Tm S}

theorem runit (ha : TmSound E Γ a A) (hb : TmSound E Γ b A) (hp : TmSound E Γ p (.id A a b)) :
    TmSound E Γ (Tm.runit A a b p) (.id (.id A a b) (Tm.trans A a b b p (.refl b)) p) := by
  have := jBeta hb (.id (ha.wk₂ hb) hb.endVar) (d := p) (by simpa [Exp.subst] using hp)
  simpa [Exp.subst, Tm.trans, Tm.runit] using this

theorem srefl (ha : TmSound E Γ a A) :
    TmSound E Γ (Tm.srefl A a) (.id (.id A a a) (Tm.symm A a a (.refl a)) (.refl a)) := by
  have := jBeta ha (.id ha.endVar (ha.wk₂ ha)) (d := .refl a)
    (by simpa [Exp.subst] using ha.refl)
  simpa [Exp.subst, Tm.symm, Tm.srefl] using this

theorem compL (ha : TmSound E Γ a A) (hb : TmSound E Γ b A) (hd : TmSound E Γ d A)
    (hp : TmSound E Γ p (.id A a b)) (hq : TmSound E Γ q (.id A b d))
    (hq' : TmSound E Γ q' (.id A b d)) (hs : TmSound E Γ s (.id (.id A b d) q q')) :
    TmSound E Γ (Tm.compL A a b d p q q' s) (.id (.id A a d) (Tm.trans A a b d p q)
      (Tm.trans A a b d p q')) := by
  have hu := trans (ha.wk₂ hq) (hb.wk₂ hq) (hd.wk₂ hq) (hp.wk₂ hq) hq.endVar
  have := map hq hq' hs (P := .id A a d) hu
  rw [Tm.compL, Tm.ap, Tm.onL, Tm.trans_wk, show (Exp.var 0 : Tm S).wk = .var 1 from rfl]
  simpa [Exp.subst] using this

theorem rinv (ha : TmSound E Γ a A) (hb : TmSound E Γ b A) (hp : TmSound E Γ p (.id A a b)) :
    TmSound E Γ (Tm.rinv A a b p) (.id (.id A a a) (Tm.trans A a b a p (Tm.symm A a b p))
      (.refl a)) := by
  have h₀ : TmSound E Γ (Tm.rinvRefl A a) (.id (.id A a a)
      (Tm.trans A a a a (.refl a) (Tm.symm A a a (.refl a))) (.refl a)) := by
    have hs := symm ha ha ha.refl
    exact trans (trans ha ha ha ha.refl hs) (trans ha ha ha ha.refl ha.refl) ha.refl
      (compL ha ha ha ha.refl hs ha.refl ha.srefl) (runit ha ha ha.refl)
  have ha₂ := ha.wk₂ ha
  have := J ha hb hp (.id (trans ha₂ ha.endVar ha₂ ha.pathVar (symm ha₂ ha.endVar ha.pathVar))
    ha₂.refl) (d := Tm.rinvRefl A a) (by simpa [Exp.subst] using h₀)
  simpa [Exp.subst, Tm.rinv] using this

end ComputationalPaths.DependentPath.Values.TmSound
