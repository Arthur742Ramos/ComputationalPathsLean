/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.ExtCorrected
import ComputationalPaths.Path.TypeTheory.DependentPath.LawTerms

/-!
# The expansion path of extensionality

Some calculi write extensionality with two paths: a computation path for the values of
`fnExt h`, and an expansion path from `fnExt` of the values of `p` to `p`, for each path `p`
between functions.  The step `fnExtEta` is this expansion path.  The rule `fnExtTriangle` relates
the two.

* `World.Has.valuesBeta₁`, `World.Has.valuesBeta₂`: extensionality for the values of a path `p`.
* `World.Has.extEta`, `World.Has.extEtaBeta`: the two sides of that rule are typed as soon as the
  path `p` and the element `a` are.  So without the rule they give a closed path
  (`Corner/ExpansionLoop.lean`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

section Terms

variable {Δ : World S R} {A B : Ty S} {a f g p q : Tm S}

theorem World.Has.fnExtEta₁ (hE : S.ExtBeta) (hη : S.ExtEta)
    (hp : Δ.Has p (.id (.pi A B) f g)) : Δ.Has (.fnExtEta A B f g p)
      (.id (.id (.pi A B) f g) (.fnExt A B f g (Tm.values A B f g p)) p) := by
  obtain ⟨hP, hf, hg⟩ := hp.regular.2.id_inv
  obtain ⟨hF, hA, hB⟩ := hP.pi_inv
  exact .fnExtEta hF hE hη hA hB hf hg hp hp.valueVar

theorem World.Has.valueAt₁ (hp : Δ.Has p (.id (.pi A B) f g)) (ha : Δ.Has a A) :
    Δ.Has (Tm.valueAt B f g p a) (.id (B.subst (inst a)) (.app f a) (.app g a)) := by
  obtain ⟨hP, hf, hg⟩ := hp.regular.2.id_inv
  obtain ⟨hF, hA, hB⟩ := hP.pi_inv
  exact .valueAt hF Δ.ok hA hB hf hg ha hp

theorem Tm.valueAt_inst (B : Ty S) (f g a q : Tm S) :
    (Tm.valueAt B.wkUnder f.wk g.wk (.var 0) a.wk).subst (inst q) = Tm.valueAt B f g q a := by
  rw [Tm.valueAt_subst]
  simp only [Exp.wk_inst, wkUnder_lift_inst, Exp.subst]
  rfl

/-- The value of the expansion path at an element is typed. -/
theorem World.Has.extEta (hE : S.ExtBeta) (hη : S.ExtEta)
    (hp : Δ.Has p (.id (.pi A B) f g)) (ha : Δ.Has a A) : Δ.Has (Tm.extEta A B f g p a)
      (.id (.id (B.subst (inst a)) (.app f a) (.app g a))
        (Tm.valueAt B f g (.fnExt A B f g (Tm.values A B f g p)) a) (Tm.valueAt B f g p a)) := by
  have hI := hp.regular.2
  obtain ⟨hP, hf, hg⟩ := hI.id_inv
  obtain ⟨hF, hA, hB⟩ := hP.pi_inv
  have hc := Δ.ok.cons hI
  have hk := Derivable.valueAt hF hc (hA.wk_ty hc) (.wkUnder hc hA hB) (hf.wk_tm hc) (hg.wk_tm hc)
    (ha.wk_tm hc) (.var hc .zero)
  rw [wkUnder_inst] at hk
  have := World.Has.ap₁ (hY := hI) (hp.valueAt₁ ha).regular.2 (k := Tm.valueAt B.wkUnder f.wk g.wk
    (.var 0) a.wk) hk (hp.fnExtEta₁ hE hη)
  rw [Tm.valueAt_inst, Tm.valueAt_inst, Tm.ap, Exp.wk, Tm.valueAt_ren] at this
  exact this

/-- The value rule for the family of the values of `p` is typed. -/
theorem World.Has.valuesBeta₁ (hE : S.ExtBeta) (hp : Δ.Has p (.id (.pi A B) f g))
    (ha : Δ.Has a A) : Δ.Has (.fnExtBeta A B f g (Tm.values A B f g p) a)
      (.id (.id (B.subst (inst a)) (.app f a) (.app g a))
        (Tm.valueAt B f g (.fnExt A B f g (Tm.values A B f g p)) a)
        (.app (Tm.values A B f g p) a)) := by
  obtain ⟨hP, hf, hg⟩ := hp.regular.2.id_inv
  obtain ⟨hF, hA, hB⟩ := hP.pi_inv
  have hv := hp.values
  have hn := World.Has.fnExt₁ hf hg hv
  have e₁ := Derivable.app hF hA (Ty.valuePath_ok hf hg) hv ha
  have eT : (Ty.valuePath B f g).subst (inst a) = .id (B.subst (inst a)) (.app f a) (.app g a) := by
    simp only [Exp.subst, Exp.wk_inst]; rfl
  rw [eT] at e₁
  exact .fnExtBeta hF hE hA hB hf hg hv ha (hn.valueAt₁ ha) e₁

/-- The value of this family at `a` is the value of `p` at `a`. -/
theorem World.Has.valuesBeta₂ (hp : Δ.Has p (.id (.pi A B) f g)) (ha : Δ.Has a A) :
    Δ.Has (.lamBeta (Tm.valueVar B f g p) a) (.id (.id (B.subst (inst a)) (.app f a) (.app g a))
      (.app (Tm.values A B f g p) a) (Tm.valueAt B f g p a)) := by
  obtain ⟨hP, hf, hg⟩ := hp.regular.2.id_inv
  obtain ⟨hF, hA, hB⟩ := hP.pi_inv
  have e₂ := Derivable.lamBeta hF hA (Ty.valuePath_ok hf hg) hp.valueVar ha
  have eT : (Ty.valuePath B f g).subst (inst a) = .id (B.subst (inst a)) (.app f a) (.app g a) := by
    simp only [Exp.subst, Exp.wk_inst]; rfl
  have ev : (Tm.valueVar B f g p).subst (inst a) = Tm.valueAt B f g p a := by
    rw [Tm.valueVar, Tm.valueAt_subst]
    simp only [Exp.wk_inst, wkUnder_lift_inst, Exp.subst]
    rfl
  rwa [eT, ev] at e₂

/-- The other side of the triangle rule is typed. -/
theorem World.Has.extEtaBeta (hE : S.ExtBeta) (hp : Δ.Has p (.id (.pi A B) f g))
    (ha : Δ.Has a A) : Δ.Has (Tm.extEtaBeta A B f g p a)
      (.id (.id (B.subst (inst a)) (.app f a) (.app g a))
        (Tm.valueAt B f g (.fnExt A B f g (Tm.values A B f g p)) a) (Tm.valueAt B f g p a)) :=
  World.Has.trans₂ (hp.valuesBeta₁ hE ha) (hp.valuesBeta₂ ha)

end Terms

end ComputationalPaths.DependentPath
