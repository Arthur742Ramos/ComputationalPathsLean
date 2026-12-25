/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.WorldPaths

/-!
# The triangle for every term

By default the triangle rule for pairs applies to one term only, the pair `(x, y)` of the two
components (`Families.Observes`).  This file proves the triangle for every term `h` that depends
on `x` and `y`:

* `Connected.triangle`: `Tm.obsEta A X B h s` and `Tm.obsBeta X B h s` are connected.

The proof writes `h` as a term of the pair.  Let `k[u] = h[fst u, snd u]`.  Then the beta steps
give a path from `k[(x, y)]` to `h`.  By naturality (`Square.of_family`) the two computations of
`(x, y)`, sent along `k`, form squares with the two computations of `h`, with the same sides.
The rule connects the first two, so the other two are connected as well.

So a path of its own for every `h` is not needed.  It would also do harm:
`TriangleLoops.lean` shows that it gives paths between paths that come from no relation.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ : World S R} {A B T X : Ty S} {a a' b h p q s z z' N : Tm S}

/-- The term `h` at the two projections of a variable. -/
def Tm.onWhole (h : Tm S) : Tm S :=
  h.subst (cons (.snd (.var 0)) (cons (.fst (.var 0)) fun i => .var (i + 1)))

/-- The world with two more points, `x : A` and `y : B[x]`. -/
abbrev World.more₂ (Δ : World S R) (hA : Derivable R (ty Δ.ctx A))
    (hB : Derivable R (ty (A :: Δ.ctx) B)) : World S R := (Δ.more hA).more hB

section Triangle

variable {hA : Derivable R (ty Δ.ctx A)} {hB : Derivable R (ty (A :: Δ.ctx) B)}

theorem World.Has.pairVars : (Δ.more₂ hA hB).Has (Tm.pairVars B) (Exp.sig A B).wk.wk := by
  have hc := (Δ.more₂ hA hB).ok
  have hA' := (hA.wk_ty (Δ.more hA).ok).wk_ty hc
  have hB' := Derivable.wkUnder hc (hA.wk_ty (Δ.more hA).ok) (.wkUnder (Δ.more hA).ok hA hB)
  exact .pair hA' hB' (.var hc (.succ .zero)) (by rw [wkUnder_end]; exact .var hc .zero)

variable (hh : (Δ.more₂ hA hB).Has h X.wk.wk)
include hh

theorem World.Has.onWhole : (Δ.more (.sig hA hB)).Has h.onWhole X.wk := by
  have hS := Derivable.sig hA hB
  have hc := (Δ.more hS).ok
  have hv := more_var hS
  have hA' := hA.wk_ty hc
  have hB' := Derivable.wkUnder hc hA hB
  have e : ∀ {i : Kind} (t : Exp S i), (t.subst fun j => .var (j + 1)) = t.wk := fun t => by
    rw [Exp.wk, Exp.ren_eq_subst]
  have o : SubOk R Δ.ctx (Δ.more hS).ctx fun j => .var (j + 1) := (Hom.drop hS).ok
  have eB : B.subst (cons (.fst (.var 0)) fun j => .var (j + 1)) =
      B.wkUnder.subst (inst (.fst (.var 0))) := by
    rw [Exp.wkUnder, Exp.subst_ren]
    exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)
  have := hh.subStable _ _ hc ((o.cons (by rw [e]; exact .fst hA' hB' hv)).cons
    (by rw [eB]; exact .snd hA' hB' hv))
  rwa [wk_subst_cons, wk_subst_cons, e] at this

/-- The beta steps give a path from `h`, at the projections of the pair `(x, y)`, to `h`. -/
theorem World.Has.exists_beta (hX : Derivable R (ty Δ.ctx X)) :
    ∃ N, (Δ.more₂ hA hB).Has N (.id X.wk.wk
      ((h.onWhole.subst (lift fun i => .var (i + 2))).subst (inst (Tm.pairVars B))) h) := by
  have hc := (Δ.more₂ hA hB).ok
  have hA' := (hA.wk_ty (Δ.more hA).ok).wk_ty hc
  have hB' := Derivable.wkUnder hc (hA.wk_ty (Δ.more hA).ok) (.wkUnder (Δ.more hA).ok hA hB)
  have hX' := (hX.wk_ty (Δ.more hA).ok).wk_ty hc
  have x₁ : (Δ.more₂ hA hB).Has (.var 1) A.wk.wk := .var hc (.succ .zero)
  have y₁ : (Δ.more₂ hA hB).Has (.var 0) (B.wkUnder.wkUnder.subst (inst (.var 1))) := by
    rw [wkUnder_end]; exact .var hc .zero
  have hp : (Δ.more₂ hA hB).Has (Tm.pairVars B) (.sig A.wk.wk B.wkUnder.wkUnder) := .pairVars
  have o : SubOk R Δ.ctx (Δ.more₂ hA hB).ctx fun i => .var (i + 2) := .shift₂ hc
  have eA : A.subst (fun i => .var (i + 2)) = A.wk.wk := subst_shift₂ A
  have eB : B.subst (lift fun i => .var (i + 2)) = B.wkUnder.wkUnder := by
    rw [Exp.wkUnder, Exp.wkUnder, Exp.ren_ren, Exp.ren_eq_subst]
    exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)
  have o₁ := o.lift (A := A) (by rw [eA]; exact hc.cons hA')
  have o₂ := o₁.lift (A := B) (by rw [eA, eB]; exact (hc.cons hA').cons hB')
  have hh' := hh.subStable _ _ (by rw [eA, eB]; exact (hc.cons hA').cons hB') o₂
  rw [wk_subst_lift, wk_subst_lift, subst_shift₂ X, eA, eB] at hh'
  have := Derivable.map₂ hc hA' hB' hh' hX' (.fst hA' hB' hp) x₁ (.fstBeta hA' hB' x₁ y₁)
    (.snd hA' hB' hp) y₁ (.sndBeta hA' hB' x₁ y₁)
  have e₁ : Tm.at₂ (h.subst (lift (lift fun i => .var (i + 2)))) (.var 1) (.var 0) = h := by
    rw [Tm.at₂, Exp.subst_subst]
    refine (Exp.subst_congr _ ?_).trans h.subst_var
    rintro (_ | _ | i) <;> rfl
  have e₂ : Tm.at₂ (h.subst (lift (lift fun i => .var (i + 2)))) (.fst (Tm.pairVars B))
      (.snd (Tm.pairVars B)) =
      (h.onWhole.subst (lift fun i => .var (i + 2))).subst (inst (Tm.pairVars B)) := by
    rw [Tm.at₂, Exp.subst_subst, Tm.onWhole, Exp.subst_subst, Exp.subst_subst]
    refine Exp.subst_congr _ ?_
    rintro (_ | _ | i) <;> rfl
  rw [e₁, e₂] at this
  exact ⟨_, this⟩

variable (hX : Derivable R (ty Δ.ctx X))
  (hN : (Δ.more₂ hA hB).Has N (.id X.wk.wk
      ((h.onWhole.subst (lift fun i => .var (i + 2))).subst (inst (Tm.pairVars B))) h))
include hX hN

/-- The square of a path, for two components that depend on its end. -/
theorem Square.of_components {σ : Nat → Tm S} (hb : Δ.Has b T)
    (hσ : SubOk R (Δ.more₂ hA hB).ctx (Δ.path hb).ctx σ) (e : ∀ i, σ (i + 2) = .var (i + 2))
    (hp : Δ.Has p (.id T b z)) :
    Square Δ X h.onWhole (((Tm.pairVars B).subst σ).subst (inst₂ b (.refl b)))
      (((Tm.pairVars B).subst σ).subst (inst₂ z p))
      (Tm.map (.sig A B) ((Tm.pairVars B).subst σ) b z p)
      ((h.subst σ).subst (inst₂ b (.refl b))) ((h.subst σ).subst (inst₂ z p))
      (Tm.map X (h.subst σ) b z p)
      ((N.subst σ).subst (inst₂ b (.refl b))) ((N.subst σ).subst (inst₂ z p)) := by
  let ψ : Hom (Δ.path hb) (Δ.more₂ hA hB) := ⟨σ, hσ⟩
  have w : ∀ {i : Kind} (t : Exp S i), t.wk.wk.subst σ = t.wk.wk := fun t => by
    rw [← subst_shift₂, Exp.subst_subst]; exact Exp.subst_congr _ e
  refine .of_family hX hh.onWhole hb (World.Has.pairVars.sub' ψ (w _)) (hh.sub' ψ (w _))
    (hN.sub' ψ ?_) hp
  have e' : (h.onWhole.subst (lift fun i => .var (i + 2))).subst (lift σ) =
      h.onWhole.subst (lift (Hom.back hb).sub) := by
    rw [Exp.subst_subst]
    refine Exp.subst_congr _ ?_
    rintro (_ | i)
    · rfl
    · exact congrArg Exp.wk (e i)
  change Exp.id (Exp.subst _ σ) (Exp.subst _ σ) (h.subst σ) = _
  rw [w X, inst_subst₁, e']

omit hh hX in
/-- The sides of the squares. -/
theorem World.Has.beta_at (ha : Δ.Has a A) (hz : Δ.Has z (B.subst (inst a))) :
    Δ.Has (Tm.at₂ N a z) (.id X (h.onWhole.subst (inst (Tm.at₂ (Tm.pairVars B) a z)))
      (Tm.at₂ h a z)) := by
  have := hN.subStable _ (inst₂ a z) Δ.ok (((SubOk.id Δ.ok).cons (by rwa [A.subst_var])).cons hz)
  have e : (h.onWhole.subst (lift fun i => .var (i + 2))).subst (lift (inst₂ a z)) =
      h.onWhole := by
    rw [Exp.subst_subst]
    exact (Exp.subst_congr _ (by rintro (_ | i) <;> rfl)).trans (Exp.subst_var _)
  simpa only [Exp.subst, Exp.wk_wk_inst₂, inst_subst₁, e] using this

/-- The squares of `Tm.map₂`. -/
theorem Square.map₂ (ha : Δ.Has a A) (hz : Δ.Has z (B.subst (inst a)))
    (hp : Δ.Has p (.id A a a'))
    (hq : Δ.Has q (.id (B.subst (inst a')) (Tm.transport B a a' p z) z')) :
    Square Δ X h.onWhole (Tm.at₂ (Tm.pairVars B) a z) (Tm.at₂ (Tm.pairVars B) a' z')
      (Tm.map₂ (.sig A B) B (Tm.pairVars B) a a' p z z' q) (Tm.at₂ h a z) (Tm.at₂ h a' z')
      (Tm.map₂ X B h a a' p z z' q) (Tm.at₂ N a z) (Tm.at₂ N a' z') := by
  have hS := Derivable.sig hA hB
  have pr := World.Has.pairVars (hA := hA) (hB := hB)
  have ha' : Δ.Has a' A := hp.regular.2.id_inv.2.2
  have hz' : Δ.Has z' _ := hq.regular.2.id_inv.2.2
  have hr := Derivable.refl hA ha
  have hz₀ := Derivable.transport Δ.ok hA hB ha ha hr hz
  have hz₁ := Derivable.transport Δ.ok hA hB ha ha' hp hz
  have k : Δ.Has (.jBeta B.wk a z)
      (.id (B.subst (inst a)) (Tm.transport B a a (.refl a) z) z) := by
    have := Derivable.jBeta hA ha (hB.wk_ty (.pathCtx Δ.ok hA ha)) (d := z)
      (by rwa [Exp.wk_inst₂])
    rwa [Exp.wk_inst₂] at this
  have s₁ := Square.of_components hh hX hN hz₀ (.onSnd Δ.ok hB ha hz₀) (fun _ => rfl) k
  have s₂ := Square.of_components hh hX hN ha (.onFst Δ.ok hA hB ha hz) (fun _ => rfl) hp
  have s₃ := Square.of_components hh hX hN hz₁ (.onSnd Δ.ok hB ha' hz₁) (fun _ => rfl) hq
  change Square _ _ _ ((Tm.onSnd _ _).subst _) ((Tm.onSnd _ _).subst _)
    (Tm.map _ (Tm.onSnd _ _) _ _ _) ((Tm.onSnd _ _).subst _) ((Tm.onSnd _ _).subst _)
    (Tm.map _ (Tm.onSnd _ _) _ _ _) ((Tm.onSnd _ _).subst _) ((Tm.onSnd _ _).subst _) at s₁ s₃
  change Square _ _ _ ((Tm.onFst _ _ _ _).subst _) ((Tm.onFst _ _ _ _).subst _)
    (Tm.map _ (Tm.onFst _ _ _ _) _ _ _) ((Tm.onFst _ _ _ _).subst _) ((Tm.onFst _ _ _ _).subst _)
    (Tm.map _ (Tm.onFst _ _ _ _) _ _ _) ((Tm.onFst _ _ _ _).subst _)
    ((Tm.onFst _ _ _ _).subst _) at s₂
  simp only [Tm.onSnd_inst₂] at s₁ s₃
  simp only [Tm.onFst_inst₂] at s₂
  have m : ∀ {h X}, Derivable R (ty Δ.ctx X) → (Δ.more₂ hA hB).Has h X.wk.wk →
      Δ.Has (Tm.map X (Tm.onSnd h a) (Tm.transport B a a (.refl a) z) z (.jBeta B.wk a z))
        (.id X (Tm.at₂ h a (Tm.transport B a a (.refl a) z)) (Tm.at₂ h a z)) ∧
      Δ.Has (Tm.map X (Tm.onFst B h a z) a a' p) (.id X
        (Tm.at₂ h a (Tm.transport B a a (.refl a) z)) (Tm.at₂ h a' (Tm.transport B a a' p z))) ∧
      Δ.Has (Tm.map X (Tm.onSnd h a') (Tm.transport B a a' p z) z' q)
        (.id X (Tm.at₂ h a' (Tm.transport B a a' p z)) (Tm.at₂ h a' z')) := by
    intro h X hX hh
    have m₁ := Derivable.map Δ.ok (.inst_ty Δ.ok hB ha) hX hz₀ hz k (.onSnd Δ.ok hB hh ha hz₀)
    have m₂ := Derivable.map Δ.ok hA hX ha ha' hp (.onFst Δ.ok hA hB hh ha hz)
    have m₃ := Derivable.map Δ.ok (.inst_ty Δ.ok hB ha') hX hz₁ hz' hq (.onSnd Δ.ok hB hh ha' hz₁)
    rw [Tm.onSnd_inst₂, Tm.onSnd_inst₂] at m₁ m₃
    rw [Tm.onFst_inst₂, Tm.onFst_inst₂] at m₂
    exact ⟨m₁, m₂, m₃⟩
  obtain ⟨p₁, p₂, p₃⟩ := m hS pr
  obtain ⟨q₁, q₂, q₃⟩ := m hX hh
  have n := fun {a z} => World.Has.beta_at hN (a := a) (z := z)
  have k := hh.onWhole
  exact .trans hX k p₁.symm₂ (p₂.trans₂ p₃) q₁.symm₂ (q₂.trans₂ q₃) (n ha hz) (n ha hz₀) (n ha' hz')
    (.symm hX k p₁ q₁ (n ha hz₀) (n ha hz) s₁)
    (.trans hX k p₂ p₃ q₂ q₃ (n ha hz₀) (n ha' hz₁) (n ha' hz') s₂ s₃)

/-- The square of the eta step. -/
theorem Square.obsEta (hs : Δ.Has s (.sig A B)) :
    Square Δ X h.onWhole (Tm.at₂ (Tm.pairVars B) (.fst (Tm.eta B s)) (.snd (Tm.eta B s)))
      (Tm.at₂ (Tm.pairVars B) (.fst s) (.snd s)) (Tm.obsEta A (.sig A B) B (Tm.pairVars B) s)
      (Tm.at₂ h (.fst (Tm.eta B s)) (.snd (Tm.eta B s))) (Tm.at₂ h (.fst s) (.snd s))
      (Tm.obsEta A X B h s) (Tm.at₂ N (.fst (Tm.eta B s)) (.snd (Tm.eta B s)))
      (Tm.at₂ N (.fst s) (.snd s)) := by
  have he : Δ.Has (Tm.eta B s) (.sig A B) := .pair hA hB (.fst hA hB hs) (.snd hA hB hs)
  have := Square.of_components hh hX hN he (.onPair Δ.ok hA hB he) (fun _ => rfl)
    (.pairEta hA hB hs)
  change Square _ _ _ ((Tm.onPair _).subst _) ((Tm.onPair _).subst _)
    (Tm.map _ (Tm.onPair _) _ _ _) ((Tm.onPair _).subst _) ((Tm.onPair _).subst _)
    (Tm.map _ (Tm.onPair _) _ _ _) ((Tm.onPair _).subst _) ((Tm.onPair _).subst _) at this
  simpa only [Tm.onPair_inst₂, Tm.obsEta] using this

end Triangle

/-- **The triangle for every term.**  In a calculus with the triangle rule, a term that depends
on the two components of `s` computes in the same way by the eta step and by the beta steps. -/
theorem Connected.triangle {Γ : Ctx S} (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A))
    (hB : Derivable R (ty (A :: Γ) B)) (hh : Derivable R (tm (B :: A :: Γ) h X.wk.wk))
    (hX : Derivable R (ty Γ X)) (hS : S.Triangle) (hs : Derivable R (tm Γ s (.sig A B))) :
    Connected R Γ (.id X (Tm.at₂ h (.fst (Tm.eta B s)) (.snd (Tm.eta B s)))
      (Tm.at₂ h (.fst s) (.snd s))) (Tm.obsEta A X B h s) (Tm.obsBeta X B h s) := by
  let Δ : World S R := ⟨Γ, hΓ⟩
  have hh : (Δ.more₂ hA hB).Has h X.wk.wk := hh
  have pr := World.Has.pairVars (Δ := Δ) (hA := hA) (hB := hB)
  obtain ⟨N, hN⟩ := hh.exists_beta hX
  have T := Connected.triangle_of_observes hΓ hA hB pr (.sig hA hB) hS
    (.inr ⟨Eq.refl _, Eq.refl _⟩) hs
  have h₁ := Derivable.fst hA hB hs
  have h₂ := Derivable.snd hA hB hs
  have he := Derivable.pair hA hB h₁ h₂
  have h₃ := Derivable.fst hA hB he
  have h₄ := Derivable.snd hA hB he
  have e := Square.obsEta hh hX hN hs
  have e' : Square Δ X _ _ _ _ _ _ (Tm.obsBeta X B h s) _ _ := .map₂ hh hX hN h₃ h₄
    (.fstBeta hA hB h₁ h₂) (.sndBeta hA hB h₁ h₂)
  have n := fun {a z} => World.Has.beta_at hN (a := a) (z := z)
  refine Square.unique (.obsEta hΓ hA hB hh hX hs) (.obsBeta hΓ hA hB hh hX hs) (n h₃ h₄) e ?_
  exact (Connected.trans₂ (.ap_congr hX hh.onWhole T) (.self (n h₁ h₂))).then e'

end ComputationalPaths.DependentPath
