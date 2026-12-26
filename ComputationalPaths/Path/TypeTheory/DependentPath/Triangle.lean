/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Transport

/-!
# The triangle rule for pairs

Let `s : Σ A B`, and let `h` be a term with two more variables `x : A` and
`y : B[x]`, whose type `X` does not depend on them.  At the two components of the
pair `(fst s, snd s)` the term `h` computes to `h[fst s, snd s]` in two ways:

* `Tm.obsEta`: apply `h[fst u, snd u]` to the step `pairEta A B s`;
* `Tm.obsBeta`: use the steps `fstBeta` and `sndBeta`.  The second one lies over the
  first, so a transport and its computation at `refl` occur between them.

The rule `Derivable.triangle` connects the two for `h = (x, y)`.  A calculus has this rule if
its families have `Triangle`.  This file shows that both sides are well typed for every `s` and
`h`, and it collects the laws of `Tm.map`.  `TriangleAll.lean` proves that the two sides are
connected for every `h`.

One rule covers both components.  For `h = x` it says that the first projection of
`pairEta A B s` is `fstBeta B (fst s) (snd s)`.  For `h = y`, if the type of the second
component does not depend on the first, it says the same for the second projection.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-- The same families, for the calculus with the triangle rule. -/
def Families.withTriangle (S : Families.{u} G) : Families.{u} G := { S with Triangle := True }

/-- Without functions and universe this is the calculus where all closed loops are base
paths. -/
theorem Families.withTriangle_pairsOnly (S : Families.{u} G) (h : S.Basic) :
    S.withTriangle.PairsOnly := ⟨⟨h.1, h.2, h.3, h.4, h.5⟩, trivial⟩

theorem Families.withTriangle_triangle (S : Families.{u} G) : S.withTriangle.Triangle := trivial

/-! ## Substitutions with more terms -/

theorem wk_subst_cons {k : Kind} (t : Exp S k) (a : Tm S) (σ : Nat → Tm S) :
    t.wk.subst (cons a σ) = t.subst σ := by
  rw [Exp.wk, Exp.subst_ren]; rfl

theorem cons_subst (a : Tm S) (σ τ : Nat → Tm S) :
    (fun i => (cons a σ i).subst τ) = cons (a.subst τ) fun i => (σ i).subst τ := by
  funext i; cases i <;> rfl

theorem subst_shift₂ {k : Kind} (t : Exp S k) : t.subst (fun i => .var (i + 2)) = t.wk.wk := by
  rw [Exp.wk, Exp.wk, Exp.ren_ren, Exp.ren_eq_subst]

/-- Substitution in two steps. -/
theorem lift_subst_inst {k : Kind} (t : Exp S k) (a : Tm S) (σ : Nat → Tm S) :
    (t.subst (lift σ)).subst (inst a) = t.subst (cons a σ) := by
  rw [Exp.subst_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | i)
  · rfl
  · exact Exp.wk_inst _ _

theorem SubOk.cons {Γ Δ : Ctx S} {σ : Nat → Tm S} (h : SubOk R Γ Δ σ) {A : Ty S} {a : Tm S}
    (ha : Derivable R (tm Δ a (A.subst σ))) : SubOk R (A :: Γ) Δ (cons a σ) := by
  intro i B l
  cases l with
  | zero => rw [wk_subst_cons]; exact ha
  | succ l => rw [wk_subst_cons]; exact h _ _ l

theorem SubOk.id {Γ : Ctx S} (hΓ : Derivable R (ctx Γ)) : SubOk R Γ Γ .var := fun i A l => by
  rw [A.subst_var]; exact .var hΓ l

theorem SubOk.shift₂ {Γ : Ctx S} {A B : Ty S} (hΓ : Derivable R (ctx (B :: A :: Γ))) :
    SubOk R Γ (B :: A :: Γ) (fun i => .var (i + 2)) := fun i C l => by
  rw [subst_shift₂]; exact .var hΓ l.succ.succ

/-! ## Terms applied to paths -/

section Map

variable {Γ : Ctx S} {A X : Ty S} {a b p u : Tm S}

theorem Derivable.at_refl (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A))
    (ha : Derivable R (tm Γ a A)) (hu : Derivable R (tm (DependentPath.pathCtx Γ A a) u X.wk.wk)) :
    Derivable R (tm Γ (u.subst (inst₂ a (.refl a))) X) := by
  have := hu.subStable Γ (inst₂ a (.refl a)) hΓ (((SubOk.id hΓ).cons (A := A)
    (by rwa [A.subst_var])).cons (A := .id A.wk a.wk (.var 0))
    (by simpa [Exp.subst, wk_subst_cons, Exp.subst_var] using Derivable.refl hA ha))
  simpa using this

theorem Derivable.at_end (hΓ : Derivable R (ctx Γ)) (hb : Derivable R (tm Γ b A))
    (hp : Derivable R (tm Γ p (.id A a b)))
    (hu : Derivable R (tm (DependentPath.pathCtx Γ A a) u X.wk.wk)) :
    Derivable R (tm Γ (u.subst (inst₂ b p)) X) := by
  have := hu.subStable Γ (inst₂ b p) hΓ (((SubOk.id hΓ).cons (A := A)
    (by rwa [A.subst_var])).cons (A := .id A.wk a.wk (.var 0))
    (by simpa [Exp.subst, wk_subst_cons, Exp.subst_var] using hp))
  simpa using this

theorem Derivable.map (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A))
    (hX : Derivable R (ty Γ X)) (ha : Derivable R (tm Γ a A)) (hb : Derivable R (tm Γ b A))
    (hp : Derivable R (tm Γ p (.id A a b)))
    (hu : Derivable R (tm (DependentPath.pathCtx Γ A a) u X.wk.wk)) :
    Derivable R (tm Γ (Tm.map X u a b p)
      (.id X (u.subst (inst₂ a (.refl a))) (u.subst (inst₂ b p)))) := by
  have h₀ := Derivable.at_refl hΓ hA ha hu
  have := Derivable.J hA ha hb hp (.id (.wk₂_ty hΓ hA ha hX) (.wk₂_tm hΓ hA ha h₀) hu)
    (d := .refl (u.subst (inst₂ a (.refl a)))) (by simpa [Exp.subst] using .refl hX h₀)
  simpa [Exp.subst, Tm.map] using this

/-- At `refl a` the path is the identity path. -/
theorem Connected.map_refl (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A))
    (hX : Derivable R (ty Γ X)) (ha : Derivable R (tm Γ a A))
    (hu : Derivable R (tm (DependentPath.pathCtx Γ A a) u X.wk.wk)) :
    Connected R Γ (.id X (u.subst (inst₂ a (.refl a))) (u.subst (inst₂ a (.refl a))))
      (Tm.map X u a a (.refl a)) (.refl (u.subst (inst₂ a (.refl a)))) := by
  have h₀ := Derivable.at_refl hΓ hA ha hu
  have := Derivable.jBeta hA ha (.id (.wk₂_ty hΓ hA ha hX) (.wk₂_tm hΓ hA ha h₀) hu)
    (d := .refl (u.subst (inst₂ a (.refl a)))) (by simpa [Exp.subst] using .refl hX h₀)
  exact ⟨_, by simpa [Exp.subst, Tm.map] using this⟩

end Map

/-! ## Both sides of the rule are well typed -/

section Rule

variable {Γ : Ctx S} {A B X : Ty S} {h s a a' p z z' q : Tm S}

theorem Tm.onSnd_inst₂ (h a b p : Tm S) : (Tm.onSnd h a).subst (inst₂ b p) = Tm.at₂ h a b := by
  rw [Tm.onSnd, Exp.subst_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | _ | i)
  · rfl
  · exact Exp.wk_wk_inst₂ _ _ _
  · rfl

theorem Tm.onFst_inst₂ (B : Ty S) (h a z b p : Tm S) : (Tm.onFst B h a z).subst (inst₂ b p) =
    Tm.at₂ h b (Tm.transport B a b p z) := by
  rw [Tm.onFst, Exp.subst_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | _ | i)
  · simp only [cons_zero, Tm.transport_subst, Exp.wk_wk_inst₂, wkUnder_lift_inst₂, Exp.subst]; rfl
  · rfl
  · rfl

theorem Tm.onPair_inst₂ (h b p : Tm S) :
    (Tm.onPair h).subst (inst₂ b p) = Tm.at₂ h (.fst b) (.snd b) := by
  rw [Tm.onPair, Exp.subst_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | _ | i) <;> rfl

theorem subst_cons_shift₂ (B : Ty S) (a : Tm S) :
    B.subst (DependentPath.cons a fun i => .var (i + 2)) = B.wkUnder.wkUnder.subst (inst a) := by
  rw [Exp.wkUnder, Exp.wkUnder, Exp.ren_ren, Exp.subst_ren]
  exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)

/-- The substitution of `Tm.onSnd` is typed. -/
theorem SubOk.onSnd (hΓ : Derivable R (ctx Γ)) (hB : Derivable R (ty (A :: Γ) B))
    (ha : Derivable R (tm Γ a A)) (hz : Derivable R (tm Γ z (B.subst (inst a)))) :
    SubOk R (B :: A :: Γ) (DependentPath.pathCtx Γ (B.subst (inst a)) z)
      (DependentPath.cons (.var 1) (DependentPath.cons a.wk.wk fun i => .var (i + 2))) := by
  have hBa := Derivable.inst_ty hΓ hB ha
  have hc := Derivable.pathCtx hΓ hBa hz
  exact ((SubOk.shift₂ hc).cons (by rw [subst_shift₂]; exact .wk₂_tm hΓ hBa hz ha)).cons
    (by rw [subst_cons_shift₂, wkUnder_inst, wkUnder_inst]; exact .endVar hΓ hBa hz)

/-- The substitution of `Tm.onFst` is typed. -/
theorem SubOk.onFst (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A))
    (hB : Derivable R (ty (A :: Γ) B)) (ha : Derivable R (tm Γ a A))
    (hz : Derivable R (tm Γ z (B.subst (inst a)))) :
    SubOk R (B :: A :: Γ) (DependentPath.pathCtx Γ A a)
      (DependentPath.cons (Tm.transport B.wkUnder.wkUnder a.wk.wk (.var 1) (.var 0) z.wk.wk)
        (DependentPath.cons (.var 1) fun i => .var (i + 2))) := by
  have hc := Derivable.pathCtx hΓ hA ha
  refine ((SubOk.shift₂ hc).cons (a := .var 1)
    (by rw [subst_shift₂]; exact .endVar hΓ hA ha)).cons ?_
  rw [subst_cons_shift₂]
  exact .transport hc (.wk₂_ty hΓ hA ha hA) (.wkUnder₂ hΓ hA ha hB) (.wk₂_tm hΓ hA ha ha)
    (.endVar hΓ hA ha) (.pathVar hΓ hA ha)
    (by rw [wkUnder_inst, wkUnder_inst]; exact .wk₂_tm hΓ hA ha hz)

/-- The substitution of `Tm.onPair` is typed. -/
theorem SubOk.onPair (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A))
    (hB : Derivable R (ty (A :: Γ) B)) {t : Tm S} (ht : Derivable R (tm Γ t (.sig A B))) :
    SubOk R (B :: A :: Γ) (DependentPath.pathCtx Γ (.sig A B) t)
      (DependentPath.cons (.snd (.var 1))
        (DependentPath.cons (.fst (.var 1)) fun i => .var (i + 2))) := by
  have hS := Derivable.sig hA hB
  have hc := Derivable.pathCtx hΓ hS ht
  have hv := Derivable.endVar hΓ hS ht
  have hA' := Derivable.wk₂_ty hΓ hS ht hA
  have hB' := Derivable.wkUnder hc (hA.wk_ty (hΓ.cons hS)) (.wkUnder (hΓ.cons hS) hA hB)
  exact ((SubOk.shift₂ hc).cons (by rw [subst_shift₂]; exact .fst hA' hB' hv)).cons
    (by rw [subst_cons_shift₂]; exact .snd hA' hB' hv)

section

variable (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A)) (hB : Derivable R (ty (A :: Γ) B))
  (hh : Derivable R (tm (B :: A :: Γ) h X.wk.wk))
include hΓ hh

theorem Derivable.at₂ (ha : Derivable R (tm Γ a A)) (hz : Derivable R (tm Γ z (B.subst (inst a)))) :
    Derivable R (tm Γ (Tm.at₂ h a z) X) := by
  have := hh.subStable Γ (inst₂ a z) hΓ (((SubOk.id hΓ).cons (by rwa [A.subst_var])).cons hz)
  simpa using this

include hB

theorem Derivable.onSnd (ha : Derivable R (tm Γ a A))
    (hz : Derivable R (tm Γ z (B.subst (inst a)))) :
    Derivable R (tm (DependentPath.pathCtx Γ (B.subst (inst a)) z) (Tm.onSnd h a) X.wk.wk) := by
  have := hh.subStable _ _ (.pathCtx hΓ (.inst_ty hΓ hB ha) hz) (SubOk.onSnd hΓ hB ha hz)
  rwa [wk_subst_cons, wk_subst_cons, subst_shift₂] at this

include hA

theorem Derivable.onFst (ha : Derivable R (tm Γ a A))
    (hz : Derivable R (tm Γ z (B.subst (inst a)))) :
    Derivable R (tm (DependentPath.pathCtx Γ A a) (Tm.onFst B h a z) X.wk.wk) := by
  have := hh.subStable _ _ (.pathCtx hΓ hA ha) (SubOk.onFst hΓ hA hB ha hz)
  rwa [wk_subst_cons, wk_subst_cons, subst_shift₂] at this

theorem Derivable.onPair {t : Tm S} (ht : Derivable R (tm Γ t (.sig A B))) :
    Derivable R (tm (DependentPath.pathCtx Γ (.sig A B) t) (Tm.onPair h) X.wk.wk) := by
  have := hh.subStable _ _ (.pathCtx hΓ (.sig hA hB) ht) (SubOk.onPair hΓ hA hB ht)
  rwa [wk_subst_cons, wk_subst_cons, subst_shift₂] at this

variable (hX : Derivable R (ty Γ X))
include hX

theorem Derivable.obsEta (hs : Derivable R (tm Γ s (.sig A B))) :
    Derivable R (tm Γ (Tm.obsEta A X B h s) (.id X
      (Tm.at₂ h (.fst (Tm.eta B s)) (.snd (Tm.eta B s))) (Tm.at₂ h (.fst s) (.snd s)))) := by
  have he := Derivable.pair hA hB (.fst hA hB hs) (.snd hA hB hs)
  have := Derivable.map hΓ (.sig hA hB) hX he hs (.pairEta hA hB hs) (.onPair hΓ hA hB hh he)
  rwa [Tm.onPair_inst₂, Tm.onPair_inst₂] at this

theorem Derivable.map₂ (ha : Derivable R (tm Γ a A)) (ha' : Derivable R (tm Γ a' A))
    (hp : Derivable R (tm Γ p (.id A a a'))) (hz : Derivable R (tm Γ z (B.subst (inst a))))
    (hz' : Derivable R (tm Γ z' (B.subst (inst a'))))
    (hq : Derivable R (tm Γ q (.id (B.subst (inst a')) (Tm.transport B a a' p z) z'))) :
    Derivable R (tm Γ (Tm.map₂ X B h a a' p z z' q) (.id X (Tm.at₂ h a z) (Tm.at₂ h a' z'))) := by
  have hr := Derivable.refl hA ha
  have hz₀ := Derivable.transport hΓ hA hB ha ha hr hz
  have hz₁ := Derivable.transport hΓ hA hB ha ha' hp hz
  have h₀ := Derivable.at₂ hΓ hh ha hz
  have h₁ := Derivable.at₂ hΓ hh ha hz₀
  have h₂ := Derivable.at₂ hΓ hh ha' hz₁
  have h₃ := Derivable.at₂ hΓ hh ha' hz'
  have k : Derivable R (tm Γ (.jBeta B.wk a z)
      (.id (B.subst (inst a)) (Tm.transport B a a (.refl a) z) z)) := by
    have := Derivable.jBeta hA ha (hB.wk_ty (.pathCtx hΓ hA ha)) (d := z) (by rwa [Exp.wk_inst₂])
    rwa [Exp.wk_inst₂] at this
  have m₁ := Derivable.map hΓ (.inst_ty hΓ hB ha) hX hz₀ hz k (.onSnd hΓ hB hh ha hz₀)
  have m₂ := Derivable.map hΓ hA hX ha ha' hp (.onFst hΓ hA hB hh ha hz)
  have m₃ := Derivable.map hΓ (.inst_ty hΓ hB ha') hX hz₁ hz' hq (.onSnd hΓ hB hh ha' hz₁)
  rw [Tm.onSnd_inst₂, Tm.onSnd_inst₂] at m₁ m₃
  rw [Tm.onFst_inst₂, Tm.onFst_inst₂] at m₂
  exact .trans hΓ hX h₀ h₁ h₃ (.symm hΓ hX h₁ h₀ m₁) (.trans hΓ hX h₁ h₂ h₃ m₂ m₃)

theorem Derivable.obsBeta (hs : Derivable R (tm Γ s (.sig A B))) :
    Derivable R (tm Γ (Tm.obsBeta X B h s) (.id X
      (Tm.at₂ h (.fst (Tm.eta B s)) (.snd (Tm.eta B s))) (Tm.at₂ h (.fst s) (.snd s)))) := by
  have h₁ := Derivable.fst hA hB hs
  have h₂ := Derivable.snd hA hB hs
  have he := Derivable.pair hA hB h₁ h₂
  exact .map₂ hΓ hA hB hh hX (.fst hA hB he) h₁ (.fstBeta hA hB h₁ h₂) (.snd hA hB he) h₂
    (.sndBeta hA hB h₁ h₂)

/-- **The triangle rule**, with only the premises that matter.  `Connected.triangle` is the same
without the premise `o`. -/
theorem Connected.triangle_of_observes (hS : S.Triangle) (o : S.Observes A B X h)
    (hs : Derivable R (tm Γ s (.sig A B))) :
    Connected R Γ (.id X (Tm.at₂ h (.fst (Tm.eta B s)) (.snd (Tm.eta B s)))
      (Tm.at₂ h (.fst s) (.snd s))) (Tm.obsEta A X B h s) (Tm.obsBeta X B h s) :=
  ⟨_, .triangle hS o hA hB hs hX hh (.obsEta hΓ hA hB hh hX hs) (.obsBeta hΓ hA hB hh hX hs)⟩

end

end Rule

end ComputationalPaths.DependentPath
