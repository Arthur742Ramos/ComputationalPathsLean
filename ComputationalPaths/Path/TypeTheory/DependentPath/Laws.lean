/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Typing

/-!
# The groupoid laws from path induction

The calculus has no rule for inverses, composites, or the groupoid laws.  Here
they are derived from path induction.

* `Connected R Γ A a b`: there is a path from `a` to `b`, that is, a term of
  `id A a b`.
* `Connected.ind`: path induction for equations between terms.
* `Connected.map`: every open term respects paths.
* `Connected.assoc` and its neighbours: the groupoid laws for path terms, up to
  a path between paths.
* `connected_of_baseEqR`: base paths that are equal in the presented groupoid are
  connected in the calculus.

The converse of the last result is `connected_quote_iff` in `Conservative.lean`.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-! ## Substitution in the defined path operations -/

namespace Tm

@[simp] theorem symm_subst (A : Ty S) (a b p : Tm S) (σ : Nat → Tm S) :
    (symm A a b p).subst σ = symm (A.subst σ) (a.subst σ) (b.subst σ) (p.subst σ) := by
  simp only [symm, Exp.subst, wk_subst_lift, lift_succ, lift_zero]; rfl

@[simp] theorem trans_subst (A : Ty S) (a b c p q : Tm S) (σ : Nat → Tm S) :
    (trans A a b c p q).subst σ =
      trans (A.subst σ) (a.subst σ) (b.subst σ) (c.subst σ) (p.subst σ) (q.subst σ) := by
  simp only [trans, Exp.subst, wk_subst_lift, lift_succ, lift_zero]; rfl

end Tm

/-! ## Typing of the defined path operations -/

namespace Derivable

variable {Γ : Ctx S} {A B : Ty S} {a b c p q x : Tm S}

/-- A type, weakened to the context of a motive. -/
theorem wk₂_ty (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A)) (ha : Derivable R (tm Γ a A))
    (hB : Derivable R (ty Γ B)) : Derivable R (ty (DependentPath.pathCtx Γ A a) B.wk.wk) :=
  (hB.wk_ty (hΓ.cons hA)).wk_ty (.pathCtx hΓ hA ha)

/-- A term, weakened to the context of a motive. -/
theorem wk₂_tm (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A)) (ha : Derivable R (tm Γ a A))
    (hb : Derivable R (tm Γ b B)) :
    Derivable R (tm (DependentPath.pathCtx Γ A a) b.wk.wk B.wk.wk) :=
  (hb.wk_tm (hΓ.cons hA)).wk_tm (.pathCtx hΓ hA ha)

/-- The end in the context of a motive. -/
theorem endVar (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A))
    (ha : Derivable R (tm Γ a A)) :
    Derivable R (tm (DependentPath.pathCtx Γ A a) (.var 1) A.wk.wk) :=
  .var (.pathCtx hΓ hA ha) (.succ .zero)

/-- The path in the context of a motive. -/
theorem pathVar (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A))
    (ha : Derivable R (tm Γ a A)) :
    Derivable R (tm (DependentPath.pathCtx Γ A a) (.var 0) (.id A.wk.wk a.wk.wk (.var 1))) :=
  .var (.pathCtx hΓ hA ha) .zero

theorem transport (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A))
    (hB : Derivable R (ty (A :: Γ) B)) (ha : Derivable R (tm Γ a A)) (hb : Derivable R (tm Γ b A))
    (hp : Derivable R (tm Γ p (.id A a b))) (hx : Derivable R (tm Γ x (B.subst (inst a)))) :
    Derivable R (tm Γ (Tm.transport B a b p x) (B.subst (inst b))) := by
  have := Derivable.J hA ha hb hp (hB.wk_ty (.pathCtx hΓ hA ha)) (d := x)
    (by rwa [Exp.wk_inst₂])
  rwa [Exp.wk_inst₂] at this

theorem symm (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A)) (ha : Derivable R (tm Γ a A))
    (hb : Derivable R (tm Γ b A)) (hp : Derivable R (tm Γ p (.id A a b))) :
    Derivable R (tm Γ (Tm.symm A a b p) (.id A b a)) := by
  have := Derivable.J hA ha hb hp
    (.id (wk₂_ty hΓ hA ha hA) (endVar hΓ hA ha) (wk₂_tm hΓ hA ha ha)) (d := .refl a)
    (by simpa [Exp.subst] using .refl hA ha)
  simpa [Exp.subst, Tm.symm] using this

theorem trans (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A)) (ha : Derivable R (tm Γ a A))
    (hb : Derivable R (tm Γ b A)) (hc : Derivable R (tm Γ c A))
    (hp : Derivable R (tm Γ p (.id A a b))) (hq : Derivable R (tm Γ q (.id A b c))) :
    Derivable R (tm Γ (Tm.trans A a b c p q) (.id A a c)) := by
  have := Derivable.J hA hb hc hq
    (.id (wk₂_ty hΓ hA hb hA) (wk₂_tm hΓ hA hb ha) (endVar hΓ hA hb)) (d := p)
    (by simpa [Exp.subst] using hp)
  simpa [Exp.subst, Tm.trans] using this

/-- The term of a base path is a path between its ends. -/
theorem quote (hΓ : Derivable R (ctx Γ)) {v w : G.Vertex} (p : BasePath G v w) :
    Derivable R (tm Γ (quote S p) (.id .base (.vertex v) (.vertex w))) := by
  induction p with
  | edge e => exact .edge e hΓ
  | refl v => exact .refl (.base hΓ) (.vertex v hΓ)
  | symm p ih => exact .symm hΓ (.base hΓ) (.vertex _ hΓ) (.vertex _ hΓ) ih
  | trans p q ih ih' =>
      exact .trans hΓ (.base hΓ) (.vertex _ hΓ) (.vertex _ hΓ) (.vertex _ hΓ) ih ih'

end Derivable

/-! ## Connected terms -/

/-- There is a path from `a` to `b` in `A`. -/
def Connected (R : Relations G) (Γ : Ctx S) (A : Ty S) (a b : Tm S) : Prop :=
  ∃ t, Derivable R (tm Γ t (.id A a b))

namespace Connected

variable {Γ : Ctx S} {A B : Ty S} {a b c d p p' q q' r : Tm S}

theorem rfl (hA : Derivable R (ty Γ A)) (ha : Derivable R (tm Γ a A)) : Connected R Γ A a a :=
  ⟨_, .refl hA ha⟩

theorem sym (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A)) (ha : Derivable R (tm Γ a A))
    (hb : Derivable R (tm Γ b A)) : Connected R Γ A a b → Connected R Γ A b a :=
  fun ⟨_, h⟩ => ⟨_, .symm hΓ hA ha hb h⟩

theorem tr (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A)) (ha : Derivable R (tm Γ a A))
    (hb : Derivable R (tm Γ b A)) (hc : Derivable R (tm Γ c A)) :
    Connected R Γ A a b → Connected R Γ A b c → Connected R Γ A a c :=
  fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, .trans hΓ hA ha hb hc h h'⟩

/-- **Path induction for equations.**  To connect two terms that depend on an end
`y` and a path to it, it is enough to connect them at `refl a`. -/
theorem ind (hA : Derivable R (ty Γ A)) (ha : Derivable R (tm Γ a A))
    (hb : Derivable R (tm Γ b A)) (hp : Derivable R (tm Γ p (.id A a b)))
    (hB : Derivable R (ty (pathCtx Γ A a) B)) {s t : Tm S}
    (hs : Derivable R (tm (pathCtx Γ A a) s B)) (ht : Derivable R (tm (pathCtx Γ A a) t B))
    (h : Connected R Γ (B.subst (inst₂ a (.refl a))) (s.subst (inst₂ a (.refl a)))
      (t.subst (inst₂ a (.refl a)))) :
    Connected R Γ (B.subst (inst₂ b p)) (s.subst (inst₂ b p)) (t.subst (inst₂ b p)) :=
  let ⟨_, hd⟩ := h
  ⟨_, .J hA ha hb hp (.id hB hs ht) hd⟩

/-- **Every open term respects paths.** -/
theorem map (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A)) (hB : Derivable R (ty Γ B))
    (ha : Derivable R (tm Γ a A)) (hb : Derivable R (tm Γ b A)) {f : Tm S}
    (hf : Derivable R (tm (A :: Γ) f B.wk)) :
    Connected R Γ A a b → Connected R Γ B (f.subst (inst a)) (f.subst (inst b)) := by
  rintro ⟨p, hp⟩
  have hfa : Derivable R (tm Γ (f.subst (inst a)) B) := by
    have := hf.subStable Γ (inst a) hΓ (by
      intro i C l
      cases l with
      | zero => simpa using ha
      | succ l => simpa using .var hΓ l)
    simpa using this
  have := ind hA ha hb hp (Derivable.wk₂_ty hΓ hA ha hB) (Derivable.wk₂_tm hΓ hA ha hfa)
    (hf.wk_tm (.pathCtx hΓ hA ha)) (by
      simp only [Exp.wk_inst₂, Exp.wk_inst]
      exact rfl hB hfa)
  simpa only [Exp.wk_inst₂, Exp.wk_inst] using this

/-! ### The computation rules of the defined operations -/

theorem symm_refl (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A))
    (ha : Derivable R (tm Γ a A)) :
    Connected R Γ (.id A a a) (Tm.symm A a a (.refl a)) (.refl a) := by
  have := Derivable.jBeta hA ha
    (.id (.wk₂_ty hΓ hA ha hA) (.endVar hΓ hA ha) (.wk₂_tm hΓ hA ha ha)) (d := .refl a)
    (by simpa [Exp.subst] using .refl hA ha)
  exact ⟨_, by simpa [Exp.subst, Tm.symm] using this⟩

theorem trans_refl (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A))
    (ha : Derivable R (tm Γ a A)) (hb : Derivable R (tm Γ b A))
    (hp : Derivable R (tm Γ p (.id A a b))) :
    Connected R Γ (.id A a b) (Tm.trans A a b b p (.refl b)) p := by
  have := Derivable.jBeta hA hb
    (.id (.wk₂_ty hΓ hA hb hA) (.wk₂_tm hΓ hA hb ha) (.endVar hΓ hA hb)) (d := p)
    (by simpa [Exp.subst] using hp)
  exact ⟨_, by simpa [Exp.subst, Tm.trans] using this⟩

/-! ### Congruence -/

theorem symm_congr (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A))
    (ha : Derivable R (tm Γ a A)) (hb : Derivable R (tm Γ b A))
    (hp : Derivable R (tm Γ p (.id A a b))) (hp' : Derivable R (tm Γ p' (.id A a b)))
    (h : Connected R Γ (.id A a b) p p') :
    Connected R Γ (.id A b a) (Tm.symm A a b p) (Tm.symm A a b p') := by
  have hI := Derivable.id hA ha hb
  have hc := hΓ.cons hI
  have := map hΓ hI (.id hA hb ha) hp hp'
    (.symm hc (hA.wk_ty hc) (ha.wk_tm hc) (hb.wk_tm hc) (.var hc .zero)) h
  simpa [Exp.subst] using this

theorem trans_congr (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A))
    (ha : Derivable R (tm Γ a A)) (hb : Derivable R (tm Γ b A)) (hc : Derivable R (tm Γ c A))
    (hp : Derivable R (tm Γ p (.id A a b))) (hp' : Derivable R (tm Γ p' (.id A a b)))
    (hq : Derivable R (tm Γ q (.id A b c))) (hq' : Derivable R (tm Γ q' (.id A b c)))
    (h : Connected R Γ (.id A a b) p p') (h' : Connected R Γ (.id A b c) q q') :
    Connected R Γ (.id A a c) (Tm.trans A a b c p q) (Tm.trans A a b c p' q') := by
  have hab := Derivable.id hA ha hb
  have hbc := Derivable.id hA hb hc
  have hac := Derivable.id hA ha hc
  have h₁ := hΓ.cons hab
  have h₂ := hΓ.cons hbc
  have e₁ := map hΓ hab hac hp hp'
    (.trans h₁ (hA.wk_ty h₁) (ha.wk_tm h₁) (hb.wk_tm h₁) (hc.wk_tm h₁) (.var h₁ .zero)
      (hq.wk_tm h₁)) h
  have e₂ := map hΓ hbc hac hq hq'
    (.trans h₂ (hA.wk_ty h₂) (ha.wk_tm h₂) (hb.wk_tm h₂) (hc.wk_tm h₂) (hp'.wk_tm h₂)
      (.var h₂ .zero)) h'
  simp only [Tm.trans_subst, Exp.wk_inst, Exp.subst, cons_zero] at e₁ e₂
  exact e₁.tr hΓ hac (.trans hΓ hA ha hb hc hp hq) (.trans hΓ hA ha hb hc hp' hq)
    (.trans hΓ hA ha hb hc hp' hq') e₂

/-! ### The groupoid laws -/

theorem refl_trans (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A))
    (ha : Derivable R (tm Γ a A)) (hb : Derivable R (tm Γ b A))
    (hp : Derivable R (tm Γ p (.id A a b))) :
    Connected R Γ (.id A a b) (Tm.trans A a a b (.refl a) p) p := by
  have hc := Derivable.pathCtx hΓ hA ha
  have hA' := Derivable.wk₂_ty hΓ hA ha hA
  have ha' := Derivable.wk₂_tm hΓ hA ha ha
  have := ind hA ha hb hp (.id hA' ha' (.endVar hΓ hA ha))
    (.trans hc hA' ha' ha' (.endVar hΓ hA ha) (.refl hA' ha') (.pathVar hΓ hA ha))
    (.pathVar hΓ hA ha) (by simpa [Exp.subst] using trans_refl hΓ hA ha ha (.refl hA ha))
  simpa [Exp.subst] using this

theorem trans_symm (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A))
    (ha : Derivable R (tm Γ a A)) (hb : Derivable R (tm Γ b A))
    (hp : Derivable R (tm Γ p (.id A a b))) :
    Connected R Γ (.id A a a) (Tm.trans A a b a p (Tm.symm A a b p)) (.refl a) := by
  have hc := Derivable.pathCtx hΓ hA ha
  have hA' := Derivable.wk₂_ty hΓ hA ha hA
  have ha' := Derivable.wk₂_tm hΓ hA ha ha
  have hy := Derivable.endVar hΓ hA ha
  have hq := Derivable.pathVar hΓ hA ha
  have hr := Derivable.refl hA ha
  have hs := Derivable.symm hΓ hA ha ha hr
  have base := (trans_congr hΓ hA ha ha ha hr hr hs hr (rfl (.id hA ha ha) hr)
    (symm_refl hΓ hA ha)).tr hΓ (.id hA ha ha) (.trans hΓ hA ha ha ha hr hs)
    (.trans hΓ hA ha ha ha hr hr) hr (trans_refl hΓ hA ha ha hr)
  have := ind hA ha hb hp (.id hA' ha' ha')
    (.trans hc hA' ha' hy ha' hq (.symm hc hA' ha' hy hq)) (.refl hA' ha')
    (by simpa [Exp.subst] using base)
  simpa [Exp.subst] using this

theorem symm_trans (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A))
    (ha : Derivable R (tm Γ a A)) (hb : Derivable R (tm Γ b A))
    (hp : Derivable R (tm Γ p (.id A a b))) :
    Connected R Γ (.id A b b) (Tm.trans A b a b (Tm.symm A a b p) p) (.refl b) := by
  have hc := Derivable.pathCtx hΓ hA ha
  have hA' := Derivable.wk₂_ty hΓ hA ha hA
  have ha' := Derivable.wk₂_tm hΓ hA ha ha
  have hy := Derivable.endVar hΓ hA ha
  have hq := Derivable.pathVar hΓ hA ha
  have hr := Derivable.refl hA ha
  have hs := Derivable.symm hΓ hA ha ha hr
  have base := (trans_refl hΓ hA ha ha hs).tr hΓ (.id hA ha ha) (.trans hΓ hA ha ha ha hs hr) hs hr
    (symm_refl hΓ hA ha)
  have := ind hA ha hb hp (.id hA' hy hy)
    (.trans hc hA' hy ha' hy (.symm hc hA' ha' hy hq) hq) (.refl hA' hy)
    (by simpa [Exp.subst] using base)
  simpa [Exp.subst] using this

theorem assoc (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A))
    (ha : Derivable R (tm Γ a A)) (hb : Derivable R (tm Γ b A)) (hc : Derivable R (tm Γ c A))
    (hd : Derivable R (tm Γ d A)) (hp : Derivable R (tm Γ p (.id A a b)))
    (hq : Derivable R (tm Γ q (.id A b c))) (hr : Derivable R (tm Γ r (.id A c d))) :
    Connected R Γ (.id A a d) (Tm.trans A a c d (Tm.trans A a b c p q) r)
      (Tm.trans A a b d p (Tm.trans A b c d q r)) := by
  have hx := Derivable.pathCtx hΓ hA hc
  have hA' := Derivable.wk₂_ty hΓ hA hc hA
  have ha' := Derivable.wk₂_tm hΓ hA hc ha
  have hb' := Derivable.wk₂_tm hΓ hA hc hb
  have hc' := Derivable.wk₂_tm hΓ hA hc hc
  have hp' := Derivable.wk₂_tm hΓ hA hc hp
  have hq' := Derivable.wk₂_tm hΓ hA hc hq
  have hy := Derivable.endVar hΓ hA hc
  have hv := Derivable.pathVar hΓ hA hc
  have h1 := Derivable.refl hA hc
  have hpq := Derivable.trans hΓ hA ha hb hc hp hq
  have hq1 := Derivable.trans hΓ hA hb hc hc hq h1
  have hac := Derivable.id hA ha hc
  have hR := Derivable.trans hΓ hA ha hb hc hp hq1
  have base := (trans_refl hΓ hA ha hc hpq).tr hΓ hac (.trans hΓ hA ha hc hc hpq h1) hpq hR
    ((trans_congr hΓ hA ha hb hc hp hp hq1 hq (rfl (.id hA ha hb) hp)
      (trans_refl hΓ hA hb hc hq)).sym hΓ hac hR hpq)
  have := ind hA hc hd hr (.id hA' ha' hy)
    (.trans hx hA' ha' hc' hy (.trans hx hA' ha' hb' hc' hp' hq') hv)
    (.trans hx hA' ha' hb' hy hp' (.trans hx hA' hb' hc' hy hq' hv))
    (by simpa [Exp.subst] using base)
  simpa [Exp.subst] using this

end Connected

/-! ## Equal base paths are connected -/

section Base

variable {Γ : Ctx S} {v w : G.Vertex}

private theorem connected_of_baseEq (hΓ : Derivable R (ctx Γ)) {p q : BasePath G v w}
    (h : BaseEq p q) :
    Connected R Γ (.id .base (.vertex v) (.vertex w)) (quote S p) (quote S q) := by
  have hB := Derivable.base hΓ
  have hv := fun v => Derivable.vertex (R := R) v hΓ
  have hq := fun {v w} (p : BasePath G v w) => Derivable.quote (R := R) hΓ p
  induction h with
  | rfl p => exact .rfl (.id hB (hv _) (hv _)) (hq p)
  | sym _ ih => exact ih.sym hΓ (.id hB (hv _) (hv _)) (hq _) (hq _)
  | tr _ _ ih ih' => exact ih.tr hΓ (.id hB (hv _) (hv _)) (hq _) (hq _) (hq _) ih'
  | symm_congr _ ih => exact .symm_congr hΓ hB (hv _) (hv _) (hq _) (hq _) ih
  | trans_congr _ _ ih ih' =>
      exact .trans_congr hΓ hB (hv _) (hv _) (hv _) (hq _) (hq _) (hq _) (hq _) ih ih'
  | assoc p q r => exact .assoc hΓ hB (hv _) (hv _) (hv _) (hv _) (hq p) (hq q) (hq r)
  | refl_trans p => exact .refl_trans hΓ hB (hv _) (hv _) (hq p)
  | trans_refl p => exact .trans_refl hΓ hB (hv _) (hv _) (hq p)
  | trans_symm p => exact .trans_symm hΓ hB (hv _) (hv _) (hq p)
  | symm_trans p => exact .symm_trans hΓ hB (hv _) (hv _) (hq p)

/-- Base paths that are equal in the presented groupoid are connected by a path
in the calculus.  All groupoid laws come from path induction. -/
theorem connected_of_baseEqR (hΓ : Derivable R (ctx Γ)) {p q : BasePath G v w}
    (h : BaseEqR R p q) :
    Connected R Γ (.id .base (.vertex v) (.vertex w)) (quote S p) (quote S q) := by
  have hB := Derivable.base hΓ
  have hv := fun v => Derivable.vertex (R := R) v hΓ
  have hq := fun {v w} (p : BasePath G v w) => Derivable.quote (R := R) hΓ p
  induction h with
  | law h => exact connected_of_baseEq hΓ h
  | rel h => exact ⟨_, .rel hΓ h⟩
  | sym _ ih => exact ih.sym hΓ (.id hB (hv _) (hv _)) (hq _) (hq _)
  | tr _ _ ih ih' => exact ih.tr hΓ (.id hB (hv _) (hv _)) (hq _) (hq _) (hq _) ih'
  | symm_congr _ ih => exact .symm_congr hΓ hB (hv _) (hv _) (hq _) (hq _) ih
  | trans_congr _ _ ih ih' =>
      exact .trans_congr hΓ hB (hv _) (hv _) (hv _) (hq _) (hq _) (hq _) (hq _) ih ih'

end Base

end ComputationalPaths.DependentPath
