/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.EtaCorrected
import ComputationalPaths.Path.TypeTheory.DependentPath.ContractibleFibres

/-!
# Extensionality corrected by its value at the trivial family

Without the value rule `Derivable.fnExtBeta` the path `fnExt h` between two functions need not have
the values `h`.  For a type theory whose computation rules are equations, Lumsdaine observed
that a weak extensionality can be corrected: the path from `f` to `f` that `fnExt` gives for the
trivial family, reversed, followed by `fnExt h`, is a path with the right values.  This file asks
what the correction does here, where each computation rule is a path.

* `Connected.extCorrected_refl`: the corrected path of the trivial family is trivial, in every
  calculus with functions.
* `Connected.extCorrected_values`: every path between functions is the corrected path of its own
  values.  So a path between functions is determined by its values (`Connected.of_values`), also
  without the value rule.
* `extCorrected_hasValues_iff`: the corrected path has the values `h` if and only if some path
  has them.
* `fnExt_refl_iff`: for the trivial family the value rule says that extensionality of `refl` is
  `refl`.
* `extBeta_iff`: the value rule for one type of functions holds if and only if extensionality of
  `refl` is `refl` and every family of paths between values is the family of the values of a path.

So the value rule implies that extensionality of `refl` is `refl`.  For the converse this file needs
the second condition of `extBeta_iff`.  The usual argument for that condition turns `h` into a path
between functions into pairs and takes first components.  Its ends are `f` and `g` only up to beta
steps under a `lam`, and here such steps give a path between values, not yet a path between
functions with the right values.  A longer argument repairs this: `ValueRuleEnough.lean` proves the
second condition in every calculus with functions, so the converse holds (`extBeta_iff_refl`).

The pairs behave better: see `EtaCorrected.lean`.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ : World S R} {A B : Ty S} {a f g h h' p q : Tm S}

/-! ## Families of paths between the values of two functions -/

/-- The type of the paths from `f x` to `g x`, for a new variable `x`. -/
abbrev Ty.valuePath (B : Ty S) (f g : Tm S) : Ty S :=
  .id B (.app f.wk (.var 0)) (.app g.wk (.var 0))

/-- The type of the families of paths from `f x` to `g x`. -/
abbrev Ty.pointwise (A B : Ty S) (f g : Tm S) : Ty S := .pi A (Ty.valuePath B f g)

/-- The value at the newest variable of a path from `f` to `g`. -/
abbrev Tm.valueVar (B : Ty S) (f g p : Tm S) : Tm S :=
  Tm.valueAt B.wkUnder f.wk g.wk p.wk (.var 0)

/-- The family of the values of a path from `f` to `g`. -/
def Tm.values (A B : Ty S) (f g p : Tm S) : Tm S :=
  .lam A (Ty.valuePath B f g) (Tm.valueVar B f g p)

/-- The family of the trivial paths at the values of `f`. -/
def Tm.reflFam (A B : Ty S) (f : Tm S) : Tm S :=
  .lam A (Ty.valuePath B f f) (.refl (.app f.wk (.var 0)))

/-- The path that extensionality gives, corrected by the path that it gives for the trivial
family. -/
def Tm.extCorrected (A B : Ty S) (f g h : Tm S) : Tm S :=
  Tm.trans (.pi A B) f f g (Tm.symm (.pi A B) f f (.fnExt A B f f (Tm.reflFam A B f)))
    (.fnExt A B f g h)

theorem Ty.valuePath_subst (B : Ty S) (f g : Tm S) (σ : Nat → Tm S) :
    (Ty.valuePath B f g).subst (lift σ) =
      Ty.valuePath (B.subst (lift σ)) (f.subst σ) (g.subst σ) := by
  simp only [Exp.subst, wk_subst_lift]; rfl

theorem Ty.valuePath_wkUnder (B : Ty S) (f g : Tm S) :
    (Ty.valuePath B f g).wkUnder = Ty.valuePath B.wkUnder f.wk g.wk := by
  simp only [Exp.wkUnder, Exp.wk, Exp.ren, Ty.valuePath, Exp.ren_ren, liftRen_succ, liftRen_zero]

theorem Tm.valueVar_subst (B : Ty S) (f g p : Tm S) (σ : Nat → Tm S) :
    (Tm.valueVar B f g p).subst (lift σ) =
      Tm.valueVar (B.subst (lift σ)) (f.subst σ) (g.subst σ) (p.subst σ) := by
  simp only [Tm.valueAt_subst, wk_subst_lift]
  rw [show B.wkUnder.subst (lift (lift σ)) = (B.subst (lift σ)).wkUnder from Tm.wkUnder_subst B σ]
  rfl

theorem Tm.values_subst (A B : Ty S) (f g p : Tm S) (σ : Nat → Tm S) :
    (Tm.values A B f g p).subst σ =
      Tm.values (A.subst σ) (B.subst (lift σ)) (f.subst σ) (g.subst σ) (p.subst σ) := by
  rw [Tm.values, Exp.subst, Ty.valuePath_subst, Tm.valueVar_subst]; rfl

theorem Tm.reflFam_subst (A B : Ty S) (f : Tm S) (σ : Nat → Tm S) :
    (Tm.reflFam A B f).subst σ = Tm.reflFam (A.subst σ) (B.subst (lift σ)) (f.subst σ) := by
  rw [Tm.reflFam, Exp.subst, Ty.valuePath_subst]
  simp only [Exp.subst, wk_subst_lift]; rfl

theorem Tm.extCorrected_subst (A B : Ty S) (f g h : Tm S) (σ : Nat → Tm S) :
    (Tm.extCorrected A B f g h).subst σ = Tm.extCorrected (A.subst σ) (B.subst (lift σ))
      (f.subst σ) (g.subst σ) (h.subst σ) := by
  simp only [Tm.extCorrected, Tm.trans_subst, Tm.symm_subst, Tm.reflFam_subst, Exp.subst]

/-- `h` gives the values of the path `p` from `f` to `g`: at a new variable `x`, the value of `p` is
connected to `h x`. -/
def World.HasValues (Δ : World S R) (A B : Ty S) (f g p h : Tm S) : Prop :=
  Connected R (A :: Δ.ctx) (Ty.valuePath B f g) (Tm.valueVar B f g p) (.app h.wk (.var 0))

theorem World.Has.app_var₁ (hf : Δ.Has f (.pi A B)) :
    Derivable R (tm (A :: Δ.ctx) (.app f.wk (.var 0)) B) :=
  let ⟨hF, hA, hB⟩ := hf.regular.2.pi_inv
  .app_var hF Δ.ok hA hB hf

theorem Ty.valuePath_ok (hf : Δ.Has f (.pi A B)) (hg : Δ.Has g (.pi A B)) :
    Derivable R (ty (A :: Δ.ctx) (Ty.valuePath B f g)) :=
  .id hf.regular.2.pi_inv.2.2 (World.Has.app_var₁ hf) (World.Has.app_var₁ hg)

theorem Ty.pointwise_ok (hf : Δ.Has f (.pi A B)) (hg : Δ.Has g (.pi A B)) :
    Derivable R (ty Δ.ctx (Ty.pointwise A B f g)) :=
  let ⟨hF, hA, _⟩ := hf.regular.2.pi_inv
  .pi hF hA (Ty.valuePath_ok hf hg)

theorem World.Has.valueVar (hp : Δ.Has p (.id (.pi A B) f g)) :
    Derivable R (tm (A :: Δ.ctx) (Tm.valueVar B f g p) (Ty.valuePath B f g)) := by
  obtain ⟨hP, hf, hg⟩ := hp.regular.2.id_inv
  obtain ⟨hF, hA, hB⟩ := hP.pi_inv
  have hc := Δ.ok.cons hA
  have := Derivable.valueAt hF hc (hA.wk_ty hc) (.wkUnder hc hA hB) (hf.wk_tm hc) (hg.wk_tm hc)
    (.var hc .zero) (hp.wk_tm hc)
  rwa [wkUnder_inst_zero] at this

theorem World.Has.values (hp : Δ.Has p (.id (.pi A B) f g)) :
    Δ.Has (Tm.values A B f g p) (Ty.pointwise A B f g) := by
  obtain ⟨hP, hf, hg⟩ := hp.regular.2.id_inv
  obtain ⟨hF, hA, hB⟩ := hP.pi_inv
  exact .lam hF hA (Ty.valuePath_ok hf hg) hp.valueVar

theorem World.Has.reflFam (hf : Δ.Has f (.pi A B)) :
    Δ.Has (Tm.reflFam A B f) (Ty.pointwise A B f f) := by
  obtain ⟨hF, hA, hB⟩ := hf.regular.2.pi_inv
  exact .lam hF hA (Ty.valuePath_ok hf hf) (.refl hB hf.app_var₁)

theorem World.Has.fnExt₁ (hf : Δ.Has f (.pi A B)) (hg : Δ.Has g (.pi A B))
    (hh : Δ.Has h (Ty.pointwise A B f g)) :
    Δ.Has (.fnExt A B f g h) (.id (.pi A B) f g) :=
  let ⟨hF, hA, hB⟩ := hf.regular.2.pi_inv
  .fnExt hF hA hB hf hg hh

theorem World.Has.extCorrected (hf : Δ.Has f (.pi A B)) (hg : Δ.Has g (.pi A B))
    (hh : Δ.Has h (Ty.pointwise A B f g)) :
    Δ.Has (Tm.extCorrected A B f g h) (.id (.pi A B) f g) :=
  (hf.fnExt₁ hf hf.reflFam).symm₂.trans₂ (hf.fnExt₁ hg hh)

/-- Extensionality respects paths between families. -/
theorem Connected.fnExt_congr (hf : Δ.Has f (.pi A B)) (hg : Δ.Has g (.pi A B))
    (e : Connected R Δ.ctx (Ty.pointwise A B f g) h h') :
    Connected R Δ.ctx (.id (.pi A B) f g) (.fnExt A B f g h) (.fnExt A B f g h') := by
  obtain ⟨r, hr⟩ := e
  have hr : Δ.Has r _ := hr
  have hh : Δ.Has h _ := hr.regular.2.id_inv.2.1
  have hf' := hf.sub (Hom.back hh)
  have hg' := hg.sub (Hom.back hh)
  have hh' := hh.sub (Hom.back hh)
  have hv := Hom.end_ok hh
  rw [← Hom.subst_back _ hh] at hv
  rw [Exp.subst, Ty.valuePath_subst] at hh' hv
  have := along (T := (Exp.id (.pi A B) f g).subst (Hom.back hh).sub)
    (s := (Exp.fnExt A B f g h).subst (Hom.back hh).sub)
    (t := .fnExt (A.subst (Hom.back hh).sub) (B.subst (lift (Hom.back hh).sub))
      (f.subst (Hom.back hh).sub) (g.subst (Hom.back hh).sub) (.var 1)) hr hh
    (World.Has.fnExt₁ hf' hg' hh') (World.Has.fnExt₁ hf' hg' hv) (by
      simp only [back_inst₂]
      simp only [Exp.subst, back_inst₂, back_inst₂_lift, inst₂_one]
      exact .self (hf.fnExt₁ hg hh))
  simp only [back_inst₂] at this
  simpa only [Exp.subst, back_inst₂, back_inst₂_lift, inst₂_one] using this

theorem Connected.extCorrected_congr (hf : Δ.Has f (.pi A B)) (hg : Δ.Has g (.pi A B))
    (e : Connected R Δ.ctx (Ty.pointwise A B f g) h h') :
    Connected R Δ.ctx (.id (.pi A B) f g) (Tm.extCorrected A B f g h)
      (Tm.extCorrected A B f g h') :=
  .trans₂ (.self (hf.fnExt₁ hf hf.reflFam).symm₂) (.fnExt_congr hf hg e)

/-- **The corrected extensionality of the trivial family is trivial.** -/
theorem Connected.extCorrected_refl (hf : Δ.Has f (.pi A B)) :
    Connected R Δ.ctx (.id (.pi A B) f f) (Tm.extCorrected A B f f (Tm.reflFam A B f))
      (.refl f) := .symm_trans₂ (hf.fnExt₁ hf hf.reflFam)

/-- The values of the trivial path are trivial. -/
theorem Connected.valueVar_refl (hf : Δ.Has f (.pi A B)) :
    Connected R (A :: Δ.ctx) (Ty.valuePath B f f) (Tm.valueVar B f f (.refl f))
      (.refl (.app f.wk (.var 0))) := by
  obtain ⟨hF, hA, hB⟩ := hf.regular.2.pi_inv
  have hc := Δ.ok.cons hA
  have hP' := hf.regular.2.wk_ty hc
  have hf' := hf.wk_tm hc
  have hx : Derivable R (tm (A :: Δ.ctx) (.var 0) A.wk) := .var hc .zero
  have hB' := Derivable.wkUnder hc hA hB
  have hc₂ := Derivable.pathCtx hc hP' hf'
  have hu := Derivable.app hF (.wk₂_ty hc hP' hf' (hA.wk_ty hc))
    (.wkUnder hc₂ ((hA.wk_ty hc).wk_ty (hc.cons hP')) (.wkUnder (hc.cons hP') (hA.wk_ty hc) hB'))
    (.endVar hc hP' hf') (.wk₂_tm hc hP' hf' hx)
  rw [wkUnder_inst, wkUnder_inst] at hu
  have := Connected.map_refl hc hP' (.inst_ty hc hB' hx) hf' hu
  rw [wkUnder_inst_zero] at this
  simp only [Exp.subst, Exp.wk_wk_inst₂, inst₂_one] at this
  simp only [Tm.valueVar, Tm.valueAt, wkUnder_inst_zero]
  exact this

theorem Connected.values_refl (hf : Δ.Has f (.pi A B)) :
    Connected R Δ.ctx (Ty.pointwise A B f f) (Tm.values A B f f (.refl f)) (Tm.reflFam A B f) :=
  let ⟨hF, hA, hB⟩ := hf.regular.2.pi_inv
  .lam_congr hF Δ.ok hA (Ty.valuePath_ok hf hf)
    (World.Has.valueVar (.refl hf.regular.2 hf)) (.refl hB hf.app_var₁) (.valueVar_refl hf)

/-- **Every path between functions is the corrected extensionality of its values.** -/
theorem Connected.extCorrected_values (hp : Δ.Has p (.id (.pi A B) f g)) :
    Connected R Δ.ctx (.id (.pi A B) f g) (Tm.extCorrected A B f g (Tm.values A B f g p)) p := by
  have hf : Δ.Has f _ := hp.regular.2.id_inv.2.1
  have hf' := hf.sub (Hom.back hf)
  have hv := Hom.path_ok hf
  rw [← Hom.subst_back _ hf, ← Hom.subst_back _ hf] at hv
  have hg' := hv.regular.2.id_inv.2.2
  have := along (s := Tm.extCorrected (A.subst (Hom.back hf).sub) (B.subst (lift (Hom.back hf).sub))
      (f.subst (Hom.back hf).sub) (.var 1) (Tm.values (A.subst (Hom.back hf).sub)
        (B.subst (lift (Hom.back hf).sub)) (f.subst (Hom.back hf).sub) (.var 1) (.var 0)))
    (t := .var 0) hp hf (World.Has.extCorrected hf' hg' (World.Has.values hv)) hv (by
      simp only [Tm.extCorrected_subst, Tm.values_subst, Exp.subst, back_inst₂, back_inst₂_lift,
        inst₂_one, inst₂_zero]
      exact (Connected.extCorrected_congr hf hf (.values_refl hf)).then (.extCorrected_refl hf))
  simpa only [Tm.extCorrected_subst, Tm.values_subst, Exp.subst, back_inst₂, back_inst₂_lift,
        inst₂_one, inst₂_zero] using this

/-- The values of connected paths are connected. -/
theorem Connected.valueVar_congr (e : Connected R Δ.ctx (.id (.pi A B) f g) p q) :
    Connected R (A :: Δ.ctx) (Ty.valuePath B f g) (Tm.valueVar B f g p) (Tm.valueVar B f g q) := by
  obtain ⟨r, hr⟩ := e
  have hr : Δ.Has r _ := hr
  have hp : Δ.Has p _ := hr.regular.2.id_inv.2.1
  obtain ⟨hP, (hf : Δ.Has f _), (hg : Δ.Has g _)⟩ := hp.regular.2.id_inv
  have hA := hP.pi_inv.2.1
  have hv := Hom.end_ok hp
  rw [← Hom.subst_back _ hp] at hv
  have hp' := hp.sub (Hom.back hp)
  have v : ∀ {q}, (Δ.path hp).Has q ((Exp.id (.pi A B) f g).subst (Hom.back hp).sub) →
      (Δ.path hp).Has (Tm.values (A.subst (Hom.back hp).sub) (B.subst (lift (Hom.back hp).sub))
        (f.subst (Hom.back hp).sub) (g.subst (Hom.back hp).sub) q)
        ((Ty.pointwise A B f g).subst (Hom.back hp).sub) := fun h => by
    rw [Exp.subst, Ty.valuePath_subst]
    exact World.Has.values h
  have := along hr hp (v hp') (v hv) (by
    simp only [Tm.values_subst, back_inst₂, back_inst₂_lift, Exp.subst, inst₂_one]
    exact .self hp.values)
  simp only [Tm.values_subst, back_inst₂, back_inst₂_lift, Exp.subst, inst₂_one] at this
  -- the values at the variable
  have hF := hP.pi_inv.1
  have hI := Ty.valuePath_ok hf hg
  have e := (connected_pi_iff hF Δ.ok hA hI hp.values
    (World.Has.values hr.regular.2.id_inv.2.2)).1 this
  let Θ : World S R := ⟨A :: Δ.ctx, Δ.ok.cons hA⟩
  have b := fun {q} (h : Δ.Has q (.id (.pi A B) f g)) =>
    Connected.lam_app_var hF Δ.ok hA hI (World.Has.valueVar h)
  exact (Connected.flip (Δ := Θ) (b hp)).then (Connected.then (Δ := Θ) e
    (b hr.regular.2.id_inv.2.2))

/-- The family of the values of a path has these values. -/
theorem World.Has.hasValues (hp : Δ.Has p (.id (.pi A B) f g)) :
    Δ.HasValues A B f g p (Tm.values A B f g p) := by
  obtain ⟨hP, hf, hg⟩ := hp.regular.2.id_inv
  obtain ⟨hF, hA, _⟩ := hP.pi_inv
  let Θ : World S R := ⟨A :: Δ.ctx, Δ.ok.cons hA⟩
  exact Connected.flip (Δ := Θ) (.lam_app_var hF Δ.ok hA (Ty.valuePath_ok hf hg) hp.valueVar)

/-- A path with the values `h` is the corrected extensionality of `h`. -/
theorem World.HasValues.eq_extCorrected (hh : Δ.Has h (Ty.pointwise A B f g))
    (hp : Δ.Has p (.id (.pi A B) f g)) (e : Δ.HasValues A B f g p h) :
    Connected R Δ.ctx (.id (.pi A B) f g) (Tm.extCorrected A B f g h) p := by
  obtain ⟨hP, hf, hg⟩ := hp.regular.2.id_inv
  obtain ⟨hF, hA, _⟩ := hP.pi_inv
  let Θ : World S R := ⟨A :: Δ.ctx, Δ.ok.cons hA⟩
  have : Connected R Δ.ctx (Ty.pointwise A B f g) h (Tm.values A B f g p) :=
    (connected_pi_iff hF Δ.ok hA (Ty.valuePath_ok hf hg) hh hp.values).2
      ((Connected.flip (Δ := Θ) e).then hp.hasValues)
  exact (Connected.extCorrected_congr hf hg this).then (.extCorrected_values hp)

/-- **A path between functions is determined by its values**, in every calculus with functions. -/
theorem Connected.of_values (hp : Δ.Has p (.id (.pi A B) f g)) (hq : Δ.Has q (.id (.pi A B) f g))
    (e : Connected R (A :: Δ.ctx) (Ty.valuePath B f g) (Tm.valueVar B f g p)
      (Tm.valueVar B f g q)) : Connected R Δ.ctx (.id (.pi A B) f g) p q := by
  have hA := hp.regular.2.id_inv.1.pi_inv.2.1
  let Θ : World S R := ⟨A :: Δ.ctx, Δ.ok.cons hA⟩
  exact (World.HasValues.eq_extCorrected hq.values hp
    (Connected.then (Δ := Θ) e hq.hasValues)).flip.then (.extCorrected_values hq)

theorem World.HasValues.congr (e : Connected R Δ.ctx (.id (.pi A B) f g) p q)
    (h' : Δ.HasValues A B f g p h) : Δ.HasValues A B f g q h := by
  have hA := e.has.1.regular.2.id_inv.1.pi_inv.2.1
  let Θ : World S R := ⟨A :: Δ.ctx, Δ.ok.cons hA⟩
  exact (Connected.flip (Δ := Θ) (Connected.valueVar_congr e)).then h'

/-- **When the corrected extensionality satisfies the value rule**: exactly when some path between
the two functions has the values `h`. -/
theorem extCorrected_hasValues_iff (hf : Δ.Has f (.pi A B)) (hg : Δ.Has g (.pi A B))
    (hh : Δ.Has h (Ty.pointwise A B f g)) :
    Δ.HasValues A B f g (Tm.extCorrected A B f g h) h ↔
      ∃ p, Δ.Has p (.id (.pi A B) f g) ∧ Δ.HasValues A B f g p h :=
  ⟨fun e => ⟨_, hf.extCorrected hg hh, e⟩, fun ⟨_, hp, e⟩ =>
    World.HasValues.congr (e.eq_extCorrected hh hp).flip e⟩

/-- **The value rule at the trivial family** says that extensionality of `refl` is `refl`. -/
theorem fnExt_refl_iff (hf : Δ.Has f (.pi A B)) :
    Δ.HasValues A B f f (.fnExt A B f f (Tm.reflFam A B f)) (Tm.reflFam A B f) ↔
      Connected R Δ.ctx (.id (.pi A B) f f) (.fnExt A B f f (Tm.reflFam A B f)) (.refl f) := by
  obtain ⟨hF, hA, hB⟩ := hf.regular.2.pi_inv
  let Θ : World S R := ⟨A :: Δ.ctx, Δ.ok.cons hA⟩
  have he := hf.fnExt₁ hf hf.reflFam
  have hr : Δ.Has (.refl f) (.id (.pi A B) f f) := .refl hf.regular.2 hf
  have b : Connected R (A :: Δ.ctx) (Ty.valuePath B f f) (.app (Tm.reflFam A B f).wk (.var 0))
      (.refl (.app f.wk (.var 0))) := .lam_app_var hF Δ.ok hA (Ty.valuePath_ok hf hf)
    (.refl hB hf.app_var₁)
  have v : Δ.HasValues A B f f (.refl f) (Tm.reflFam A B f) :=
    Connected.then (Δ := Θ) (.valueVar_refl hf) (Connected.flip (Δ := Θ) b)
  exact ⟨fun e => .of_values he hr (Connected.then (Δ := Θ) e (Connected.flip (Δ := Θ) v)),
    fun e => World.HasValues.congr e.flip v⟩

/-- In a calculus with the value rule, the path of extensionality has the given values. -/
theorem World.Has.fnExt_hasValues (hE : S.ExtBeta) (hf : Δ.Has f (.pi A B))
    (hg : Δ.Has g (.pi A B)) (hh : Δ.Has h (Ty.pointwise A B f g)) :
    Δ.HasValues A B f g (.fnExt A B f g h) h := by
  obtain ⟨hF, hA, hB⟩ := hf.regular.2.pi_inv
  have hc := Δ.ok.cons hA
  have hh' : Derivable R (tm (A :: Δ.ctx) h.wk (.pi A.wk (Ty.valuePath B f g).wkUnder)) :=
    hh.wk_tm hc
  rw [Ty.valuePath_wkUnder] at hh'
  have := Connected.fnExtBeta hF hc (hA.wk_ty hc) (.wkUnder hc hA hB) hE (hf.wk_tm hc)
    (hg.wk_tm hc) hh' (.var hc .zero)
  rwa [wkUnder_inst_zero] at this

/-- If extensionality of `refl` is `refl`, the correction changes nothing. -/
theorem Connected.extCorrected_eq (hf : Δ.Has f (.pi A B)) (hg : Δ.Has g (.pi A B))
    (hh : Δ.Has h (Ty.pointwise A B f g))
    (e : Connected R Δ.ctx (.id (.pi A B) f f) (.fnExt A B f f (Tm.reflFam A B f)) (.refl f)) :
    Connected R Δ.ctx (.id (.pi A B) f g) (Tm.extCorrected A B f g h) (.fnExt A B f g h) :=
  (Connected.trans₂ ((Connected.symm₂ e).then (.symm_refl₂ hf)) (.self (hf.fnExt₁ hg hh))).then
    (.refl_trans₂ (hf.fnExt₁ hg hh))

/-- **What the value rule for extensionality says**, for the functions of one type in one context:
extensionality of `refl` is `refl`, and every family of paths between the values of two functions
is the family of the values of some path. -/
theorem extBeta_iff :
    (∀ f g h, Δ.Has f (.pi A B) → Δ.Has g (.pi A B) → Δ.Has h (Ty.pointwise A B f g) →
      Δ.HasValues A B f g (.fnExt A B f g h) h) ↔
    (∀ f, Δ.Has f (.pi A B) →
      Connected R Δ.ctx (.id (.pi A B) f f) (.fnExt A B f f (Tm.reflFam A B f)) (.refl f)) ∧
    ∀ f g h, Δ.Has f (.pi A B) → Δ.Has g (.pi A B) → Δ.Has h (Ty.pointwise A B f g) →
      ∃ p, Δ.Has p (.id (.pi A B) f g) ∧ Δ.HasValues A B f g p h :=
  ⟨fun H => ⟨fun f hf => (fnExt_refl_iff hf).1 (H f f _ hf hf hf.reflFam),
    fun f g h hf hg hh => ⟨_, hf.fnExt₁ hg hh, H f g h hf hg hh⟩⟩,
    fun ⟨H, H'⟩ f g h hf hg hh => World.HasValues.congr (.extCorrected_eq hf hg hh (H f hf))
      ((extCorrected_hasValues_iff hf hg hh).2 (H' f g h hf hg hh))⟩

end ComputationalPaths.DependentPath
