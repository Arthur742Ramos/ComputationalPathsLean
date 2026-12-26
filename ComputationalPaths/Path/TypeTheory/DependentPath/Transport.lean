/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Laws

/-!
# Transport and dependent pairs

Transport is path induction with a motive that does not use the path.  This file
proves its laws inside the calculus, and builds paths between dependent pairs.

* `Connected.transport_refl`, `Connected.transport_trans`: transport along `refl`
  and along a composite.
* `Connected.pair`: a path `p` from `a` to `b`, together with a path from the
  transport of `x` along `p` to `y`, gives a path from `(a, x)` to `(b, y)`.
* `Carries p x y`: the base path `p` carries the point `x` of a family to `y`,
  because its edges do.
* `Connected.of_carries`: then the transport of `x` along `p` is connected to `y`.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-- Weaken a type with one more variable, under that variable. -/
abbrev Exp.wkUnder (B : Ty S) : Ty S := B.ren (liftRen Nat.succ)

@[simp] theorem wkUnder_lift_inst (B : Ty S) (a : Tm S) :
    B.wkUnder.subst (lift (inst a)) = B := by
  rw [Exp.wkUnder, Exp.subst_ren]
  refine (Exp.subst_congr _ ?_).trans B.subst_var
  rintro (_ | i) <;> rfl

@[simp] theorem wkUnder_lift_inst₂ (B : Ty S) (b p : Tm S) :
    B.wkUnder.wkUnder.subst (lift (inst₂ b p)) = B := by
  rw [Exp.wkUnder, Exp.wkUnder, Exp.ren_ren, Exp.subst_ren]
  refine (Exp.subst_congr _ ?_).trans B.subst_var
  rintro (_ | i) <;> rfl

theorem wkUnder_inst (B : Ty S) (a : Tm S) : B.wkUnder.subst (inst a.wk) = (B.subst (inst a)).wk :=
  (Derivable.inst_ren B a Nat.succ).symm

/-- In the context of a motive, a type at the end `y`. -/
theorem wkUnder_end (B : Ty S) : B.wkUnder.wkUnder.subst (inst (.var 1)) = B.wk := by
  rw [Exp.wkUnder, Exp.wkUnder, Exp.ren_ren, Exp.subst_ren, Exp.wk, Exp.ren_eq_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | i) <;> rfl

/-- A term at a pair of variables, with values for the variables. -/
theorem Exp.atPair_inst₂ {k : Kind} (t : Exp S k) (B : Ty S) (a b : Tm S) :
    (t.atPair B).subst (inst₂ a b) = t.subst (inst (.pair B a b)) := by
  rw [Exp.atPair, Exp.subst_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | i)
  · change (Tm.pairVars B).subst (inst₂ a b) = _
    simp only [Tm.pairVars, Exp.subst, wkUnder_lift_inst₂]; rfl
  · rfl

theorem wkUnder_inst_zero {k : Kind} (t : Exp S k) :
    (t.ren (liftRen Nat.succ)).subst (inst (.var 0)) = t := by
  rw [Exp.subst_ren]
  exact (Exp.subst_congr _ (by rintro (_ | i) <;> rfl)).trans (Exp.subst_var t)

namespace Derivable

variable {Γ : Ctx S} {A B X : Ty S} {a : Tm S}

theorem wkUnder (hΓ : Derivable R (ctx (X :: Γ))) (hA : Derivable R (ty Γ A))
    (hB : Derivable R (ty (A :: Γ) B)) : Derivable R (ty (A.wk :: X :: Γ) B.wkUnder) :=
  hB.renStable _ _ (hΓ.cons (hA.wk_ty hΓ)) ((RenOk.wk Γ X).lift A)

/-- The value of a function at a new variable. -/
theorem app_var {f : Tm S} (hF : S.Functions) (hΓ : Derivable R (ctx Γ))
    (hA : Derivable R (ty Γ A)) (hB : Derivable R (ty (A :: Γ) B))
    (hf : Derivable R (tm Γ f (.pi A B))) :
    Derivable R (tm (A :: Γ) (.app f.wk (.var 0)) B) := by
  have hc := hΓ.cons hA
  have := Derivable.app hF (hA.wk_ty hc) (.wkUnder hc hA hB) (hf.wk_tm hc) (.var hc .zero)
  rwa [wkUnder_inst_zero] at this

/-- A type with one more variable, weakened to the context of a motive. -/
theorem wkUnder₂ (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A))
    (ha : Derivable R (tm Γ a A)) (hB : Derivable R (ty (A :: Γ) B)) :
    Derivable R (ty (A.wk.wk :: DependentPath.pathCtx Γ A a) B.wkUnder.wkUnder) :=
  .wkUnder (.pathCtx hΓ hA ha) (hA.wk_ty (hΓ.cons hA)) (.wkUnder (hΓ.cons hA) hA hB)

/-- Typed terms can be substituted in a term. -/
theorem inst_tm {b : Tm S} (hΓ : Derivable R (ctx Γ)) (hb : Derivable R (tm (A :: Γ) b B))
    (ha : Derivable R (tm Γ a A)) :
    Derivable R (tm Γ (b.subst (inst a)) (B.subst (inst a))) :=
  hb.subStable Γ (inst a) hΓ fun i C l => by
    cases l with
    | zero => simpa using ha
    | succ l => simpa using .var hΓ l

/-- Typed terms can be substituted in a type. -/
theorem inst_ty (hΓ : Derivable R (ctx Γ)) (hB : Derivable R (ty (A :: Γ) B))
    (ha : Derivable R (tm Γ a A)) : Derivable R (ty Γ (B.subst (inst a))) :=
  hB.subStable Γ (inst a) hΓ fun i C l => by
    cases l with
    | zero => simpa using ha
    | succ l => simpa using .var hΓ l

end Derivable

namespace Connected

variable {Γ : Ctx S} {A B : Ty S} {a b c p p' q x y : Tm S}

/-! ### Laws of transport -/

theorem transport_refl (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A))
    (hB : Derivable R (ty (A :: Γ) B)) (ha : Derivable R (tm Γ a A))
    (hx : Derivable R (tm Γ x (B.subst (inst a)))) :
    Connected R Γ (B.subst (inst a)) (Tm.transport B a a (.refl a) x) x := by
  have := Derivable.jBeta hA ha (hB.wk_ty (.pathCtx hΓ hA ha)) (d := x) (by rwa [Exp.wk_inst₂])
  rw [Exp.wk_inst₂] at this
  exact ⟨_, this⟩

/-- Transport respects paths between points of the family. -/
theorem transport_map (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A))
    (hB : Derivable R (ty (A :: Γ) B)) (ha : Derivable R (tm Γ a A)) (hb : Derivable R (tm Γ b A))
    (hp : Derivable R (tm Γ p (.id A a b))) (hx : Derivable R (tm Γ x (B.subst (inst a))))
    (hy : Derivable R (tm Γ y (B.subst (inst a)))) (h : Connected R Γ (B.subst (inst a)) x y) :
    Connected R Γ (B.subst (inst b)) (Tm.transport B a b p x) (Tm.transport B a b p y) := by
  have hBa := Derivable.inst_ty hΓ hB ha
  have hc := hΓ.cons hBa
  have hf := Derivable.transport hc (hA.wk_ty hc) (.wkUnder hc hA hB) (ha.wk_tm hc) (hb.wk_tm hc)
    (hp.wk_tm hc) (x := .var 0) (by rw [wkUnder_inst]; exact .var hc .zero)
  rw [wkUnder_inst] at hf
  have := map hΓ hBa (.inst_ty hΓ hB hb) hx hy hf h
  simpa [Derivable.transport_subst, Exp.subst] using this

/-- Transport depends on the path only up to a path between paths. -/
theorem transport_congr (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A))
    (hB : Derivable R (ty (A :: Γ) B)) (ha : Derivable R (tm Γ a A)) (hb : Derivable R (tm Γ b A))
    (hp : Derivable R (tm Γ p (.id A a b))) (hp' : Derivable R (tm Γ p' (.id A a b)))
    (hx : Derivable R (tm Γ x (B.subst (inst a)))) (h : Connected R Γ (.id A a b) p p') :
    Connected R Γ (B.subst (inst b)) (Tm.transport B a b p x) (Tm.transport B a b p' x) := by
  have hI := Derivable.id hA ha hb
  have hc := hΓ.cons hI
  have hf := Derivable.transport hc (hA.wk_ty hc) (.wkUnder hc hA hB) (ha.wk_tm hc) (hb.wk_tm hc)
    (.var hc .zero) (x := x.wk) (by rw [wkUnder_inst]; exact hx.wk_tm hc)
  rw [wkUnder_inst] at hf
  have := map hΓ hI (.inst_ty hΓ hB hb) hp hp' hf h
  simpa [Derivable.transport_subst, Exp.subst] using this

theorem transport_trans (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A))
    (hB : Derivable R (ty (A :: Γ) B)) (ha : Derivable R (tm Γ a A)) (hb : Derivable R (tm Γ b A))
    (hc : Derivable R (tm Γ c A)) (hp : Derivable R (tm Γ p (.id A a b)))
    (hq : Derivable R (tm Γ q (.id A b c))) (hx : Derivable R (tm Γ x (B.subst (inst a)))) :
    Connected R Γ (B.subst (inst c)) (Tm.transport B a c (Tm.trans A a b c p q) x)
      (Tm.transport B b c q (Tm.transport B a b p x)) := by
  have hΔ := Derivable.pathCtx hΓ hA hb
  have hA' := Derivable.wk₂_ty hΓ hA hb hA
  have ha' := Derivable.wk₂_tm hΓ hA hb ha
  have hb' := Derivable.wk₂_tm hΓ hA hb hb
  have hp' := Derivable.wk₂_tm hΓ hA hb hp
  have hB' := Derivable.wkUnder₂ hΓ hA hb hB
  have hy := Derivable.endVar hΓ hA hb
  have hv := Derivable.pathVar hΓ hA hb
  have hr := Derivable.refl hA hb
  have ht := Derivable.transport hΓ hA hB ha hb hp hx
  have hpr := Derivable.trans hΓ hA ha hb hb hp hr
  have hx' := Derivable.wk₂_tm hΓ hA hb hx
  have ht' := Derivable.wk₂_tm hΓ hA hb ht
  rw [← wkUnder_inst, ← wkUnder_inst] at hx' ht'
  have hs := Derivable.transport hΔ hA' hB' ha' hy (.trans hΔ hA' ha' hb' hy hp' hv) hx'
  have hu := Derivable.transport hΔ hA' hB' hb' hy hv ht'
  rw [wkUnder_end] at hs hu
  have hBb := Derivable.inst_ty hΓ hB hb
  have base := (transport_congr hΓ hA hB ha hb hpr hp hx (trans_refl hΓ hA ha hb hp)).tr hΓ hBb
    (.transport hΓ hA hB ha hb hpr hx) ht (.transport hΓ hA hB hb hb hr ht)
    ((transport_refl hΓ hA hB hb ht).sym hΓ hBb (.transport hΓ hA hB hb hb hr ht) ht)
  have := ind hA hb hc hq (hB.wk_ty hΔ) hs hu
    (by simpa [Derivable.transport_subst, Exp.subst, Exp.wk_inst₂] using base)
  simpa [Derivable.transport_subst, Exp.subst, Exp.wk_inst₂] using this

/-! ### Paths between pairs -/

theorem pair_right (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A))
    (hB : Derivable R (ty (A :: Γ) B)) (ha : Derivable R (tm Γ a A))
    (hx : Derivable R (tm Γ x (B.subst (inst a)))) (hy : Derivable R (tm Γ y (B.subst (inst a))))
    (h : Connected R Γ (B.subst (inst a)) x y) :
    Connected R Γ (.sig A B) (.pair B a x) (.pair B a y) := by
  have hBa := Derivable.inst_ty hΓ hB ha
  have hc := hΓ.cons hBa
  have hf := Derivable.pair (hA.wk_ty hc) (.wkUnder hc hA hB) (ha.wk_tm hc) (b := .var 0)
    (by rw [wkUnder_inst]; exact .var hc .zero)
  have := map hΓ hBa (.sig hA hB) hx hy hf h
  simpa [Exp.subst] using this

/-- **Paths between dependent pairs.**  A path between the first components and a
dependent path over it give a path between the pairs. -/
theorem pair (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A))
    (hB : Derivable R (ty (A :: Γ) B)) (ha : Derivable R (tm Γ a A)) (hb : Derivable R (tm Γ b A))
    (hx : Derivable R (tm Γ x (B.subst (inst a)))) (hy : Derivable R (tm Γ y (B.subst (inst b))))
    (hp : Derivable R (tm Γ p (.id A a b)))
    (h : Connected R Γ (B.subst (inst b)) (Tm.transport B a b p x) y) :
    Connected R Γ (.sig A B) (.pair B a x) (.pair B b y) := by
  have hΔ := Derivable.pathCtx hΓ hA ha
  have hA' := Derivable.wk₂_ty hΓ hA ha hA
  have hB' := Derivable.wkUnder₂ hΓ hA ha hB
  have hS := Derivable.sig hA hB
  have hx' := Derivable.wk₂_tm hΓ hA ha hx
  rw [← wkUnder_inst, ← wkUnder_inst] at hx'
  have hy' := Derivable.endVar hΓ hA ha
  have hr := Derivable.refl hA ha
  have ht := Derivable.transport hΓ hA hB ha hb hp hx
  have hs := Derivable.pair hA' hB' hy' (.transport hΔ hA' hB' (.wk₂_tm hΓ hA ha ha) hy'
    (.pathVar hΓ hA ha) hx')
  have ht₀ := Derivable.transport hΓ hA hB ha ha hr hx
  have base := pair_right hΓ hA hB ha hx ht₀
    ((transport_refl hΓ hA hB ha hx).sym hΓ (.inst_ty hΓ hB ha) ht₀ hx)
  have := ind hA ha hb hp (.wk₂_ty hΓ hA ha hS) (.wk₂_tm hΓ hA ha (.pair hA hB ha hx)) hs
    (by simpa [Derivable.transport_subst, Exp.subst] using base)
  simp only [Derivable.transport_subst, Exp.subst, Exp.wk_wk_inst₂, wkUnder_lift_inst₂,
    cons_zero, cons_succ] at this
  exact this.tr hΓ hS (.pair hA hB ha hx) (.pair hA hB hb ht) (.pair hA hB hb hy)
    (pair_right hΓ hA hB hb ht hy h)

end Connected

/-! ## Base paths that carry points of a family -/

/-- `Carries p x y`: the base path `p` carries the point `x` to the point `y`, by
the rules that the family gives for edges. -/
inductive Carries {F : S.Sym} :
    {v w : G.Vertex} → BasePath G v w → S.Pt F v → S.Pt F w → Prop where
  | edge {v w} {e : G.Edge v w} {x : S.Pt F v} {y : S.Pt F w} : S.Over e x y →
      Carries (.edge e) x y
  | refl {v} (x : S.Pt F v) : Carries (.refl v) x x
  | symm {v w} {p : BasePath G v w} {x : S.Pt F v} {y : S.Pt F w} : Carries p x y →
      Carries p.symm y x
  | trans {v w z} {p : BasePath G v w} {q : BasePath G w z} {x : S.Pt F v} {y : S.Pt F w}
      {t : S.Pt F z} : Carries p x y → Carries q y t → Carries (p.trans q) x t

/-- The family `F` over the base, as a type with one variable. -/
abbrev famTy (F : S.Sym) : Ty S := .fam F (.var 0)

/-- If a base path carries `x` to `y`, then the transport of `x` along it is
connected to `y`. -/
theorem Connected.of_carries {Γ : Ctx S} (hΓ : Derivable R (ctx Γ)) {F : S.Sym} {v w : G.Vertex}
    {p : BasePath G v w} {x : S.Pt F v} {y : S.Pt F w} (h : Carries p x y) :
    Connected R Γ (.fam F (.vertex w))
      (Tm.transport (famTy F) (.vertex v) (.vertex w) (quote S p) (.point x)) (.point y) := by
  have hb := Derivable.base hΓ
  have hF : Derivable R (ty (.base :: Γ) (famTy F)) := .fam F (.var (hΓ.cons hb) .zero)
  have hv := fun v => Derivable.vertex (R := R) v hΓ
  have hq := fun {v w} (p : BasePath G v w) => Derivable.quote (R := R) hΓ p
  have hP := fun {v} (x : S.Pt F v) => Derivable.point (R := R) x hΓ
  have hT := fun v => Derivable.fam F (hv v)
  have tt := fun {v w} (p : BasePath G v w) {t} (ht : Derivable R (tm Γ t (.fam F (.vertex v)))) =>
    Derivable.transport hΓ hb hF (hv v) (hv w) (hq p) ht
  induction h with
  | edge o => exact ⟨_, .over hΓ o⟩
  | refl x => exact transport_refl hΓ hb hF (hv _) (hP x)
  | @symm v w p x y _ ih =>
      have hs := Derivable.symm hΓ hb (hv _) (hv _) (hq p)
      have h₁ := transport_map hΓ hb hF (hv _) (hv _) hs (hP y) (tt p (hP x))
        (ih.sym hΓ (hT _) (tt p (hP x)) (hP y))
      have h₂ := transport_trans hΓ hb hF (hv _) (hv _) (hv _) (hq p) hs (hP x)
      have h₃ := transport_congr hΓ hb hF (hv _) (hv _) (hq (p.trans p.symm)) (hq (.refl v)) (hP x)
        (trans_symm hΓ hb (hv _) (hv _) (hq p))
      have h₄ := transport_refl hΓ hb hF (hv v) (hP x)
      have t₁ := tt p.symm (tt p (hP x))
      have t₂ := tt (p.trans p.symm) (hP x)
      exact h₁.tr hΓ (hT _) (tt p.symm (hP y)) t₁ (hP x)
        ((h₂.sym hΓ (hT _) t₂ t₁).tr hΓ (hT _) t₁ t₂ (hP x)
          (h₃.tr hΓ (hT _) t₂ (tt (.refl v) (hP x)) (hP x) h₄))
  | @trans v w z p q x y t _ _ ih ih' =>
      have h₁ := transport_trans hΓ hb hF (hv _) (hv _) (hv _) (hq p) (hq q) (hP x)
      have h₂ := transport_map hΓ hb hF (hv _) (hv _) (hq q) (tt p (hP x)) (hP y) ih
      exact h₁.tr hΓ (hT _) (tt (p.trans q) (hP x)) (tt q (tt p (hP x))) (hP t)
        (h₂.tr hΓ (hT _) (tt q (tt p (hP x))) (tt q (hP y)) (hP t) ih')

end ComputationalPaths.DependentPath
