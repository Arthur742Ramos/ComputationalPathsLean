/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.TermSound

/-!
# Typed terms that respect the values

`TySound` and `TmSound` say that a judgement is derivable and respects the values.  They are closed
under the rules (`TermSound.lean`).  Here they are closed under the operations that are defined by
path induction: `symm`, `trans`, `map` and `map₂`.  The proofs are those of the typing rules in
`Laws.lean` and `Triangle.lean`.  The aim is `TmSound.obsBeta`, for the two beta steps of a pair,
because the value of the eta step is defined by the value of this path.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph}

namespace Values

/-- The type `A` is a type and respects the values. -/
structure TySound (E : EdgeVals S) (Γ : Ctx S) (A : Ty S) : Prop where
  /-- It is a type. -/
  typed : Derivable X.rel (.ty Γ A)
  /-- It respects the values. -/
  ok : TyOk E Γ A

/-- The term `a` has type `A` and respects the values. -/
structure TmSound (E : EdgeVals S) (Γ : Ctx S) (a : Tm S) (A : Ty S) : Prop where
  /-- It is a term. -/
  typed : Derivable X.rel (.tm Γ a A)
  /-- It respects the values. -/
  ok : TmOk E Γ a A

/-- The substitution `τ` is typed and gives right values. -/
structure SubSound (E : EdgeVals S) (Γ Δ : Ctx S) (τ : Nat → Tm S) : Prop where
  /-- It is typed. -/
  typed : SubOk X.rel Γ Δ τ
  /-- It gives right values. -/
  ok : SubFits E Γ Δ τ

variable {E : EdgeVals S} {Γ Δ : Ctx S} {A B C P : Ty S} {a a' b d h p q s z z' u : Tm S}
  {τ : Nat → Tm S}

namespace SubSound

theorem id (hΓ : Derivable X.rel (.ctx Γ)) : SubSound E Γ Γ .var := ⟨.id hΓ, .id _ _⟩

theorem shift₂ (hΓ : Derivable X.rel (.ctx (B :: A :: Γ))) :
    SubSound E Γ (B :: A :: Γ) (fun i => .var (i + 2)) := ⟨.shift₂ hΓ, .shift₂ _ _ _ _⟩

theorem cons (h : SubSound E Γ Δ τ) (hA : TySound E Γ A) (ha : TmSound E Δ a (A.subst τ)) :
    SubSound E (A :: Γ) Δ (DependentPath.cons a τ) := ⟨h.1.cons ha.1, h.2.cons hA.2 ha.2⟩

end SubSound

theorem TmSound.ty (h : TmSound E Γ a A) : TySound E Γ A :=
  ⟨h.1.regular.2, fun _ _ f => (h.2 f).ty⟩

theorem TmSound.ctx (h : TmSound E Γ a A) : Derivable X.rel (.ctx Γ) := h.1.regular.1

theorem TySound.ctx (h : TySound E Γ A) : Derivable X.rel (.ctx Γ) := h.1.ctx_of_ty

theorem TySound.subst (h : TySound E Γ A) (hτ : SubSound E Γ Δ τ) (hΔ : Derivable X.rel (.ctx Δ)) :
    TySound E Δ (A.subst τ) := ⟨h.1.subStable _ _ hΔ hτ.1, h.2.subst hτ.2⟩

theorem TmSound.subst (h : TmSound E Γ a A) (hτ : SubSound E Γ Δ τ)
    (hΔ : Derivable X.rel (.ctx Δ)) : TmSound E Δ (a.subst τ) (A.subst τ) :=
  ⟨h.1.subStable _ _ hΔ hτ.1, h.2.subst hτ.2⟩

theorem TySound.wk (h : TySound E Γ A) (hB : TySound E Γ B) : TySound E (B :: Γ) A.wk :=
  ⟨h.1.wk_ty (hB.ctx.cons hB.1), h.2.wk⟩

theorem TmSound.wk (h : TmSound E Γ a A) (hB : TySound E Γ B) : TmSound E (B :: Γ) a.wk A.wk :=
  ⟨h.1.wk_tm (hB.ctx.cons hB.1), h.2.wk⟩

theorem TySound.id (ha : TmSound E Γ a A) (hb : TmSound E Γ b A) : TySound E Γ (.id A a b) :=
  ⟨.id ha.1.regular.2 ha.1 hb.1, .id ha.2 hb.2⟩

theorem TySound.sig (hA : TySound E Γ A) (hB : TySound E (A :: Γ) B) : TySound E Γ (.sig A B) :=
  ⟨.sig hA.1 hB.1, .sig hA.2 hB.2⟩

namespace TmSound

theorem refl (ha : TmSound E Γ a A) : TmSound E Γ (.refl a) (.id A a a) :=
  ⟨.refl ha.ty.1 ha.1, .refl ha.2⟩

theorem fst (hA : TySound E Γ A) (hB : TySound E (A :: Γ) B) (hs : TmSound E Γ s (.sig A B)) :
    TmSound E Γ (.fst s) A := ⟨.fst hA.1 hB.1 hs.1, .fst hA.2 hs.2⟩

theorem snd (hA : TySound E Γ A) (hB : TySound E (A :: Γ) B) (hs : TmSound E Γ s (.sig A B)) :
    TmSound E Γ (.snd s) (B.subst (inst (.fst s))) :=
  ⟨.snd hA.1 hB.1 hs.1, .snd hA.2 hB.2 hs.2⟩

theorem var_zero (hA : TySound E Γ A) : TmSound E (A :: Γ) (.var 0) A.wk :=
  ⟨.var (hA.ctx.cons hA.1) .zero, .var .zero⟩

theorem var_one (hA : TySound E Γ A) (hB : TySound E (A :: Γ) B) :
    TmSound E (B :: A :: Γ) (.var 1) A.wk.wk := (var_zero hA).wk hB

/-- **Path induction.** -/
theorem J (ha : TmSound E Γ a A) (hb : TmSound E Γ b A) (hp : TmSound E Γ p (.id A a b))
    (hC : TySound E (pathCtx Γ A a) C) (hd : TmSound E Γ d (C.subst (inst₂ a (.refl a)))) :
    TmSound E Γ (.J C a d b p) (C.subst (inst₂ b p)) :=
  ⟨.J ha.ty.1 ha.1 hb.1 hp.1 hC.1 hd.1, .J ha.2 hb.2 hp.2 hC.2 ha.1 hC.1 hd.2⟩

theorem jBeta (ha : TmSound E Γ a A) (hC : TySound E (pathCtx Γ A a) C)
    (hd : TmSound E Γ d (C.subst (inst₂ a (.refl a)))) :
    TmSound E Γ (.jBeta C a d) (.id (C.subst (inst₂ a (.refl a))) (.J C a d a (.refl a)) d) :=
  ⟨.jBeta ha.ty.1 ha.1 hC.1 hd.1, .jBeta ha.2 hC.2 ha.1 hC.1 hd.2⟩

section Pair

variable (hB : TySound E (A :: Γ) B) (ha : TmSound E Γ a A)
  (hb : TmSound E Γ b (B.subst (inst a)))
include hB ha hb

theorem pair : TmSound E Γ (.pair B a b) (.sig A B) :=
  ⟨.pair ha.ty.1 hB.1 ha.1 hb.1, .pair ha.ty.2 hB.2 ha.2 hb.2 ha.ty.1 hB.1⟩

theorem fstBeta : TmSound E Γ (.fstBeta B a b) (.id A (.fst (.pair B a b)) a) :=
  ⟨.fstBeta ha.ty.1 hB.1 ha.1 hb.1, .fstBeta ha.ty.2 hB.2 ha.2 hb.2 ha.ty.1 hB.1⟩

theorem sndBeta : TmSound E Γ (.sndBeta B a b) (.id (B.subst (inst a))
    (Tm.transport B (.fst (.pair B a b)) a (.fstBeta B a b) (.snd (.pair B a b))) b) :=
  ⟨.sndBeta ha.ty.1 hB.1 ha.1 hb.1,
    .sndBeta ha.ty.2 hB.2 ha.2 hb.2 ha.ty.1 hB.1 ha.1 hb.1⟩

end Pair

/-! ## Operations on paths -/

/-- The context of a motive. -/
theorem pathTy (ha : TmSound E Γ a A) : TySound E (A :: Γ) (.id A.wk a.wk (.var 0)) :=
  .id (ha.wk ha.ty) (var_zero ha.ty)

theorem _root_.ComputationalPaths.DependentPath.Values.TySound.wk₂ (h : TySound E Γ B)
    (ha : TmSound E Γ a A) : TySound E (pathCtx Γ A a) B.wk.wk := (h.wk ha.ty).wk ha.pathTy

theorem wk₂ (h : TmSound E Γ b B) (ha : TmSound E Γ a A) :
    TmSound E (pathCtx Γ A a) b.wk.wk B.wk.wk := (h.wk ha.ty).wk ha.pathTy

theorem endVar (ha : TmSound E Γ a A) : TmSound E (pathCtx Γ A a) (.var 1) A.wk.wk :=
  var_one ha.ty ha.pathTy

theorem pathVar (ha : TmSound E Γ a A) :
    TmSound E (pathCtx Γ A a) (.var 0) (.id A.wk.wk a.wk.wk (.var 1)) := var_zero ha.pathTy

theorem _root_.ComputationalPaths.DependentPath.Values.TySound.wkUnder (hB : TySound E (A :: Γ) B)
    (hA : TySound E Γ A) (hP : TySound E Γ P) : TySound E (A.wk :: P :: Γ) B.wkUnder :=
  ⟨.wkUnder (hP.ctx.cons hP.1) hA.1 hB.1, hA.2.wkUnder hB.2⟩

theorem transport (hB : TySound E (A :: Γ) B) (ha : TmSound E Γ a A) (hb : TmSound E Γ b A)
    (hp : TmSound E Γ p (.id A a b)) (hz : TmSound E Γ z (B.subst (inst a))) :
    TmSound E Γ (Tm.transport B a b p z) (B.subst (inst b)) := by
  have := J ha hb hp (hB.wk ha.pathTy) (d := z) (by rwa [Exp.wk_inst₂])
  rwa [Exp.wk_inst₂] at this

theorem symm (ha : TmSound E Γ a A) (hb : TmSound E Γ b A) (hp : TmSound E Γ p (.id A a b)) :
    TmSound E Γ (Tm.symm A a b p) (.id A b a) := by
  have := J ha hb hp (.id ha.endVar (ha.wk₂ ha)) (d := .refl a)
    (by simpa [Exp.subst] using ha.refl)
  simpa [Exp.subst, Tm.symm] using this

theorem trans (ha : TmSound E Γ a A) (hb : TmSound E Γ b A) (hc : TmSound E Γ d A)
    (hp : TmSound E Γ p (.id A a b)) (hq : TmSound E Γ q (.id A b d)) :
    TmSound E Γ (Tm.trans A a b d p q) (.id A a d) := by
  have := J hb hc hq (.id (ha.wk₂ hb) hb.endVar) (d := p) (by simpa [Exp.subst] using hp)
  simpa [Exp.subst, Tm.trans] using this

/-- Filling in the two newest variables. -/
theorem at₂ (hB : TySound E (A :: Γ) B) (hh : TmSound E (B :: A :: Γ) h P.wk.wk)
    (ha : TmSound E Γ a A) (hz : TmSound E Γ z (B.subst (inst a))) :
    TmSound E Γ (Tm.at₂ h a z) P := by
  have := hh.subst (((SubSound.id ha.ctx).cons ha.ty (by rwa [A.subst_var])).cons hB hz) ha.ctx
  simpa using this

theorem at_end (ha : TmSound E Γ a A) (hb : TmSound E Γ b A) (hp : TmSound E Γ p (.id A a b))
    (hu : TmSound E (pathCtx Γ A a) u P.wk.wk) : TmSound E Γ (u.subst (inst₂ b p)) P :=
  at₂ ha.pathTy hu hb (by simpa [Exp.subst, inst] using hp)

/-- The motive of `map` and the start of its path induction. -/
theorem map_parts (ha : TmSound E Γ a A) (hu : TmSound E (pathCtx Γ A a) u P.wk.wk) :
    TySound E (pathCtx Γ A a) (Tm.mapMot P u a) ∧
      TmSound E Γ (.refl (u.subst (inst₂ a (.refl a))))
        ((Tm.mapMot P u a).subst (inst₂ a (.refl a))) := by
  have h₀ := at_end ha ha ha.refl hu
  exact ⟨.id (h₀.wk₂ ha) hu, by simpa [Exp.subst] using h₀.refl⟩

theorem map (ha : TmSound E Γ a A) (hb : TmSound E Γ b A) (hp : TmSound E Γ p (.id A a b))
    (hu : TmSound E (pathCtx Γ A a) u P.wk.wk) : TmSound E Γ (Tm.map P u a b p)
      (.id P (u.subst (inst₂ a (.refl a))) (u.subst (inst₂ b p))) := by
  have := J ha hb hp (map_parts ha hu).1 (map_parts ha hu).2
  simpa [Exp.subst, Tm.map] using this

section

variable (hB : TySound E (A :: Γ) B) (hh : TmSound E (B :: A :: Γ) h P.wk.wk)
include hB hh

theorem onSnd (ha : TmSound E Γ a A) (hz : TmSound E Γ z (B.subst (inst a))) :
    TmSound E (pathCtx Γ (B.subst (inst a)) z) (Tm.onSnd h a) P.wk.wk := by
  have hc := hz.pathTy.ctx.cons hz.pathTy.1
  have := hh.subst (((SubSound.shift₂ hc).cons ha.ty
    (by rw [subst_shift₂]; exact ha.wk₂ hz)).cons hB (a := .var 1)
      (by rw [subst_cons_shift₂, wkUnder_inst, wkUnder_inst]; exact hz.endVar)) hc
  rwa [wk_subst_cons, wk_subst_cons, subst_shift₂] at this

theorem onFst (ha : TmSound E Γ a A) (hz : TmSound E Γ z (B.subst (inst a))) :
    TmSound E (pathCtx Γ A a) (Tm.onFst B h a z) P.wk.wk := by
  have hc := ha.pathTy.ctx.cons ha.pathTy.1
  have hB' := (hB.wkUnder ha.ty ha.ty).wkUnder (ha.ty.wk ha.ty) ha.pathTy
  have := hh.subst (((SubSound.shift₂ hc).cons ha.ty (a := .var 1)
    (by rw [subst_shift₂]; exact ha.endVar)).cons hB
      (by
        rw [subst_cons_shift₂]
        exact .transport hB' (ha.wk₂ ha) ha.endVar ha.pathVar
          (by rw [wkUnder_inst, wkUnder_inst]; exact hz.wk₂ ha))) hc
  rwa [wk_subst_cons, wk_subst_cons, subst_shift₂] at this

theorem onPair {t : Tm S} (hA : TySound E Γ A) (ht : TmSound E Γ t (.sig A B)) :
    TmSound E (pathCtx Γ (.sig A B) t) (Tm.onPair h) P.wk.wk := by
  have hc := ht.pathTy.ctx.cons ht.pathTy.1
  have hB' := (hB.wkUnder hA (hA.sig hB)).wkUnder (hA.wk (hA.sig hB)) ht.pathTy
  have hA' := hA.wk₂ ht
  have := hh.subst (((SubSound.shift₂ hc).cons hA (a := .fst (.var 1))
    (by rw [subst_shift₂]; exact .fst hA' hB' ht.endVar)).cons hB
      (by rw [subst_cons_shift₂]; exact .snd hA' hB' ht.endVar)) hc
  rwa [wk_subst_cons, wk_subst_cons, subst_shift₂] at this

theorem obsEta_of (hA : TySound E Γ A) (hs : TmSound E Γ s (.sig A B))
    (hη : TmSound E Γ (.pairEta A B s) (.id (.sig A B) (Tm.eta B s) s)) :
    TmSound E Γ (Tm.obsEta A P B h s) (.id P
      (Tm.at₂ h (.fst (Tm.eta B s)) (.snd (Tm.eta B s))) (Tm.at₂ h (.fst s) (.snd s))) := by
  have he := TmSound.pair hB (.fst hA hB hs) (.snd hA hB hs)
  have := TmSound.map he hs hη (onPair hB hh hA he)
  rwa [Tm.onPair_inst₂, Tm.onPair_inst₂] at this

theorem map₂ (ha : TmSound E Γ a A) (ha' : TmSound E Γ a' A) (hp : TmSound E Γ p (.id A a a'))
    (hz : TmSound E Γ z (B.subst (inst a))) (hz' : TmSound E Γ z' (B.subst (inst a')))
    (hq : TmSound E Γ q (.id (B.subst (inst a')) (Tm.transport B a a' p z) z')) :
    TmSound E Γ (Tm.map₂ P B h a a' p z z' q) (.id P (Tm.at₂ h a z) (Tm.at₂ h a' z')) := by
  have hz₀ := transport hB ha ha ha.refl hz
  have hz₁ := transport hB ha ha' hp hz
  have h₀ := at₂ hB hh ha hz
  have h₁ := at₂ hB hh ha hz₀
  have h₂ := at₂ hB hh ha' hz₁
  have h₃ := at₂ hB hh ha' hz'
  have k : TmSound E Γ (.jBeta B.wk a z)
      (.id (B.subst (inst a)) (Tm.transport B a a (.refl a) z) z) := by
    have := jBeta ha (hB.wk ha.pathTy) (d := z) (by rwa [Exp.wk_inst₂])
    rwa [Exp.wk_inst₂] at this
  have m₁ := map hz₀ hz k (onSnd hB hh ha hz₀)
  have m₂ := map ha ha' hp (onFst hB hh ha hz)
  have m₃ := map hz₁ hz' hq (onSnd hB hh ha' hz₁)
  rw [Tm.onSnd_inst₂, Tm.onSnd_inst₂] at m₁ m₃
  rw [Tm.onFst_inst₂, Tm.onFst_inst₂] at m₂
  exact .trans h₀ h₁ h₃ (.symm h₁ h₀ m₁) (.trans h₁ h₂ h₃ m₂ m₃)

/-- **The two beta steps of a pair**, seen through `h`. -/
theorem obsBeta (hA : TySound E Γ A) (hs : TmSound E Γ s (.sig A B)) :
    TmSound E Γ (Tm.obsBeta P B h s) (.id P
      (Tm.at₂ h (.fst (Tm.eta B s)) (.snd (Tm.eta B s))) (Tm.at₂ h (.fst s) (.snd s))) := by
  have h₁ := TmSound.fst hA hB hs
  have h₂ := TmSound.snd hA hB hs
  have he := TmSound.pair hB h₁ h₂
  exact map₂ hB hh (.fst hA hB he) h₁ (.fstBeta hB h₁ h₂) (.snd hA hB he) h₂ (.sndBeta hB h₁ h₂)

end

end TmSound

end Values

end ComputationalPaths.DependentPath
