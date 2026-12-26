/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Functions
import ComputationalPaths.Path.TypeTheory.DependentPath.SplitTerms
import ComputationalPaths.Path.TypeTheory.DependentPath.WorldPaths

/-!
# The derived elimination rule of pairs is valid wherever the rules for pairs are

`PairRules R Q P N` says that a property `Q` of types and a property `P` of terms hold for the
results of the rules for paths and pairs, with the eta step, and are stable under the substitutions
in `N`.  `PairRules.splitVal` and `PairRules.splitBetaVal` say that then `P` holds for the
elimination rule that is made from the projections (`SplitTerms.lean`) and for its computation at a
pair.  There are three uses: being typed (`PairRules.derivable`), and respecting the values of
either of the two models by gluing.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-- The properties `Q` of types and `P` of terms hold for the results of the rules for paths and
pairs. -/
structure PairRules (R : Relations G) (Q : Ctx S → Ty S → Prop) (P : Ctx S → Tm S → Ty S → Prop)
    (N : Ctx S → Ctx S → (Nat → Tm S) → Prop) : Prop where
  /-- Types with the property are types. -/
  ty_ok : ∀ {Γ A}, Q Γ A → Derivable R (ty Γ A)
  /-- The type of a term has the property. -/
  ty : ∀ {Γ a A}, P Γ a A → Q Γ A
  /-- Identity types. -/
  ty_id : ∀ {Γ A a b}, P Γ a A → P Γ b A → Q Γ (.id A a b)
  /-- Pair types. -/
  ty_sig : ∀ {Γ A B}, Q Γ A → Q (A :: Γ) B → Q Γ (.sig A B)
  /-- Substitution in types. -/
  ty_subst : ∀ {Γ Δ A τ}, Q Γ A → N Γ Δ τ → Derivable R (ctx Δ) → Q Δ (A.subst τ)
  /-- Substitution in terms. -/
  subst : ∀ {Γ Δ a A τ}, P Γ a A → N Γ Δ τ → Derivable R (ctx Δ) → P Δ (a.subst τ) (A.subst τ)
  /-- The substitution that changes nothing. -/
  sub_id : ∀ {Γ : Ctx S}, Derivable R (ctx Γ) → N Γ Γ .var
  /-- One more term. -/
  sub_cons : ∀ {Γ Δ a A τ}, N Γ Δ τ → Q Γ A → P Δ a (A.subst τ) → N (A :: Γ) Δ (cons a τ)
  /-- One more variable. -/
  sub_wk : ∀ {Γ Δ D τ}, N Γ Δ τ → Q Δ D → N Γ (D :: Δ) fun i => (τ i).wk
  /-- The newest variable. -/
  var_zero : ∀ {Γ A}, Q Γ A → P (A :: Γ) (.var 0) A.wk
  /-- Reflexivity. -/
  refl : ∀ {Γ a A}, P Γ a A → P Γ (.refl a) (.id A a a)
  /-- Path induction. -/
  J : ∀ {Γ A C a b d p}, P Γ a A → P Γ b A → P Γ p (.id A a b) → Q (pathCtx Γ A a) C →
    P Γ d (C.subst (inst₂ a (.refl a))) → P Γ (.J C a d b p) (C.subst (inst₂ b p))
  /-- Its computation. -/
  jBeta : ∀ {Γ A C a d}, P Γ a A → Q (pathCtx Γ A a) C → P Γ d (C.subst (inst₂ a (.refl a))) →
    P Γ (.jBeta C a d) (.id (C.subst (inst₂ a (.refl a))) (.J C a d a (.refl a)) d)
  /-- Pairs. -/
  pair : ∀ {Γ A B a b}, Q (A :: Γ) B → P Γ a A → P Γ b (B.subst (inst a)) →
    P Γ (.pair B a b) (.sig A B)
  /-- First projection. -/
  fst : ∀ {Γ A B s}, Q Γ A → Q (A :: Γ) B → P Γ s (.sig A B) → P Γ (.fst s) A
  /-- Second projection. -/
  snd : ∀ {Γ A B s}, Q Γ A → Q (A :: Γ) B → P Γ s (.sig A B) →
    P Γ (.snd s) (B.subst (inst (.fst s)))
  /-- Computation of the first projection. -/
  fstBeta : ∀ {Γ A B a b}, Q (A :: Γ) B → P Γ a A → P Γ b (B.subst (inst a)) →
    P Γ (.fstBeta B a b) (.id A (.fst (.pair B a b)) a)
  /-- Computation of the second projection. -/
  sndBeta : ∀ {Γ A B a b}, Q (A :: Γ) B → P Γ a A → P Γ b (B.subst (inst a)) →
    P Γ (.sndBeta B a b) (.id (B.subst (inst a))
      (Tm.transport B (.fst (.pair B a b)) a (.fstBeta B a b) (.snd (.pair B a b))) b)
  /-- The eta step. -/
  pairEta : ∀ {Γ A B s}, Q Γ A → Q (A :: Γ) B → P Γ s (.sig A B) →
    P Γ (.pairEta A B s) (.id (.sig A B) (Tm.eta B s) s)

namespace PairRules

open DependentPath (cons inst inst₂)

variable {Q : Ctx S → Ty S → Prop} {P : Ctx S → Tm S → Ty S → Prop}
  {N : Ctx S → Ctx S → (Nat → Tm S) → Prop} (M : PairRules R Q P N)
variable {Γ Δ : Ctx S} {A B C D X Y : Ty S} {a b c d m n n' p q r s t u z : Tm S} {τ : Nat → Tm S}

include M

/-! ## Weakening -/

theorem ty_ctx (h : Q Γ A) : Derivable R (ctx Γ) := (M.ty_ok h).ctx_of_ty

theorem ctx_cons (h : Q Γ A) : Derivable R (ctx (A :: Γ)) := (M.ty_ctx h).cons (M.ty_ok h)

theorem ctx (h : P Γ a A) : Derivable R (ctx Γ) := M.ty_ctx (M.ty h)

theorem shift₁ (hA : Q Γ A) : N Γ (A :: Γ) fun i => .var (i + 1) :=
  M.sub_wk (M.sub_id (M.ty_ctx hA)) hA

theorem shift₂ (hA : Q Γ A) (hB : Q (A :: Γ) B) : N Γ (B :: A :: Γ) fun i => .var (i + 2) :=
  M.sub_wk (M.shift₁ hA) hB

theorem ty_wk (h : Q Γ A) (hB : Q Γ B) : Q (B :: Γ) A.wk := by
  rw [Exp.wk, Exp.ren_eq_subst]; exact M.ty_subst h (M.shift₁ hB) (M.ctx_cons hB)

theorem wk (h : P Γ a A) (hB : Q Γ B) : P (B :: Γ) a.wk A.wk := by
  rw [Exp.wk, Exp.wk, Exp.ren_eq_subst, Exp.ren_eq_subst]
  exact M.subst h (M.shift₁ hB) (M.ctx_cons hB)

/-- Under one more variable. -/
theorem lift (h : N Γ Δ τ) (hA : Q Γ A) (hD : Derivable R (.ctx Δ)) :
    N (A :: Γ) (A.subst τ :: Δ) (DependentPath.lift τ) := by
  have hA' := M.ty_subst hA h hD
  exact M.sub_cons (M.sub_wk h hA') hA (by rw [← Exp.ren_subst]; exact M.var_zero hA')

theorem ty_wkUnder (hB : Q (A :: Γ) B) (hA : Q Γ A) (hP : Q Γ X) :
    Q (A.wk :: X :: Γ) B.wkUnder := by
  have h := M.lift (M.shift₁ hP) hA (M.ctx_cons hP)
  have := M.ty_subst hB h (by rw [← Exp.ren_eq_subst]; exact M.ctx_cons (M.ty_wk hA hP))
  rwa [← Exp.ren_eq_subst, Exp.lift_var_comp, ← Exp.ren_eq_subst] at this

theorem var_one (hA : Q Γ A) (hB : Q (A :: Γ) B) : P (B :: A :: Γ) (.var 1) A.wk.wk :=
  M.wk (M.var_zero hA) hB

theorem ty_inst (hC : Q (A :: Γ) C) (ha : P Γ a A) : Q Γ (C.subst (inst a)) :=
  M.ty_subst hC (M.sub_cons (M.sub_id (M.ctx ha)) (M.ty ha) (by rwa [A.subst_var])) (M.ctx ha)

/-! ## Operations on paths -/

theorem pathTy (ha : P Γ a A) : Q (A :: Γ) (.id A.wk a.wk (.var 0)) :=
  M.ty_id (M.wk ha (M.ty ha)) (M.var_zero (M.ty ha))

theorem ctx_path (ha : P Γ a A) : Derivable R (.ctx (pathCtx Γ A a)) := M.ctx_cons (M.pathTy ha)

theorem wk₂ (h : P Γ b B) (ha : P Γ a A) : P (pathCtx Γ A a) b.wk.wk B.wk.wk :=
  M.wk (M.wk h (M.ty ha)) (M.pathTy ha)

theorem endVar (ha : P Γ a A) : P (pathCtx Γ A a) (.var 1) A.wk.wk :=
  M.var_one (M.ty ha) (M.pathTy ha)

theorem pathVar (ha : P Γ a A) : P (pathCtx Γ A a) (.var 0) (.id A.wk.wk a.wk.wk (.var 1)) :=
  M.var_zero (M.pathTy ha)

theorem transport (hB : Q (A :: Γ) B) (ha : P Γ a A) (hb : P Γ b A) (hp : P Γ p (.id A a b))
    (hz : P Γ z (B.subst (inst a))) : P Γ (Tm.transport B a b p z) (B.subst (inst b)) := by
  have := M.J ha hb hp (M.ty_wk hB (M.pathTy ha)) (d := z) (by rwa [Exp.wk_inst₂])
  rwa [Exp.wk_inst₂] at this

theorem symm (ha : P Γ a A) (hb : P Γ b A) (hp : P Γ p (.id A a b)) :
    P Γ (Tm.symm A a b p) (.id A b a) := by
  have := M.J ha hb hp (M.ty_id (M.endVar ha) (M.wk₂ ha ha)) (d := .refl a)
    (by simpa [Exp.subst] using M.refl ha)
  simpa [Exp.subst, Tm.symm] using this

theorem trans (ha : P Γ a A) (hb : P Γ b A) (hc : P Γ d A) (hp : P Γ p (.id A a b))
    (hq : P Γ q (.id A b d)) : P Γ (Tm.trans A a b d p q) (.id A a d) := by
  have := M.J hb hc hq (M.ty_id (M.wk₂ ha hb) (M.endVar hb)) (d := p)
    (by simpa [Exp.subst] using hp)
  simpa [Exp.subst, Tm.trans] using this

theorem at_end (ha : P Γ a A) (hb : P Γ b A) (hp : P Γ p (.id A a b))
    (hu : P (pathCtx Γ A a) u X.wk.wk) : P Γ (u.subst (inst₂ b p)) X := by
  have := M.subst hu (M.sub_cons (M.sub_cons (M.sub_id (M.ctx ha)) (M.ty ha) (a := b)
    (by rwa [A.subst_var])) (M.pathTy ha) (a := p) (by
      simpa [Exp.subst] using hp)) (M.ctx ha)
  simpa using this

theorem map (ha : P Γ a A) (hb : P Γ b A) (hp : P Γ p (.id A a b))
    (hu : P (pathCtx Γ A a) u X.wk.wk) : P Γ (Tm.map X u a b p)
      (.id X (u.subst (inst₂ a (.refl a))) (u.subst (inst₂ b p))) := by
  have h₀ := M.at_end ha ha (M.refl ha) hu
  have := M.J ha hb hp (M.ty_id (M.wk₂ h₀ ha) hu) (d := .refl (u.subst (inst₂ a (.refl a))))
    (by simpa [Exp.subst] using M.refl h₀)
  simpa [Exp.subst, Tm.map] using this

/-! ## Transport back and forth -/

section Transport

variable (hC : Q (A :: Γ) C)
include hC

theorem ty_wkUnder₂ (ha : P Γ a A) (hY : P Γ b Y) :
    Q (A.wk.wk :: pathCtx Γ Y b) C.wkUnder.wkUnder :=
  M.ty_wkUnder (M.ty_wkUnder hC (M.ty ha) (M.ty hY)) (M.ty_wk (M.ty ha) (M.ty hY)) (M.pathTy hY)

theorem transportBack (ha : P Γ a A) (hb : P Γ b A) (hp : P Γ p (.id A a b))
    (hn : P Γ n (C.subst (inst b))) : P Γ (Tm.transportBack A C a b p n) (C.subst (inst a)) :=
  M.transport hC hb ha (M.symm ha hb hp) hn

theorem transportMap (ha : P Γ a A) (hb : P Γ b A) (hp : P Γ p (.id A a b))
    (hn : P Γ n (C.subst (inst a))) (hn' : P Γ n' (C.subst (inst a)))
    (hr : P Γ r (.id (C.subst (inst a)) n n')) : P Γ (Tm.transportMap C a b p n n' r)
      (.id (C.subst (inst b)) (Tm.transport C a b p n) (Tm.transport C a b p n')) := by
  have hu : P (pathCtx Γ (C.subst (inst a)) n)
      (Tm.transport C.wkUnder.wkUnder a.wk.wk b.wk.wk p.wk.wk (.var 1))
      (C.subst (inst b)).wk.wk := by
    have := M.transport (M.ty_wkUnder₂ hC ha hn) (M.wk₂ ha hn) (M.wk₂ hb hn) (M.wk₂ hp hn)
      (z := .var 1) (by rw [wkUnder_inst, wkUnder_inst]; exact M.endVar hn)
    rwa [wkUnder_inst, wkUnder_inst] at this
  have := M.map hn hn' hr hu
  simp only [Derivable.transport_subst, wkUnder_lift_inst₂, Exp.wk_wk_inst₂, Exp.subst,
    inst₂_one] at this
  exact this

theorem transportRefl (ha : P Γ a A) (hm : P Γ m (C.subst (inst a))) :
    P Γ (.jBeta C.wk a m) (.id (C.subst (inst a)) (Tm.transport C a a (.refl a) m) m) := by
  have := M.jBeta ha (M.ty_wk hC (M.pathTy ha)) (d := m) (by rwa [Exp.wk_inst₂])
  rwa [Exp.wk_inst₂] at this

theorem sectionAlong (ht : P (A :: Γ) t C) (ha : P Γ a A) (hb : P Γ b A) (hp : P Γ p (.id A a b)) :
    P Γ (Tm.sectionAlong C t a b p) (.id (C.subst (inst b))
      (Tm.transport C a b p (t.subst (inst a))) (t.subst (inst b))) := by
  have h₀ : P Γ (t.subst (inst a)) (C.subst (inst a)) :=
    M.subst ht (M.sub_cons (M.sub_id (M.ctx ha)) (M.ty ha) (by rwa [A.subst_var])) (M.ctx ha)
  have hv := M.transport (M.ty_wkUnder₂ hC ha ha) (M.wk₂ ha ha) (M.endVar ha) (M.pathVar ha)
    (z := (t.subst (inst a)).wk.wk) (by rw [wkUnder_inst, wkUnder_inst]; exact M.wk₂ h₀ ha)
  rw [wkUnder_end] at hv
  have := M.J ha hb hp (M.ty_id hv (M.wk ht (M.pathTy ha)))
    (d := .jBeta C.wk a (t.subst (inst a))) (by
      simpa only [Exp.subst, Derivable.transport_subst, wkUnder_lift_inst₂, Exp.wk_wk_inst₂,
        C.wk_inst₂, t.wk_inst₂, inst₂_one, inst₂_zero] using M.transportRefl hC ha h₀)
  simp only [Exp.subst, Derivable.transport_subst, wkUnder_lift_inst₂, Exp.wk_wk_inst₂,
    C.wk_inst₂, t.wk_inst₂, inst₂_one, inst₂_zero] at this
  exact this

theorem backForthRefl (ha : P Γ a A) (hm : P Γ m (C.subst (inst a))) :
    P Γ (Tm.backForthRefl A C a m) (.id (C.subst (inst a))
      (Tm.transportBack A C a a (.refl a) (Tm.transport C a a (.refl a) m)) m) := by
  have hr := M.refl ha
  have hs := M.symm ha ha hr
  have ht := M.transport hC ha ha hr hm
  have h₁ := M.transportRefl hC ha hm
  have k : P Γ (.jBeta (.id A.wk.wk (.var 1) a.wk.wk) a (.refl a))
      (.id (.id A a a) (Tm.symm A a a (.refl a)) (.refl a)) := by
    have := M.jBeta ha (M.ty_id (M.endVar ha) (M.wk₂ ha ha)) (d := .refl a) (by
      simpa only [Exp.subst, Exp.wk_wk_inst₂, inst₂_one] using hr)
    simp only [Exp.subst, Exp.wk_wk_inst₂, inst₂_one] at this
    exact this
  have hu : P (pathCtx Γ (.id A a a) (Tm.symm A a a (.refl a)))
      (Tm.transport C.wkUnder.wkUnder a.wk.wk a.wk.wk (.var 1) m.wk.wk)
        (C.subst (inst a)).wk.wk := by
    have := M.transport (M.ty_wkUnder₂ hC ha hs) (M.wk₂ ha hs) (M.wk₂ ha hs) (M.endVar hs)
      (z := m.wk.wk) (by rw [wkUnder_inst, wkUnder_inst]; exact M.wk₂ hm hs)
    rwa [wkUnder_inst, wkUnder_inst] at this
  have h₂ := M.map hs hr k hu
  simp only [Derivable.transport_subst, wkUnder_lift_inst₂, Exp.wk_wk_inst₂, Exp.subst,
    inst₂_one] at h₂
  exact M.trans (M.transportBack hC ha ha hr ht) (M.transportBack hC ha ha hr hm) hm
    (M.transportMap hC ha ha hs ht hm h₁)
    (M.trans (M.transportBack hC ha ha hr hm) ht hm h₂ h₁)

theorem backForth (ha : P Γ a A) (hb : P Γ b A) (hp : P Γ p (.id A a b))
    (hm : P Γ m (C.subst (inst a))) : P Γ (Tm.backForth A C a b p m)
      (.id (C.subst (inst a)) (Tm.transportBack A C a b p (Tm.transport C a b p m)) m) := by
  have hC' := M.ty_wkUnder₂ hC ha ha
  have hm' := M.wk₂ hm ha
  have h₁ := M.transport hC' (M.wk₂ ha ha) (M.endVar ha) (M.pathVar ha) (z := m.wk.wk)
    (by rw [wkUnder_inst, wkUnder_inst]; exact hm')
  have h₂ := M.transportBack hC' (M.wk₂ ha ha) (M.endVar ha) (M.pathVar ha) h₁
  rw [wkUnder_inst, wkUnder_inst] at h₂
  have := M.J ha hb hp (M.ty_id h₂ hm') (d := Tm.backForthRefl A C a m) (by
    simpa only [Exp.subst, Tm.transportBack, Tm.symm_subst, Derivable.transport_subst,
      wkUnder_lift_inst₂, Exp.wk_wk_inst₂, inst₂_one, inst₂_zero] using M.backForthRefl hC ha hm)
  simp only [Exp.subst, Tm.transportBack, Tm.symm_subst, Derivable.transport_subst,
      wkUnder_lift_inst₂, Exp.wk_wk_inst₂, inst₂_one, inst₂_zero] at this
  exact this

end Transport

/-! ## A section of a family over the pairs -/

section Split

variable (hA : Q Γ A) (hB : Q (A :: Γ) B)
include hA hB

theorem pairVars : P (B :: A :: Γ) (Tm.pairVars B) (Exp.sig A B).wk.wk :=
  M.pair (M.ty_wkUnder (M.ty_wkUnder hB hA hA) (M.ty_wk hA hA) hB) (M.var_one hA hB)
    (by rw [wkUnder_end]; exact M.var_zero hB)

theorem ty_atPair (hC : Q (.sig A B :: Γ) C) : Q (B :: A :: Γ) (C.atPair B) := by
  refine M.ty_subst hC (M.sub_cons (M.shift₂ hA hB) (M.ty_sig hA hB) ?_) (M.ctx_cons hB)
  rw [subst_shift₂]; exact M.pairVars hA hB

/-- A section over the pairs, at the pair of two variables. -/
theorem atPair (hz : P (.sig A B :: Γ) z C) : P (B :: A :: Γ) (z.atPair B) (C.atPair B) := by
  refine M.subst hz (M.sub_cons (M.shift₂ hA hB) (M.ty_sig hA hB) ?_) (M.ctx_cons hB)
  rw [subst_shift₂]; exact M.pairVars hA hB

theorem eta (hs : P Γ s (.sig A B)) : P Γ (Tm.eta B s) (.sig A B) :=
  M.pair hB (M.fst hA hB hs) (M.snd hA hB hs)

variable (hC : Q (.sig A B :: Γ) C) (hc : P (B :: A :: Γ) c (C.atPair B))
include hc

theorem splitCaseAt (ha : P Γ a A) (hb : P Γ b (B.subst (inst a))) :
    P Γ (Tm.at₂ c a b) (C.subst (inst (.pair B a b))) := by
  have := M.subst hc (M.sub_cons (M.sub_cons (M.sub_id (M.ty_ctx hA)) hA
    (by rwa [A.subst_var])) hB hb) (M.ty_ctx hA)
  rwa [C.atPair_inst₂] at this

theorem splitAt (hs : P Γ s (.sig A B)) :
    P Γ (Tm.at₂ c (.fst s) (.snd s)) (C.subst (inst (Tm.eta B s))) :=
  M.splitCaseAt hA hB hc (M.fst hA hB hs) (M.snd hA hB hs)

/-- The case, with one more variable below its two variables. -/
theorem splitCaseWk (hX : Q Γ X) : P (B.wkUnder :: A.wk :: X :: Γ) c.wkCase
    (C.wkUnder.atPair B.wkUnder) := by
  have h₁ := M.shift₁ hX
  have hA' := M.ty_wk hA hX
  have hB' := M.ty_wkUnder hB hA hX
  have h₂ := M.subst hc (M.lift (M.lift h₁ hA (M.ctx_cons hX)) hB (by
    rw [← Exp.ren_eq_subst]; exact M.ctx_cons hA'))
    (by
      rw [← Exp.ren_eq_subst, Exp.lift_var_comp, ← Exp.ren_eq_subst]
      exact M.ctx_cons hB')
  simp only [Exp.lift_var_comp, ← Exp.ren_eq_subst] at h₂
  rwa [C.atPair_ren] at h₂

include hC

/-- **The derived elimination rule.** -/
theorem splitVal (hs : P Γ s (.sig A B)) : P Γ (Tm.splitVal A B C c s) (C.subst (inst s)) :=
  M.transport hC (M.eta hA hB hs) hs (M.pairEta hA hB hs) (M.splitAt hA hB hc hs)

theorem splitVar : P (.sig A B :: Γ) (Tm.splitVar A B C c) C := by
  have hZ := M.ty_sig hA hB
  have := M.splitVal (M.ty_wk hA hZ) (M.ty_wkUnder hB hA hZ) (M.ty_wkUnder hC hZ hZ)
    (M.splitCaseWk hA hB hc hZ) (M.var_zero hZ)
  rwa [wkUnder_inst_zero] at this

theorem splitEta (hs : P Γ s (.sig A B)) : P Γ (Tm.splitEta A B C c s)
    (.id (C.subst (inst (Tm.eta B s))) (Tm.splitVal A B C c (Tm.eta B s))
      (Tm.at₂ c (.fst s) (.snd s))) := by
  have hw := M.eta hA hB hs
  have he := M.pairEta hA hB hs
  have hm := M.splitVal hA hB hC hc hw
  have hv := M.splitAt hA hB hc hs
  have hn := M.transport hC hw hs he hm
  have hn' := M.splitVal hA hB hC hc hs
  have ha := M.sectionAlong hC (M.splitVar hA hB hC hc) hw hs he
  rw [Tm.splitVar_inst, Tm.splitVar_inst] at ha
  have hb := M.transportBack hC hw hs he hn
  have hb' := M.transportBack hC hw hs he hn'
  exact M.trans hm hb hv (M.symm hb hm (M.backForth hC hw hs he hm)) (M.trans hb hb' hv
    (M.transportMap hC hs hw (M.symm hw hs he) hn hn' ha) (M.backForth hC hw hs he hv))

end Split

section ToPair

variable (hB : Q (A :: Γ) B) (hD : Q (B :: A :: Γ) D) (ha : P Γ a A)
include hB hD ha

theorem ty_at_snd : Q (B.subst (inst a) :: Γ) (D.subst (DependentPath.lift (inst a))) :=
  M.ty_subst hD (M.lift (M.sub_cons (M.sub_id (M.ctx ha)) (M.ty ha) (by rwa [A.subst_var])) hB
    (M.ctx ha)) (M.ctx_cons (M.ty_inst hB ha))

theorem ty_alongFst (hz : P Γ b (B.subst (inst a))) : Q (pathCtx Γ A a) (D.alongFst B a b) := by
  have hB' := M.ty_wkUnder₂ hB ha ha
  exact M.ty_subst hD (M.sub_cons (M.sub_cons (M.shift₂ (M.ty ha) (M.pathTy ha)) (M.ty ha)
    (a := .var 1) (by rw [subst_shift₂]; exact M.endVar ha)) hB
      (by
        rw [subst_cons_shift₂]
        exact M.transport hB' (M.wk₂ ha ha) (M.endVar ha) (M.pathVar ha)
          (by rw [wkUnder_inst, wkUnder_inst]; exact M.wk₂ hz ha))) (M.ctx_path ha)

theorem toPair (hb : P Γ b (B.subst (inst a)))
    (hd : P Γ d (D.subst (inst₂ (.fst (.pair B a b)) (.snd (.pair B a b))))) :
    P Γ (Tm.toPair B D a b d) (D.subst (inst₂ a b)) := by
  have hA := M.ty ha
  have hp := M.pair hB ha hb
  have hx := M.fst hA hB hp
  have hy := M.snd hA hB hp
  have h₁ := M.transport hB hx hx (M.refl hx) hy
  have h₂ := M.transport hB hx ha (M.fstBeta hB ha hb) hy
  have e : ∀ x y : Tm S,
      (D.subst (DependentPath.lift (inst x))).subst (inst y) = D.subst (inst₂ x y) :=
    fun x y => lift_subst_inst _ _ _
  have d₁ := M.transport (M.ty_at_snd hB hD hx) hy h₁
    (M.symm h₁ hy (M.transportRefl hB hx hy)) (by rw [e]; exact hd)
  rw [e] at d₁
  have d₂ := M.J hx ha (M.fstBeta hB ha hb) (M.ty_alongFst hB hD hx hy) (by
    rw [D.alongFst_inst₂]; exact d₁)
  rw [D.alongFst_inst₂] at d₂
  have := M.transport (M.ty_at_snd hB hD ha) h₂ hb (M.sndBeta hB ha hb) (by rw [e]; exact d₂)
  rwa [e] at this

end ToPair

/-- **The derived elimination rule computes at a pair.** -/
theorem splitBetaVal (hA : Q Γ A) (hB : Q (A :: Γ) B) (hC : Q (.sig A B :: Γ) C)
    (hc : P (B :: A :: Γ) c (C.atPair B)) (ha : P Γ a A) (hb : P Γ b (B.subst (inst a))) :
    P Γ (Tm.splitBetaVal A B C c a b) (.id (C.subst (inst (.pair B a b)))
      (Tm.splitVal A B C c (.pair B a b)) (Tm.at₂ c a b)) := by
  have hD : Q (B :: A :: Γ) (Tm.splitBetaTy A B C c) :=
    M.ty_id (M.atPair hA hB (M.splitVar hA hB hC hc)) hc
  have := M.toPair hB hD ha hb (d := Tm.splitEta A B C c (.pair B a b)) (by
    rw [Tm.splitBetaTy_inst₂]; exact M.splitEta hA hB hC hc (M.pair hB ha hb))
  rwa [Tm.splitBetaTy_inst₂] at this

end PairRules

/-- Derivable types and terms. -/
theorem PairRules.derivable (R : Relations G) :
    PairRules R (fun Γ (A : Ty S) => Derivable R (.ty Γ A))
    (fun Γ a A => Derivable R (.tm Γ a A)) (SubOk R) where
  ty_ok h := h
  ty h := h.regular.2
  ty_id ha hb := .id ha.regular.2 ha hb
  ty_sig := .sig
  ty_subst h hτ hΔ := h.subStable _ _ hΔ hτ
  subst h hτ hΔ := h.subStable _ _ hΔ hτ
  sub_id := .id
  sub_cons h _ ha := h.cons ha
  sub_wk h hD i T l := by
    have := (h i T l).wk_tm (hD.ctx_of_ty.cons hD)
    rwa [Exp.wk, Exp.wk, Exp.ren_subst] at this
  var_zero h := .var (h.ctx_of_ty.cons h) .zero
  refl h := .refl h.regular.2 h
  J ha hb hp hC hd := .J ha.regular.2 ha hb hp hC hd
  jBeta ha hC hd := .jBeta ha.regular.2 ha hC hd
  pair hB ha hb := .pair ha.regular.2 hB ha hb
  fst := .fst
  snd := .snd
  fstBeta hB ha hb := .fstBeta ha.regular.2 hB ha hb
  sndBeta hB ha hb := .sndBeta ha.regular.2 hB ha hb
  pairEta := .pairEta

end ComputationalPaths.DependentPath
