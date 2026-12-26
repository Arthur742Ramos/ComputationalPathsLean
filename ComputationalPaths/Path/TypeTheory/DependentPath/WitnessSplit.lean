/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.SplitTyping
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessTriangle

/-!
# The elimination rule of pairs respects witnesses

* `witnessPairRules`: the rules for paths and pairs respect witnesses, so the derived elimination
  rule does too (`PairRules.lean`).
* `TmOk.split`: the elimination rule respects witnesses.  Its witness is that of the derived rule,
  moved back along the path between the two.
* `TmOk.splitBeta`: its computation respects witnesses.  It is connected to a composite of two paths
  that do (`Derivable.splitStep`).
-/

namespace ComputationalPaths.DependentPath

attribute [local irreducible] World.path

open TypedPath Judgement LiveWorld
open World hiding Hom
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ Δ' : LiveWorld S R} {Γ Γ' : Ctx S} {A B C D : Ty S} {a b c q s t t' : Tm S}
variable {τ : Nat → Tm S}

/-! ## Substitutions -/

namespace SubstOk

theorem id : SubstOk R Γ Γ .var := ⟨fun e => e, fun _ _ _ _ => rfl⟩

theorem cons (h : SubstOk R Γ Γ' τ) (hA : TyOk R Γ' A) (ha : TmOk R Γ a (A.subst τ))
    (ta : Derivable R (.tm Γ a (A.subst τ))) : SubstOk R Γ (A :: Γ') (DependentPath.cons a τ) := by
  constructor
  · intro Δ σ w e
    have p := ha.point ta e
    have : WEnv (A :: Γ') Δ _ _ := WEnv.cons (h.env e) hA (t := a.subst σ) (x := wit a Δ σ w)
      ⟨subst_thenSub A τ σ ▸ p.has, form_subst A τ ▸ p.is, (fits_subst h e).1 p.fits⟩
    rwa [thenSub_cons, show (fun i => wit (DependentPath.cons a τ i) Δ σ w) =
      DependentPath.cons (wit a Δ σ w) fun i => wit (τ i) Δ σ w by funext i; cases i <;> rfl]
  · intro Δ σ w e i
    cases i with
    | zero => exact ha.natural e
    | succ i => exact h.natural e i

theorem after_wk (h : SubstOk R Γ Γ' τ) (D : Ty S) : SubstOk R (D :: Γ) Γ' fun i => (τ i).wk := by
  constructor
  · intro Δ σ w e
    have : WEnv Γ' Δ _ _ := h.env ((SubstOk.wk D).env e)
    have e₁ : thenSub τ (thenSub (fun i => Exp.var (i + 1)) σ) = thenSub (fun i => (τ i).wk) σ :=
      funext fun i => (Exp.subst_ren (τ i) Nat.succ σ).symm
    have e₂ : (fun i => wit (τ i) Δ (thenSub (fun i => Exp.var (i + 1)) σ)
        fun i => wit (.var (i + 1)) Δ σ w) = fun i => wit (τ i).wk Δ σ w :=
      funext fun i => (sem_ren (τ i) Nat.succ Δ σ w).symm
    rwa [e₁, e₂] at this
  · intro Δ σ w e i Δ' θ
    have := h.natural ((SubstOk.wk D).env e) i θ
    refine (sem_ren _ _ _ _ _).trans (this.trans (congrArg (W.res θ) ?_))
    exact (sem_ren (τ i) Nat.succ Δ σ w).symm

end SubstOk

/-! ## The derived rule -/

/-- `A` is a type and respects witnesses. -/
abbrev TyGood (R : Relations G) (Γ : Ctx S) (A : Ty S) : Prop :=
  Derivable R (.ty Γ A) ∧ TyOk R Γ A

/-- `a` is a term of type `A` and respects witnesses. -/
abbrev TmGood (R : Relations G) (Γ : Ctx S) (a : Tm S) (A : Ty S) : Prop :=
  Derivable R (.tm Γ a A) ∧ TyOk R Γ A ∧ TmOk R Γ a A

/-- **The rules for paths and pairs respect witnesses.** -/
theorem witnessPairRules (R : Relations G) (hS : S.Triangle) :
    PairRules R (TyGood (S := S) R) (TmGood R)
      (fun Γ Δ τ => SubOk R Γ Δ τ ∧ SubstOk R Δ Γ τ) := by
  have M := PairRules.derivable (S := S) R
  have inst : ∀ {Γ : Ctx S} {A B : Ty S} {a : Tm S}, TyOk R (A :: Γ) B → TmGood R Γ a A →
      TyOk R Γ (B.subst (inst a)) := fun hB ha => hB.subst (.inst ha.2.1 ha.2.2 ha.1)
  have rfl' : ∀ {Γ : Ctx S} {A : Ty S} {a : Tm S}, TmGood R Γ a A →
      TmGood R Γ (.refl a) (.id A a a) := fun ha =>
    ⟨M.refl ha.1, .id ha.2.1 ha.2.2 ha.2.2, .refl ha.2.2 ha.1⟩
  have inst₂ : ∀ {Γ : Ctx S} {A C : Ty S} {a b p : Tm S}, TmGood R Γ a A → TmGood R Γ b A →
      TmGood R Γ p (.id A a b) → TyGood R (pathCtx Γ A a) C → TyOk R Γ (C.subst (inst₂ b p)) :=
    fun ha hb hp hC => hC.2.subst (.inst₂ ha.2.1 ha.2.2 ha.1 hb.2.2 hp.2.2 hp.1)
  have hJ : ∀ {Γ : Ctx S} {A C : Ty S} {a b d p : Tm S}, TmGood R Γ a A → TmGood R Γ b A →
      TmGood R Γ p (.id A a b) → TyGood R (pathCtx Γ A a) C →
        TmGood R Γ d (C.subst (DependentPath.inst₂ a (.refl a))) →
          TmGood R Γ (.J C a d b p) (C.subst (DependentPath.inst₂ b p)) :=
    fun ha hb hp hC hd => ⟨M.J ha.1 hb.1 hp.1 hC.1 hd.1, inst₂ ha hb hp hC,
      .J ⟨ha.2.1, ha.2.2, ha.1, hb.2.2, hp.2.2, hp.1, hC.2, hC.1, hd.2.2, hd.1⟩⟩
  have hT : ∀ {Γ : Ctx S} {A B : Ty S} {a b p z : Tm S}, TyGood R (A :: Γ) B → TmGood R Γ a A →
      TmGood R Γ b A → TmGood R Γ p (.id A a b) →
        TmGood R Γ z (B.subst (DependentPath.inst a)) →
          TmGood R Γ (Tm.transport B a b p z) (B.subst (DependentPath.inst b)) :=
    fun {Γ A B a b p z} hB ha hb hp hz => by
      have := hJ ha hb hp (C := B.wk) ⟨M.ty_wk hB.1 (M.pathTy ha.1), hB.2.wk _⟩ (d := z)
        (by rwa [Exp.wk_inst₂])
      rwa [Exp.wk_inst₂] at this
  exact {
    ty_ok := fun h => h.1
    ty := fun h => ⟨h.1.regular.2, h.2.1⟩
    ty_id := fun ha hb => ⟨M.ty_id ha.1 hb.1, .id ha.2.1 ha.2.2 hb.2.2⟩
    ty_sig := fun hA hB => ⟨M.ty_sig hA.1 hB.1, .sig hA.2 hB.2⟩
    ty_subst := fun h hτ hΔ => ⟨M.ty_subst h.1 hτ.1 hΔ, h.2.subst hτ.2⟩
    subst := fun h hτ hΔ => ⟨M.subst h.1 hτ.1 hΔ, h.2.1.subst hτ.2, h.2.2.subst hτ.2⟩
    sub_id := fun h => ⟨M.sub_id h, .id⟩
    sub_cons := fun h hA ha => ⟨M.sub_cons h.1 hA.1 ha.1, h.2.cons hA.2 ha.2.2 ha.1⟩
    sub_wk := fun h hD => ⟨M.sub_wk h.1 hD.1, h.2.after_wk _⟩
    var_zero := fun h => ⟨M.var_zero h.1, h.2.wk _, .var .zero⟩
    refl := rfl'
    J := hJ
    jBeta := fun ha hC hd => by
      have hr := rfl' ha
      have H : JData R _ _ _ _ _ _ _ :=
        ⟨ha.2.1, ha.2.2, ha.1, ha.2.2, hr.2.2, hr.1, hC.2, hC.1, hd.2.2, hd.1⟩
      exact ⟨M.jBeta ha.1 hC.1 hd.1, .id hd.2.1 (.J H) hd.2.2, .jBeta H⟩
    pair := fun hB ha hb => ⟨M.pair hB.1 ha.1 hb.1, .sig ha.2.1 hB.2,
      .pair ⟨ha.2.1, hB.2, hB.1, ha.2.2, ha.1, hb.2.2, hb.1⟩⟩
    fst := fun hA hB hs => ⟨M.fst hA.1 hB.1 hs.1, hA.2, .fst hs.2.2⟩
    snd := fun hA hB hs => ⟨M.snd hA.1 hB.1 hs.1, inst hB.2 ⟨M.fst hA.1 hB.1 hs.1, hA.2,
      .fst hs.2.2⟩, .snd hs.2.2 hA.2 (M.fst hA.1 hB.1 hs.1)⟩
    fstBeta := fun hB ha hb => by
      have H : PairData R _ _ _ _ _ := ⟨ha.2.1, hB.2, hB.1, ha.2.2, ha.1, hb.2.2, hb.1⟩
      exact ⟨M.fstBeta hB.1 ha.1 hb.1, .id ha.2.1 (.fst (.pair H)) ha.2.2, .fstBeta H⟩
    sndBeta := fun {Γ A B a b} hB ha hb => by
      have H : PairData R _ _ _ _ _ := ⟨ha.2.1, hB.2, hB.1, ha.2.2, ha.1, hb.2.2, hb.1⟩
      have hx : TmGood R Γ (.fst (.pair B a b)) A :=
        ⟨M.fst ha.1.regular.2 hB.1 (M.pair hB.1 ha.1 hb.1), ha.2.1, .fst (.pair H)⟩
      have hy : TmGood R Γ (.snd (.pair B a b))
          (B.subst (DependentPath.inst (.fst (.pair B a b)))) :=
        ⟨M.snd ha.1.regular.2 hB.1 (M.pair hB.1 ha.1 hb.1), inst hB.2 hx,
          .snd (.pair H) ha.2.1 hx.1⟩
      have hf : TmGood R Γ (.fstBeta B a b) _ :=
        ⟨M.fstBeta hB.1 ha.1 hb.1, .id ha.2.1 hx.2.2 ha.2.2, .fstBeta H⟩
      exact ⟨M.sndBeta hB.1 ha.1 hb.1, .id hb.2.1 (hT hB hx ha hf hy).2.2 hb.2.2, .sndBeta H⟩
    pairEta := fun {Γ A B s} hA hB hs => by
      have hx : TmGood R Γ (.fst s) A := ⟨M.fst hA.1 hB.1 hs.1, hA.2, .fst hs.2.2⟩
      have hy : TmOk R Γ (.snd s) (B.subst (DependentPath.inst (.fst s))) :=
        .snd hs.2.2 hA.2 hx.1
      have he : TmGood R Γ (Tm.eta B s) (.sig A B) :=
        ⟨M.pair hB.1 hx.1 (M.snd hA.1 hB.1 hs.1), hs.2.1,
          .pair ⟨hA.2, hB.2, hB.1, hx.2.2, hx.1, hy, M.snd hA.1 hB.1 hs.1⟩⟩
      exact ⟨M.pairEta hA.1 hB.1 hs.1, .id hs.2.1 he.2.2 hs.2.2,
        .pairEta hS hA.2 hA.1 hB.2 hB.1 hs.2.2 hs.1⟩ }

/-! ## Witnesses that are moved back along a path -/

section Back

variable (tq : Derivable R (.tm Γ q (.id A t' t))) (hA : TyOk R Γ A) (ht : TmOk R Γ t A)
  (hw : ∀ {Δ : LiveWorld S R} {σ : Nat → Tm S} {w : Nat → W Δ}, WEnv Γ Δ σ w →
    wit t' Δ σ w = bwd Δ (t'.subst σ) (t.subst σ) (q.subst σ) (wit t Δ σ w))
include tq ht hw

/-- The path moves the witness. -/
theorem moves_of_bwd {Δ : LiveWorld S R} {σ : Nat → Tm S} {w : Nat → W Δ} (e : WEnv Γ Δ σ w) :
    Moves Δ (.var 1) (t'.subst σ) (t.subst σ) (q.subst σ) (wit t' Δ σ w) (wit t Δ σ w) ∧
      Is (form A) (t'.subst σ) (wit t' Δ σ w) := by
  have hq : Δ.Has (q.subst σ) (.id (A.subst σ) (t'.subst σ) (t.subst σ)) := e.tm tq
  obtain ⟨x, H, i⟩ := exists_bwd hq (y := wit t Δ σ w) (by rw [form_subst]; exact ht.is e)
  rw [hw e, bwd, H.trI_eq]
  exact ⟨H, by rwa [form_subst] at i⟩

include hA in
/-- A term whose witness is moved back from that of a second term, along a path between them,
respects witnesses if the second term does. -/
theorem TmOk.of_bwd : TmOk R Γ t' A := by
  have key := fun {Δ : LiveWorld S R} {σ : Nat → Tm S} {w : Nat → W Δ} (e : WEnv Γ Δ σ w) =>
    moves_of_bwd tq ht hw e
  refine ⟨fun e => (key e).2, fun e => ?_, fun {Δ σ w} e Δ' θ => ?_⟩
  · exact ((key e).1.fits_iff' hA e (e.tm tq)).2 (ht.fits e)
  · have H := (key e).1.res θ
    have H' := (key (e.res θ)).1
    rw [ht.natural e θ, ← subst_thenSub, ← subst_thenSub, ← subst_thenSub] at H'
    exact H'.left_unique H

end Back

/-! ## The elimination rule -/

theorem wit_split (A B C : Ty S) (c : Tm S) {σ : Nat → Tm S} {w : Nat → W Δ}
    (hs : Natural s Δ σ w) : wit (.split A B C c s) Δ σ w =
      bwd Δ ((Exp.split A B C c s).subst σ) ((Tm.splitVal A B C c s).subst σ)
        ((Tm.splitPath A B C c s).subst σ) (wit (Tm.splitVal A B C c s) Δ σ w) := by
  have e : wit (Tm.at₂ c (.fst s) (.snd s)) Δ σ w = wit c Δ
      (cons (.snd (s.subst σ)) (cons (.fst (s.subst σ)) σ))
        (cons (W.snd (wit s Δ σ w)) (cons (W.fst (wit s Δ σ w)) w)) := by
    have : ∀ i, Natural (inst₂ (.fst s) (.snd s) i) Δ σ w := by
      rintro (_ | _ | i)
      · exact fun θ => (congrArg W.snd (hs θ)).trans (W.res_snd θ _).symm
      · exact fun θ => (congrArg W.fst (hs θ)).trans (W.res_fst θ _).symm
      · exact fun _ => rfl
    rw [wit_subst c this, thenSub_inst₂, wit_inst₂]; rfl
  have e' : wit (Tm.splitVal A B C c s) Δ σ w = witJ Δ (C.subst (lift σ)).wk
      (Tm.eta (B.subst (lift σ)) (s.subst σ)) (Tm.at₂ (c.subst (lift (lift σ)))
        (.fst (s.subst σ)) (.snd (s.subst σ))) (s.subst σ)
          (.pairEta (A.subst σ) (B.subst (lift σ)) (s.subst σ))
            (wit (Tm.at₂ c (.fst s) (.snd s)) Δ σ w) := by
    change witJ Δ (C.wk.subst (lift (lift σ))) _ ((c.subst _).subst σ) _ _ _ = _
    rw [wk_subst_lift, Tm.subst_inst₂]; rfl
  rw [e', e, Tm.splitVal_subst, Tm.splitPath_subst]
  rfl

section Split

variable (hP : S.Split) (hS : S.Triangle) (hA : TyGood R Γ A) (hB : TyGood R (A :: Γ) B)
  (hC : TyGood R (.sig A B :: Γ) C) (hc : TmGood R (B :: A :: Γ) c (C.atPair B))
include hP hS hA hB hC hc

/-- The value of the elimination rule moves along the path to the derived rule. -/
theorem moves_splitPath (hs : TmGood R Γ s (.sig A B)) {Δ : LiveWorld S R} {σ : Nat → Tm S}
    {w : Nat → W Δ} (e : WEnv Γ Δ σ w) :
    Moves Δ (.var 1) ((Exp.split A B C c s).subst σ) ((Tm.splitVal A B C c s).subst σ)
      ((Tm.splitPath A B C c s).subst σ) (wit (.split A B C c s) Δ σ w)
        (wit (Tm.splitVal A B C c s) Δ σ w) ∧
      Is (form (C.subst (inst s))) ((Exp.split A B C c s).subst σ)
        (wit (.split A B C c s) Δ σ w) := by
  have hV := (witnessPairRules R hS).splitVal hA hB hC hc hs
  exact moves_of_bwd (.splitPath hP hA.1 hB.1 hC.1 hc.1 hs.1) hV.2.2
    (fun e => wit_split A B C c (hs.2.2.natural e)) e

/-- **The elimination rule respects witnesses.** -/
theorem TmOk.split (hs : TmGood R Γ s (.sig A B)) :
    TmOk R Γ (.split A B C c s) (C.subst (inst s)) := by
  have hV := (witnessPairRules R hS).splitVal hA hB hC hc hs
  exact .of_bwd (.splitPath hP hA.1 hB.1 hC.1 hc.1 hs.1) hV.2.1 hV.2.2
    fun e => wit_split A B C c (hs.2.2.natural e)

/-- **The computation of the elimination rule respects witnesses.** -/
theorem TmOk.splitBeta (ha : TmGood R Γ a A) (hb : TmGood R Γ b (B.subst (inst a))) :
    TmOk R Γ (.splitBeta A B C c a b) (.id (C.subst (inst (.pair B a b)))
      (.split A B C c (.pair B a b)) (Tm.at₂ c a b)) := by
  have M := witnessPairRules R hS
  have hW := M.splitBetaVal hA hB hC hc ha hb
  have hp := M.pair hB ha hb
  refine .path (fun _ _ _ => rfl) fun {Δ σ w} e => ?_
  obtain ⟨m, i⟩ := moves_splitPath hP hS hA hB hC hc hp e
  rw [← form_subst _ σ] at i
  have hx : Δ.Has _ _ := e.tm (Derivable.split hP hA.1 hB.1 hC.1 hc.1 hp.1)
  have m' := m.trans hx i (hW.2.2.fits e)
  refine m'.congr ⟨(Tm.splitStep A B C c a b).subst σ, ?_⟩ i
  have hq := e.tm (Derivable.splitStep hP hA.1 hB.1 hC.1 hc.1 ha.1 hb.1)
  rw [Tm.splitRound] at hq
  simp only [Exp.subst, Tm.trans_subst] at hq
  exact hq

end Split

end ComputationalPaths.DependentPath
