/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.EtaValue
import ComputationalPaths.Path.TypeTheory.DependentPath.SoundRules

/-!
# The eta rule and the triangle rule respect the values

Let `s : sig A B`.  The value of the eta step `pair (fst s) (snd s) = s` is given by a property:
with it the triangle rule holds (`IsEta`).  Here the assumptions of `EtaValue.lean` are checked for
the terms of the calculus, so this value exists, is right for its type, and commutes with
restriction (`TmSound.pairEta`).

The triangle rule is a path between two paths, `obsEta` and `obsBeta`.  Moved along it, the value of
the first becomes that of the second, because identity types are sets at the level of values
(`Code.Rt.id_const`).  So the triangle rule has a constant value (`TmSound.triangle`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

theorem Code.id_congr {T T' : Code c} {a a' b b' : Tm S} {x x' y y' : Value c} (e₁ : T = T')
    (e₂ : a = a') (e₃ : b = b') (e₄ : x = x') (e₅ : y = y') :
    Code.id T a b x y = .id T' a' b' x' y' := by rw [e₁, e₂, e₃, e₄, e₅]

/-- A square whose two sides are constant is a constant link between them. -/
theorem Value.square_const {T : Code c} (hT : T.Good) {t : Tm S} {Z : Value c.sq.sq}
    (hZ : ((T.res c.pr).res c.sq.pr).Rt _ (.id _) t Z) {V : Bool → Value c}
    (h : ∀ i, Z.res (c.sq.side i) = (V i).res c.pr) :
    Z.res (c.first false) = Z.res (c.first true) := by
  have e : Z = (Z.res (c.first false)).res c.pr.sq := by
    have k : ∀ i, Z.res (c.sq.side i) =
        ((Z.res (c.first false)).res c.pr.sq).res (c.sq.side i) := fun i => by
      rw [Value.res_res, Stage.side_comp, ← Value.res_res, ← Value.side_side, h i,
        Value.pr_side]
    have g := (hT.res c.pr).res c.sq.pr
    have r := ((g.res _).res_var (g.res_var hZ (ρ := c.first false) rfl) (ρ := c.pr.sq) rfl).cast
      (T := (T.res c.pr).res c.sq.pr) (by
        simp only [Code.res_res]; exact congrArg T.res (Map.ext rfl rfl))
    refine g.nice.box_ext false hZ r ?_ (k false) (k true)
    rw [Value.res_res (Z.res (c.first false))]
    exact (Value.res_id _).symm
  conv_rhs => rw [e]
  rw [Value.res_res (Z.res (c.first false))]
  exact (Value.res_id _).symm

/-- **Identity types are sets, at the level of values.**  A link between two values of the same
path, in one identity type, is constant. -/
theorem Code.Rt.id_const {T : Code c} {a b β : Tm S} {x y : Value c} {l : Value c.sq}
    (hT : (Code.id T a b x y).Good) (h : ((Code.id T a b x y).res c.pr).Rt _ (.id _) β l) :
    l.res (c.side false) = l.res (c.side true) := by
  rw [Code.res, Stage.sub_pr, Exp.subst_var, Exp.subst_var] at h
  obtain ⟨hβ, Z, rfl, hZ, z₁, z₀⟩ := Code.right_id.1 h
  rw [Code.ty_res, Stage.sub_pr, Exp.subst_var] at hβ
  have m := ((hT.1.move_spec hβ hT.2.1).res hT.1 c.pr)
  rw [Stage.sub_pr, Exp.subst_var, Exp.subst_var, Exp.subst_var] at m
  have e := (hT.1.res c.pr).mv_unique z₀ m
  exact congrArg Value.path (Value.square_const hT.1 hZ
    (V := fun i => bif i then y else T.move a b β x)
    (by rintro (_ | _)
        · exact e
        · exact z₁))

namespace Values

variable {E : EdgeVals S} {Γ : Ctx S} {A B : Ty S} {s : Tm S} {e : Asg c}

/-- The value of `pair (fst t) (snd t)`, if `v` is the value of `t`. -/
noncomputable def etaMap (E : EdgeVals S) (A B : Ty S) (e : Asg c) (c' : Stage S) (ρ : Map c' c)
    (t : Tm S) (v : Value c') : Value c' :=
  val E (Tm.eta B.wkUnder (.var 0)) ((e.res ρ).cons t v ((code E (.sig A B) e).res ρ))

theorem code_sig (A B : Ty S) (e : Asg c) : code E (.sig A B) e =
    .sig (code E A e) (B.subst (lift e.tm)) (sndCode E B (code E A e) e) :=
  congrArg Prod.snd (sem_sig E e A B)

/-- The codes of a second component do not use one more variable. -/
theorem sndCode_wkUnder (T T' : Code c) (t : Tm S) (v : Value c) :
    sndCode E B.wkUnder T (e.cons t v T') = sndCode E B T e := by
  funext c' ρ t' x
  refine (congrArg Prod.snd (sem_ren E B _ _)).trans (congrArg (code E B) (Asg.ext ?_ ?_ ?_)) <;>
    · funext i; cases i <;> rfl

theorem wkUnder_subst_cons (t : Tm S) (σ : Nat → Tm S) :
    B.wkUnder.subst (lift (cons t σ)) = B.subst (lift σ) := by
  rw [Exp.wkUnder, Exp.subst_ren]
  exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)

/-- The pair of the components of the second newest variable. -/
theorem onPair_pairVars (B : Ty S) :
    Tm.onPair (Tm.pairVars B) = (Tm.eta B.wkUnder (.var 0)).wk := by
  simp only [Tm.onPair, Tm.pairVars, Exp.subst, Exp.wk, Exp.ren]
  congr 1
  rw [Exp.ren_ren, Exp.subst_ren, Exp.ren_eq_subst]
  exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)

theorem at₂_pairVars (B : Ty S) (a b : Tm S) : Tm.at₂ (Tm.pairVars B) a b = .pair B a b := by
  simp only [Tm.at₂, Tm.pairVars, Exp.subst, wkUnder_lift_inst₂]; rfl

theorem onPair_end (B : Ty S) (s q : Tm S) :
    (Tm.onPair (Tm.pairVars B)).subst (inst₂ s q) = Tm.eta B s := by
  rw [Tm.onPair_inst₂, at₂_pairVars]

/-- The motive of the eta step. -/
abbrev etaMot (A B : Ty S) (s : Tm S) : Ty S :=
  Tm.mapMot (.sig A B) (Tm.onPair (Tm.pairVars B)) (Tm.eta B s)

/-- The pair of the components of `eta B s`. -/
abbrev etaEta (B : Ty S) (s : Tm S) : Tm S :=
  (Tm.onPair (Tm.pairVars B)).subst (inst₂ (Tm.eta B s) (.refl (Tm.eta B s)))

section

variable (hA : TySound E Γ A) (hB : TySound E (A :: Γ) B)
include hA hB

theorem TmSound.pairVars : TmSound E (B :: A :: Γ) (Tm.pairVars B) (Exp.sig A B).wk.wk := by
  have h := (hB.wkUnder hA hA).wkUnder (P := B) (hA.wk hA) hB
  exact .pair h (.var_one hA hB) (by rw [wkUnder_end]; exact .var_zero hB)

theorem TmSound.etaVar :
    TmSound E (.sig A B :: Γ) (Tm.eta B.wkUnder (.var 0)) (Exp.sig A B).wk := by
  have h := hB.wkUnder hA (hA.sig hB)
  have hA' := hA.wk (hA.sig hB)
  have h₀ := TmSound.var_zero (hA.sig hB)
  exact .pair h (.fst hA' h h₀) (.snd hA' h h₀)

/-- An assignment with a right value of a pair is right. -/
theorem fits_pair (f : Fits E Γ e) (ρ : Map c' c) {t : Tm S} {v : Value c'}
    (h : ((code E (.sig A B) e).res ρ).Rt c' (.id c') t v) :
    Fits E (.sig A B :: Γ) ((e.res ρ).cons t v ((code E (.sig A B) e).res ρ)) := by
  have hS := (hA.sig hB).ok
  rw [← (hS f).res ρ] at h ⊢
  exact (f.at_res ρ).cons (hS (f.at_res ρ)) h

theorem etaMap_isEtaMap (f : Fits E Γ e) :
    IsEtaMap (code E A e) (B.subst (lift e.tm)) (sndCode E B (code E A e) e) (etaMap E A B e) := by
  have hS := hA.sig hB
  have hA' := hA.wk hS
  have hB' := hB.wkUnder hA hS
  have h₀ := TmSound.var_zero hS
  have h₁ := TmSound.fst hA' hB' h₀
  have h₂ := TmSound.snd hA' hB' h₀
  refine ⟨fun {c'} ρ {t x y} h => ?_, fun {c' c''} ρ τ {t v} h => ?_⟩
  · rw [← code_sig] at h
    have g := fits_pair (hA := hA) (hB := hB) f ρ h
    obtain ⟨k₁, k₂, k₃, k₄⟩ := pair_parts hA'.ok hB'.ok h₁.ok h₂.ok hA'.typed hB'.typed g
    obtain ⟨x', y', l, ζ, eq, H, -⟩ := pairVals_spec k₁ k₂ k₃ k₄
    have e₁ : code E (.fst (.var 0))
        ((e.res ρ).cons t (.pair x y) ((code E (.sig A B) e).res ρ)) = (code E A e).res ρ := by
      rw [code_sig]; simp only [code, sem_fst, sem_var]; rfl
    refine ⟨x', y', l, ζ, ?_, ?_⟩
    · simp only [etaMap, val, sem_pair, semPair, eq]
    · rw [e₁, sndCode_wkUnder, sndCode_res] at H
      have o : val E (.fst (.var 0))
          ((e.res ρ).cons t (.pair x y) ((code E (.sig A B) e).res ρ)) = x ∧
          val E (.snd (.var 0)) ((e.res ρ).cons t (.pair x y) ((code E (.sig A B) e).res ρ)) =
            y := by
        simp only [val, sem_fst, sem_snd, sem_var]; exact ⟨rfl, rfl⟩
      rw [o.1, o.2, show ((e.res ρ).cons t (.pair x y) ((code E (.sig A B) e).res ρ)).tm =
        cons t (e.res ρ).tm from rfl, wkUnder_subst_cons, Asg.lift_res] at H
      exact H
  · rw [← code_sig] at h
    have g := fits_pair hA hB f ρ h
    have := ((TmSound.etaVar hA hB).ok g).val_res τ
    simp only [etaMap, ← this, Asg.res_cons, Asg.res_res, Code.res_res]

variable (hs : TmSound E Γ s (.sig A B))
include hs

theorem TmSound.eta : TmSound E Γ (Tm.eta B s) (.sig A B) :=
  .pair hB (.fst hA hB hs) (.snd hA hB hs)

theorem etaMot_parts : TySound E (pathCtx Γ (.sig A B) (Tm.eta B s)) (etaMot A B s) ∧
    TmSound E Γ (Tm.etaStart B s)
      ((etaMot A B s).subst (inst₂ (Tm.eta B s) (.refl (Tm.eta B s)))) :=
  have he := TmSound.eta hA hB hs
  TmSound.map_parts he (.onPair hB (.pairVars hA hB) hA he)

theorem TmSound.etaEta : TmSound E Γ (etaEta B s) (.sig A B) := by
  have he := TmSound.eta hA hB hs
  exact .at_end he he he.refl (.onPair hB (.pairVars hA hB) hA he)

theorem etaFamily_good (f : Fits E Γ e) : (etaFamily E A B s e).Good := by
  have he := TmSound.eta hA hB hs
  have hC := (etaMot_parts hA hB hs).1
  exact semFamily_good he.ok hC.ok f he.typed hC.typed

theorem etaFamily_code (f : Fits E Γ e) :
    (etaFamily E A B s e).code = code E (.sig A B) e := ((TmSound.eta hA hB hs).ok f).code_eq

theorem etaFamily_isIdFamily (f : Fits E Γ e) : IsIdFamily (etaFamily E A B s e)
    (code E (.sig A B) e) ((etaEta B s).subst e.tm)
      ((Tm.onPair (Tm.pairVars B)).subst (lift (lift e.tm))) (val E (etaEta B s) e)
        (etaMap E A B e) := by
  have hS := hA.sig hB
  refine ⟨(hS.ok f).good, fun {c' ρ y q vy vq} H => ?_⟩
  have hc : (etaFamily E A B s e).code = _ := etaFamily_code hA hB hs f
  have w : ∀ {k} (t : Exp S k) {y q : Tm S} {vy vq : Value c'} {T T' : Code c'},
      sem E t.wk.wk (((e.res ρ).cons y vy T).cons q vq T') = sem E t (e.res ρ) := fun t => by
    intros; rw [sem_wk, sem_wk]
  have w' : ∀ {k} (t : Exp S k) {y q : Tm S}, t.wk.wk.subst (cons q (cons y (e.res ρ).tm)) =
      (t.subst e.tm).subst ρ.sub := fun t => by
    intros; rw [wk_subst_cons, wk_subst_cons, Exp.subst_subst]; rfl
  have eU : ∀ {y : Tm S} {vy vq : Value c'} {T : Code c'},
      val E (Tm.onPair (Tm.pairVars B)) (((e.res ρ).cons y vy
        ((etaFamily E A B s e).code.res ρ)).cons q vq T) = etaMap E A B e c' ρ y vy := by
    intros; rw [onPair_pairVars, val, sem_wk, hc]; rfl
  refine (congrArg Prod.snd (sem_id E _ _ _ _)).trans (Code.id_congr ?_ (w' _) ?_ ?_ eU)
  · exact (congrArg Prod.snd (w (.sig A B))).trans ((hS.ok f).res ρ)
  · rw [Exp.subst_subst]
    refine Exp.subst_congr _ ?_
    rintro (_ | _ | i)
    · rfl
    · rfl
    · exact ((wk_subst_cons _ _ _).trans (wk_subst_cons _ _ _)).symm
  · exact (congrArg Prod.fst (w (etaEta B s))).trans (((TmSound.etaEta hA hB hs).ok f).val_res ρ)

omit hA hB in
theorem etaMap_id (f : Fits E Γ e) :
    etaMap E A B e c (.id c) (s.subst e.tm) (val E s e) = val E (Tm.eta B s) e := by
  have h := sem_inst (E := E) (Tm.eta B.wkUnder (.var 0)) (hs.ok f).res
  rw [show (Tm.eta B.wkUnder (.var 0)).subst (inst s) = Tm.eta B s by
    simp only [Exp.subst, wkUnder_lift_inst]; rfl] at h
  rw [etaMap, Asg.res_id, Code.res_id, ← (hs.ok f).code_eq]
  exact (congrArg Prod.fst h).symm

/-- The two beta steps of `s`, seen through the pair of the components. -/
abbrev etaBeta (A B : Ty S) (s : Tm S) : Tm S := Tm.obsBeta (.sig A B) B (Tm.pairVars B) s

theorem etaBeta_sound :
    TmSound E Γ (etaBeta A B s) (.id (.sig A B) (etaEta B s) (Tm.eta B s)) := by
  have := TmSound.obsBeta hB (.pairVars hA hB) hA hs
  rw [at₂_pairVars, at₂_pairVars] at this
  rw [etaEta, onPair_end]; exact this

/-- The code of the two beta steps. -/
theorem etaBeta_code (f : Fits E Γ e) : code E (etaBeta A B s) e =
    .id (code E (.sig A B) e) ((etaEta B s).subst e.tm)
      (.pair (B.subst (lift e.tm)) (.fst (s.subst e.tm)) (.snd (s.subst e.tm)))
      (val E (etaEta B s) e) (etaMap E A B e c (.id c) (s.subst e.tm) (val E s e)) := by
  rw [etaMap_id hs f]
  exact ((etaBeta_sound hA hB hs).ok f).code_eq.trans (congrArg Prod.snd (sem_id E _ _ _ _))

/-- What the value `z` of the eta step satisfies. -/
def EtaSpec (E : EdgeVals S) (A B : Ty S) (s : Tm S) (e : Asg c) (z : Value c.sq) : Prop :=
  IsEta (code E (.sig A B) e) (etaFamily E A B s e) ((Tm.etaStart B s).subst e.tm)
    (val E (Tm.etaStart B s) e) (s.subst e.tm) ((Exp.pairEta A B s).subst e.tm) (val E s e)
    (code E (etaBeta A B s) e) ((etaBeta A B s).subst e.tm)
    ((Exp.triangle A (.sig A B) B (Tm.pairVars B) s).subst e.tm) (val E (etaBeta A B s) e) z

omit hs in
theorem snd_typed (f : Fits E Γ e) :
    Derivable X.rel (.ty ((code E A e).ty :: c.world.ctx) (B.subst (lift e.tm))) := by
  rw [(hA.ok f).ty]
  have ok := Derivable.cons c.world.ok (hA.typed.subStable _ _ c.world.ok f.subOk)
  exact hB.typed.subStable _ _ ok (f.subOk.lift ok)

theorem etaBeta_good (f : Fits E Γ e) : (code E (etaBeta A B s) e).Good := by
  have := (etaBeta_sound hA hB hs).ok f
  rw [this.code_eq]; exact this.ty.good

theorem etaSpec_unique (f : Fits E Γ e) {z z' : Value c.sq} (h : EtaSpec E A B s e z)
    (h' : EtaSpec E A B s e z') : z = z' := by
  have hQ := etaBeta_good hA hB hs f
  have hD := etaFamily_good hA hB hs f
  have eD := etaFamily_code hA hB hs f
  have I := etaFamily_isIdFamily hA hB hs f
  rw [EtaSpec, etaBeta_code hA hB hs f] at h h'
  rw [etaBeta_code hA hB hs f] at hQ
  rw [code_sig] at h h' hQ eD I
  exact h.unique (etaMap_isEtaMap hA hB f) (sig_good hA.ok hB.ok f) (snd_typed hA hB f) hD eD I
    hQ h'

theorem etaSpec_exists (hS : S.Triangle) (f : Fits E Γ e) : ∃ z, EtaSpec E A B s e z := by
  have hQ := etaBeta_good hA hB hs f
  have hD := etaFamily_good hA hB hs f
  have eD := etaFamily_code hA hB hs f
  have I := etaFamily_isIdFamily hA hB hs f
  have hy := (hs.ok f).right
  have hβ := etaBeta_sound hA hB hs
  have hw := (hβ.ok f).right
  have he := TmSound.eta hA hB hs
  have st := start_ok he.ok (etaMot_parts hA hB hs).2.ok f
  rw [← (hβ.ok f).code_eq] at hw
  unfold EtaSpec
  rw [etaBeta_code hA hB hs f] at hQ hw ⊢
  rw [code_sig] at hQ eD I hy hw ⊢
  refine IsEta.exists (etaMap_isEtaMap hA hB f) (sig_good hA.ok hB.ok f) (snd_typed hA hB f) hD eD
    I ?_ hy hQ ?_ (hD.start_has st) (hD.start_refl st) ?_ hw
  · rw [Tm.onPair_subst, Tm.pairVars_subst, onPair_end]
  · have := (Derivable.pairEta hA.typed hB.typed hs.typed).subStable _ _ c.world.ok f.subOk
    rw [hD.ty.symm, eD, Code.ty, (hA.ok f).ty]
    exact this
  · have tP := (hA.sig hB).typed
    have th := (TmSound.pairVars hA hB).typed
    have := Derivable.triangle hS (.inr ⟨rfl, rfl⟩) hA.typed hB.typed hs.typed tP th
      (.obsEta hs.ctx hA.typed hB.typed th tP hs.typed)
      (.obsBeta hs.ctx hA.typed hB.typed th tP hs.typed) |>.subStable _ _ c.world.ok f.subOk
    rw [at₂_pairVars, at₂_pairVars] at this
    rw [(hA.ok f).ty, etaEta, onPair_end]
    exact this

theorem etaSpec_res (f : Fits E Γ e) {z : Value c.sq} (h : EtaSpec E A B s e z) (ρ : Map c' c) :
    EtaSpec E A B s (e.res ρ) (z.res ρ.sq) := by
  have he := TmSound.eta hA hB hs
  have hG := ((TySound.id he hs).ok f).good
  rw [show code E (.id (.sig A B) (Tm.eta B s) s) e = _ from congrArg Prod.snd (sem_id E _ _ _ _)]
    at hG
  have := IsEta.res hG (etaFamily_good hA hB hs f) (etaFamily_code hA hB hs f)
    (etaBeta_good hA hB hs f) h ρ
  have hβ := (etaBeta_sound hA hB hs).ok f
  have e₁ := (etaMot_parts hA hB hs).2.ok f
  simp only [Exp.subst_subst] at this
  rw [EtaSpec, ((hA.sig hB).ok f).res ρ, etaFamily, semFamily_res he.ok f ρ, e₁.val_res ρ,
    (hs.ok f).val_res ρ, hβ.val_res ρ,
    show code E (etaBeta A B s) (e.res ρ) = _ from congrArg Prod.snd (hβ.res ρ)]
  exact this

theorem val_pairEta (f : Fits E Γ e) {z : Value c.sq} (h : EtaSpec E A B s e z) :
    val E (.pairEta A B s) e = .path z := by
  refine (congrArg Prod.fst (sem_pairEta (E := E) (e := e) A B s)).trans
    (Value.the_eq ⟨z, rfl, h⟩ ?_)
  rintro _ ⟨z', rfl, h'⟩
  rw [etaSpec_unique hA hB hs f h h']

/-- **The eta rule of pairs respects the values.** -/
theorem TmSound.pairEta (hS : S.Triangle) :
    TmSound E Γ (.pairEta A B s) (.id (.sig A B) (Tm.eta B s) s) := by
  have he := TmSound.eta hA hB hs
  refine ⟨.pairEta hA.typed hB.typed hs.typed, .mk (.id he.ok hs.ok) fun c e f => ?_⟩
  obtain ⟨z, hz⟩ := etaSpec_exists hA hB hs hS f
  rw [val_pairEta hA hB hs f hz]
  refine ⟨?_, ?_, fun c' ρ => ?_⟩
  · rw [show code E (.id (.sig A B) (Tm.eta B s) s) e = _ from
      congrArg Prod.snd (sem_id E _ _ _ _)]
    exact hz.1
  · exact (congrArg Prod.snd (sem_pairEta (E := E) (e := e) A B s)).trans
      (congrArg Prod.snd (sem_id E _ _ _ _)).symm
  · exact val_pairEta hA hB hs (f.at_res ρ) (etaSpec_res hA hB hs f hz ρ)

/-- The value of the path induction over the eta step. -/
theorem val_obsEta (hS : S.Triangle) (f : Fits E Γ e) :
    ∃ l, IsBack (code E (etaBeta A B s) e)
      ((Tm.obsEta A (.sig A B) B (Tm.pairVars B) s).subst e.tm) ((etaBeta A B s).subst e.tm)
      ((Exp.triangle A (.sig A B) B (Tm.pairVars B) s).subst e.tm) (val E (etaBeta A B s) e)
      (val E (Tm.obsEta A (.sig A B) B (Tm.pairVars B) s) e) l := by
  obtain ⟨z, hz⟩ := etaSpec_exists hA hB hs hS f
  have ez := val_pairEta hA hB hs f hz
  obtain ⟨r, v, l, j, b⟩ := hz
  have : val E (Tm.obsEta A (.sig A B) B (Tm.pairVars B) s) e = v := by
    refine (congrArg Prod.fst (sem_J E e _ _ _ _ _)).trans ?_
    rw [ez]
    exact jVal_eq (etaFamily_good hA hB hs f) (by rw [etaFamily_code hA hB hs f]; exact r) j
  rw [this]; exact ⟨l, b⟩

/-- **The triangle rule respects the values.** -/
theorem TmSound.triangle (hS : S.Triangle) : TmSound E Γ
    (.triangle A (.sig A B) B (Tm.pairVars B) s) (.id (.id (.sig A B)
      (Tm.at₂ (Tm.pairVars B) (.fst (Tm.eta B s)) (.snd (Tm.eta B s)))
        (Tm.at₂ (Tm.pairVars B) (.fst s) (.snd s)))
      (Tm.obsEta A (.sig A B) B (Tm.pairVars B) s) (etaBeta A B s)) := by
  have hP := TmSound.pairVars hA hB
  have h₁ := TmSound.obsEta_of hB hP hA hs (.pairEta hA hB hs hS)
  have h₂ := TmSound.obsBeta hB hP hA hs
  have ht := Derivable.triangle hS (.inr ⟨rfl, rfl⟩) hA.typed hB.typed hs.typed (hA.sig hB).typed
    hP.typed h₁.typed h₂.typed
  refine ⟨ht, .mk (.id h₁.ok h₂.ok) fun c e f => ?_⟩
  have k := h₂.ok f
  have hQ := etaBeta_good hA hB hs f
  have hw := k.right
  have ty := k.ty.ty
  have ec := etaBeta_code hA hB hs f
  have hτ := ht.subStable _ _ c.world.ok f.subOk
  obtain ⟨l, b⟩ := val_obsEta hA hB hs hS f
  rw [← k.code_eq] at hw ty
  have hτ' : c.world.Has ((Exp.triangle A (.sig A B) B (Tm.pairVars B) s).subst e.tm)
      (.id (code E (etaBeta A B s) e).ty ((Tm.obsEta A (.sig A B) B (Tm.pairVars B) s).subst e.tm)
        ((etaBeta A B s).subst e.tm)) := by rw [ty]; exact hτ
  obtain ⟨rv, hl, l₀, l₁⟩ := b.spec hQ hτ' hw
  have m := hQ.move_spec hτ' rv
  rw [← l₀, show l.res (c.side false) = l.res (c.side true) by
    rw [ec] at hl hQ; exact hl.id_const hQ, l₁] at m
  have ev : val E (.triangle A (.sig A B) B (Tm.pairVars B) s) e = _ :=
    congrArg Prod.fst (sem_triangle E e _ _ _ _ _)
  refine ⟨?_, ?_, fun c' ρ => ?_⟩
  · rw [show code E (.id _ _ _) e = _ from congrArg Prod.snd (sem_id E _ _ _ _), ev]
    change (Code.id (code E _ e) _ _ _ _).Rt _ _ _ _
    rw [← k.code_eq]
    exact Code.right_id.2 ⟨hτ', _, rfl, hQ.res_var hw (ρ := c.pr) rfl, Value.pr_side _ _,
      (Value.pr_side _ _).symm ▸ m⟩
  · refine (congrArg Prod.snd (sem_triangle E e _ _ _ _ _)).trans
      (Eq.trans ?_ (congrArg Prod.snd (sem_id E _ _ _ _)).symm)
    exact Code.id_congr k.code_eq rfl rfl rfl rfl
  · rw [ev, val, sem_triangle, k.val_res ρ]
    refine Eq.trans (congrArg Value.path ?_)
      (Value.res_path ((val E (etaBeta A B s) e).res c.pr) ρ).symm
    rw [Value.res_res, Value.res_res, Stage.pr_comp]

end

end Values

end ComputationalPaths.DependentPath
