/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessLift
import ComputationalPaths.Path.TypeTheory.DependentPath.ContractibleFibres

/-!
# A formula for the way back from an argument

To lift a function along a path, its arguments have to be moved back to the start of the path.  An
argument comes back only up to a path.  With functions in the calculus there is one formula for both
the point over the start and this path: a path induction whose value is a function of the argument.
So the formula commutes with substitution.

* `backPt X a`, `backWay X a`: the point over the start, and the path from its transport to the
  argument, over the path variable and one more variable for the argument.
* `backPt_isFiller`: they are a filler, for all worlds.
* `backPt_subst`, `backWay_subst`: they commute with substitution.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World
open DependentPath (cons inst inst₂)

universe u

section Fill
variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ Δ' : World S R} {A X : Ty S} {a c s : Tm S}

/-! ## One formula for the path back from an argument -/

/-- The type of the pairs of a point over the start and a path from its transport to `c`. -/
def backTy (X : Ty S) (a : Tm S) (ρ : Nat → Tm S) (c : Tm S) : Ty S :=
  .sig (X.subst (startSub a ρ)) (.id (X.subst fun i => (ρ i).wk)
    (alongSub X a (.var 0) fun i => (ρ i).wk) c.wk)

theorem alongSub_subst' (X : Ty S) (a z : Tm S) (ρ τ : Nat → Tm S) :
    (alongSub X a z ρ).subst τ = alongSub X a (z.subst τ) (fun i => (ρ i).subst τ) := by
  have := subst_lift₂_comp X (fun i => ρ (i + 2)) τ
  simp only [alongSub, Exp.subst, ← this, Exp.subst_subst a]

theorem startSub_comp (a : Tm S) (ρ τ : Nat → Tm S) :
    (fun i => (startSub a ρ i).subst τ) = startSub a fun i => (ρ i).subst τ := by
  funext i
  rcases i with _ | _ | i
  · change Exp.refl _ = Exp.refl _; rw [Exp.subst_subst]
  · exact Exp.subst_subst _ _ _
  · rfl

theorem backTy_subst (X : Ty S) (a : Tm S) (ρ : Nat → Tm S) (c : Tm S) (τ : Nat → Tm S) :
    (backTy X a ρ c).subst τ = backTy X a (fun i => (ρ i).subst τ) (c.subst τ) := by
  have e : (fun i => (ρ i).wk.subst (lift τ)) = fun i => ((ρ i).subst τ).wk :=
    funext fun i => wk_subst_lift (ρ i) τ
  exact congrArg₂ Exp.sig ((Exp.subst_subst _ _ _).trans (congrArg X.subst (startSub_comp a ρ τ)))
    (congr (congr (congrArg Exp.id ((Exp.subst_subst _ _ _).trans (congrArg X.subst e)))
      ((alongSub_subst' _ _ _ _ _).trans (congrArg (alongSub X a (.var 0)) e))) (wk_subst_lift c τ))

theorem backTy_inst (X : Ty S) (a : Tm S) (ρ : Nat → Tm S) (c z : Tm S) :
    (Exp.id (X.subst fun i => (ρ i).wk) (alongSub X a (.var 0) fun i => (ρ i).wk) c.wk).subst
      (inst z) = .id (X.subst ρ) (alongSub X a z ρ) c := by
  have e : (fun i => (ρ i).wk.subst (inst z)) = ρ := funext fun i => Exp.wk_inst _ _
  exact congr (congr (congrArg Exp.id ((Exp.subst_subst _ _ _).trans (congrArg X.subst e)))
    ((alongSub_subst' _ _ _ _ _).trans (congrArg (alongSub X a z) e))) (Exp.wk_inst _ _)

theorem subst_wk (X : Ty S) (σ : Nat → Tm S) : X.subst (fun i => (σ i).wk) = (X.subst σ).wk := by
  rw [Exp.wk, Exp.ren_eq_subst, Exp.subst_subst]
  exact congrArg X.subst (funext fun i => Exp.ren_eq_subst _ _)

theorem alongSub_has (h : Δ.Has a A) (hX : Derivable R (ty (Δ.path h).ctx X))
    (ρ : Hom Δ' (Δ.path h)) {z : Tm S} (hz : Δ'.Has z (X.subst (startSub a ρ.sub))) :
    Δ'.Has (alongSub X a z ρ.sub) (X.subst ρ.sub) := by
  have := (filler_ok (h := h) (ρ := ρ) hX hz).sub (Hom.at _ (along_ok h ρ))
  rw [filler_at, ← Hom.subst_comp, square_at] at this
  exact this

theorem backTy_ok (h : Δ.Has a A) (hX : Derivable R (ty (Δ.path h).ctx X))
    (ρ : Hom Δ' (Δ.path h)) (hc : Δ'.Has c (X.subst ρ.sub)) :
    Derivable R (ty Δ'.ctx (backTy X a ρ.sub c)) := by
  have hX₀ : Derivable R (ty Δ'.ctx (X.subst (startSub a ρ.sub))) := by
    have := hX.subStable _ _ Δ'.ok ((Hom.base h).comp ((Hom.back h).comp ρ)).ok
    rwa [show ((Hom.base h).comp ((Hom.back h).comp ρ)).sub = startSub a ρ.sub from
      funext fun i => by rcases i with _ | _ | i <;> rfl] at this
  have eρ : (ρ.comp (Hom.drop hX₀)).sub = fun i => (ρ.sub i).wk :=
    funext fun i => subst_drop (ρ.sub i) hX₀
  have e : X.subst (fun i => (ρ.sub i).wk) = (X.subst ρ.sub).wk := by
    rw [← eρ, Hom.subst_comp, subst_drop]
  have w := more_var hX₀
  have := alongSub_has h hX (ρ.comp (Hom.drop hX₀)) (z := .var 0) (by
    rw [eρ, show (startSub a fun i => (ρ.sub i).wk) = fun i => (startSub a ρ.sub i).wk from ?_]
    · rwa [subst_wk]
    · have := startSub_comp a ρ.sub (Hom.drop hX₀).sub
      simp only [subst_drop] at this
      exact this.symm)
  rw [eρ] at this
  refine .sig hX₀ (.id this.regular.2 this ?_)
  rw [e]; exact hc.more hX₀

theorem subst_wk' {k : Kind} (t : Exp S k) (σ : Nat → Tm S) :
    t.subst (fun i => (σ i).wk) = (t.subst σ).wk := by
  rw [Exp.wk, Exp.ren_eq_subst, Exp.subst_subst]
  exact congrArg t.subst (funext fun i => Exp.ren_eq_subst _ _)

/-- The function that gives such a pair for each `c`, over the path variable. -/
def backFn (X : Ty S) (a : Tm S) : Tm S :=
  jOver (.pi X (backTy X a (fun i => .var (i + 1)) (.var 0))) a
    (.lam (X.subst (inst₂ a (.refl a)))
      ((backTy X a (fun i => .var (i + 1)) (.var 0)).subst (lift (inst₂ a (.refl a))))
      (.pair (.id (X.subst fun i => (inst₂ a (.refl a) i).wk.wk)
          (alongSub X a (.var 0) fun i => (inst₂ a (.refl a) i).wk.wk) (.var 1))
        (.var 0) (.jBeta (X.subst (lift (lift fun i => .var (i + 1)))) a.wk (.var 0))))

theorem backFn_ok (hF : S.Functions) (h : Δ.Has a A) (hX : Derivable R (ty (Δ.path h).ctx X)) :
    (Δ.path h).Has (backFn X a) (.pi X (backTy X a (fun i => .var (i + 1)) (.var 0))) := by
  have hM : Derivable R (ty (Δ.path h).ctx (.pi X (backTy X a (fun i => .var (i + 1)) (.var 0)))) :=
    .pi hF hX (backTy_ok h hX (Hom.drop hX) (by rw [subst_drop]; exact more_var hX))
  refine .jOver h hM ?_
  have hM₀ := hM.subStable _ _ Δ.ok (Hom.base h).ok
  obtain ⟨_, hX₀, hB₀⟩ := hM₀.pi_inv
  refine .lam hF hX₀ hB₀ ?_
  let ρ : Hom (Δ.more hX₀) (Δ.path h) := (Hom.base h).comp (Hom.drop hX₀)
  have eρ : ρ.sub = fun i => (inst₂ a (.refl a) i).wk :=
    funext fun i => subst_drop (inst₂ a (.refl a) i) hX₀
  have e : (backTy X a (fun i => .var (i + 1)) (.var 0)).subst (lift (inst₂ a (.refl a))) =
      backTy X a ρ.sub (.var 0) := by
    rw [backTy_subst, eρ]; rfl
  have es : startSub a ρ.sub = ρ.sub := by
    funext i
    have ea : (a.subst fun i => ρ.sub (i + 2)) = a.wk := subst_drop a hX₀
    rcases i with _ | _ | i
    · change Exp.refl _ = _; rw [ea, eρ]; rfl
    · change (a.subst fun i => ρ.sub (i + 2)) = _; rw [ea, eρ]; rfl
    · rfl
  have v : (Δ.more hX₀).Has (.var 0) (X.subst ρ.sub) := by
    rw [Hom.subst_comp, subst_drop]; exact more_var hX₀
  have ok := backTy_ok h hX ρ v
  change (Δ.more hX₀).Has _ _
  change Derivable R (ty _ (Exp.subst _ (lift (inst₂ a (.refl a))))) at hB₀
  rw [e]
  obtain ⟨h₁, h₂⟩ := ok.sig_inv
  have ea : (a.subst fun i => ρ.sub (i + 2)) = a.wk := subst_drop a hX₀
  have e₁ : ρ.sub 1 = a.wk := by rw [eρ]; rfl
  have e₀ : ρ.sub 0 = .refl a.wk := by rw [eρ]; rfl
  have ha := h.more hX₀
  let m : Hom ((Δ.more hX₀).path ha) (Δ.path h) :=
    Hom.over h (Hom.drop hX₀) ha (subst_drop _ _).symm (subst_drop _ _).symm
  have em : m.sub = lift (lift fun i => .var (i + 1)) := Hom.over_sub _ _ _ _ _
  have eC : (X.subst (lift (lift fun i => .var (i + 1)))).subst (inst₂ a.wk (.refl a.wk)) =
      X.subst ρ.sub := by
    rw [Exp.subst_subst]
    refine congrArg X.subst (funext fun i => ?_)
    rcases i with _ | _ | i
    · exact e₀.symm
    · exact e₁.symm
    · exact Exp.wk_wk_inst₂ _ _ _
  have hb := Derivable.jBeta (R := R) ha.regular.2 ha
    (C := X.subst (lift (lift fun i => .var (i + 1)))) (d := .var 0)
    (em ▸ hX.subStable _ _ ((Δ.more hX₀).path ha).ok m.ok) (by rw [eC]; exact v)
  rw [eC] at hb
  have hp := Derivable.pair h₁ h₂ (a := .var 0) (b := .jBeta (X.subst (lift (lift fun i =>
    .var (i + 1)))) a.wk (.var 0)) (by rw [es]; exact v) (by
      rw [backTy_inst, alongSub, ea, e₁, e₀]; exact hb)
  rw [show (fun i => (inst₂ a (.refl a) i).wk.wk) = fun i => (ρ.sub i).wk by rw [eρ]]
  exact hp

/-- The point over the start that `c` comes from. -/
def backPt (X : Ty S) (a : Tm S) : Tm S := .fst (.app (backFn X a).wk (.var 0))

/-- The path from its transport to `c`. -/
def backWay (X : Ty S) (a : Tm S) : Tm S := .snd (.app (backFn X a).wk (.var 0))

/-- **The formula is a filler for all worlds.** -/
theorem backPt_isFiller (hF : S.Functions) (h : Δ.Has a A)
    (hX : Derivable R (ty (Δ.path h).ctx X)) : IsFiller h X (backPt X a) (backWay X a) := by
  intro Δ' ρ c hc
  have H := Has.ap ((backFn_ok hF h hX).sub ρ) hc
  have eg : (backFn X a).wk.subst (cons c ρ.sub) = (backFn X a).subst ρ.sub := by
    rw [Exp.wk, Exp.ren_eq_subst, Exp.subst_subst]; rfl
  have e : ((backTy X a (fun i => .var (i + 1)) (.var 0)).subst (lift ρ.sub)).subst (inst c) =
      backTy X a ρ.sub c := by
    rw [backTy_subst, backTy_subst]
    exact congrArg (backTy X a · c) (funext fun i => Exp.wk_inst _ _)
  rw [e] at H
  have h₂ := H.snd₂
  rw [backTy_inst] at h₂
  simp only [backPt, backWay, Exp.subst, eg]
  exact ⟨H.fst₂, h₂⟩

section Natural

variable (X : Ty S) (a : Tm S) (σ ρ : Nat → Tm S)

theorem lift₂_tail : (fun i => (lift (lift σ) (i + 2)).subst ρ) =
    fun i => (σ i).subst fun i => ρ (i + 2) := by
  funext i
  change (σ i).wk.wk.subst ρ = _
  simp only [Exp.wk, Exp.ren_eq_subst, Exp.subst_subst]; rfl

theorem alongSub_over (z : Tm S) : alongSub X a z (fun i => (lift (lift σ) i).subst ρ) =
    alongSub (X.subst (lift (lift σ))) (a.subst σ) z ρ := by
  have e := lift₂_tail σ ρ
  have e₁ : X.subst (lift (lift fun i => (lift (lift σ) (i + 2)).subst ρ)) =
      (X.subst (lift (lift σ))).subst (lift (lift fun i => ρ (i + 2))) := by
    rw [e]; exact subst_lift₂_comp X σ _
  have e₂ : (a.subst fun i => (lift (lift σ) (i + 2)).subst ρ) =
      (a.subst σ).subst fun i => ρ (i + 2) := by
    rw [e]; exact (Exp.subst_subst _ _ _).symm
  rw [alongSub, e₁, e₂]; rfl

theorem startSub_over : X.subst (startSub a fun i => (lift (lift σ) i).subst ρ) =
    (X.subst (lift (lift σ))).subst (startSub (a.subst σ) ρ) := by
  have e := lift₂_tail σ ρ
  have e₂ : (a.subst fun i => (lift (lift σ) (i + 2)).subst ρ) =
      (a.subst σ).subst fun i => ρ (i + 2) := by
    rw [e]; exact (Exp.subst_subst _ _ _).symm
  rw [Exp.subst_subst X]
  refine congrArg X.subst (funext fun i => ?_)
  rcases i with _ | _ | i
  · exact congrArg Exp.refl e₂
  · exact e₂
  · exact (congrFun e i).trans (congrFun (lift₂_tail σ (startSub (a.subst σ) ρ)) i).symm

theorem backTy_over (c : Tm S) : backTy X a (fun i => (lift (lift σ) i).subst ρ) c =
    backTy (X.subst (lift (lift σ))) (a.subst σ) ρ c := by
  have e : (fun i => ((lift (lift σ) i).subst ρ).wk) =
      fun i => (lift (lift σ) i).subst fun i => (ρ i).wk := funext fun i => (subst_wk' _ _).symm
  rw [backTy, backTy, startSub_over, e, alongSub_over,
    Exp.subst_subst X (lift (lift σ)) fun i => (ρ i).wk]

theorem backFn_subst :
    (backFn X a).subst (lift (lift σ)) = backFn (X.subst (lift (lift σ))) (a.subst σ) := by
  have p : (fun i => (inst₂ a (.refl a) i).subst σ) =
      fun i => (lift (lift σ) i).subst (inst₂ (a.subst σ) (.refl (a.subst σ))) := by
    funext i
    rcases i with _ | _ | i
    · rfl
    · rfl
    · exact (Exp.wk_wk_inst₂ _ _ _).symm
  have q : (fun i => ((.var (i + 1) : Tm S)).subst (lift (lift (lift σ)))) =
      fun i => (lift (lift σ) i).subst fun i => .var (i + 1) :=
    funext fun i => Exp.ren_eq_subst _ _
  have r : (fun i => (inst₂ a (.refl a) i).wk.wk.subst (lift (lift σ))) = fun i =>
      (lift (lift σ) i).subst fun i => (inst₂ (a.subst σ) (.refl (a.subst σ)) i).wk.wk := by
    funext i
    rw [wk_subst_lift, wk_subst_lift, subst_wk', subst_wk']
    exact congrArg (fun t : Tm S => t.wk.wk) (congrFun p i)
  have m : (Exp.pi X (backTy X a (fun i => .var (i + 1)) (.var 0))).subst (lift (lift σ)) =
      .pi (X.subst (lift (lift σ)))
        (backTy (X.subst (lift (lift σ))) (a.subst σ) (fun i => .var (i + 1)) (.var 0)) := by
    rw [Exp.subst, backTy_subst, ← backTy_over]; exact congrArg _ (congrArg (backTy X a · _) q)
  rw [backFn, jOver_subst, m, backFn]
  refine congrArg (jOver _ _) ?_
  have t₁ : (X.subst (inst₂ a (.refl a))).subst σ =
      (X.subst (lift (lift σ))).subst (inst₂ (a.subst σ) (.refl (a.subst σ))) :=
    (Exp.subst_subst _ _ _).trans ((congrArg X.subst p).trans (Exp.subst_subst _ _ _).symm)
  have t₂ : ((backTy X a (fun i => .var (i + 1)) (.var 0)).subst (lift (inst₂ a (.refl a)))).subst
      (lift σ) = (backTy (X.subst (lift (lift σ))) (a.subst σ) (fun i => .var (i + 1))
        (.var 0)).subst (lift (inst₂ (a.subst σ) (.refl (a.subst σ)))) := by
    rw [backTy_subst, backTy_subst, backTy_subst, ← backTy_over]
    refine congrArg (backTy X a · (.var 0)) (funext fun i => ?_)
    change (inst₂ a (.refl a) i).wk.subst (lift σ) =
      (lift (lift σ) i).subst fun i => (inst₂ (a.subst σ) (.refl (a.subst σ)) i).wk
    rw [wk_subst_lift, subst_wk']
    exact congrArg Exp.wk (congrFun p i)
  have t₃ : (Exp.id (X.subst fun i => (inst₂ a (.refl a) i).wk.wk)
      (alongSub X a (.var 0) fun i => (inst₂ a (.refl a) i).wk.wk) (.var 1)).subst
        (lift (lift σ)) = .id ((X.subst (lift (lift σ))).subst fun i =>
          (inst₂ (a.subst σ) (.refl (a.subst σ)) i).wk.wk)
        (alongSub (X.subst (lift (lift σ))) (a.subst σ) (.var 0) fun i =>
          (inst₂ (a.subst σ) (.refl (a.subst σ)) i).wk.wk) (.var 1) := by
    refine congr (congr (congrArg Exp.id ?_) ?_) rfl
    · exact (Exp.subst_subst _ _ _).trans ((congrArg X.subst r).trans (Exp.subst_subst _ _ _).symm)
    · exact (alongSub_subst' _ _ _ _ _).trans ((congrArg (alongSub X a (.var 0)) r).trans
        (alongSub_over _ _ _ _ _))
  have t₄ : (X.subst (lift (lift fun i => .var (i + 1)))).subst (lift (lift (lift σ))) =
      (X.subst (lift (lift σ))).subst (lift (lift fun i => .var (i + 1))) := by
    rw [← subst_lift₂_comp, ← subst_lift₂_comp]
    exact congrArg (fun τ => X.subst (lift (lift τ))) (funext fun i => Exp.ren_eq_subst _ _)
  change Exp.lam _ _ (Exp.pair _ _ (Exp.jBeta _ (a.wk.subst (lift σ)) _)) = _
  rw [t₁, t₂, t₃, t₄, wk_subst_lift]; rfl

theorem backPt_subst : (backPt X a).subst (lift (lift (lift σ))) =
    backPt (X.subst (lift (lift σ))) (a.subst σ) := by
  rw [backPt, backPt, ← backFn_subst, ← wk_subst_lift]; rfl

theorem backWay_subst : (backWay X a).subst (lift (lift (lift σ))) =
    backWay (X.subst (lift (lift σ))) (a.subst σ) := by
  rw [backWay, backWay, ← backFn_subst, ← wk_subst_lift]; rfl

end Natural

end Fill

end ComputationalPaths.DependentPath
