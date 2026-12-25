/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.PathCells
import ComputationalPaths.Path.TypeTheory.DependentPath.TriangleAll

/-!
# The eta step of pairs corrected to satisfy the triangle rule

The triangle rule for pairs compares two ways to compute the pair of the projections of a pair
`s`: by the eta step of `s`, and by the two beta steps.  Without the rule they need not agree.
This file shows that the eta step can be corrected, as one corrects an inverse of an equivalence
to get a coherent one, and says what the rule means.

* `Tm.etaCorrected`: the eta step of the pair of the projections of `s`, reversed, then the two
  beta steps, then the eta step of `s`.
* `Connected.etaCorrected_triangle`: the corrected step satisfies the triangle rule, in every
  calculus.
* `triangle_iff_pairEta`: the rule holds for all pairs of a type if and only if the eta step of a
  pair `pair a b` is the path that its two beta steps give.
* `triangle_iff_etaCorrected`: the rule holds for `s` if and only if the correction does not change
  the eta step of `s`.

So the rule does not say that a new operation exists.  It says that the eta step of the calculus is
the good one.  Without the rule both steps are there and the path between them is a new loop
(`NewLoops.lean`).  `ExtCorrected.lean` asks the same for extensionality.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ : World S R} {A B X Y : Ty S} {a b c k m p p' q q' r s x y z : Tm S}

/-! ## Cancelling -/

/-- Cancel a path on the right. -/
theorem Connected.cancel_right (hp : Δ.Has p (.id A a b)) (hp' : Δ.Has p' (.id A a b))
    (hq : Δ.Has q (.id A b c))
    (e : Connected R Δ.ctx (.id A a c) (Tm.trans A a b c p q) (Tm.trans A a b c p' q)) :
    Connected R Δ.ctx (.id A a b) p p' := by
  have h : ∀ {p}, Δ.Has p (.id A a b) → Connected R Δ.ctx (.id A a b)
      (Tm.trans A a c b (Tm.trans A a b c p q) (Tm.symm A b c q)) p := fun hp =>
    (Connected.assoc₂ hp hq hq.symm₂).then
      ((Connected.trans₂ (.self hp) (.trans_symm₂ hq)).then (.trans_refl₂ hp))
  exact (h hp).flip.then ((Connected.trans₂ e (.self hq.symm₂)).then (h hp'))

/-- Cancel a path and its inverse on the left. -/
theorem Connected.symm_trans_cancel (hp : Δ.Has p (.id A a b)) (hq : Δ.Has q (.id A b c)) :
    Connected R Δ.ctx (.id A b c) (Tm.trans A b a c (Tm.symm A a b p) (Tm.trans A a b c p q)) q :=
  (Connected.assoc₂ hp.symm₂ hp hq).flip.then
    ((Connected.trans₂ (.symm_trans₂ hp) (.self hq)).then (.refl_trans₂ hq))

/-! ## The beta path of a pair -/

theorem at₂_pairVars_eq (B : Ty S) (a b : Tm S) :
    Tm.at₂ (Tm.pairVars B) a b = .pair B a b := by
  simp only [Tm.at₂, Tm.pairVars, Exp.subst, wkUnder_lift_inst₂]; rfl

/-- The path from the pair of the projections of `pair a b` to `pair a b` that the two beta steps
give. -/
def Tm.pairBeta (A B : Ty S) (a b : Tm S) : Tm S :=
  Tm.map₂ (.sig A B) B (Tm.pairVars B) (.fst (.pair B a b)) a (.fstBeta B a b)
    (.snd (.pair B a b)) b (.sndBeta B a b)

theorem Tm.pairBeta_subst (A B : Ty S) (a b : Tm S) (σ : Nat → Tm S) :
    (Tm.pairBeta A B a b).subst σ =
      Tm.pairBeta (A.subst σ) (B.subst (lift σ)) (a.subst σ) (b.subst σ) := by
  simp only [Tm.pairBeta, Tm.map₂_subst, Tm.pairVars_subst, Exp.subst]

/-- The beta path is the computation of the pair of the projections by the beta steps. -/
theorem Tm.obsBeta_pairVars (A B : Ty S) (s : Tm S) :
    Tm.obsBeta (.sig A B) B (Tm.pairVars B) s = Tm.pairBeta A B (.fst s) (.snd s) := rfl

section Pairs

theorem World.Has.pair₁ (hB : Derivable R (ty (A :: Δ.ctx) B)) (ha : Δ.Has a A)
    (hb : Δ.Has b (B.subst (inst a))) : Δ.Has (.pair B a b) (.sig A B) :=
  .pair ha.regular.2 hB ha hb

theorem World.Has.eta₁ (hs : Δ.Has s (.sig A B)) : Δ.Has (Tm.eta B s) (.sig A B) :=
  let ⟨hA, hB⟩ := hs.regular.2.sig_inv
  .pair hA hB (.fst hA hB hs) (.snd hA hB hs)

theorem World.Has.pairBeta (hB : Derivable R (ty (A :: Δ.ctx) B)) (ha : Δ.Has a A)
    (hb : Δ.Has b (B.subst (inst a))) :
    Δ.Has (Tm.pairBeta A B a b) (.id (.sig A B) (Tm.eta B (.pair B a b)) (.pair B a b)) := by
  have hA := ha.regular.2
  have hp := World.Has.pair₁ hB ha hb
  have := Derivable.map₂ Δ.ok hA hB (World.Has.pairVars (hA := hA) (hB := hB)) (.sig hA hB)
    (.fst hA hB hp) ha (.fstBeta hA hB ha hb) (.snd hA hB hp) hb (.sndBeta hA hB ha hb)
  rwa [at₂_pairVars_eq, at₂_pairVars_eq] at this

/-- The pair of the projections of a variable. -/
theorem onWhole_pairVars (B : Ty S) : (Tm.pairVars B).onWhole = Tm.eta B.wkUnder (.var 0) := by
  simp only [Tm.onWhole, Tm.pairVars, Exp.subst]
  congr 1
  rw [Exp.ren_ren, Exp.subst_ren, Exp.wkUnder, Exp.ren_eq_subst]
  exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)

theorem eta_inst (B : Ty S) (s : Tm S) :
    (Tm.eta B.wkUnder (.var 0)).subst (inst s) = Tm.eta B s := by
  simp only [Exp.subst, wkUnder_lift_inst]; rfl

theorem World.Has.etaVar (hA : Derivable R (ty Δ.ctx A)) (hB : Derivable R (ty (A :: Δ.ctx) B)) :
    (Δ.more (.sig hA hB)).Has (Tm.eta B.wkUnder (.var 0)) (Exp.sig A B).wk :=
  World.Has.eta₁ (more_var (.sig hA hB))

/-- **The beta path of a pair is natural.**  Sent along the pair of the projections, the beta path
of `pair a b` is the beta path of the pair of the projections of `pair a b`. -/
theorem Connected.ap_pairBeta (hB : Derivable R (ty (A :: Δ.ctx) B)) (ha : Δ.Has a A)
    (hb : Δ.Has b (B.subst (inst a))) :
    Connected R Δ.ctx
      (.id (.sig A B) (Tm.eta B (Tm.eta B (.pair B a b))) (Tm.eta B (.pair B a b)))
      (Tm.ap (.sig A B) (Tm.eta B.wkUnder (.var 0)) (Tm.eta B (.pair B a b)) (.pair B a b)
        (Tm.pairBeta A B a b))
      (Tm.pairBeta A B (.fst (.pair B a b)) (.snd (.pair B a b))) := by
  have hA := ha.regular.2
  have hS := Derivable.sig hA hB
  have hp := World.Has.pair₁ hB ha hb
  have hc := (Δ.more₂ hA hB).ok
  have h₁ := Derivable.fst hA hB hp
  have h₂ := Derivable.snd hA hB hp
  have eB : (B.subst (lift fun i => .var (i + 2))) = B.wkUnder.wkUnder := by
    rw [Exp.wkUnder, Exp.wkUnder, Exp.ren_ren, Exp.ren_eq_subst]
    exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)
  have hN : (Δ.more₂ hA hB).Has
      (Tm.pairBeta A.wk.wk B.wkUnder.wkUnder (.var 1) (.var 0)) (.id (Exp.sig A B).wk.wk
        (((Tm.pairVars B).onWhole.subst (lift fun i => .var (i + 2))).subst
          (inst (Tm.pairVars B))) (Tm.pairVars B)) := by
    have hB' := Derivable.wkUnder hc (hA.wk_ty (Δ.more hA).ok) (.wkUnder (Δ.more hA).ok hA hB)
    have := World.Has.pairBeta (Δ := Δ.more₂ hA hB) hB' (.var hc (.succ .zero))
      (by rw [wkUnder_end]; exact .var hc .zero)
    have e : ((Tm.pairVars B).onWhole.subst (lift fun i => .var (i + 2))).subst
        (inst (Tm.pairVars B)) = Tm.eta B.wkUnder.wkUnder (Tm.pairVars B) := by
      rw [onWhole_pairVars]
      simp only [Exp.subst]
      congr 1
      rw [Exp.subst_subst, Exp.wkUnder, Exp.subst_ren, ← eB]
      exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)
    rw [e]; exact this
  have eN : ∀ a b, Tm.at₂ (Tm.pairBeta A.wk.wk B.wkUnder.wkUnder (.var 1) (.var 0)) a b =
      Tm.pairBeta A B a b := fun a b => by
    simp only [Tm.at₂, Tm.pairBeta_subst, Exp.wk_wk_inst₂, wkUnder_lift_inst₂]; rfl
  have sq := Square.map₂ (World.Has.pairVars (hA := hA) (hB := hB)) hS hN h₁ h₂
    (.fstBeta hA hB ha hb) (.sndBeta hA hB ha hb)
  simp only [eN, at₂_pairVars_eq, onWhole_pairVars] at sq
  have hk := World.Has.etaVar hA hB
  have hβ := World.Has.pairBeta hB ha hb
  have k₁ := World.Has.ap₁ hS hk hβ
  simp only [Square, eta_inst] at sq k₁
  exact Connected.cancel_right k₁ (.pairBeta hB h₁ h₂) hβ sq

end Pairs

/-! ## The eta step -/

section Eta

theorem onPair_pairVars_eq (B : Ty S) :
    Tm.onPair (Tm.pairVars B) = (Tm.eta B.wkUnder (.var 0)).wk := by
  simp only [Tm.onPair, Tm.pairVars, Exp.subst, Exp.wk, Exp.ren]
  congr 1
  rw [Exp.ren_ren, Exp.subst_ren, Exp.ren_eq_subst]
  exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)

/-- The computation of the pair of the projections by the eta step is the eta step, sent along
the pair of the projections. -/
theorem obsEta_pairVars (A B : Ty S) (s : Tm S) :
    Tm.obsEta A (.sig A B) B (Tm.pairVars B) s =
      Tm.ap (.sig A B) (Tm.eta B.wkUnder (.var 0)) (Tm.eta B s) s (.pairEta A B s) := by
  rw [Tm.obsEta, Tm.ap, onPair_pairVars_eq]

/-- The path from the pair of the projections of `s` to `s` that gives the triangle: the beta path,
with the eta step before and after it. -/
def Tm.etaCorrected (A B : Ty S) (s : Tm S) : Tm S :=
  Tm.trans (.sig A B) (Tm.eta B s) (Tm.eta B (Tm.eta B s)) s
    (Tm.symm (.sig A B) (Tm.eta B (Tm.eta B s)) (Tm.eta B s) (.pairEta A B (Tm.eta B s)))
    (Tm.trans (.sig A B) (Tm.eta B (Tm.eta B s)) (Tm.eta B s) s
      (Tm.pairBeta A B (.fst s) (.snd s)) (.pairEta A B s))

theorem Tm.etaCorrected_subst (A B : Ty S) (s : Tm S) (σ : Nat → Tm S) :
    (Tm.etaCorrected A B s).subst σ =
      Tm.etaCorrected (A.subst σ) (B.subst (lift σ)) (s.subst σ) := by
  simp only [Tm.etaCorrected, Tm.trans_subst, Tm.symm_subst, Tm.pairBeta_subst, Exp.subst]

theorem World.Has.pairEta₁ (hs : Δ.Has s (.sig A B)) :
    Δ.Has (.pairEta A B s) (.id (.sig A B) (Tm.eta B s) s) :=
  let ⟨hA, hB⟩ := hs.regular.2.sig_inv
  .pairEta hA hB hs

theorem World.Has.pairBeta₁ (hs : Δ.Has s (.sig A B)) :
    Δ.Has (Tm.pairBeta A B (.fst s) (.snd s))
      (.id (.sig A B) (Tm.eta B (Tm.eta B s)) (Tm.eta B s)) :=
  let ⟨hA, hB⟩ := hs.regular.2.sig_inv
  .pairBeta hB (.fst hA hB hs) (.snd hA hB hs)

theorem World.Has.etaCorrected (hs : Δ.Has s (.sig A B)) :
    Δ.Has (Tm.etaCorrected A B s) (.id (.sig A B) (Tm.eta B s) s) :=
  hs.eta₁.pairEta₁.symm₂.trans₂ (hs.pairBeta₁.trans₂ hs.pairEta₁)

/-- The eta step is natural in each path. -/
theorem Connected.pairEta_natural (hq : Δ.Has q (.id (.sig A B) x y)) :
    Connected R Δ.ctx (.id (.sig A B) (Tm.eta B x) y)
      (Tm.trans (.sig A B) (Tm.eta B x) (Tm.eta B y) y
        (Tm.ap (.sig A B) (Tm.eta B.wkUnder (.var 0)) x y q) (.pairEta A B y))
      (Tm.trans (.sig A B) (Tm.eta B x) x y (.pairEta A B x) q) := by
  have hS := hq.regular.2.id_inv.1
  obtain ⟨hA, hB⟩ := hS.sig_inv
  have hv := more_var (Δ := Δ) hS
  have := Connected.natural (m := .pairEta A.wk B.wkUnder (.var 0)) hS (.etaVar hA hB) hv
    (World.Has.pairEta₁ (A := A.wk) (B := B.wkUnder) hv) hq
  have e : ∀ s, (Exp.pairEta A.wk B.wkUnder (.var 0)).subst (inst s) = .pairEta A B s :=
    fun s => by simp only [Exp.subst, Exp.wk_inst, wkUnder_lift_inst]; rfl
  simp only [eta_inst, e] at this
  exact this.then (.trans₂ (.self (World.Has.pairEta₁ hq.regular.2.id_inv.2.1)) (.ap_id hq))

/-- Sent along the pair of the projections, the eta step of `s` is the eta step of the pair of the
projections of `s`. -/
theorem Connected.ap_pairEta (hs : Δ.Has s (.sig A B)) :
    Connected R Δ.ctx (.id (.sig A B) (Tm.eta B (Tm.eta B s)) (Tm.eta B s))
      (Tm.ap (.sig A B) (Tm.eta B.wkUnder (.var 0)) (Tm.eta B s) s (.pairEta A B s))
      (.pairEta A B (Tm.eta B s)) := by
  have hS := hs.regular.2
  obtain ⟨hA, hB⟩ := hS.sig_inv
  have k := World.Has.ap₁ hS (.etaVar hA hB) hs.pairEta₁
  simp only [eta_inst] at k
  exact .cancel_right k hs.eta₁.pairEta₁ hs.pairEta₁ (.pairEta_natural hs.pairEta₁)

/-- Paths into a pair are determined by what the pair of the projections makes of them. -/
theorem Connected.of_ap_eta (hq : Δ.Has q (.id (.sig A B) x y))
    (hq' : Δ.Has q' (.id (.sig A B) x y))
    (e : Connected R Δ.ctx (.id (.sig A B) (Tm.eta B x) (Tm.eta B y))
      (Tm.ap (.sig A B) (Tm.eta B.wkUnder (.var 0)) x y q)
      (Tm.ap (.sig A B) (Tm.eta B.wkUnder (.var 0)) x y q')) :
    Connected R Δ.ctx (.id (.sig A B) x y) q q' := by
  have hx := World.Has.pairEta₁ hq.regular.2.id_inv.2.1
  have hy := World.Has.pairEta₁ hq.regular.2.id_inv.2.2
  have h := (Connected.pairEta_natural hq).flip.then
    ((Connected.trans₂ e (.self hy)).then (.pairEta_natural hq'))
  exact (symm_trans_cancel hx hq).flip.then
    ((Connected.trans₂ (.self hx.symm₂) h).then (symm_trans_cancel hx hq'))

/-- **The corrected eta step satisfies the triangle rule**, in every calculus: the pair of the
projections computes in the same way by the corrected step and by the two beta steps. -/
theorem Connected.etaCorrected_triangle (hs : Δ.Has s (.sig A B)) :
    Connected R Δ.ctx (.id (.sig A B) (Tm.eta B (Tm.eta B s)) (Tm.eta B s))
      (Tm.map (.sig A B) (Tm.onPair (Tm.pairVars B)) (Tm.eta B s) s (Tm.etaCorrected A B s))
      (Tm.obsBeta (.sig A B) B (Tm.pairVars B) s) := by
  have hS := hs.regular.2
  obtain ⟨hA, hB⟩ := hS.sig_inv
  have hk := World.Has.etaVar hA hB
  have hs₁ := hs.eta₁
  have hs₂ := hs₁.eta₁
  have e₀ := hs.pairEta₁
  have e₁ := hs₁.pairEta₁
  have b₀ := hs.pairBeta₁
  have b₁ := hs₁.pairBeta₁
  have ap : ∀ {x y q}, Δ.Has q (.id (.sig A B) x y) → Δ.Has
      (Tm.ap (.sig A B) (Tm.eta B.wkUnder (.var 0)) x y q)
      (.id (.sig A B) (Tm.eta B x) (Tm.eta B y)) := fun h => by
    have := World.Has.ap₁ hS hk h
    rwa [eta_inst, eta_inst] at this
  rw [onPair_pairVars_eq, Tm.obsBeta_pairVars]
  change Connected R Δ.ctx _ (Tm.ap (.sig A B) (Tm.eta B.wkUnder (.var 0)) (Tm.eta B s) s _) _
  -- the beta path is natural along the eta step
  have n := Connected.natural (m := Tm.pairBeta A.wk B.wkUnder (.fst (.var 0)) (.snd (.var 0))) hS
    (.eta₁ hk) hk (World.Has.pairBeta₁ (A := A.wk) (B := B.wkUnder) (more_var hS)) e₀
  have i₂ : ∀ s, (Tm.eta B.wkUnder (Tm.eta B.wkUnder (.var 0))).subst (inst s) =
      Tm.eta B (Tm.eta B s) := fun s => by
    simp only [Exp.subst, wkUnder_lift_inst]; rfl
  have iβ : ∀ s, (Tm.pairBeta A.wk B.wkUnder (.fst (.var 0)) (.snd (.var 0))).subst (inst s) =
      Tm.pairBeta A B (.fst s) (.snd s) := fun s => by
    simp only [Tm.pairBeta_subst, Exp.subst, Exp.wk_inst, wkUnder_lift_inst]; rfl
  simp only [i₂, iβ, eta_inst] at n
  -- the eta step, sent along the pair of the projections twice
  have c := Connected.ap_comp (k := Tm.eta B.wkUnder (.var 0)) hS hk hk e₀
  have ck : (Tm.eta B.wkUnder (.var 0)).subst
      (cons (Tm.eta B.wkUnder (.var 0)) fun i => .var (i + 1)) =
      Tm.eta B.wkUnder (Tm.eta B.wkUnder (.var 0)) := by
    simp only [Exp.subst]
    congr 1
    rw [Exp.wkUnder, Exp.subst_ren, Exp.ren_eq_subst]
    exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)
  simp only [ck, eta_inst] at c
  have cg := Connected.ap_congr hS hk (.ap_pairEta hs)
  simp only [eta_inst] at cg
  have n' := (Connected.trans₂ (cg.flip.then c) (.self b₀)).then n
  -- the beta path, sent along the pair of the projections
  have hb := Connected.ap_pairBeta hB (.fst hA hB hs) (.snd hA hB hs)
  have t₁ := Connected.ap_trans hS hk e₁.symm₂ (b₀.trans₂ e₀)
  have t₂ := Connected.ap_trans hS hk b₀ e₀
  have t₃ := Connected.ap_symm hS hk e₁
  simp only [eta_inst] at t₁ t₂ t₃
  exact t₁.then ((Connected.trans₂ t₃ (t₂.then
    ((Connected.trans₂ hb (.self (ap e₀))).then n'.flip))).then (symm_trans_cancel (ap e₁) b₀))

/-- **What the triangle rule says.**  The rule holds for all pairs of a type if and only if the
eta step of a pair `pair a b` is the path that its two beta steps give. -/
theorem triangle_iff_pairEta (hA : Derivable R (ty Δ.ctx A))
    (hB : Derivable R (ty (A :: Δ.ctx) B)) :
    (∀ s, Δ.Has s (.sig A B) →
      Connected R Δ.ctx (.id (.sig A B) (Tm.eta B (Tm.eta B s)) (Tm.eta B s))
        (Tm.obsEta A (.sig A B) B (Tm.pairVars B) s)
        (Tm.obsBeta (.sig A B) B (Tm.pairVars B) s)) ↔
    ∀ a b, Δ.Has a A → Δ.Has b (B.subst (inst a)) →
      Connected R Δ.ctx (.id (.sig A B) (Tm.eta B (.pair B a b)) (.pair B a b))
        (.pairEta A B (.pair B a b)) (Tm.pairBeta A B a b) := by
  constructor
  · intro h a b ha hb
    have hp := World.Has.pair₁ hB ha hb
    have := h _ hp
    rw [obsEta_pairVars] at this
    exact .of_ap_eta hp.pairEta₁ (.pairBeta hB ha hb)
      (this.then (Connected.ap_pairBeta hB ha hb).flip)
  · intro h s hs
    rw [obsEta_pairVars]
    exact (Connected.ap_pairEta hs).then (h _ _ (.fst hA hB hs) (.snd hA hB hs))

/-- The corrected eta step of a pair is the path that its two beta steps give. -/
theorem Connected.etaCorrected_pair (hB : Derivable R (ty (A :: Δ.ctx) B)) (ha : Δ.Has a A)
    (hb : Δ.Has b (B.subst (inst a))) :
    Connected R Δ.ctx (.id (.sig A B) (Tm.eta B (.pair B a b)) (.pair B a b))
      (Tm.etaCorrected A B (.pair B a b)) (Tm.pairBeta A B a b) := by
  have hp := World.Has.pair₁ hB ha hb
  have := Connected.etaCorrected_triangle hp
  rw [onPair_pairVars_eq] at this
  exact .of_ap_eta hp.etaCorrected (.pairBeta hB ha hb)
    (this.then (Connected.ap_pairBeta hB ha hb).flip)

/-- The triangle rule holds for `s` if and only if the correction does not change the eta step
of `s`. -/
theorem triangle_iff_etaCorrected (hs : Δ.Has s (.sig A B)) :
    Connected R Δ.ctx (.id (.sig A B) (Tm.eta B (Tm.eta B s)) (Tm.eta B s))
        (Tm.obsEta A (.sig A B) B (Tm.pairVars B) s)
        (Tm.obsBeta (.sig A B) B (Tm.pairVars B) s) ↔
      Connected R Δ.ctx (.id (.sig A B) (Tm.eta B s) s) (.pairEta A B s)
        (Tm.etaCorrected A B s) := by
  have t := Connected.etaCorrected_triangle hs
  rw [onPair_pairVars_eq] at t
  rw [obsEta_pairVars]
  refine ⟨fun h => .of_ap_eta hs.pairEta₁ hs.etaCorrected (h.then t.flip), fun h => ?_⟩
  obtain ⟨hA, hB⟩ := hs.regular.2.sig_inv
  have := Connected.ap_congr hs.regular.2 (.etaVar hA hB) h
  simp only [eta_inst] at this
  exact this.then t

end Eta

end ComputationalPaths.DependentPath
