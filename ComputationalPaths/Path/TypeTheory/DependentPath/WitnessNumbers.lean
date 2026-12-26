/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessTriangle

/-!
# The rules for numbers respect witnesses

* `TmOk.zero`, `TmOk.succ`: numerals.
* `Moves.congr_wk`: connected paths move the witnesses of a term over the end in the same way.
* `RecData.point`: the witnesses of a recursion at the numerals are the right ones.  This is
  an induction on the numeral.
* `TmOk.natRec`: recursion at a number `n` with the witness `k`.  A path from the numeral `k` to `n`
  moves the witness at `k` to one at `n`.  Which path does not matter, since all of them are
  connected (`connected_of_numeral`).
* `TmOk.zeroBeta`, `TmOk.succBeta`: the two computation rules.
-/

namespace ComputationalPaths.DependentPath

attribute [local irreducible] World.path

open TypedPath Judgement LiveWorld
open World hiding Hom
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ Δ' : LiveWorld S R} {Γ : Ctx S} {A B C T : Ty S} {a b n p q s t u v z : Tm S}
variable {σ : Nat → Tm S} {w : Nat → W Δ} {x y : W Δ}

/-! ## Zero and successors -/

/-- Numerals with the same witness in one world have the same witness in every world. -/
theorem W.num_congr {m n : Nat} (h : (.num m : W Δ) = .num n) : (.num m : W Δ') = .num n :=
  W.num_eq_iff.2 (W.num_eq_iff.1 h)

theorem Is.num (hN : S.Numbers) (k : Nat) : Is .nat (numeral S k) (.num k : W Δ) :=
  Is.nat.2 ⟨k, rfl, .rfl (.nat hN Δ.ok) (.numeral hN Δ.ok k)⟩

theorem TmOk.zero (hN : S.Numbers) : TmOk R Γ .zero .nat :=
  ⟨fun _ => Is.num hN 0, fun _ => trivial, fun _ _ _ => rfl⟩

/-- Successors of connected numbers are connected. -/
theorem Connected.succ (hN : S.Numbers) (e : Connected R Δ.ctx .nat a b) :
    Connected R Δ.ctx .nat (.succ a) (.succ b) :=
  let ⟨_, h⟩ := e
  ⟨_, Loops.ap_ok (Loops.Op.succ hN) h⟩

theorem TmOk.succ (hN : S.Numbers) (h : TmOk R Γ n .nat) : TmOk R Γ (.succ n) .nat := by
  refine ⟨fun {Δ σ w} e => ?_, fun _ => trivial, fun e _ θ =>
    (congrArg W.succ (h.natural e θ)).trans (W.res_succ θ _).symm⟩
  obtain ⟨k, ek, c⟩ := Is.nat.1 (h.is e)
  exact Is.nat.2 ⟨k + 1, (congrArg W.succ ek).trans (W.succ_num k), c.succ hN⟩

/-! ## Moving a term over the end of a path -/

/-- The map that sends a new path `p'` with the ends of `p` to itself. -/
def startHom (h : Δ.Has a A) (hp : Δ.Has p (.id A a b)) : Hom (Δ.path hp) (Δ.path h) :=
  Hom.pt h (Hom.back hp) (p := .var 1) (b := b.wk.wk) (by
    rw [Hom.subst_back, Hom.subst_back]; exact Hom.end_ok hp)

theorem startHom_at (h : Δ.Has a A) (hp : Δ.Has p (.id A a b)) (hq : Δ.Has q (.id A a b))
    (ht : Δ.Has t (.id (.id A a b) p q)) :
    (startHom h hp).comp (Hom.at hp ht) = Hom.at h hq := by
  refine Hom.ext (funext fun i => ?_)
  rcases i with _ | _ | i
  · rfl
  · exact Exp.wk_wk_inst₂ _ _ _
  · rfl

/-- **Connected paths move the witnesses of a term over the end in the same way.** -/
theorem Moves.congr_wk (e : Connected R Δ.ctx (.id A a b) p q) (H : Moves Δ u.wk a b p x y) :
    Moves Δ u.wk a b q x y := by
  obtain ⟨hp, hq⟩ := e.has
  obtain ⟨t, ht⟩ := e
  obtain ⟨A', T, h, hp', hv, X, hX, rfl, rfl⟩ := H
  obtain rfl := hp.regular.2.id_inv.2.1.unique h
  refine ⟨_, T, h, hq, hv, X, hX, rfl, ?_⟩
  have hr : Δ.Has (.refl p) (.id (.id A a b) p p) := .refl hp.regular.2 hp
  have E : X.res (startHom h hp) = (X.res (Hom.at h hp)).res (Hom.back hp) := by
    have h₁ := hX.res (startHom h hp)
    have h₂ := (hX.res (Hom.at h hp)).res (Hom.back hp)
    have eu : (u.wk.subst (Hom.at h hp).sub).subst (Hom.back hp).sub =
        u.wk.subst (startHom h hp).sub := by
      rw [subst_thenSub]
      simp only [Exp.wk, Exp.subst_ren]
      refine Exp.subst_congr _ ?_
      rintro (_ | i)
      · exact Hom.subst_back _ hp
      · rfl
    rw [eu] at h₂
    refine Is.base_inj hp (hv.sub (startHom h hp)) (by rw [form_subst]; exact h₁)
        (by rw [form_subst]; exact h₂) ?_
    rw [W.res_res, Hom.base, startHom_at h hp hp hr, W.res_back_at]
  have := congrArg (W.res (Hom.at hp ht)) E
  rwa [W.res_res, startHom_at h hp hq ht, W.res_back_at] at this

/-! ## Recursion -/

/-- The premises of a recursion. -/
structure RecData (R : Relations G) (Γ : Ctx S) (C : Ty S) (z s : Tm S) : Prop where
  /-- The calculus has numbers. -/
  hN : S.Numbers
  /-- The motive. -/
  tyC : TyOk R (.nat :: Γ) C
  /-- It is typed. -/
  tC : Derivable R (.ty (.nat :: Γ) C)
  /-- The case of zero. -/
  okZ : TmOk R Γ z (C.subst (inst .zero))
  /-- It is typed. -/
  tz : Derivable R (.tm Γ z (C.subst (inst .zero)))
  /-- The case of a successor. -/
  okS : TmOk R (C :: .nat :: Γ) s C.atSucc
  /-- It is typed. -/
  ts : Derivable R (.tm (C :: .nat :: Γ) s C.atSucc)

/-- The successor of the last but one variable, and the variables after it. -/
abbrev succSub (S : Families.{u} G) : Nat → Tm S := cons (.succ (.var 1)) fun i => .var (i + 2)

theorem SubstOk.atSucc (hN : S.Numbers) : SubstOk R (C :: .nat :: Γ) (.nat :: Γ) (succSub S) := by
  have ok : TmOk R (C :: .nat :: Γ) (.succ (.var 1)) .nat := .succ hN (.var (.succ .zero))
  have wk₂ : ∀ {Δ : LiveWorld S R} {σ : Nat → Tm S} {w : Nat → W Δ}, WEnv (C :: .nat :: Γ) Δ σ w →
      WEnv Γ Δ (fun i => σ (i + 2)) fun i => w (i + 2) := fun e =>
    (SubstOk.wk .nat).env ((SubstOk.wk C).env e)
  refine ⟨fun {Δ σ w} e => ?_, fun e i => ?_⟩
  · have hs : Δ.Has (.succ (σ 1)) .nat := .succ hN (e.point (.succ .zero)).has
    have : WEnv (.nat :: Γ) Δ _ _ := WEnv.cons (wk₂ e) .nat ⟨hs, ok.is e, trivial⟩
    rwa [show thenSub (succSub S) σ = cons (.succ (σ 1)) fun i => σ (i + 2) by
        funext i; cases i <;> rfl,
      show (fun i => wit (succSub S i) Δ σ w) =
        cons (wit (.succ (.var 1)) Δ σ w) fun i => w (i + 2) by funext i; cases i <;> rfl]
  · cases i with
    | zero => exact ok.natural e
    | succ i => exact fun _ => rfl

namespace RecData

variable (H : RecData R Γ C z s)
include H

/-- The typed premises in a world. -/
theorem at_ok (e : WEnv Γ Δ σ w) : Derivable R (.ty (.nat :: Δ.ctx) (C.subst (lift σ))) ∧
    Δ.Has (z.subst σ) ((C.subst (lift σ)).subst (inst .zero)) ∧
    Derivable R (.tm (C.subst (lift σ) :: .nat :: Δ.ctx) (s.subst (lift (lift σ)))
      (Ty.atSucc (C.subst (lift σ)))) := by
  have hc : Derivable R (.ctx (.nat :: Δ.ctx)) := Δ.ok.cons (.nat H.hN Δ.ok)
  have hσ : SubOk R (.nat :: Γ) (.nat :: Δ.ctx) (lift σ) := e.sub.lift (A := .nat) hc
  have hC := H.tC.subStable _ _ hc hσ
  refine ⟨hC, subst_inst C .zero σ ▸ e.tm H.tz, ?_⟩
  have := H.ts.subStable _ _ (hc.cons hC) (hσ.lift (hc.cons hC))
  rwa [Ty.atSucc_subst] at this

end RecData

theorem numeral_wk (k : Nat) : (numeral S k).wk = numeral S k := by
  rw [Exp.wk, Exp.ren_eq_subst, numeral_subst]

/-- An environment and a numeral. -/
theorem num_env (hN : S.Numbers) (e : WEnv Γ Δ σ w) (k : Nat) :
    WEnv (.nat :: Γ) Δ (cons (numeral S k) σ) (cons (.num k) w) :=
  WEnv.cons e .nat ⟨.numeral hN Δ.ok k, Is.num hN k, trivial⟩

/-- The recursion at `n`, in a world with the terms `σ` for the variables. -/
abbrev recAt (C : Ty S) (z s : Tm S) (σ : Nat → Tm S) (n : Tm S) : Tm S :=
  .natRec (C.subst (lift σ)) (z.subst σ) (s.subst (lift (lift σ))) n

/-- The same, at the variable of a new number. -/
abbrev recVar (C : Ty S) (z s : Tm S) (σ : Nat → Tm S) : Tm S :=
  recFn (C.subst (lift σ)) (z.subst σ) (s.subst (lift (lift σ)))

/-- The witness of the case of a successor, at the numeral `k` and a witness of the result for
it. -/
abbrev stepWit (Δ : LiveWorld S R) (C : Ty S) (z s : Tm S) (σ : Nat → Tm S)
    (w : Nat → W Δ) (k : Nat) (v : W Δ) : W Δ :=
  wit s Δ (cons (recAt C z s σ (numeral S k)) (cons (numeral S k) σ)) (cons v (cons (.num k) w))

/-- The witness of a recursion at the numeral `k`. -/
abbrev numWit (Δ : LiveWorld S R) (C : Ty S) (z s : Tm S) (σ : Nat → Tm S)
    (w : Nat → W Δ) (k : Nat) : W Δ :=
  recNum Δ (C.subst (lift σ)) (z.subst σ) (s.subst (lift (lift σ))) (wit z Δ σ w)
    (stepWit Δ C z s σ w) k

theorem thenSub_lift (σ τ : Nat → Tm S) :
    thenSub (lift σ) (lift τ) = lift (thenSub σ τ) := Exp.lift_subst σ τ

theorem recAt_subst (C : Ty S) (z s : Tm S) (σ τ : Nat → Tm S) (n : Tm S) :
    (recAt C z s σ n).subst τ = recAt C z s (thenSub σ τ) (n.subst τ) := by
  simp only [Exp.subst, subst_thenSub, thenSub_lift]

theorem recFn_subst (C : Ty S) (z s : Tm S) (τ : Nat → Tm S) :
    (recFn C z s).subst (lift τ) = recFn (C.subst (lift τ)) (z.subst τ)
      (s.subst (lift (lift τ))) := by
  have e₁ : ∀ {k : Kind} (u : Exp S k), (u.ren (liftRen Nat.succ)).subst (lift (lift τ)) =
      (u.subst (lift τ)).ren (liftRen Nat.succ) := fun u => by
    rw [Exp.subst_ren, Exp.ren_subst]
    refine Exp.subst_congr _ ?_
    rintro (_ | i)
    · rfl
    · change ((τ i).ren _).ren _ = ((τ i).ren _).ren _
      rw [Exp.ren_ren, Exp.ren_ren]; rfl
  have e₂ : ∀ {k : Kind} (u : Exp S k), (u.ren (liftRen (liftRen Nat.succ))).subst
      (lift (lift (lift τ))) = (u.subst (lift (lift τ))).ren (liftRen (liftRen Nat.succ)) :=
    fun u => by
    rw [Exp.subst_ren, Exp.ren_subst]
    refine Exp.subst_congr _ ?_
    rintro (_ | _ | i)
    · rfl
    · rfl
    · change (((τ i).ren _).ren _).ren _ = (((τ i).ren _).ren _).ren _
      simp only [Exp.ren_ren]; rfl
  simp only [recFn, Exp.subst, e₁, e₂, wk_subst_lift]; rfl

theorem wk_subst_inst₂ {k : Kind} (u : Exp S k) (b p : Tm S) :
    u.wk.subst (inst₂ b p) = u.subst (inst b) := by
  rw [Exp.wk, Exp.subst_ren]; rfl

theorem recFn_inst (C : Ty S) (z s b : Tm S) : (recFn C z s).subst (inst b) = .natRec C z s b := by
  have e₁ : ∀ {k : Kind} (u : Exp S k), (u.ren (liftRen Nat.succ)).subst (lift (inst b)) = u :=
    fun u => by
      rw [Exp.subst_ren]
      refine (Exp.subst_congr _ ?_).trans (Exp.subst_var u)
      rintro (_ | i) <;> rfl
  have e₂ : ∀ {k : Kind} (u : Exp S k), (u.ren (liftRen (liftRen Nat.succ))).subst
      (lift (lift (inst b))) = u := fun u => by
    rw [Exp.subst_ren]
    refine (Exp.subst_congr _ ?_).trans (Exp.subst_var u)
    rintro (_ | _ | i) <;> rfl
  have e₃ : z.wk.subst (inst b) = z := by
    rw [Exp.wk, Exp.subst_ren]; exact Exp.subst_var z
  simp only [recFn, Exp.subst, e₁, e₂, e₃]; rfl

/-- Recursion at the variable of a new number is typed. -/
theorem Derivable.recFn {Γ : Ctx S} (hN : S.Numbers) (hC : Derivable R (.ty (.nat :: Γ) C))
    (hz : Derivable R (.tm Γ z (C.subst (inst .zero))))
    (hs : Derivable R (.tm (C :: .nat :: Γ) s (Ty.atSucc C))) :
    Derivable R (.tm (.nat :: Γ) (recFn C z s) C) := by
  have hc := hz.regular.1.cons (.nat hN hz.regular.1)
  have hc₂ := hc.cons (.nat hN hc)
  have hρ := (RenOk.wk Γ (.nat : Ty S)).lift .nat
  have hC' := hC.renStable _ _ hc₂ hρ
  have hz' := hz.renStable _ _ hc (.wk Γ .nat)
  have hs' := hs.renStable _ _ (hc₂.cons hC') (hρ.lift C)
  rw [inst_ren] at hz'
  rw [Ty.atSucc_ren] at hs'
  have := Derivable.natRec hN hC' hz' hs' (.var hc .zero)
  rwa [show (C.ren (liftRen Nat.succ)).subst (inst (.var 0)) = C from ?_] at this
  rw [Exp.subst_ren]
  refine (Exp.subst_congr _ ?_).trans (Exp.subst_var C)
  rintro (_ | i) <;> rfl

theorem subst_step (s : Tm S) (a b : Tm S) (σ : Nat → Tm S) :
    (s.subst (lift (lift σ))).subst (inst₂ a b) = s.subst (cons b (cons a σ)) := by
  rw [subst_thenSub]
  refine Exp.subst_congr _ ?_
  rintro (_ | _ | i)
  · rfl
  · rfl
  · exact Exp.wk_wk_inst₂ _ _ _

/-- The right witnesses of the case of a successor are those of the result for the successor. -/
theorem fits_atSucc (hN : S.Numbers) {r n t : Tm S} {v x : W Δ} {k : Nat}
    (e : WEnv (C :: .nat :: Γ) Δ (cons r (cons n σ)) (cons v (cons (.num k) w))) :
    Fits (Ty.atSucc C) Δ (cons r (cons n σ)) (cons v (cons (.num k) w)) t x ↔
      Fits C Δ (cons (.succ n) σ) (cons (.num (k + 1)) w) t x := by
  have := fits_subst (A := C) (t := t) (x := x) (SubstOk.atSucc hN) e
  rwa [show thenSub (succSub S) (cons r (cons n σ)) = cons (.succ n) σ by
      funext i; cases i <;> rfl,
    show (fun i => wit (succSub S i) Δ (cons r (cons n σ)) (cons v (cons (.num k) w))) =
      cons (.num (k + 1)) w by
        funext i
        cases i with
        | zero => exact W.succ_num k
        | succ => rfl] at this

namespace RecData

variable (H : RecData R Γ C z s)
include H

/-- The step from `n` to its successor: the case of a successor, and the way back along the
computation rule. -/
theorem step (e : WEnv Γ Δ σ w) {k : Nat} (P₀ : Point .nat Δ σ w n (.num k))
    (P : Point C Δ (cons n σ) (cons (.num k) w) (recAt C z s σ n) x) :
    ∃ x', Moves Δ (.var 1) (recAt C z s σ (.succ n))
        ((s.subst (lift (lift σ))).subst (inst₂ n (recAt C z s σ n)))
        (.succBeta (C.subst (lift σ)) (z.subst σ) (s.subst (lift (lift σ))) n) x'
        (wit s Δ (cons (recAt C z s σ n) (cons n σ)) (cons x (cons (.num k) w))) ∧
      Point C Δ (cons (.succ n) σ) (cons (.num (k + 1)) w) (recAt C z s σ (.succ n)) x' := by
  obtain ⟨hC, hz, hs⟩ := H.at_ok e
  have e₁ : WEnv (.nat :: Γ) Δ _ _ := WEnv.cons e .nat P₀
  have e₂ : WEnv (C :: .nat :: Γ) Δ _ _ := WEnv.cons e₁ H.tyC P
  have Q := H.okS.point H.ts e₂
  have hβ : Δ.Has _ _ := .succBeta H.hN hC hz hs P₀.has
  have iQ := Q.is
  have fQ := (fits_atSucc H.hN e₂).1 Q.fits
  rw [← subst_step] at iQ fQ
  obtain ⟨c, ec, cn⟩ := Is.nat.1 P₀.is
  have e₃ : WEnv (.nat :: Γ) Δ (cons (.succ n) σ) (cons (.num (k + 1)) w) := WEnv.cons e .nat
    ⟨.succ H.hN P₀.has, Is.nat.2 ⟨c + 1, by
      rw [← W.succ_num, ← W.succ_num, ec], cn.succ H.hN⟩, trivial⟩
  obtain ⟨x', M, i⟩ := exists_bwd hβ (by
    rw [form_subst, form_subst]; rwa [Ty.atSucc, form_subst] at iQ)
  rw [form_subst, form_subst] at i
  rw [lift_inst] at hβ
  exact ⟨x', M, hβ.regular.2.id_inv.2.1, i, (M.fits_iff' H.tyC e₃ hβ).2 fQ⟩

/-- The step at zero. -/
theorem zero (e : WEnv Γ Δ σ w) : ∃ x', Moves Δ (.var 1) (recAt C z s σ .zero) (z.subst σ)
        (.zeroBeta (C.subst (lift σ)) (z.subst σ) (s.subst (lift (lift σ)))) x' (wit z Δ σ w) ∧
      Point C Δ (cons (numeral S 0) σ) (cons (.num 0) w) (recAt C z s σ (numeral S 0)) x' := by
  obtain ⟨hC, hz, hs⟩ := H.at_ok e
  have hβ : Δ.Has _ _ := .zeroBeta H.hN hC hz hs
  have f := (fits_subst (SubstOk.inst .nat (.zero H.hN) (.zero H.hN H.tz.regular.1)) e).1
      (H.okZ.fits e)
  rw [thenSub_inst, wit_inst] at f
  obtain ⟨x', M, i⟩ := exists_bwd hβ (y := wit z Δ σ w) (by
    have := H.okZ.is e
    rw [form_subst] at this
    rw [form_subst, form_subst]; exact this)
  rw [form_subst, form_subst] at i
  rw [lift_inst] at hβ
  exact ⟨x', M, hβ.regular.2.id_inv.2.1, i, (M.fits_iff' H.tyC (num_env H.hN e 0) hβ).2 f⟩

/-- **The witnesses of a recursion at the numerals are the right ones.** -/
theorem point (e : WEnv Γ Δ σ w) : ∀ k, Point C Δ (cons (numeral S k) σ) (cons (.num k) w)
    (recAt C z s σ (numeral S k)) (numWit Δ C z s σ w k)
  | 0 => by
      obtain ⟨x', M, P⟩ := H.zero e
      rwa [show numWit Δ C z s σ w 0 = x' from M.trI_eq]
  | k + 1 => by
      obtain ⟨x', M, P⟩ := H.step e ⟨.numeral H.hN Δ.ok k, Is.num H.hN k, trivial⟩ (point e k)
      rwa [show numWit Δ C z s σ w (k + 1) = x' from M.trI_eq]

theorem moves_zero (e : WEnv Γ Δ σ w) : Moves Δ (.var 1) (recAt C z s σ .zero) (z.subst σ)
    (.zeroBeta (C.subst (lift σ)) (z.subst σ) (s.subst (lift (lift σ))))
    (numWit Δ C z s σ w 0) (wit z Δ σ w) := by
  obtain ⟨x', M, P⟩ := H.zero e
  rwa [show numWit Δ C z s σ w 0 = x' from M.trI_eq]

theorem moves_succ (e : WEnv Γ Δ σ w) (k : Nat) : Moves Δ (.var 1)
    (recAt C z s σ (.succ (numeral S k)))
    ((s.subst (lift (lift σ))).subst (inst₂ (numeral S k) (recAt C z s σ (numeral S k))))
    (.succBeta (C.subst (lift σ)) (z.subst σ) (s.subst (lift (lift σ))) (numeral S k))
    (numWit Δ C z s σ w (k + 1)) (stepWit Δ C z s σ w k (numWit Δ C z s σ w k)) := by
  obtain ⟨x', M, P⟩ := H.step e ⟨.numeral H.hN Δ.ok k, Is.num H.hN k, trivial⟩ (H.point e k)
  rwa [show numWit Δ C z s σ w (k + 1) = x' from M.trI_eq]

/-- The environment of the case of a successor. -/
theorem step_env (e : WEnv Γ Δ σ w) (k : Nat) : WEnv (C :: .nat :: Γ) Δ
    (cons (recAt C z s σ (numeral S k)) (cons (numeral S k) σ))
    (cons (numWit Δ C z s σ w k) (cons (.num k) w)) :=
  WEnv.cons (num_env H.hN e k) H.tyC (H.point e k)

/-- These witnesses commute with maps of worlds. -/
theorem numWit_res (e : WEnv Γ Δ σ w) (θ : Hom Δ' Δ) : ∀ k,
    (numWit Δ C z s σ w k).res θ = numWit Δ' C z s (thenSub σ θ.sub) (resAll w θ) k
  | 0 => by
      have M : Moves Δ' (.var 1) _ _ _ _ _ := (H.moves_zero e).res θ
      have M' := H.moves_zero (e.res θ)
      rw [recAt_subst, subst_thenSub, ← H.okZ.natural e θ] at M
      simp only [Exp.subst, subst_thenSub, thenSub_lift] at M
      exact M.left_unique M'
  | k + 1 => by
      have M : Moves Δ' (.var 1) _ _ _ _ _ := (H.moves_succ e k).res θ
      have M' := H.moves_succ (e.res θ) k
      rw [stepWit, ← H.okS.natural (H.step_env e k) θ, thenSub_cons, thenSub_cons, resAll_cons,
        resAll_cons, numWit_res e θ k, recAt_subst, recAt_subst, numeral_subst] at M
      rw [subst_step] at M M'
      rw [subst_thenSub, thenSub_cons, thenSub_cons, recAt_subst, numeral_subst] at M
      simp only [Exp.subst, subst_thenSub, thenSub_lift,
        numeral_subst] at M
      exact M.left_unique M'

end RecData

/-- `y` is the witness of the recursion at `n`, a number with the witness `k`. -/
def RecVal (Δ : LiveWorld S R) (C : Ty S) (z s : Tm S) (σ : Nat → Tm S) (w : Nat → W Δ) (k : Nat)
    (n : Tm S) (y : W Δ) : Prop :=
  ∃ p, Δ.Has p (.id .nat (numeral S k) n) ∧
    Moves Δ (recVar C z s σ).wk (numeral S k) n p (numWit Δ C z s σ w k) y

namespace RecVal

variable {k : Nat}

theorem unique (hN : S.Numbers) (h : RecVal Δ C z s σ w k n x) (h' : RecVal Δ C z s σ w k n y) :
    x = y := by
  obtain ⟨p, hp, M⟩ := h
  obtain ⟨q, hq, M'⟩ := h'
  exact (M.congr_wk (connected_of_numeral hN hp hq)).right_unique M'

theorem res (H : RecData R Γ C z s) (e : WEnv Γ Δ σ w) (h : RecVal Δ C z s σ w k n x)
    (θ : Hom Δ' Δ) :
    RecVal Δ' C z s (thenSub σ θ.sub) (resAll w θ) k (n.subst θ.sub) (x.res θ) := by
  obtain ⟨p, hp, M⟩ := h
  have hp' := hp.sub θ
  have M' := M.res θ
  simp only [Exp.subst, numeral_subst] at hp'
  rw [wk_subst_lift, recVar, recFn_subst, subst_thenSub, subst_thenSub, subst_thenSub, thenSub_lift,
    thenSub_lift, thenSub_lift, numeral_subst, H.numWit_res e θ] at M'
  exact ⟨_, hp', M'⟩

/-- Recursion at a number moves the witness of the recursion at its numeral. -/
theorem exists_of (H : RecData R Γ C z s) (e : WEnv Γ Δ σ w)
    (hp : Δ.Has p (.id .nat (numeral S k) n)) : ∃ y,
      Moves Δ (recVar C z s σ).wk (numeral S k) n p (numWit Δ C z s σ w k) y ∧
      Point C Δ (cons n σ) (cons (.num k) w) (recAt C z s σ n) y := by
  obtain ⟨hC, hz, hs⟩ := H.at_ok e
  have h : Δ.Has (numeral S k) .nat := .numeral H.hN Δ.ok k
  have hv : (Δ.path h).Has (recVar C z s σ).wk (C.subst (lift σ)).wk :=
    LiveWorld.wk_tm h (.recFn H.hN hC hz hs)
  have P := H.point e k
  obtain ⟨y, M, i⟩ := Moves.exists_right h hp hv (x := numWit Δ C z s σ w k) (by
    rw [form_ren, form_subst, wk_subst_inst₂, recFn_inst]; exact P.is)
  obtain ⟨X, hX, E, eX⟩ : ∃ X : W (Δ.path h), Is .nat (.var 1) X ∧ X.res (Hom.base h) = .num k ∧
      WEnv (.nat :: Γ) (Δ.path h) (cons (.var 1) (thenSub σ (Hom.back h).sub))
        (cons X (resAll w (Hom.back h))) := exists_endEnv .nat e h (Is.num H.hN k) trivial
  have eX' : X = .num k := by
    obtain ⟨k', rfl, _⟩ := Is.nat.1 hX
    exact W.num_congr (Δ := Δ) E
  subst eX'
  have f := Moves.fits_iff H.tyC h hp eX (by rw [subst_endEnv]; exact hv) M
  rw [Hom.base, endEnv_at, endEnv_at, endEnv_wit_at, endEnv_wit_at, wk_subst_inst₂, wk_subst_inst₂,
    recFn_inst, recFn_inst] at f
  rw [form_ren, form_subst, wk_subst_inst₂, recFn_inst] at i
  refine ⟨y, M, ?_, i, f.1 P.fits⟩
  have := Derivable.natRec H.hN hC hz hs hp.regular.2.id_inv.2.2
  rwa [lift_inst] at this

theorem point (H : RecData R Γ C z s) (e : WEnv Γ Δ σ w) (h : RecVal Δ C z s σ w k n y) :
    Point C Δ (cons n σ) (cons (.num k) w) (recAt C z s σ n) y := by
  obtain ⟨p, hp, M⟩ := h
  obtain ⟨y', M', P⟩ := exists_of H e hp
  rwa [M.right_unique M']

/-- Two numerals with the same witness give the same witness of the recursion. -/
theorem unique_num (H : RecData R Γ C z s) (e : WEnv Γ Δ σ w) {k' : Nat}
    (ek : (.num k : W Δ) = .num k') (h : RecVal Δ C z s σ w k n x)
    (h' : RecVal Δ C z s σ w k' n y) : x = y := by
  obtain rfl | hc := W.num_eq_iff.1 ek
  · exact h.unique H.hN h'
  · have P := h'.point H e
    rw [← ek] at P
    exact Point.unique_or C (.inr hc) (h.point H e) P

/-- At a numeral it is the given witness. -/
theorem num (H : RecData R Γ C z s) (e : WEnv Γ Δ σ w) (k : Nat) :
    RecVal Δ C z s σ w k (numeral S k) (numWit Δ C z s σ w k) := by
  obtain ⟨hC, hz, hs⟩ := H.at_ok e
  have h : Δ.Has (numeral S k) .nat := .numeral H.hN Δ.ok k
  refine ⟨_, .refl (.nat H.hN Δ.ok) h, Moves.refl h
    (LiveWorld.wk_tm h (.recFn H.hN hC hz hs)) ?_⟩
  rw [form_ren, form_subst, wk_subst_inst₂, recFn_inst]; exact (H.point e k).is

/-- The witness of a recursion is the one at the numeral, moved to the number. -/
theorem of_wit (H : RecData R Γ C z s) (e : WEnv Γ Δ σ w) (hn : TmOk R Γ n .nat) :
    ∃ k, wit n Δ σ w = .num k ∧ RecVal Δ C z s σ w k (n.subst σ) (wit (.natRec C z s n) Δ σ w) := by
  obtain ⟨k, ek, c⟩ := Is.nat.1 (hn.is e)
  refine ⟨k, ek, ?_⟩
  obtain ⟨p, hp⟩ : ∃ p, Δ.Has p (.id .nat (numeral S k) (n.subst σ)) := c.flip
  obtain ⟨y, M, P⟩ := exists_of H e hp
  have V : RecVal Δ C z s σ w k (n.subst σ) y := ⟨p, hp, M⟩
  have : wit (.natRec C z s n) Δ σ w = y := by
    change witRec Δ (C.subst (lift σ)) _ _ _ _ _ (wit n Δ σ w) = y
    exact W.desc_eq (P.is.form_eq.trans (form_subst _ _).symm) ⟨k, ek, V⟩ fun _ ⟨_, ek', V'⟩ =>
      unique_num H e (ek'.symm.trans ek) V' V
  rwa [this]

end RecVal

/-- **Recursion on numbers.** -/
theorem TmOk.natRec (H : RecData R Γ C z s) (hn : TmOk R Γ n .nat)
    (tn : Derivable R (.tm Γ n .nat)) : TmOk R Γ (.natRec C z s n) (C.subst (inst n)) := by
  refine ⟨fun {Δ σ w} e => ?_, fun {Δ σ w} e => ?_, fun {Δ σ w} e Δ' θ => ?_⟩
  · obtain ⟨k, ek, V⟩ := RecVal.of_wit H e hn
    rw [form_subst]; exact (V.point H e).is
  · obtain ⟨k, ek, V⟩ := RecVal.of_wit H e hn
    refine (fits_subst (.inst .nat hn tn) e).2 ?_
    rw [thenSub_inst, wit_inst, ek]; exact (V.point H e).fits
  · obtain ⟨k, ek, V⟩ := RecVal.of_wit H e hn
    obtain ⟨k', ek', V'⟩ := RecVal.of_wit H (e.res θ) hn
    have : (W.num k' : W Δ') = .num k := by
      rw [← ek', hn.natural e θ, ek]; rfl
    have V₂ := V.res H e θ
    rw [subst_thenSub] at V₂
    exact V'.unique_num H (e.res θ) this V₂

/-- **The computation rule for zero.** -/
theorem TmOk.zeroBeta (H : RecData R Γ C z s) :
    TmOk R Γ (.zeroBeta C z s) (.id (C.subst (inst .zero)) (.natRec C z s .zero) z) := by
  refine .path (fun _ _ _ => rfl) fun {Δ σ w} e => ?_
  obtain ⟨k, ek, V⟩ := RecVal.of_wit H e (.zero H.hN)
  rw [V.unique_num H e (k' := 0) ek.symm (.num H e 0)]
  exact H.moves_zero e

/-- **The computation rule for successors.** -/
theorem TmOk.succBeta (H : RecData R Γ C z s) (hn : TmOk R Γ n .nat)
    (tn : Derivable R (.tm Γ n .nat)) : TmOk R Γ (.succBeta C z s n) (.id (C.subst (inst (.succ n)))
      (.natRec C z s (.succ n)) (s.subst (inst₂ n (.natRec C z s n)))) := by
  refine .path (fun _ _ _ => rfl) fun {Δ σ w} e => ?_
  obtain ⟨k, ek, V⟩ := RecVal.of_wit H e hn
  obtain ⟨k', ek', V'⟩ := RecVal.of_wit H e (.succ H.hN hn)
  have ek₁ : (W.num k' : W Δ) = .num (k + 1) := by rw [← ek', ← W.succ_num, ← ek]; rfl
  obtain ⟨p, hp, M⟩ := V
  have V : RecVal Δ C z s σ w k (n.subst σ) _ := ⟨p, hp, M⟩
  have h : Δ.Has (numeral S k) .nat := .numeral H.hN Δ.ok k
  -- the same statement at a variable number, with a path from the numeral to it
  have e₀ : WEnv Γ (Δ.path h) _ _ := e.res (Hom.back h)
  have h₁ : (Δ.path h).Has (.var 1) .nat := Hom.end_ok h
  have h₀ : (Δ.path h).Has (.var 0) (.id .nat (numeral S k) (.var 1)) := by
    have := Hom.path_ok h
    rwa [numeral_wk, numeral_wk] at this
  obtain ⟨y, My, P⟩ := RecVal.exists_of H e₀ h₀
  have Vy : RecVal (Δ.path h) C z s _ _ k (.var 1) y := ⟨_, h₀, My⟩
  have P₀ : Point .nat (Δ.path h) (thenSub σ (Hom.back h).sub) (resAll w (Hom.back h)) (.var 1)
      (.num k) := ⟨h₁, Is.nat.2 ⟨k, rfl, Connected.flip ⟨_, h₀⟩⟩, trivial⟩
  obtain ⟨x, Mx, Px⟩ := H.step e₀ P₀ P
  obtain ⟨x', Mx', Px'⟩ := RecVal.exists_of H e₀ (k := k + 1) (Loops.ap_ok (Loops.Op.succ H.hN) h₀)
  have Vx : RecVal (Δ.path h) C z s _ _ (k + 1) (.succ (.var 1)) x' :=
    ⟨_, Loops.ap_ok (Loops.Op.succ H.hN) h₀, Mx'⟩
  -- its restriction along a path `q` from the numeral
  have key : ∀ {q m : Tm S} (hq : Δ.Has q (.id .nat (numeral S k) m)),
      RecVal Δ C z s σ w k m (y.res (Hom.at h hq)) ∧
      RecVal Δ C z s σ w (k + 1) (.succ m) (x'.res (Hom.at h hq)) ∧
      Moves Δ (.var 1) (recAt C z s σ (.succ m)) (s.subst (cons (recAt C z s σ m) (cons m σ)))
        (.succBeta (C.subst (lift σ)) (z.subst σ) (s.subst (lift (lift σ))) m) (x.res (Hom.at h hq))
        (wit s Δ (cons (recAt C z s σ m) (cons m σ))
          (cons (y.res (Hom.at h hq)) (cons (.num k) w))) := by
    intro q m hq
    have a₁ : thenSub (thenSub σ (Hom.back h).sub) (Hom.at h hq).sub = σ := by
      rw [thenSub_comp, Hom.back_at, thenSub_id]
    have a₂ : resAll (resAll w (Hom.back h)) (Hom.at h hq) = w := by
      rw [resAll_comp, Hom.back_at, resAll_id]
    have b₁ := Vy.res H e₀ (Hom.at h hq)
    have b₂ := Vx.res H e₀ (Hom.at h hq)
    have b₃ : Moves Δ (.var 1) _ _ _ _ _ := Mx.res (Hom.at h hq)
    have e₂ : WEnv (C :: .nat :: Γ) (Δ.path h) _ _ := WEnv.cons (WEnv.cons e₀ .nat P₀) H.tyC P
    rw [a₁, a₂] at b₁ b₂
    rw [subst_step, ← H.okS.natural e₂ (Hom.at h hq), subst_thenSub] at b₃
    simp only [thenSub_cons, resAll_cons, recAt_subst, a₁, a₂] at b₃
    simp only [Exp.subst, subst_thenSub, thenSub_lift, a₁] at b₃
    exact ⟨b₁, b₂, b₃⟩
  have hs := (H.at_ok e).2.2
  have xx : x = x' := by
    obtain ⟨c₁, c₂, c₃⟩ := key (.refl (.nat H.hN Δ.ok) h)
    refine Is.base_inj h Px.has (by rw [form_subst]; exact Px.is)
      (by rw [form_subst]; exact Px'.is) ?_
    rw [c₁.unique H.hN (.num H e k)] at c₃
    have M := H.moves_succ e k
    rw [subst_step] at M
    exact (c₃.left_unique M).trans ((RecVal.num H e (k + 1)).unique H.hN c₂)
  subst xx
  obtain ⟨c₁, c₂, c₃⟩ := key hp
  have e₄ : wit (s.subst (inst₂ n (.natRec C z s n))) Δ σ w = _ :=
    sem_subst s (τ := inst₂ n (.natRec C z s n)) (Δ := Δ) (σ := σ) (w := w) (by
      rintro (_ | _ | i)
      · exact (TmOk.natRec H hn tn).natural e
      · exact hn.natural e
      · exact fun _ => rfl)
  rw [e₄, thenSub_inst₂, wit_inst₂, ek, V'.unique_num H e ek₁ c₂, V.unique H.hN c₁, subst_thenSub,
    thenSub_inst₂]
  exact c₃

end ComputationalPaths.DependentPath
