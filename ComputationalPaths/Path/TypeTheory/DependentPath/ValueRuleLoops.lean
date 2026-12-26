/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.ValueRuleLocal

/-!
# Loops with a prescribed value at one point

Let `s y` be a term of type `B y` with a new variable `y : A`, let `z : A` be a point, and let `h y`
be a loop at `s y` for each `y`.  Extensionality gives a loop at the function `λ y. s y` whose value
at `z` is `h z`, up to conjugation by a loop that does not depend on `h`
(`World.Lifts.exists_local`).

The idea is Voevodsky's, for a theory where beta is an equation: give the values more structure, so
that extensionality for the richer type controls them.  Here the points `v` of `B y` get a family of
paths, for `p : z = y`, from `v` to the transport of `s z` along `p`.  The term `s y` has such a
family, and it has another one that starts with `h`.  The two are connected as points with families
of paths, by `h y`.  So `ValueRuleLocal.lean` gives a path whose value agrees with `h` at `z`.
Its ends are first components of pairs, which are `s y` only up to beta steps.
`World.Lifts.here` compares the ends of the two sides, by induction on the loop `h z`.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World CategoryTheory
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ Δ' : World S R} {A B X Z : Ty S}
variable {a b c d f g h l m m' p q r s t t' u v v' w w' z W δ : Tm S}

/-! ## Substitution -/

theorem Tm.withPaths_subst (B Z : Ty S) (W v t : Tm S) (σ : Nat → Tm S) :
    (Tm.withPaths B Z W v t).subst σ = Tm.withPaths (B.subst σ) (Z.subst σ) (W.subst (lift σ))
      (v.subst σ) (t.subst (lift σ)) := by
  simp only [Tm.withPaths, Exp.subst, Ty.cone_subst, wk_subst_lift]

theorem Tm.pointAt_subst (A B Z : Ty S) (W v t : Tm S) (σ : Nat → Tm S) :
    (Tm.pointAt A B Z W v t).subst (lift σ) = Tm.pointAt (A.subst σ) (B.subst (lift σ))
      (Z.subst (lift σ)) (W.subst (lift (lift σ))) (v.subst (lift σ))
      (t.subst (lift (lift σ))) := by
  simp only [Tm.pointAt, Exp.subst, wk_subst_lift, Tm.withPaths_subst, Ty.cone_subst, lift_zero]

theorem Tm.pointPath_subst (A B Z : Ty S) (W v t : Tm S) (σ : Nat → Tm S) :
    (Tm.pointPath A B Z W v t).subst (lift σ) = Tm.pointPath (A.subst σ) (B.subst (lift σ))
      (Z.subst (lift σ)) (W.subst (lift (lift σ))) (v.subst (lift σ))
      (t.subst (lift (lift σ))) := by
  simp only [Tm.pointPath, Tm.trans_subst, Tm.pointAt_subst, Tm.ap_subst, Exp.subst, wk_subst_lift,
    Tm.withPaths_subst, Tm.betaVar_subst, Ty.cone_subst, lift_zero]

/-! ## Transport from a point -/

/-- The type of the paths from `z`, for a new end. -/
abbrev Ty.from (A : Ty S) (z : Tm S) : Ty S := .id A.wk z.wk (.var 0)

/-- The transport of `u` along a new path from `z`. -/
def Tm.carry (B : Ty S) (z u : Tm S) : Tm S :=
  Tm.transport B.wkUnder.wkUnder z.wk.wk (.var 1) (.var 0) u.wk.wk

/-- The transport of a new point along the path before it. -/
def Tm.carryVar (B : Ty S) (z : Tm S) : Tm S :=
  Tm.transport B.wkUnder.wkUnder.wkUnder z.wk.wk.wk (.var 2) (.var 1) (.var 0)

/-- The path from `s` to the transport of `u`, along `δ` and then the transport of `l`. -/
def Tm.carried (B : Ty S) (s z δ u l : Tm S) : Tm S :=
  Tm.trans B.wk s.wk (Tm.carry B z (s.subst (inst z))) (Tm.carry B z u) δ
    (Tm.ap B.wk (Tm.carryVar B z) (s.subst (inst z)).wk.wk u.wk.wk l.wk.wk)

theorem Tm.carry_subst (B : Ty S) (z u : Tm S) (σ : Nat → Tm S) :
    (Tm.carry B z u).subst (lift (lift σ)) =
      Tm.carry (B.subst (lift σ)) (z.subst σ) (u.subst σ) := by
  simp only [Tm.carry, Tm.transport_subst, Exp.wkUnder, wkUnder_subst, wk_subst_lift]
  rfl

theorem Tm.carryVar_subst (B : Ty S) (z : Tm S) (σ : Nat → Tm S) :
    (Tm.carryVar B z).subst (lift (lift (lift σ))) =
      Tm.carryVar (B.subst (lift σ)) (z.subst σ) := by
  simp only [Tm.carryVar, Tm.transport_subst, Exp.wkUnder, wkUnder_subst, wk_subst_lift]
  rfl

theorem Tm.carried_subst (B : Ty S) (s z δ u l : Tm S) (σ : Nat → Tm S) :
    (Tm.carried B s z δ u l).subst (lift (lift σ)) = Tm.carried (B.subst (lift σ))
      (s.subst (lift σ)) (z.subst σ) (δ.subst (lift (lift σ))) (u.subst σ) (l.subst σ) := by
  simp only [Tm.carried, Tm.trans_subst, Tm.ap_subst, Tm.carry_subst, Tm.carryVar_subst,
    wk_subst_lift, inst_subst₁]

theorem Tm.carry_inst₂ (B : Ty S) (z u b p : Tm S) :
    (Tm.carry B z u).subst (inst₂ b p) = Tm.transport B z b p u := by
  simp only [Tm.carry, Tm.transport_subst, wkUnder_lift_inst₂, Exp.wk_wk_inst₂, Exp.subst,
    inst₂_one, inst₂_zero]

theorem Tm.carryVar_inst (B : Ty S) (z u : Tm S) :
    (Tm.carryVar B z).subst (inst u.wk.wk) = Tm.carry B z u := by
  simp only [Tm.carryVar, Tm.carry, Tm.transport_subst, wkUnder_lift_inst, Exp.wk_inst, Exp.subst]
  rfl

theorem Tm.carryVar_inst₂ (B : Ty S) (z b p : Tm S) :
    (Tm.carryVar B z).subst (lift (inst₂ b p)) =
      Tm.transport B.wkUnder z.wk b.wk p.wk (.var 0) := by
  simp only [Tm.carryVar, Tm.transport_subst, Exp.wkUnder, wkUnder_subst, wk_subst_lift,
    Exp.wk_wk_inst₂, Exp.subst]
  congr 1
  exact congrArg (fun T : Ty S => T.ren (liftRen Nat.succ)) (wkUnder_lift_inst₂ B b p)

section Carry

variable (hA : Derivable R (ty Δ.ctx A)) (hB : Derivable R (ty (Δ.more hA).ctx B))
  (hz : Δ.Has z A)
include hA hB hz

omit hB in
theorem Ty.from_ok : Derivable R (ty (Δ.more hA).ctx (Ty.from A z)) :=
  .id (hA.wk_ty (Δ.more hA).ok) (Has.more hz hA) (more_var hA)

theorem World.Has.carry (hu : Δ.Has u (B.subst (inst z))) :
    ((Δ.more hA).more (Ty.from_ok hA hz)).Has (Tm.carry B z u) B.wk := by
  have := Derivable.transport (Δ.path hz).ok ((hA.wk_ty (Δ.more hA).ok).wk_ty (Δ.path hz).ok)
    (.wkUnder₂ Δ.ok hA hz hB) (hz.wk₂ hz) (Hom.end_ok hz) (Hom.path_ok hz) (x := u.wk.wk) (by
      have := hu.wk₂ hz
      rwa [← wkUnder_inst, ← wkUnder_inst] at this)
  rwa [wkUnder_end] at this

theorem World.Has.carryVar
    (hY : Derivable R (ty (Δ.path hz).ctx (B.subst (inst z)).wk.wk)) :
    ((Δ.path hz).more hY).Has (Tm.carryVar B z) B.wk.wk := by
  have hc := ((Δ.path hz).more hY).ok
  have hA₂ := (hA.wk_ty (Δ.more hA).ok).wk_ty (Δ.path hz).ok
  have hv : ((Δ.path hz).more hY).Has (.var 0)
      (B.wkUnder.wkUnder.wkUnder.subst (inst z.wk.wk.wk)) := by
    rw [wkUnder_inst, wkUnder_inst, wkUnder_inst]; exact more_var hY
  have := Derivable.transport hc (hA₂.wk_ty hc) (.wkUnder hc hA₂ (.wkUnder₂ Δ.ok hA hz hB))
    (Has.more (hz.wk₂ hz) hY) (Has.more (Hom.end_ok hz) hY) (Has.more (Hom.path_ok hz) hY) hv
  have e : B.wkUnder.wkUnder.wkUnder.subst (inst (.var 2)) = B.wk.wk := by
    rw [show (Exp.var 2 : Tm S) = (Exp.var 1 : Tm S).wk from rfl, wkUnder_inst, wkUnder_end]
  change ((Δ.path hz).more hY).Has _ (B.wkUnder.wkUnder.wkUnder.subst (inst (.var 2))) at this
  rwa [e] at this

end Carry

/-! ## The point `s` with its paths to a transport -/

/-- The value at the newest variable of `λ y. (s y, paths)`, where the paths go to the transports of
`u` and start with `l`. -/
def Tm.here (A B : Ty S) (s z δ u l : Tm S) : Tm S :=
  Tm.pointAt A B (Ty.from A z) (Tm.carry B z u) s (Tm.carried B s z δ u l)

/-- The path from `Tm.here` to `s`. -/
def Tm.herePath (A B : Ty S) (s z δ u l : Tm S) : Tm S :=
  Tm.pointPath A B (Ty.from A z) (Tm.carry B z u) s (Tm.carried B s z δ u l)

theorem Tm.here_subst (A B : Ty S) (s z δ u l : Tm S) (σ : Nat → Tm S) :
    (Tm.here A B s z δ u l).subst (lift σ) = Tm.here (A.subst σ) (B.subst (lift σ))
      (s.subst (lift σ)) (z.subst σ) (δ.subst (lift (lift σ))) (u.subst σ) (l.subst σ) := by
  simp only [Tm.here, Tm.pointAt_subst, Tm.carry_subst, Tm.carried_subst, Exp.subst, wk_subst_lift,
    lift_zero]

theorem Tm.herePath_subst (A B : Ty S) (s z δ u l : Tm S) (σ : Nat → Tm S) :
    (Tm.herePath A B s z δ u l).subst (lift σ) = Tm.herePath (A.subst σ) (B.subst (lift σ))
      (s.subst (lift σ)) (z.subst σ) (δ.subst (lift (lift σ))) (u.subst σ) (l.subst σ) := by
  simp only [Tm.herePath, Tm.pointPath_subst, Tm.carry_subst, Tm.carried_subst, Exp.subst,
    wk_subst_lift, lift_zero]

section Here

variable (hF : S.Functions) (hA : Derivable R (ty Δ.ctx A)) (hs : (Δ.more hA).Has s B)
  (hz : Δ.Has z A) (hδ : Derivable R (tm (Ty.from A z :: A :: Δ.ctx) δ
    (.id B.wk s.wk (Tm.carry B z (s.subst (inst z))))))
include hA hs hz hδ

theorem World.Has.carried (hl : Δ.Has l (.id (B.subst (inst z)) (s.subst (inst z)) u)) :
    ((Δ.more hA).more (Ty.from_ok hA hz)).Has (Tm.carried B s z δ u l)
      (.id B.wk s.wk (Tm.carry B z u)) := by
  have hB := hs.regular.2
  have hY := hl.regular.2.id_inv.1
  have hY' := (hY.wk_ty (Δ.more hA).ok).wk_ty (Δ.path hz).ok
  have hk := World.Has.carryVar hA hB hz hY'
  have := World.Has.ap₁ (hY := hY') (hB.wk_ty (Δ.path hz).ok) hk (hl.wk₂ hz)
  rw [Tm.carryVar_inst, Tm.carryVar_inst] at this
  exact World.Has.trans₂ (Δ := Δ.path hz) hδ this

include hF

theorem World.Has.herePath (hl : Δ.Has l (.id (B.subst (inst z)) (s.subst (inst z)) u)) :
    (Δ.more hA).Has (Tm.herePath A B s z δ u l) (.id B (Tm.here A B s z δ u l) s) :=
  World.Has.pointPath hF hA hs.regular.2 (Ty.from_ok hA hz)
    (World.Has.carry hA hs.regular.2 hz hl.regular.2.id_inv.2.2)
    (World.Has.carried hA hs hz hδ hl) hs

/-- The functions given by `Tm.here` for `l` and for `refl` are connected, by a path whose value is
the obvious one. -/
theorem World.Lifts.here (hl : Δ.Has l (.id (B.subst (inst z)) (s.subst (inst z)) u)) :
    Δ.Lifts A B (Tm.here A B s z δ (s.subst (inst z)) (.refl (s.subst (inst z))))
      (Tm.here A B s z δ u l)
      (Tm.trans B (Tm.here A B s z δ (s.subst (inst z)) (.refl (s.subst (inst z)))) s
        (Tm.here A B s z δ u l)
        (Tm.herePath A B s z δ (s.subst (inst z)) (.refl (s.subst (inst z))))
        (Tm.symm B (Tm.here A B s z δ u l) s (Tm.herePath A B s z δ u l))) := by
  obtain ⟨hBz, hsz, -⟩ := hl.regular.2.id_inv
  have hsz : Δ.Has (s.subst (inst z)) (B.subst (inst z)) := hsz
  have hB := hs.regular.2
  let D := Δ.path hsz
  let β := Hom.back hsz
  have hA' : Derivable R (ty D.ctx (A.subst β.sub)) := hA.subStable _ _ D.ok β.ok
  have hs' : (D.more hA').Has (s.subst (lift β.sub)) (B.subst (lift β.sub)) :=
    hs.sub (Hom.under β hA hA')
  have hz' : D.Has (z.subst β.sub) (A.subst β.sub) := hz.sub β
  have hfrom := Ty.from_ok hA hz
  have hfrom' : Derivable R (ty (D.more hA').ctx ((Ty.from A z).subst (lift β.sub))) :=
    hfrom.subStable _ _ (D.more hA').ok (Hom.under β hA hA').ok
  have eF : (Ty.from A z).subst (lift β.sub) = Ty.from (A.subst β.sub) (z.subst β.sub) := by
    simp only [Exp.subst, wk_subst_lift, lift_zero]
  have hδ' : Derivable R (tm (Ty.from (A.subst β.sub) (z.subst β.sub) :: A.subst β.sub :: D.ctx)
      (δ.subst (lift (lift β.sub))) (.id (B.subst (lift β.sub)).wk (s.subst (lift β.sub)).wk
        (Tm.carry (B.subst (lift β.sub)) (z.subst β.sub)
          ((s.subst (lift β.sub)).subst (inst (z.subst β.sub)))))) := by
    have := hδ.subStable _ _ ((D.more hA').more hfrom').ok
      (Hom.under (Hom.under β hA hA') hfrom hfrom').ok
    change Derivable R (tm ((Ty.from A z).subst (lift β.sub) :: A.subst β.sub :: D.ctx)
      (δ.subst (lift (lift β.sub))) (Exp.subst _ (lift (lift β.sub)))) at this
    rw [eF] at this
    simpa only [Exp.subst, wk_subst_lift, Tm.carry_subst, inst_subst₁] using this
  have hl' : D.Has (.var 0) (.id ((B.subst (lift β.sub)).subst (inst (z.subst β.sub)))
      ((s.subst (lift β.sub)).subst (inst (z.subst β.sub))) (.var 1)) := by
    have := Hom.path_ok hsz
    rwa [← Hom.subst_back _ hsz, ← Hom.subst_back _ hsz, inst_subst₁, inst_subst₁] at this
  have h₀ := World.Has.herePath hF hA hs hz hδ (.refl hBz hsz)
  have h₀' : (D.more hA').Has ((Tm.herePath A B s z δ (s.subst (inst z))
      (.refl (s.subst (inst z)))).subst (lift β.sub)) (.id (B.subst (lift β.sub))
        ((Tm.here A B s z δ (s.subst (inst z)) (.refl (s.subst (inst z)))).subst (lift β.sub))
        (s.subst (lift β.sub))) := h₀.sub (Hom.under β hA hA')
  have h₁' := World.Has.herePath hF hA' hs' hz' hδ' hl'
  have := World.Lifts.along hF hsz hA' (World.Has.trans₂ h₀' h₁'.symm₂) hl (by
    simp only [Tm.trans_subst, Tm.symm_subst, Tm.here_subst, Tm.herePath_subst, β, back_inst₂,
      back_inst₂_lift, back_inst₂_lift₂, Exp.subst, inst₂_one, inst₂_zero]
    exact (World.Lifts.refl hF hA h₀.regular.2.id_inv.2.1).congr hF hA
      (Connected.trans_symm₂ (Δ := Δ.more hA) h₀).flip)
  simpa only [Tm.trans_subst, Tm.symm_subst, Tm.here_subst, Tm.herePath_subst, β, back_inst₂,
      back_inst₂_lift, back_inst₂_lift₂, Exp.subst, inst₂_one, inst₂_zero] using this

end Here

/-! ## Loops with a prescribed value at one point -/

/-- **There is a path from `s` to a transport of its value at `z` that is trivial at `z`.** -/
theorem World.exists_carry (hA : Derivable R (ty Δ.ctx A)) (hs : (Δ.more hA).Has s B)
    (hz : Δ.Has z A) : ∃ δ, Derivable R (tm (Ty.from A z :: A :: Δ.ctx) δ
      (.id B.wk s.wk (Tm.carry B z (s.subst (inst z))))) ∧
      ∀ h, (Δ.more hA).Has h (.id B s s) →
        Connected R (Ty.from A z :: A :: Δ.ctx) (.id B.wk s.wk (Tm.carry B z (s.subst (inst z))))
          (Tm.carried B s z δ (s.subst (inst z)) (h.subst (inst z)))
          (Tm.trans B.wk s.wk s.wk (Tm.carry B z (s.subst (inst z))) h.wk
            (Tm.carried B s z δ (s.subst (inst z)) (.refl (s.subst (inst z))))) := by
  have hB := hs.regular.2
  have hsz : Δ.Has (s.subst (inst z)) (B.subst (inst z)) := hs.sub (Hom.put hz)
  have hY := hsz.regular.2
  have hc := World.Has.carry hA hB hz hsz
  have hT : Derivable R (ty (Δ.path hz).ctx
      (.id B.wk s.wk (Tm.carry B z (s.subst (inst z))))) :=
    .id hc.regular.2 (Has.more hs (Ty.from_ok hA hz)) hc
  -- the transport of a variable along `refl`
  have hx := more_var hY
  have hBw : Derivable R (ty (A.wk :: (Δ.more hY).ctx) B.wkUnder) :=
    .wkUnder (Δ.more hY).ok hA hB
  have hr : Δ.Has (.refl z) (.id A z z) := .refl hA hz
  obtain ⟨τ, hτ⟩ := Connected.transport_refl (Δ.more hY).ok (hA.wk_ty (Δ.more hY).ok) hBw
    (Has.more hz hY) (x := .var 0) (by rw [wkUnder_inst]; exact hx)
  rw [wkUnder_inst] at hτ
  have hτ : (Δ.more hY).Has τ (.id (B.subst (inst z)).wk
      (Tm.transport B.wkUnder z.wk z.wk (.refl z.wk) (.var 0)) (.var 0)) := hτ
  have hk := hτ.regular.2.id_inv.2.1
  have ek : ∀ u : Tm S, (Tm.transport B.wkUnder z.wk z.wk (.refl z.wk) (.var 0)).subst (inst u) =
      Tm.transport B z z (.refl z) u := fun u => by
    simp only [Tm.transport_subst, wkUnder_lift_inst, Exp.wk_inst, Exp.subst, inst_zero]
  have hτ₀ : Δ.Has (τ.subst (inst (s.subst (inst z)))) (.id (B.subst (inst z))
      (Tm.transport B z z (.refl z) (s.subst (inst z))) (s.subst (inst z))) := by
    have := World.Has.sub hτ (Hom.put hsz)
    change Δ.Has _ (Exp.subst (.id _ _ _) (inst _)) at this
    rwa [Exp.subst, ek, Exp.wk_inst] at this
  obtain ⟨δ, hδ, e⟩ := exists_over hz hT (t := Tm.symm (B.subst (inst z))
      (Tm.transport B z z (.refl z) (s.subst (inst z))) (s.subst (inst z))
      (τ.subst (inst (s.subst (inst z))))) (by
    simp only [Exp.subst, Exp.wk_inst₂, Tm.carry_inst₂]
    exact hτ₀.symm₂)
  refine ⟨δ, hδ, fun h hh => ?_⟩
  simp only [Exp.subst, Exp.wk_inst₂, Tm.carry_inst₂] at e
  have hh₀ : Δ.Has (h.subst (inst z)) (.id (B.subst (inst z)) (s.subst (inst z))
    (s.subst (inst z))) := hh.sub (Hom.put hz)
  have hrf : Δ.Has (.refl (s.subst (inst z))) (.id (B.subst (inst z)) (s.subst (inst z))
    (s.subst (inst z))) := .refl hY hsz
  refine connected_of_base hz (World.Has.carried hA hs hz hδ hh₀)
    (World.Has.trans₂ (Δ := Δ.path hz) (Has.more hh (Ty.from_ok hA hz))
      (World.Has.carried hA hs hz hδ hrf)) ?_
  change Connected R Δ.ctx (Exp.subst _ (inst₂ z (.refl z))) (Exp.subst _ (inst₂ z (.refl z)))
    (Exp.subst _ (inst₂ z (.refl z)))
  simp only [Tm.carried, Tm.trans_subst, Tm.ap_subst, Exp.subst, Exp.wk_inst₂, Tm.carry_inst₂,
    Tm.carryVar_inst₂, Exp.wk_inst]
  have hδ₀ : Δ.Has _ _ := e.has.1
  have hap : ∀ {q : Tm S}, Δ.Has q (.id (B.subst (inst z)) (s.subst (inst z))
      (s.subst (inst z))) → Δ.Has (Tm.ap (B.subst (inst z))
        (Tm.transport B.wkUnder z.wk z.wk (.refl z.wk) (.var 0)) (s.subst (inst z))
        (s.subst (inst z)) q) (.id (B.subst (inst z))
          (Tm.transport B z z (.refl z) (s.subst (inst z)))
          (Tm.transport B z z (.refl z) (s.subst (inst z)))) := fun hq => by
    have := World.Has.ap₁ (hY := hY) hY hk hq
    rwa [ek] at this
  have n := Connected.natural (hY := hY) hY hk hx hτ hh₀
  rw [ek] at n
  have hv := World.Has.ap₁ (hY := hY) (k := .var 0) hY hx hh₀
  have hv : Δ.Has _ (.id (B.subst (inst z)) (s.subst (inst z)) (s.subst (inst z))) := hv
  have n' := (cl_eq_iff ((hap hh₀).trans₂ hτ₀) (hτ₀.trans₂ hv)).2 n
  have i : cl hv = cl hh₀ := (Connected.ap_id hh₀).cl_eq
  have r := Connected.ap_refl (hY := hY) hY hk hsz
  rw [ek] at r
  have r' : cl (hap hrf) = 𝟙 _ := r.cl_eq
  have e' : cl hδ₀ = cl hτ₀.symm₂ := e.cl_eq
  refine (cl_eq_iff (hδ₀.trans₂ (hap hh₀)) (hh₀.trans₂ (hδ₀.trans₂ (hap hrf)))).1
    (GroupoidCancel.of_comp_right (cl hτ₀) ?_)
  rw [cl_trans (hap hh₀) hτ₀, cl_trans hτ₀ hv, i] at n'
  rw [cl_trans hδ₀ (hap hh₀), cl_trans hh₀ (hδ₀.trans₂ (hap hrf)), cl_trans hδ₀ (hap hrf), r', e',
    cl_symm hτ₀, Category.assoc, n']
  cancel_inverses

/-- **Loops with a prescribed value at one point.**  Let `s y` be a term with a new variable `y`,
and `z` a point.  There is a family `w` of loops at `s`, such that for every family `h` of loops
some family `g` agrees with `h` at `z`, and `g` conjugated by `w` lifts. -/
theorem World.Lifts.exists_local (hF : S.Functions) (hA : Derivable R (ty Δ.ctx A))
    (hs : (Δ.more hA).Has s B) (hz : Δ.Has z A) : ∃ w, (Δ.more hA).Has w (.id B s s) ∧
      ∀ h, (Δ.more hA).Has h (.id B s s) → ∃ g, (Δ.more hA).Has g (.id B s s) ∧
        Connected R Δ.ctx (.id (B.subst (inst z)) (s.subst (inst z)) (s.subst (inst z)))
          (g.subst (inst z)) (h.subst (inst z)) ∧
        Δ.Lifts A B s s (Tm.trans B s s s (Tm.symm B s s w) (Tm.trans B s s s g w)) := by
  have hB := hs.regular.2
  have hZ := Ty.from_ok hA hz
  have hsz : Δ.Has (s.subst (inst z)) (B.subst (inst z)) := hs.sub (Hom.put hz)
  have hrf : Δ.Has (.refl (s.subst (inst z))) (.id (B.subst (inst z)) (s.subst (inst z))
    (s.subst (inst z))) := .refl hsz.regular.2 hsz
  obtain ⟨δ, hδ, H⟩ := World.exists_carry hA hs hz
  have hW := World.Has.carry hA hB hz hsz
  have π := World.Has.herePath hF hA hs hz hδ hrf
  have t₁ := World.Has.carried hA hs hz hδ hrf
  obtain ⟨m, hm, M⟩ := World.Lifts.exists_lift hF hA π
  refine ⟨_, π.symm₂.trans₂ hm, fun h hh => ?_⟩
  have hh₀ : Δ.Has (h.subst (inst z)) (.id (B.subst (inst z)) (s.subst (inst z))
    (s.subst (inst z))) := hh.sub (Hom.put hz)
  have π' := World.Has.herePath hF hA hs hz hδ hh₀
  have t₂ := World.Has.carried hA hs hz hδ hh₀
  obtain ⟨g, hg, eg, L⟩ := World.Lifts.exists_point hF hA hB hZ hW t₂ hs t₁ hs
    (Connected.conePair hF hB hZ hW t₂ t₁ hh (H h hh))
  have hgw : ((Δ.more hA).more hZ).Has g.wk (.id B.wk s.wk s.wk) := Has.more hg hZ
  have hhw : ((Δ.more hA).more hZ).Has h.wk (.id B.wk s.wk s.wk) := Has.more hh hZ
  have hgh : Connected R ((Δ.more hA).more hZ).ctx (.id B.wk s.wk s.wk) g.wk h.wk := by
    refine (cl_eq_iff hgw hhw).1 ?_
    have a := (cl_eq_iff (World.Has.trans₂ (Δ := (Δ.more hA).more hZ) hgw t₁)
      (World.Has.trans₂ (Δ := (Δ.more hA).more hZ) hhw t₁)).2 (Connected.then eg (H h hh))
    rw [cl_trans hgw t₁, cl_trans hhw t₁] at a
    exact GroupoidCancel.of_comp_right _ a
  refine ⟨g, hg, ?_, ?_⟩
  · have := Connected.sub (Δ := Δ.path hz) hgh (Hom.base hz)
    change Connected R Δ.ctx (Exp.subst _ (inst₂ z (.refl z))) (Exp.subst _ (inst₂ z (.refl z)))
      (Exp.subst _ (inst₂ z (.refl z))) at this
    simpa only [Exp.subst, Exp.wk_inst₂] using this
  · have K := World.Lifts.here hF hA hs hz hδ hh₀
    have L : Δ.Lifts A B _ _ (Tm.trans B (Tm.here A B s z δ (s.subst (inst z)) (h.subst (inst z))) s
      (Tm.here A B s z δ (s.subst (inst z)) (.refl (s.subst (inst z)))) _ _) := L
    have L' := K.trans hF hA (π.trans₂ π'.symm₂) (π'.trans₂ (hg.trans₂ π.symm₂)) L
    have L'' := (M.symm hF hA hm).trans hF hA hm.symm₂ ((π.trans₂ π'.symm₂).trans₂
      (π'.trans₂ (hg.trans₂ π.symm₂)) |>.trans₂ hm) (L'.trans hF hA ((π.trans₂ π'.symm₂).trans₂
      (π'.trans₂ (hg.trans₂ π.symm₂))) hm M)
    refine L''.congr hF hA ((cl_eq_iff (Δ := Δ.more hA)
      (hm.symm₂.trans₂ (((π.trans₂ π'.symm₂).trans₂
      (π'.trans₂ (hg.trans₂ π.symm₂))).trans₂ hm)) ((π.symm₂.trans₂ hm).symm₂.trans₂
      (hg.trans₂ (π.symm₂.trans₂ hm)))).1 ?_)
    rw [cl_trans hm.symm₂ (((π.trans₂ π'.symm₂).trans₂ (π'.trans₂ (hg.trans₂ π.symm₂))).trans₂ hm),
      cl_trans ((π.trans₂ π'.symm₂).trans₂ (π'.trans₂ (hg.trans₂ π.symm₂))) hm,
      cl_trans (π.trans₂ π'.symm₂) (π'.trans₂ (hg.trans₂ π.symm₂)), cl_trans π π'.symm₂,
      cl_trans π' (hg.trans₂ π.symm₂), cl_trans hg π.symm₂, cl_symm hm, cl_symm π, cl_symm π',
      cl_trans (π.symm₂.trans₂ hm).symm₂ (hg.trans₂ (π.symm₂.trans₂ hm)),
      cl_trans hg (π.symm₂.trans₂ hm), cl_symm (π.symm₂.trans₂ hm), cl_trans π.symm₂ hm, cl_symm π]
    cancel_inverses

end ComputationalPaths.DependentPath
