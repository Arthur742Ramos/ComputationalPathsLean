/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.ExtCorrected
import ComputationalPaths.Path.TypeTheory.DependentPath.GroupoidCancel
import ComputationalPaths.Path.TypeTheory.DependentPath.PointGroupoid

/-!
# Families of paths that are the values of a path

A path `p` from `f` to `g` has a value `f x = g x` at a new variable `x`.  A family of paths
`m x : f x = g x` is *realised* if it is connected to the family of the values of some path `p`
(`World.Realised`).  By `extBeta_iff` in `ExtCorrected.lean`, the value rule for extensionality asks
that every family is realised.

* Realised families are closed under composition, inverses, connection and moving along a path
  (`World.Realised.trans`, `symm`, `congr`, `along`).
* Extensionality gives at least one realised family between functions whose values are connected
  (`World.Realised.exists_family`).
* `World.Lifts` is the same notion for the functions `λ x. s` and `λ x. t`, stated with a path from
  the body `s` to the body `t`.  The beta steps at both ends are paths, so they appear in the
  statement (`Tm.around`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World CategoryTheory
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ : World S R} {A B X Y : Ty S} {a b f g g' h h' k m m' p q r s t u v y z : Tm S}

/-! ## Families that are the values of a path -/

theorem Tm.valueVar_eq_ap (B : Ty S) (f g p : Tm S) :
    Tm.valueVar B f g p = Tm.ap B (.app (.var 0) (.var 1)) f.wk g.wk p.wk := by
  simp only [Tm.valueVar, Tm.valueAt, wkUnder_inst_zero]; rfl

/-- The path `m x` from `f x` to `g x`, for a new variable `x`, is the value of some path from `f`
to `g`. -/
def World.Realised (Δ : World S R) (A B : Ty S) (f g m : Tm S) : Prop :=
  ∃ p, Δ.Has p (.id (.pi A B) f g) ∧
    Connected R (A :: Δ.ctx) (Ty.valuePath B f g) (Tm.valueVar B f g p) m

section Values

theorem World.Has.pathVar (hp : Δ.Has p (.id (.pi A B) f g)) (hA : Derivable R (ty Δ.ctx A)) :
    (Δ.more hA).Has p.wk (.id (Exp.pi A B).wk f.wk g.wk) := Has.more hp hA

theorem World.Has.evalVar (hf : Δ.Has f (.pi A B)) (hA : Derivable R (ty Δ.ctx A))
    (hP : Derivable R (ty (Δ.more hA).ctx (Exp.pi A B).wk)) :
    ((Δ.more hA).more hP).Has (.app (.var 0) (.var 1)) B.wk := by
  obtain ⟨hF, -, hB⟩ := hf.regular.2.pi_inv
  have hc := ((Δ.more hA).more hP).ok
  have hA' := hA.wk_ty (Δ.more hA).ok
  have := Derivable.app hF (hA'.wk_ty hc) (.wkUnder hc hA' (.wkUnder (Δ.more hA).ok hA hB))
    (.var hc .zero) (.var hc (.succ .zero))
  have e : B.wkUnder.wkUnder.subst (inst (.var 1)) = B.wk := by
    rw [Exp.wkUnder, Exp.wkUnder, Exp.ren_ren, Exp.subst_ren, Exp.wk, Exp.ren_eq_subst]
    exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)
  rwa [e] at this

theorem Tm.symm_wk (A : Ty S) (a b p : Tm S) :
    (Tm.symm A a b p).wk = Tm.symm A.wk a.wk b.wk p.wk := by
  simp only [Exp.wk, Exp.ren_eq_subst, Tm.symm_subst]

/-- The values of a composite are the composites of the values. -/
theorem Connected.valueVar_trans (hp : Δ.Has p (.id (.pi A B) f g))
    (hq : Δ.Has q (.id (.pi A B) g h)) :
    Connected R (A :: Δ.ctx) (Ty.valuePath B f h)
      (Tm.valueVar B f h (Tm.trans (.pi A B) f g h p q))
      (Tm.trans B (.app f.wk (.var 0)) (.app g.wk (.var 0)) (.app h.wk (.var 0))
        (Tm.valueVar B f g p) (Tm.valueVar B g h q)) := by
  obtain ⟨hP, hf, -⟩ := hp.regular.2.id_inv
  obtain ⟨-, hA, hB⟩ := hP.pi_inv
  have hP' := hP.wk_ty (Δ.more hA).ok
  simp only [Tm.valueVar_eq_ap, Tm.trans_wk]
  exact Connected.ap_trans (Δ := Δ.more hA) (hY := hP') hB (World.Has.evalVar hf hA hP')
    (hp.pathVar hA) (hq.pathVar hA)

/-- The values of the reverse of a path are the reverses of the values. -/
theorem Connected.valueVar_symm (hp : Δ.Has p (.id (.pi A B) f g)) :
    Connected R (A :: Δ.ctx) (Ty.valuePath B g f)
      (Tm.valueVar B g f (Tm.symm (.pi A B) f g p))
      (Tm.symm B (.app f.wk (.var 0)) (.app g.wk (.var 0)) (Tm.valueVar B f g p)) := by
  obtain ⟨hP, hf, -⟩ := hp.regular.2.id_inv
  obtain ⟨-, hA, hB⟩ := hP.pi_inv
  have hP' := hP.wk_ty (Δ.more hA).ok
  simp only [Tm.valueVar_eq_ap, Tm.symm_wk]
  exact Connected.ap_symm (Δ := Δ.more hA) (hY := hP') hB (World.Has.evalVar hf hA hP')
    (hp.pathVar hA)

end Values

namespace World.Realised

theorem trans (H : Δ.Realised A B f g m) (H' : Δ.Realised A B g h m') :
    Δ.Realised A B f h (Tm.trans B (.app f.wk (.var 0)) (.app g.wk (.var 0)) (.app h.wk (.var 0))
      m m') := by
  obtain ⟨p, hp, e⟩ := H
  obtain ⟨q, hq, e'⟩ := H'
  have hA := hp.regular.2.id_inv.1.pi_inv.2.1
  exact ⟨_, hp.trans₂ hq, Connected.then (Δ := Δ.more hA) (.valueVar_trans hp hq)
    (Connected.trans₂ (Δ := Δ.more hA) e e')⟩

theorem symm (H : Δ.Realised A B f g m) :
    Δ.Realised A B g f (Tm.symm B (.app f.wk (.var 0)) (.app g.wk (.var 0)) m) := by
  obtain ⟨p, hp, e⟩ := H
  have hA := hp.regular.2.id_inv.1.pi_inv.2.1
  exact ⟨_, hp.symm₂, Connected.then (Δ := Δ.more hA) (.valueVar_symm hp)
    (Connected.symm₂ (Δ := Δ.more hA) e)⟩

theorem congr (H : Δ.Realised A B f g m)
    (e : Connected R (A :: Δ.ctx) (Ty.valuePath B f g) m m') : Δ.Realised A B f g m' := by
  obtain ⟨p, hp, e'⟩ := H
  have hA := hp.regular.2.id_inv.1.pi_inv.2.1
  exact ⟨p, hp, Connected.then (Δ := Δ.more hA) e' e⟩

/-- A family is realised exactly when the corrected extensionality has the values it should
have. -/
theorem iff_corrected (hf : Δ.Has f (.pi A B)) (hg : Δ.Has g (.pi A B))
    (hm : Derivable R (tm (A :: Δ.ctx) m (Ty.valuePath B f g))) :
    Δ.Realised A B f g m ↔ Connected R Δ.ctx (Ty.pointwise A B f g)
      (Tm.values A B f g (Tm.extCorrected A B f g (.lam A (Ty.valuePath B f g) m)))
      (.lam A (Ty.valuePath B f g) m) := by
  obtain ⟨hF, hA, hB⟩ := hf.regular.2.pi_inv
  have hI := Ty.valuePath_ok hf hg
  have hh : Δ.Has (.lam A (Ty.valuePath B f g) m) (Ty.pointwise A B f g) := .lam hF hA hI hm
  have b := Connected.lam_app_var hF Δ.ok hA hI hm
  have he := hf.extCorrected hg hh
  have k := extCorrected_hasValues_iff hf hg hh
  constructor
  · rintro ⟨p, hp, e⟩
    have := k.2 ⟨p, hp, Connected.then (Δ := Δ.more hA) e (Connected.flip (Δ := Δ.more hA) b)⟩
    exact (connected_pi_iff hF Δ.ok hA hI he.values hh).2
      (Connected.then (Δ := Δ.more hA) (Connected.flip (Δ := Δ.more hA) he.hasValues) this)
  · intro e
    exact ⟨_, he, Connected.then (Δ := Δ.more hA) he.hasValues
      (Connected.then (Δ := Δ.more hA)
        ((connected_pi_iff hF Δ.ok hA hI he.values hh).1 e) b)⟩



theorem refl (hf : Δ.Has f (.pi A B)) :
    Δ.Realised A B f f (.refl (.app f.wk (.var 0))) :=
  ⟨_, .refl hf.regular.2 hf, .valueVar_refl hf⟩

/-- Extensionality gives a path between functions with connected values, and so some realised
family. -/
theorem exists_family (hf : Δ.Has f (.pi A B)) (hg : Δ.Has g (.pi A B))
    (hm : Derivable R (tm (A :: Δ.ctx) m (Ty.valuePath B f g))) :
    ∃ m', Derivable R (tm (A :: Δ.ctx) m' (Ty.valuePath B f g)) ∧ Δ.Realised A B f g m' := by
  obtain ⟨hF, hA, hB⟩ := hf.regular.2.pi_inv
  have hp := hf.fnExt₁ hg (.lam hF hA (Ty.valuePath_ok hf hg) hm)
  exact ⟨_, hp.valueVar, _, hp, Connected.self (Δ := Δ.more hA) hp.valueVar⟩

/-- **Families stay realised along a path.** -/
theorem along (ha : Δ.Has a X) (hf : (Δ.path ha).Has f (.pi A B))
    (hg : (Δ.path ha).Has g (.pi A B))
    (hm : Derivable R (tm (A :: (Δ.path ha).ctx) m (Ty.valuePath B f g)))
    (hp : Δ.Has p (.id X a b))
    (H : Δ.Realised (A.subst (inst₂ a (.refl a))) (B.subst (lift (inst₂ a (.refl a))))
      (f.subst (inst₂ a (.refl a))) (g.subst (inst₂ a (.refl a)))
      (m.subst (lift (inst₂ a (.refl a))))) :
    Δ.Realised (A.subst (inst₂ b p)) (B.subst (lift (inst₂ b p))) (f.subst (inst₂ b p))
      (g.subst (inst₂ b p)) (m.subst (lift (inst₂ b p))) := by
  obtain ⟨hF, hA, hB⟩ := hf.regular.2.pi_inv
  have hh : (Δ.path ha).Has (.lam A (Ty.valuePath B f g) m) (Ty.pointwise A B f g) :=
    .lam hF hA (Ty.valuePath_ok hf hg) hm
  have at_ : ∀ {b p : Tm S} (hp : Δ.Has p (.id X a b)),
      Δ.Has (f.subst (inst₂ b p)) (.pi (A.subst (inst₂ b p)) (B.subst (lift (inst₂ b p)))) ∧
      Δ.Has (g.subst (inst₂ b p)) (.pi (A.subst (inst₂ b p)) (B.subst (lift (inst₂ b p)))) ∧
      Derivable R (tm (A.subst (inst₂ b p) :: Δ.ctx) (m.subst (lift (inst₂ b p)))
        (Ty.valuePath (B.subst (lift (inst₂ b p))) (f.subst (inst₂ b p)) (g.subst (inst₂ b p)))) :=
    fun {b p} hp => by
      refine ⟨hf.sub (Hom.at ha hp), hg.sub (Hom.at ha hp), ?_⟩
      have hA' := hA.subStable _ _ Δ.ok (Hom.at ha hp).ok
      have := hm.subStable _ _ (Δ.ok.cons hA') ((Hom.at ha hp).ok.lift (Δ.ok.cons hA'))
      rwa [Ty.valuePath_subst] at this
  obtain ⟨f₀, g₀, m₀⟩ := at_ (.refl ha.regular.2 ha)
  obtain ⟨f₁, g₁, m₁⟩ := at_ hp
  have e₀ := (iff_corrected f₀ g₀ m₀).1 H
  refine (iff_corrected f₁ g₁ m₁).2 ?_
  have e₁ : ∀ σ : Nat → Tm S, Exp.subst (Ty.pointwise A B f g) σ =
      Ty.pointwise (A.subst σ) (B.subst (lift σ)) (f.subst σ) (g.subst σ) := fun σ => by
    rw [Exp.subst, Ty.valuePath_subst]
  have e₂ : ∀ σ : Nat → Tm S, Exp.subst (.lam A (Ty.valuePath B f g) m) σ = .lam (A.subst σ)
      (Ty.valuePath (B.subst (lift σ)) (f.subst σ) (g.subst σ)) (m.subst (lift σ)) := fun σ => by
    rw [Exp.subst, Ty.valuePath_subst]
  have := Connected.along hp ha (World.Has.values (World.Has.extCorrected hf hg hh)) hh (by
    rw [e₁, Tm.values_subst, Tm.extCorrected_subst, e₂]; exact e₀)
  rw [e₁, Tm.values_subst, Tm.extCorrected_subst, e₂] at this
  exact this

end World.Realised

/-! ## Families between terms under a binder -/

/-- The beta step at a new variable. -/
def Tm.betaVar (b : Tm S) : Tm S := .lamBeta (b.ren (liftRen Nat.succ)) (.var 0)

/-- The path `m` from `s` to `t`, moved along the beta steps to the values of `λ x. s` and
`λ x. t`. -/
def Tm.around (A B : Ty S) (s t m : Tm S) : Tm S :=
  Tm.trans B (.app (Exp.lam A B s).wk (.var 0)) s (.app (Exp.lam A B t).wk (.var 0)) (Tm.betaVar s)
    (Tm.trans B s t (.app (Exp.lam A B t).wk (.var 0)) m
      (Tm.symm B (.app (Exp.lam A B t).wk (.var 0)) t (Tm.betaVar t)))

theorem Tm.betaVar_subst (b : Tm S) (σ : Nat → Tm S) :
    (Tm.betaVar b).subst (lift σ) = Tm.betaVar (b.subst (lift σ)) := by
  rw [Tm.betaVar, Exp.subst, Tm.betaVar]
  congr 1
  rw [Exp.subst_ren, Exp.ren_subst]
  exact Exp.subst_congr _ (by
    rintro (_ | i)
    · rfl
    · exact ((Exp.ren_ren (σ i) Nat.succ Nat.succ).trans
        (Exp.ren_ren (σ i) Nat.succ (liftRen Nat.succ)).symm))

theorem Tm.around_subst (A B : Ty S) (s t m : Tm S) (σ : Nat → Tm S) :
    (Tm.around A B s t m).subst (lift σ) = Tm.around (A.subst σ) (B.subst (lift σ))
      (s.subst (lift σ)) (t.subst (lift σ)) (m.subst (lift σ)) := by
  simp only [Tm.around, Tm.trans_subst, Tm.symm_subst, Tm.betaVar_subst, Exp.subst, wk_subst_lift]
  rfl

theorem World.Has.betaVar (hF : S.Functions) (hA : Derivable R (ty Δ.ctx A))
    (hb : (Δ.more hA).Has b B) :
    (Δ.more hA).Has (Tm.betaVar b) (.id B (.app (Exp.lam A B b).wk (.var 0)) b) := by
  have hc := Δ.ok.cons hA
  have hB := hb.regular.2
  have := Derivable.lamBeta hF (hA.wk_ty hc) (.wkUnder hc hA hB)
    (hb.renStable _ _ (hc.cons (hA.wk_ty hc)) ((RenOk.wk Δ.ctx A).lift A)) (.var hc .zero)
  rwa [wkUnder_inst_zero, wkUnder_inst_zero] at this

theorem World.Has.around (hF : S.Functions) (hA : Derivable R (ty Δ.ctx A))
    (hm : (Δ.more hA).Has m (.id B s t)) :
    (Δ.more hA).Has (Tm.around A B s t m) (Ty.valuePath B (.lam A B s) (.lam A B t)) := by
  obtain ⟨-, hs, ht⟩ := hm.regular.2.id_inv
  exact (World.Has.betaVar hF hA hs).trans₂ (hm.trans₂ (World.Has.betaVar hF hA ht).symm₂)

theorem World.cl_around (hF : S.Functions) (hA : Derivable R (ty Δ.ctx A))
    (hm : (Δ.more hA).Has m (.id B s t)) :
    cl (Δ := Δ.more hA) (World.Has.around hF hA hm) =
      cl (World.Has.betaVar hF hA hm.regular.2.id_inv.2.1) ≫ cl hm ≫
        Groupoid.inv (cl (World.Has.betaVar hF hA hm.regular.2.id_inv.2.2)) := rfl

/-- The path `m` from `s` to `t`, under a binder, is the value of some path from `λ x. s` to
`λ x. t`, up to the beta steps at the ends. -/
def World.Lifts (Δ : World S R) (A B : Ty S) (s t m : Tm S) : Prop :=
  Δ.Realised A B (.lam A B s) (.lam A B t) (Tm.around A B s t m)

namespace World.Lifts

variable (hF : S.Functions) (hA : Derivable R (ty Δ.ctx A))
include hF hA

theorem congr (H : Δ.Lifts A B s t m) (e : Connected R (Δ.more hA).ctx (.id B s t) m m') :
    Δ.Lifts A B s t m' := by
  obtain ⟨-, hs, ht⟩ := e.has.1.regular.2.id_inv
  exact Realised.congr H (Connected.trans₂ (Δ := Δ.more hA) (.self (.betaVar hF hA hs))
    (Connected.trans₂ e (.self (World.Has.betaVar hF hA ht).symm₂)))

theorem refl (hs : (Δ.more hA).Has s B) : Δ.Lifts A B s s (.refl s) := by
  have hl : Δ.Has (.lam A B s) (.pi A B) := .lam hF hA hs.regular.2 hs
  have hb := World.Has.betaVar hF hA hs
  have hr : (Δ.more hA).Has (.refl s) (.id B s s) := .refl hs.regular.2 hs
  refine (Realised.refl hl).congr ((cl_eq_iff (Δ := Δ.more hA) (.refl hs.regular.2
    (World.Has.app_var₁ hl)) (.around hF hA hr)).1 ?_)
  rw [cl_around hF hA hr, cl_refl hr, cl_refl]
  cancel_inverses

theorem trans (hm : (Δ.more hA).Has m (.id B s t)) (hm' : (Δ.more hA).Has m' (.id B t u))
    (H : Δ.Lifts A B s t m) (H' : Δ.Lifts A B t u m') :
    Δ.Lifts A B s u (Tm.trans B s t u m m') := by
  obtain ⟨-, hs, ht⟩ := hm.regular.2.id_inv
  have hu := hm'.regular.2.id_inv.2.2
  have bs := World.Has.betaVar hF hA hs
  have bt := World.Has.betaVar hF hA ht
  have bu := World.Has.betaVar hF hA hu
  have h₁ := World.Has.around hF hA hm
  have h₂ := World.Has.around hF hA hm'
  refine (Realised.trans H H').congr ((cl_eq_iff (Δ := Δ.more hA) (h₁.trans₂ h₂)
    (.around hF hA (hm.trans₂ hm'))).1 ?_)
  rw [cl_trans (Δ := Δ.more hA) h₁ h₂, cl_around hF hA hm, cl_around hF hA hm',
    cl_around hF hA (hm.trans₂ hm'), cl_trans hm hm']
  cancel_inverses

theorem symm (hm : (Δ.more hA).Has m (.id B s t)) (H : Δ.Lifts A B s t m) :
    Δ.Lifts A B t s (Tm.symm B s t m) := by
  obtain ⟨-, hs, ht⟩ := hm.regular.2.id_inv
  have bs := World.Has.betaVar hF hA hs
  have bt := World.Has.betaVar hF hA ht
  have h₁ := World.Has.around hF hA hm
  refine (Realised.symm H).congr ((cl_eq_iff (Δ := Δ.more hA) h₁.symm₂
    (.around hF hA hm.symm₂)).1 ?_)
  rw [cl_symm (Δ := Δ.more hA) h₁, cl_around hF hA hm, cl_around hF hA hm.symm₂, cl_symm hm]
  cancel_inverses

/-- Extensionality: if there is a path from `s` to `t`, then some path between them lifts. -/
theorem exists_lift (hm : (Δ.more hA).Has m (.id B s t)) :
    ∃ m', (Δ.more hA).Has m' (.id B s t) ∧ Δ.Lifts A B s t m' := by
  obtain ⟨hB, hs, ht⟩ := hm.regular.2.id_inv
  have bs := World.Has.betaVar hF hA hs
  have bt := World.Has.betaVar hF hA ht
  obtain ⟨n, hn, H⟩ := Realised.exists_family (.lam hF hA hB hs) (.lam hF hA hB ht)
    (World.Has.around hF hA hm)
  have hn : (Δ.more hA).Has n _ := hn
  have hm' := bs.symm₂.trans₂ (hn.trans₂ bt)
  refine ⟨_, hm', H.congr ((cl_eq_iff (Δ := Δ.more hA) hn (.around hF hA hm')).1 ?_)⟩
  rw [cl_around hF hA hm', cl_trans bs.symm₂ (hn.trans₂ bt), cl_trans hn bt, cl_symm bs]
  cancel_inverses

omit hA in
/-- Lifts can be carried along a path. -/
theorem along (ha : Δ.Has a X) (hA : Derivable R (ty (Δ.path ha).ctx A))
    (hm : ((Δ.path ha).more hA).Has m (.id B s t)) (hp : Δ.Has p (.id X a b))
    (H : Δ.Lifts (A.subst (inst₂ a (.refl a))) (B.subst (lift (inst₂ a (.refl a))))
      (s.subst (lift (inst₂ a (.refl a)))) (t.subst (lift (inst₂ a (.refl a))))
      (m.subst (lift (inst₂ a (.refl a))))) :
    Δ.Lifts (A.subst (inst₂ b p)) (B.subst (lift (inst₂ b p))) (s.subst (lift (inst₂ b p)))
      (t.subst (lift (inst₂ b p))) (m.subst (lift (inst₂ b p))) := by
  obtain ⟨hB, hs, ht⟩ := hm.regular.2.id_inv
  have := Realised.along ha (.lam hF hA hB hs) (.lam hF hA hB ht) (World.Has.around hF hA hm) hp
    (by simpa only [World.Lifts, Exp.subst, Tm.around_subst] using H)
  simpa only [World.Lifts, Exp.subst, Tm.around_subst] using this

end World.Lifts

end ComputationalPaths.DependentPath
