/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.ValueRuleCones

/-!
# Paths between points with families of paths, under a binder

Let `B` be a family of types over `A`, and give the points of `B y` families of paths to fixed
points, as in `ValueRuleCones.lean`.  Two terms with a new variable `y` that are connected as points
with families of paths give two functions, and extensionality gives a path between them.  Its first
component is a path between functions into `B`.  The value of this path at `y` respects the families
of paths, although nothing is known about the values that extensionality gives
(`World.Lifts.exists_point`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World CategoryTheory
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ Δ' : World S R} {A B X Z : Ty S}
variable {a b c f g h l m m' p q r s t t' u v v' w w' z W : Tm S}

/-! ## Points with families of paths, under a binder -/

/-- The type of the points of `B` with a family of paths to `W`. -/
abbrev Ty.cones (B Z : Ty S) (W : Tm S) : Ty S := .sig B (Ty.cone Z B W)

/-- The point `v` with the family of paths `t`. -/
def Tm.withPaths (B Z : Ty S) (W v t : Tm S) : Tm S :=
  .pair (Ty.cone Z B W) v (.lam Z (.id B.wk v.wk W) t)

/-- The point of the value of `λ x. (v, t)`, as a term. -/
def Tm.pointAt (A B Z : Ty S) (W v t : Tm S) : Tm S :=
  .fst (.app (Exp.lam A (Ty.cones B Z W) (Tm.withPaths B Z W v t)).wk (.var 0))

/-- The path from `Tm.pointAt` to `v`: two beta steps. -/
def Tm.pointPath (A B Z : Ty S) (W v t : Tm S) : Tm S :=
  Tm.trans B (Tm.pointAt A B Z W v t) (.fst (Tm.withPaths B Z W v t)) v
    (Tm.ap B (.fst (.var 0))
      (.app (Exp.lam A (Ty.cones B Z W) (Tm.withPaths B Z W v t)).wk (.var 0))
      (Tm.withPaths B Z W v t) (Tm.betaVar (Tm.withPaths B Z W v t)))
    (.fstBeta (Ty.cone Z B W) v (.lam Z (.id B.wk v.wk W) t))

section Points

variable (hF : S.Functions) (hA : Derivable R (ty Δ.ctx A))
  (hB : Derivable R (ty (Δ.more hA).ctx B)) (hZ : Derivable R (ty (Δ.more hA).ctx Z))
  (hW : ((Δ.more hA).more hZ).Has W B.wk)
include hF hA hB hZ hW

theorem World.Has.withPaths (ht : ((Δ.more hA).more hZ).Has t (.id B.wk v.wk W))
    (hv : (Δ.more hA).Has v B) :
    (Δ.more hA).Has (Tm.withPaths B Z W v t) (Ty.cones B Z W) :=
  World.Has.conePair hF hB hZ hW ht hv

theorem World.Has.fstVar : ((Δ.more hA).more (Ty.cones_ok hF hB hZ hW)).Has (.fst (.var 0)) B.wk :=
  World.Has.fst₂ (B := (Ty.cone Z B W).ren (liftRen Nat.succ)) (more_var (Ty.cones_ok hF hB hZ hW))

theorem World.Has.fstBeta₂ (ht : ((Δ.more hA).more hZ).Has t (.id B.wk v.wk W))
    (hv : (Δ.more hA).Has v B) :
    (Δ.more hA).Has (.fstBeta (Ty.cone Z B W) v (.lam Z (.id B.wk v.wk W) t))
      (.id B (.fst (Tm.withPaths B Z W v t)) v) :=
  .fstBeta hB (Ty.cone_ok hF hB hZ hW) hv (by
    rw [Ty.cone_inst]; exact .lam hF hZ ht.regular.2 ht)

theorem World.Has.pointPath (ht : ((Δ.more hA).more hZ).Has t (.id B.wk v.wk W))
    (hv : (Δ.more hA).Has v B) :
    (Δ.more hA).Has (Tm.pointPath A B Z W v t) (.id B (Tm.pointAt A B Z W v t) v) :=
  World.Has.trans₂ (World.Has.ap₁ (hY := Ty.cones_ok hF hB hZ hW) hB
    (World.Has.fstVar hF hA hB hZ hW)
    (World.Has.betaVar hF hA (World.Has.withPaths hF hA hB hZ hW ht hv)))
    (World.Has.fstBeta₂ hF hA hB hZ hW ht hv)

/-- If two points with families of paths are connected, some path between the points that respects
the families lifts, up to the beta steps. -/
theorem World.Lifts.exists_point (ht : ((Δ.more hA).more hZ).Has t (.id B.wk v.wk W))
    (hv : (Δ.more hA).Has v B) (ht' : ((Δ.more hA).more hZ).Has t' (.id B.wk v'.wk W))
    (hv' : (Δ.more hA).Has v' B)
    (e : Connected R (Δ.more hA).ctx (Ty.cones B Z W) (Tm.withPaths B Z W v t)
      (Tm.withPaths B Z W v' t')) :
    ∃ g, (Δ.more hA).Has g (.id B v v') ∧
      Connected R ((Δ.more hA).more hZ).ctx (.id B.wk v.wk W)
        (Tm.trans B.wk v.wk v'.wk W g.wk t') t ∧
      Δ.Lifts A B (Tm.pointAt A B Z W v t) (Tm.pointAt A B Z W v' t')
        (Tm.trans B (Tm.pointAt A B Z W v t) v (Tm.pointAt A B Z W v' t') (Tm.pointPath A B Z W v t)
          (Tm.trans B v v' (Tm.pointAt A B Z W v' t') g
            (Tm.symm B (Tm.pointAt A B Z W v' t') v' (Tm.pointPath A B Z W v' t')))) := by
  obtain ⟨m₀, hm₀⟩ := e
  have hN := Ty.cones_ok hF hB hZ hW
  have hP := World.Has.withPaths hF hA hB hZ hW ht hv
  have hP' := World.Has.withPaths hF hA hB hZ hW ht' hv'
  have hfs := World.Has.fstVar hF hA hB hZ hW
  have hb := World.Has.fstBeta₂ hF hA hB hZ hW ht hv
  have hb' := World.Has.fstBeta₂ hF hA hB hZ hW ht' hv'
  have hβ := World.Has.betaVar hF hA hP
  have hβ' := World.Has.betaVar hF hA hP'
  obtain ⟨m, hm, p, hp, H⟩ := World.Lifts.exists_lift hF hA hm₀
  have hq : (Δ.more hA).Has (Tm.ap B (.fst (.var 0)) (Tm.withPaths B Z W v t)
      (Tm.withPaths B Z W v' t') m) (.id B (.fst (Tm.withPaths B Z W v t))
        (.fst (Tm.withPaths B Z W v' t'))) := World.Has.ap₁ (hY := hN) hB hfs hm
  have hg := hb.symm₂.trans₂ (hq.trans₂ hb')
  refine ⟨_, hg, ?_, ?_⟩
  · have n := Connected.leg_natural hF hB hZ hW hm
    have l := Connected.leg_pair hF hB hZ hW ht hv
    have l' := Connected.leg_pair hF hB hZ hW ht' hv'
    have hL := World.Has.leg hZ hP
    have hL' := World.Has.leg hZ hP'
    have hbw : ((Δ.more hA).more hZ).Has _ (.id B.wk _ _) := Has.more hb hZ
    have hbw' : ((Δ.more hA).more hZ).Has _ (.id B.wk _ _) := Has.more hb' hZ
    have hqw : ((Δ.more hA).more hZ).Has _ (.id B.wk _ _) := Has.more hq hZ
    have hsw := World.Has.symm₂ (Δ := (Δ.more hA).more hZ) hbw
    have hr := World.Has.trans₂ (Δ := (Δ.more hA).more hZ) hqw hbw'
    have n' := (cl_eq_iff (World.Has.trans₂ (Δ := (Δ.more hA).more hZ) hqw hL') hL).2 n
    have m₁ := (cl_eq_iff hL (World.Has.trans₂ (Δ := (Δ.more hA).more hZ) hbw ht)).2 l
    have m₂ := (cl_eq_iff hL' (World.Has.trans₂ (Δ := (Δ.more hA).more hZ) hbw' ht')).2 l'
    rw [Tm.trans_wk, Tm.trans_wk, Tm.symm_wk]
    refine (cl_eq_iff (World.Has.trans₂ (Δ := (Δ.more hA).more hZ)
      (World.Has.trans₂ (Δ := (Δ.more hA).more hZ) hsw hr) ht') ht).1 ?_
    rw [cl_trans hqw hL', m₁, m₂, cl_trans hbw' ht', cl_trans hbw ht] at n'
    rw [cl_trans (hsw.trans₂ hr) ht', cl_trans hsw hr, cl_trans hqw hbw', cl_symm hbw,
      Category.assoc, Category.assoc, n']
    simp [Groupoid.inv_eq_inv]
  · have hE : Derivable R (ty Δ.ctx (.pi A (Ty.cones B Z W))) := .pi hF hA hN
    have hE' := hE.wk_ty (Δ.more hA).ok
    have hl := hp.regular.2.id_inv.2.1
    have hev := World.Has.evalVar hl hA hE'
    have hk := World.Has.after (hY := hE') (hZ := hN) hev hfs
    have M := World.Lifts.map hF hA hB (hP := hE') hk hp
    have hv₀ := World.Has.around hF hA hm
    have hv₁ : (Δ.more hA).Has (Tm.ap _ Tm.evalVar _ _ p.wk) _ :=
      World.Has.ap₁ (hY := hE') hN hev (Has.more hp hA)
    rw [Tm.valueVar_eq_ap] at H
    have c₁ := Connected.ap_comp (hY := hE') (hZ := hN) hB hfs hev (Has.more hp hA)
    have c₂ := Connected.ap_congr (hY := hN) hB hfs H
    have h₁ : (Δ.more hA).Has (Tm.ap B (.fst (.var 0)) _ _ _)
        (.id B (Tm.pointAt A B Z W v t) (.fst (Tm.withPaths B Z W v t))) :=
      World.Has.ap₁ (hY := hN) hB hfs hβ
    have h₂ : (Δ.more hA).Has (Tm.ap B (.fst (.var 0)) _ _ _)
        (.id B (Tm.pointAt A B Z W v' t') (.fst (Tm.withPaths B Z W v' t'))) :=
      World.Has.ap₁ (hY := hN) hB hfs hβ'
    have c₃ := (Connected.ap_trans (hY := hN) hB hfs hβ (hm.trans₂ hβ'.symm₂)).then
      (Connected.trans₂ (.self h₁) ((Connected.ap_trans (hY := hN) hB hfs hm hβ'.symm₂).then
        (Connected.trans₂ (.self hq) (Connected.ap_symm (hY := hN) hB hfs hβ'))))
    have c := (c₁.flip.then c₂).then c₃
    have hπ := World.Has.pointPath hF hA hB hZ hW ht hv
    have hπ' := World.Has.pointPath hF hA hB hZ hW ht' hv'
    refine M.congr hF hA (c.then ?_)
    refine (cl_eq_iff (h₁.trans₂ (hq.trans₂ h₂.symm₂)) (hπ.trans₂ (hg.trans₂ hπ'.symm₂))).1 ?_
    rw [cl_trans h₁ (hq.trans₂ h₂.symm₂), cl_trans hq h₂.symm₂, cl_symm h₂,
      cl_trans hπ (hg.trans₂ hπ'.symm₂), cl_trans hg hπ'.symm₂, cl_symm hπ',
      cl_trans hb.symm₂ (hq.trans₂ hb'), cl_trans hq hb', cl_symm hb,
      show cl hπ = cl h₁ ≫ cl hb from cl_trans h₁ hb hπ,
      show cl hπ' = cl h₂ ≫ cl hb' from cl_trans h₂ hb' hπ']
    simp [Groupoid.inv_eq_inv]

end Points

end ComputationalPaths.DependentPath
