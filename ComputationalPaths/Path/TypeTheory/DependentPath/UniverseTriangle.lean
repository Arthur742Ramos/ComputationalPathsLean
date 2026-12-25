/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.EtaCorrected

/-!
# The triangle rule for the universe

`unpack (pack (unpack x))` computes to `unpack x` by the step `packUnpack` of `x` and by the step
`unpackPack` of `unpack x`.  The rule `Derivable.codeTriangle` says that the two agree.  Without it
they need not agree (`UniverseLoops.lean`).  This file says what the rule means, for all calculi with
a universe.

* `codeTriangle_iff_pack`: the rule holds for all elements of a code if and only if the two
  computations of `pack (unpack (pack a))` to `pack a` agree for all points `a` of the type.
* `Tm.packCorrected`: the step `packUnpack` corrected, as one corrects an inverse of an equivalence
  to get a coherent one.  `Connected.packCorrected_triangle`: the corrected step satisfies the rule,
  in every calculus with a universe.
* `codeTriangle_iff_packCorrected`: the rule holds for `x` if and only if the correction does not
  change the step `packUnpack` of `x`.

So the rule does not say that a new operation exists.  It says that the step of the calculus is the
good one, like the triangle rule for pairs (`EtaCorrected.lean`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ : World S R} {A : Ty S} {a b q q' x y z : Tm S}

/-- `pack` applied to a path. -/
def Tm.packAp (A : Ty S) (a b q : Tm S) : Tm S :=
  Tm.ap (.el (.code A)) (.pack A.wk (.var 0)) a b q

/-- `unpack` applied to a path. -/
def Tm.unpackAp (A : Ty S) (x y q : Tm S) : Tm S :=
  Tm.ap A (.unpack A.wk (.var 0)) x y q

theorem Tm.unpackEta_eq (A : Ty S) (x : Tm S) : Tm.unpackEta A x =
    Tm.unpackAp A (.pack A (.unpack A x)) x (.packUnpack A x) := rfl

section Rule

variable (hU : S.Universe) (hc : A.HasCode) (hA : Derivable R (ty Δ.ctx A))
include hU hc hA

theorem World.Has.elCode : Derivable R (ty Δ.ctx (.el (.code A))) := .el hU (.code hU hc hA)

theorem World.Has.packVar : (Δ.more hA).Has (.pack A.wk (.var 0)) (Exp.el (.code A)).wk :=
  .pack hU (hc.ren _) (hA.wk_ty (Δ.more hA).ok) (more_var hA)

theorem World.Has.unpackVar :
    (Δ.more (elCode hU hc hA)).Has (.unpack A.wk (.var 0)) A.wk :=
  .unpack hU (hc.ren _) (hA.wk_ty (Δ.more (elCode hU hc hA)).ok)
    (more_var (elCode hU hc hA))

theorem World.Has.packAp (hq : Δ.Has q (.id A a b)) :
    Δ.Has (Tm.packAp A a b q) (.id (.el (.code A)) (.pack A a) (.pack A b)) := by
  have := World.Has.ap₁ (elCode hU hc hA) (packVar hU hc hA) hq
  simp only [Exp.subst, Exp.wk_inst, inst_zero] at this
  exact this

theorem World.Has.unpackAp (hq : Δ.Has q (.id (.el (.code A)) x y)) :
    Δ.Has (Tm.unpackAp A x y q) (.id A (.unpack A x) (.unpack A y)) := by
  have := World.Has.ap₁ hA (unpackVar hU hc hA) hq
  simp only [Exp.subst, Exp.wk_inst, inst_zero] at this
  exact this

theorem Connected.packAp_congr (h : Connected R Δ.ctx (.id A a b) q q') :
    Connected R Δ.ctx (.id (.el (.code A)) (.pack A a) (.pack A b)) (Tm.packAp A a b q)
      (Tm.packAp A a b q') := by
  have := Connected.ap_congr (World.Has.elCode hU hc hA) (World.Has.packVar hU hc hA) h
  simp only [Exp.subst, Exp.wk_inst, inst_zero] at this
  exact this

theorem Connected.unpackAp_congr (h : Connected R Δ.ctx (.id (.el (.code A)) x y) q q') :
    Connected R Δ.ctx (.id A (.unpack A x) (.unpack A y)) (Tm.unpackAp A x y q)
      (Tm.unpackAp A x y q') := by
  have := Connected.ap_congr hA (World.Has.unpackVar hU hc hA) h
  simp only [Exp.subst, Exp.wk_inst, inst_zero] at this
  exact this

/-- The step `unpackPack` is natural in each path. -/
theorem Connected.unpackPack_natural (hq : Δ.Has q (.id A a b)) :
    Connected R Δ.ctx (.id A (.unpack A (.pack A a)) b)
      (Tm.trans A (.unpack A (.pack A a)) (.unpack A (.pack A b)) b
        (Tm.unpackAp A (.pack A a) (.pack A b) (Tm.packAp A a b q)) (.unpackPack A b))
      (Tm.trans A (.unpack A (.pack A a)) a b (.unpackPack A a) q) := by
  have hv := more_var (Δ := Δ) hA
  have hA' := hA.wk_ty (Δ.more hA).ok
  have hb := hq.regular.2.id_inv.2.2
  have hk : (Δ.more hA).Has (.unpack A.wk (.pack A.wk (.var 0))) A.wk :=
    .unpack hU (hc.ren _) hA' (.pack hU (hc.ren _) hA' hv)
  have e : A.subst (fun i => .var (i + 1)) = A.wk := by rw [Exp.wk, Exp.ren_eq_subst]
  have n := Connected.natural (m := .unpackPack A.wk (.var 0)) hA hk hv
    (.unpackPack hU (hc.ren _) hA' hv) hq
  have c := Connected.ap_comp (k := .unpack A.wk (.var 0)) hA (World.Has.unpackVar hU hc hA)
    (World.Has.packVar hU hc hA) hq
  simp only [Exp.subst, cons_zero, wk_subst_cons, Exp.subst_var, e] at n c
  exact ((Connected.trans₂ c (.self (.unpackPack hU hc hA hb))).then n).then
    (.trans₂ (.self (.unpackPack hU hc hA hq.regular.2.id_inv.2.1)) (.ap_id hq))

/-- The step `packUnpack` is natural in each path. -/
theorem Connected.packUnpack_natural (hq : Δ.Has q (.id (.el (.code A)) x y)) :
    Connected R Δ.ctx (.id (.el (.code A)) (.pack A (.unpack A x)) y)
      (Tm.trans (.el (.code A)) (.pack A (.unpack A x)) (.pack A (.unpack A y)) y
        (Tm.packAp A (.unpack A x) (.unpack A y) (Tm.unpackAp A x y q)) (.packUnpack A y))
      (Tm.trans (.el (.code A)) (.pack A (.unpack A x)) x y (.packUnpack A x) q) := by
  have hE := World.Has.elCode hU hc hA
  have hv := more_var (Δ := Δ) hE
  have hA' := hA.wk_ty (Δ.more hE).ok
  have hy := hq.regular.2.id_inv.2.2
  have hk : (Δ.more hE).Has (.pack A.wk (.unpack A.wk (.var 0))) (Exp.el (.code A)).wk :=
    .pack hU (hc.ren _) hA' (.unpack hU (hc.ren _) hA' hv)
  have e : A.subst (fun i => .var (i + 1)) = A.wk := by rw [Exp.wk, Exp.ren_eq_subst]
  have n := Connected.natural (m := .packUnpack A.wk (.var 0)) hE hk hv
    (.packUnpack hU (hc.ren _) hA' hv) hq
  have c := Connected.ap_comp (k := .pack A.wk (.var 0)) hE (World.Has.packVar hU hc hA)
    (World.Has.unpackVar hU hc hA) hq
  simp only [Exp.subst, cons_zero, wk_subst_cons, Exp.subst_var, e] at n c
  exact ((Connected.trans₂ c (.self (.packUnpack hU hc hA hy))).then n).then
    (.trans₂ (.self (.packUnpack hU hc hA hq.regular.2.id_inv.2.1)) (.ap_id hq))

theorem Connected.unpackAp_trans (hq : Δ.Has q (.id (.el (.code A)) x y))
    (hq' : Δ.Has q' (.id (.el (.code A)) y z)) :
    Connected R Δ.ctx (.id A (.unpack A x) (.unpack A z))
      (Tm.unpackAp A x z (Tm.trans (.el (.code A)) x y z q q'))
      (Tm.trans A (.unpack A x) (.unpack A y) (.unpack A z) (Tm.unpackAp A x y q)
        (Tm.unpackAp A y z q')) := by
  have := Connected.ap_trans hA (World.Has.unpackVar hU hc hA) hq hq'
  simp only [Exp.subst, Exp.wk_inst, inst_zero] at this
  exact this

theorem Connected.unpackAp_symm (hq : Δ.Has q (.id (.el (.code A)) x y)) :
    Connected R Δ.ctx (.id A (.unpack A y) (.unpack A x))
      (Tm.unpackAp A y x (Tm.symm (.el (.code A)) x y q))
      (Tm.symm A (.unpack A x) (.unpack A y) (Tm.unpackAp A x y q)) := by
  have := Connected.ap_symm hA (World.Has.unpackVar hU hc hA) hq
  simp only [Exp.subst, Exp.wk_inst, inst_zero] at this
  exact this

/-- Paths between points of `A` are determined by what `pack` makes of them. -/
theorem Connected.of_packAp (hq : Δ.Has q (.id A a b)) (hq' : Δ.Has q' (.id A a b))
    (e : Connected R Δ.ctx (.id (.el (.code A)) (.pack A a) (.pack A b)) (Tm.packAp A a b q)
      (Tm.packAp A a b q')) : Connected R Δ.ctx (.id A a b) q q' := by
  have ha : Δ.Has (.unpackPack A a) _ := .unpackPack hU hc hA hq.regular.2.id_inv.2.1
  have hb : Δ.Has (.unpackPack A b) _ := .unpackPack hU hc hA hq.regular.2.id_inv.2.2
  have h := (Connected.unpackPack_natural hU hc hA hq).flip.then
    ((Connected.trans₂ (.unpackAp_congr hU hc hA e) (.self hb)).then
      (.unpackPack_natural hU hc hA hq'))
  exact (symm_trans_cancel ha hq).flip.then
    ((Connected.trans₂ (.self ha.symm₂) h).then (symm_trans_cancel ha hq'))

/-- Paths between elements of the code are determined by what `unpack` makes of them. -/
theorem Connected.of_unpackAp (hq : Δ.Has q (.id (.el (.code A)) x y))
    (hq' : Δ.Has q' (.id (.el (.code A)) x y))
    (e : Connected R Δ.ctx (.id A (.unpack A x) (.unpack A y)) (Tm.unpackAp A x y q)
      (Tm.unpackAp A x y q')) : Connected R Δ.ctx (.id (.el (.code A)) x y) q q' := by
  have hx : Δ.Has (.packUnpack A x) _ := .packUnpack hU hc hA hq.regular.2.id_inv.2.1
  have hy : Δ.Has (.packUnpack A y) _ := .packUnpack hU hc hA hq.regular.2.id_inv.2.2
  have h := (Connected.packUnpack_natural hU hc hA hq).flip.then
    ((Connected.trans₂ (.packAp_congr hU hc hA e) (.self hy)).then
      (.packUnpack_natural hU hc hA hq'))
  exact (symm_trans_cancel hx hq).flip.then
    ((Connected.trans₂ (.self hx.symm₂) h).then (symm_trans_cancel hx hq'))

/-- Sent to the points and back, the step `packUnpack` of `x` is the step of `pack (unpack x)`. -/
theorem Connected.packAp_unpackEta (hx : Δ.Has x (.el (.code A))) :
    Connected R Δ.ctx (.id (.el (.code A)) (.pack A (.unpack A (.pack A (.unpack A x))))
        (.pack A (.unpack A x)))
      (Tm.packAp A (.unpack A (.pack A (.unpack A x))) (.unpack A x) (Tm.unpackEta A x))
      (.packUnpack A (.pack A (.unpack A x))) := by
  have h : Δ.Has (.packUnpack A x) _ := .packUnpack hU hc hA hx
  exact .cancel_right (.packAp hU hc hA (.unpackAp hU hc hA h))
    (.packUnpack hU hc hA h.regular.2.id_inv.2.1) h (.packUnpack_natural hU hc hA h)

/-- Sent to the code and back, the step `unpackPack` of `a` is the step of `unpack (pack a)`. -/
theorem Connected.unpackAp_packAp (ha : Δ.Has a A) :
    Connected R Δ.ctx (.id A (.unpack A (.pack A (.unpack A (.pack A a))))
        (.unpack A (.pack A a)))
      (Tm.unpackAp A (.pack A (.unpack A (.pack A a))) (.pack A a)
        (Tm.packAp A (.unpack A (.pack A a)) a (.unpackPack A a)))
      (.unpackPack A (.unpack A (.pack A a))) := by
  have h : Δ.Has (.unpackPack A a) _ := .unpackPack hU hc hA ha
  exact .cancel_right (.unpackAp hU hc hA (.packAp hU hc hA h))
    (.unpackPack hU hc hA h.regular.2.id_inv.2.1) h (.unpackPack_natural hU hc hA h)

/-- **What the triangle rule for the universe says.**  The two computations of
`unpack (pack (unpack x))` agree for all elements `x` of the code of `A` if and only if the two
computations of `pack (unpack (pack a))` agree for all points `a` of `A`. -/
theorem codeTriangle_iff_pack :
    (∀ x, Δ.Has x (.el (.code A)) →
      Connected R Δ.ctx (.id A (.unpack A (.pack A (.unpack A x))) (.unpack A x))
        (Tm.unpackEta A x) (.unpackPack A (.unpack A x))) ↔
    ∀ a, Δ.Has a A →
      Connected R Δ.ctx (.id (.el (.code A)) (.pack A (.unpack A (.pack A a))) (.pack A a))
        (.packUnpack A (.pack A a)) (Tm.packAp A (.unpack A (.pack A a)) a (.unpackPack A a)) := by
  constructor
  · intro h a ha
    have hp : Δ.Has (.pack A a) _ := .pack hU hc hA ha
    exact .of_unpackAp hU hc hA (.packUnpack hU hc hA hp) (.packAp hU hc hA
      (.unpackPack hU hc hA ha)) ((h _ hp).then (Connected.unpackAp_packAp hU hc hA ha).flip)
  · intro h x hx
    have hu : Δ.Has (.unpack A x) _ := .unpack hU hc hA hx
    exact .of_packAp hU hc hA (.unpackAp hU hc hA (.packUnpack hU hc hA hx))
      (.unpackPack hU hc hA hu) ((Connected.packAp_unpackEta hU hc hA hx).then (h _ hu))

end Rule

/-! ## The corrected step -/

/-- The path from `pack (unpack x)` to `x` that gives the triangle: the step `unpackPack` of
`unpack x` below `pack`, with the step `packUnpack` before and after it. -/
def Tm.packCorrected (A : Ty S) (x : Tm S) : Tm S :=
  let y := .unpack A x
  let z := .pack A y
  let w := .pack A (.unpack A z)
  Tm.trans (.el (.code A)) z w x (Tm.symm (.el (.code A)) w z (.packUnpack A z))
    (Tm.trans (.el (.code A)) w z x (Tm.packAp A (.unpack A z) y (.unpackPack A y))
      (.packUnpack A x))

section Corrected

/-- With the rule the two computations agree. -/
theorem Connected.codeTriangle (hC : S.CodeTriangle) (hU : S.Universe) (hc : A.HasCode)
    (hx : Δ.Has x (.el (.code A))) (hA : Derivable R (ty Δ.ctx A)) :
    Connected R Δ.ctx (.id A (.unpack A (.pack A (.unpack A x))) (.unpack A x))
      (Tm.unpackEta A x) (.unpackPack A (.unpack A x)) :=
  ⟨_, .codeTriangle hU hC hc hA hx (World.Has.unpackAp hU hc hA (.packUnpack hU hc hA hx))
    (.unpackPack hU hc hA (.unpack hU hc hA hx))⟩

variable (hU : S.Universe) (hc : A.HasCode) (hA : Derivable R (ty Δ.ctx A))
  (hx : Δ.Has x (.el (.code A)))
include hU hc hA hx

theorem World.Has.packCorrected :
    Δ.Has (Tm.packCorrected A x) (.id (.el (.code A)) (.pack A (.unpack A x)) x) := by
  have hy : Δ.Has (.unpack A x) _ := .unpack hU hc hA hx
  have h : Δ.Has (.packUnpack A (.pack A (.unpack A x))) _ :=
    .packUnpack hU hc hA (.pack hU hc hA hy)
  exact h.symm₂.trans₂ ((World.Has.packAp hU hc hA (.unpackPack hU hc hA hy)).trans₂
    (.packUnpack hU hc hA hx))

/-- **The corrected step satisfies the triangle rule**, in every calculus with a universe. -/
theorem Connected.packCorrected_triangle :
    Connected R Δ.ctx (.id A (.unpack A (.pack A (.unpack A x))) (.unpack A x))
      (Tm.unpackAp A (.pack A (.unpack A x)) x (Tm.packCorrected A x))
      (.unpackPack A (.unpack A x)) := by
  have hy : Δ.Has (.unpack A x) _ := .unpack hU hc hA hx
  have e₀ : Δ.Has (.packUnpack A x) _ := .packUnpack hU hc hA hx
  have e₁ : Δ.Has (.packUnpack A (.pack A (.unpack A x))) _ :=
    .packUnpack hU hc hA (.pack hU hc hA hy)
  have n₀ : Δ.Has (.unpackPack A (.unpack A x)) _ := .unpackPack hU hc hA hy
  have p₀ := World.Has.packAp hU hc hA n₀
  have u₀ := World.Has.unpackAp hU hc hA e₀
  -- `unpackPack` is natural along `packUnpack`, below `unpack`
  have n := (Connected.trans₂ (.unpackAp_congr hU hc hA (.packAp_unpackEta hU hc hA hx))
    (.self n₀)).flip.then (Connected.unpackPack_natural hU hc hA u₀)
  refine (Connected.unpackAp_trans hU hc hA e₁.symm₂ (p₀.trans₂ e₀)).then
    ((Connected.trans₂ (.unpackAp_symm hU hc hA e₁) ?_).then
      (symm_trans_cancel (.unpackAp hU hc hA e₁) n₀))
  exact ((Connected.unpackAp_trans hU hc hA p₀ e₀).then
    (.trans₂ (.unpackAp_packAp hU hc hA hy) (.self u₀))).then n.flip

/-- The triangle rule holds for `x` if and only if the correction does not change the step
`packUnpack` of `x`. -/
theorem codeTriangle_iff_packCorrected :
    Connected R Δ.ctx (.id A (.unpack A (.pack A (.unpack A x))) (.unpack A x))
        (Tm.unpackEta A x) (.unpackPack A (.unpack A x)) ↔
      Connected R Δ.ctx (.id (.el (.code A)) (.pack A (.unpack A x)) x) (.packUnpack A x)
        (Tm.packCorrected A x) := by
  have t := Connected.packCorrected_triangle hU hc hA hx
  exact ⟨fun h => .of_unpackAp hU hc hA (.packUnpack hU hc hA hx) (.packCorrected hU hc hA hx)
    (h.then t.flip), fun h => (Connected.unpackAp_congr hU hc hA h).then t⟩

end Corrected

end ComputationalPaths.DependentPath
