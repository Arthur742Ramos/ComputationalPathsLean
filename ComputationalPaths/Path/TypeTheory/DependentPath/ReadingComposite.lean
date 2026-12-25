/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.LawSound
import ComputationalPaths.Path.TypeTheory.DependentPath.PathReadingSound

/-!
# Readings of composites

The reading of `p ⬝ q` is the reading of `p`, followed by the reading of `q` pulled back along `p`
(`Values.read_trans`).  This holds by path induction for links (`Values.link_induction`): at
`refl b` it is the law that the trivial path at the end of `p` can be left out (`Net.unit_assoc`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex CategoryTheory
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

namespace Values

variable {E : EdgeVals S} {Γ Δ : Ctx S} {a b d p p' q t : Tm S} {e : Asg c} {τ : Nat → Tm S}

/-- The reading of `p`, followed by the reading of `q` pulled back along `p`. -/
noncomputable def transRead (E : EdgeVals S) (a b d p q : Tm S) (e : Asg c) : Value c.sq :=
  (read E a b p e).compAt (a.subst e.tm) (((read E b d q e).pull (a.subst e.tm)
    (p.subst e.tm)).compAt (a.subst e.tm) ((val E d e).assoc (a.subst e.tm) (b.subst e.tm)
      (p.subst e.tm) (q.subst e.tm)))

theorem transRead_subst (h : ∀ i, Natural E (τ i) e) :
    transRead E (a.subst τ) (b.subst τ) (d.subst τ) (p.subst τ) (q.subst τ) e =
      transRead E a b d p q (e.sub E τ) := by
  rw [transRead, read_subst h, read_subst h]
  simp only [transRead, val, sem_subst _ h, Exp.subst_subst]; rfl

section

variable (ha : TmOk E Γ a .base) (hb : TmOk E Γ b .base) (hd : TmOk E Γ d .base)
  (hp : TmOk E Γ p (.id .base a b)) (hq : TmOk E Γ q (.id .base b d)) (f : Fits E Γ e)

theorem transRead_eq {N : Net (ha.point f) c.corners} {M : Net (hb.point f) c.corners}
    {K : Net (hd.point f) c.corners} (hK : val E d e = K.value)
    {r : Net.Link N (M.pull (ha.path hb hp f))} (hr : read E a b p e = r.value)
    {s : Net.Link M (K.pull (hb.path hd hq f))} (hs : read E b d q e = s.value) :
    transRead E a b d p q e = (r.comp ((s.pull (ha.path hb hp f)).comp
      (Net.assocLink (ha.path hb hp f) (hb.path hd hq f) K))).value := by
  rw [transRead, hK, hr, hs, ← Net.Link.value_comp, ← Net.Link.value_comp]
  exact congrArg (r.value.compAt _) (congrArg₂ (Value.compAt · _)
    (Net.Link.pull_value (ha.path hb hp f) s)
    (Net.assoc_value (ha.path hb hp f) (hb.path hd hq f) K))

include ha hb hd hp hq f

theorem transRead_link {N : Net (ha.point f) c.corners} (hN : val E a e = N.value)
    {K : Net (hd.point f) c.corners} (hK : val E d e = K.value) :
    ∃ r : Net.Link N (K.pull ((ha.path hb hp f).comp (hb.path hd hq f))),
      transRead E a b d p q e = r.value := by
  obtain ⟨M, hM⟩ := hb.net f
  obtain ⟨r, hr⟩ := exists_read_link ha hb hp f hN hM
  obtain ⟨s, hs⟩ := exists_read_link hb hd hq f hM hK
  exact ⟨_, transRead_eq ha hb hd hp hq f hK hr hs⟩

theorem transRead_right :
    (Code.base : Code c.sq).Rt _ (.id _) (a.subst e.tm) (transRead E a b d p q e) := by
  obtain ⟨N, hN⟩ := ha.net f
  obtain ⟨K, hK⟩ := hd.net f
  obtain ⟨r, hr⟩ := transRead_link ha hb hd hp hq f hN hK
  exact hr ▸ r.right

theorem transRead_side (i : Bool) : (transRead E a b d p q e).res (c.side i) =
    cond i ((val E d e).pull (a.subst e.tm) ((Tm.trans .base a b d p q).subst e.tm))
      (val E a e) := by
  obtain ⟨N, hN⟩ := ha.net f
  obtain ⟨K, hK⟩ := hd.net f
  obtain ⟨r, hr⟩ := transRead_link ha hb hd hp hq f hN hK
  rw [hr, r.value_side, hN, hK]
  cases i
  · rfl
  · rw [Tm.trans_subst]
    exact (Net.pull_value ((ha.path hb hp f).comp (hb.path hd hq f)) K).symm

theorem transRead_res (ρ : Map c' c) :
    transRead E a b d p q (e.res ρ) = (transRead E a b d p q e).res ρ.sq := by
  obtain ⟨N, hN⟩ := ha.net f
  obtain ⟨M, hM⟩ := hb.net f
  obtain ⟨K, hK⟩ := hd.net f
  obtain ⟨r, hr⟩ := exists_read_link ha hb hp f hN hM
  obtain ⟨s, hs⟩ := exists_read_link hb hd hq f hM hK
  have r₁ : (Code.base : Code c.sq).Rt _ (.id _) (a.subst e.tm)
      (s.pull (ha.path hb hp f)).value := (s.pull (ha.path hb hp f)).right
  have r₂ : (Code.base : Code c.sq).Rt _ (.id _) (a.subst e.tm)
      (Net.assocLink (ha.path hb hp f) (hb.path hd hq f) K).value :=
    Net.Link.right (a := ha.point f) _
  have m₂ := (Net.Link.value_side (s.pull (ha.path hb hp f)) true).trans
    (Net.Link.value_side (Net.assocLink (ha.path hb hp f) (hb.path hd hq f) K) false).symm
  have r₀ : (Code.base : Code c.sq).Rt _ (.id _) (a.subst e.tm) r.value := r.right
  have m₁ := (r.value_side true).trans ((Value.compAt_start r₁ r₂ m₂).trans
    (Net.Link.value_side _ false)).symm
  have e₀ : transRead E a b d p q e = r.value.compAt (a.subst e.tm)
      ((s.pull (ha.path hb hp f)).value.compAt (a.subst e.tm)
        (Net.assocLink (ha.path hb hp f) (hb.path hd hq f) K).value) := by
    rw [transRead, hK, hr, hs]
    exact congrArg (r.value.compAt _) (congrArg₂ (Value.compAt · _)
      (Net.Link.pull_value (ha.path hb hp f) s)
      (Net.assoc_value (ha.path hb hp f) (hb.path hd hq f) K))
  rw [e₀, Value.compAt_res r₀ (Value.compAt_right r₁ r₂ m₂) m₁,
    Value.compAt_res r₁ r₂ m₂, ← hr, ← read_res ha hb hp f, Exp.subst_subst]
  refine congrArg _ (congrArg₂ (Value.compAt · _) ?_ ?_)
  · refine Eq.trans ?_ ((Value.pull_res (c := c.sq) s.right (ha.path hb hp f).2 ρ.sq).symm.trans
      (congrArg (Value.res · ρ.sq) (Net.Link.pull_value (ha.path hb hp f) s)))
    rw [read_res hb hd hq f, hs]
    simp only [TmOk.point, TmOk.path, Exp.subst_subst]; rfl
  · refine Eq.trans ?_ ((Value.assoc_res (ha.path hb hp f) (hb.path hd hq f) K ρ).symm.trans
      (congrArg (Value.res · ρ.sq) (Net.assoc_value (ha.path hb hp f) (hb.path hd hq f) K)))
    rw [(hd f).val_res, hK]
    simp only [TmOk.point, TmOk.path, Exp.subst_subst]; rfl

end

/-- **The reading of a composite.** -/
theorem read_trans (ha : TmSound E Γ a .base) (hb : TmSound E Γ b .base)
    (hd : TmSound E Γ d .base) (hp : TmSound E Γ p (.id .base a b))
    (hq : TmSound E Γ q (.id .base b d)) (f : Fits E Γ e) :
    read E a d (Tm.trans .base a b d p q) e = transRead E a b d p q e := by
  have ha₂ := ha.wk₂ hb
  have hb₂ := hb.wk₂ hb
  have hp₂ := hp.wk₂ hb
  have hc₂ := ha₂.trans hb₂ hb.endVar hp₂ hb.pathVar
  have key := link_induction (E := E) (Γ := Γ) (A := .base) (a := b)
    (F := fun _ => read E a.wk.wk (.var 1)
      (Tm.trans .base a.wk.wk b.wk.wk (.var 1) p.wk.wk (.var 0)))
    (G := fun _ => transRead E a.wk.wk b.wk.wk (.var 1) p.wk.wk (.var 0))
    ⟨read_natural ha₂.2 hb.endVar.2 hc₂.2,
      fun _ _ f _ ρ => transRead_res ha₂.2 hb₂.2 hb.endVar.2 hp₂.2 hb.pathVar.2 f ρ,
      fun _ _ f i => (read_side ha₂.2 hb.endVar.2 hc₂.2 f i).trans
        (transRead_side ha₂.2 hb₂.2 hb.endVar.2 hp₂.2 hb.pathVar.2 f i).symm,
      fun _ _ f => ⟨_, read_right ha₂.2 hb.endVar.2 hc₂.2 f,
        transRead_right ha₂.2 hb₂.2 hb.endVar.2 hp₂.2 hb.pathVar.2 f⟩⟩
    hb.2 hb.1 (fun c e f => ?_) (((SubFits.path hb.ty.2 hb.2 hd.2 hq.2) f).2)
  · have n := ((SubFits.path hb.ty.2 hb.2 hd.2 hq.2) f).1
    rw [← read_subst n, ← transRead_subst n] at key
    simpa [Exp.subst] using key
  · have n := ((SubFits.path hb.ty.2 hb.2 hb.2 hb.refl.2) f).1
    rw [← read_subst n, ← transRead_subst n]
    simp only [Exp.wk_wk_inst₂, Exp.subst, Tm.trans_subst]
    change read E a b (Tm.trans .base a b b p (.refl b)) e = transRead E a b b p (.refl b) e
    have hr' := ha.runit hb hp
    obtain ⟨N, hN⟩ := ha.2.net f
    obtain ⟨M, hM⟩ := hb.2.net f
    obtain ⟨r, hr⟩ := exists_read_link ha.2 hb.2 hp.2 f hN hM
    have hT := ha.trans hb hb hp hb.refl
    let P := ha.2.path hb.2 hp.2 f
    let P₁ : PathOf (ha.2.point f) (hb.2.point f) := P.comp (.one _)
    have hP : ha.2.path hb.2 hT.2 f = P₁ := Subtype.ext (Tm.trans_subst ..)
    obtain ⟨T, eT⟩ : ∃ T : Net.Link N (M.pull P₁),
        read E a b (Tm.trans .base a b b p (.refl b)) e = T.value :=
      hP ▸ exists_read_link ha.2 hb.2 hT.2 f hN hM
    have e₁ := read_cell ha hb hT hp hr' f
    rw [cellComp, cellRead, hM, eT, hr, Tm.trans_subst, Tm.runit_subst] at e₁
    have e₃ : r = T.comp (Net.cellLink (Cell.runit P) M) := by
      refine Net.Link.value_injective (e₁.trans ?_)
      rw [← Net.Link.value_comp]
      exact congrArg (T.value.compAt _) (Net.recell_value (q := P₁) (q' := P) P.2.runit M)
    have hs : read E b b (.refl b) e = M.unitLink.value :=
      (read_refl hb.2 f).trans (by rw [hM]; rfl)
    have e₂ := transRead_eq ha.2 hb.2 hb.2 hp.2 hb.refl.2 f hM hr (s := M.unitLink) hs
    rw [eT, e₂, e₃]
    refine congrArg Net.Link.value (Eq.symm ?_)
    refine (congrArg (Net.Link.comp _) (Net.unit_assoc P M)).trans ?_
    rw [Net.Link.comp_assoc, Net.cellLink_comp, IsIso.hom_inv_id, Net.cellLink_id,
      Net.Link.comp_refl]

end Values

end ComputationalPaths.DependentPath
