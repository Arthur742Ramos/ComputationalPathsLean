/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.PathReading

/-!
# Readings of path terms

Let `a` and `b` be terms of the base that respect the values.  The reading of a path term `q` from
`a` to `b` is the link from the value of `a` to the value of `b`, pulled back along `q`
(`Values.read`).  It commutes with substitution (`Values.read_subst`) and with restriction
(`Values.read_natural`).

* `Values.read_refl`: the reading of `refl a` is the unit link.
* `Values.read_cell`: a path `t` from `q` to `q'` changes the reading by the link that `t` gives.
  This holds by path induction for links (`Values.link_induction`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex CategoryTheory
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

theorem Value.recell_res {a b : PointOf c.world .base} {q q' : PathOf a b} {t : Tm S}
    (ht : c.world.Has t (.id (.id .base a.1 b.1) q.1 q'.1)) (N : Net b c.corners) (ρ : Map c' c) :
    (N.value.recell a.1 q.1 q'.1 t).res ρ.sq = (N.value.res ρ).recell (a.1.subst ρ.sub)
      (q.1.subst ρ.sub) (q'.1.subst ρ.sub) (t.subst ρ.sub) := by
  rw [Net.recell_value ht, Net.Link.value_res]
  exact (congrArg Value.dots (Net.cell_res ρ _ N)).trans
    (Net.recell_value (q := bpath ρ.map q) (q' := bpath ρ.map q') (ht.sub ρ.map) (N.res ρ)).symm

theorem Value.assoc_res {a b d : PointOf c.world .base} (p : PathOf a b) (q : PathOf b d)
    (N : Net d c.corners) (ρ : Map c' c) :
    (N.value.assoc a.1 b.1 p.1 q.1).res ρ.sq = (N.value.res ρ).assoc (a.1.subst ρ.sub)
      (b.1.subst ρ.sub) (p.1.subst ρ.sub) (q.1.subst ρ.sub) := by
  rw [Net.assoc_value, Net.Link.value_res]
  exact (congrArg Value.dots (Net.assoc_res ρ p q N)).trans
    (Net.assoc_value (bpath ρ.map p) (bpath ρ.map q) (N.res ρ)).symm

namespace Values

variable {E : EdgeVals S} {Γ Δ : Ctx S} {a b d p p' q t : Tm S} {e : Asg c} {τ : Nat → Tm S}

/-- The reading of the path term `p` from `a` to `b`. -/
noncomputable def read (E : EdgeVals S) (a b p : Tm S) (e : Asg c) : Value c.sq :=
  readVal (a.subst e.tm) (b.subst e.tm) (p.subst e.tm) (val E a e) (val E p e).link

theorem read_subst (h : ∀ i, Natural E (τ i) e) : read E (a.subst τ) (b.subst τ) (p.subst τ) e =
    read E a b p (e.sub E τ) := by
  simp only [read, val, sem_subst _ h, Exp.subst_subst]; rfl

/-! ## The parts of a reading -/

/-- The point of a term. -/
def TmOk.point (ha : TmOk E Γ a .base) (f : Fits E Γ e) : PointOf c.world .base :=
  ⟨a.subst e.tm, (ha f).has⟩

theorem TmOk.net (ha : TmOk E Γ a .base) (f : Fits E Γ e) :
    ∃ N : Net (ha.point f) c.corners, val E a e = N.value := by
  refine Net.of_right_at ?_
  have := (ha f).right
  rwa [show code E .base e = _ from congrArg Prod.snd (sem_base E e)] at this

/-- The path of a term. -/
def TmOk.path (ha : TmOk E Γ a .base) (hb : TmOk E Γ b .base) (hp : TmOk E Γ p (.id .base a b))
    (f : Fits E Γ e) : PathOf (ha.point f) (hb.point f) := ⟨p.subst e.tm, (hp f).has⟩

theorem TmOk.path_right (hp : TmOk E Γ p (.id .base a b)) (f : Fits E Γ e) :
    (Code.id .base (a.subst e.tm) (b.subst e.tm) (val E a e) (val E b e)).Rt c (.id c)
      (p.subst e.tm) (.path (val E p e).link) := by
  have := (hp f).right
  rw [show code E (.id .base a b) e = _ from congrArg Prod.snd (sem_id E e _ a b),
    show code E .base e = _ from congrArg Prod.snd (sem_base E e)] at this
  rw [← this.path_link]; exact this

section

variable (ha : TmOk E Γ a .base) (hb : TmOk E Γ b .base) (hp : TmOk E Γ p (.id .base a b))
  (f : Fits E Γ e)
include ha hb hp f

theorem exists_read_link {N : Net (ha.point f) c.corners} {M : Net (hb.point f) c.corners}
    (hN : val E a e = N.value) (hM : val E b e = M.value) :
    ∃ r : Net.Link N (M.pull (ha.path hb hp f)), read E a b p e = r.value := by
  have := hp.path_right f
  rw [hN, hM] at this
  obtain ⟨r, hr⟩ := exists_readVal (q := ha.path hb hp f) this
  exact ⟨r, (congrArg (fun x => readVal _ _ _ x _) hN).trans hr⟩

theorem read_res (ρ : Map c' c) : read E a b p (e.res ρ) = (read E a b p e).res ρ.sq := by
  obtain ⟨N, hN⟩ := ha.net f
  have h := hp.path_right f
  have := readVal_res N (ha.path hb hp f) (hN ▸ h) ρ
  rw [← hN] at this
  refine Eq.trans ?_ this
  rw [read, (ha f).val_res, (hp f).val_res, Value.link_res]
  simp only [TmOk.point, TmOk.path, Exp.subst_subst]
  rfl

theorem read_side (i : Bool) : (read E a b p e).res (c.side i) =
    cond i ((val E b e).pull (a.subst e.tm) (p.subst e.tm)) (val E a e) := by
  obtain ⟨N, hN⟩ := ha.net f
  obtain ⟨M, hM⟩ := hb.net f
  obtain ⟨r, hr⟩ := exists_read_link ha hb hp f hN hM
  rw [hr, r.value_side, hN, hM]
  cases i
  · rfl
  · exact (Net.pull_value (ha.path hb hp f) M).symm

theorem read_right : (Code.base : Code c.sq).Rt _ (.id _) (a.subst e.tm) (read E a b p e) := by
  obtain ⟨N, hN⟩ := ha.net f
  obtain ⟨M, hM⟩ := hb.net f
  obtain ⟨r, hr⟩ := exists_read_link ha hb hp f hN hM
  exact hr ▸ r.right

end

/-- The reading of a path term that respects the values commutes with restriction. -/
theorem read_natural (ha : TmOk E Γ a .base) (hb : TmOk E Γ b .base)
    (hp : TmOk E Γ p (.id .base a b)) : LinkNatural E Γ fun _ => read E a b p :=
  fun _ _ f _ ρ => read_res ha hb hp f ρ

/-- The reading of `refl a` is the unit link. -/
theorem read_refl (ha : TmOk E Γ a .base) (f : Fits E Γ e) :
    read E a a (.refl a) e = (val E a e).unit := by
  obtain ⟨N, hN⟩ := ha.net f
  have h : val E (.refl a) e = reflVal .base (a.subst e.tm) (val E a e) := by
    rw [show val E (.refl a) e = _ from congrArg Prod.fst (sem_refl E e a)]
    exact congrArg (reflVal · _ _) ((ha f).code_eq.trans (congrArg Prod.snd (sem_base E e)))
  rw [read, h, hN]
  exact readVal_refl N

/-! ## Paths between paths -/

/-- The link that the path term `t` from `q` to `q'` gives. -/
noncomputable def cellRead (E : EdgeVals S) (a b q q' t : Tm S) (e : Asg c) : Value c.sq :=
  (val E b e).recell (a.subst e.tm) (q.subst e.tm) (q'.subst e.tm) (t.subst e.tm)

theorem cellRead_subst (h : ∀ i, Natural E (τ i) e) :
    cellRead E (a.subst τ) (b.subst τ) (q.subst τ) (p.subst τ) (t.subst τ) e =
      cellRead E a b q p t (e.sub E τ) := by
  simp only [cellRead, val, sem_subst _ h, Exp.subst_subst]; rfl

/-- The reading of `q`, followed by the link of `t`. -/
noncomputable def cellComp (E : EdgeVals S) (a b q q' t : Tm S) (e : Asg c) : Value c.sq :=
  (read E a b q e).compAt (a.subst e.tm) (cellRead E a b q q' t e)

theorem cellComp_subst (h : ∀ i, Natural E (τ i) e) :
    cellComp E (a.subst τ) (b.subst τ) (q.subst τ) (p.subst τ) (t.subst τ) e =
      cellComp E a b q p t (e.sub E τ) := by
  rw [cellComp, read_subst h, cellRead_subst h, Exp.subst_subst]; rfl

section

variable {q' : Tm S} (ha : TmOk E Γ a .base) (hb : TmOk E Γ b .base)
  (hq : TmOk E Γ q (.id .base a b)) (hq' : TmOk E Γ q' (.id .base a b))
  (ht : TmOk E Γ t (.id (.id .base a b) q q')) (f : Fits E Γ e)
include ha hb hq hq' ht f

theorem cellRead_side (i : Bool) : (cellRead E a b q q' t e).res (c.side i) =
    (val E b e).pull (a.subst e.tm) ((cond i q' q).subst e.tm) := by
  obtain ⟨M, hM⟩ := hb.net f
  rw [cellRead, hM]
  refine (congrArg (Value.res · _) (Net.recell_value (q := ha.path hb hq f)
    (q' := ha.path hb hq' f) (ht f).has M)).trans ((Net.Link.value_side _ i).trans ?_)
  cases i
  · exact (Net.pull_value (ha.path hb hq f) M).symm
  · exact (Net.pull_value (ha.path hb hq' f) M).symm

theorem cellRead_right :
    (Code.base : Code c.sq).Rt _ (.id _) (a.subst e.tm) (cellRead E a b q q' t e) := by
  obtain ⟨M, hM⟩ := hb.net f
  rw [cellRead, hM]
  exact (Net.recell_value (q := ha.path hb hq f) (q' := ha.path hb hq' f) (ht f).has M).symm ▸
    Net.Link.right (a := ha.point f) _

theorem cell_mid : (read E a b q e).res (c.side true) =
    (cellRead E a b q q' t e).res (c.side false) :=
  (read_side ha hb hq f true).trans (cellRead_side ha hb hq hq' ht f false).symm

theorem cellComp_res (ρ : Map c' c) :
    cellComp E a b q q' t (e.res ρ) = (cellComp E a b q q' t e).res ρ.sq := by
  rw [cellComp, cellComp, Value.compAt_res (read_right ha hb hq f)
    (cellRead_right ha hb hq hq' ht f) (cell_mid ha hb hq hq' ht f), ← read_res ha hb hq f,
    Exp.subst_subst]
  refine congrArg _ ?_
  obtain ⟨M, hM⟩ := hb.net f
  have := Value.recell_res (q := ha.path hb hq f) (q' := ha.path hb hq' f) (ht f).has M ρ
  rw [← hM] at this
  refine Eq.trans ?_ this.symm
  rw [cellRead, (hb f).val_res]
  simp only [TmOk.point, TmOk.path, Exp.subst_subst]
  rfl

theorem cellComp_side (i : Bool) :
    (cellComp E a b q q' t e).res (c.side i) = (read E a b q' e).res (c.side i) := by
  rw [read_side ha hb hq' f, cellComp]
  cases i
  · exact (Value.compAt_start (read_right ha hb hq f) (cellRead_right ha hb hq hq' ht f)
      (cell_mid ha hb hq hq' ht f)).trans (read_side ha hb hq f false)
  · exact (Value.compAt_end (read_right ha hb hq f) (cellRead_right ha hb hq hq' ht f)
      (cell_mid ha hb hq hq' ht f)).trans
      (cellRead_side ha hb hq hq' ht f true)

theorem cellComp_right :
    (Code.base : Code c.sq).Rt _ (.id _) (a.subst e.tm) (cellComp E a b q q' t e) :=
  Value.compAt_right (read_right ha hb hq f) (cellRead_right ha hb hq hq' ht f)
    (cell_mid ha hb hq hq' ht f)

end

/-- **A path between paths changes the reading by its link.** -/
theorem read_cell {q' : Tm S} (ha : TmSound E Γ a .base) (hb : TmSound E Γ b .base)
    (hq : TmSound E Γ q (.id .base a b)) (hq' : TmSound E Γ q' (.id .base a b))
    (ht : TmSound E Γ t (.id (.id .base a b) q q')) (f : Fits E Γ e) :
    read E a b q' e = cellComp E a b q q' t e := by
  have ha₂ := ha.wk₂ hq
  have hb₂ := hb.wk₂ hq
  have hq₂ := hq.wk₂ hq
  have key := link_induction (E := E) (Γ := Γ) (A := .id .base a b) (a := q)
    (F := fun _ => read E a.wk.wk b.wk.wk (.var 1))
    (G := fun _ => cellComp E a.wk.wk b.wk.wk q.wk.wk (.var 1) (.var 0))
    ⟨read_natural ha₂.2 hb₂.2 hq.endVar.2,
      fun _ _ f _ ρ => cellComp_res ha₂.2 hb₂.2 hq₂.2 hq.endVar.2 hq.pathVar.2 f ρ,
      fun _ _ f i => (cellComp_side ha₂.2 hb₂.2 hq₂.2 hq.endVar.2 hq.pathVar.2 f i).symm,
      fun _ _ f => ⟨_, read_right ha₂.2 hb₂.2 hq.endVar.2 f,
        cellComp_right ha₂.2 hb₂.2 hq₂.2 hq.endVar.2 hq.pathVar.2 f⟩⟩
    hq.2 hq.1 (fun c e f => ?_) (((SubFits.path hq.ty.2 hq.2 hq'.2 ht.2) f).2)
  · have n := ((SubFits.path hq.ty.2 hq.2 hq'.2 ht.2) f).1
    rw [← read_subst n, ← cellComp_subst n] at key
    simpa [Exp.subst] using key
  · have n := ((SubFits.path hq.ty.2 hq.2 hq.2 hq.refl.2) f).1
    rw [← read_subst n, ← cellComp_subst n]
    simp only [Exp.wk_wk_inst₂, Exp.subst]
    change read E a b q e = cellComp E a b q q (.refl q) e
    obtain ⟨N, hN⟩ := ha.2.net f
    obtain ⟨M, hM⟩ := hb.2.net f
    obtain ⟨r, hr⟩ := exists_read_link ha.2 hb.2 hq.2 f hN hM
    rw [cellComp, cellRead, hM, hr]
    refine Eq.trans ?_ (congrArg (r.value.compAt _) (Net.recell_value (q := ha.2.path hb.2 hq.2 f)
      (q' := ha.2.path hb.2 hq.2 f) (hq.refl.2 f).has M)).symm
    exact (congrArg Net.Link.value ((congrArg r.comp (Net.cellLink_id _ M)).trans
      r.comp_refl)).symm.trans (Net.Link.value_comp ..).symm

end Values

end ComputationalPaths.DependentPath
