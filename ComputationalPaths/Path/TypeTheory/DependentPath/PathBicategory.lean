/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.TwoComplex.Coherence
import ComputationalPaths.Path.TypeTheory.DependentPath.PathCells

/-!
# Points, paths and paths between paths form a bicategory

For every type of the calculus, in every context, the points are the objects of a bicategory, the
paths are its arrows, and the paths between paths up to connection are its 2-cells.  All arrows
have inverses.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World CategoryTheory
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-- The points of a type in a context. -/
def PointOf (Δ : World S R) (A : Ty S) : Type u := {a : Tm S // Δ.Has a A}

variable {Δ : World S R} {A : Ty S} {a b c d e : PointOf Δ A}

/-- The paths between two points. -/
def PathOf (a b : PointOf Δ A) : Type u := {p : Tm S // Δ.Has p (.id A a.1 b.1)}

variable {p p' q q' r r' : PathOf a b}

/-- The paths between two paths, up to connection. -/
def Cell (p q : PathOf a b) : Type u :=
  Quotient (α := {t : Tm S // Δ.Has t (.id (.id A a.1 b.1) p.1 q.1)})
    ⟨fun s t => Connected R Δ.ctx (.id (.id A a.1 b.1) p.1 q.1) s.1 t.1, fun s => .self s.2,
      .flip, .then⟩

namespace Cell

/-- The class of a path between paths. -/
def mk (t : Tm S) (h : Δ.Has t (.id (.id A a.1 b.1) p.1 q.1)) : Cell p q := Quotient.mk _ ⟨t, h⟩

theorem mk_eq {s t : Tm S} {hs : Δ.Has s (.id (.id A a.1 b.1) p.1 q.1)}
    {ht : Δ.Has t (.id (.id A a.1 b.1) p.1 q.1)} : mk s hs = mk t ht ↔
      Connected R Δ.ctx (.id (.id A a.1 b.1) p.1 q.1) s t :=
  ⟨fun h => Quotient.exact (s := ⟨_, _⟩) h, fun h => Quotient.sound (s := ⟨_, _⟩) h⟩

theorem ind {P : Cell p q → Prop} (h : ∀ t ht, P (mk t ht)) (s : Cell p q) : P s :=
  Quotient.ind (fun t => h t.1 t.2) s

end Cell

/-- The trivial path. -/
def PathOf.one (a : PointOf Δ A) : PathOf a a := ⟨.refl a.1, a.2.refl₁⟩

/-- Composition of paths. -/
def PathOf.comp (p : PathOf a b) (q : PathOf b c) : PathOf a c := ⟨_, p.2.trans₂ q.2⟩

/-- The inverse of a path. -/
def PathOf.inv (p : PathOf a b) : PathOf b a := ⟨_, p.2.symm₂⟩

instance : Category (PathOf a b) where
  Hom := Cell
  id p := .mk (.refl p.1) p.2.refl₁
  comp := Quotient.map₂ (fun s t => ⟨_, s.2.trans₂ t.2⟩) fun _ _ h _ _ k => .trans₂ h k
  id_comp f := by induction f using Cell.ind; exact Cell.mk_eq.2 (.refl_trans₂ ‹_›)
  comp_id f := by induction f using Cell.ind; exact Cell.mk_eq.2 (.trans_refl₂ ‹_›)
  assoc f g h := by
    induction f using Cell.ind; induction g using Cell.ind; induction h using Cell.ind
    exact Cell.mk_eq.2 (.assoc₂ ‹_› ‹_› ‹_›)

namespace Cell

theorem isIso (η : p ⟶ q) : IsIso η := by
  induction η using Cell.ind with
  | _ t ht => exact ⟨mk _ ht.symm₂, mk_eq.2 (.trans_symm₂ ht), mk_eq.2 (.symm_trans₂ ht)⟩

attribute [instance] isIso

theorem inv_mk {t : Tm S} (h : Δ.Has t (.id (.id A a.1 b.1) p.1 q.1)) :
    CategoryTheory.inv (X := p) (Y := q) (mk t h) = mk _ h.symm₂ :=
  IsIso.inv_eq_of_hom_inv_id (X := p) (Y := q) (mk_eq.2 (.trans_symm₂ h))

/-- Composition with a path on the left. -/
def left (p : PathOf a b) {q q' : PathOf b c} : (q ⟶ q') → (p.comp q ⟶ p.comp q') :=
  Quotient.map (fun t => ⟨_, p.2.compL t.2⟩) fun _ t h =>
    let ⟨hY, hq, _⟩ := t.2.regular.2.id_inv
    let e := Connected.ap_congr (p.2.trans₂ hq).regular.2 (p.2.onL hY) h
    by simp only [Tm.onL_inst] at e; exact e

/-- Composition with a path on the right. -/
def right {p p' : PathOf a b} (q : PathOf b c) : (p ⟶ p') → (p.comp q ⟶ p'.comp q) :=
  Quotient.map (fun t => ⟨_, q.2.compR t.2⟩) fun _ t h =>
    let ⟨hY, hp, _⟩ := t.2.regular.2.id_inv
    let e := Connected.ap_congr (Has.trans₂ hp q.2).regular.2 (q.2.onR hY) h
    by simp only [Tm.onR_inst] at e; exact e

theorem left_one (p : PathOf a b) (q : PathOf b c) : left p (𝟙 q) = 𝟙 _ := by
  have hY := q.2.regular.2
  have e := Connected.ap_refl (p.2.trans₂ q.2).regular.2 (p.2.onL hY) q.2
  rw [Tm.onL_inst] at e
  exact mk_eq.2 e

theorem right_one (p : PathOf a b) (q : PathOf b c) : right q (𝟙 p) = 𝟙 _ := by
  have hY := p.2.regular.2
  have e := Connected.ap_refl (p.2.trans₂ q.2).regular.2 (q.2.onR hY) p.2
  rw [Tm.onR_inst] at e
  exact mk_eq.2 e

theorem left_comp (p : PathOf a b) {q q' q'' : PathOf b c} (η : q ⟶ q') (θ : q' ⟶ q'') :
    left p (η ≫ θ) = left p η ≫ left p θ := by
  induction η using Cell.ind with | _ s hs =>
  induction θ using Cell.ind with | _ t ht =>
  have hY := q.2.regular.2
  have e := Connected.ap_trans (p.2.trans₂ q.2).regular.2 (p.2.onL hY) hs ht
  simp only [Tm.onL_inst] at e
  exact mk_eq.2 e

theorem right_comp {p p' p'' : PathOf a b} (q : PathOf b c) (η : p ⟶ p') (θ : p' ⟶ p'') :
    right q (η ≫ θ) = right q η ≫ right q θ := by
  induction η using Cell.ind with | _ s hs =>
  induction θ using Cell.ind with | _ t ht =>
  have hY := p.2.regular.2
  have e := Connected.ap_trans (p.2.trans₂ q.2).regular.2 (q.2.onR hY) hs ht
  simp only [Tm.onR_inst] at e
  exact mk_eq.2 e

theorem exchange {p p' : PathOf a b} {q q' : PathOf b c} (η : p ⟶ p') (θ : q ⟶ q') :
    left p θ ≫ right q' η = right q η ≫ left p' θ := by
  induction η using Cell.ind with | _ s hs =>
  induction θ using Cell.ind with | _ t ht => exact mk_eq.2 (.exchange hs ht)

/-- The path from `p ⬝ refl` to `p`. -/
def runit (p : PathOf a b) : p.comp (.one b) ⟶ p := mk _ p.2.runit

/-- The path from `refl ⬝ p` to `p`. -/
def lunit (p : PathOf a b) : (PathOf.one a).comp p ⟶ p := mk _ p.2.lunit

/-- The path from `(p ⬝ q) ⬝ r` to `p ⬝ (q ⬝ r)`. -/
def assoc (p : PathOf a b) (q : PathOf b c) (r : PathOf c d) :
    (p.comp q).comp r ⟶ p.comp (q.comp r) := mk _ (p.2.assoc q.2 r.2)

theorem runit_natural (η : p ⟶ q) : right (.one b) η ≫ runit q = runit p ≫ η := by
  induction η using Cell.ind with | _ s hs => exact mk_eq.2 (.runit_natural hs)

theorem lunit_natural (η : p ⟶ q) : left (.one a) η ≫ lunit q = lunit p ≫ η := by
  induction η using Cell.ind with | _ s hs => exact mk_eq.2 (.lunit_natural hs)

theorem assoc_natural_right (p : PathOf a b) (q : PathOf b c) {r s : PathOf c d} (η : r ⟶ s) :
    left (p.comp q) η ≫ assoc p q s = assoc p q r ≫ left p (left q η) := by
  induction η using Cell.ind with | _ t ht => exact mk_eq.2 (.assoc_natural_right p.2 q.2 ht)

theorem assoc_natural_mid (p : PathOf a b) {q s : PathOf b c} (r : PathOf c d) (η : q ⟶ s) :
    right r (left p η) ≫ assoc p s r = assoc p q r ≫ left p (right r η) := by
  induction η using Cell.ind with | _ t ht => exact mk_eq.2 (.assoc_natural_mid p.2 ht r.2)

theorem assoc_natural_left {p s : PathOf a b} (q : PathOf b c) (r : PathOf c d) (η : p ⟶ s) :
    right r (right q η) ≫ assoc s q r = assoc p q r ≫ right (q.comp r) η := by
  induction η using Cell.ind with | _ t ht => exact mk_eq.2 (.assoc_natural_left ht q.2 r.2)

/-! ## Values at the trivial path -/

theorem lunit_one (a : PointOf Δ A) : lunit (.one a) = runit (.one a) := mk_eq.2 (.lunit_refl a.2)

theorem assoc_one (p : PathOf a b) (q : PathOf b c) :
    assoc p q (.one c) ≫ left p (runit q) = runit (p.comp q) := by
  have e : assoc p q (.one c) = runit (p.comp q) ≫ CategoryTheory.inv (left p (runit q)) :=
    (mk_eq.2 (.assoc_refl p.2 q.2)).trans
      (congrArg (runit (p.comp q) ≫ ·) (inv_mk (p.2.compL q.2.runit)).symm)
  rw [e, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The pentagon, if the last path is trivial. -/
theorem pentagon_one (p : PathOf a b) (q : PathOf b c) (r : PathOf c d) :
    right (.one d) (assoc p q r) ≫ assoc p (q.comp r) (.one d) ≫ left p (assoc q r (.one d)) =
      assoc (p.comp q) r (.one d) ≫ assoc p q (r.comp (.one d)) := by
  rw [← cancel_mono (left p (left q (runit r)))]
  simp only [Category.assoc]
  rw [← left_comp, assoc_one, assoc_one, runit_natural, ← assoc_natural_right, ← assoc_one,
    Category.assoc]

/-- The triangle, if the last path is trivial. -/
theorem triangle_one (p : PathOf a b) :
    assoc p (.one b) (.one b) ≫ left p (lunit (.one b)) = right (.one b) (runit p) := by
  rw [lunit_one, assoc_one, ← cancel_mono (runit p), runit_natural]

theorem pentagon (p : PathOf a b) (q : PathOf b c) (r : PathOf c d) (s : PathOf d e) :
    right s (assoc p q r) ≫ assoc p (q.comp r) s ≫ left p (assoc q r s) =
      assoc (p.comp q) r s ≫ assoc p q (r.comp s) := by
  have hv := Hom.path_ok d.2
  have hp := p.2.wk₂ d.2
  have hq := q.2.wk₂ d.2
  have hr := r.2.wk₂ d.2
  have := Connected.along s.2 d.2
    ((hv.compR (hp.assoc hq hr)).trans₂ ((hp.assoc (hq.trans₂ hr) hv).trans₂
      (hp.compL (hq.assoc hr hv))))
    (((hp.trans₂ hq).assoc hr hv).trans₂ (hp.assoc hq (hr.trans₂ hv)))
    (by
      simp only [Tm.trans_subst, Tm.compL_subst, Tm.compR_subst, Tm.assoc_subst, Exp.subst,
        Exp.wk_wk_inst₂, inst₂_one, inst₂_zero]
      exact mk_eq.1 (pentagon_one p q r))
  simp only [Tm.trans_subst, Tm.compL_subst, Tm.compR_subst, Tm.assoc_subst, Exp.subst,
    Exp.wk_wk_inst₂, inst₂_one, inst₂_zero] at this
  exact mk_eq.2 this

theorem triangle (p : PathOf a b) (q : PathOf b c) :
    assoc p (.one b) q ≫ left p (lunit q) = right q (runit p) := by
  have hv := Hom.path_ok b.2
  have hp := p.2.wk₂ b.2
  have h₁ := (b.2.wk₂ b.2).refl₁
  have := Connected.along q.2 b.2 ((hp.assoc h₁ hv).trans₂ (hp.compL hv.lunit)) (hv.compR hp.runit)
    (by
      simp only [Tm.trans_subst, Tm.compL_subst, Tm.compR_subst, Tm.assoc_subst, Exp.subst,
        Tm.runit_subst, Tm.lunit_subst, Exp.wk_wk_inst₂, inst₂_one, inst₂_zero]
      exact mk_eq.1 (triangle_one p))
  simp only [Tm.trans_subst, Tm.compL_subst, Tm.compR_subst, Tm.assoc_subst, Exp.subst,
        Tm.runit_subst, Tm.lunit_subst, Exp.wk_wk_inst₂, inst₂_one, inst₂_zero] at this
  exact mk_eq.2 this

end Cell

/-- An invertible 2-cell, as an isomorphism. -/
noncomputable abbrev Cell.iso (η : p ⟶ q) : p ≅ q := asIso η

noncomputable instance : Bicategory (PointOf Δ A) where
  Hom := PathOf
  id := .one
  comp := .comp
  whiskerLeft p _ _ η := Cell.left p η
  whiskerRight η q := Cell.right q η
  associator p q r := Cell.iso (Cell.assoc p q r)
  leftUnitor p := Cell.iso (Cell.lunit p)
  rightUnitor p := Cell.iso (Cell.runit p)
  whiskerLeft_id := Cell.left_one
  whiskerLeft_comp p _ _ _ := Cell.left_comp p
  id_whiskerLeft η := by
    change _ = Cell.lunit _ ≫ η ≫ CategoryTheory.inv (Cell.lunit _)
    rw [← Category.assoc, ← Cell.lunit_natural, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  comp_whiskerLeft p q _ _ η := by
    change _ = Cell.assoc _ _ _ ≫ _ ≫ CategoryTheory.inv (Cell.assoc _ _ _)
    rw [← Category.assoc, ← Cell.assoc_natural_right, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  id_whiskerRight := Cell.right_one
  comp_whiskerRight η θ q := Cell.right_comp q η θ
  whiskerRight_id η := by
    change _ = Cell.runit _ ≫ η ≫ CategoryTheory.inv (Cell.runit _)
    rw [← Category.assoc, ← Cell.runit_natural, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  whiskerRight_comp η q r := by
    change _ = CategoryTheory.inv (Cell.assoc _ _ _) ≫ _ ≫ Cell.assoc _ _ _
    rw [Cell.assoc_natural_left, IsIso.inv_hom_id_assoc]
  whisker_assoc p _ _ η r := by
    change _ = Cell.assoc _ _ _ ≫ _ ≫ CategoryTheory.inv (Cell.assoc _ _ _)
    rw [← Category.assoc, ← Cell.assoc_natural_mid, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  whisker_exchange η θ := Cell.exchange η θ
  pentagon := Cell.pentagon
  triangle := Cell.triangle

/-! ## Inverses -/

namespace Cell

/-- The inverse of a path between paths. -/
def inv₂ : (p ⟶ q) → (p.inv ⟶ q.inv) :=
  Quotient.map (fun t => ⟨_, t.2.compI⟩) fun _ t h =>
    let ⟨hY, hp, _⟩ := t.2.regular.2.id_inv
    let e := Connected.ap_congr (Has.symm₂ hp).regular.2 (.onI hY) h
    by simp only [Tm.onI_inst] at e; exact e

theorem inv₂_one (p : PathOf a b) : inv₂ (𝟙 p) = 𝟙 _ := by
  have hY := p.2.regular.2
  have e := Connected.ap_refl p.2.symm₂.regular.2 (.onI hY) p.2
  rw [Tm.onI_inst] at e
  exact mk_eq.2 e

/-- The path from `p ⬝ p⁻¹` to `refl`. -/
def rinv (p : PathOf a b) : p.comp p.inv ⟶ .one a := mk _ p.2.rinv

/-- The path from `p⁻¹ ⬝ p` to `refl`. -/
def linv (p : PathOf a b) : p.inv.comp p ⟶ .one b := mk _ p.2.linv

/-- The path from `refl⁻¹` to `refl`. -/
def srefl (a : PointOf Δ A) : (PathOf.one a).inv ⟶ .one a := mk _ a.2.srefl

theorem rinv_one (a : PointOf Δ A) :
    rinv (.one a) = left (.one a) (srefl a) ≫ runit (.one a) := mk_eq.2 (.rinv_refl a.2)

theorem linv_one (a : PointOf Δ A) :
    linv (.one a) = runit (PathOf.one a).inv ≫ srefl a := mk_eq.2 (.linv_refl a.2)

theorem rinv_natural (η : p ⟶ q) : right p.inv η ≫ left q (inv₂ η) ≫ rinv q = rinv p := by
  induction η using Cell.ind with | _ t ht =>
  have hv := Hom.path_ok p.2
  have hp := p.2.wk₂ p.2
  have hq := Hom.end_ok p.2
  have := Connected.along ht p.2 ((hp.symm₂.compR hv).trans₂ ((Has.compL hq hv.compI).trans₂
    (Has.rinv hq))) hp.rinv (by
      simp only [Tm.trans_subst, Tm.symm_subst, Tm.compL_subst, Tm.compR_subst, Tm.compI_subst,
        Tm.rinv_subst, Exp.subst, Exp.wk_wk_inst₂, inst₂_one, inst₂_zero]
      suffices h : right p.inv (𝟙 p) ≫ left p (inv₂ (𝟙 p)) ≫ rinv p = rinv p from mk_eq.1 h
      rw [right_one, inv₂_one, left_one, Category.id_comp, Category.id_comp])
  simp only [Tm.trans_subst, Tm.symm_subst, Tm.compL_subst, Tm.compR_subst, Tm.compI_subst,
    Tm.rinv_subst, Exp.subst, Exp.wk_wk_inst₂, inst₂_one, inst₂_zero] at this
  exact mk_eq.2 this

theorem linv_natural (η : p ⟶ q) : right p (inv₂ η) ≫ left q.inv η ≫ linv q = linv p := by
  induction η using Cell.ind with | _ t ht =>
  have hv := Hom.path_ok p.2
  have hp := p.2.wk₂ p.2
  have hq := Hom.end_ok p.2
  have := Connected.along ht p.2 ((hp.compR hv.compI).trans₂ ((Has.compL (Has.symm₂ hq) hv).trans₂
    (Has.linv hq))) hp.linv (by
      simp only [Tm.trans_subst, Tm.symm_subst, Tm.compL_subst, Tm.compR_subst, Tm.compI_subst,
        Tm.linv_subst, Exp.subst, Exp.wk_wk_inst₂, inst₂_one, inst₂_zero]
      suffices h : right p (inv₂ (𝟙 p)) ≫ left p.inv (𝟙 p) ≫ linv p = linv p from mk_eq.1 h
      rw [inv₂_one, right_one, left_one, Category.id_comp, Category.id_comp])
  simp only [Tm.trans_subst, Tm.symm_subst, Tm.compL_subst, Tm.compR_subst, Tm.compI_subst,
    Tm.linv_subst, Exp.subst, Exp.wk_wk_inst₂, inst₂_one, inst₂_zero] at this
  exact mk_eq.2 this

private theorem zigzag_one (a : PointOf Δ A) :
    right (.one a) (rinv (.one a)) ≫ lunit (.one a) =
      assoc (.one a) (PathOf.one a).inv (.one a) ≫ left (.one a) (linv (.one a)) ≫
        runit (.one a) := by
  rw [lunit_one, runit_natural, linv_one, left_comp, ← Category.assoc (assoc _ _ _),
    ← Category.assoc (assoc _ _ _), assoc_one, rinv_one, Category.assoc]

/-- The two ways to cancel in `p ⬝ p⁻¹ ⬝ p` are connected. -/
theorem zigzag (p : PathOf a b) :
    right p (rinv p) ≫ lunit p = assoc p p.inv p ≫ left p (linv p) ≫ runit p := by
  have hv := Hom.path_ok a.2
  have := Connected.along p.2 a.2 ((hv.compR hv.rinv).trans₂ hv.lunit)
    ((hv.assoc hv.symm₂ hv).trans₂ ((hv.compL hv.linv).trans₂ hv.runit)) (by
      simp only [Tm.trans_subst, Tm.symm_subst, Tm.compL_subst, Tm.compR_subst, Tm.assoc_subst,
        Tm.rinv_subst, Tm.linv_subst, Tm.runit_subst, Tm.lunit_subst, Exp.subst, Exp.wk_wk_inst₂,
        inst₂_one, inst₂_zero]
      exact mk_eq.1 (zigzag_one a))
  simp only [Tm.trans_subst, Tm.symm_subst, Tm.compL_subst, Tm.compR_subst, Tm.assoc_subst,
    Tm.rinv_subst, Tm.linv_subst, Tm.runit_subst, Tm.lunit_subst, Exp.subst, Exp.wk_wk_inst₂,
    inst₂_one, inst₂_zero] at this
  exact mk_eq.2 this

end Cell

noncomputable instance : TwoComplex.Inverses (PointOf Δ A) where
  inv := PathOf.inv
  inv₂ := Cell.inv₂
  unit := Cell.rinv
  counit := Cell.linv
  isIso := Cell.isIso
  unit_nat := Cell.rinv_natural
  counit_nat := Cell.linv_natural
  triangle := Cell.zigzag

end ComputationalPaths.DependentPath
