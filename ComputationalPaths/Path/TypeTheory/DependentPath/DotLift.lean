/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Dots
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessLift

/-!
# Lifting data along a path

Let `u` be a point of the base over `Δ.path a`.  Data of its end `u[b, p]` lift to data of `u`.
The lift has a formula: with the path `m` from `u[a, refl a]` to `u`, it sends a path `α` from
`u[b, p]` to a vertex to `(m⁻¹ ⬝ m[b, p]) ⬝ α`.  So it commutes with maps of worlds.  At `(b, p)`
the lift is not equal to `α`, but cancelling `m[b, p]` gives an arrow from it to `α`.

* `liftPath`, `liftCell`: the two formulas.
* `Dots.cyl`: data over `K × Bool` from an arrow into the data at each corner.
* `StdLift u D X κ`: `X` is the lift of the data `D`, and `κ` gives the arrows to `D`.
* `StdLift.exists`, `StdLift.unique`, `StdLift.res`: there is exactly one lift, and it commutes
  with maps of worlds.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex CategoryTheory

universe u

/-! ## The formulas -/

section Formulas

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G} {Δ Δ' : World S R} {A : Ty S}
  {a b p q u α : Tm S} {v : G.Vertex}

/-- The path from `u[a, refl a]` to `u`, over the path variable. -/
def openPath (u a : Tm S) : Tm S :=
  jOver (.id .base (u.subst (inst₂ a (.refl a))).wk.wk u) a (.refl (u.subst (inst₂ a (.refl a))))

/-- The path from `u[a, refl a]` to `u[b, p]`. -/
def openPathAt (u a b p : Tm S) : Tm S := (openPath u a).subst (inst₂ b p)

/-- The path `m⁻¹ ⬝ m[b, p]` from `u` to `u[b, p]`. -/
def backPath (u a b p : Tm S) : Tm S :=
  Tm.trans .base u (u.subst (inst₂ a (.refl a))).wk.wk (u.subst (inst₂ b p)).wk.wk
    (Tm.symm .base (u.subst (inst₂ a (.refl a))).wk.wk u (openPath u a)) (openPathAt u a b p).wk.wk

/-- The lift of the path `α` from `u[b, p]` to `v`. -/
def liftPath (u a b p v α : Tm S) : Tm S :=
  Tm.trans .base u (u.subst (inst₂ b p)).wk.wk v (backPath u a b p) α.wk.wk

/-- The path from the lift of `α` at `(b, p)` to `α`. -/
def liftCell (u a b p v α : Tm S) : Tm S :=
  let y := u.subst (inst₂ b p)
  let x := u.subst (inst₂ a (.refl a))
  let m := openPathAt u a b p
  let l := Tm.trans .base y x y (Tm.symm .base x y m) m
  Tm.trans (.id .base y v) (Tm.trans .base y y v l α) (Tm.trans .base y y v (.refl y) α) α
    (Tm.compR .base y y v α l (.refl y) (Tm.linv .base x y m)) (Tm.lunit .base y v α)

variable (h : Δ.Has a A) (hp : Δ.Has p (.id A a b)) (hu : (Δ.path h).Has u .base)

include h hu in
theorem openPath_ok : (Δ.path h).Has (openPath u a)
    (.id .base (u.subst (inst₂ a (.refl a))).wk.wk u) := by
  have h₀ : Δ.Has (u.subst (inst₂ a (.refl a))) .base := hu.sub (Hom.base h)
  refine (jOver_spec h (.id (.base (Δ.path h).ok) (h₀.wk₂ h) hu) ?_).1
  have := h₀.refl₁
  simpa only [Hom.base, Hom.at, Hom.pt, Hom.id, Exp.subst, Exp.wk_wk_inst₂] using this

include h hp hu in
theorem openPathAt_ok : Δ.Has (openPathAt u a b p)
    (.id .base (u.subst (inst₂ a (.refl a))) (u.subst (inst₂ b p))) := by
  have := (openPath_ok h hu).sub (Hom.at h hp)
  simp only [Hom.at, Hom.pt, Hom.id, Exp.subst, Exp.wk_wk_inst₂] at this
  exact this

include h hp hu in
theorem liftPath_ok (hα : Δ.Has α (.id .base (u.subst (inst₂ b p)) (.vertex v))) :
    (Δ.path h).Has (liftPath u a b p (.vertex v) α) (.id .base u (.vertex v)) :=
  (((openPath_ok h hu).symm₂).trans₂ ((openPathAt_ok h hp hu).wk₂ h)).trans₂ (hα.wk₂ h)

include h hp hu in
theorem liftCell_ok (hα : Δ.Has α (.id .base (u.subst (inst₂ b p)) (.vertex v))) :
    Δ.Has (liftCell u a b p (.vertex v) α) (.id (.id .base (u.subst (inst₂ b p)) (.vertex v))
      ((liftPath u a b p (.vertex v) α).subst (inst₂ b p)) α) := by
  have := (hα.compR (openPathAt_ok h hp hu).linv).trans₂ hα.lunit
  simp only [liftPath, backPath, Tm.trans_subst, Tm.symm_subst, Exp.wk_wk_inst₂, Exp.subst]
  exact this

variable (θ : Hom Δ' Δ)

theorem openPath_subst (u a : Tm S) (σ : Nat → Tm S) :
    (openPath u a).subst (lift (lift σ)) = openPath (u.subst (lift (lift σ))) (a.subst σ) := by
  simp only [openPath, jOver_subst, Exp.subst, wk_subst_lift, Tm.subst_inst₂]

theorem openPathAt_subst (u a b p : Tm S) (σ : Nat → Tm S) : (openPathAt u a b p).subst σ =
    openPathAt (u.subst (lift (lift σ))) (a.subst σ) (b.subst σ) (p.subst σ) := by
  simp only [openPathAt, Tm.subst_inst₂, openPath_subst]

theorem liftPath_subst (u a b p α : Tm S) (v : G.Vertex) (σ : Nat → Tm S) :
    (liftPath u a b p (.vertex v) α).subst (lift (lift σ)) =
      liftPath (u.subst (lift (lift σ))) (a.subst σ) (b.subst σ) (p.subst σ) (.vertex v)
        (α.subst σ) := by
  simp only [liftPath, backPath, Tm.trans_subst, Tm.symm_subst, wk_subst_lift, Tm.subst_inst₂,
    openPath_subst, openPathAt_subst, Exp.subst]

theorem liftCell_subst (u a b p v α : Tm S) (σ : Nat → Tm S) :
    (liftCell u a b p v α).subst σ =
      liftCell (u.subst (lift (lift σ))) (a.subst σ) (b.subst σ) (p.subst σ) (v.subst σ)
        (α.subst σ) := by
  simp only [liftCell, Tm.trans_subst, Tm.symm_subst, Tm.compR_subst, Tm.linv_subst,
    Tm.lunit_subst, Tm.subst_inst₂, openPathAt_subst, Exp.subst]

end Formulas

/-! ## Data with an arrow into them at each corner -/

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {Δ Δ' : World S X.rel} {K K' : Type}

namespace Dots

section Cyl

variable {a : PointOf Δ .base} (o o' : K → Δ.Data a) (m : ∀ k l, o k ⟶ o l)
  (mc : ∀ k l n, m k l ≫ m l n = m k n) (c : ∀ k, o' k ⟶ o k)

/-- The object at a corner of a cylinder. -/
def cylObj (x : K × Bool) : Δ.Data a := match x with
  | (k, true) => o k
  | (k, false) => o' k

/-- The arrow from a corner of a cylinder to its end. -/
noncomputable def cylTo : (x : K × Bool) → (cylObj o o' x ⟶ o x.1)
  | (_, true) => 𝟙 _
  | (k, false) => c k

/-- The data `o` at the end of the cylinder, the data `o'` at its start, and the arrows `c`
from the start to the end. -/
noncomputable def cyl : Dots Δ (K × Bool) where
  pt := a
  obj := cylObj o o'
  map x y := cylTo o o' c x ≫ m x.1 y.1 ≫ CategoryTheory.inv (cylTo o o' c y)
  map_comp x y z := by
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    rw [← mc x.1 y.1 z.1, Category.assoc]

end Cyl

theorem cyl_end {a : PointOf Δ .base} (o o' : K → Δ.Data a) (m) (mc) (c) :
    (cyl o o' m mc c).along (fun k => (k, true)) = ⟨a, o, m, mc⟩ := by
  refine ext' rfl (fun _ => rfl) (fun _ => rfl) fun k l => heq_of_eq ?_
  change 𝟙 _ ≫ m k l ≫ CategoryTheory.inv (𝟙 _) = m k l
  simp

theorem cyl_map {a : PointOf Δ .base} (o o' : K → Δ.Data a) (m) (mc) (c) (k : K) :
    (cyl o o' m mc c).map (k, false) (k, true) = c k := by
  change c k ≫ m k k ≫ CategoryTheory.inv (𝟙 _) = c k
  rw [show m k k = 𝟙 _ from map_self ⟨a, o, m, mc⟩ k]; simp

private theorem id_heq {C : Type u} [Category.{u} C] {x y : C} (h : x = y) :
    HEq (𝟙 x) (𝟙 y) := by
  subst h; rfl

/-- Data at one corner are equal if the datum is the same. -/
theorem unit_ext {D D' : Dots Δ Unit} (hp : D.pt.1 = D'.pt.1)
    (hv : (D.obj ()).vertex = (D'.obj ()).vertex) (ha : (D.obj ()).arrow.1 = (D'.obj ()).arrow.1) :
    D = D' := by
  refine ext' hp (fun _ => hv) (fun _ => ha) fun _ _ => ?_
  rw [map_self, map_self]
  have ho := World.Data.obj_heq hp hv ha
  obtain ⟨p, o, m, mc⟩ := D
  obtain ⟨p', o', m', mc'⟩ := D'
  obtain rfl : p = p' := Subtype.ext hp
  exact id_heq (eq_of_heq ho)

/-- Data over a cylinder are equal if the ends and the arrows to the ends are. -/
theorem cyl_ext {D D' : Dots Δ (K × Bool)}
    (h : D.along (fun k => (k, true)) = D'.along fun k => (k, true)) (hp : D.pt.1 = D'.pt.1)
    (hv : ∀ k, (D.obj (k, false)).vertex = (D'.obj (k, false)).vertex)
    (ha : ∀ k, (D.obj (k, false)).arrow.1 = (D'.obj (k, false)).arrow.1)
    (hm : ∀ k, HEq (D.map (k, false) (k, true)) (D'.map (k, false) (k, true))) : D = D' := by
  obtain ⟨p, o, m, mc⟩ := D
  obtain ⟨p', o', m', mc'⟩ := D'
  obtain rfl : p = p' := Subtype.ext hp
  simp only [along, Dots.mk.injEq, heq_eq_eq, true_and] at h
  obtain rfl : o = o' := funext fun x => by
    rcases x with ⟨k, _ | _⟩
    · exact eq_of_heq (World.Data.obj_heq rfl (hv k) (ha k))
    · exact congrFun h.1 k
  simp only [heq_eq_eq, true_and] at h hm
  have ht : ∀ x, m x (x.1, true) = m' x (x.1, true) := by
    rintro ⟨k, _ | _⟩
    · exact hm k
    · exact congrFun (congrFun h k) k
  refine ext' rfl (fun _ => rfl) (fun _ => rfl) fun x y => heq_of_eq ?_
  change m x y = m' x y
  rw [← cancel_mono (m y (y.1, true)), mc, ht y, mc', ← mc _ (x.1, true), ← mc' _ (x.1, true), ht x]
  exact congrArg _ (congrFun (congrFun h x.1) y.1)

/-- Restriction of a cylinder. -/
theorem cyl_res (θ : Hom Δ' Δ) {a : PointOf Δ .base} (o o' : K → Δ.Data a) (m) (mc) (c) :
    (cyl o o' m mc c).res θ = cyl (a := bpt θ a) (fun k => (Data.res θ).obj (o k))
      (fun k => (Data.res θ).obj (o' k)) (fun k l => (Data.res θ).map (m k l))
      (fun k l n => by rw [← Functor.map_comp, mc]) fun k => (Data.res θ).map (c k) := by
  refine cyl_ext ?_ rfl (fun _ => rfl) (fun _ => rfl) fun k => ?_
  · rw [along_res, cyl_end, cyl_end]; rfl
  · rw [cyl_map]; exact heq_of_eq (congrArg _ (cyl_map o o' m mc c k))

/-- **Data over two copies of the corners are determined by one side and by the two copies of each
single corner.** -/
theorem comb_ext [Nonempty K] {D D' : Dots Δ (K × Bool)}
    (h : D.along (fun k => (k, false)) = D'.along fun k => (k, false))
    (h' : ∀ k, D.along (fun e : Bool => (k, e)) = D'.along fun e => (k, e)) : D = D' := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have hp : D.pt = D'.pt := Dots.pt_eq h
  obtain ⟨p, o, m, mc⟩ := D
  obtain ⟨p', o', m', mc'⟩ := D'
  dsimp only at hp
  subst hp
  simp only [Dots.along, Dots.mk.injEq, heq_eq_eq, true_and] at h h'
  obtain rfl : o = o' := funext fun x => congrFun (h' x.1).1 x.2
  simp only [heq_eq_eq, true_and] at h h'
  refine Dots.ext_of (k₀, false) rfl (fun _ => rfl) (fun _ => rfl) fun ⟨k, e⟩ => heq_of_eq ?_
  dsimp only
  rw [← mc _ (k, false), ← mc' _ (k, false)]
  exact congrArg₂ _ (congrFun (congrFun h k₀) k) (congrFun (congrFun (h' k) false) e)

/-- **Such data can be prescribed.** -/
theorem exists_comb [Nonempty K] (D : Dots Δ K) (E : K → Dots Δ Bool)
    (h : ∀ k, (E k).along (fun _ : Unit => false) = D.along fun _ => k) :
    ∃ F : Dots Δ (K × Bool), F.along (fun k => (k, false)) = D ∧
      ∀ k, F.along (fun e : Bool => (k, e)) = E k := by
  have key : ∀ k, ∃ (o : Δ.Data D.pt) (m : o ⟶ D.obj k), ∀ G : Dots Δ Bool,
      G.pt = D.pt → HEq (G.obj false) (D.obj k) → HEq (G.obj true) o →
        HEq (G.map true false) m → G = E k := fun k => by
    have hk := h k
    generalize E k = G' at hk
    have hp : G'.pt = D.pt := Dots.pt_eq hk
    obtain ⟨p, o, m, mc⟩ := D
    obtain ⟨p', o', m', mc'⟩ := G'
    dsimp only at hp
    subst hp
    simp only [Dots.along, Dots.mk.injEq, heq_eq_eq, true_and] at hk
    have e₀ : o' false = o k := congrFun hk.1 ()
    dsimp only
    refine ⟨o' true, m' true false ≫ eqToHom e₀, ?_⟩
    rintro ⟨q, r, n, nc⟩ h₁ h₂ h₃ h₄
    dsimp only at h₁ h₂ h₃ h₄
    subst h₁
    have h₂ := eq_of_heq h₂
    have h₃ := eq_of_heq h₃
    obtain rfl : r = o' := funext fun e => by
      cases e
      · exact h₂.trans e₀.symm
      · exact h₃
    refine Dots.ext_of true rfl (fun _ => rfl) (fun _ => rfl) fun e => heq_of_eq ?_
    cases e
    · exact eq_of_heq (h₄.trans (comp_eqToHom_heq _ _))
    · exact (Dots.map_self ⟨_, _, n, nc⟩ true).trans (Dots.map_self ⟨_, _, m', mc'⟩ true).symm
  choose o m H using key
  let C := Dots.cyl D.obj o D.map D.map_comp m
  refine ⟨C.along fun x => (x.1, !x.2), Dots.cyl_end _ _ _ _ _, fun k => H k _ rfl HEq.rfl HEq.rfl
    (heq_of_eq (Dots.cyl_map _ _ _ D.map_comp _ k))⟩

end Dots

/-! ## The lift -/

section Lift

variable {A : Ty S} {a b p u : Tm S} (h : Δ.Has a A) (hp : Δ.Has p (.id A a b))
  (hu : (Δ.path h).Has u .base)

/-- The lift of a datum at one corner. -/
def liftObj (x : Δ.Data (bpt (Hom.at h hp) ⟨u, hu⟩)) : (Δ.path h).Data ⟨u, hu⟩ :=
  ⟨x.vertex, ⟨_, liftPath_ok h hp hu x.arrow.2⟩⟩

/-- The arrow from the end of the lift to the given datum. -/
noncomputable def liftArr (x : Δ.Data (bpt (Hom.at h hp) ⟨u, hu⟩)) :
    (Data.res (Hom.at h hp)).obj (liftObj h hp hu x) ⟶ x :=
  Under.ofCell (Cell.mk _ (liftCell_ok h hp hu x.arrow.2))

theorem liftArr_res (θ : Hom Δ' Δ) (x : Δ.Data (bpt (Hom.at h hp) ⟨u, hu⟩)) (hu')
    (x' : Δ'.Data (bpt (Hom.at (h.sub θ) (hp.sub' θ)) ⟨u.subst (lift (lift θ.sub)), hu'⟩))
    (e : x'.vertex = x.vertex) (e' : x'.arrow.1 = x.arrow.1.subst θ.sub) :
    HEq ((Data.res θ).map (liftArr h hp hu x)) (liftArr (h.sub θ) (hp.sub' θ) hu' x') := by
  obtain ⟨v, α, hα⟩ := x
  obtain ⟨v', α', hα'⟩ := x'
  dsimp only at e e'
  subst e e'
  have ey : (u.subst (inst₂ b p)).subst θ.sub =
    (u.subst (lift (lift θ.sub))).subst (inst₂ (b.subst θ.sub) (p.subst θ.sub)) :=
      Tm.subst_inst₂ u b p θ.sub
  have el : ((liftPath u a b p (.vertex v') α).subst (inst₂ b p)).subst θ.sub =
      (liftPath (u.subst (lift (lift θ.sub))) (a.subst θ.sub) (b.subst θ.sub) (p.subst θ.sub)
        (.vertex v') (α.subst θ.sub)).subst (inst₂ (b.subst θ.sub) (p.subst θ.sub)) := by
    rw [Tm.subst_inst₂, liftPath_subst]
  refine World.Data.cls_heq
    (x := Data.resObj θ (Data.resObj (Hom.at h hp) (liftObj h hp hu ⟨v', α, hα⟩)))
    (y := Data.resObj θ ⟨v', α, hα⟩) (x' := Data.resObj _ (liftObj _ _ hu' ⟨v', _, hα'⟩))
    (y' := ⟨v', _, hα'⟩) ey rfl el rfl rfl HEq.rfl ?_
  refine (Tm.trans_subst _ _ _ _ _ _ _).trans ?_
  congr 1
  · exact congrArg (fun t => Exp.id .base t (.vertex v')) ey
  · exact (Tm.trans_subst _ _ _ _ _ _ _).trans (congrArg₂ (fun t s => Tm.trans .base t
      (.vertex v') (.vertex v') s (.refl (.vertex v'))) ey el)
  · exact (Tm.runit_subst _ _ _ _ _).trans
      (congrArg₂ (fun t s => Tm.runit .base t (.vertex v') s) ey el)
  · exact liftCell_subst _ _ _ _ _ _ _

/-- The lift of data at several corners.  Its arrows are the only ones that fit. -/
noncomputable def liftDots (o : K → Δ.Data (bpt (Hom.at h hp) ⟨u, hu⟩)) (m : ∀ k l, o k ⟶ o l)
    (mc : ∀ k l n, m k l ≫ m l n = m k n) : Dots (Δ.path h) K :=
  haveI := Data.res_at_isEquivalence h hp (a := ⟨u, hu⟩)
  { pt := ⟨u, hu⟩
    obj := fun k => liftObj h hp hu (o k)
    map := fun k l => (Data.res (Hom.at h hp)).preimage
      (liftArr h hp hu (o k) ≫ m k l ≫ CategoryTheory.inv (liftArr h hp hu (o l)))
    map_comp := fun k l n => (Data.res (Hom.at h hp)).map_injective (by
      simp only [Functor.map_comp, Functor.map_preimage, Category.assoc, IsIso.inv_hom_id_assoc]
      rw [← mc k l n, Category.assoc]) }

/-- `X` is the lift of the data `D` of `u[b, p]` to `u`, and `κ` gives the arrows to `D` from the
restriction of `X`. -/
inductive StdLift : Tm S → Dots Δ K → Dots (Δ.path h) K → Dots Δ (K × Bool) → Prop
  | mk {u : Tm S} (hu : (Δ.path h).Has u .base)
      (o : K → Δ.Data (bpt (Hom.at h hp) ⟨u, hu⟩)) (m : ∀ k l, o k ⟶ o l)
      (mc : ∀ k l n, m k l ≫ m l n = m k n) : StdLift u ⟨_, o, m, mc⟩ (liftDots h hp hu o m mc)
        (.cyl o (fun k => (Data.res (Hom.at h hp)).obj (liftObj h hp hu (o k))) m mc
          fun k => liftArr h hp hu (o k))

namespace StdLift

variable {h hp} {D D' : Dots Δ K} {Y Y' : Dots (Δ.path h) K} {κ κ' : Dots Δ (K × Bool)}

theorem «exists» (hu : (Δ.path h).Has u .base) (D : Dots Δ K)
    (e : D.pt.1 = u.subst (Hom.at h hp).sub) : ∃ Y κ, StdLift h hp u D Y κ := by
  obtain ⟨c, o, m, mc⟩ := D
  obtain rfl : c = bpt (Hom.at h hp) ⟨u, hu⟩ := Subtype.ext e
  exact ⟨_, _, .mk hu o m mc⟩

theorem unique (H : StdLift h hp u D Y κ) (H' : StdLift h hp u D Y' κ') : Y = Y' ∧ κ = κ' := by
  generalize e : D = D' at H'
  obtain ⟨hu, o, m, mc⟩ := H
  obtain ⟨_, o', m', mc'⟩ := H'
  simp only [Dots.mk.injEq, heq_eq_eq, true_and] at e
  obtain ⟨rfl, e⟩ := e
  simp only [heq_eq_eq] at e
  subst e
  exact ⟨rfl, rfl⟩

theorem has (H : StdLift h hp u D Y κ) : (Δ.path h).Has u .base := by cases H; assumption

theorem pt_eq (H : StdLift h hp u D Y κ) : D.pt.1 = u.subst (inst₂ b p) := by cases H; rfl

theorem vertex_lift (H : StdLift h hp u D Y κ) (k : K) : (Y.obj k).vertex = (D.obj k).vertex := by
  cases H; rfl

theorem arrow_lift (H : StdLift h hp u D Y κ) (k : K) : (Y.obj k).arrow.1 =
    liftPath u a b p (.vertex (D.obj k).vertex) (D.obj k).arrow.1 := by
  cases H; rfl

theorem vertex_start (H : StdLift h hp u D Y κ) (k : K) :
    (κ.obj (k, false)).vertex = (D.obj k).vertex := by
  cases H; rfl

theorem arrow_start (H : StdLift h hp u D Y κ) (k : K) : (κ.obj (k, false)).arrow.1 =
    (liftPath u a b p (.vertex (D.obj k).vertex) (D.obj k).arrow.1).subst (inst₂ b p) := by
  cases H; rfl

theorem pt_lift (H : StdLift h hp u D Y κ) : Y.pt.1 = u := by cases H; rfl

theorem pt_cyl (H : StdLift h hp u D Y κ) : κ.pt.1 = u.subst (Hom.at h hp).sub := by cases H; rfl

theorem «end» (H : StdLift h hp u D Y κ) : κ.along (fun k => (k, true)) = D := by
  cases H; exact Dots.cyl_end _ _ _ _ _

theorem start (H : StdLift h hp u D Y κ) :
    κ.along (fun k => (k, false)) = Y.res (Hom.at h hp) := by
  obtain ⟨hu, o, m, mc⟩ := H
  refine Dots.ext' rfl (fun _ => rfl) (fun _ => rfl) fun k l => heq_of_eq ?_
  have := Data.res_at_isEquivalence h hp (a := ⟨u, hu⟩)
  exact ((Data.res (Hom.at h hp)).map_preimage _).symm

theorem along (H : StdLift h hp u D Y κ) (f : K' → K) :
    StdLift h hp u (D.along f) (Y.along f) (κ.along (Prod.map f id)) := by
  obtain ⟨hu, o, m, mc⟩ := H
  have := StdLift.mk (hp := hp) hu (fun k => o (f k)) (fun k l => m (f k) (f l))
    fun _ _ _ => mc _ _ _
  have e : (Dots.cyl o (fun k => (Data.res (Hom.at h hp)).obj (liftObj h hp hu (o k))) m mc
      fun k => liftArr h hp hu (o k)).along (Prod.map f id) = Dots.cyl (fun k => o (f k))
        (fun k => (Data.res (Hom.at h hp)).obj (liftObj h hp hu (o (f k))))
        (fun k l => m (f k) (f l)) (fun _ _ _ => mc _ _ _) fun k => liftArr h hp hu (o (f k)) := by
    refine Dots.cyl_ext ?_ rfl (fun _ => rfl) (fun _ => rfl) fun k => ?_
    · rw [Dots.cyl_end]
      exact congrArg (fun D : Dots Δ K => D.along f) (Dots.cyl_end _ _ m mc _)
    · rw [Dots.cyl_map]; exact heq_of_eq (Dots.cyl_map _ _ m mc _ (f k))
  rw [e]; exact this

/-- The arrows to the data commute with maps of worlds. -/
theorem map_res (H : StdLift h hp u D Y κ) (θ : Hom Δ' Δ) {D₁ : Dots Δ' K} {Y₁} {κ₁}
    (H₁ : StdLift (h.sub θ) (hp.sub' θ) (u.subst (lift (lift θ.sub))) D₁ Y₁ κ₁) (e : D₁ = D.res θ)
    (k : K) :
    HEq ((Data.res θ).map (κ.map (k, false) (k, true))) (κ₁.map (k, false) (k, true)) := by
  have e₁ := fun k => (congrArg (fun D : Dots Δ' K => (D.obj k).vertex) e :)
  have e₂ := fun k => (congrArg (fun D : Dots Δ' K => (D.obj k).arrow.1) e :)
  obtain ⟨hu, o, m, mc⟩ := H
  obtain ⟨hu', o', m', mc'⟩ := H₁
  rw [Dots.cyl_map, Dots.cyl_map]
  exact liftArr_res h hp hu θ (o k) hu' (o' k) (e₁ k) (e₂ k)

theorem res [Nonempty K] (H : StdLift h hp u D Y κ) (θ : Hom Δ' Δ) :
    StdLift (h.sub θ) (hp.sub' θ) (u.subst (lift (lift θ.sub))) (D.res θ)
      (Y.res (Hom.over h θ (h.sub θ) rfl rfl)) (κ.res θ) := by
  have eo := Hom.over_sub h θ (h.sub θ) rfl rfl
  have hu' : (Δ'.path (h.sub θ)).Has (u.subst (lift (lift θ.sub))) .base := by
    have := H.has.sub (Hom.over h θ (h.sub θ) rfl rfl)
    rwa [eo] at this
  obtain ⟨Y', κ', H'⟩ := StdLift.exists (hp := hp.sub' θ) hu' (D.res θ) (by
    rw [show (D.res θ).pt.1 = D.pt.1.subst θ.sub from rfl, H.pt_eq]
    exact Tm.subst_inst₂ u b p θ.sub)
  have e₀ : ∀ k, ((D.res θ).obj k).vertex = (D.obj k).vertex := fun _ => rfl
  have e₁ : ∀ k, ((D.res θ).obj k).arrow.1 = (D.obj k).arrow.1.subst θ.sub := fun _ => rfl
  have eκ : κ.res θ = κ' := by
    refine Dots.cyl_ext ?_ ?_ (fun k => ?_) (fun k => ?_) fun k => ?_
    · rw [Dots.along_res, H.end, H'.end]
    · rw [H'.pt_cyl, show (κ.res θ).pt.1 = κ.pt.1.subst θ.sub from rfl, H.pt_cyl]
      exact Tm.subst_inst₂ u b p θ.sub
    · rw [H'.vertex_start]; exact H.vertex_start k
    · refine (congrArg (fun t : Tm S => t.subst θ.sub) (H.arrow_start k)).trans
        (((Tm.subst_inst₂ _ b p θ.sub).trans ?_).trans (H'.arrow_start k).symm)
      rw [liftPath_subst]; rfl
    · exact H.map_res θ H' rfl k
  have ne : (Hom.at (h.sub θ) (hp.sub' θ)).IsEquiv := .at _ _
  have eY : Y.res (Hom.over h θ (h.sub θ) rfl rfl) = Y' := by
    refine Dots.lift_unique ne ?_ fun k => ?_
    · rw [Dots.res_res, Hom.over_at_eq h θ _ rfl rfl hp _ rfl rfl, ← Dots.res_res, ← H.start,
        ← H'.start, ← eκ, Dots.along_res]
    · refine Dots.unit_ext ?_ ?_ ?_
      · exact (congrArg (fun t : Tm S => t.subst (Hom.over h θ (h.sub θ) rfl rfl).sub)
          H.pt_lift).trans ((congrArg _ eo).trans H'.pt_lift.symm)
      · exact (H.vertex_lift k).trans (H'.vertex_lift k).symm
      · refine (congrArg (fun t : Tm S => t.subst (Hom.over h θ (h.sub θ) rfl rfl).sub)
          (H.arrow_lift k)).trans (((congrArg _ eo).trans ?_).trans (H'.arrow_lift k).symm)
        exact liftPath_subst u a b p _ _ θ.sub
  rw [eκ, eY]; exact H'

end StdLift

end Lift

end ComputationalPaths.DependentPath
