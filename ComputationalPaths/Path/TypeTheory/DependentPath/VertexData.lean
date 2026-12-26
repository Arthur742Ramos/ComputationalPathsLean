/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.TwoComplex.BaseArrow
import ComputationalPaths.Path.TypeTheory.DependentPath.LaterMoves

/-!
# Vertices and base paths, in all later worlds

* `Spot.vertex v`: in every later world the vertex `v` with the trivial path.
* `Spot.ofBase p`: a base path `p` from `v` to `w` gives an arrow from the data of `v` to those of
  `w`, moved along the term of `p`.
* `Spot.ofBase_refl`, `Spot.ofBase_trans`, `Spot.ofBase_eq_iff`: its laws.  If a path between paths
  connects the arrows of `p` and `q`, then it is the path of a derivation.
* `Spot.vertex_res`, `Spot.ofBase_res`: all this commutes with maps of worlds.
-/

namespace ComputationalPaths.DependentPath

open TypedPath hiding Hom
open Judgement World TwoComplex CategoryTheory Bicategory

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {Δ Δ' : World S X.rel}
  {v w z : X.graph.Vertex}

/-- The path between paths of `Under.ofBase`, from `refl a ⬝ p` to `p ⬝ refl b`. -/
def baseTerm (a b p : Tm S) : Tm S :=
  Tm.trans (.id .base a b) (Tm.trans .base a a b (.refl a) p) p (Tm.trans .base a b b p (.refl b))
    (Tm.lunit .base a b p) (Tm.symm (.id .base a b) (Tm.trans .base a b b p (.refl b)) p
      (Tm.runit .base a b p))

theorem baseTerm_subst (a b p : Tm S) (σ : Nat → Tm S) : (baseTerm a b p).subst σ =
    baseTerm (a.subst σ) (b.subst σ) (p.subst σ) := by
  simp only [baseTerm, Tm.trans_subst, Tm.symm_subst, Tm.lunit_subst, Tm.runit_subst, Exp.subst]

theorem baseTerm_ok {Δ : World S X.rel} {a b : PointOf Δ .base} (p : PathOf a b) :
    Δ.Has (baseTerm a.1 b.1 p.1) (.id (.id .base a.1 b.1)
      ((PathOf.one a).comp p).1 (p.comp (.one b)).1) := p.2.lunit.trans₂ p.2.runit.symm₂

theorem ofBase_eq (Δ : World S X.rel) (p : BasePath X.graph v w) : Under.ofBase Δ.reading p =
    Under.cls (x := Under.self Δ.reading v)
      (y := (Under.push (Δ.reading.path p)).obj (Under.self Δ.reading w)) p
        (Cell.mk _ (baseTerm_ok (Δ.reading.path p))) :=
  congrArg (fun η => Under.cls (x := Under.self Δ.reading v)
    (y := (Under.push (Δ.reading.path p)).obj (Under.self Δ.reading w)) p
      (Cell.lunit (Δ.reading.path p) ≫ η)) (Cell.inv_mk (Δ.reading.path p).2.runit)

theorem res_ofBase {Δ Δ' : World S X.rel} (θ : World.Hom Δ' Δ) (p : BasePath X.graph v w) :
    HEq ((World.Data.res θ).map (Under.ofBase Δ.reading p)) (Under.ofBase Δ'.reading p) := by
  have hr := (congrArg Subtype.val (Δ.reading_path_res θ p)).symm
  rw [ofBase_eq, ofBase_eq]
  refine World.Data.cls_heq (x := World.Data.resObj θ (Under.self Δ.reading v))
    (y := World.Data.resObj θ ((Under.push (Δ.reading.path p)).obj (Under.self Δ.reading w)))
    (x' := Under.self Δ'.reading v)
    (y' := (Under.push (Δ'.reading.path p)).obj (Under.self Δ'.reading w))
    rfl rfl rfl rfl ?_ HEq.rfl ?_
  · exact (Tm.trans_subst _ _ _ _ _ _ _).trans
      (congrArg (fun q => Tm.trans .base (.vertex v) (.vertex w) (.vertex w) q
        (.refl (.vertex w))) hr)
  · exact (baseTerm_subst (.vertex v) (.vertex w) (Δ.reading.path p).1 θ.sub).trans
      (congrArg (baseTerm (.vertex v) (.vertex w)) hr)

namespace World.Data

/-- The vertex `v` with the trivial path, for a point that is `v`. -/
noncomputable def selfAt {a : PointOf Δ .base} (h : a.1 = .vertex v) : Δ.Data a :=
  move (Subtype.ext h.symm) |>.obj (Under.self Δ.reading v)

theorem selfAt_heq {a : PointOf Δ .base} (h : a.1 = .vertex v) :
    HEq (selfAt h) (Under.self Δ.reading v) := move_obj_heq _ _

theorem selfAt_res {θ : World.Hom Δ' Δ} {a : PointOf Δ .base} {a' : PointOf Δ' .base}
    (ea : a'.1 = a.1.subst θ.sub) (h : a.1 = .vertex v) (h' : a'.1 = .vertex v) :
    ((rawBase S).res θ a a' ea).obj (selfAt h) = selfAt h' := by
  obtain rfl : a = Δ.reading.obj v := Subtype.ext h
  obtain rfl : a' = Δ'.reading.obj v := Subtype.ext h'
  rfl

/-- The arrow of a base path between points that are vertices. -/
noncomputable def ofBaseAt (p : BasePath X.graph v w) {a b : PointOf Δ .base} (ha : a.1 = .vertex v)
    (hb : b.1 = .vertex w) (q : PathOf a b) (hq : q.1 = (Δ.reading.path p).1) :
    selfAt ha ⟶ (push q).obj (selfAt hb) :=
  cast (by
    obtain rfl : a = Δ.reading.obj v := Subtype.ext ha
    obtain rfl : b = Δ.reading.obj w := Subtype.ext hb
    obtain rfl : q = Δ.reading.path p := Subtype.ext hq
    rfl) (Under.ofBase Δ.reading p)

theorem ofBaseAt_heq (p : BasePath X.graph v w) {a b : PointOf Δ .base} (ha : a.1 = .vertex v)
    (hb : b.1 = .vertex w) (q : PathOf a b) (hq : q.1 = (Δ.reading.path p).1) :
    HEq (ofBaseAt p ha hb q hq) (Under.ofBase Δ.reading p) := cast_heq _ _

theorem ofBaseAt_res {θ : World.Hom Δ' Δ} (p : BasePath X.graph v w) {a b : PointOf Δ .base}
    {a' b' : PointOf Δ' .base} (ea : a'.1 = a.1.subst θ.sub) (ha : a.1 = .vertex v)
    (hb : b.1 = .vertex w) {q : PathOf a b} (hq : q.1 = (Δ.reading.path p).1)
    (ha' : a'.1 = .vertex v)
    (hb' : b'.1 = .vertex w) {q' : PathOf a' b'} (hq' : q'.1 = (Δ'.reading.path p).1) :
    HEq (((rawBase S).res θ a a' ea).map (ofBaseAt p ha hb q hq)) (ofBaseAt p ha' hb' q' hq') := by
  obtain rfl : a = Δ.reading.obj v := Subtype.ext ha
  obtain rfl : b = Δ.reading.obj w := Subtype.ext hb
  obtain rfl : q = Δ.reading.path p := Subtype.ext hq
  obtain rfl : a' = Δ'.reading.obj v := Subtype.ext ha'
  obtain rfl : b' = Δ'.reading.obj w := Subtype.ext hb'
  obtain rfl : q' = Δ'.reading.path p := Subtype.ext hq'
  exact res_ofBase θ p

end World.Data

namespace Spot

open World (Data)

theorem vertex_ok {x y : Later (Δ.reading.obj v)} (f : x ⟶ y) :
    (((rawBase S).data (Δ.reading.obj v)).step f).obj (Data.selfAt (v := v) x.eq) =
      Data.selfAt (v := v) y.eq := Data.selfAt_res (Later.compat _ f) x.eq y.eq

/-- **The vertex `v`, with the trivial path in every later world.** -/
noncomputable def vertex (Δ : World S X.rel) (v : X.graph.Vertex) : Δ.Spot (Δ.reading.obj v) :=
  Sys.Sec.ofEq (P := (rawBase S).data (Δ.reading.obj v)) (fun x => Data.selfAt (v := v) x.eq)
    vertex_ok

theorem vertex_map {x y : Later (Δ.reading.obj v)} (f : x ⟶ y) :
    HEq ((vertex Δ v).map f) (𝟙 (Data.selfAt (v := v) y.eq)) :=
  Sys.Sec.ofEq_map (P := (rawBase S).data (Δ.reading.obj v)) _ vertex_ok f

theorem path_base (p : BasePath X.graph v w) (x : Later (Δ.reading.obj v)) :
    (x.path (b := Δ.reading.obj w) (Δ.reading.path p)).1 = (x.world.reading.path p).1 :=
  (congrArg Subtype.val (World.reading_path_res x.map p)).symm

/-- **The arrow of a base path.** -/
noncomputable def ofBase (Δ : World S X.rel) (p : BasePath X.graph v w) :
    vertex Δ v ⟶ (push (Δ.reading.path p)).obj (vertex Δ w) :=
  Sys.Sec.mkHom (fun x => Data.ofBaseAt p x.eq rfl _ (path_base p x)) fun {x y} f => by
    let α : Data.selfAt (v := v) y.eq ⟶ (Data.push (y.path (Δ.reading.path p))).obj
      (Data.selfAt (a := bpt y.map (Δ.reading.obj w)) rfl) :=
        Data.ofBaseAt p y.eq rfl _ (path_base p y)
    have ea := Later.compat _ f
    have eb := Later.compat _ ((Later.turn _ (Δ.reading.obj w)).map f)
    refine comp_eq_of_heq ((Category.id_comp α).trans (Category.comp_id α).symm)
      (Data.selfAt_res ea x.eq y.eq) rfl ?_ rfl (vertex_map f) HEq.rfl
        (Data.ofBaseAt_res p ea x.eq rfl (path_base p x) y.eq rfl (path_base p y)) ?_
    · exact (raw_push_obj ea eb (Later.path_res f _) _).trans
        (congrArg _ (Data.selfAt_res eb rfl rfl))
    · refine (push_map_app _ _ f).trans ((Data.push_map_heq rfl rfl
        (heq_of_eq (Data.selfAt_res eb rfl rfl)) HEq.rfl (vertex_map _)).trans ?_)
      exact heq_of_eq ((Data.push _).map_id _)

theorem ofBase_heq (p : BasePath X.graph v w) (x : Later (Δ.reading.obj v)) :
    HEq ((ofBase Δ p).app x) (Under.ofBase x.world.reading p) :=
  Data.ofBaseAt_heq p x.eq rfl _ (path_base p x)

theorem ofBase_refl : ofBase Δ (.refl v) = unit (vertex Δ v) := by
  refine Sys.Sec.hom_ext fun x => eq_of_heq ((ofBase_heq (.refl v) x).trans (HEq.trans ?_
    (unit_heq _ x).symm))
  refine Later.cases (motive := fun x => HEq (Under.ofBase x.world.reading (.refl v))
    (Data.unitArr ((vertex Δ v).obj x))) (fun Γ m => ?_) x
  exact heq_of_eq Under.ofBase_refl

theorem ofBase_trans (p : BasePath X.graph v w) (q : BasePath X.graph w z) :
    ofBase Δ (p.trans q) = ofBase Δ p ≫ (push (Δ.reading.path p)).map (ofBase Δ q) ≫
      assoc (Δ.reading.path p) (Δ.reading.path q) (vertex Δ z) := by
  refine Sys.Sec.hom_ext fun x => eq_of_heq ((ofBase_heq (p.trans q) x).trans ?_)
  refine Later.cases (motive := fun x => HEq (Under.ofBase x.world.reading (p.trans q))
    ((ofBase Δ p).app x ≫ ((push (Δ.reading.path p)).map (ofBase Δ q)).app x ≫
      (assoc (Δ.reading.path p) (Δ.reading.path q) (vertex Δ z)).app x)) (fun Γ m => ?_) x
  let x : Later (Δ.reading.obj v) := ⟨Γ, m, bpt m (Δ.reading.obj v), rfl⟩
  let y := (Later.turn _ (Δ.reading.obj w)).obj x
  have hp : (Γ.reading.path p).1 = (x.path (Δ.reading.path p)).1 := (path_base p x).symm
  have hq : (Γ.reading.path q).1 = (y.path (Δ.reading.path q)).1 := (path_base q y).symm
  have hz := Data.push_obj_heq (S := S) rfl hq (HEq.refl (Under.self Γ.reading z))
  have hc := Data.push_obj_heq (S := S) rfl (path_base (p.trans q) x).symm
    (HEq.refl (Under.self Γ.reading z))
  refine (heq_of_eq (Under.ofBase_trans p q)).trans (comp_heq_of_heq rfl ?_ hc (ofBase_heq p x).symm
    (comp_heq_of_heq ?_ ?_ hc ?_ ?_))
  · exact Data.push_obj_heq rfl hp HEq.rfl
  · exact Data.push_obj_heq rfl hp HEq.rfl
  · exact Data.push_obj_heq rfl hp (heq_of_eq hz)
  · exact Data.push_map_heq rfl hp HEq.rfl (heq_of_eq hz) (ofBase_heq q y).symm
  · have h := assoc_app (Δ.reading.path p) (Δ.reading.path q) (vertex Δ z) x
    refine HEq.trans ?_ h.symm
    exact Data.assocArr_heq rfl rfl hp hq (HEq.refl (Under.self Γ.reading z))

theorem _root_.ComputationalPaths.DependentPath.Cell.on_first {a b a' b' : PointOf Δ .base}
    {q r : PathOf a b} {q' r' : PathOf a' b'}
    (ea : a'.1 = a.1.subst (World.Hom.id Δ).sub) (eb : b'.1 = b.1.subst (World.Hom.id Δ).sub)
    (hq : q'.1 = q.1.subst (World.Hom.id Δ).sub) (hr : r'.1 = r.1.subst (World.Hom.id Δ).sub)
    (t : q ⟶ r) : HEq (Cell.on ea eb hq hr t) t := by
  obtain rfl : a' = a := Subtype.ext (ea.trans (Exp.subst_var _))
  obtain rfl : b' = b := Subtype.ext (eb.trans (Exp.subst_var _))
  obtain rfl : q' = q := Subtype.ext (hq.trans (Exp.subst_var _))
  obtain rfl : r' = r := Subtype.ext (hr.trans (Exp.subst_var _))
  induction t using Cell.ind with | _ s hs =>
    exact heq_of_eq (Cell.mk_congr (Exp.subst_var _))

/-- **A path between paths connects the arrows of two base paths exactly if it is that of a
derivation.** -/
theorem ofBase_eq_iff {p q : BasePath X.graph v w} (t : Δ.reading.path p ⟶ Δ.reading.path q) :
    ofBase Δ p ≫ cell t (vertex Δ w) = ofBase Δ q ↔ ∃ d : Deriv X p q, Δ.reading.der d = t := by
  refine Iff.trans ?_ (Under.ofBase_eq_iff t)
  have hf := ((rawBase S).ev_isEquivalence (Δ.reading.obj v)).faithful
  let x := Later.first (Δ.reading.obj v)
  have hp : ∀ p : BasePath X.graph v w, (x.path (b := Δ.reading.obj w) (Δ.reading.path p)).1 =
      (Δ.reading.path p).1 := fun p => path_base p x
  have h₁ : HEq ((ofBase Δ p ≫ cell t (vertex Δ w)).app x) (CategoryStruct.comp
      (Z := (Data.push (Δ.reading.path q)).obj (Under.self Δ.reading w)) (Under.ofBase Δ.reading p)
        (Data.cellArr t (Under.self Δ.reading w))) :=
    comp_heq_of_heq rfl (Data.push_obj_heq rfl (hp p) HEq.rfl)
      (Data.push_obj_heq rfl (hp q) HEq.rfl)
      (ofBase_heq p x) (Data.cellArr_heq rfl (hp p) (hp q) (Cell.on_first _ _ _ _ t) HEq.rfl)
  have h₂ : HEq ((ofBase Δ q).app x) (Under.ofBase Δ.reading q) := ofBase_heq q x
  refine ⟨fun h => ?_, fun h => hf.map_injective ?_⟩
  · exact eq_of_heq (h₁.symm.trans ((heq_of_eq (congrArg (fun m => m.app x) h)).trans h₂))
  · exact eq_of_heq (h₁.trans ((heq_of_eq h).trans h₂.symm))

theorem vertex_res (θ : World.Hom Δ' Δ) :
    (res (θ := θ) (a' := Δ'.reading.obj v) rfl).obj (vertex Δ v) = vertex Δ' v := by
  refine Sys.Sec.ext_heq (fun x => rfl) fun f => ?_
  exact (vertex_map _).trans (vertex_map f).symm

theorem ofBase_res (θ : World.Hom Δ' Δ) (p : BasePath X.graph v w) :
    HEq ((res (θ := θ) (a' := Δ'.reading.obj v) rfl).map (ofBase Δ p)) (ofBase Δ' p) := by
  refine Sys.Sec.hom_heq (vertex_res θ) ((push_res_obj rfl rfl
    (congrArg Subtype.val (World.reading_path_res θ p)) _).trans (congrArg _ (vertex_res θ)))
      fun x => ?_
  exact (ofBase_heq p _).trans (ofBase_heq p x).symm

end Spot

end ComputationalPaths.DependentPath
