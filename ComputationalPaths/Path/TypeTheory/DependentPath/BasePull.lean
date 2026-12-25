/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.DotLinks

/-!
# Pulling data back along a path

A path `q` from `a` to `b` turns data of `b` into data of `a`: put `q` in front of each path to a
vertex.

* `Net.pull q`, `Net.Link.pull q`: this operation on data and on links.
* `Net.unitLink`, `Net.assocLink`, `Net.cellLink`: up to links, it is a functor of `q`.  These links
  are natural (`Net.unit_nat`, `Net.assoc_nat`, `Net.cell_nat`).
* `Net.exists_pull`, `Net.pull_injective`: every link between data pulled back along `q` comes from
  exactly one link.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex CategoryTheory Bicategory

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {Δ Δ' : World S X.rel} {K : Type}
  {a b d : PointOf Δ .base}

namespace Net

/-- Data of `b`, pulled back along the path `q` from `a` to `b`. -/
noncomputable def pull (q : PathOf a b) (N : Net b K) : Net a K where
  obj k := (Under.push (F := Δ.reading) q).obj (N.obj k)
  map k l := (Under.push (F := Δ.reading) q).map (N.map k l)
  map_comp k l n := by rw [← Functor.map_comp, N.map_comp]

/-- A link, pulled back along a path. -/
noncomputable def Link.pull (q : PathOf a b) {N N' : Net b K} (l : Link N N') :
    Link (N.pull q) (N'.pull q) where
  arr k := (Under.push (F := Δ.reading) q).map (l.arr k)
  nat k n := by
    change (Under.push (F := Δ.reading) q).map _ ≫ _ = _ ≫ (Under.push (F := Δ.reading) q).map _
    rw [← Functor.map_comp, ← Functor.map_comp, l.nat]

variable {N N' N'' : Net b K}

theorem Link.pull_comp (q : PathOf a b) (l : Link N N') (l' : Link N' N'') :
    (l.comp l').pull q = (l.pull q).comp (l'.pull q) :=
  Link.ext (funext fun _ => (Under.push (F := Δ.reading) q).map_comp _ _)

theorem Link.pull_refl (q : PathOf a b) (N : Net b K) :
    (Link.refl N).pull q = Link.refl (N.pull q) :=
  Link.ext (funext fun _ => (Under.push (F := Δ.reading) q).map_id _)

theorem pull_injective (q : PathOf a b) {l l' : Link N N'} (h : l.pull q = l'.pull q) : l = l' := by
  have := Under.push_faithful (F := Δ.reading) (a := a) (b := b) q
  exact Link.ext (funext fun k => (Under.push (F := Δ.reading) q).map_injective
    (congrArg (fun m : Link (N.pull q) (N'.pull q) => m.arr k) h))

theorem exists_pull (q : PathOf a b) (l : Link (N.pull q) (N'.pull q)) :
    ∃ l' : Link N N', l'.pull q = l := by
  have := Under.push_faithful (F := Δ.reading) (a := a) (b := b) q
  have := Under.push_full (F := Δ.reading) (a := a) (b := b) q
  have e : ∀ k, (Under.push (F := Δ.reading) q).map ((Under.push (F := Δ.reading) q).preimage
      (X := N.obj k) (Y := N'.obj k) (l.arr k)) = l.arr k :=
    fun k => Functor.map_preimage _ _
  refine ⟨⟨fun k => (Under.push (F := Δ.reading) q).preimage (l.arr k), fun k n => ?_⟩,
    Link.ext (funext e)⟩
  refine (Under.push (F := Δ.reading) q).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, e, e]
  exact l.nat k n

/-! ## Functor laws -/

/-- The trivial path pulls nothing. -/
noncomputable def unitLink (N : Net a K) : Link N (N.pull (.one a)) :=
  ⟨fun k => Under.ofCell (F := Δ.reading) (λ_ (N.obj k).arrow).inv,
    fun k l => Under.ofCell_unit (F := Δ.reading) (N.map k l)⟩

/-- The arrow of `assocLink` at a corner. -/
noncomputable def assocArr (p : PathOf a b) (q : PathOf b d) (N : Net d K) (k : K) :
    ((N.pull q).pull p).obj k ⟶ (N.pull (p.comp q)).obj k :=
  Under.ofCell (F := Δ.reading) (α_ p q (N.obj k).arrow).inv

/-- Pulling back along two paths. -/
noncomputable def assocLink (p : PathOf a b) (q : PathOf b d) (N : Net d K) :
    Link ((N.pull q).pull p) (N.pull (p.comp q)) :=
  ⟨assocArr p q N, fun k l => by
    have := Under.ofCell_assoc (F := Δ.reading) (a := a) (b := b) (c := d) p q (x := N.obj k)
      (y := N.obj l) (N.map k l)
    exact this⟩

/-- Pulling back along two paths with a path between them. -/
noncomputable def cellLink {q q' : PathOf a b} (t : q ⟶ q') (N : Net b K) :
    Link (N.pull q) (N.pull q') :=
  ⟨fun k => Under.ofCell (F := Δ.reading) (Cell.right (N.obj k).arrow t),
    fun k l => Under.ofCell_right (F := Δ.reading) t (N.map k l)⟩

theorem unit_nat {N N' : Net a K} (l : Link N N') :
    l.comp (unitLink N') = (unitLink N).comp (l.pull (.one a)) :=
  Link.ext (funext fun k => Under.ofCell_unit (F := Δ.reading) (l.arr k))

theorem assoc_nat (p : PathOf a b) (q : PathOf b d) {N N' : Net d K} (l : Link N N') :
    ((l.pull q).pull p).comp (assocLink p q N') = (assocLink p q N).comp (l.pull (p.comp q)) :=
  Link.ext (funext fun k => by
    have := Under.ofCell_assoc (F := Δ.reading) (a := a) (b := b) (c := d) p q (l.arr k)
    exact this)

theorem cell_nat {q q' : PathOf a b} (t : q ⟶ q') (l : Link N N') :
    (l.pull q).comp (cellLink t N') = (cellLink t N).comp (l.pull q') :=
  Link.ext (funext fun k => Under.ofCell_right (F := Δ.reading) t (l.arr k))

theorem cellLink_id (q : PathOf a b) (N : Net b K) : cellLink (𝟙 q) N = .refl _ :=
  Link.ext (funext fun k => (congrArg (Under.ofCell (F := Δ.reading))
    (Cell.right_one q (N.obj k).arrow)).trans (Under.ofCell_id _))

theorem cellLink_comp {q q' q'' : PathOf a b} (s : q ⟶ q') (t : q' ⟶ q'') (N : Net b K) :
    (cellLink s N).comp (cellLink t N) = cellLink (s ≫ t) N :=
  Link.ext (funext fun k => ((congrArg (Under.ofCell (F := Δ.reading))
    (Cell.right_comp (N.obj k).arrow s t)).trans
    (Under.ofCell_comp (F := Δ.reading) _ _)).symm)

/-- The trivial path at the end of `p` can be left out. -/
theorem unit_assoc (p : PathOf a b) (N : Net b K) :
    ((unitLink N).pull p).comp (assocLink p (.one b) N) =
      cellLink (CategoryTheory.inv (Cell.runit p)) N := by
  refine Link.ext (funext fun k => ?_)
  refine (congrArg (· ≫ _) (Under.push_ofCell (F := Δ.reading) p _)).trans
    ((Under.ofCell_comp (F := Δ.reading) _ _).symm.trans (congrArg _ ?_))
  exact triangle_assoc_comp_left_inv (B := PointOf Δ .base) p (N.obj k).arrow

end Net

end ComputationalPaths.DependentPath
