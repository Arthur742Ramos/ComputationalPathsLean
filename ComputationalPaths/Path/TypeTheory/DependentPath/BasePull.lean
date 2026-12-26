/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.DotLinks
import ComputationalPaths.Path.TypeTheory.DependentPath.LaterMoves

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
  obj k := (Spot.push q).obj (N.obj k)
  map k l := (Spot.push q).map (N.map k l)
  map_comp k l n := by rw [← Functor.map_comp, N.map_comp]

/-- A link, pulled back along a path. -/
noncomputable def Link.pull (q : PathOf a b) {N N' : Net b K} (l : Link N N') :
    Link (N.pull q) (N'.pull q) where
  arr k := (Spot.push q).map (l.arr k)
  nat k n := by
    change (Spot.push q).map _ ≫ _ = _ ≫ (Spot.push q).map _
    rw [← Functor.map_comp, ← Functor.map_comp, l.nat]

variable {N N' N'' : Net b K}

theorem Link.pull_comp (q : PathOf a b) (l : Link N N') (l' : Link N' N'') :
    (l.comp l').pull q = (l.pull q).comp (l'.pull q) :=
  Link.ext (funext fun _ => (Spot.push q).map_comp _ _)

theorem Link.pull_refl (q : PathOf a b) (N : Net b K) :
    (Link.refl N).pull q = Link.refl (N.pull q) :=
  Link.ext (funext fun _ => (Spot.push q).map_id _)

theorem pull_injective (q : PathOf a b) {l l' : Link N N'} (h : l.pull q = l'.pull q) : l = l' := by
  have := Spot.push_faithful (S := S) q
  exact Link.ext (funext fun k => (Spot.push q).map_injective
    (congrArg (fun m : Link (N.pull q) (N'.pull q) => m.arr k) h))

theorem exists_pull (q : PathOf a b) (l : Link (N.pull q) (N'.pull q)) :
    ∃ l' : Link N N', l'.pull q = l := by
  have := Spot.push_faithful (S := S) q
  have := Spot.push_full (S := S) q
  have e : ∀ k, (Spot.push q).map ((Spot.push q).preimage
      (X := N.obj k) (Y := N'.obj k) (l.arr k)) = l.arr k :=
    fun k => Functor.map_preimage _ _
  refine ⟨⟨fun k => (Spot.push q).preimage (l.arr k), fun k n => ?_⟩,
    Link.ext (funext e)⟩
  refine (Spot.push q).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, e, e]
  exact l.nat k n

/-! ## Functor laws -/

/-- The trivial path pulls nothing. -/
noncomputable def unitLink (N : Net a K) : Link N (N.pull (.one a)) :=
  ⟨fun k => Spot.unit (N.obj k), fun k l => Spot.unit_nat (N.map k l)⟩

/-- The arrow of `assocLink` at a corner. -/
@[deprecated Spot.assoc (since := "2026-12-26")]
noncomputable def assocArr (p : PathOf a b) (q : PathOf b d) (N : Net d K) (k : K) :
    ((N.pull q).pull p).obj k ⟶ (N.pull (p.comp q)).obj k := Spot.assoc p q (N.obj k)

/-- Pulling back along two paths. -/
noncomputable def assocLink (p : PathOf a b) (q : PathOf b d) (N : Net d K) :
    Link ((N.pull q).pull p) (N.pull (p.comp q)) :=
  ⟨fun k => Spot.assoc p q (N.obj k), fun k l => Spot.assoc_nat p q (N.map k l)⟩

/-- Pulling back along two paths with a path between them. -/
noncomputable def cellLink {q q' : PathOf a b} (t : q ⟶ q') (N : Net b K) :
    Link (N.pull q) (N.pull q') :=
  ⟨fun k => Spot.cell t (N.obj k), fun k l => Spot.cell_nat t (N.map k l)⟩

theorem unit_nat {N N' : Net a K} (l : Link N N') :
    l.comp (unitLink N') = (unitLink N).comp (l.pull (.one a)) :=
  Link.ext (funext fun k => Spot.unit_nat (l.arr k))

theorem assoc_nat (p : PathOf a b) (q : PathOf b d) {N N' : Net d K} (l : Link N N') :
    ((l.pull q).pull p).comp (assocLink p q N') = (assocLink p q N).comp (l.pull (p.comp q)) :=
  Link.ext (funext fun k => Spot.assoc_nat p q (l.arr k))

theorem cell_nat {q q' : PathOf a b} (t : q ⟶ q') (l : Link N N') :
    (l.pull q).comp (cellLink t N') = (cellLink t N).comp (l.pull q') :=
  Link.ext (funext fun k => Spot.cell_nat t (l.arr k))

theorem cellLink_id (q : PathOf a b) (N : Net b K) : cellLink (𝟙 q) N = .refl _ :=
  Link.ext (funext fun k => Spot.cell_id q (N.obj k))

theorem cellLink_comp {q q' q'' : PathOf a b} (s : q ⟶ q') (t : q' ⟶ q'') (N : Net b K) :
    (cellLink s N).comp (cellLink t N) = cellLink (s ≫ t) N :=
  Link.ext (funext fun k => Spot.cell_comp s t (N.obj k))

/-- The trivial path at the end of `p` can be left out. -/
theorem unit_assoc (p : PathOf a b) (N : Net b K) :
    ((unitLink N).pull p).comp (assocLink p (.one b) N) =
      cellLink (CategoryTheory.inv (Cell.runit p)) N :=
  Link.ext (funext fun k => Spot.unit_assoc p (N.obj k))

end Net

end ComputationalPaths.DependentPath
