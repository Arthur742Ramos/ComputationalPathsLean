/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.ReadingComposite

/-!
# The link of a base path

The value of a vertex `v` is constant: at every corner it is `v` with the trivial path
(`vertexNet`).  A base path `p` from `v` to `w` gives a link from this value to that of `w`, pulled
back along the term of `p` (`baseLink`).  This link will be the reading of the value of `p`.

* `baseLink_refl`, `baseLink_trans`: the links of `refl` and of a composite.
* `baseLink_res`: they commute with restriction.
* `baseLink_eq_iff`: if a path between paths connects the links of `p` and `q`, then it is the path
  of a derivation.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex CategoryTheory Bicategory
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}
  {v w z : X.graph.Vertex}

/-- The data of a vertex. -/
noncomputable def vertexNet (c : Stage S) (v : X.graph.Vertex) :
    Net (c.world.reading.obj v) c.corners :=
  ⟨fun _ => Spot.vertex c.world v, fun _ _ => 𝟙 _, fun _ _ _ => Category.id_comp _⟩

theorem vertexNet_res (ρ : Map c' c) : (vertexNet c v).res ρ = vertexNet c' v := by
  refine Net.dots_injective (Corners.ext' rfl (fun _ => heq_of_eq (Spot.vertex_res ρ.map))
    fun k l => ?_)
  refine (heq_of_eq ((Spot.res (θ := ρ.map) (a' := c'.world.reading.obj v) rfl).map_id
    (Spot.vertex c.world v))).trans ?_
  rw [Spot.vertex_res]; rfl

theorem vertexVal_res (ρ : Map c (Stage.one S)) :
    (vertexVal S v).res ρ = (vertexNet c v).value :=
  congrArg Net.value (vertexNet_res (c := Stage.one S) (v := v) ρ)

/-- The link of a base path. -/
noncomputable def baseLink (c : Stage S) (p : BasePath X.graph v w) :
    Net.Link (vertexNet c v) ((vertexNet c w).pull (c.world.reading.path p)) :=
  ⟨fun _ => Spot.ofBase c.world p, fun _ _ => (Category.id_comp _).trans
    ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) ((Spot.push _).map_id _).symm))⟩

theorem baseLink_refl : baseLink c (.refl v) = (vertexNet c v).unitLink :=
  Net.Link.ext (funext fun _ => Spot.ofBase_refl)

theorem baseLink_trans (p : BasePath X.graph v w) (q : BasePath X.graph w z) :
    baseLink c (p.trans q) = (baseLink c p).comp
      (((baseLink c q).pull (c.world.reading.path p)).comp
        ((vertexNet c z).assocLink (c.world.reading.path p) (c.world.reading.path q))) :=
  Net.Link.ext (funext fun _ => Spot.ofBase_trans p q)

/-- **A path between paths connects the links of two base paths exactly if it is that of a
derivation.** -/
theorem baseLink_eq_iff {p q : BasePath X.graph v w}
    (t : c.world.reading.path p ⟶ c.world.reading.path q) :
    (baseLink c p).comp ((vertexNet c w).cellLink t) = baseLink c q ↔
      ∃ d : Deriv X p q, c.world.reading.der d = t := by
  refine Iff.trans ?_ (Spot.ofBase_eq_iff t)
  refine ⟨fun h => congrFun (congrArg Net.Link.arr h) c.ne.some, fun h => ?_⟩
  exact Net.Link.ext (funext fun _ => h)

theorem baseLink_res (ρ : Map c' c) (p : BasePath X.graph v w) :
    (baseLink c p).value.res ρ.sq = (baseLink c' p).value := by
  rw [Net.Link.value_res]
  refine congrArg Value.dots (Net.Link.dots_congr ?_ ?_ fun k => Spot.ofBase_res ρ.map p)
  · exact congrArg Net.dots (vertexNet_res ρ)
  · refine (Net.pull_res ρ _ _).trans (Net.pull_dots_congr rfl ?_ (congrArg Net.dots
      (vertexNet_res ρ)))
    exact congrArg Subtype.val (World.reading_path_res ρ.map p).symm

end ComputationalPaths.DependentPath
