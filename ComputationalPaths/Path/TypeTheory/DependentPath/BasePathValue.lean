/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.TwoComplex.BaseArrow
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
  ⟨fun _ => Under.self c.world.reading v, fun _ _ => 𝟙 _, fun _ _ _ => Category.id_comp _⟩

theorem vertexNet_res (ρ : Map c' c) : (vertexNet c v).res ρ = vertexNet c' v := by
  have h : ((vertexNet c v).res ρ).map = (vertexNet c' v).map :=
    funext fun _ => funext fun _ => (World.Data.res ρ.map).map_id _
  exact Net.dots_injective (Dots.ext' rfl (fun _ => rfl) (fun _ => rfl) fun k l =>
    heq_of_eq (congrFun (congrFun h k) l))

theorem vertexVal_res (ρ : Map c (Stage.one S)) :
    (vertexVal S v).res ρ = (vertexNet c v).value :=
  congrArg Net.value (vertexNet_res (c := Stage.one S) (v := v) ρ)

/-- The link of a base path. -/
noncomputable def baseLink (c : Stage S) (p : BasePath X.graph v w) :
    Net.Link (vertexNet c v) ((vertexNet c w).pull (c.world.reading.path p)) :=
  ⟨fun _ => Under.ofBase c.world.reading p, fun _ _ => (Category.id_comp _).trans
    ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) ((Under.push _).map_id _).symm))⟩

theorem baseLink_refl : baseLink c (.refl v) = (vertexNet c v).unitLink :=
  Net.Link.ext (funext fun _ => Under.ofBase_refl)

theorem baseLink_trans (p : BasePath X.graph v w) (q : BasePath X.graph w z) :
    baseLink c (p.trans q) = (baseLink c p).comp
      (((baseLink c q).pull (c.world.reading.path p)).comp
        ((vertexNet c z).assocLink (c.world.reading.path p) (c.world.reading.path q))) :=
  Net.Link.ext (funext fun _ => Under.ofBase_trans p q)

/-- **A path between paths connects the links of two base paths exactly if it is that of a
derivation.** -/
theorem baseLink_eq_iff {p q : BasePath X.graph v w}
    (t : c.world.reading.path p ⟶ c.world.reading.path q) :
    (baseLink c p).comp ((vertexNet c w).cellLink t) = baseLink c q ↔
      ∃ d : Deriv X p q, c.world.reading.der d = t := by
  refine Iff.trans ?_ (Under.ofBase_eq_iff t)
  refine ⟨fun h => congrFun (congrArg Net.Link.arr h) c.ne.some, fun h => ?_⟩
  exact Net.Link.ext (funext fun _ => h)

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

theorem baseLink_res (ρ : Map c' c) (p : BasePath X.graph v w) :
    (baseLink c p).value.res ρ.sq = (baseLink c' p).value := by
  rw [Net.Link.value_res]
  refine congrArg Value.dots (Net.Link.dots_congr ?_ ?_ fun k => res_ofBase ρ.map p)
  · exact congrArg Net.dots (vertexNet_res ρ)
  · refine (Net.pull_res ρ _ _).trans (Net.pull_dots_congr rfl ?_ (congrArg Net.dots
      (vertexNet_res ρ)))
    exact congrArg Subtype.val (World.reading_path_res ρ.map p).symm

end ComputationalPaths.DependentPath
