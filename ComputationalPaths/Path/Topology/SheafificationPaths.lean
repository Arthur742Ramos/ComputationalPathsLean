/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Data.Set.Basic

/-!
# Sheafification

Presheaves, the sheaf condition, stalks, sheafification by its universal
property, and direct images, using Path-based gluing and locality.

## Main results

- `GermEquiv.trans`: equivalence of germs is transitive, because open sets have intersections
- `functionSheaf`: the functions on the open sets are a sheaf
- `constant_not_sheaf`: the constant presheaf on a discrete space with two points is not,
  because two different values can't be glued
- `constantSheafification`: on a discrete space its sheafification is the sheaf of functions
- `directImage_sheaf`: the direct image of a sheaf is a sheaf
- `GermEquiv.value_eq`: equivalent germs of functions have the same value at the point

## References

- Kashiwara–Schapira, "Categories and Sheaves"
- Mac Lane–Moerdijk, "Sheaves in Geometry and Logic"
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace SheafificationPaths

universe u v

/-! ## Topological Spaces and Covers -/

/-- A topological space, with a type of names for its open sets.  The whole space, intersections
of two open sets and all unions are open.  Different names may have the same points. -/
structure TopologicalSpace where
  /-- The points. -/
  carrier : Type u
  /-- The open sets. -/
  Opens : Type u
  /-- Points of an open set. -/
  mem : carrier → Opens → Prop
  /-- The whole space. -/
  univ : Opens
  /-- It contains every point. -/
  mem_univ : ∀ x, mem x univ
  /-- The intersection of two open sets. -/
  inter : Opens → Opens → Opens
  /-- Its points. -/
  mem_inter : ∀ U V x, mem x (inter U V) ↔ mem x U ∧ mem x V
  /-- The union of a family of open sets. -/
  union : {I : Type u} → (I → Opens) → Opens
  /-- Its points. -/
  mem_union : ∀ {I : Type u} (U : I → Opens) x, mem x (union U) ↔ ∃ i, mem x (U i)

/-- In a space with two points the open sets can't all consist of one point. -/
theorem TopologicalSpace.not_only_points (X : TopologicalSpace.{u}) (x y : X.carrier)
    (h : x ≠ y) : ¬ ∀ U : X.Opens, ∃ z, ∀ w, X.mem w U ↔ w = z := by
  intro hU
  obtain ⟨z, hz⟩ := hU X.univ
  exact h (((hz x).1 (X.mem_univ x)).trans ((hz y).1 (X.mem_univ y)).symm)

/-- One open set lies in another. -/
def TopologicalSpace.le (X : TopologicalSpace.{u}) (U V : X.Opens) : Prop :=
  ∀ x, X.mem x U → X.mem x V

/-- An open cover, with its overlaps. -/
structure OpenCover (X : TopologicalSpace.{u}) (U : X.Opens) where
  /-- The indices. -/
  index : Type u
  /-- The open sets. -/
  cover : index → X.Opens
  /-- They lie in the covered set. -/
  cover_le : ∀ i, X.le (cover i) U
  /-- They cover it. -/
  covers : ∀ x, X.mem x U → ∃ i, X.mem x (cover i)
  /-- The overlaps. -/
  overlap : index → index → X.Opens
  /-- An overlap is an intersection. -/
  mem_overlap : ∀ i j x, X.mem x (overlap i j) ↔ X.mem x (cover i) ∧ X.mem x (cover j)

/-- An overlap lies in its first set. -/
theorem OpenCover.overlap_le_left {X : TopologicalSpace.{u}} {U : X.Opens} (c : OpenCover X U)
    (i j : c.index) : X.le (c.overlap i j) (c.cover i) :=
  fun x h => ((c.mem_overlap i j x).1 h).1

/-- An overlap lies in its second set. -/
theorem OpenCover.overlap_le_right {X : TopologicalSpace.{u}} {U : X.Opens}
    (c : OpenCover X U) (i j : c.index) : X.le (c.overlap i j) (c.cover j) :=
  fun x h => ((c.mem_overlap i j x).1 h).2

/-! ## Presheaves and Sheaves -/

/-- A presheaf. -/
structure Presheaf (X : TopologicalSpace.{u}) where
  /-- The sections over an open set. -/
  sections : X.Opens → Type v
  /-- Restriction. -/
  restrict : ∀ {U V : X.Opens}, X.le U V → sections V → sections U
  /-- Restriction to the same set does nothing. -/
  restrict_id : ∀ {U : X.Opens} (h : X.le U U) (s : sections U), Path (restrict h s) s
  /-- Restriction in two steps. -/
  restrict_comp : ∀ {U V W : X.Opens} (h : X.le U V) (h' : X.le V W) (h'' : X.le U W)
    (s : sections W), Path (restrict h (restrict h' s)) (restrict h'' s)

/-- A morphism of presheaves. -/
structure PresheafMorphism {X : TopologicalSpace.{u}} (F G : Presheaf.{u, v} X) where
  /-- The maps on sections. -/
  app : ∀ U, F.sections U → G.sections U
  /-- They commute with restriction. -/
  natural : ∀ {U V : X.Opens} (h : X.le U V) (s : F.sections V),
    Path (app U (F.restrict h s)) (G.restrict h (app V s))

/-- The sheaf condition. -/
structure SheafCondition {X : TopologicalSpace.{u}} (F : Presheaf.{u, v} X) where
  /-- Sections that agree on a cover are equal. -/
  locality : ∀ {U : X.Opens} (cover : OpenCover X U) (s t : F.sections U),
    (∀ i, Path (F.restrict (cover.cover_le i) s) (F.restrict (cover.cover_le i) t)) → Path s t
  /-- The section that is glued from sections on a cover. -/
  glue : ∀ {U : X.Opens} (cover : OpenCover X U) (s : ∀ i, F.sections (cover.cover i)),
    (∀ i j, Path (F.restrict (cover.overlap_le_left i j) (s i))
      (F.restrict (cover.overlap_le_right i j) (s j))) → F.sections U
  /-- It restricts to the given sections. -/
  glue_restrict : ∀ {U : X.Opens} (cover : OpenCover X U)
    (s : ∀ i, F.sections (cover.cover i))
    (h : ∀ i j, Path (F.restrict (cover.overlap_le_left i j) (s i))
      (F.restrict (cover.overlap_le_right i j) (s j))) (i : cover.index),
    Path (F.restrict (cover.cover_le i) (glue cover s h)) (s i)

/-- A sheaf. -/
structure Sheaf (X : TopologicalSpace.{u}) extends Presheaf.{u, v} X where
  /-- The sheaf condition. -/
  cond : SheafCondition toPresheaf

/-- The functions on the open sets. -/
noncomputable def functionPresheaf (X : TopologicalSpace.{u}) (A : Type v) :
    Presheaf.{u, max u v} X where
  sections := fun U => {x // X.mem x U} → A
  restrict := fun h s x => s ⟨x.1, h x.1 x.2⟩
  restrict_id := fun _ s => Path.refl s
  restrict_comp := fun _ _ _ _ => Path.refl _

/-- They are a sheaf. -/
noncomputable def functionSheaf (X : TopologicalSpace.{u}) (A : Type v) :
    Sheaf.{u, max u v} X where
  toPresheaf := functionPresheaf X A
  cond :=
    { locality := fun cover s t h => Path.stepChain (by
        funext ⟨x, hx⟩
        obtain ⟨i, hi⟩ := cover.covers x hx
        exact congrFun (h i).toEq ⟨x, hi⟩)
      glue := fun cover s _ x =>
        s (cover.covers x.1 x.2).choose ⟨x.1, (cover.covers x.1 x.2).choose_spec⟩
      glue_restrict := fun cover s h i => Path.stepChain (by
        funext ⟨x, hx⟩
        have hc := (cover.covers x (cover.cover_le i x hx)).choose_spec
        exact congrFun (h _ i).toEq ⟨x, (cover.mem_overlap _ i x).2 ⟨hc, hx⟩⟩) }

/-- The constant presheaf. -/
noncomputable def constantPresheaf (X : TopologicalSpace.{u}) (A : Type v) :
    Presheaf.{u, v} X where
  sections := fun _ => A
  restrict := fun _ s => s
  restrict_id := fun _ s => Path.refl s
  restrict_comp := fun _ _ _ s => Path.refl s

/-- A discrete space. -/
def discrete (X : Type u) : TopologicalSpace.{u} where
  carrier := X
  Opens := Set X
  mem := fun x U => x ∈ U
  univ := Set.univ
  mem_univ := fun _ => trivial
  inter := fun U V => ((show Set X from U) ∩ (show Set X from V) : Set X)
  mem_inter := fun _ _ _ => Iff.rfl
  union := fun U => {x | ∃ i, x ∈ (show Set X from U i)}
  mem_union := fun _ _ => Iff.rfl

/-- A set without points is covered by no sets. -/
def emptyCover {X : TopologicalSpace.{u}} (U : X.Opens) (h : ∀ x, ¬ X.mem x U) :
    OpenCover X U where
  index := PEmpty
  cover := fun i => nomatch i
  cover_le := fun i => nomatch i
  covers := fun x hx => absurd hx (h x)
  overlap := fun i => nomatch i
  mem_overlap := fun i => nomatch i

/-- The cover of a set by its points. -/
def pointCover {X : Type u} (U : Set X) : OpenCover (discrete X) U where
  index := {x // x ∈ U}
  cover := fun x => ({x.1} : Set X)
  cover_le := fun x y hy => by
    have h : y = x.1 := hy
    rw [h]
    exact x.2
  covers := fun x hx => ⟨⟨x, hx⟩, rfl⟩
  overlap := fun x y => ((({x.1} : Set X) ∩ ({y.1} : Set X)) : Set X)
  mem_overlap := fun _ _ _ => Iff.rfl

/-- A constant presheaf on a space with two points is not a sheaf: the values `true` at one
point and `false` at the other can't be glued. -/
theorem constant_not_glued (s : Bool)
    (h : ∀ i : {x : Bool // x ∈ (Set.univ : Set Bool)},
      (constantPresheaf (discrete Bool) Bool).restrict
        ((pointCover (Set.univ : Set Bool)).cover_le i) s = i.1) : False := by
  have h1 : s = true := h ⟨true, trivial⟩
  have h2 : s = false := h ⟨false, trivial⟩
  exact absurd (h1.symm.trans h2) (by decide)

/-- So it doesn't satisfy the sheaf condition.  The values agree on the overlap, because that
is empty and there a sheaf has one section only. -/
theorem constant_not_sheaf (c : SheafCondition (constantPresheaf (discrete Bool) Bool)) :
    False :=
  constant_not_glued
    (c.glue (pointCover (Set.univ : Set Bool)) (fun x => x.1) (fun x y =>
      c.locality (X := discrete Bool) (U := (∅ : Set Bool))
        (emptyCover _ (fun _ h => h)) x.1 y.1 (fun i => nomatch i)))
    (fun i => (c.glue_restrict (pointCover (Set.univ : Set Bool)) (fun x => x.1) _ i).toEq)

/-! ## Stalks -/

/-- An open set around a point. -/
structure Nbhd (X : TopologicalSpace.{u}) (x : X.carrier) where
  /-- The open set. -/
  openSet : X.Opens
  /-- It contains the point. -/
  contains : X.mem x openSet

/-- A section near a point. -/
structure StalkElem {X : TopologicalSpace.{u}} (F : Presheaf.{u, v} X) (x : X.carrier) where
  /-- Where it is defined. -/
  nbhd : Nbhd X x
  /-- The section. -/
  germ : F.sections nbhd.openSet

/-- Two sections agree near a point. -/
structure GermEquiv {X : TopologicalSpace.{u}} {F : Presheaf.{u, v} X} {x : X.carrier}
    (g₁ g₂ : StalkElem F x) where
  /-- The smaller open set. -/
  refinement : Nbhd X x
  /-- It lies in the first one. -/
  refine_left : X.le refinement.openSet g₁.nbhd.openSet
  /-- It lies in the second one. -/
  refine_right : X.le refinement.openSet g₂.nbhd.openSet
  /-- The sections agree there. -/
  agree : Path (F.restrict refine_left g₁.germ) (F.restrict refine_right g₂.germ)

/-- Equivalence of germs is transitive: the sections agree on the intersection of the two smaller
open sets. -/
noncomputable def GermEquiv.trans {X : TopologicalSpace.{u}} {F : Presheaf.{u, v} X} {x : X.carrier}
    {g₁ g₂ g₃ : StalkElem F x} (e : GermEquiv g₁ g₂) (e' : GermEquiv g₂ g₃) :
    GermEquiv g₁ g₃ :=
  have l : X.le (X.inter e.refinement.openSet e'.refinement.openSet) e.refinement.openSet :=
    fun y h => ((X.mem_inter _ _ y).1 h).1
  have r : X.le (X.inter e.refinement.openSet e'.refinement.openSet) e'.refinement.openSet :=
    fun y h => ((X.mem_inter _ _ y).1 h).2
  { refinement := ⟨X.inter e.refinement.openSet e'.refinement.openSet,
      (X.mem_inter _ _ x).2 ⟨e.refinement.contains, e'.refinement.contains⟩⟩
    refine_left := fun y h => e.refine_left y (l y h)
    refine_right := fun y h => e'.refine_right y (r y h)
    agree :=
      Path.trans (Path.symm (F.restrict_comp l e.refine_left _ g₁.germ))
        (Path.trans (Path.congrArg (F.restrict l) e.agree)
          (Path.trans (F.restrict_comp l e.refine_right (fun y h => e'.refine_left y (r y h))
            g₂.germ)
            (Path.trans (Path.symm (F.restrict_comp r e'.refine_left _ g₂.germ))
              (Path.trans (Path.congrArg (F.restrict r) e'.agree)
                (F.restrict_comp r e'.refine_right _ g₃.germ))))) }

/-- Germs of functions that are equivalent have the same value at the point. -/
theorem GermEquiv.value_eq {X : TopologicalSpace.{u}} {A : Type v} {x : X.carrier}
    {g₁ g₂ : StalkElem (functionPresheaf X A) x} (e : GermEquiv g₁ g₂) :
    (show {y // X.mem y g₁.nbhd.openSet} → A from g₁.germ) ⟨x, g₁.nbhd.contains⟩ =
      (show {y // X.mem y g₂.nbhd.openSet} → A from g₂.germ) ⟨x, g₂.nbhd.contains⟩ :=
  congrFun e.agree.toEq ⟨x, e.refinement.contains⟩

/-- On a discrete space the value at the point determines the germ. -/
noncomputable def germEquivOfValue {X : Type u} {A : Type v} {x : X}
    (g₁ g₂ : StalkElem (functionPresheaf (discrete X) A) x)
    (h : (show {y // y ∈ (show Set X from g₁.nbhd.openSet)} → A from g₁.germ)
        ⟨x, g₁.nbhd.contains⟩ =
      (show {y // y ∈ (show Set X from g₂.nbhd.openSet)} → A from g₂.germ)
        ⟨x, g₂.nbhd.contains⟩) : GermEquiv g₁ g₂ where
  refinement := ⟨({x} : Set X), rfl⟩
  refine_left := fun y hy => by
    have hx : y = x := hy
    rw [hx]
    exact g₁.nbhd.contains
  refine_right := fun y hy => by
    have hx : y = x := hy
    rw [hx]
    exact g₂.nbhd.contains
  agree := Path.stepChain (by
    funext ⟨y, hy⟩
    have hx : y = x := hy
    subst hx
    exact h)

/-! ## Sheafification -/

/-- A sheafification of a presheaf, by its universal property. -/
structure Sheafification {X : TopologicalSpace.{u}} (F : Presheaf.{u, v} X) where
  /-- The sheaf. -/
  associated : Sheaf.{u, v} X
  /-- The comparison map. -/
  comparison : PresheafMorphism F associated.toPresheaf
  /-- A morphism to a sheaf extends. -/
  extend : ∀ (G : Sheaf.{u, v} X), PresheafMorphism F G.toPresheaf →
    PresheafMorphism associated.toPresheaf G.toPresheaf
  /-- It is an extension. -/
  extend_comparison : ∀ (G : Sheaf.{u, v} X) (φ : PresheafMorphism F G.toPresheaf) (U : X.Opens)
    (s : F.sections U), Path ((extend G φ).app U (comparison.app U s)) (φ.app U s)
  /-- There is only one. -/
  extend_unique : ∀ (G : Sheaf.{u, v} X)
    (ψ ψ' : PresheafMorphism associated.toPresheaf G.toPresheaf),
    (∀ U s, ψ.app U (comparison.app U s) = ψ'.app U (comparison.app U s)) →
    ∀ U s, ψ.app U s = ψ'.app U s

/-- Two sheafifications of a presheaf have the same sections. -/
noncomputable def Sheafification.sectionsEquiv {X : TopologicalSpace.{u}}
    {F : Presheaf.{u, v} X} (S T : Sheafification F) (U : X.Opens) :
    S.associated.sections U ≃ T.associated.sections U where
  toFun := (S.extend T.associated T.comparison).app U
  invFun := (T.extend S.associated S.comparison).app U
  left_inv := fun s => S.extend_unique S.associated
    ⟨fun V s => (T.extend S.associated S.comparison).app V
        ((S.extend T.associated T.comparison).app V s), fun h s => Path.stepChain (by
      rw [((S.extend T.associated T.comparison).natural h s).toEq,
        ((T.extend S.associated S.comparison).natural h _).toEq])⟩
    ⟨fun _ s => s, fun _ _ => Path.refl _⟩ (fun V s => by
      show (T.extend S.associated S.comparison).app V
        ((S.extend T.associated T.comparison).app V (S.comparison.app V s)) = _
      rw [(S.extend_comparison T.associated T.comparison V s).toEq,
        (T.extend_comparison S.associated S.comparison V s).toEq]) U s
  right_inv := fun s => T.extend_unique T.associated
    ⟨fun V s => (S.extend T.associated T.comparison).app V
        ((T.extend S.associated S.comparison).app V s), fun h s => Path.stepChain (by
      rw [((T.extend S.associated S.comparison).natural h s).toEq,
        ((S.extend T.associated T.comparison).natural h _).toEq])⟩
    ⟨fun _ s => s, fun _ _ => Path.refl _⟩ (fun V s => by
      show (S.extend T.associated T.comparison).app V
        ((T.extend S.associated S.comparison).app V (T.comparison.app V s)) = _
      rw [(T.extend_comparison S.associated S.comparison V s).toEq,
        (S.extend_comparison T.associated T.comparison V s).toEq]) U s

/-- Over one point a function agrees with a constant one. -/
theorem restrict_to_point {X : Type u} {A : Type u} {U : Set X} (s : {x // x ∈ U} → A)
    (x : {x // x ∈ U}) :
    (functionPresheaf (discrete X) A).restrict ((pointCover U).cover_le x) s =
      (functionPresheaf (discrete X) A).restrict ((pointCover U).cover_le x) (fun _ => s x) := by
  funext ⟨y, hy⟩
  have hx : y = x.1 := hy
  subst hx
  rfl

/-- The values of a function at its points can be glued: the overlap of two different points
is empty. -/
noncomputable def points_agree {X A : Type u} {G : Sheaf.{u, u} (discrete X)}
    (φ : PresheafMorphism (constantPresheaf (discrete X) A) G.toPresheaf) {U : Set X}
    (s : {x // x ∈ U} → A) (x y : {x // x ∈ U}) :
    Path (G.restrict ((pointCover U).overlap_le_left x y) (φ.app ((pointCover U).cover x) (s x)))
      (G.restrict ((pointCover U).overlap_le_right x y)
        (φ.app ((pointCover U).cover y) (s y))) := by
  refine Path.stepChain ?_
  by_cases h : x = y
  · subst h
    rfl
  · have hempty : ∀ z : X, ¬ (discrete X).mem z ((pointCover U).overlap x y) := by
      intro z hz
      have hz' := ((pointCover U).mem_overlap x y z).1 hz
      exact h (Subtype.ext
        ((show z = x.1 from hz'.1).symm.trans (show z = y.1 from hz'.2)))
    exact (G.cond.locality
      (emptyCover (X := discrete X) ((pointCover U).overlap x y) hempty) _ _
      (fun i => nomatch i)).toEq

/-- On a discrete space the sheafification of a constant presheaf is the sheaf of
functions. -/
noncomputable def constantSheafification (X A : Type u) :
    Sheafification (constantPresheaf (discrete X) A) where
  associated := functionSheaf (discrete X) A
  comparison := ⟨fun _ a _ => a, fun _ _ => Path.refl _⟩
  extend := fun G φ =>
    { app := fun U s => G.cond.glue (pointCover U) (fun x => φ.app _ (s x)) (points_agree φ s)
      natural := fun {U V} h s => by
        refine G.cond.locality (pointCover U) _ _ (fun x => Path.stepChain ?_)
        refine (G.cond.glue_restrict (pointCover U) (fun x => φ.app _ (s ⟨x.1, h x.1 x.2⟩))
          (points_agree φ (fun x => s ⟨x.1, h x.1 x.2⟩)) x).toEq.trans ?_
        rw [(G.restrict_comp _ _ (fun z hz => h z ((pointCover U).cover_le x z hz)) _).toEq]
        exact (G.cond.glue_restrict (pointCover V) (fun x => φ.app _ (s x)) (points_agree φ s)
          ⟨x.1, h x.1 x.2⟩).toEq.symm }
  extend_comparison := fun G φ U s => G.cond.locality (pointCover U) _ _ (fun x =>
    Path.stepChain ((G.cond.glue_restrict (pointCover U) (fun _ => φ.app _ s)
      (points_agree φ (fun _ => s)) x).toEq.trans
        (φ.natural ((pointCover U).cover_le x) s).toEq))
  extend_unique := fun G ψ ψ' h U s => (G.cond.locality (pointCover U) _ _ (fun x =>
    Path.stepChain (by
      have e : ∀ χ : PresheafMorphism (functionSheaf (discrete X) A).toPresheaf G.toPresheaf,
          G.restrict ((pointCover U).cover_le x) (χ.app U s) =
            G.restrict ((pointCover U).cover_le x) (χ.app U (fun _ => s x)) := by
        intro χ
        rw [← (χ.natural _ s).toEq, ← (χ.natural _ (fun _ => s x)).toEq]
        exact _root_.congrArg _ (restrict_to_point s x)
      rw [e ψ, e ψ']
      exact _root_.congrArg _ (h U (s x))))).toEq

/-! ## Direct images -/

/-- A continuous map, with the preimages of the open sets. -/
structure ContinuousMap (X Y : TopologicalSpace.{u}) where
  /-- The map. -/
  toFun : X.carrier → Y.carrier
  /-- The preimage of an open set. -/
  preimage : Y.Opens → X.Opens
  /-- Its points. -/
  mem_preimage : ∀ x U, X.mem x (preimage U) ↔ Y.mem (toFun x) U

/-- The preimage of a smaller set is smaller. -/
theorem ContinuousMap.preimage_le {X Y : TopologicalSpace.{u}} (f : ContinuousMap X Y)
    {U V : Y.Opens} (h : Y.le U V) : X.le (f.preimage U) (f.preimage V) :=
  fun x hx => (f.mem_preimage x V).2 (h _ ((f.mem_preimage x U).1 hx))

/-- The direct image of a presheaf. -/
noncomputable def directImage {X Y : TopologicalSpace.{u}} (f : ContinuousMap X Y)
    (F : Presheaf.{u, v} X) : Presheaf.{u, v} Y where
  sections := fun U => F.sections (f.preimage U)
  restrict := fun h s => F.restrict (f.preimage_le h) s
  restrict_id := fun h s => F.restrict_id (f.preimage_le h) s
  restrict_comp := fun h h' h'' s =>
    F.restrict_comp (f.preimage_le h) (f.preimage_le h') (f.preimage_le h'') s

/-- The preimage of a cover. -/
def OpenCover.preimage {X Y : TopologicalSpace.{u}} (f : ContinuousMap X Y) {U : Y.Opens}
    (c : OpenCover Y U) : OpenCover X (f.preimage U) where
  index := c.index
  cover := fun i => f.preimage (c.cover i)
  cover_le := fun i => f.preimage_le (c.cover_le i)
  covers := fun x hx => by
    obtain ⟨i, hi⟩ := c.covers _ ((f.mem_preimage x U).1 hx)
    exact ⟨i, (f.mem_preimage x _).2 hi⟩
  overlap := fun i j => f.preimage (c.overlap i j)
  mem_overlap := fun i j x => by
    rw [f.mem_preimage, f.mem_preimage, f.mem_preimage]
    exact c.mem_overlap i j _

/-- The direct image of a sheaf is a sheaf. -/
noncomputable def directImage_sheaf {X Y : TopologicalSpace.{u}} (f : ContinuousMap X Y)
    (F : Sheaf.{u, v} X) : Sheaf.{u, v} Y where
  toPresheaf := directImage f F.toPresheaf
  cond :=
    { locality := fun c s t h => F.cond.locality (c.preimage f) s t h
      glue := fun c s h => F.cond.glue (c.preimage f) s h
      glue_restrict := fun c s h i => F.cond.glue_restrict (c.preimage f) s h i }

end SheafificationPaths
end Topology
end Path
end ComputationalPaths
