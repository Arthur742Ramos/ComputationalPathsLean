import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Abel

/-!
# Triangulated structure paths

This module packages triangulated-category style coherence data with
domain-specific rewrite steps and derived `RwEq` witnesses.

The morphisms of `TriangulatedPaths` are paths, so they are equalities, and a
distinguished triangle with two such morphisms forces the shift to fix its objects
(`shift_fixed`). The shift of the integers by one therefore has no triangle with
morphisms (`no_triangle_of_moving_shift`).

What is left of a triangle after passing to classes in an abelian group is the relation
`[Y] = [X] + [Z]`, with the shift as negation. Section `Classes` proves the rotation and
the octahedral axiom for it, and that the rotation needs the sign (`rotation_needs_sign`).
-/

namespace ComputationalPaths
namespace DerivedCategories

open Path

universe u

/-- Domain-specific rewrite steps for triangulated coherence paths. -/
inductive TriangulatedStep {Obj : Type u} :
    {a b : Obj} → Path a b → Path a b → Type u where
  | shift_right_unit {a b : Obj} (p : Path a b) :
      TriangulatedStep (Path.trans p (Path.refl b)) p
  | connect_left_unit {a b : Obj} (p : Path a b) :
      TriangulatedStep (Path.trans (Path.refl a) p) p
  | cone_cancel {a b : Obj} (p : Path a b) :
      TriangulatedStep (Path.trans (Path.symm p) p) (Path.refl b)
  | cone_cancel_right {a b : Obj} (p : Path a b) :
      TriangulatedStep (Path.trans p (Path.symm p)) (Path.refl a)
  | triangle_assoc {a b c d : Obj}
      (p : Path a b) (q : Path b c) (r : Path c d) :
      TriangulatedStep
        (Path.trans (Path.trans p q) r)
        (Path.trans p (Path.trans q r))
  | rotation_symm_trans {a b c : Obj}
      (p : Path a b) (q : Path b c) :
      TriangulatedStep
        (Path.symm (Path.trans p q))
        (Path.trans (Path.symm q) (Path.symm p))

/-- Interpret a triangulated step as a primitive `Path.Step`. -/
noncomputable def TriangulatedStep.toStep {Obj : Type u} {a b : Obj} {p q : Path a b}
    (s : TriangulatedStep p q) : Path.Step p q :=
  match s with
  | .shift_right_unit p => Path.Step.trans_refl_right p
  | .connect_left_unit p => Path.Step.trans_refl_left p
  | .cone_cancel p => Path.Step.symm_trans p
  | .cone_cancel_right p => Path.Step.trans_symm p
  | .triangle_assoc p q r => Path.Step.trans_assoc p q r
  | .rotation_symm_trans p q => Path.Step.symm_trans_congr p q

/-- Lift a triangulated step to rewrite equivalence. -/
noncomputable def rweq_of_triangulated_step {Obj : Type u} {a b : Obj}
    {p q : Path a b} (s : TriangulatedStep p q) : RwEq p q :=
  rweq_of_step (TriangulatedStep.toStep s)

/-- Triangulated-category style data tracked with computational paths. -/
structure TriangulatedPaths (Obj : Type u) where
  shiftObj : Obj → Obj
  shiftPath : ∀ {X Y : Obj}, Path X Y → Path (shiftObj X) (shiftObj Y)
  distinguished : Obj → Obj → Obj → Prop
  connect :
    ∀ {X Y Z : Obj},
      distinguished X Y Z → Path X Y → Path Y Z → Path Z (shiftObj X)
  shiftStep :
    ∀ {X Y : Obj} (p : Path X Y),
      TriangulatedStep
        (Path.trans (shiftPath p) (Path.refl (shiftObj Y)))
        (shiftPath p)
  connectStep :
    ∀ {X Y Z : Obj} (h : distinguished X Y Z) (f : Path X Y) (g : Path Y Z),
      TriangulatedStep
        (Path.trans (Path.refl Z) (connect h f g))
        (connect h f g)
  rotationPath :
    ∀ {X Y Z : Obj} (_h : distinguished X Y Z) (_f : Path X Y) (_g : Path Y Z),
      Path (shiftObj X) (shiftObj X)
  rotationStep :
    ∀ {X Y Z : Obj} (h : distinguished X Y Z) (f : Path X Y) (g : Path Y Z),
      TriangulatedStep
        (Path.trans (rotationPath h f g) (Path.refl (shiftObj X)))
        (rotationPath h f g)
  coneStep :
    ∀ {X Y : Obj} (p : Path X Y),
      TriangulatedStep
        (Path.trans (Path.symm p) p)
        (Path.refl Y)

namespace TriangulatedPaths

variable {Obj : Type u} (T : TriangulatedPaths Obj)

/-- Primitive step witness for shift coherence. -/
noncomputable def shift_step {X Y : Obj} (p : Path X Y) :
    Path.Step
      (Path.trans (T.shiftPath p) (Path.refl (T.shiftObj Y)))
      (T.shiftPath p) :=
  TriangulatedStep.toStep (T.shiftStep p)

/-- Primitive step witness for connecting morphism coherence. -/
noncomputable def connect_step {X Y Z : Obj}
    (h : T.distinguished X Y Z) (f : Path X Y) (g : Path Y Z) :
    Path.Step
      (Path.trans (Path.refl Z) (T.connect h f g))
      (T.connect h f g) :=
  TriangulatedStep.toStep (T.connectStep h f g)

/-- Primitive step witness for triangle rotation coherence. -/
noncomputable def rotation_step {X Y Z : Obj}
    (h : T.distinguished X Y Z) (f : Path X Y) (g : Path Y Z) :
    Path.Step
      (Path.trans (T.rotationPath h f g) (Path.refl (T.shiftObj X)))
      (T.rotationPath h f g) :=
  TriangulatedStep.toStep (T.rotationStep h f g)

/-- Primitive step witness for cone cancellation coherence. -/
noncomputable def cone_step {X Y : Obj} (p : Path X Y) :
    Path.Step
      (Path.trans (Path.symm p) p)
      (Path.refl Y) :=
  TriangulatedStep.toStep (T.coneStep p)

/-- Primitive step witness for right-cancellation in cone-style composites. -/
noncomputable def cone_right_step (_T : TriangulatedPaths Obj) {X Y : Obj} (p : Path X Y) :
    Path.Step
      (Path.trans p (Path.symm p))
      (Path.refl X) :=
  TriangulatedStep.toStep (TriangulatedStep.cone_cancel_right p)

/-- Primitive step witness for associativity in triangulated composites. -/
noncomputable def assoc_step (_T : TriangulatedPaths Obj) {W X Y Z : Obj}
    (p : Path W X) (q : Path X Y) (r : Path Y Z) :
    Path.Step
      (Path.trans (Path.trans p q) r)
      (Path.trans p (Path.trans q r)) :=
  TriangulatedStep.toStep (TriangulatedStep.triangle_assoc p q r)

/-- Primitive step witness for symmetry over composition. -/
noncomputable def symm_trans_step (_T : TriangulatedPaths Obj) {X Y Z : Obj}
    (p : Path X Y) (q : Path Y Z) :
    Path.Step
      (Path.symm (Path.trans p q))
      (Path.trans (Path.symm q) (Path.symm p)) :=
  TriangulatedStep.toStep (TriangulatedStep.rotation_symm_trans p q)

noncomputable def shift_rweq {X Y : Obj} (p : Path X Y) :
    RwEq
      (Path.trans (T.shiftPath p) (Path.refl (T.shiftObj Y)))
      (T.shiftPath p) :=
  rweq_of_step (T.shift_step p)

noncomputable def connect_rweq {X Y Z : Obj}
    (h : T.distinguished X Y Z) (f : Path X Y) (g : Path Y Z) :
    RwEq
      (Path.trans (Path.refl Z) (T.connect h f g))
      (T.connect h f g) :=
  rweq_of_step (T.connect_step h f g)

noncomputable def rotation_rweq {X Y Z : Obj}
    (h : T.distinguished X Y Z) (f : Path X Y) (g : Path Y Z) :
    RwEq
      (Path.trans (T.rotationPath h f g) (Path.refl (T.shiftObj X)))
      (T.rotationPath h f g) :=
  rweq_of_step (T.rotation_step h f g)

noncomputable def cone_rweq (T : TriangulatedPaths Obj) {X Y : Obj} (p : Path X Y) :
    RwEq
      (Path.trans (Path.symm p) p)
      (Path.refl Y) :=
  rweq_of_step (T.cone_step p)

noncomputable def cone_right_rweq (T : TriangulatedPaths Obj) {X Y : Obj} (p : Path X Y) :
    RwEq
      (Path.trans p (Path.symm p))
      (Path.refl X) :=
  rweq_of_step (T.cone_right_step p)

noncomputable def assoc_rweq (T : TriangulatedPaths Obj) {W X Y Z : Obj}
    (p : Path W X) (q : Path X Y) (r : Path Y Z) :
    RwEq
      (Path.trans (Path.trans p q) r)
      (Path.trans p (Path.trans q r)) :=
  rweq_of_step (T.assoc_step p q r)

noncomputable def symm_trans_rweq (T : TriangulatedPaths Obj) {X Y Z : Obj}
    (p : Path X Y) (q : Path Y Z) :
    RwEq
      (Path.symm (Path.trans p q))
      (Path.trans (Path.symm q) (Path.symm p)) :=
  rweq_of_step (T.symm_trans_step p q)

/-- Coherence: connect-unit normalizations are stable under right whiskering by `refl`. -/
noncomputable def connect_unit_assoc_rweq {X Y Z : Obj}
    (h : T.distinguished X Y Z) (f : Path X Y) (g : Path Y Z) :
    RwEq
      (Path.trans
        (Path.trans (Path.refl Z) (T.connect h f g))
        (Path.refl (T.shiftObj X)))
      (T.connect h f g) := by
  have h₁ :
      RwEq
        (Path.trans
          (Path.trans (Path.refl Z) (T.connect h f g))
          (Path.refl (T.shiftObj X)))
        (Path.trans
          (Path.refl Z)
          (Path.trans (T.connect h f g) (Path.refl (T.shiftObj X)))) :=
    T.assoc_rweq (Path.refl Z) (T.connect h f g) (Path.refl (T.shiftObj X))
  have h₂ :
      RwEq
        (Path.trans
          (Path.refl Z)
          (Path.trans (T.connect h f g) (Path.refl (T.shiftObj X))))
        (Path.trans (Path.refl Z) (T.connect h f g)) :=
    rweq_trans_congr_right (Path.refl Z)
    (rweq_cmpA_refl_right (T.connect h f g))
  have h₃ :
      RwEq (Path.trans (Path.refl Z) (T.connect h f g)) (T.connect h f g) :=
    T.connect_rweq h f g
  exact rweq_trans h₁ (rweq_trans h₂ h₃)

/-- Coherence: cone cancellation remains stable after appending a right unit. -/
noncomputable def cone_unit_assoc_rweq (T : TriangulatedPaths Obj) {X Y : Obj} (p : Path X Y) :
    RwEq
      (Path.trans (Path.trans (Path.symm p) p) (Path.refl Y))
      (Path.refl Y) := by
  have h₁ :
      RwEq
        (Path.trans (Path.trans (Path.symm p) p) (Path.refl Y))
        (Path.trans (Path.symm p) (Path.trans p (Path.refl Y))) :=
    T.assoc_rweq (Path.symm p) p (Path.refl Y)
  have h₂ :
      RwEq
        (Path.trans (Path.symm p) (Path.trans p (Path.refl Y)))
        (Path.trans (Path.symm p) p) :=
    rweq_trans_congr_right (Path.symm p) (rweq_cmpA_refl_right p)
  have h₃ : RwEq (Path.trans (Path.symm p) p) (Path.refl Y) :=
    T.cone_rweq p
  exact rweq_trans h₁ (rweq_trans h₂ h₃)

/-- A distinguished triangle with two morphisms forces the shift to fix its first object. -/
noncomputable def shift_fixed {X Y Z : Obj} (h : T.distinguished X Y Z) (f : Path X Y)
    (g : Path Y Z) : Path (T.shiftObj X) X :=
  Path.symm (Path.trans (Path.trans f g) (T.connect h f g))

/-- If the shift moves every object, no distinguished triangle has two morphisms. -/
theorem no_triangle_of_moving_shift (hT : ∀ X, T.shiftObj X ≠ X) {X Y Z : Obj}
    (h : T.distinguished X Y Z) (f : Path X Y) (g : Path Y Z) : False :=
  hT X (T.shift_fixed h f g).toEq

end TriangulatedPaths

/-- Trivial triangulated-path package with canonical unit/cancellation steps. -/
noncomputable def trivialTriangulatedPaths (Obj : Type u) : TriangulatedPaths Obj where
  shiftObj := id
  shiftPath := fun {_ _} p => p
  distinguished := fun _ _ _ => True
  connect := fun _ f g => Path.symm (Path.trans f g)
  shiftStep := fun p => TriangulatedStep.shift_right_unit p
  connectStep := fun _ f g => TriangulatedStep.connect_left_unit (Path.symm (Path.trans f g))
  rotationPath := fun _ _ _ => Path.refl _
  rotationStep := fun _ _ _ => TriangulatedStep.shift_right_unit (Path.refl _)
  coneStep := fun p => TriangulatedStep.cone_cancel p

/-- The integers with the shift by one. No triple is distinguished. -/
noncomputable def movingShift : TriangulatedPaths Int where
  shiftObj := fun n => n + 1
  shiftPath := fun p => Path.congrArg (fun n => n + 1) p
  distinguished := fun _ _ _ => False
  connect := fun h _ _ => h.elim
  shiftStep := fun _ => TriangulatedStep.shift_right_unit _
  connectStep := fun h _ _ => h.elim
  rotationPath := fun _ _ _ => Path.refl _
  rotationStep := fun _ _ _ => TriangulatedStep.shift_right_unit _
  coneStep := fun p => TriangulatedStep.cone_cancel p

/-- With this shift distinguished triangles with two morphisms can't exist, whatever triples are
called distinguished. -/
theorem movingShift_no_triangle (T : TriangulatedPaths Int)
    (hT : T.shiftObj = movingShift.shiftObj) {X Y Z : Int} (h : T.distinguished X Y Z)
    (f : Path X Y) (g : Path Y Z) : False :=
  T.no_triangle_of_moving_shift (fun n h' => by
    rw [hT] at h'
    have h2 : n + 1 = n := h'
    omega) h f g

/-! ## Classes -/

section Classes

variable {K : Type u} [AddCommGroup K]

/-- The classes of the objects of a triangle: the middle one is the sum of the others. -/
structure ClassTriangle (x y z : K) where
  /-- The relation. -/
  relation : Path y (x + z)

/-- Rotation: the triangle `Y → Z → X[1]`, where the shift is the negation. -/
noncomputable def ClassTriangle.rotate {x y z : K} (t : ClassTriangle x y z) :
    ClassTriangle y z (-x) :=
  ⟨Path.stepChain (by rw [t.relation.toEq]; abel)⟩

/-- The octahedral axiom: the cones of two morphisms and of their composite are a triangle. -/
noncomputable def ClassTriangle.octahedral {x y z a b c : K} (f : ClassTriangle x y a)
    (g : ClassTriangle y z b) (gf : ClassTriangle x z c) : ClassTriangle a c b :=
  ⟨Path.stepChain (by
    have h1 := f.relation.toEq
    have h2 := g.relation.toEq
    have h3 := gf.relation.toEq
    rw [h2, h1, add_assoc] at h3
    exact (add_left_cancel h3).symm)⟩

/-- The cone is determined by the other two objects. -/
noncomputable def ClassTriangle.cone {x y z z' : K} (t : ClassTriangle x y z)
    (t' : ClassTriangle x y z') : Path z z' :=
  Path.stepChain (add_left_cancel (t.relation.toEq.symm.trans t'.relation.toEq))

/-- Without the sign the rotated triple isn't a triangle: from `1 = 1 + 0` one would get
`0 = 1 + 1`. -/
theorem rotation_needs_sign :
    Nonempty (ClassTriangle (1 : Int) 1 0) ∧ IsEmpty (ClassTriangle (1 : Int) 0 1) :=
  ⟨⟨⟨Path.stepChain (by decide)⟩⟩, ⟨fun t => absurd t.relation.toEq (by decide)⟩⟩

end Classes

end DerivedCategories
end ComputationalPaths
