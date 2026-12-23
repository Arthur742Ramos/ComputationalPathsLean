/-
# Step-based Kan extension path infrastructure

This module packages left and right pointwise Kan extension actions as
path-preserving constructions. The `Step` constructors of the rewrite system
relate the paths that occur in them. The actions also satisfy the unit and
composition laws as functions, but inverse paths don't act by inverse functions
(`leftMap_symm_leftMap_iff`, `rightMap_symm_rightMap_iff`).
-/

import ComputationalPaths.Path.KanExtension
import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths
namespace Kan

open Path

universe u v

section Left

variable {A B : Type u}
variable (J : PathCategoryFunctor A B)
variable (X : PathFunctor.{u, v} (A := A))

abbrev LeftKanObj (b : B) : Type (max u v) :=
  pointwiseLeftKanObj J X b

noncomputable abbrev leftMap {b b' : B} (q : Path b b') :
    LeftKanObj (J := J) (X := X) b → LeftKanObj (J := J) (X := X) b' :=
  pointwiseLeftKanMap (F := J) (G := X) (b := b) (b' := b') q

def leftMap_id_step {b : B}
    (a : A) (p : Path (J.obj a) b) (x : X.obj a) :
    Path.Step ((leftMap (J := J) (X := X) (q := Path.refl b) ⟨a, ⟨p, x⟩⟩).2.1) p := by
  simpa [leftMap, pointwiseLeftKanMap] using (Path.Step.trans_refl_right p)

def leftMap_comp_step {b c d : B}
    (q : Path b c) (r : Path c d)
    (a : A) (p : Path (J.obj a) b) (x : X.obj a) :
    Path.Step
      ((leftMap (J := J) (X := X) (q := r)
        (leftMap (J := J) (X := X) (q := q) ⟨a, ⟨p, x⟩⟩)).2.1)
      ((leftMap (J := J) (X := X) (q := Path.trans q r) ⟨a, ⟨p, x⟩⟩).2.1) := by
  simpa [leftMap, pointwiseLeftKanMap] using (Path.Step.trans_assoc p q r)

noncomputable def leftMap_id_rweq {b : B}
    (a : A) (p : Path (J.obj a) b) (x : X.obj a) :
    RwEq ((leftMap (J := J) (X := X) (q := Path.refl b) ⟨a, ⟨p, x⟩⟩).2.1) p :=
  rweq_of_step (leftMap_id_step (J := J) (X := X) (b := b) a p x)

noncomputable def leftMap_comp_rweq {b c d : B}
    (q : Path b c) (r : Path c d)
    (a : A) (p : Path (J.obj a) b) (x : X.obj a) :
    RwEq
      ((leftMap (J := J) (X := X) (q := r)
        (leftMap (J := J) (X := X) (q := q) ⟨a, ⟨p, x⟩⟩)).2.1)
      ((leftMap (J := J) (X := X) (q := Path.trans q r) ⟨a, ⟨p, x⟩⟩).2.1) :=
  rweq_of_step (leftMap_comp_step (J := J) (X := X) q r a p x)

/-- Left Kan extension action equipped with explicit `Step` witnesses. -/
structure LeftKanPathPreserving where
  map_id_step :
    ∀ {b : B} (a : A) (p : Path (J.obj a) b) (x : X.obj a),
      Path.Step ((leftMap (J := J) (X := X) (q := Path.refl b) ⟨a, ⟨p, x⟩⟩).2.1) p
  map_comp_step :
    ∀ {b c d : B} (q : Path b c) (r : Path c d)
      (a : A) (p : Path (J.obj a) b) (x : X.obj a),
      Path.Step
        ((leftMap (J := J) (X := X) (q := r)
          (leftMap (J := J) (X := X) (q := q) ⟨a, ⟨p, x⟩⟩)).2.1)
        ((leftMap (J := J) (X := X) (q := Path.trans q r) ⟨a, ⟨p, x⟩⟩).2.1)
  map_id_rweq :
    ∀ {b : B} (a : A) (p : Path (J.obj a) b) (x : X.obj a),
      RwEq ((leftMap (J := J) (X := X) (q := Path.refl b) ⟨a, ⟨p, x⟩⟩).2.1) p
  map_comp_rweq :
    ∀ {b c d : B} (q : Path b c) (r : Path c d)
      (a : A) (p : Path (J.obj a) b) (x : X.obj a),
      RwEq
        ((leftMap (J := J) (X := X) (q := r)
          (leftMap (J := J) (X := X) (q := q) ⟨a, ⟨p, x⟩⟩)).2.1)
        ((leftMap (J := J) (X := X) (q := Path.trans q r) ⟨a, ⟨p, x⟩⟩).2.1)

noncomputable def leftKanPathPreserving : LeftKanPathPreserving (J := J) (X := X) where
  map_id_step := by
    intro b a p x
    exact leftMap_id_step (J := J) (X := X) (b := b) a p x
  map_comp_step := by
    intro b c d q r a p x
    exact leftMap_comp_step (J := J) (X := X) q r a p x
  map_id_rweq := by
    intro b a p x
    exact leftMap_id_rweq (J := J) (X := X) (b := b) a p x
  map_comp_rweq := by
    intro b c d q r a p x
    exact leftMap_comp_rweq (J := J) (X := X) q r a p x

/-! ### The action as functions

On elements the unit and composition laws are equalities, but a path and its
inverse don't act by inverse functions: both are recorded. -/

/-- The reflexive path acts as the identity. -/
noncomputable def leftMapRefl (b : B) : Path (leftMap J X (Path.refl b)) _root_.id :=
  Path.stepChain <| by
    funext z
    obtain ⟨a, p, x⟩ := z
    show (⟨a, ⟨Path.trans p (Path.refl b), x⟩⟩ : LeftKanObj J X b) = ⟨a, ⟨p, x⟩⟩
    rw [Path.trans_refl_right]

/-- A composite path acts as the composite function. -/
noncomputable def leftMapTrans {b c d : B} (q : Path b c) (r : Path c d) :
    Path (leftMap J X (Path.trans q r)) (leftMap J X r ∘ leftMap J X q) :=
  Path.stepChain <| by
    funext z
    obtain ⟨a, p, x⟩ := z
    show (⟨a, ⟨Path.trans p (Path.trans q r), x⟩⟩ : LeftKanObj J X d) =
      ⟨a, ⟨Path.trans (Path.trans p q) r, x⟩⟩
    rw [Path.trans_assoc]

/-- The inverse of a path undoes its action exactly when the path has no steps. -/
theorem leftMap_symm_leftMap_iff {b c : B} (q : Path b c) (z : LeftKanObj J X b) :
    leftMap J X (Path.symm q) (leftMap J X q z) = z ↔ q.steps = [] := by
  obtain ⟨a, p, x⟩ := z
  constructor
  · intro h
    have h' := _root_.congrArg (fun z : LeftKanObj J X b => z.2.1.steps.length) h
    simp [leftMap, pointwiseLeftKanMap] at h'
    exact h'
  · intro h
    obtain ⟨steps, proof⟩ := q
    subst proof
    simp only at h
    subst h
    simp [leftMap, pointwiseLeftKanMap]
    rfl

end Left

section Right

variable {A B : Type u}
variable (J : PathCategoryFunctor A B)
variable (X : PathFunctor.{u, v} (A := A))

abbrev RightKanObj (b : B) : Type (max u v) :=
  pointwiseRightKanObj J X b

noncomputable abbrev rightMap {b b' : B} (q : Path b b') :
    RightKanObj (J := J) (X := X) b → RightKanObj (J := J) (X := X) b' :=
  pointwiseRightKanMap (F := J) (G := X) (b := b) (b' := b') q

def rightMap_id_arg_step {b : B} {a : A}
    (p : Path b (J.obj a)) :
    Path.Step (Path.trans (Path.refl b) p) p :=
  Path.Step.trans_refl_left p

def rightMap_comp_arg_step {b c d : B}
    (q : Path b c) (r : Path c d) {a : A}
    (p : Path d (J.obj a)) :
    Path.Step (Path.trans (Path.trans q r) p) (Path.trans q (Path.trans r p)) :=
  Path.Step.trans_assoc q r p

noncomputable def rightMap_id_arg_rweq {b : B} {a : A}
    (p : Path b (J.obj a)) :
    RwEq (Path.trans (Path.refl b) p) p :=
  rweq_of_step (rightMap_id_arg_step (J := J) (a := a) p)

noncomputable def rightMap_comp_arg_rweq {b c d : B}
    (q : Path b c) (r : Path c d) {a : A}
    (p : Path d (J.obj a)) :
    RwEq (Path.trans (Path.trans q r) p) (Path.trans q (Path.trans r p)) :=
  rweq_of_step (rightMap_comp_arg_step (J := J) q r (a := a) p)

/-- The reflexive path acts as the identity. -/
noncomputable def rightMapRefl (b : B) : Path (rightMap J X (Path.refl b)) _root_.id :=
  Path.stepChain <| by
    funext h a p
    simp [rightMap, pointwiseRightKanMap]

/-- A composite path acts as the composite function. -/
noncomputable def rightMapTrans {b c d : B} (q : Path b c) (r : Path c d) :
    Path (rightMap J X (Path.trans q r)) (rightMap J X r ∘ rightMap J X q) :=
  Path.stepChain <| by
    funext h a p
    simp [rightMap, pointwiseRightKanMap]

/-- The action on the right extension preserves reflexive paths and composites. -/
structure RightKanPathPreserving where
  map_id : ∀ b : B, Path (rightMap J X (Path.refl b)) _root_.id
  map_comp :
    ∀ {b c d : B} (q : Path b c) (r : Path c d),
      Path (rightMap J X (Path.trans q r)) (rightMap J X r ∘ rightMap J X q)

noncomputable def rightKanPathPreserving : RightKanPathPreserving (J := J) (X := X) where
  map_id := rightMapRefl J X
  map_comp := rightMapTrans J X

/-- The inverse of a path undoes its action on the right extension exactly when the
path has no steps.  This needs a value of `X` with two elements `x ≠ y` at a point
`a` that `b` has a path to, and one element `h₀` of the extension; without them the
extension can be too small to see the difference. -/
theorem rightMap_symm_rightMap_iff {b c : B} (q : Path b c) (h₀ : RightKanObj J X b)
    {a : A} (p : Path b (J.obj a)) {x y : X.obj a} (hxy : x ≠ y) :
    (∀ h : RightKanObj J X b, rightMap J X (Path.symm q) (rightMap J X q h) = h) ↔
      q.steps = [] := by
  classical
  constructor
  · intro H
    -- An element that is `x` on paths as long as `p`, and `y` on the other ones.
    let h : RightKanObj J X b := fun a' p' =>
      if e : a' = a then
        if p'.steps.length = p.steps.length then e.symm ▸ x else e.symm ▸ y
      else h₀ a' p'
    have h' : h a (Path.trans q (Path.trans (Path.symm q) p)) = h a p :=
      congrFun (congrFun (H h) a) p
    simp only [h, dif_pos, if_true] at h'
    by_cases hl : (Path.trans q (Path.trans (Path.symm q) p)).steps.length = p.steps.length
    · simp at hl
      exact List.length_eq_zero_iff.mp (by omega)
    · rw [if_neg hl] at h'
      exact absurd h'.symm hxy
  · intro hq h
    obtain ⟨steps, proof⟩ := q
    subst proof
    simp only at hq
    subst hq
    funext a' p'
    show h a' (Path.trans (Path.refl _) (Path.trans (Path.symm (Path.refl _)) p')) = h a' p'
    simp

end Right

end Kan
end ComputationalPaths
