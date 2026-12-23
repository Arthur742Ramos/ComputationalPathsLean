/-
# Mapping cylinder via computational paths

This module defines the mapping cylinder of a map `f : A → B` using the
computational pushout construction. The mapping cylinder is the pushout of
the cylinder `A × Interval` and `B` along `A`, where `A` includes into the
cylinder at the left endpoint of the interval.  The two ends of the interval are
joined by a path, so the cylinder retracts onto `B`.

## Key Results

- `Interval`, `Interval.seg`: two points glued by a path
- `Cylinder`: product `A × Interval`
- `MappingCylinder`: mapping cylinder as a pushout
- `MappingCylinder.inCylinder` and `MappingCylinder.inTarget`: canonical inclusions
- `MappingCylinder.bottom`, `MappingCylinder.top`: endpoint embeddings of `A`
- `MappingCylinder.glue`: path identifying the bottom with `f`
- `MappingCylinder.topPath`: path from the top to `f`, along the interval
- `MappingCylinder.retract`, `MappingCylinder.retractEquiv`: the retraction onto `B`

## References

- HoTT Book, Chapter 6 (mapping cylinders)
- Computational paths pushout construction
-/

import ComputationalPaths.Path.CompPath.PushoutCompPath
import ComputationalPaths.Path.Rewrite.Quot
import ComputationalPaths.Path.Rewrite.SimpleEquiv

namespace ComputationalPaths
namespace Path
namespace CompPath

universe u

/-! ## Interval and cylinder -/

/-- The two ends of the interval, before gluing. -/
inductive IntervalEnd : Type u
  | /-- Left end. -/ left : IntervalEnd
  | /-- Right end. -/ right : IntervalEnd

/-- The relation that glues the left end to the right end. -/
inductive IntervalRel : IntervalEnd.{u} → IntervalEnd.{u} → Prop
  | seg : IntervalRel IntervalEnd.left IntervalEnd.right

/-- The interval: two endpoints glued by the path `Interval.seg`. -/
def Interval : Type u := Quot IntervalRel.{u}

namespace Interval

/-- Left endpoint. -/
def left : Interval.{u} := Quot.mk _ IntervalEnd.left

/-- Right endpoint. -/
def right : Interval.{u} := Quot.mk _ IntervalEnd.right

/-- The path from the left end to the right end. -/
noncomputable def seg : Path left.{u} right.{u} :=
  Path.stepChain (Quot.sound IntervalRel.seg)

/-- Every point of the interval is joined to the left end. -/
theorem eq_left (t : Interval.{u}) : t = left := by
  refine Quot.inductionOn t fun e => ?_
  cases e with
  | left => rfl
  | right => exact seg.proof.symm

end Interval

/-- The cylinder over `A`, defined as `A × Interval`. -/
abbrev Cylinder (A : Type u) : Type u := A × Interval

/-! ## Mapping cylinder -/

variable {A B : Type u}

/-- The mapping cylinder of `f : A → B`. -/
noncomputable def MappingCylinder (f : A → B) : Type u :=
  Pushout (Cylinder A) B A (fun a => (a, Interval.left)) f

@[simp] theorem mappingCylinder_def (f : A → B) :
    MappingCylinder f = Pushout (Cylinder A) B A (fun a => (a, Interval.left)) f := by
  rfl

namespace MappingCylinder

variable {A B : Type u} (f : A → B)

/-- Include the cylinder into the mapping cylinder. -/
noncomputable def inCylinder : Cylinder A → MappingCylinder f :=
  Pushout.inl (A := Cylinder A) (B := B) (C := A)
    (f := fun a => (a, Interval.left)) (g := f)

/-- Include the target `B` into the mapping cylinder. -/
noncomputable def inTarget : B → MappingCylinder f :=
  Pushout.inr (A := Cylinder A) (B := B) (C := A)
    (f := fun a => (a, Interval.left)) (g := f)

/-- The bottom embedding of `A` at the left endpoint. -/
noncomputable def bottom (a : A) : MappingCylinder f :=
  inCylinder (f := f) (a, Interval.left)

/-- The top embedding of `A` at the right endpoint. -/
noncomputable def top (a : A) : MappingCylinder f :=
  inCylinder (f := f) (a, Interval.right)

/-- The gluing path identifying `bottom a` with `f a` in the mapping cylinder. -/
noncomputable def glue (a : A) :
    Path (bottom (f := f) a) (inTarget (f := f) (f a)) :=
  Pushout.glue (A := Cylinder A) (B := B) (C := A)
    (f := fun a => (a, Interval.left)) (g := f) a

/-- The path from `top a` back along the interval to `bottom a`, and then to `f a`. -/
noncomputable def topPath (a : A) :
    Path (top (f := f) a) (inTarget (f := f) (f a)) :=
  Path.trans
    (Path.congrArg (fun t => inCylinder (f := f) (a, t)) (Path.symm Interval.seg))
    (glue (f := f) a)

/-! ## The retraction onto the target -/

/-- The retraction `Cyl(f) → B`: it sends `(a, t)` to `f a` and is the identity on `B`. -/
noncomputable def retract : MappingCylinder f → B :=
  Quot.lift
    (fun s => match s with
      | Sum.inl x => f x.1
      | Sum.inr b => b)
    (fun _ _ r => by cases r; rfl)

theorem retract_inCylinder (x : Cylinder A) :
    retract f (inCylinder (f := f) x) = f x.1 := rfl

theorem retract_inTarget (b : B) :
    retract f (inTarget (f := f) b) = b := rfl

/-- The retraction followed by the inclusion of `B` is joined to the identity. -/
theorem inTarget_retract (x : MappingCylinder f) :
    inTarget (f := f) (retract f x) = x := by
  refine Quot.inductionOn x fun s => ?_
  cases s with
  | inl y =>
      obtain ⟨a, t⟩ := y
      rw [Interval.eq_left t]
      exact (glue (f := f) a).proof.symm
  | inr b => rfl

/-- `f` factors as the top embedding followed by the equivalence `Cyl(f) ≃ B`. -/
theorem retract_top (a : A) : retract f (top (f := f) a) = f a := rfl

/-- The mapping cylinder is equivalent to `B`, by the retraction and the inclusion. -/
noncomputable def retractEquiv : SimpleEquiv (MappingCylinder f) B where
  toFun := retract f
  invFun := inTarget (f := f)
  left_inv := inTarget_retract f
  right_inv := retract_inTarget f

@[simp] theorem inCylinder_def :
    inCylinder (f := f) =
      Pushout.inl (A := Cylinder A) (B := B) (C := A)
        (f := fun a => (a, Interval.left)) (g := f) := by
  rfl

@[simp] theorem inTarget_def :
    inTarget (f := f) =
      Pushout.inr (A := Cylinder A) (B := B) (C := A)
        (f := fun a => (a, Interval.left)) (g := f) := by
  rfl

@[simp] theorem bottom_def (a : A) :
    bottom (f := f) a = inCylinder (f := f) (a, Interval.left) := by
  rfl

@[simp] theorem top_def (a : A) :
    top (f := f) a = inCylinder (f := f) (a, Interval.right) := by
  rfl

/-! ## Endpoint projection coherences (Path-first) -/

/-- Path-first coherence: first projection at the bottom endpoint. -/
noncomputable def bottom_fst_path (a : A) :
    Path (Prod.fst (a, Interval.left)) a :=
  Path.refl a

/-- Path-first coherence: second projection at the bottom endpoint. -/
noncomputable def bottom_snd_path (a : A) :
    Path (Prod.snd (a, Interval.left)) Interval.left :=
  Path.refl Interval.left

/-- Path-first coherence: first projection at the top endpoint. -/
noncomputable def top_fst_path (a : A) :
    Path (Prod.fst (a, Interval.right)) a :=
  Path.refl a

/-- Path-first coherence: second projection at the top endpoint. -/
noncomputable def top_snd_path (a : A) :
    Path (Prod.snd (a, Interval.right)) Interval.right :=
  Path.refl Interval.right

@[simp] theorem glue_def (a : A) :
    glue (f := f) a =
      Pushout.glue (A := Cylinder A) (B := B) (C := A)
        (f := fun a => (a, Interval.left)) (g := f) a := by
  rfl

theorem inCylinder_congr {x y : Cylinder A} (p : Path x y) :
    Path.congrArg (inCylinder (f := f)) p =
      Path.congrArg
        (Pushout.inl (A := Cylinder A) (B := B) (C := A)
          (f := fun a => (a, Interval.left)) (g := f)) p := by
  rfl

theorem inTarget_congr {b b' : B} (q : Path b b') :
    Path.congrArg (inTarget (f := f)) q =
      Path.congrArg
        (Pushout.inr (A := Cylinder A) (B := B) (C := A)
          (f := fun a => (a, Interval.left)) (g := f)) q := by
  rfl

theorem bottom_congr {a a' : A} (p : Path a a') :
    Path.congrArg (bottom (f := f)) p =
      Path.congrArg (inCylinder (f := f))
        (Path.congrArg (fun x => (x, Interval.left)) p) := by
  exact Path.congrArg_comp (inCylinder (f := f)) (fun x => (x, Interval.left)) p

theorem top_congr {a a' : A} (p : Path a a') :
    Path.congrArg (top (f := f)) p =
      Path.congrArg (inCylinder (f := f))
        (Path.congrArg (fun x => (x, Interval.right)) p) := by
  exact Path.congrArg_comp (inCylinder (f := f)) (fun x => (x, Interval.right)) p

noncomputable def glue_rweq_refl_left (a : A) :
    RwEq (Path.trans (Path.refl (bottom (f := f) a)) (glue (f := f) a))
      (glue (f := f) a) :=
  rweq_cmpA_refl_left (glue (f := f) a)

noncomputable def glue_rweq_refl_right (a : A) :
    RwEq (Path.trans (glue (f := f) a) (Path.refl (inTarget (f := f) (f a))))
      (glue (f := f) a) :=
  rweq_cmpA_refl_right (glue (f := f) a)

noncomputable def glue_assoc_rweq {a : A} {x y : MappingCylinder f}
    (q : Path (inTarget (f := f) (f a)) x) (r : Path x y) :
    RwEq (Path.trans (Path.trans (glue (f := f) a) q) r)
      (Path.trans (glue (f := f) a) (Path.trans q r)) :=
  rweq_tt (glue (f := f) a) q r

/-- Quotient class of the gluing path. -/
noncomputable def glueClass (a : A) :
    PathRwQuot (MappingCylinder f) (bottom (f := f) a) (inTarget (f := f) (f a)) :=
  Quot.mk _ (glue (f := f) a)

/-- Quotient-level associativity for glue composition. -/
theorem glueClass_assoc {a : A} {x y : MappingCylinder f}
    (q : Path (inTarget (f := f) (f a)) x) (r : Path x y) :
    PathRwQuot.trans (PathRwQuot.trans (glueClass (f := f) a) (Quot.mk _ q)) (Quot.mk _ r) =
      PathRwQuot.trans (glueClass (f := f) a) (PathRwQuot.trans (Quot.mk _ q) (Quot.mk _ r)) :=
  Quot.sound (glue_assoc_rweq (f := f) q r)

/-- Quotient-level left unit for glue composition. -/
theorem glueClass_trans_refl_left (a : A) :
    PathRwQuot.trans (PathRwQuot.refl (bottom (f := f) a)) (glueClass (f := f) a) =
      glueClass (f := f) a :=
  Quot.sound (glue_rweq_refl_left (f := f) a)

/-- Quotient-level right unit for glue composition. -/
theorem glueClass_trans_refl_right (a : A) :
    PathRwQuot.trans (glueClass (f := f) a) (PathRwQuot.refl (inTarget (f := f) (f a))) =
      glueClass (f := f) a :=
  Quot.sound (glue_rweq_refl_right (f := f) a)

theorem glue_comp_assoc {a : A} {x y : MappingCylinder f}
    (q : Path (inTarget (f := f) (f a)) x) (r : Path x y) :
    Path.trans (Path.trans (glue (f := f) a) q) r =
      Path.trans (glue (f := f) a) (Path.trans q r) :=
  Path.trans_assoc _ q r

theorem glue_comp_assoc_toEq {a : A} {x y : MappingCylinder f}
    (q : Path (inTarget (f := f) (f a)) x) (r : Path x y) :
    (Path.trans (Path.trans (glue (f := f) a) q) r).toEq =
      (Path.trans (glue (f := f) a) (Path.trans q r)).toEq := by
  simp

theorem glue_trans_refl_left (a : A) :
    Path.trans (Path.refl (bottom (f := f) a)) (glue (f := f) a) = glue (f := f) a :=
  Path.trans_refl_left _

theorem glue_trans_refl_left_toEq (a : A) :
    (Path.trans (Path.refl (bottom (f := f) a)) (glue (f := f) a)).toEq =
      (glue (f := f) a).toEq := by
  simp

theorem glue_trans_refl_right (a : A) :
    Path.trans (glue (f := f) a) (Path.refl (inTarget (f := f) (f a))) = glue (f := f) a :=
  Path.trans_refl_right _

theorem glue_trans_refl_right_toEq (a : A) :
    (Path.trans (glue (f := f) a) (Path.refl (inTarget (f := f) (f a)))).toEq =
      (glue (f := f) a).toEq := by
  simp

-- Note: glue_trans_symm and glue_symm_trans claim
-- `Path.trans p (Path.symm p) = Path.refl _` which requires the steps list
-- `p.steps ++ (p.steps.reverse.map Step.symm)` to equal `[]`.
-- This is only true when p.steps is empty, not for arbitrary glue paths.
-- These statements are removed as unprovable.

end MappingCylinder

/-! ## Summary -/

end CompPath
end Path
end ComputationalPaths
