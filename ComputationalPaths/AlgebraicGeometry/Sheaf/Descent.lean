/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Basic.Logic.Basic

/-!
# Descent for families of functions

A family of functions on the members of a cover that agree on the overlaps comes from
exactly one function on the whole. For constant functions this fails.

The second part is about objects indexed by a type, with a path between the objects for each
path between the indices. The two laws are equalities between traces, so they aren't
automatic.

## Key Results

- `MatchingFamily.gluePath` and `MatchingFamily.glue_unique`: the glued function
- `constants_not_glued`: two constants on two disjoint members don't come from a constant
- `DescentDatum.ofMap`: the images of paths under a map are a descent datum
- `one_step_not_datum`: replacing each image by a trace with one entry gives no descent datum
-/

namespace ComputationalPaths
namespace Sheaf
namespace Descent

open Path

universe u v

/-! ## Gluing of functions -/

/-- Functions on the members of a cover of `X` that agree on the overlaps. -/
structure MatchingFamily {ι X : Type u} (U : ι → X → Prop) (Y : Type v) where
  localValue : (i : ι) → (x : X) → U i x → Y
  overlapPath : ∀ (i j : ι) (x : X) (hi : U i x) (hj : U j x),
    Path (localValue i x hi) (localValue j x hj)

namespace MatchingFamily

variable {ι X : Type u} {U : ι → X → Prop} {Y : Type v} (s : MatchingFamily U Y)
  (cover : ∀ x, ∃ i, U i x)

/-- The glued function takes the value of some member at each point. -/
noncomputable def glue (x : X) : Y := s.localValue _ x (Classical.choose_spec (cover x))

/-- The glued function restricts to the given ones. -/
noncomputable def gluePath (i : ι) (x : X) (h : U i x) :
    Path (s.glue cover x) (s.localValue i x h) :=
  s.overlapPath _ i x _ h

/-- It is the only function with these restrictions. -/
theorem glue_unique (f : X → Y) (hf : ∀ i x (h : U i x), f x = s.localValue i x h) :
    f = s.glue cover :=
  funext fun x => hf _ x _

/-- The restrictions of a function to the members. -/
noncomputable def restrict (U : ι → X → Prop) (f : X → Y) : MatchingFamily U Y where
  localValue := fun _ x _ => f x
  overlapPath := fun _ _ _ _ _ => Path.refl _

end MatchingFamily

/-- The cover of two points by the two points. The members are disjoint. -/
def points (i x : Bool) : Prop := x = i

/-- The function with two values is glued from a constant on each member, but it isn't constant.
So constant functions don't satisfy descent. -/
theorem constants_not_glued : ∃ s : MatchingFamily points Bool,
    (∀ i, ∃ c, ∀ x h, s.localValue i x h = c) ∧ ¬ ∃ c : Bool, ∀ i x h, s.localValue i x h = c := by
  refine ⟨MatchingFamily.restrict points fun x => x, fun i => ⟨i, fun x h => h⟩, ?_⟩
  rintro ⟨c, h⟩
  exact absurd ((h true true rfl).trans (h false false rfl).symm) (by decide)

/-! ## Descent data on traces -/

/-- Objects over a type of indices, with a path for each path between indices. -/
structure DescentDatum (Idx : Type u) (Obj : Type u) where
  sec : Idx → Obj
  overlap : {i j : Idx} → Path i j → Path (sec i) (sec j)
  overlap_refl : ∀ (i : Idx),
    Path (overlap (Path.refl i)) (Path.refl (sec i))
  overlap_trans : ∀ {i j k : Idx} (p : Path i j) (q : Path j k),
    Path (overlap (Path.trans p q)) (Path.trans (overlap p) (overlap q))

namespace DescentDatum

variable {Idx Obj : Type u}

/-- A map sends paths to paths and keeps units and composition. -/
noncomputable def ofMap (f : Idx → Obj) : DescentDatum Idx Obj where
  sec := f
  overlap := fun p => Path.congrArg f p
  overlap_refl := fun _i => Path.stepChain rfl
  overlap_trans := fun p q => Path.stepChain (Path.congrArg_trans f p q)

/-- The path of a constant path has an empty trace. -/
theorem overlap_refl_steps (D : DescentDatum Idx Obj) (i : Idx) :
    (D.overlap (Path.refl i)).steps = [] := by
  rw [(D.overlap_refl i).toEq]
  rfl

/-- The length of the trace is additive in the path. -/
theorem overlap_trans_length (D : DescentDatum Idx Obj) {i j k : Idx} (p : Path i j)
    (q : Path j k) : (D.overlap (Path.trans p q)).steps.length =
      (D.overlap p).steps.length + (D.overlap q).steps.length := by
  rw [(D.overlap_trans p q).toEq]
  exact List.length_append

/-- If every image is replaced by a trace with one entry, the result isn't a descent datum. -/
theorem one_step_not_datum (f : Idx → Obj) (i : Idx) : ¬ ∃ D : DescentDatum Idx Obj,
    D.sec = f ∧ ∀ {i j : Idx} (p : Path i j),
      D.overlap p = Path.stepChain (_root_.congrArg D.sec p.toEq) := by
  rintro ⟨D, -, h⟩
  have h1 := D.overlap_refl_steps i
  rw [h] at h1
  exact List.cons_ne_nil _ _ h1

end DescentDatum

end Descent
end Sheaf
end ComputationalPaths
