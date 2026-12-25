/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Etale sites

This module packages a minimal etale-site interface with explicit computational
paths. Pullback and restriction compatibilities are represented by `Path`,
normalized using `Path.Step`, and compared using `RwEq`.

## Key Results

- `subsetSite`: the subsets of a type with inclusions as arrows and intersection as pullback, and
  `union_not_pullback`. The interface has single arrows and no covering families, so this isn't
  a Grothendieck topology
- `sqrt_lift`: a square root lifts in exactly one way along an ideal of square zero if
  twice the root is a unit; this is the lifting property that makes `y ↦ y²` étale there
- `no_lift_at_zero`: at the root 0 there may be no lift
- `sqrt_fibre`: over a field in which 2 isn't zero the fibre over a nonzero square consists
  of two points

## References

- Milne, "Étale Cohomology", Chapter I
-/

namespace ComputationalPaths
namespace Etale
namespace EtaleSitePaths

open Path

universe u

/-- Domain-specific rewrite tags for etale-site coherence moves. -/
inductive EtaleSiteStep : Type
  | pullbackAssoc
  | coverCompose
  | restrictionTransport

/-- Minimal data for an etale site with path-preserving pullback and restriction. An element of
`Cover` is a single arrow, and `composeCover` is only required to have the right source. Covering
families and their axioms aren't part of the data. -/
structure EtaleSitePathData (Obj Cover : Type u) where
  source : Cover → Obj
  target : Cover → Obj
  pullbackObj : Obj → Obj → Obj
  composeCover : Cover → Cover → Cover
  baseObj : Obj
  pullbackAssocPath :
    ∀ U V W : Obj,
      Path (pullbackObj (pullbackObj U V) W) (pullbackObj U (pullbackObj V W))
  coverComposePath :
    ∀ f g : Cover,
      Path (source (composeCover f g)) (source f)
  restrictionPath :
    ∀ U : Obj,
      Path (pullbackObj U baseObj) U
  restrictionMap :
    {U V : Obj} → Path U V → Path (pullbackObj U baseObj) (pullbackObj V baseObj)

namespace EtaleSitePathData

variable {Obj Cover : Type u} (S : EtaleSitePathData Obj Cover)

/-- Step witness: right-unit normalization for pullback associativity. -/
noncomputable def pullbackAssoc_step (U V W : Obj) :
    Path.Step
      (Path.trans (S.pullbackAssocPath U V W)
        (Path.refl (S.pullbackObj U (S.pullbackObj V W))))
      (S.pullbackAssocPath U V W) :=
  Path.Step.trans_refl_right (S.pullbackAssocPath U V W)

/-- The path `pullbackAssocPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def pullbackAssoc_rweq (U V W : Obj) :
    RwEq
      (Path.trans (S.pullbackAssocPath U V W)
        (Path.refl (S.pullbackObj U (S.pullbackObj V W))))
      (S.pullbackAssocPath U V W) :=
  rweq_of_step (S.pullbackAssoc_step U V W)

/-- Step witness: left-unit normalization for cover composition. -/
noncomputable def coverCompose_step (f g : Cover) :
    Path.Step
      (Path.trans (Path.refl (S.source (S.composeCover f g))) (S.coverComposePath f g))
      (S.coverComposePath f g) :=
  Path.Step.trans_refl_left (S.coverComposePath f g)

/-- The reflexive path, composed with `coverComposePath`, reduces to `coverComposePath`. -/
noncomputable def coverCompose_rweq (f g : Cover) :
    RwEq
      (Path.trans (Path.refl (S.source (S.composeCover f g))) (S.coverComposePath f g))
      (S.coverComposePath f g) :=
  rweq_of_step (S.coverCompose_step f g)

/-- Step witness: right-unit normalization for restriction transport. -/
noncomputable def restrictionMap_step {U V : Obj} (p : Path U V) :
    Path.Step
      (Path.trans (S.restrictionMap p)
        (Path.refl (S.pullbackObj V S.baseObj)))
      (S.restrictionMap p) :=
  Path.Step.trans_refl_right (S.restrictionMap p)

/-- The path `restrictionMap`, composed with the reflexive path, reduces to itself. -/
noncomputable def restrictionMap_rweq {U V : Obj} (p : Path U V) :
    RwEq
      (Path.trans (S.restrictionMap p)
        (Path.refl (S.pullbackObj V S.baseObj)))
      (S.restrictionMap p) :=
  rweq_of_step (S.restrictionMap_step p)

/-- The inverse of `restrictionPath`, composed with it, is trivial. -/
noncomputable def restriction_cancel_rweq (U : Obj) :
    RwEq
      (Path.trans (Path.symm (S.restrictionPath U)) (S.restrictionPath U))
      (Path.refl U) :=
  rweq_cmpA_inv_left (S.restrictionPath U)

end EtaleSitePathData

/-- Trivial etale-site path package on `PUnit`. -/
noncomputable def trivialEtaleSitePathData : EtaleSitePathData PUnit PUnit where
  source := fun _ => PUnit.unit
  target := fun _ => PUnit.unit
  pullbackObj := fun _ _ => PUnit.unit
  composeCover := fun _ _ => PUnit.unit
  baseObj := PUnit.unit
  pullbackAssocPath := fun _ _ _ => Path.refl PUnit.unit
  coverComposePath := fun _ _ => Path.refl PUnit.unit
  restrictionPath := fun _ => Path.refl PUnit.unit
  restrictionMap := fun _ => Path.refl PUnit.unit

/-! ## Subsets -/

/-- The inclusions of subsets of a type, where the subsets are given by functions to `Bool`: pairs
such that the first subset is contained in the second. -/
def Inclusion (X : Type u) : Type u :=
  {p : (X → Bool) × (X → Bool) // ∀ x, p.1 x = true → p.2 x = true}

/-- The subsets of a type with the inclusions as arrows, the intersection as pullback and the whole
type as base. The composite of two inclusions goes from the source of the first to the union of
their targets, so that it is an inclusion for any two of them; if they can be composed, the union
is the target of the second (`subsetSite_compose`). -/
noncomputable def subsetSite (X : Type u) : EtaleSitePathData (X → Bool) (Inclusion X) where
  source := fun f => f.1.1
  target := fun f => f.1.2
  pullbackObj := fun U V x => U x && V x
  composeCover := fun f g => ⟨(f.1.1, fun x => f.1.2 x || g.1.2 x), fun x h => by
    show (f.1.2 x || g.1.2 x) = true
    rw [f.2 x h, Bool.true_or]⟩
  baseObj := fun _ => true
  pullbackAssocPath := fun _ _ _ => Path.stepChain (funext fun _ => Bool.and_assoc _ _ _)
  coverComposePath := fun f _ => Path.refl f.1.1
  restrictionPath := fun _ => Path.stepChain (funext fun _ => Bool.and_true _)
  restrictionMap := fun p => Path.congrArg (fun U x => U x && true) p

/-- If the target of `f` is the source of `g`, the composite has the target of `g`. -/
theorem subsetSite_compose {X : Type u} (f g : Inclusion X)
    (h : (subsetSite X).target f = (subsetSite X).source g) :
    (subsetSite X).target ((subsetSite X).composeCover f g) = (subsetSite X).target g := by
  funext x
  have h1 : f.1.2 x = g.1.1 x := congrFun h x
  have h2 := g.2 x
  show (f.1.2 x || g.1.2 x) = g.1.2 x
  rw [h1]
  cases h3 : g.1.1 x
  · exact Bool.false_or _
  · rw [h2 h3, Bool.or_true]

/-- There is no arrow from the whole type to the empty subset if the type has an element. -/
theorem subsetSite_no_arrow {X : Type u} (x : X) :
    ¬ ∃ f, (subsetSite X).source f = (fun _ => true) ∧
      (subsetSite X).target f = fun _ => false := by
  rintro ⟨f, h1, h2⟩
  have h := f.2 x (congrFun h1 x)
  exact Bool.false_ne_true ((congrFun h2 x).symm.trans h)

/-- With the union instead of the intersection and the same base there are no such data, whatever
the arrows are. -/
theorem union_not_pullback {Cover : Type} :
    ¬ ∃ S : EtaleSitePathData (Unit → Bool) Cover,
      S.pullbackObj = (fun U V x => U x || V x) ∧ S.baseObj = fun _ => true := by
  rintro ⟨S, h1, h2⟩
  have h := (S.restrictionPath (fun _ => false)).toEq
  rw [h1, h2] at h
  exact absurd (congrFun h ()) (by decide)

/-! ## Square roots -/

section Roots

variable {R : Type u} [CommRing R]

/-- Let `J` be an ideal of square zero, `2 x` a unit and `d` in `J`. Then `x² + d` has exactly one
square root that is `x` modulo `J`. -/
theorem sqrt_lift (J : Ideal R) (hJ : ∀ a ∈ J, ∀ b ∈ J, a * b = 0) {x v : R}
    (hv : 2 * x * v = 1) {d : R} (hd : d ∈ J) :
    ∃ e ∈ J, (x + e) * (x + e) = x * x + d ∧
      ∀ e' ∈ J, (x + e') * (x + e') = x * x + d → e' = e := by
  refine ⟨v * d, J.mul_mem_left v hd, ?_, fun e' he' h => ?_⟩
  · linear_combination d * hv + hJ (v * d) (J.mul_mem_left v hd) (v * d) (J.mul_mem_left v hd)
  · linear_combination v * h - e' * hv - v * hJ e' he' e' he'

/-- The square root as a path. -/
noncomputable def sqrtLiftPath (J : Ideal R) (hJ : ∀ a ∈ J, ∀ b ∈ J, a * b = 0) {x v : R}
    (hv : 2 * x * v = 1) {d : R} (hd : d ∈ J) :
    Path ((x + v * d) * (x + v * d)) (x * x + d) :=
  Path.stepChain (by
    linear_combination d * hv + hJ (v * d) (J.mul_mem_left v hd) (v * d) (J.mul_mem_left v hd))

/-- In the integers modulo 9 the multiples of 3 have square zero. The root 0 of 0 doesn't lift to
a root of 3, and the root 1 of 1 lifts to the root 4 of 7 only. -/
theorem no_lift_at_zero :
    (∀ a b : ZMod 9, 3 * a * (3 * b) = 0) ∧ (¬ ∃ a : ZMod 9, (0 + 3 * a) * (0 + 3 * a) = 3) ∧
      ∀ a : ZMod 9, (1 + 3 * a) * (1 + 3 * a) = 7 ↔ 1 + 3 * a = 4 := by
  decide

/-- Over a field in which 2 isn't zero the equation `y² = x²` has exactly two solutions if `x`
isn't zero. -/
theorem sqrt_fibre {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) {x : K} (hx : x ≠ 0) :
    x ≠ -x ∧ ∀ y : K, y * y = x * x ↔ y = x ∨ y = -x := by
  refine ⟨fun h => ?_, fun y => mul_self_eq_mul_self_iff⟩
  exact mul_ne_zero h2 hx (by linear_combination h)

end Roots

end EtaleSitePaths
end Etale
end ComputationalPaths
