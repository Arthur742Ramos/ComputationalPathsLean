import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NoncommRing

/-!
# Categorification paths: categorified quantum groups

In a categorical action of quantum `sl₂` there are functors `E` and `F` between categories for the
weights, and on objects of weight `n ≥ 0` an isomorphism `E F ≅ F E ⊕ Id^[n]`, where `[n]` stands
for the `n` grading shifts by `n - 1, n - 3, …, 1 - n`. The transformations of `E E` satisfy the
relations of the nilHecke algebra.

This module records both parts separately, and both only on the level of equations.

- `SlTwoActionPathData` is about the isomorphism classes of objects: a commutative monoid under
  direct sum with maps `E`, `F` and shifts, in which every element is in exactly one way a sum of
  elements that have a weight. `adjointAction` is the example for the three weights
  `2, 0, -2`, in graded ranks. There `E F` and `F E` differ (`adjointAction_not_commuting`).
- `NilHeckePathData` has the relations for two strands. They imply that `x₁ τ` is idempotent
  (`NilHeckePathData.idempotentPath`), which is why `E E` splits into two copies of one functor.
  `matrixNilHecke` is an example in `2 × 2` matrices.

No 2-category, functor or natural transformation is constructed.

`CommutingValuesPathData` is a separate record: an operation and three maps with four
equations. These aren't the relations of a categorified quantum group; see its docstring.

## References

- Khovanov and Lauda, "A diagrammatic approach to categorification of quantum groups I"
- Lauda, "A categorification of quantum sl(2)"
- Chuang and Rouquier, "Derived equivalences for symmetric groups and sl₂-categorification"
-/

namespace ComputationalPaths
namespace Categorification
namespace CategorifiedQuantumGroupPaths

open Path

universe u

/-- Domain-specific rewrite tags for categorified quantum-group coherence moves. -/
inductive CatQGroupStep : Type
  | crossing
  | nilHecke
  | biadjunctionUnit
  | biadjunctionCounit
  | bubble

/-- An operation `tensor` and three maps `e1`, `f1`, `shift` with four equations. The
values of `e1` and `f1` commute under `tensor`. The relations of a categorified quantum
group are different ones, and `SlTwoActionPathData` and `NilHeckePathData` record them:

- `crossingPath` exchanges `e1 X` and `f1 Y` without the term that depends on the weight;
- `selfLoopPath` is a path from an element to itself, so it is no condition;
- `feCancelPath` and `efIntroPath` say that `f1 (e1 X)` and `e1 (f1 X)` do nothing to `shift X`, while
  the unit and the counit of an adjunction are transformations that aren't invertible;
- `braidHexagonPath` is a case of the associative law. -/
structure CommutingValuesPathData (Obj : Type u) where
  tensor : Obj → Obj → Obj
  shift : Obj → Obj
  e1 : Obj → Obj
  f1 : Obj → Obj
  crossingPath :
    (X Y : Obj) →
      Path (tensor (e1 X) (f1 Y))
        (tensor (f1 Y) (e1 X))
  selfLoopPath :
    (X : Obj) →
      Path (tensor (e1 (e1 X)) (shift X))
        (tensor (e1 (e1 X)) (shift X))
  feCancelPath :
    (X : Obj) →
      Path (tensor (f1 (e1 X)) (shift X))
        (shift X)
  efIntroPath :
    (X : Obj) →
      Path (shift X)
        (tensor (e1 (f1 X)) (shift X))
  braidHexagonPath :
    (X Y Z : Obj) →
      Path (tensor (tensor (e1 X) (f1 Y)) (shift Z))
        (tensor (e1 X) (tensor (f1 Y) (shift Z)))

namespace CommutingValuesPathData

variable {Obj : Type u}
variable (Q : CommutingValuesPathData Obj)

/-- Step witness: right-unit normalization for crossings. -/
noncomputable def crossing_step (X Y : Obj) :
    Path.Step
      (Path.trans
        (Q.crossingPath X Y)
        (Path.refl (Q.tensor (Q.f1 Y) (Q.e1 X))))
      (Q.crossingPath X Y) :=
  Path.Step.trans_refl_right (Q.crossingPath X Y)

noncomputable def crossing_rweq (X Y : Obj) :
    RwEq
      (Path.trans
        (Q.crossingPath X Y)
        (Path.refl (Q.tensor (Q.f1 Y) (Q.e1 X))))
      (Q.crossingPath X Y) :=
  rweq_of_step (Q.crossing_step X Y)

/-- Step witness: left-unit normalization for `selfLoopPath`. -/
noncomputable def selfLoop_step (X : Obj) :
    Path.Step
      (Path.trans
        (Path.refl (Q.tensor (Q.e1 (Q.e1 X)) (Q.shift X)))
        (Q.selfLoopPath X))
      (Q.selfLoopPath X) :=
  Path.Step.trans_refl_left (Q.selfLoopPath X)

noncomputable def selfLoop_rweq (X : Obj) :
    RwEq
      (Path.trans
        (Path.refl (Q.tensor (Q.e1 (Q.e1 X)) (Q.shift X)))
        (Q.selfLoopPath X))
      (Q.selfLoopPath X) :=
  rweq_of_step (Q.selfLoop_step X)

/-- The composite of `feCancelPath` and `efIntroPath`. This isn't a triangle identity of an adjunction. -/
noncomputable def feToEfPath (X : Obj) :
    Path (Q.tensor (Q.f1 (Q.e1 X)) (Q.shift X))
      (Q.tensor (Q.e1 (Q.f1 X)) (Q.shift X)) :=
  Path.trans (Q.feCancelPath X) (Q.efIntroPath X)

noncomputable def feToEf_rweq (X : Obj) :
    RwEq
      (Path.trans
        (Q.feToEfPath X)
        (Path.refl (Q.tensor (Q.e1 (Q.f1 X)) (Q.shift X))))
      (Q.feToEfPath X) :=
  rweq_cmpA_refl_right (Q.feToEfPath X)

noncomputable def crossing_cancel_left (X Y : Obj) :
    RwEq
      (Path.trans (Path.symm (Q.crossingPath X Y)) (Q.crossingPath X Y))
      (Path.refl (Q.tensor (Q.f1 Y) (Q.e1 X))) :=
  rweq_cmpA_inv_left (Q.crossingPath X Y)

noncomputable def crossing_cancel_right (X Y : Obj) :
    RwEq
      (Path.trans (Q.crossingPath X Y) (Path.symm (Q.crossingPath X Y)))
      (Path.refl (Q.tensor (Q.e1 X) (Q.f1 Y))) :=
  rweq_cmpA_inv_right (Q.crossingPath X Y)

/-- Step witness: right-unit normalization for braid-hexagon coherence. -/
noncomputable def braidHexagon_step (X Y Z : Obj) :
    Path.Step
      (Path.trans
        (Q.braidHexagonPath X Y Z)
        (Path.refl (Q.tensor (Q.e1 X) (Q.tensor (Q.f1 Y) (Q.shift Z)))))
      (Q.braidHexagonPath X Y Z) :=
  Path.Step.trans_refl_right (Q.braidHexagonPath X Y Z)

noncomputable def braidHexagon_rweq (X Y Z : Obj) :
    RwEq
      (Path.trans
        (Q.braidHexagonPath X Y Z)
        (Path.refl (Q.tensor (Q.e1 X) (Q.tensor (Q.f1 Y) (Q.shift Z)))))
      (Q.braidHexagonPath X Y Z) :=
  rweq_of_step (Q.braidHexagon_step X Y Z)

noncomputable def feToEf_cancel_rweq (X : Obj) :
    RwEq
      (Path.trans
        (Path.symm (Q.feToEfPath X))
        (Q.feToEfPath X))
      (Path.refl (Q.tensor (Q.e1 (Q.f1 X)) (Q.shift X))) :=
  rweq_cmpA_inv_left (Q.feToEfPath X)

end CommutingValuesPathData

/-- The model with one element. -/
noncomputable def trivialCommutingValuesPathData : CommutingValuesPathData PUnit where
  tensor := fun _ _ => PUnit.unit
  shift := fun _ => PUnit.unit
  e1 := fun _ => PUnit.unit
  f1 := fun _ => PUnit.unit
  crossingPath := fun _ _ => Path.refl PUnit.unit
  selfLoopPath := fun _ => Path.refl PUnit.unit
  feCancelPath := fun _ => Path.refl PUnit.unit
  efIntroPath := fun _ => Path.refl PUnit.unit
  braidHexagonPath := fun _ _ _ => Path.refl PUnit.unit

/-! ## Former names -/

@[deprecated CommutingValuesPathData (since := "2026-12-23"), reducible]
alias CatQuantumGroupPathData := CommutingValuesPathData
@[deprecated CommutingValuesPathData.braidHexagon_rweq (since := "2026-12-23"), reducible]
alias CatQuantumGroupPathData.braidHexagon_rweq := CommutingValuesPathData.braidHexagon_rweq
@[deprecated CommutingValuesPathData.braidHexagon_step (since := "2026-12-23"), reducible]
alias CatQuantumGroupPathData.braidHexagon_step := CommutingValuesPathData.braidHexagon_step
@[deprecated CommutingValuesPathData.crossing_cancel_left (since := "2026-12-23"), reducible]
alias CatQuantumGroupPathData.crossing_cancel_left := CommutingValuesPathData.crossing_cancel_left
@[deprecated CommutingValuesPathData.crossing_cancel_right (since := "2026-12-23"), reducible]
alias CatQuantumGroupPathData.crossing_cancel_right := CommutingValuesPathData.crossing_cancel_right
@[deprecated CommutingValuesPathData.crossing_rweq (since := "2026-12-23"), reducible]
alias CatQuantumGroupPathData.crossing_rweq := CommutingValuesPathData.crossing_rweq
@[deprecated CommutingValuesPathData.crossing_step (since := "2026-12-23"), reducible]
alias CatQuantumGroupPathData.crossing_step := CommutingValuesPathData.crossing_step
@[deprecated CommutingValuesPathData.selfLoop_rweq (since := "2026-12-23"), reducible]
alias CatQuantumGroupPathData.nilHecke_rweq := CommutingValuesPathData.selfLoop_rweq
@[deprecated CommutingValuesPathData.selfLoop_step (since := "2026-12-23"), reducible]
alias CatQuantumGroupPathData.nilHecke_step := CommutingValuesPathData.selfLoop_step
@[deprecated CommutingValuesPathData.feToEfPath (since := "2026-12-23"), reducible]
alias CatQuantumGroupPathData.unitCounitTrianglePath := CommutingValuesPathData.feToEfPath
@[deprecated CommutingValuesPathData.feToEf_rweq (since := "2026-12-23"), reducible]
alias CatQuantumGroupPathData.unitCounitTriangle_rweq := CommutingValuesPathData.feToEf_rweq
@[deprecated CommutingValuesPathData.feToEf_cancel_rweq (since := "2026-12-23"), reducible]
alias CatQuantumGroupPathData.unitCounit_cancel_rweq := CommutingValuesPathData.feToEf_cancel_rweq

@[deprecated CommutingValuesPathData.selfLoop_rweq (since := "2026-12-23"), reducible]
alias CommutingValuesPathData.nilHecke_rweq := CommutingValuesPathData.selfLoop_rweq
@[deprecated CommutingValuesPathData.selfLoop_step (since := "2026-12-23"), reducible]
alias CommutingValuesPathData.nilHecke_step := CommutingValuesPathData.selfLoop_step
@[deprecated CommutingValuesPathData.feToEfPath (since := "2026-12-23"), reducible]
alias CommutingValuesPathData.unitCounitTrianglePath := CommutingValuesPathData.feToEfPath
@[deprecated CommutingValuesPathData.feToEf_rweq (since := "2026-12-23"), reducible]
alias CommutingValuesPathData.unitCounitTriangle_rweq := CommutingValuesPathData.feToEf_rweq
@[deprecated CommutingValuesPathData.feToEf_cancel_rweq (since := "2026-12-23"), reducible]
alias CommutingValuesPathData.unitCounit_cancel_rweq := CommutingValuesPathData.feToEf_cancel_rweq

@[deprecated trivialCommutingValuesPathData (since := "2026-12-23"), reducible]
alias trivialCatQuantumGroupPathData := trivialCommutingValuesPathData

/-! ## Actions on isomorphism classes -/

/-- The equations of a categorical action of quantum `sl₂` on isomorphism classes of objects, with
direct sum as addition. Every object is in exactly one way a finite sum of objects that have a
weight; `e` raises the weight by 2 and `f` lowers it by 2. The number of additional summands in the
two relations is the weight, up to its sign. That powers of `e` and `f` send each object to zero,
which is usually part of the definition, isn't required. -/
structure SlTwoActionPathData (Obj : Type u) [AddCommMonoid Obj] where
  HasWeight : Obj → Int → Prop
  /-- The grading shift by an integer. -/
  shift : Int → Obj →+ Obj
  e : Obj →+ Obj
  f : Obj →+ Obj
  shiftZeroPath : ∀ X, Path (shift 0 X) X
  shiftAddPath : ∀ i j X, Path (shift i (shift j X)) (shift (i + j) X)
  eShiftPath : ∀ i X, Path (e (shift i X)) (shift i (e X))
  fShiftPath : ∀ i X, Path (f (shift i X)) (shift i (f X))
  weight_zero : ∀ n, HasWeight 0 n
  weight_add : ∀ {X Y n}, HasWeight X n → HasWeight Y n → HasWeight (X + Y) n
  weight_shift : ∀ (i : Int) {X n}, HasWeight X n → HasWeight (shift i X) n
  /-- Every object is in exactly one way a finite sum of objects that have a weight. -/
  decompose : ∀ X : Obj, ∃! s : Int →₀ Obj, (∀ n, HasWeight (s n) n) ∧ (s.sum fun _ Y => Y) = X
  e_weight : ∀ {X n}, HasWeight X n → HasWeight (e X) (n + 2)
  f_weight : ∀ {X n}, HasWeight X n → HasWeight (f X) (n - 2)
  /-- `E F ≅ F E ⊕ Id^[n]` for weights `n ≥ 0`. -/
  efPath : ∀ (n : Nat) {X}, HasWeight X n →
    Path (e (f X)) (f (e X) + ∑ i ∈ Finset.range n, shift (n - 1 - 2 * i) X)
  /-- `F E ≅ E F ⊕ Id^[n]` for weights `-n ≤ 0`. -/
  fePath : ∀ (n : Nat) {X}, HasWeight X (-n) →
    Path (f (e X)) (e (f X) + ∑ i ∈ Finset.range n, shift (n - 1 - 2 * i) X)

/-- On an object of weight 0 the two composites agree. -/
noncomputable def SlTwoActionPathData.weightZeroPath {Obj : Type u} [AddCommMonoid Obj]
    (S : SlTwoActionPathData Obj) {X : Obj} (h : S.HasWeight X 0) : Path (S.e (S.f X)) (S.f (S.e X)) :=
  Path.trans (S.efPath 0 h) (Path.stepChain (by rw [Finset.sum_range_zero, add_zero]))

/-- Only the zero object has two different weights. -/
theorem SlTwoActionPathData.eq_zero_of_hasWeight {Obj : Type u} [AddCommMonoid Obj]
    (S : SlTwoActionPathData Obj) {X : Obj} {m n : Int} (hm : S.HasWeight X m)
    (hn : S.HasWeight X n) (h : m ≠ n) : X = 0 := by
  classical
  have key : ∀ k : Int, S.HasWeight X k → (∀ l, S.HasWeight (Finsupp.single k X l) l) ∧
      ((Finsupp.single k X).sum fun _ Y => Y) = X := fun k hk =>
    ⟨fun l => by
      by_cases e : k = l
      · subst e
        rwa [Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne (Ne.symm e)]
        exact S.weight_zero l, Finsupp.sum_single_index rfl⟩
  have h1 := DFunLike.congr_fun ((S.decompose X).unique (key m hm) (key n hn)) m
  rwa [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h] at h1

section Adjoint

/-- The rank of a graded free module in each degree. -/
abbrev GradedRank : Type := Int → Nat

/-- The shift of a graded module. -/
def rankShift (i : Int) : GradedRank →+ GradedRank where
  toFun := fun g k => g (k - i)
  map_zero' := rfl
  map_add' := fun _ _ => rfl

/-- The sum of the shifts by 1 and by -1, which is multiplication by `[2]`. -/
def rankDouble : GradedRank →+ GradedRank := rankShift 1 + rankShift (-1)

theorem rankShift_double (i : Int) (g : GradedRank) :
    rankDouble (rankShift i g) = rankShift i (rankDouble g) := by
  funext k
  show g (k - 1 - i) + g (k - -1 - i) = g (k - i - 1) + g (k - i - -1)
  rw [show k - 1 - i = k - i - 1 by omega, show k - -1 - i = k - i - -1 by omega]

/-- The component of weight `n`. -/
def adjointComponent (n : Int) :
    GradedRank × GradedRank × GradedRank →+ GradedRank × GradedRank × GradedRank where
  toFun := fun X => (if n = 2 then X.1 else 0, if n = 0 then X.2.1 else 0,
    if n = -2 then X.2.2 else 0)
  map_zero' := Prod.ext (ite_self _) (Prod.ext (ite_self _) (ite_self _))
  map_add' := fun X Y => by
    have h : ∀ (p : Prop) [Decidable p] (a b : GradedRank),
        (if p then a + b else 0) = (if p then a else 0) + if p then b else 0 := fun p _ a b => by
      by_cases hp : p
      · rw [if_pos hp, if_pos hp, if_pos hp]
      · rw [if_neg hp, if_neg hp, if_neg hp, add_zero]
    exact Prod.ext (h _ _ _) (Prod.ext (h _ _ _) (h _ _ _))

/-- The components of an object are the only way to write it as a sum of objects that have a
weight. -/
theorem adjoint_decompose (X : GradedRank × GradedRank × GradedRank) :
    ∃! s : Int →₀ GradedRank × GradedRank × GradedRank,
      (∀ n, (n ≠ 2 → (s n).1 = 0) ∧ (n ≠ 0 → (s n).2.1 = 0) ∧ (n ≠ -2 → (s n).2.2 = 0)) ∧
        (s.sum fun _ Y => Y) = X := by
  classical
  let s : Int →₀ GradedRank × GradedRank × GradedRank :=
    Finsupp.onFinset {2, 0, -2} (fun n => adjointComponent n X) (by
      intro n hn
      by_contra h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      exact hn (Prod.ext (if_neg h.1) (Prod.ext (if_neg h.2.1) (if_neg h.2.2))))
  refine ⟨s, ⟨fun n => ⟨fun h => if_neg h, fun h => if_neg h, fun h => if_neg h⟩, ?_⟩, ?_⟩
  · show (s.sum fun _ Y => Y) = X
    rw [Finsupp.onFinset_sum _ fun _ => rfl, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    exact Prod.ext (add_zero X.1) (Prod.ext ((zero_add _).trans (add_zero X.2.1))
      ((zero_add _).trans (zero_add X.2.2)))
  · rintro t ⟨ht, rfl⟩
    refine Finsupp.ext fun n => ?_
    show t n = adjointComponent n (t.sum fun _ Y => Y)
    rw [Finsupp.sum, map_sum, Finset.sum_eq_single n]
    · refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show (t n).1 = if n = 2 then (t n).1 else 0
        split
        · rfl
        · exact (ht n).1 ‹_›
      · show (t n).2.1 = if n = 0 then (t n).2.1 else 0
        split
        · rfl
        · exact (ht n).2.1 ‹_›
      · show (t n).2.2 = if n = -2 then (t n).2.2 else 0
        split
        · rfl
        · exact (ht n).2.2 ‹_›
    · intro m _ hm
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show (if n = 2 then (t m).1 else 0) = 0
        split
        · exact (ht m).1 (by omega)
        · rfl
      · show (if n = 0 then (t m).2.1 else 0) = 0
        split
        · exact (ht m).2.1 (by omega)
        · rfl
      · show (if n = -2 then (t m).2.2 else 0) = 0
        split
        · exact (ht m).2.2 (by omega)
        · rfl
    · intro h
      rw [Finsupp.notMem_support_iff.1 h, map_zero]

/-- The categorified adjoint representation of quantum `sl₂`, in graded ranks. The components are
those of the weights 2, 0 and -2. The map `E` doubles the rank from weight 0 to weight 2 and keeps
it from weight -2 to weight 0, and `F` does the same in the other direction. This is the pattern of
graded modules over the cohomology rings of a point, a projective line and a point, with
restriction and induction as functors. -/
noncomputable def adjointAction : SlTwoActionPathData (GradedRank × GradedRank × GradedRank) where
  HasWeight := fun X n => (n ≠ 2 → X.1 = 0) ∧ (n ≠ 0 → X.2.1 = 0) ∧ (n ≠ -2 → X.2.2 = 0)
  shift := fun i => (rankShift i).prodMap ((rankShift i).prodMap (rankShift i))
  e :=
    { toFun := fun X => (rankDouble X.2.1, X.2.2, 0)
      map_zero' := Prod.ext (map_zero rankDouble) rfl
      map_add' := fun X Y => Prod.ext (map_add rankDouble _ _) (Prod.ext rfl (add_zero _).symm) }
  f :=
    { toFun := fun X => (0, X.1, rankDouble X.2.1)
      map_zero' := Prod.ext rfl (Prod.ext rfl (map_zero rankDouble))
      map_add' := fun X Y => Prod.ext (add_zero _).symm (Prod.ext rfl (map_add rankDouble _ _)) }
  shiftZeroPath := fun X => Path.stepChain (by
    have h : ∀ g : GradedRank, rankShift 0 g = g := fun g => funext fun k =>
      _root_.congrArg g (Int.sub_zero k)
    exact Prod.ext (h _) (Prod.ext (h _) (h _)))
  shiftAddPath := fun i j X => Path.stepChain (by
    have h : ∀ g : GradedRank, rankShift i (rankShift j g) = rankShift (i + j) g := fun g =>
      funext fun k => _root_.congrArg g (by omega)
    exact Prod.ext (h _) (Prod.ext (h _) (h _)))
  eShiftPath := fun i X => Path.stepChain
    (Prod.ext (rankShift_double i _) (Prod.ext rfl (map_zero (rankShift i)).symm))
  fShiftPath := fun i X => Path.stepChain
    (Prod.ext (map_zero (rankShift i)).symm (Prod.ext rfl (rankShift_double i _)))
  weight_zero := fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  weight_add := fun {X Y n} hX hY =>
    ⟨fun h => by
      show X.1 + Y.1 = 0
      rw [hX.1 h, hY.1 h, add_zero], fun h => by
      show X.2.1 + Y.2.1 = 0
      rw [hX.2.1 h, hY.2.1 h, add_zero], fun h => by
      show X.2.2 + Y.2.2 = 0
      rw [hX.2.2 h, hY.2.2 h, add_zero]⟩
  weight_shift := fun i {X n} hX =>
    ⟨fun h => by
      show rankShift i X.1 = 0
      rw [hX.1 h, map_zero], fun h => by
      show rankShift i X.2.1 = 0
      rw [hX.2.1 h, map_zero], fun h => by
      show rankShift i X.2.2 = 0
      rw [hX.2.2 h, map_zero]⟩
  decompose := adjoint_decompose
  e_weight := fun {X n} h => ⟨fun hn => by
      show rankDouble X.2.1 = 0
      rw [h.2.1 (by omega), map_zero], fun hn => h.2.2 (by omega), fun _ => rfl⟩
  f_weight := fun {X n} h => ⟨fun _ => rfl, fun hn => h.1 (by omega), fun hn => by
      show rankDouble X.2.1 = 0
      rw [h.2.1 (by omega), map_zero]⟩
  efPath := fun n X h => Path.stepChain (by
    obtain ⟨a, b, c⟩ := X
    obtain ⟨h1, h2, h3⟩ := h
    obtain rfl : c = 0 := h3 (by omega)
    show (rankDouble a, rankDouble b, (0 : GradedRank)) =
      ((0 : GradedRank), rankDouble b, rankDouble 0) + _
    by_cases hn : n = 2
    · subst hn
      obtain rfl : b = 0 := h2 (by decide)
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [map_zero]
      exact Prod.ext (zero_add (rankDouble a)).symm rfl
    · obtain rfl : a = 0 := h1 (by omega)
      by_cases h0 : n = 0
      · subst h0
        rw [Finset.sum_range_zero, add_zero, map_zero]
      · obtain rfl : b = 0 := h2 (by omega)
        refine Eq.trans ?_ (_root_.congrArg (_ + ·) (Finset.sum_eq_zero fun i _ =>
          Prod.ext (map_zero _) (Prod.ext (map_zero _) (map_zero _)))).symm
        rw [map_zero, add_zero])
  fePath := fun n X h => Path.stepChain (by
    obtain ⟨a, b, c⟩ := X
    obtain ⟨h1, h2, h3⟩ := h
    obtain rfl : a = 0 := h1 (by omega)
    show ((0 : GradedRank), rankDouble b, rankDouble c) =
      (rankDouble 0, rankDouble b, (0 : GradedRank)) + _
    by_cases hn : n = 2
    · subst hn
      obtain rfl : b = 0 := h2 (by decide)
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [map_zero]
      exact Prod.ext rfl (Prod.ext rfl (zero_add (rankDouble c)).symm)
    · obtain rfl : c = 0 := h3 (by omega)
      by_cases h0 : n = 0
      · subst h0
        rw [Finset.sum_range_zero, add_zero, map_zero]
      · obtain rfl : b = 0 := h2 (by omega)
        refine Eq.trans ?_ (_root_.congrArg (_ + ·) (Finset.sum_eq_zero fun i _ =>
          Prod.ext (map_zero _) (Prod.ext (map_zero _) (map_zero _)))).symm
        rw [map_zero, add_zero])

/-- The maps `E` and `F` don't commute on objects of weight 2: for a module of rank 1 in degree 0,
`E F` has rank 1 in degree 1, and `F E` is zero. -/
theorem adjointAction_not_commuting :
    let X : GradedRank × GradedRank × GradedRank := (fun k => if k = 0 then 1 else 0, 0, 0)
    adjointAction.HasWeight X 2 ∧ adjointAction.e (adjointAction.f X) ≠
      adjointAction.f (adjointAction.e X) := by
  intro X
  refine ⟨⟨fun h => absurd rfl h, fun _ => rfl, fun _ => rfl⟩, fun h => ?_⟩
  have h1 := congrFun (_root_.congrArg Prod.fst h) 1
  have h2 : (1 : Nat) = 0 := h1
  exact absurd h2 (by decide)

end Adjoint

/-! ## The nilHecke relations -/

/-- The relations of the nilHecke algebra on two strands: the dots `x₁`, `x₂` commute, the crossing
`τ` has square zero, and moving a dot through the crossing gives an additional term 1. The braid
relation needs three strands and isn't recorded. -/
structure NilHeckePathData (R : Type u) [Ring R] where
  x₁ : R
  x₂ : R
  τ : R
  dotPath : Path (x₁ * x₂) (x₂ * x₁)
  squarePath : Path (τ * τ) 0
  slideLeftPath : Path (τ * x₁) (x₂ * τ + 1)
  slideRightPath : Path (x₁ * τ) (τ * x₂ + 1)

/-- The element `x₁ τ` is idempotent. -/
noncomputable def NilHeckePathData.idempotentPath {R : Type u} [Ring R] (H : NilHeckePathData R) :
    Path (H.x₁ * H.τ * (H.x₁ * H.τ)) (H.x₁ * H.τ) :=
  Path.stepChain (by
    have h1 : H.x₁ * H.τ * (H.x₁ * H.τ) = H.x₁ * (H.τ * H.x₁) * H.τ := by noncomm_ring
    have h2 : H.x₁ * (H.x₂ * H.τ + 1) * H.τ = H.x₁ * H.x₂ * (H.τ * H.τ) + H.x₁ * H.τ := by
      noncomm_ring
    rw [h1, H.slideLeftPath.toEq, h2, H.squarePath.toEq, mul_zero, zero_add])

theorem matrix_two_ext {A B : Matrix (Fin 2) (Fin 2) Int} (h₁ : A 0 0 = B 0 0) (h₂ : A 0 1 = B 0 1)
    (h₃ : A 1 0 = B 1 0) (h₄ : A 1 1 = B 1 1) : A = B :=
  Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨h₁, h₂⟩, Fin.forall_fin_two.2 ⟨h₃, h₄⟩⟩)

/-- The relations hold for integer matrices with `x₁ = e₀₁`, `x₂ = -e₀₁` and `τ = e₁₀`. This is the
action on the cohomology of the projective line, where `τ` lowers the degree. -/
noncomputable def matrixNilHecke : NilHeckePathData (Matrix (Fin 2) (Fin 2) Int) where
  x₁ := Matrix.of ![![0, 1], ![0, 0]]
  x₂ := Matrix.of ![![0, -1], ![0, 0]]
  τ := Matrix.of ![![0, 0], ![1, 0]]
  dotPath := Path.stepChain (matrix_two_ext rfl rfl rfl rfl)
  squarePath := Path.stepChain (matrix_two_ext rfl rfl rfl rfl)
  slideLeftPath := Path.stepChain (matrix_two_ext rfl rfl rfl rfl)
  slideRightPath := Path.stepChain (matrix_two_ext rfl rfl rfl rfl)

/-- The additional term can't be left out: in a ring where `1 ≠ 0`, the crossing doesn't satisfy
`τ x₁ = x₂ τ`. -/
theorem NilHeckePathData.no_free_slide {R : Type u} [Ring R] [Nontrivial R]
    (H : NilHeckePathData R) : H.τ * H.x₁ ≠ H.x₂ * H.τ := by
  rw [H.slideLeftPath.toEq]
  exact fun h => one_ne_zero (add_eq_left.1 h)

end CategorifiedQuantumGroupPaths
end Categorification
end ComputationalPaths
