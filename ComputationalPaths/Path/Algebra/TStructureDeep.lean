/-
# Truncation data, hearts and perversity functions for integer tables

Records about the integer tables of `DerivedCategoriesDeep`, with their equations as
computational paths: truncation operations that are idempotent, objects in both classes
and the maps between them, perversity functions with `p ↦ t - p` as an involution
(`dual_dual_perversity`), Goresky–MacPherson perversities, and records for matching `le0`
predicates (`MatchingLe0Truncations`), gluing maps (`GluingMapData`), shifted truncation
entries (`shiftedTruncEntry`), weight truncation data (`WeightTruncationData`),
cohomological functors and summand decomposition data (`SummandDecompositionData`).
The records don't have the laws of the notions they are close to, and no theorem about
t-structures, recollements, weight structures, intersection cohomology, perverse sheaves,
or the BBD decomposition theorem is proved here. -/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Algebra.DerivedCategoriesDeep

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace TStructureDeep

open ComputationalPaths.Path
open ComputationalPaths.Path.Algebra.DerivedCategoriesDeep

/-! ## §1. Truncation data with idempotent truncations -/

/-- `TruncationData` with idempotent truncations and a chain map between the two ways to
compose them. As in `TruncationData`, the laws of a t-structure aren't required. -/
structure TruncationDataExt extends TruncationData where
  /-- A chain map between the two composites. -/
  truncCompose : (C : IntegerTableComplex) →
    IntegerTableMap (truncLE (truncGE C)) (truncGE (truncLE C))
  /-- Double truncation is idempotent -/
  truncLE_idem : (C : IntegerTableComplex) → Path (truncLE (truncLE C)) (truncLE C)
  truncGE_idem : (C : IntegerTableComplex) → Path (truncGE (truncGE C)) (truncGE C)

/-- Path witnessing idempotency of τ≤0. -/
noncomputable def truncLEIdempPath (T : TruncationDataExt) (C : IntegerTableComplex) :
    Path (T.truncLE (T.truncLE C)) (T.truncLE C) :=
  T.truncLE_idem C

theorem truncLEIdempPath_toEq (T : TruncationDataExt) (C : IntegerTableComplex) :
    (truncLEIdempPath T C).toEq = (T.truncLE_idem C).toEq := by
  simp

/-- Path witnessing idempotency of τ≥0. -/
noncomputable def truncGEIdempPath (T : TruncationDataExt) (C : IntegerTableComplex) :
    Path (T.truncGE (T.truncGE C)) (T.truncGE C) :=
  T.truncGE_idem C

/-- Loop formed by double idempotency. -/
noncomputable def truncLEIdempLoop (T : TruncationDataExt) (C : IntegerTableComplex) :
    Path (T.truncLE C) (T.truncLE C) :=
  Path.trans (Path.symm (truncLEIdempPath T C)) (truncLEIdempPath T C)

theorem truncLEIdempLoop_toEq (T : TruncationDataExt) (C : IntegerTableComplex) :
    (truncLEIdempLoop T C).toEq = rfl := by
  simp

noncomputable def truncGEIdempLoop (T : TruncationDataExt) (C : IntegerTableComplex) :
    Path (T.truncGE C) (T.truncGE C) :=
  Path.trans (Path.symm (truncGEIdempPath T C)) (truncGEIdempPath T C)

theorem truncGEIdempLoop_toEq (T : TruncationDataExt) (C : IntegerTableComplex) :
    (truncGEIdempLoop T C).toEq = rfl := by
  simp

/-- Triple truncation reduces to single. -/
noncomputable def tripleTruncLE (T : TruncationDataExt) (C : IntegerTableComplex) :
    Path (T.truncLE (T.truncLE (T.truncLE C))) (T.truncLE C) :=
  Path.trans (congrArg T.truncLE (T.truncLE_idem C)) (T.truncLE_idem C)

theorem tripleTruncLE_toEq (T : TruncationDataExt) (C : IntegerTableComplex) :
    (tripleTruncLE T C).toEq =
      (((congrArg T.truncLE (T.truncLE_idem C)).toEq).trans (T.truncLE_idem C).toEq) := by
  simp

noncomputable def tripleTruncGE (T : TruncationDataExt) (C : IntegerTableComplex) :
    Path (T.truncGE (T.truncGE (T.truncGE C))) (T.truncGE C) :=
  Path.trans (congrArg T.truncGE (T.truncGE_idem C)) (T.truncGE_idem C)

/-! ## §2. Heart objects and morphisms -/

/-- Enhanced heart object with path witnesses to membership. -/
structure HeartObjExt (T : TruncationDataExt) where
  obj : IntegerTableComplex
  inLe : T.le0 obj
  inGe : T.ge0 obj
  truncLE_fix : Path (T.truncLE obj) obj
  truncGE_fix : Path (T.truncGE obj) obj

/-- A heart morphism is a chain map between heart objects. -/
structure HeartMorphism (T : TruncationDataExt) (H₁ H₂ : HeartObjExt T) where
  map : IntegerTableMap H₁.obj H₂.obj

/-- Identity heart morphism. -/
@[simp] noncomputable def idHeartMorphism (T : TruncationDataExt) (H : HeartObjExt T) :
    HeartMorphism T H H where
  map := idMap H.obj

/-- Composition of heart morphisms. -/
@[simp] noncomputable def compHeartMorphism {T : TruncationDataExt}
    {H₁ H₂ H₃ : HeartObjExt T}
    (f : HeartMorphism T H₁ H₂) (g : HeartMorphism T H₂ H₃) :
    HeartMorphism T H₁ H₃ where
  map := compMap f.map g.map

theorem idHeartMorphism_component (T : TruncationDataExt) (H : HeartObjExt T) (n x : Int) :
    (idHeartMorphism T H).map.component n x = x := rfl

theorem compHeartMorphism_component {T : TruncationDataExt}
    {H₁ H₂ H₃ : HeartObjExt T}
    (f : HeartMorphism T H₁ H₂) (g : HeartMorphism T H₂ H₃) (n x : Int) :
    (compHeartMorphism f g).map.component n x =
      g.map.component n (f.map.component n x) := rfl

theorem comp_id_left_heart {T : TruncationDataExt}
    {H₁ H₂ : HeartObjExt T} (f : HeartMorphism T H₁ H₂) (n x : Int) :
    (compHeartMorphism (idHeartMorphism T H₁) f).map.component n x =
      f.map.component n x := by simp

theorem comp_id_right_heart {T : TruncationDataExt}
    {H₁ H₂ : HeartObjExt T} (f : HeartMorphism T H₁ H₂) (n x : Int) :
    (compHeartMorphism f (idHeartMorphism T H₂)).map.component n x =
      f.map.component n x := by simp

theorem comp_assoc_heart {T : TruncationDataExt}
    {H₁ H₂ H₃ H₄ : HeartObjExt T}
    (f : HeartMorphism T H₁ H₂)
    (g : HeartMorphism T H₂ H₃)
    (h : HeartMorphism T H₃ H₄) (n x : Int) :
    (compHeartMorphism (compHeartMorphism f g) h).map.component n x =
      (compHeartMorphism f (compHeartMorphism g h)).map.component n x := by simp

/-- Zero heart morphism. -/
@[simp] noncomputable def zeroHeartMorphism (T : TruncationDataExt)
    (H₁ H₂ : HeartObjExt T) : HeartMorphism T H₁ H₂ where
  map := zeroMap H₁.obj H₂.obj

theorem zeroHeartMorphism_component (T : TruncationDataExt)
    (H₁ H₂ : HeartObjExt T) (n x : Int) :
    (zeroHeartMorphism T H₁ H₂).map.component n x = 0 := rfl

theorem comp_zero_left_heart {T : TruncationDataExt}
    {H₁ H₂ H₃ : HeartObjExt T}
    (g : HeartMorphism T H₂ H₃) (n x : Int) :
    (compHeartMorphism (zeroHeartMorphism T H₁ H₂) g).map.component n x =
      g.map.component n 0 := by simp

theorem comp_zero_right_heart {T : TruncationDataExt}
    {H₁ H₂ H₃ : HeartObjExt T}
    (f : HeartMorphism T H₁ H₂) (n x : Int) :
    (compHeartMorphism f (zeroHeartMorphism T H₂ H₃)).map.component n x = 0 := by simp

/-! ## §3. Matching `le0` truncation data -/

/-- Two `TruncationDataExt` with equivalent `le0` predicates. These are not adjacent t-structures. -/
structure MatchingLe0Truncations where
  T₁ : TruncationDataExt
  T₂ : TruncationDataExt
  heartEquiv : (C : IntegerTableComplex) → T₁.le0 C ↔ T₂.le0 C

theorem matchingLe0_forward (A : MatchingLe0Truncations) (C : IntegerTableComplex)
    (h : A.T₁.le0 C) : A.T₂.le0 C :=
  (A.heartEquiv C).mp h

theorem matchingLe0_backward (A : MatchingLe0Truncations) (C : IntegerTableComplex)
    (h : A.T₂.le0 C) : A.T₁.le0 C :=
  (A.heartEquiv C).mpr h

/-- A `TruncationDataExt` matches itself. -/
@[simp] noncomputable def selfMatchingLe0 (T : TruncationDataExt) : MatchingLe0Truncations where
  T₁ := T
  T₂ := T
  heartEquiv := fun _ => Iff.rfl

theorem selfMatchingLe0_forward (T : TruncationDataExt) (C : IntegerTableComplex) (h : T.le0 C) :
    matchingLe0_forward (selfMatchingLe0 T) C h = h := rfl

theorem selfMatchingLe0_backward (T : TruncationDataExt) (C : IntegerTableComplex) (h : T.le0 C) :
    matchingLe0_backward (selfMatchingLe0 T) C h = h := rfl

/-! ## §4. Gluing map data -/

/-- Four operations on `IntegerTableComplex` and two maps, without adjunction or gluing laws.
This is not a recollement. -/
structure GluingMapData (S : ShiftData) where
  /-- Operation representing the open part. -/
  D_open : IntegerTableComplex → IntegerTableComplex
  /-- Operation representing the closed part. -/
  D_closed : IntegerTableComplex → IntegerTableComplex
  /-- Operation named `i_star`. -/
  i_star : IntegerTableComplex → IntegerTableComplex
  /-- Operation named `j_shriek`. -/
  j_shriek : IntegerTableComplex → IntegerTableComplex
  /-- Map from `C` to `i_star (D_closed C)`, without adjunction laws. -/
  adj_unit : (C : IntegerTableComplex) → IntegerTableMap C (i_star (D_closed C))
  /-- Map from `j_shriek (D_open C)` to `C`, without adjunction laws. -/
  adj_counit : (C : IntegerTableComplex) → IntegerTableMap (j_shriek (D_open C)) C

/-! ## §5. Extended perverse sheaf theory -/

/-- Middle perversity function. -/
@[simp] noncomputable def middlePerversity : Perversity :=
  fun n => -(Int.ofNat n / 2)

/-- Top perversity function. -/
@[simp] noncomputable def topPerversity : Perversity :=
  fun n => -(Int.ofNat n) + 1

/-- Zero perversity. -/
@[simp] noncomputable def zeroPerversity : Perversity :=
  fun _ => 0

theorem middlePerversity_zero : middlePerversity 0 = 0 := by
  simp [middlePerversity]

theorem zeroPerversity_const (n : Nat) : zeroPerversity n = 0 := rfl

/-- Dual perversity: p̄ + q̄ = t̄ (top perversity). -/
@[simp] noncomputable def dualPerversity (p : Perversity) : Perversity :=
  fun n => topPerversity n - p n

theorem dual_dual_perversity (p : Perversity) (n : Nat) :
    dualPerversity (dualPerversity p) n = p n := by
  show topPerversity n - (topPerversity n - p n) = p n
  omega

/-- Path witnessing dual involution. -/
noncomputable def dualDualPath (p : Perversity) (n : Nat) :
    Path (dualPerversity (dualPerversity p) n) (p n) :=
  Path.stepChain (dual_dual_perversity p n)

theorem dualDualPath_toEq (p : Perversity) (n : Nat) :
    (dualDualPath p n).toEq = dual_dual_perversity p n := by
  simp

/-! ### The perversities of Goresky and MacPherson

Goresky and MacPherson ("Intersection homology theory", 1980) call a function `p` of the
codimension `k ≥ 2` a perversity if `p 2 = 0` and `p k ≤ p (k + 1) ≤ p k + 1`.  Here the
argument is `n = k - 2`.  The zero, top and two middle perversities satisfy the conditions, and
the complement of a function satisfies them exactly if the function does
(`gmDual_isGMPerversity_iff`).

The convention differs from the one of `middlePerversity`, `topPerversity` and
`dualPerversity` above.  `topPerversity` starts at 1 and decreases, `middlePerversity` is minus
the function `gmMiddle` below (`middlePerversity_not_isGMPerversity`), and `dualPerversity` takes
no perversity in this sense to another one (`dualPerversity_not_isGMPerversity`). -/

/-- The conditions of Goresky and MacPherson, for a function of the codimension minus 2. -/
structure IsGMPerversity (p : Perversity) : Prop where
  /-- The value in codimension 2 is zero. -/
  zero : p 0 = 0
  /-- The function doesn't decrease. -/
  mono : ∀ n, p n ≤ p (n + 1)
  /-- It grows by at most 1. -/
  step : ∀ n, p (n + 1) ≤ p n + 1

/-- Such a function lies between the zero perversity and the top perversity `n`. -/
theorem IsGMPerversity.bounds {p : Perversity} (h : IsGMPerversity p) (n : Nat) :
    0 ≤ p n ∧ p n ≤ (n : Int) := by
  induction n with
  | zero => rw [h.zero]; exact ⟨Int.le_refl 0, Int.le_refl 0⟩
  | succ n ih =>
    have h1 := h.mono n
    have h2 := h.step n
    omega

/-- The top perversity `k - 2` in codimension `k`. -/
def gmTop : Perversity := fun n => (n : Int)

/-- The lower middle perversity, `(k - 2) / 2` rounded down in codimension `k`. -/
def gmMiddle : Perversity := fun n => (n : Int) / 2

/-- The upper middle perversity, `(k - 2) / 2` rounded up in codimension `k`. -/
def gmUpperMiddle : Perversity := fun n => ((n : Int) + 1) / 2

/-- The complementary perversity: the top perversity minus `p`. -/
def gmDual (p : Perversity) : Perversity := fun n => gmTop n - p n

theorem zeroPerversity_isGMPerversity : IsGMPerversity zeroPerversity where
  zero := rfl
  mono := fun _ => Int.le_refl 0
  step := fun _ => Int.le_of_lt Int.zero_lt_one

theorem gmMiddle_isGMPerversity : IsGMPerversity gmMiddle where
  zero := rfl
  mono := fun n => by unfold gmMiddle; omega
  step := fun n => by unfold gmMiddle; omega

/-- Taking the complement twice gives the perversity back. -/
noncomputable def gmDual_gmDual (p : Perversity) : Path (gmDual (gmDual p)) p :=
  Path.stepChain (funext fun n => by unfold gmDual; omega)

/-- The complement of a perversity in the sense of Goresky and MacPherson is one. -/
theorem IsGMPerversity.gmDual {p : Perversity} (h : IsGMPerversity p) :
    IsGMPerversity (gmDual p) where
  zero := by
    show (0 : Int) - p 0 = 0
    rw [h.zero]; rfl
  mono := fun n => by
    have h1 := h.step n
    show (n : Int) - p n ≤ ((n + 1 : Nat) : Int) - p (n + 1)
    omega
  step := fun n => by
    have h1 := h.mono n
    show ((n + 1 : Nat) : Int) - p (n + 1) ≤ (n : Int) - p n + 1
    omega

/-- And only of such a perversity. -/
theorem gmDual_isGMPerversity_iff (p : Perversity) :
    IsGMPerversity (gmDual p) ↔ IsGMPerversity p := by
  refine ⟨fun h => ?_, IsGMPerversity.gmDual⟩
  have h1 := h.gmDual
  rwa [(gmDual_gmDual p).toEq] at h1

/-- The complement of the zero perversity is the top perversity. -/
noncomputable def gmDual_zero : Path (gmDual zeroPerversity) gmTop :=
  Path.stepChain (funext fun n => Int.sub_zero (n : Int))

theorem gmTop_isGMPerversity : IsGMPerversity gmTop :=
  gmDual_zero.toEq ▸ zeroPerversity_isGMPerversity.gmDual

/-- The complement of the lower middle perversity is the upper middle perversity. -/
noncomputable def gmDual_gmMiddle : Path (gmDual gmMiddle) gmUpperMiddle :=
  Path.stepChain (funext fun n => by unfold gmDual gmTop gmMiddle gmUpperMiddle; omega)

theorem gmUpperMiddle_isGMPerversity : IsGMPerversity gmUpperMiddle :=
  gmDual_gmMiddle.toEq ▸ gmMiddle_isGMPerversity.gmDual

/-- The lower middle perversity is its own complement in the even codimensions and in no
other. -/
theorem gmDual_gmMiddle_eq_iff (n : Nat) : gmDual gmMiddle n = gmMiddle n ↔ n % 2 = 0 := by
  unfold gmDual gmTop gmMiddle
  omega

/-- The perversity `middlePerversity` of this file is minus the lower middle perversity. -/
theorem middlePerversity_eq_neg (n : Nat) : middlePerversity n = -gmMiddle n := rfl

/-- It isn't a perversity in the sense of Goresky and MacPherson, because it decreases. -/
theorem middlePerversity_not_isGMPerversity : ¬ IsGMPerversity middlePerversity := by
  intro h
  exact absurd (h.mono 1) (by decide)

/-- `dualPerversity` never gives such a perversity from another one: its value at 0 is 1. -/
theorem dualPerversity_not_isGMPerversity {p : Perversity} (h : IsGMPerversity p) :
    ¬ IsGMPerversity (dualPerversity p) := by
  intro h1
  have h2 : (0 : Int) + 1 - p 0 = 0 := h1.zero
  rw [h.zero] at h2
  exact absurd h2 (by decide)

/-! ### The loop of the double dual, and objects with a perversity -/

/-- Round trip: dual-dual is identity path. -/
noncomputable def dualDualLoop (p : Perversity) (n : Nat) :
    Path (p n) (p n) :=
  Path.trans (Path.symm (dualDualPath p n)) (dualDualPath p n)

theorem dualDualLoop_toEq (p : Perversity) (n : Nat) :
    (dualDualLoop p n).toEq = rfl := by
  simp

/-- An object of the heart with a function `Nat → Int` that isn't positive at
`supportDim`. There is no space and no stratification; see `PerverseSheafData`. -/
structure PerverseSheafDataExt (T : TruncationDataExt) where
  heartObj : HeartObjExt T
  perversity : Perversity
  supportDim : Nat
  supportCond : perversity supportDim ≤ 0

/-- Perverse sheaf morphism. -/
structure PerverseMorphism (T : TruncationDataExt)
    (P Q : PerverseSheafDataExt T) where
  underlying : HeartMorphism T P.heartObj Q.heartObj

/-- Identity perverse morphism. -/
@[simp] noncomputable def idPerverseMorphism (T : TruncationDataExt)
    (P : PerverseSheafDataExt T) : PerverseMorphism T P P where
  underlying := idHeartMorphism T P.heartObj

/-- Composition of perverse morphisms. -/
@[simp] noncomputable def compPerverseMorphism {T : TruncationDataExt}
    {P Q R : PerverseSheafDataExt T}
    (f : PerverseMorphism T P Q) (g : PerverseMorphism T Q R) :
    PerverseMorphism T P R where
  underlying := compHeartMorphism f.underlying g.underlying

theorem idPerverseMorphism_component (T : TruncationDataExt)
    (P : PerverseSheafDataExt T) (n x : Int) :
    (idPerverseMorphism T P).underlying.map.component n x = x := rfl

theorem compPerverse_component {T : TruncationDataExt}
    {P Q R : PerverseSheafDataExt T}
    (f : PerverseMorphism T P Q) (g : PerverseMorphism T Q R) (n x : Int) :
    (compPerverseMorphism f g).underlying.map.component n x =
      g.underlying.map.component n (f.underlying.map.component n x) := rfl

theorem comp_id_left_perverse {T : TruncationDataExt}
    {P Q : PerverseSheafDataExt T} (f : PerverseMorphism T P Q) (n x : Int) :
    (compPerverseMorphism (idPerverseMorphism T P) f).underlying.map.component n x =
      f.underlying.map.component n x := by simp

theorem comp_id_right_perverse {T : TruncationDataExt}
    {P Q : PerverseSheafDataExt T} (f : PerverseMorphism T P Q) (n x : Int) :
    (compPerverseMorphism f (idPerverseMorphism T Q)).underlying.map.component n x =
      f.underlying.map.component n x := by simp

theorem comp_assoc_perverse {T : TruncationDataExt}
    {P Q R W : PerverseSheafDataExt T}
    (f : PerverseMorphism T P Q)
    (g : PerverseMorphism T Q R)
    (h : PerverseMorphism T R W) (n x : Int) :
    (compPerverseMorphism (compPerverseMorphism f g) h).underlying.map.component n x =
      (compPerverseMorphism f (compPerverseMorphism g h)).underlying.map.component n x := by simp

/-! ## §6. Shifted truncation entries -/

/-- The `n`-th integer entry of `T.truncLE (T.truncGE C)` plus `p n`. This is not intersection
cohomology. -/
@[simp] noncomputable def shiftedTruncEntry (T : TruncationDataExt)
    (p : Perversity) (C : IntegerTableComplex) (n : Nat) : Int :=
  (T.truncLE (T.truncGE C)).obj (Int.ofNat n) + p n

theorem shiftedTruncEntry_zeroPerversity (T : TruncationDataExt) (C : IntegerTableComplex) (n : Nat) :
    shiftedTruncEntry T zeroPerversity C n =
      (T.truncLE (T.truncGE C)).obj (Int.ofNat n) + 0 := by simp

theorem shiftedTruncEntry_zeroPerversity_eq (T : TruncationDataExt) (C : IntegerTableComplex) (n : Nat) :
    shiftedTruncEntry T zeroPerversity C n =
      (T.truncLE (T.truncGE C)).obj (Int.ofNat n) := by
  simp [shiftedTruncEntry, zeroPerversity]

/-- Path from `shiftedTruncEntry` with `zeroPerversity` to the underlying truncation entry. -/
noncomputable def shiftedTruncEntry_zeroPerversity_path (T : TruncationDataExt) (C : IntegerTableComplex) (n : Nat) :
    Path (shiftedTruncEntry T zeroPerversity C n)
         ((T.truncLE (T.truncGE C)).obj (Int.ofNat n)) :=
  Path.stepChain (shiftedTruncEntry_zeroPerversity_eq T C n)

theorem shiftedTruncEntry_zeroPerversity_path_toEq (T : TruncationDataExt) (C : IntegerTableComplex) (n : Nat) :
    (shiftedTruncEntry_zeroPerversity_path T C n).toEq = shiftedTruncEntry_zeroPerversity_eq T C n := by
  simp

/-- Path relating `shiftedTruncEntry` for `dualPerversity (dualPerversity p)` and for `p`. -/
noncomputable def shiftedTruncEntry_dualDual_path (T : TruncationDataExt) (p : Perversity)
    (C : IntegerTableComplex) (n : Nat) :
    Path (shiftedTruncEntry T (dualPerversity (dualPerversity p)) C n)
         (shiftedTruncEntry T p C n) := by
  simp [shiftedTruncEntry]
  exact Path.stepChain (by omega)

/-! ## §7. Weight truncation data -/

/-- Two predicates on `IntegerTableComplex` and two maps landing in them, without the axioms of a
weight structure. -/
structure WeightTruncationData where
  wLE : IntegerTableComplex → Prop
  wGE : IntegerTableComplex → Prop
  wTruncLE : IntegerTableComplex → IntegerTableComplex
  wTruncGE : IntegerTableComplex → IntegerTableComplex
  wTruncLE_mem : (C : IntegerTableComplex) → wLE (wTruncLE C)
  wTruncGE_mem : (C : IntegerTableComplex) → wGE (wTruncGE C)

/-- An `IntegerTableComplex` satisfying both predicates of `WeightTruncationData`. -/
structure WeightHeartData (W : WeightTruncationData) where
  obj : IntegerTableComplex
  inWLE : W.wLE obj
  inWGE : W.wGE obj

/-! ## §8. Cohomological functors on t-structures -/

/-- A cohomological functor H⁰ : D → Heart(T). -/
structure CohomologicalFunctor (T : TruncationDataExt) where
  H0 : IntegerTableComplex → IntegerTableComplex
  H0_in_le : (C : IntegerTableComplex) → T.le0 (H0 C)
  H0_in_ge : (C : IntegerTableComplex) → T.ge0 (H0 C)
  H0_map : {C D : IntegerTableComplex} → IntegerTableMap C D → IntegerTableMap (H0 C) (H0 D)
  H0_id : (C : IntegerTableComplex) → ∀ n x, (H0_map (idMap C)).component n x = x
  H0_comp : {A B C : IntegerTableComplex} → (f : IntegerTableMap A B) → (g : IntegerTableMap B C) →
    ∀ n x, (H0_map (compMap f g)).component n x =
      (compMap (H0_map f) (H0_map g)).component n x

theorem cohFunctor_id (T : TruncationDataExt) (F : CohomologicalFunctor T)
    (C : IntegerTableComplex) (n x : Int) :
    (F.H0_map (idMap C)).component n x = x :=
  F.H0_id C n x

theorem cohFunctor_comp (T : TruncationDataExt) (F : CohomologicalFunctor T)
    {A B C : IntegerTableComplex} (f : IntegerTableMap A B) (g : IntegerTableMap B C)
    (n x : Int) :
    (F.H0_map (compMap f g)).component n x =
      (compMap (F.H0_map f) (F.H0_map g)).component n x :=
  F.H0_comp f g n x

/-- Path witnessing that H⁰ respects identity. -/
noncomputable def cohFunctorIdPath (T : TruncationDataExt) (F : CohomologicalFunctor T)
    (C : IntegerTableComplex) (n x : Int) :
    Path ((F.H0_map (idMap C)).component n x) x :=
  Path.stepChain (F.H0_id C n x)

theorem cohFunctorIdPath_toEq (T : TruncationDataExt) (F : CohomologicalFunctor T)
    (C : IntegerTableComplex) (n x : Int) :
    (cohFunctorIdPath T F C n x).toEq = F.H0_id C n x := by
  simp

/-- Path witnessing that H⁰ respects composition. -/
noncomputable def cohFunctorCompPath (T : TruncationDataExt) (F : CohomologicalFunctor T)
    {A B C : IntegerTableComplex} (f : IntegerTableMap A B) (g : IntegerTableMap B C)
    (n x : Int) :
    Path ((F.H0_map (compMap f g)).component n x)
         ((compMap (F.H0_map f) (F.H0_map g)).component n x) :=
  Path.stepChain (F.H0_comp f g n x)

theorem cohFunctorCompPath_toEq (T : TruncationDataExt) (F : CohomologicalFunctor T)
    {A B C : IntegerTableComplex} (f : IntegerTableMap A B) (g : IntegerTableMap B C)
    (n x : Int) :
    (cohFunctorCompPath T F f g n x).toEq = F.H0_comp f g n x := by
  simp

/-- Loop: H⁰(id) → id → H⁰(id). -/
noncomputable def cohFunctorIdLoop (T : TruncationDataExt) (F : CohomologicalFunctor T)
    (C : IntegerTableComplex) (n x : Int) :
    Path ((F.H0_map (idMap C)).component n x) ((F.H0_map (idMap C)).component n x) :=
  Path.trans (cohFunctorIdPath T F C n x) (Path.symm (cohFunctorIdPath T F C n x))

theorem cohFunctorIdLoop_toEq (T : TruncationDataExt) (F : CohomologicalFunctor T)
    (C : IntegerTableComplex) (n x : Int) :
    (cohFunctorIdLoop T F C n x).toEq = rfl := by
  simp

/-! ## §9. Summand decomposition data -/

/-- A `PerverseSheafDataExt`, indexed summand data, and the equation `obj 0 = 0`, which does not
mention the summands. This is not the BBD decomposition theorem. -/
structure SummandDecompositionData (T : TruncationDataExt) where
  perverse : PerverseSheafDataExt T
  numSummands : Nat
  summandPerversity : Fin numSummands → Perversity
  summandShift : Fin numSummands → Int
  /-- An indexed family of integer tables. -/
  summandObj : Fin numSummands → IntegerTableComplex
  /-- Requires the degree-0 entry of `perverse.heartObj.obj` to be `0`. -/
  assemblyEq : perverse.heartObj.obj.obj 0 = 0

/-- Path witnessing `D.assemblyEq`. -/
noncomputable def summandDecompZeroPath (T : TruncationDataExt) (D : SummandDecompositionData T) :
    Path (D.perverse.heartObj.obj.obj 0)
         0 :=
  Path.stepChain D.assemblyEq

theorem summandDecompZeroPath_toEq (T : TruncationDataExt) (D : SummandDecompositionData T) :
    (summandDecompZeroPath T D).toEq = D.assemblyEq := by
  simp

/-- Symmetry of `summandDecompZeroPath`. -/
noncomputable def summandDecompZeroSymm (T : TruncationDataExt) (D : SummandDecompositionData T) :
    Path 0
         (D.perverse.heartObj.obj.obj 0) :=
  Path.symm (summandDecompZeroPath T D)

theorem summandDecompZero_round_trip (T : TruncationDataExt) (D : SummandDecompositionData T) :
    (Path.trans (summandDecompZeroPath T D) (summandDecompZeroSymm T D)).toEq = rfl := by
  simp

/-! ## Former names -/

@[deprecated TruncationDataExt (since := "2026-12-23"), reducible]
alias TStructureExt := TruncationDataExt

@[deprecated PerverseSheafDataExt (since := "2026-12-23"), reducible]
alias PerverseSheafExt := PerverseSheafDataExt

@[deprecated MatchingLe0Truncations (since := "2026-12-23"), reducible]
alias AdjacentTStructures := MatchingLe0Truncations
@[deprecated matchingLe0_forward (since := "2026-12-23")]
alias adjacent_le0_forward := matchingLe0_forward
@[deprecated matchingLe0_backward (since := "2026-12-23")]
alias adjacent_le0_backward := matchingLe0_backward
@[deprecated selfMatchingLe0 (since := "2026-12-23"), reducible]
alias selfAdjacent := selfMatchingLe0
@[deprecated selfMatchingLe0_forward (since := "2026-12-23")]
alias selfAdjacent_forward := selfMatchingLe0_forward
@[deprecated selfMatchingLe0_backward (since := "2026-12-23")]
alias selfAdjacent_backward := selfMatchingLe0_backward

@[deprecated GluingMapData (since := "2026-12-23"), reducible]
alias Recollement := GluingMapData

@[deprecated shiftedTruncEntry (since := "2026-12-23"), reducible]
alias intersectionCohomology := shiftedTruncEntry
@[deprecated shiftedTruncEntry_zeroPerversity (since := "2026-12-23")]
alias IC_zero_perversity := shiftedTruncEntry_zeroPerversity
@[deprecated shiftedTruncEntry_zeroPerversity_eq (since := "2026-12-23")]
alias IC_zero_perversity_simplified := shiftedTruncEntry_zeroPerversity_eq
@[deprecated shiftedTruncEntry_zeroPerversity_path (since := "2026-12-23"), reducible]
alias IC_zero_path := shiftedTruncEntry_zeroPerversity_path
@[deprecated shiftedTruncEntry_zeroPerversity_path_toEq (since := "2026-12-23")]
alias IC_zero_path_toEq := shiftedTruncEntry_zeroPerversity_path_toEq
@[deprecated shiftedTruncEntry_dualDual_path (since := "2026-12-23"), reducible]
alias PVDualityPath := shiftedTruncEntry_dualDual_path

@[deprecated WeightTruncationData (since := "2026-12-23"), reducible]
alias WeightStructure := WeightTruncationData
@[deprecated WeightTruncationData.wTruncLE_mem (since := "2026-12-23")]
alias weight_truncLE_mem := WeightTruncationData.wTruncLE_mem
@[deprecated WeightTruncationData.wTruncGE_mem (since := "2026-12-23")]
alias weight_truncGE_mem := WeightTruncationData.wTruncGE_mem
@[deprecated WeightHeartData (since := "2026-12-23"), reducible]
alias WeightHeartObj := WeightHeartData
@[deprecated WeightHeartData.inWLE (since := "2026-12-23")]
alias weightHeart_in_wLE := WeightHeartData.inWLE
@[deprecated WeightHeartData.inWGE (since := "2026-12-23")]
alias weightHeart_in_wGE := WeightHeartData.inWGE

@[deprecated SummandDecompositionData (since := "2026-12-23"), reducible]
alias BBDDecomposition := SummandDecompositionData
@[deprecated summandDecompZeroPath (since := "2026-12-23"), reducible]
alias bbdDecompPath := summandDecompZeroPath
@[deprecated summandDecompZeroPath_toEq (since := "2026-12-23")]
alias bbdDecompPath_toEq := summandDecompZeroPath_toEq
@[deprecated summandDecompZeroSymm (since := "2026-12-23"), reducible]
alias bbdDecompSymm := summandDecompZeroSymm
@[deprecated summandDecompZero_round_trip (since := "2026-12-23")]
alias bbdDecomp_round_trip := summandDecompZero_round_trip

end TStructureDeep
end Algebra
end Path
end ComputationalPaths
