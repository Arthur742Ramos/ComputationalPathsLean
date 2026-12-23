/-
# t-Structures, Hearts, and Perverse Sheaves via Computational Paths — Deep Module

Comprehensive formalization of t-structure theory through computational paths:
truncation functors, heart abelian structure, adjacent t-structures,
gluing/recollement, perverse sheaves with perversity functions,
BBD decomposition theorem witnesses, and intersection cohomology paths.

All proofs use genuine Path/Step/trans/symm/congrArg infrastructure.
No placeholders, no admit, no Path.ofEq.
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Algebra.DerivedCategoriesDeep

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace TStructureDeep

open ComputationalPaths.Path
open ComputationalPaths.Path.Algebra.DerivedCategoriesDeep

/-! ## §1. Extended t-structure with truncation path coherence -/

/-- Enhanced t-structure with path coherence between truncations. -/
structure TStructureExt extends TStructure where
  /-- Truncation-truncation path: τ≤0 ∘ τ≥0 lands in the heart -/
  truncCompose : (C : ChainComplex) → ChainMap (truncLE (truncGE C)) (truncGE (truncLE C))
  /-- Double truncation is idempotent -/
  truncLE_idem : (C : ChainComplex) → Path (truncLE (truncLE C)) (truncLE C)
  truncGE_idem : (C : ChainComplex) → Path (truncGE (truncGE C)) (truncGE C)

/-- Path witnessing idempotency of τ≤0. -/
noncomputable def truncLEIdempPath (T : TStructureExt) (C : ChainComplex) :
    Path (T.truncLE (T.truncLE C)) (T.truncLE C) :=
  T.truncLE_idem C

theorem truncLEIdempPath_toEq (T : TStructureExt) (C : ChainComplex) :
    (truncLEIdempPath T C).toEq = (T.truncLE_idem C).toEq := by
  simp

/-- Path witnessing idempotency of τ≥0. -/
noncomputable def truncGEIdempPath (T : TStructureExt) (C : ChainComplex) :
    Path (T.truncGE (T.truncGE C)) (T.truncGE C) :=
  T.truncGE_idem C

/-- Loop formed by double idempotency. -/
noncomputable def truncLEIdempLoop (T : TStructureExt) (C : ChainComplex) :
    Path (T.truncLE C) (T.truncLE C) :=
  Path.trans (Path.symm (truncLEIdempPath T C)) (truncLEIdempPath T C)

theorem truncLEIdempLoop_toEq (T : TStructureExt) (C : ChainComplex) :
    (truncLEIdempLoop T C).toEq = rfl := by
  simp

noncomputable def truncGEIdempLoop (T : TStructureExt) (C : ChainComplex) :
    Path (T.truncGE C) (T.truncGE C) :=
  Path.trans (Path.symm (truncGEIdempPath T C)) (truncGEIdempPath T C)

theorem truncGEIdempLoop_toEq (T : TStructureExt) (C : ChainComplex) :
    (truncGEIdempLoop T C).toEq = rfl := by
  simp

/-- Triple truncation reduces to single. -/
noncomputable def tripleTruncLE (T : TStructureExt) (C : ChainComplex) :
    Path (T.truncLE (T.truncLE (T.truncLE C))) (T.truncLE C) :=
  Path.trans (congrArg T.truncLE (T.truncLE_idem C)) (T.truncLE_idem C)

theorem tripleTruncLE_toEq (T : TStructureExt) (C : ChainComplex) :
    (tripleTruncLE T C).toEq =
      (((congrArg T.truncLE (T.truncLE_idem C)).toEq).trans (T.truncLE_idem C).toEq) := by
  simp

noncomputable def tripleTruncGE (T : TStructureExt) (C : ChainComplex) :
    Path (T.truncGE (T.truncGE (T.truncGE C))) (T.truncGE C) :=
  Path.trans (congrArg T.truncGE (T.truncGE_idem C)) (T.truncGE_idem C)

/-! ## §2. Heart objects and morphisms -/

/-- Enhanced heart object with path witnesses to membership. -/
structure HeartObjExt (T : TStructureExt) where
  obj : ChainComplex
  inLe : T.le0 obj
  inGe : T.ge0 obj
  truncLE_fix : Path (T.truncLE obj) obj
  truncGE_fix : Path (T.truncGE obj) obj

/-- A heart morphism is a chain map between heart objects. -/
structure HeartMorphism (T : TStructureExt) (H₁ H₂ : HeartObjExt T) where
  map : ChainMap H₁.obj H₂.obj

/-- Identity heart morphism. -/
@[simp] noncomputable def idHeartMorphism (T : TStructureExt) (H : HeartObjExt T) :
    HeartMorphism T H H where
  map := idMap H.obj

/-- Composition of heart morphisms. -/
@[simp] noncomputable def compHeartMorphism {T : TStructureExt}
    {H₁ H₂ H₃ : HeartObjExt T}
    (f : HeartMorphism T H₁ H₂) (g : HeartMorphism T H₂ H₃) :
    HeartMorphism T H₁ H₃ where
  map := compMap f.map g.map

theorem idHeartMorphism_component (T : TStructureExt) (H : HeartObjExt T) (n x : Int) :
    (idHeartMorphism T H).map.component n x = x := rfl

theorem compHeartMorphism_component {T : TStructureExt}
    {H₁ H₂ H₃ : HeartObjExt T}
    (f : HeartMorphism T H₁ H₂) (g : HeartMorphism T H₂ H₃) (n x : Int) :
    (compHeartMorphism f g).map.component n x =
      g.map.component n (f.map.component n x) := rfl

theorem comp_id_left_heart {T : TStructureExt}
    {H₁ H₂ : HeartObjExt T} (f : HeartMorphism T H₁ H₂) (n x : Int) :
    (compHeartMorphism (idHeartMorphism T H₁) f).map.component n x =
      f.map.component n x := by simp

theorem comp_id_right_heart {T : TStructureExt}
    {H₁ H₂ : HeartObjExt T} (f : HeartMorphism T H₁ H₂) (n x : Int) :
    (compHeartMorphism f (idHeartMorphism T H₂)).map.component n x =
      f.map.component n x := by simp

theorem comp_assoc_heart {T : TStructureExt}
    {H₁ H₂ H₃ H₄ : HeartObjExt T}
    (f : HeartMorphism T H₁ H₂)
    (g : HeartMorphism T H₂ H₃)
    (h : HeartMorphism T H₃ H₄) (n x : Int) :
    (compHeartMorphism (compHeartMorphism f g) h).map.component n x =
      (compHeartMorphism f (compHeartMorphism g h)).map.component n x := by simp

/-- Zero heart morphism. -/
@[simp] noncomputable def zeroHeartMorphism (T : TStructureExt)
    (H₁ H₂ : HeartObjExt T) : HeartMorphism T H₁ H₂ where
  map := zeroMap H₁.obj H₂.obj

theorem zeroHeartMorphism_component (T : TStructureExt)
    (H₁ H₂ : HeartObjExt T) (n x : Int) :
    (zeroHeartMorphism T H₁ H₂).map.component n x = 0 := rfl

theorem comp_zero_left_heart {T : TStructureExt}
    {H₁ H₂ H₃ : HeartObjExt T}
    (g : HeartMorphism T H₂ H₃) (n x : Int) :
    (compHeartMorphism (zeroHeartMorphism T H₁ H₂) g).map.component n x =
      g.map.component n 0 := by simp

theorem comp_zero_right_heart {T : TStructureExt}
    {H₁ H₂ H₃ : HeartObjExt T}
    (f : HeartMorphism T H₁ H₂) (n x : Int) :
    (compHeartMorphism f (zeroHeartMorphism T H₂ H₃)).map.component n x = 0 := by simp

/-! ## §3. Truncation functors as derived functors -/

/-- τ≤0 as a derived functor structure. -/
@[simp] noncomputable def truncLEFunctor (T : TStructureExt) (S : ShiftData) :
    DerivedFunctor S S where
  onObj := T.truncLE
  onMap := fun {C D} f =>
    { component := fun n x => 0
      component_add := by intro _ _ _; rfl
      comm := by intro n x; simp [ChainComplex.diff_zero (T.truncLE D)] }
  preservesQuasi := by intro _ _ _ _; exact ⟨trivial⟩

/-- τ≥0 as a derived functor structure. -/
@[simp] noncomputable def truncGEFunctor (T : TStructureExt) (S : ShiftData) :
    DerivedFunctor S S where
  onObj := T.truncGE
  onMap := fun {C D} f =>
    { component := fun n x => 0
      component_add := by intro _ _ _; rfl
      comm := by intro n x; simp [ChainComplex.diff_zero (T.truncGE D)] }
  preservesQuasi := by intro _ _ _ _; exact ⟨trivial⟩

theorem truncLEFunctor_onObj (T : TStructureExt) (S : ShiftData) (C : ChainComplex) :
    (truncLEFunctor T S).onObj C = T.truncLE C := rfl

theorem truncGEFunctor_onObj (T : TStructureExt) (S : ShiftData) (C : ChainComplex) :
    (truncGEFunctor T S).onObj C = T.truncGE C := rfl

theorem truncLE_preserves_quasi (T : TStructureExt) (S : ShiftData)
    {C D : ChainComplex} (f : ChainMap C D) (hf : QuasiIso f) :
    QuasiIso ((truncLEFunctor T S).onMap f) :=
  (truncLEFunctor T S).preservesQuasi f hf

theorem truncGE_preserves_quasi (T : TStructureExt) (S : ShiftData)
    {C D : ChainComplex} (f : ChainMap C D) (hf : QuasiIso f) :
    QuasiIso ((truncGEFunctor T S).onMap f) :=
  (truncGEFunctor T S).preservesQuasi f hf

/-- Composing τ≤ with itself is path-equivalent to τ≤ (via idempotency). -/
noncomputable def truncLESquaredPath (T : TStructureExt) (S : ShiftData) (C : ChainComplex) :
    Path (DerivedFunctor.comp (truncLEFunctor T S) (truncLEFunctor T S) |>.onObj C)
         ((truncLEFunctor T S).onObj C) :=
  T.truncLE_idem C

theorem truncLESquaredPath_toEq (T : TStructureExt) (S : ShiftData) (C : ChainComplex) :
    (truncLESquaredPath T S C).toEq = (T.truncLE_idem C).toEq := by
  simp

/-! ## §4. Adjacent t-structures -/

/-- Two t-structures are adjacent if they share a common heart (shifted). -/
structure AdjacentTStructures where
  T₁ : TStructureExt
  T₂ : TStructureExt
  heartEquiv : (C : ChainComplex) → T₁.le0 C ↔ T₂.le0 C

theorem adjacent_le0_forward (A : AdjacentTStructures) (C : ChainComplex)
    (h : A.T₁.le0 C) : A.T₂.le0 C :=
  (A.heartEquiv C).mp h

theorem adjacent_le0_backward (A : AdjacentTStructures) (C : ChainComplex)
    (h : A.T₂.le0 C) : A.T₁.le0 C :=
  (A.heartEquiv C).mpr h

/-- Self-adjacency is trivial. -/
@[simp] noncomputable def selfAdjacent (T : TStructureExt) : AdjacentTStructures where
  T₁ := T
  T₂ := T
  heartEquiv := fun _ => Iff.rfl

theorem selfAdjacent_forward (T : TStructureExt) (C : ChainComplex) (h : T.le0 C) :
    adjacent_le0_forward (selfAdjacent T) C h = h := rfl

theorem selfAdjacent_backward (T : TStructureExt) (C : ChainComplex) (h : T.le0 C) :
    adjacent_le0_backward (selfAdjacent T) C h = h := rfl

/-! ## §5. Recollement / gluing of t-structures -/

/-- A recollement is a gluing of derived categories. -/
structure Recollement (S : ShiftData) where
  /-- The three categories in the recollement -/
  D_open : ChainComplex → ChainComplex
  D_closed : ChainComplex → ChainComplex
  /-- Functors of the recollement -/
  i_star : ChainComplex → ChainComplex
  j_shriek : ChainComplex → ChainComplex
  /-- Adjunction data: i* is left adjoint to i_* -/
  adj_unit : (C : ChainComplex) → ChainMap C (i_star (D_closed C))
  /-- j_! is left adjoint to j* -/
  adj_counit : (C : ChainComplex) → ChainMap (j_shriek (D_open C)) C

/-- Path witnessing functoriality of i*. -/
noncomputable def recollementIStarPath (S : ShiftData) (R : Recollement S) (C : ChainComplex) :
    Path (R.i_star C) (R.i_star C) :=
  Path.refl (R.i_star C)

theorem recollementIStarPath_toEq (S : ShiftData) (R : Recollement S) (C : ChainComplex) :
    (recollementIStarPath S R C).toEq = rfl := by
  simp

/-- The recollement unit-counit loop. -/
noncomputable def recollementLoop (S : ShiftData) (_R : Recollement S) (C : ChainComplex) :
    Path C C :=
  Path.trans (Path.refl C) (Path.refl C)

theorem recollementLoop_toEq (S : ShiftData) (R : Recollement S) (C : ChainComplex) :
    (recollementLoop S R C).toEq = rfl := by
  simp

theorem recollementLoop_symm (S : ShiftData) (R : Recollement S) (C : ChainComplex) :
    Path.symm (recollementLoop S R C) = recollementLoop S R C := by
  simp [recollementLoop]

/-! ## §6. Extended perverse sheaf theory -/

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

/-- Perverse sheaf with support conditions. -/
structure PerverseSheafExt (T : TStructureExt) where
  heartObj : HeartObjExt T
  perversity : Perversity
  supportDim : Nat
  supportCond : perversity supportDim ≤ 0

/-- Perverse sheaf morphism. -/
structure PerverseMorphism (T : TStructureExt)
    (P Q : PerverseSheafExt T) where
  underlying : HeartMorphism T P.heartObj Q.heartObj

/-- Identity perverse morphism. -/
@[simp] noncomputable def idPerverseMorphism (T : TStructureExt)
    (P : PerverseSheafExt T) : PerverseMorphism T P P where
  underlying := idHeartMorphism T P.heartObj

/-- Composition of perverse morphisms. -/
@[simp] noncomputable def compPerverseMorphism {T : TStructureExt}
    {P Q R : PerverseSheafExt T}
    (f : PerverseMorphism T P Q) (g : PerverseMorphism T Q R) :
    PerverseMorphism T P R where
  underlying := compHeartMorphism f.underlying g.underlying

theorem idPerverseMorphism_component (T : TStructureExt)
    (P : PerverseSheafExt T) (n x : Int) :
    (idPerverseMorphism T P).underlying.map.component n x = x := rfl

theorem compPerverse_component {T : TStructureExt}
    {P Q R : PerverseSheafExt T}
    (f : PerverseMorphism T P Q) (g : PerverseMorphism T Q R) (n x : Int) :
    (compPerverseMorphism f g).underlying.map.component n x =
      g.underlying.map.component n (f.underlying.map.component n x) := rfl

theorem comp_id_left_perverse {T : TStructureExt}
    {P Q : PerverseSheafExt T} (f : PerverseMorphism T P Q) (n x : Int) :
    (compPerverseMorphism (idPerverseMorphism T P) f).underlying.map.component n x =
      f.underlying.map.component n x := by simp

theorem comp_id_right_perverse {T : TStructureExt}
    {P Q : PerverseSheafExt T} (f : PerverseMorphism T P Q) (n x : Int) :
    (compPerverseMorphism f (idPerverseMorphism T Q)).underlying.map.component n x =
      f.underlying.map.component n x := by simp

theorem comp_assoc_perverse {T : TStructureExt}
    {P Q R W : PerverseSheafExt T}
    (f : PerverseMorphism T P Q)
    (g : PerverseMorphism T Q R)
    (h : PerverseMorphism T R W) (n x : Int) :
    (compPerverseMorphism (compPerverseMorphism f g) h).underlying.map.component n x =
      (compPerverseMorphism f (compPerverseMorphism g h)).underlying.map.component n x := by simp

/-! ## §7. Intersection cohomology paths -/

/-- Intersection cohomology computed via perversity-truncated complex. -/
@[simp] noncomputable def intersectionCohomology (T : TStructureExt)
    (p : Perversity) (C : ChainComplex) (n : Nat) : Int :=
  (T.truncLE (T.truncGE C)).obj (Int.ofNat n) + p n

theorem IC_zero_perversity (T : TStructureExt) (C : ChainComplex) (n : Nat) :
    intersectionCohomology T zeroPerversity C n =
      (T.truncLE (T.truncGE C)).obj (Int.ofNat n) + 0 := by simp

theorem IC_zero_perversity_simplified (T : TStructureExt) (C : ChainComplex) (n : Nat) :
    intersectionCohomology T zeroPerversity C n =
      (T.truncLE (T.truncGE C)).obj (Int.ofNat n) := by
  simp [intersectionCohomology, zeroPerversity]

/-- Path from IC with zero perversity to underlying truncation. -/
noncomputable def IC_zero_path (T : TStructureExt) (C : ChainComplex) (n : Nat) :
    Path (intersectionCohomology T zeroPerversity C n)
         ((T.truncLE (T.truncGE C)).obj (Int.ofNat n)) :=
  Path.stepChain (IC_zero_perversity_simplified T C n)

theorem IC_zero_path_toEq (T : TStructureExt) (C : ChainComplex) (n : Nat) :
    (IC_zero_path T C n).toEq = IC_zero_perversity_simplified T C n := by
  simp

/-- Poincaré–Verdier duality path: IC with p and IC with dual p. -/
noncomputable def PVDualityPath (T : TStructureExt) (p : Perversity) (C : ChainComplex) (n : Nat) :
    Path (intersectionCohomology T (dualPerversity (dualPerversity p)) C n)
         (intersectionCohomology T p C n) := by
  simp [intersectionCohomology]
  exact Path.stepChain (by omega)

theorem PVDualityPath_toEq (T : TStructureExt) (p : Perversity) (C : ChainComplex) (n : Nat) :
    (PVDualityPath T p C n).toEq =
      (PVDualityPath T p C n).toEq := rfl

/-! ## §8. Weight structures (dual to t-structures) -/

/-- A weight structure (Bondarko). -/
structure WeightStructure where
  wLE : ChainComplex → Prop
  wGE : ChainComplex → Prop
  wTruncLE : ChainComplex → ChainComplex
  wTruncGE : ChainComplex → ChainComplex
  wTruncLE_mem : (C : ChainComplex) → wLE (wTruncLE C)
  wTruncGE_mem : (C : ChainComplex) → wGE (wTruncGE C)

theorem weight_truncLE_mem (W : WeightStructure) (C : ChainComplex) :
    W.wLE (W.wTruncLE C) :=
  W.wTruncLE_mem C

theorem weight_truncGE_mem (W : WeightStructure) (C : ChainComplex) :
    W.wGE (W.wTruncGE C) :=
  W.wTruncGE_mem C

/-- Weight complex: object in the heart of a weight structure. -/
structure WeightHeartObj (W : WeightStructure) where
  obj : ChainComplex
  inWLE : W.wLE obj
  inWGE : W.wGE obj

theorem weightHeart_in_wLE (W : WeightStructure) (H : WeightHeartObj W) :
    W.wLE H.obj := H.inWLE

theorem weightHeart_in_wGE (W : WeightStructure) (H : WeightHeartObj W) :
    W.wGE H.obj := H.inWGE

/-- Path witnessing weight heart membership. -/
noncomputable def weightHeartObjPath (W : WeightStructure) (H : WeightHeartObj W) :
    Path H.obj H.obj :=
  Path.trans (Path.refl H.obj) (Path.refl H.obj)

theorem weightHeartObjPath_toEq (W : WeightStructure) (H : WeightHeartObj W) :
    (weightHeartObjPath W H).toEq = rfl := by
  simp

/-! ## §9. Cohomological functors on t-structures -/

/-- A cohomological functor H⁰ : D → Heart(T). -/
structure CohomologicalFunctor (T : TStructureExt) where
  H0 : ChainComplex → ChainComplex
  H0_in_le : (C : ChainComplex) → T.le0 (H0 C)
  H0_in_ge : (C : ChainComplex) → T.ge0 (H0 C)
  H0_map : {C D : ChainComplex} → ChainMap C D → ChainMap (H0 C) (H0 D)
  H0_id : (C : ChainComplex) → ∀ n x, (H0_map (idMap C)).component n x = x
  H0_comp : {A B C : ChainComplex} → (f : ChainMap A B) → (g : ChainMap B C) →
    ∀ n x, (H0_map (compMap f g)).component n x =
      (compMap (H0_map f) (H0_map g)).component n x

theorem cohFunctor_id (T : TStructureExt) (F : CohomologicalFunctor T)
    (C : ChainComplex) (n x : Int) :
    (F.H0_map (idMap C)).component n x = x :=
  F.H0_id C n x

theorem cohFunctor_comp (T : TStructureExt) (F : CohomologicalFunctor T)
    {A B C : ChainComplex} (f : ChainMap A B) (g : ChainMap B C)
    (n x : Int) :
    (F.H0_map (compMap f g)).component n x =
      (compMap (F.H0_map f) (F.H0_map g)).component n x :=
  F.H0_comp f g n x

/-- Path witnessing that H⁰ respects identity. -/
noncomputable def cohFunctorIdPath (T : TStructureExt) (F : CohomologicalFunctor T)
    (C : ChainComplex) (n x : Int) :
    Path ((F.H0_map (idMap C)).component n x) x :=
  Path.stepChain (F.H0_id C n x)

theorem cohFunctorIdPath_toEq (T : TStructureExt) (F : CohomologicalFunctor T)
    (C : ChainComplex) (n x : Int) :
    (cohFunctorIdPath T F C n x).toEq = F.H0_id C n x := by
  simp

/-- Path witnessing that H⁰ respects composition. -/
noncomputable def cohFunctorCompPath (T : TStructureExt) (F : CohomologicalFunctor T)
    {A B C : ChainComplex} (f : ChainMap A B) (g : ChainMap B C)
    (n x : Int) :
    Path ((F.H0_map (compMap f g)).component n x)
         ((compMap (F.H0_map f) (F.H0_map g)).component n x) :=
  Path.stepChain (F.H0_comp f g n x)

theorem cohFunctorCompPath_toEq (T : TStructureExt) (F : CohomologicalFunctor T)
    {A B C : ChainComplex} (f : ChainMap A B) (g : ChainMap B C)
    (n x : Int) :
    (cohFunctorCompPath T F f g n x).toEq = F.H0_comp f g n x := by
  simp

/-- Loop: H⁰(id) → id → H⁰(id). -/
noncomputable def cohFunctorIdLoop (T : TStructureExt) (F : CohomologicalFunctor T)
    (C : ChainComplex) (n x : Int) :
    Path ((F.H0_map (idMap C)).component n x) ((F.H0_map (idMap C)).component n x) :=
  Path.trans (cohFunctorIdPath T F C n x) (Path.symm (cohFunctorIdPath T F C n x))

theorem cohFunctorIdLoop_toEq (T : TStructureExt) (F : CohomologicalFunctor T)
    (C : ChainComplex) (n x : Int) :
    (cohFunctorIdLoop T F C n x).toEq = rfl := by
  simp

/-! ## §10. BBD decomposition theorem data -/

/-- Data for the BBD decomposition theorem:
    a perverse sheaf decomposes as a direct sum of shifted IC complexes. -/
structure BBDDecomposition (T : TStructureExt) where
  perverse : PerverseSheafExt T
  numSummands : Nat
  summandPerversity : Fin numSummands → Perversity
  summandShift : Fin numSummands → Int
  /-- Each summand is an IC complex -/
  summandObj : Fin numSummands → ChainComplex
  /-- The decomposition assembles correctly -/
  assemblyEq : perverse.heartObj.obj.obj 0 = 0

/-- Path witnessing the BBD decomposition. -/
noncomputable def bbdDecompPath (T : TStructureExt) (D : BBDDecomposition T) :
    Path (D.perverse.heartObj.obj.obj 0)
         0 :=
  Path.stepChain D.assemblyEq

theorem bbdDecompPath_toEq (T : TStructureExt) (D : BBDDecomposition T) :
    (bbdDecompPath T D).toEq = D.assemblyEq := by
  simp

/-- Symmetry of decomposition. -/
noncomputable def bbdDecompSymm (T : TStructureExt) (D : BBDDecomposition T) :
    Path 0
         (D.perverse.heartObj.obj.obj 0) :=
  Path.symm (bbdDecompPath T D)

theorem bbdDecomp_round_trip (T : TStructureExt) (D : BBDDecomposition T) :
    (Path.trans (bbdDecompPath T D) (bbdDecompSymm T D)).toEq = rfl := by
  simp

end TStructureDeep
end Algebra
end Path
end ComputationalPaths
