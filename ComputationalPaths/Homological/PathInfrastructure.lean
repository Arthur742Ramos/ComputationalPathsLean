/-
# Homological algebra of abelian groups

Chain complexes, exact sequences, resolutions and derived functors, with abelian groups as terms
and homomorphisms as maps. The laws are given as computational paths.

## Key Results

- `ChainHomotopyData.homologyMap_eq`: homotopic chain maps agree on homology
- `SnakeData.snakeConnect`, `snake_exact_ker` and `snake_exact_coker`: the snake lemma at the
  kernel of `γ` and the cokernel of `α`
- `FiveLemmaSquare.fiveInject` and `fiveSurject`: the five lemma for short sequences
- `ProjResData.exists_lift` and `lift_homotopic`: the comparison theorem for projective
  resolutions; `ComparisonThm.comparison`: derived functors don't depend on the resolution
- `mulComplex_isResolution_iff`: when a complex of multiplications on `ℤ` is a resolution;
  `doublingComplex_not_isResolution` and `doubling_not_homotopyEquiv_resolving`: a complex with
  the homology of a resolution in degree 0 that isn't one
- `HorseshoeData.exists_corner` and `middle`: the horseshoe lemma
- `SESComplexData.toLES`: the long exact homology sequence
- `LeftDerived.d0`, `RightDerived.d0`, `ExtFunctorData.ext0` and `TorFunctorData.tor0`: the
  derived functors of degree 0
- `ext_two_int_ne_zero`, `ext_int_eq_zero` and `tor_cyclic_ne_zero`: some values of `Ext`
  and `Tor`
- `MappingCylData.cylinderHomotopy`: the mapping cylinder is homotopy equivalent to the target
- `KoszulData.regularAcyclic`: the Koszul complex of a regular sequence is exact in positive
  degrees

## Not proved

`BalancingTor`, `YonedaExt`, `UCTSplit`, `KunnethSplit`, `DimShift` and `DerivedLoc` are records of
values with the named equation as an assumption. There is no example of a spectral sequence but
the degenerate one, and convergence isn't defined.

## Reference

- Weibel, "An Introduction to Homological Algebra", Chapters 1, 2, 4 and 5
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.Module.Projective
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Tactic.Abel

set_option linter.unusedVariables false

namespace ComputationalPaths
namespace Path
namespace Homological

noncomputable section

open Path

universe u v w

/-! ## Homological rewrite steps -/

inductive HomStep {A : Type u} :
    {a b : A} → Path a b → Path a b → Type (u + 1) where
  | right_unit {a b : A} (p : Path a b) :
      HomStep (Path.trans p (Path.refl b)) p
  | left_unit {a b : A} (p : Path a b) :
      HomStep (Path.trans (Path.refl a) p) p
  | inverse_cancel {a b : A} (p : Path a b) :
      HomStep (Path.trans p (Path.symm p)) (Path.refl a)
  | inverse_cancel_left {a b : A} (p : Path a b) :
      HomStep (Path.trans (Path.symm p) p) (Path.refl b)
  | assoc {a b c d : A} (p : Path a b) (q : Path b c) (r : Path c d) :
      HomStep (Path.trans (Path.trans p q) r) (Path.trans p (Path.trans q r))
  | symm_distrib {a b c : A} (p : Path a b) (q : Path b c) :
      HomStep (Path.symm (Path.trans p q)) (Path.trans (Path.symm q) (Path.symm p))

noncomputable def HomStep.toStep {A : Type u} {a b : A} {p q : Path a b}
    (s : HomStep p q) : Path.Step p q :=
  match s with
  | .right_unit p => Path.Step.trans_refl_right p
  | .left_unit p => Path.Step.trans_refl_left p
  | .inverse_cancel p => Path.Step.trans_symm p
  | .inverse_cancel_left p => Path.Step.symm_trans p
  | .assoc p q r => Path.Step.trans_assoc p q r
  | .symm_distrib p q => Path.Step.symm_trans_congr p q

noncomputable def rweq_of_hom_step {A : Type u} {a b : A}
    {p q : Path a b} (s : HomStep p q) : RwEq p q :=
  rweq_of_step (HomStep.toStep s)

/-! ## Core RwEq lemmas -/

section CoreLemmas

variable {A : Type u} {a b c : A}

noncomputable def hom_right_unit (p : Path a b) :
    RwEq (Path.trans p (Path.refl b)) p :=
  rweq_of_hom_step (HomStep.right_unit p)

noncomputable def hom_left_unit (p : Path a b) :
    RwEq (Path.trans (Path.refl a) p) p :=
  rweq_of_hom_step (HomStep.left_unit p)

noncomputable def hom_inverse_cancel (p : Path a b) :
    RwEq (Path.trans p (Path.symm p)) (Path.refl a) :=
  rweq_of_hom_step (HomStep.inverse_cancel p)

noncomputable def hom_inverse_cancel_left (p : Path a b) :
    RwEq (Path.trans (Path.symm p) p) (Path.refl b) :=
  rweq_of_hom_step (HomStep.inverse_cancel_left p)

noncomputable def hom_assoc (p : Path a b) (q : Path b c) {d : A} (r : Path c d) :
    RwEq (Path.trans (Path.trans p q) r) (Path.trans p (Path.trans q r)) :=
  rweq_of_hom_step (HomStep.assoc p q r)

noncomputable def hom_symm_distrib (p : Path a b) (q : Path b c) :
    RwEq (Path.symm (Path.trans p q)) (Path.trans (Path.symm q) (Path.symm p)) :=
  rweq_of_hom_step (HomStep.symm_distrib p q)

noncomputable def hom_symm_symm (p : Path a b) :
    Path.symm (Path.symm p) = p := by
  cases p with
  | mk steps proof => cases proof; simp [Path.symm, List.map_map]
                      induction steps with
                      | nil => rfl
                      | cons s t ih => simp [List.map, ih]

noncomputable def hom_congrArg_trans {B : Type u} (f : A → B)
    (p : Path a b) (q : Path b c) :
    Path.congrArg f (Path.trans p q) =
    Path.trans (Path.congrArg f p) (Path.congrArg f q) := by
  cases p with
  | mk sp pp => cases q with
    | mk sq pq => cases pp; cases pq; simp [Path.congrArg, Path.trans, List.map_append]

noncomputable def hom_congrArg_symm {B : Type u} (f : A → B) (p : Path a b) :
    Path.congrArg f (Path.symm p) =
    Path.symm (Path.congrArg f p) := by
  cases p with
  | mk steps proof =>
    cases proof; simp [Path.congrArg, Path.symm, List.map_reverse, List.map_map]

noncomputable def hom_congrArg_refl {B : Type u} (f : A → B) :
    Path.congrArg f (Path.refl a) = Path.refl (f a) := by
  simp [Path.congrArg, Path.refl]

end CoreLemmas

/-! ## Additive structures -/

section AbelianOps

variable {A : Type u}

/-- Additive structure with paths. -/
structure AddData (A : Type u) where
  add : A → A → A
  zero : A
  neg : A → A
  addComm : ∀ x y : A, Path (add x y) (add y x)
  addAssoc : ∀ x y z : A, Path (add (add x y) z) (add x (add y z))
  addZero : ∀ x : A, Path (add x zero) x
  addNeg : ∀ x : A, Path (add x (neg x)) zero

namespace AddData

variable (R : AddData A)

noncomputable def zeroAdd (x : A) : Path (R.add R.zero x) x :=
  Path.trans (R.addComm R.zero x) (R.addZero x)

noncomputable def negAdd (x : A) : Path (R.add (R.neg x) x) R.zero :=
  Path.trans (R.addComm (R.neg x) x) (R.addNeg x)

/-- neg(0) = 0 from addNeg and addZero. -/
noncomputable def negZero : Path (R.neg R.zero) R.zero :=
  Path.trans (Path.symm (R.zeroAdd (R.neg R.zero))) (R.addNeg R.zero)

noncomputable def addAssoc_rweq (x y z : A) :
    RwEq (Path.trans (R.addAssoc x y z) (Path.refl _)) (R.addAssoc x y z) :=
  hom_right_unit _

noncomputable def addZero_rweq (x : A) :
    RwEq (Path.trans (R.addZero x) (Path.refl _)) (R.addZero x) :=
  hom_right_unit _

noncomputable def addNeg_roundtrip (x : A) :
    RwEq (Path.trans (R.addNeg x) (Path.symm (R.addNeg x))) (Path.refl _) :=
  hom_inverse_cancel _

end AddData

end AbelianOps

/-! ## Groups and homomorphisms

From here on the terms of all complexes and sequences are abelian groups, and all maps between
them are homomorphisms. -/

/-- Dependent choice for a sequence `s 0, s 1, …` of types that vary: from a start and a step
that can always be taken one gets a sequence. -/
theorem exists_sequence {X : Nat → Type u} (P : ∀ n, X n → Prop)
    (R : ∀ n, X n → X (n + 1) → Prop) (h0 : ∃ x, P 0 x)
    (step : ∀ n x, P n x → ∃ y, R n x y ∧ P (n + 1) y) :
    ∃ s : ∀ n, X n, P 0 (s 0) ∧ ∀ n, R n (s n) (s (n + 1)) := by
  classical
  obtain ⟨x0, hx0⟩ := h0
  let t : ∀ n, {x : X n // P n x} := fun n =>
    Nat.rec ⟨x0, hx0⟩ (fun n x => ⟨(step n x.1 x.2).choose, (step n x.1 x.2).choose_spec.2⟩) n
  exact ⟨fun n => (t n).1, hx0, fun n => (step n (t n).1 (t n).2).choose_spec.1⟩

/-- A homomorphism from a projective group lifts along `g` if its values are values of `g`. -/
theorem projective_lift {P : Type u} {X : Type v} {Y : Type w} [AddCommGroup P] [AddCommGroup X]
    [AddCommGroup Y] (hP : Module.Projective ℤ P) (g : X →+ Y) (f : P →+ Y)
    (h : ∀ p, ∃ x, g x = f p) : ∃ k : P →+ X, ∀ p, g (k p) = f p := by
  let g' : X →ₗ[ℤ] g.range := (g.rangeRestrict).toIntLinearMap
  let f' : P →ₗ[ℤ] g.range := (f.codRestrict g.range h).toIntLinearMap
  obtain ⟨k, hk⟩ := Module.projective_lifting_property g' f' g.rangeRestrict_surjective
  exact ⟨k.toAddMonoidHom, fun p =>
    _root_.congrArg Subtype.val (_root_.congrArg (fun m => m p) hk)⟩

/-! ## Chain Complex -/

/-- A chain complex of abelian groups: groups `A 0, A 1, …`, homomorphisms
`diff n : A (n + 1) → A n`, and `d ∘ d = 0`. -/
structure ChainComplexData (A : Nat → Type u) [∀ n, AddCommGroup (A n)] where
  /-- The differential. -/
  diff : ∀ n, A (n + 1) →+ A n
  /-- The square of the differential is zero. -/
  ddZero : ∀ (n : Nat) (x : A (n + 2)), Path (diff n (diff (n + 1) x)) 0

namespace ChainComplexData

variable {A : Nat → Type u} [∀ n, AddCommGroup (A n)] (C : ChainComplexData A)

noncomputable def ddZeroAt (n : Nat) (x : A (n + 2)) : Path (C.diff n (C.diff (n + 1) x)) 0 :=
  C.ddZero n x

theorem dd (n : Nat) (x : A (n + 2)) : C.diff n (C.diff (n + 1) x) = 0 := (C.ddZero n x).toEq

/-- The complex without its first `k` terms. -/
noncomputable def shift (k : Nat) : ChainComplexData (fun n => A (k + n)) where
  diff := fun n => C.diff (k + n)
  ddZero := fun n x => C.ddZero (k + n) x

noncomputable def ddZero_rweq (n : Nat) (x : A (n + 2)) :
    RwEq (Path.trans (C.ddZero n x) (Path.refl _)) (C.ddZero n x) :=
  hom_right_unit _

/-- The cycles of degree `n`. In degree 0 every element is a cycle. -/
def cycles : ∀ n, AddSubgroup (A n)
  | 0 => ⊤
  | n + 1 => (C.diff n).ker

/-- The boundaries of degree `n`. -/
def boundaries (n : Nat) : AddSubgroup (A n) := (C.diff n).range

theorem boundaries_le_cycles : ∀ n, C.boundaries n ≤ C.cycles n
  | 0 => fun _ _ => trivial
  | n + 1 => by
    rintro _ ⟨x, rfl⟩
    exact C.dd n x

/-- The homology of a complex: cycles modulo boundaries. -/
abbrev Homology (n : Nat) : Type u :=
  C.cycles n ⧸ (C.boundaries n).addSubgroupOf (C.cycles n)

/-- The class of a cycle. -/
def homologyClass (n : Nat) (x : A n) (hx : x ∈ C.cycles n) : C.Homology n :=
  QuotientAddGroup.mk ⟨x, hx⟩

/-- Two cycles have the same class exactly when they differ by a boundary. -/
theorem homologyClass_eq_iff {n : Nat} {x y : A n} (hx : x ∈ C.cycles n) (hy : y ∈ C.cycles n) :
    C.homologyClass n x hx = C.homologyClass n y hy ↔ ∃ b, C.diff n b = y - x := by
  unfold homologyClass
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  show -x + y ∈ (C.diff n).range ↔ _
  rw [neg_add_eq_sub, AddMonoidHom.mem_range]

theorem homologyClass_eq_zero_iff {n : Nat} {x : A n} (hx : x ∈ C.cycles n) :
    C.homologyClass n x hx = 0 ↔ ∃ b, C.diff n b = x := by
  rw [show (0 : C.Homology n) = C.homologyClass n 0 (zero_mem _) from rfl, eq_comm,
    homologyClass_eq_iff, sub_zero]

/-- The complex with the group `B` in every degree and all differentials zero. -/
noncomputable def zeroDiff (B : Type u) [AddCommGroup B] : ChainComplexData (fun _ => B) where
  diff := fun _ => 0
  ddZero := fun _ _ => Path.refl _

/-- With zero differential every element is its own homology class. For `B ≠ 0` this complex
isn't covered by the law `d (d x) = x`. -/
theorem zeroDiff_class_injective (B : Type u) [AddCommGroup B] (n : Nat) {x y : B}
    (hx : x ∈ (zeroDiff B).cycles n) (hy : y ∈ (zeroDiff B).cycles n)
    (h : (zeroDiff B).homologyClass n x hx = (zeroDiff B).homologyClass n y hy) : x = y := by
  obtain ⟨b, hb⟩ := ((zeroDiff B).homologyClass_eq_iff hx hy).1 h
  have hb' : (0 : B) = y - x := hb
  exact (sub_eq_zero.1 hb'.symm).symm

end ChainComplexData

/-! ## Cochain Complex -/

/-- A cochain complex of abelian groups. -/
structure CochainComplexData (A : Nat → Type u) [∀ n, AddCommGroup (A n)] where
  /-- The differential. -/
  diff : ∀ n, A n →+ A (n + 1)
  /-- The square of the differential is zero. -/
  ddZero : ∀ (n : Nat) (x : A n), Path (diff (n + 1) (diff n x)) 0

namespace CochainComplexData

variable {A : Nat → Type u} [∀ n, AddCommGroup (A n)] (C : CochainComplexData A)

/-- The cocycles of degree `n`. -/
def cocycles (n : Nat) : AddSubgroup (A n) := (C.diff n).ker

/-- The coboundaries of degree `n`. In degree 0 only zero is one. -/
def coboundaries : ∀ n, AddSubgroup (A n)
  | 0 => ⊥
  | n + 1 => (C.diff n).range

theorem coboundaries_le_cocycles : ∀ n, C.coboundaries n ≤ C.cocycles n
  | 0 => bot_le
  | n + 1 => by
    rintro _ ⟨x, rfl⟩
    exact (C.ddZero n x).toEq

/-- The cohomology of a complex: cocycles modulo coboundaries. -/
abbrev Cohomology (n : Nat) : Type u :=
  C.cocycles n ⧸ (C.coboundaries n).addSubgroupOf (C.cocycles n)

/-- The class of a cocycle. -/
def cohomologyClass (n : Nat) (x : A n) (hx : x ∈ C.cocycles n) : C.Cohomology n :=
  QuotientAddGroup.mk ⟨x, hx⟩

theorem cohomologyClass_eq_iff {n : Nat} {x y : A n} (hx : x ∈ C.cocycles n)
    (hy : y ∈ C.cocycles n) :
    C.cohomologyClass n x hx = C.cohomologyClass n y hy ↔ y - x ∈ C.coboundaries n := by
  unfold cohomologyClass
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  show -x + y ∈ C.coboundaries n ↔ _
  rw [neg_add_eq_sub]

end CochainComplexData

/-! ## Chain Map -/

/-- A chain map: homomorphisms that commute with the differentials. -/
structure ChainMapData {A B : Nat → Type u} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
    (C : ChainComplexData A) (D : ChainComplexData B) where
  /-- The homomorphism in each degree. -/
  f : ∀ n, A n →+ B n
  /-- It commutes with the differentials. -/
  naturality : ∀ (n : Nat) (x : A (n + 1)), Path (f n (C.diff n x)) (D.diff n (f (n + 1) x))

namespace ChainMapData

section
variable {A B : Nat → Type u} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
  {C : ChainComplexData A} {D : ChainComplexData B}

theorem comm (φ : ChainMapData C D) (n : Nat) (x : A (n + 1)) :
    φ.f n (C.diff n x) = D.diff n (φ.f (n + 1) x) := (φ.naturality n x).toEq

/-- A chain map sends cycles to cycles. -/
theorem map_cycles (φ : ChainMapData C D) : ∀ (n : Nat) {x : A n}, x ∈ C.cycles n →
    φ.f n x ∈ D.cycles n
  | 0, _, _ => trivial
  | n + 1, x, hx => by
    show D.diff n (φ.f (n + 1) x) = 0
    rw [← φ.comm, show C.diff n x = 0 from hx, map_zero]

/-- The map on homology. -/
def homologyMap (φ : ChainMapData C D) (n : Nat) : C.Homology n →+ D.Homology n :=
  QuotientAddGroup.map _ _
    (((φ.f n).comp (C.cycles n).subtype).codRestrict (D.cycles n)
      (fun x => φ.map_cycles n x.2))
    (by
      rintro ⟨x, hx⟩ ⟨b, hb⟩
      exact ⟨φ.f (n + 1) b, by rw [← φ.comm, hb]; rfl⟩)

theorem homologyMap_class (φ : ChainMapData C D) (n : Nat) {x : A n} (hx : x ∈ C.cycles n) :
    φ.homologyMap n (C.homologyClass n x hx) =
      D.homologyClass n (φ.f n x) (φ.map_cycles n hx) := rfl

noncomputable def naturality_rweq (φ : ChainMapData C D) (n : Nat) (x : A (n + 1)) :
    RwEq (Path.trans (φ.naturality n x) (Path.refl _)) (φ.naturality n x) :=
  hom_right_unit _

noncomputable def idMap (C : ChainComplexData A) : ChainMapData C C where
  f := fun n => AddMonoidHom.id (A n)
  naturality := fun _ _ => Path.refl _

end

variable {A B E F : Nat → Type u} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
  [∀ n, AddCommGroup (E n)] [∀ n, AddCommGroup (F n)]
  {C : ChainComplexData A} {D : ChainComplexData B} {G : ChainComplexData E}

noncomputable def comp (φ : ChainMapData C D) (ψ : ChainMapData D G) : ChainMapData C G where
  f := fun n => (ψ.f n).comp (φ.f n)
  naturality := fun n x =>
    Path.trans
      (Path.congrArg (ψ.f n) (φ.naturality n x))
      (ψ.naturality n (φ.f (n + 1) x))

noncomputable def idCompPath (φ : ChainMapData C D) (n : Nat) (x : A n) :
    Path ((comp (idMap C) φ).f n x) (φ.f n x) :=
  Path.refl _

noncomputable def compIdPath (φ : ChainMapData C D) (n : Nat) (x : A n) :
    Path ((comp φ (idMap D)).f n x) (φ.f n x) :=
  Path.refl _

noncomputable def compAssocPath (φ : ChainMapData C D) (ψ : ChainMapData D G)
    {H : ChainComplexData F} (χ : ChainMapData G H) (n : Nat) (x : A n) :
    Path ((comp (comp φ ψ) χ).f n x) ((comp φ (comp ψ χ)).f n x) :=
  Path.refl _

/-- Homology is a functor. -/
theorem homologyMap_comp (φ : ChainMapData C D) (ψ : ChainMapData D G) (n : Nat)
    (z : C.Homology n) : (comp φ ψ).homologyMap n z = ψ.homologyMap n (φ.homologyMap n z) := by
  induction z using QuotientAddGroup.induction_on with
  | H x => rfl

theorem homologyMap_id (n : Nat) (z : C.Homology n) : (idMap C).homologyMap n z = z := by
  induction z using QuotientAddGroup.induction_on with
  | H x => rfl

end ChainMapData

/-! ## Chain Homotopy -/

/-- A chain homotopy from `f` to `g`: homomorphisms `s n : A n → B (n + 1)` with
`d s + s d = f - g`. In degree 0 the second term is missing, because there is no degree -1. -/
structure ChainHomotopyData {A B : Nat → Type u} [∀ n, AddCommGroup (A n)]
    [∀ n, AddCommGroup (B n)] {C : ChainComplexData A} {D : ChainComplexData B}
    (f g : ChainMapData C D) where
  /-- The homotopy operator. -/
  s : ∀ n, A n →+ B (n + 1)
  /-- The equation in degree 0. -/
  htpyZero : ∀ x : A 0, Path (D.diff 0 (s 0 x)) (f.f 0 x - g.f 0 x)
  /-- The equation in positive degrees. -/
  htpy : ∀ (n : Nat) (x : A (n + 1)),
    Path (D.diff (n + 1) (s (n + 1) x) + s n (C.diff n x)) (f.f (n + 1) x - g.f (n + 1) x)

namespace ChainHomotopyData

variable {A B : Nat → Type u} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
  {C : ChainComplexData A} {D : ChainComplexData B} {f g : ChainMapData C D}

/-- On a cycle the two maps differ by a boundary. -/
theorem on_cycles (H : ChainHomotopyData f g) : ∀ (n : Nat) {x : A n}, x ∈ C.cycles n →
    D.diff n (H.s n x) = f.f n x - g.f n x
  | 0, x, _ => (H.htpyZero x).toEq
  | n + 1, x, hx => by
    have h := (H.htpy n x).toEq
    rwa [show C.diff n x = 0 from hx, map_zero, add_zero] at h

/-- Homotopic maps agree on homology. -/
theorem homologyMap_eq (H : ChainHomotopyData f g) (n : Nat) (z : C.Homology n) :
    f.homologyMap n z = g.homologyMap n z := by
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    exact ((D.homologyClass_eq_iff (g.map_cycles n x.2) (f.map_cycles n x.2)).2
      ⟨H.s n x.1, H.on_cycles n x.2⟩).symm

/-- On the complex with zero differentials only equal maps are homotopic. -/
theorem zeroDiff_eq {M : Type u} [AddCommGroup M]
    {f g : ChainMapData (ChainComplexData.zeroDiff M) (ChainComplexData.zeroDiff M)}
    (H : ChainHomotopyData f g) (x : M) : f.f 0 x = g.f 0 x :=
  (sub_eq_zero.1 (H.htpyZero x).toEq.symm)

end ChainHomotopyData

/-! ## Short Exact Sequence -/

/-- A short exact sequence `0 → A → B → C → 0` of abelian groups. -/
structure SESData (A : Type u) (B : Type v) (C : Type w) [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] where
  /-- The inclusion. -/
  f : A →+ B
  /-- The projection. -/
  g : B →+ C
  /-- The composite is zero. -/
  exact : ∀ x : A, Path (g (f x)) 0
  /-- The inclusion is injective. -/
  fInject : ∀ x : A, Path (f x) 0 → Path x 0
  /-- The kernel of `g` lies in the image of `f`. -/
  exactConv : ∀ y : B, Path (g y) 0 → (pre : A) × Path (f pre) y
  /-- The projection is surjective. -/
  gSurject : ∀ z : C, (pre : B) × Path (g pre) z

namespace SESData

variable {A : Type u} {B : Type v} {C : Type w} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] (S : SESData A B C)

noncomputable def gfZero (x : A) : Path (S.g (S.f x)) 0 := S.exact x

theorem f_injective : Function.Injective S.f :=
  (injective_iff_map_eq_zero S.f).2 fun x hx => (S.fInject x (Path.stepChain hx)).toEq

theorem g_surjective : Function.Surjective S.g :=
  fun z => ⟨(S.gSurject z).1, (S.gSurject z).2.toEq⟩

/-- The kernel of `g` is the image of `f`. -/
theorem g_eq_zero_iff (y : B) : S.g y = 0 ↔ ∃ x, S.f x = y :=
  ⟨fun h => ⟨_, (S.exactConv y (Path.stepChain h)).2.toEq⟩, fun ⟨x, hx⟩ => by
    rw [← hx, (S.exact x).toEq]⟩

noncomputable def exactRoundtrip (x : A) :
    Path (S.f (S.exactConv (S.f x) (S.exact x)).1) (S.f x) :=
  (S.exactConv (S.f x) (S.exact x)).2

/-- The preimage chosen for `f x` is `x`. -/
theorem exactConv_f (x : A) : (S.exactConv (S.f x) (S.exact x)).1 = x :=
  S.f_injective (S.exactRoundtrip x).toEq

noncomputable def exact_rweq (x : A) :
    RwEq (Path.trans (S.exact x) (Path.refl _)) (S.exact x) :=
  hom_right_unit _

/-- A short exact sequence from the usual conditions. -/
noncomputable def ofExact (f : A →+ B) (g : B →+ C) (hf : Function.Injective f)
    (hfg : ∀ y, g y = 0 ↔ ∃ x, f x = y) (hg : Function.Surjective g) : SESData A B C where
  f := f
  g := g
  exact := fun x => Path.stepChain ((hfg _).2 ⟨x, rfl⟩)
  fInject := fun x h => Path.stepChain (hf (h.toEq.trans (map_zero f).symm))
  exactConv := fun y h => ⟨((hfg y).1 h.toEq).choose,
    Path.stepChain ((hfg y).1 h.toEq).choose_spec⟩
  gSurject := fun z => ⟨(hg z).choose, Path.stepChain (hg z).choose_spec⟩

/-- `0 → ℤ → ℤ → ℤ/m → 0` with multiplication by `m > 0`. -/
noncomputable def mulInt (m : Nat) (hm : 0 < m) : SESData ℤ ℤ (ZMod m) :=
  ofExact (AddMonoidHom.mulLeft (m : ℤ)) (Int.castAddHom (ZMod m))
    (fun a b h => mul_left_cancel₀ (Int.natCast_ne_zero.2 hm.ne') h)
    (fun y => by
      show ((y : ZMod m) = 0) ↔ ∃ x : ℤ, (m : ℤ) * x = y
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨fun ⟨x, hx⟩ => ⟨x, hx.symm⟩, fun ⟨x, hx⟩ => ⟨x, hx.symm⟩⟩)
    ZMod.intCast_surjective

end SESData

/-! ## Snake Lemma -/

/-- A map between two short exact sequences. -/
structure SnakeData (A B C A' B' C' : Type u) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C'] where
  topSES : SESData A B C
  botSES : SESData A' B' C'
  α : A →+ A'
  β : B →+ B'
  γ : C →+ C'
  leftSq : ∀ x : A, Path (β (topSES.f x)) (botSES.f (α x))
  rightSq : ∀ x : B, Path (γ (topSES.g x)) (botSES.g (β x))

namespace SnakeData

variable {A B C A' B' C' : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C'] (S : SnakeData A B C A' B' C')

noncomputable def outerRect (x : A) :
    Path (S.γ (S.topSES.g (S.topSES.f x))) (S.botSES.g (S.botSES.f (S.α x))) :=
  Path.trans (S.rightSq (S.topSES.f x)) (Path.congrArg S.botSES.g (S.leftSq x))

noncomputable def outerRectZeroTop (x : A) :
    Path (S.γ (S.topSES.g (S.topSES.f x))) (S.γ 0) :=
  Path.congrArg S.γ (S.topSES.exact x)

noncomputable def outerRectZeroBot (x : A) :
    Path (S.botSES.g (S.botSES.f (S.α x))) 0 :=
  S.botSES.exact (S.α x)

/-- If `lift` is a preimage of `x` in the kernel of `γ`, then `β lift` is in the kernel of the
lower projection, so it comes from `A'`. -/
noncomputable def snakeLiftPath (x : C) (hx : Path (S.γ x) 0)
    (lift : B) (hlift : Path (S.topSES.g lift) x) :
    Path (S.botSES.g (S.β lift)) 0 :=
  Path.trans (Path.symm (S.rightSq lift))
    (Path.trans (Path.congrArg S.γ hlift) hx)

/-- Every element of the kernel of `γ` has a preimage `b`, and `β b` comes from `A'`. -/
theorem exists_connect (x : C) (hx : S.γ x = 0) :
    ∃ (b : B) (a : A'), S.topSES.g b = x ∧ S.botSES.f a = S.β b := by
  obtain ⟨b, hb⟩ := S.topSES.g_surjective x
  obtain ⟨a, ha⟩ := (S.botSES.g_eq_zero_iff (S.β b)).1
    (S.snakeLiftPath x (Path.stepChain hx) b (Path.stepChain hb)).toEq
  exact ⟨b, a, hb, ha⟩

/-- Two choices give elements of `A'` that differ by a value of `α`. -/
theorem connect_unique {b b' : B} {a a' : A'} (hb : S.topSES.g b = S.topSES.g b')
    (h : S.botSES.f a = S.β b) (h' : S.botSES.f a' = S.β b') :
    (QuotientAddGroup.mk a : A' ⧸ S.α.range) = QuotientAddGroup.mk a' := by
  obtain ⟨x, hx⟩ := (S.topSES.g_eq_zero_iff (b' - b)).1 (by rw [map_sub, hb, sub_self])
  refine QuotientAddGroup.eq.2 ⟨x, S.botSES.f_injective ?_⟩
  rw [← (S.leftSq x).toEq, hx, map_sub, map_add, map_neg, h, h']
  abel

/-- The connecting homomorphism of the snake lemma, from the kernel of `γ` to the cokernel
of `α`. -/
noncomputable def snakeConnect : S.γ.ker →+ A' ⧸ S.α.range where
  toFun := fun x => QuotientAddGroup.mk (S.exists_connect x.1 x.2).choose_spec.choose
  map_zero' := by
    have h := (S.exists_connect 0 (map_zero S.γ)).choose_spec.choose_spec
    exact S.connect_unique (b' := 0) (a' := 0) (h.1.trans (map_zero _).symm) h.2
      ((map_zero _).trans (map_zero _).symm)
  map_add' := by
    intro x y
    have hx := (S.exists_connect x.1 x.2).choose_spec.choose_spec
    have hy := (S.exists_connect y.1 y.2).choose_spec.choose_spec
    have h := (S.exists_connect (x + y).1 (x + y).2).choose_spec.choose_spec
    refine S.connect_unique (h.1.trans ?_) h.2 ((map_add _ _ _).trans ?_)
      (b' := (S.exists_connect x.1 x.2).choose + (S.exists_connect y.1 y.2).choose)
    · rw [map_add, hx.1, hy.1]; rfl
    · rw [hx.2, hy.2, map_add]

/-- The connecting homomorphism computed with any preimage. -/
theorem snakeConnect_eq (x : S.γ.ker) {b : B} {a : A'} (hb : S.topSES.g b = x.1)
    (ha : S.botSES.f a = S.β b) : S.snakeConnect x = QuotientAddGroup.mk a := by
  have h := (S.exists_connect x.1 x.2).choose_spec.choose_spec
  exact S.connect_unique (h.1.trans hb.symm) h.2 ha

/-- The value of the connecting homomorphism doesn't depend on the preimages. -/
noncomputable def snakeWellDef (x : S.γ.ker) {b b' : B} {a a' : A'}
    (hb : Path (S.topSES.g b) x.1) (ha : Path (S.botSES.f a) (S.β b))
    (hb' : Path (S.topSES.g b') x.1) (ha' : Path (S.botSES.f a') (S.β b')) :
    Path (QuotientAddGroup.mk a : A' ⧸ S.α.range) (QuotientAddGroup.mk a') :=
  Path.trans (Path.symm (Path.stepChain (S.snakeConnect_eq x hb.toEq ha.toEq)))
    (Path.stepChain (S.snakeConnect_eq x hb'.toEq ha'.toEq))

/-- The snake lemma at the kernel of `γ`: the connecting homomorphism is zero exactly on the
images of the kernel of `β`. -/
theorem snake_exact_ker (x : S.γ.ker) :
    S.snakeConnect x = 0 ↔ ∃ b, S.β b = 0 ∧ S.topSES.g b = x.1 := by
  constructor
  · intro h
    obtain ⟨b, a, hb, ha⟩ := S.exists_connect x.1 x.2
    rw [S.snakeConnect_eq x hb ha, QuotientAddGroup.eq_zero_iff] at h
    obtain ⟨y, hy⟩ := h
    refine ⟨b - S.topSES.f y, ?_, ?_⟩
    · rw [map_sub, (S.leftSq y).toEq, hy, ha, sub_self]
    · rw [map_sub, (S.topSES.exact y).toEq, sub_zero, hb]
  · rintro ⟨b, hb, hx⟩
    exact S.snakeConnect_eq x hx (a := 0) (by rw [map_zero, hb])

/-- The snake lemma at the cokernel of `α`: a class is a value of the connecting homomorphism
exactly when it becomes zero in the cokernel of `β`. -/
theorem snake_exact_coker (a : A') :
    (∃ x, S.snakeConnect x = QuotientAddGroup.mk a) ↔ ∃ b, S.β b = S.botSES.f a := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨b, a', hb, ha'⟩ := S.exists_connect x.1 x.2
    rw [S.snakeConnect_eq x hb ha', QuotientAddGroup.eq] at hx
    obtain ⟨y, hy⟩ := hx
    refine ⟨b + S.topSES.f y, ?_⟩
    rw [map_add, (S.leftSq y).toEq, hy, map_add, map_neg, ha']
    abel
  · rintro ⟨b, hb⟩
    exact ⟨⟨S.topSES.g b, by
      show S.γ (S.topSES.g b) = 0
      rw [(S.rightSq b).toEq, hb, (S.botSES.exact a).toEq]⟩, S.snakeConnect_eq _ rfl hb.symm⟩

noncomputable def outerRect_rweq (x : A) :
    RwEq (Path.trans (S.outerRect x) (Path.refl _)) (S.outerRect x) :=
  hom_right_unit _

noncomputable def snake_roundtrip (x : C) (hx : Path (S.γ x) 0)
    (lift : B) (hlift : Path (S.topSES.g lift) x) :
    RwEq
      (Path.trans (S.snakeLiftPath x hx lift hlift)
        (Path.symm (S.snakeLiftPath x hx lift hlift)))
      (Path.refl _) :=
  hom_inverse_cancel _

/-- Multiplication by 2 on `0 → ℤ → ℤ → ℤ/2 → 0`. -/
noncomputable def doubling : SnakeData ℤ ℤ (ZMod 2) ℤ ℤ (ZMod 2) where
  topSES := SESData.mulInt 2 (by decide)
  botSES := SESData.mulInt 2 (by decide)
  α := AddMonoidHom.mulLeft 2
  β := AddMonoidHom.mulLeft 2
  γ := 0
  leftSq := fun _ => Path.refl _
  rightSq := fun x => Path.stepChain (by
    show (0 : ZMod 2) = ((2 * x : ℤ) : ZMod 2)
    rw [Int.cast_mul]
    exact (zero_mul _).symm)

/-- Its connecting homomorphism isn't zero: it sends the class of 1 to the class of 1. -/
theorem doubling_connect_ne_zero : doubling.snakeConnect ⟨1, rfl⟩ ≠ 0 := by
  intro h
  obtain ⟨b, hb, h1⟩ := (doubling.snake_exact_ker _).1 h
  have hb' : (2 : ℤ) * b = 0 := hb
  have h1' : ((b : ℤ) : ZMod 2) = 1 := h1
  rw [show b = 0 by omega] at h1'
  exact absurd h1' (by decide)

end SnakeData

/-! ## Five Lemma -/

/-- Two rows `A → B → C` that are exact at `B`, and a map between them. -/
structure FiveLemmaSquare (A B C A' B' C' : Type u) [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C'] where
  tf : A →+ B
  tg : B →+ C
  bf : A' →+ B'
  bg : B' →+ C'
  v1 : A →+ A'
  v2 : B →+ B'
  v3 : C →+ C'
  sq1 : ∀ x : A, Path (v2 (tf x)) (bf (v1 x))
  sq2 : ∀ x : B, Path (v3 (tg x)) (bg (v2 x))
  topExact : ∀ x : A, Path (tg (tf x)) 0
  botExact : ∀ x : A', Path (bg (bf x)) 0
  /-- The kernel of `tg` lies in the image of `tf`. -/
  topExactConv : ∀ y : B, tg y = 0 → ∃ x, tf x = y
  /-- The kernel of `bg` lies in the image of `bf`. -/
  botExactConv : ∀ y : B', bg y = 0 → ∃ x, bf x = y

namespace FiveLemmaSquare

variable {A B C A' B' C' : Type u} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
    (F : FiveLemmaSquare A B C A' B' C')

noncomputable def outerRect (x : A) :
    Path (F.v3 (F.tg (F.tf x))) (F.bg (F.bf (F.v1 x))) :=
  Path.trans (F.sq2 (F.tf x)) (Path.congrArg F.bg (F.sq1 x))

noncomputable def outerRectZeroTop (x : A) :
    Path (F.v3 (F.tg (F.tf x))) (F.v3 0) :=
  Path.congrArg F.v3 (F.topExact x)

noncomputable def outerRectZeroBot (x : A) :
    Path (F.bg (F.bf (F.v1 x))) 0 :=
  F.botExact (F.v1 x)

/-- The five lemma, injectivity, for short sequences: if `v1`, `v3` and the lower inclusion are
injective, the middle map has kernel zero. -/
noncomputable def fiveInject (h1 : Function.Injective F.v1) (h3 : Function.Injective F.v3)
    (hf : Function.Injective F.bf) (x : B) (hx : Path (F.v2 x) 0) : Path x 0 :=
  Path.stepChain (by
    have h : F.tg x = 0 := h3 (by rw [(F.sq2 x).toEq, hx.toEq, map_zero, map_zero])
    obtain ⟨a, ha⟩ := F.topExactConv x h
    have h' : a = 0 := h1 (hf (by
      rw [← (F.sq1 a).toEq, ha, hx.toEq, map_zero, map_zero]))
    rw [← ha, h', map_zero])

/-- The five lemma, surjectivity, for short sequences: if `v1`, `v3` and the upper projection are
surjective, so is the middle map. -/
theorem fiveSurject (h1 : Function.Surjective F.v1) (h3 : Function.Surjective F.v3)
    (hg : Function.Surjective F.tg) : Function.Surjective F.v2 := by
  intro y
  obtain ⟨c, hc⟩ := h3 (F.bg y)
  obtain ⟨b, hb⟩ := hg c
  obtain ⟨a', ha'⟩ := F.botExactConv (y - F.v2 b) (by
    rw [map_sub, ← (F.sq2 b).toEq, hb, hc, sub_self])
  obtain ⟨a, ha⟩ := h1 a'
  exact ⟨b + F.tf a, by rw [map_add, (F.sq1 a).toEq, ha, ha', add_sub_cancel]⟩

noncomputable def outerRect_rweq (x : A) :
    RwEq (Path.trans (F.outerRect x) (Path.refl _)) (F.outerRect x) :=
  hom_right_unit _

noncomputable def five_coherence (x : A) :
    RwEq
      (Path.trans (F.outerRectZeroTop x) (Path.refl _))
      (F.outerRectZeroTop x) :=
  hom_right_unit _

end FiveLemmaSquare

/-! ## Resolutions -/

/-- A projective resolution `… → A 1 → A 0 → M → 0` of an abelian group: the terms are
projective, the augmentation is surjective, and the sequence is exact. -/
structure ProjResData (M : Type u) [AddCommGroup M] (A : Nat → Type u)
    [∀ n, AddCommGroup (A n)] where
  /-- The complex. -/
  chain : ChainComplexData A
  /-- Its terms are projective. -/
  projective : ∀ n, Module.Projective ℤ (A n)
  /-- The augmentation. -/
  augment : A 0 →+ M
  /-- The augmentation is zero on boundaries. -/
  augDZero : ∀ x : A 1, Path (augment (chain.diff 0 x)) 0
  /-- The augmentation is surjective. -/
  augSurject : Function.Surjective augment
  /-- The kernel of the augmentation consists of boundaries. -/
  augExact : ∀ x, augment x = 0 → ∃ y, chain.diff 0 y = x
  /-- In positive degrees every cycle is a boundary. -/
  acyclic : ∀ n x, chain.diff n x = 0 → ∃ y, chain.diff (n + 1) y = x

namespace ProjResData

section
variable {M : Type u} [AddCommGroup M] {A : Nat → Type u} [∀ n, AddCommGroup (A n)]
  (P : ProjResData M A)

noncomputable def augmentedDdZero (x : A 1) : Path (P.augment (P.chain.diff 0 x)) 0 :=
  P.augDZero x

noncomputable def augDZero_rweq (x : A 1) :
    RwEq (Path.trans (P.augDZero x) (Path.refl _)) (P.augDZero x) :=
  hom_right_unit _

/-- The elements that the next map to the left sends to zero. -/
def IsClosed : ∀ n, A n → Prop
  | 0, x => P.augment x = 0
  | n + 1, x => P.chain.diff n x = 0

theorem exists_of_isClosed : ∀ (n : Nat) (x : A n), P.IsClosed n x →
    ∃ y, P.chain.diff n y = x
  | 0 => P.augExact
  | n + 1 => P.acyclic n

theorem isClosed_diff : ∀ (n : Nat) (y : A (n + 1)), P.IsClosed n (P.chain.diff n y)
  | 0, y => (P.augDZero y).toEq
  | n + 1, y => P.chain.dd n y

end

section
variable {M N : Type u} [AddCommGroup M] [AddCommGroup N] {A B : Nat → Type u}
  [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)] (P : ProjResData M A)
  (Q : ProjResData N B)

/-- The chain map `f` lies over the homomorphism `φ` of the resolved groups. -/
def Lifts (φ : M →+ N) (f : ChainMapData P.chain Q.chain) : Prop :=
  ∀ x, Q.augment (f.f 0 x) = φ (P.augment x)

/-- Comparison theorem, existence: every homomorphism lifts to a chain map of the
resolutions. -/
theorem exists_lift (φ : M →+ N) : ∃ f : ChainMapData P.chain Q.chain, P.Lifts Q φ f := by
  obtain ⟨s, h0, hs⟩ := exists_sequence (X := fun n => A n →+ B n)
    (fun n f => (∀ y, Q.IsClosed n (f (P.chain.diff n y))) ∧
      match n, f with
      | 0, f => ∀ x, Q.augment (f x) = φ (P.augment x)
      | _ + 1, _ => True)
    (fun n f f' => ∀ x, f (P.chain.diff n x) = Q.chain.diff n (f' x))
    (by
      obtain ⟨k, hk⟩ := projective_lift (P.projective 0) Q.augment (φ.comp P.augment)
        (fun p => Q.augSurject _)
      refine ⟨k, fun y => ?_, hk⟩
      show Q.augment (k (P.chain.diff 0 y)) = 0
      rw [hk]
      show φ (P.augment (P.chain.diff 0 y)) = 0
      rw [(P.augDZero y).toEq, map_zero])
    (by
      rintro n f ⟨hf, -⟩
      obtain ⟨k, hk⟩ := projective_lift (P.projective (n + 1)) (Q.chain.diff n)
        (f.comp (P.chain.diff n)) (fun p => Q.exists_of_isClosed n _ (hf p))
      refine ⟨k, fun x => (hk x).symm, fun y => ?_, trivial⟩
      show Q.chain.diff n (k (P.chain.diff (n + 1) y)) = 0
      rw [hk]
      show f (P.chain.diff n (P.chain.diff (n + 1) y)) = 0
      rw [P.chain.dd, map_zero])
  exact ⟨⟨s, fun n x => Path.stepChain (hs n x)⟩, h0.2⟩

/-- Comparison theorem, uniqueness: two lifts of the same homomorphism are chain homotopic. -/
theorem lift_homotopic (φ : M →+ N) {f g : ChainMapData P.chain Q.chain}
    (hf : P.Lifts Q φ f) (hg : P.Lifts Q φ g) : Nonempty (ChainHomotopyData f g) := by
  let h : ∀ n, A n →+ B n := fun n => f.f n - g.f n
  have hcomm : ∀ n x, h n (P.chain.diff n x) = Q.chain.diff n (h (n + 1) x) := fun n x => by
    show f.f n _ - g.f n _ = Q.chain.diff n (f.f (n + 1) x - g.f (n + 1) x)
    rw [f.comm, g.comm, map_sub]
  obtain ⟨s, h0, hs⟩ := exists_sequence (X := fun n => A n →+ B (n + 1))
    (fun n s => (∀ x, Q.chain.diff n (h (n + 1) x - s (P.chain.diff n x)) = 0) ∧
      match n, s with
      | 0, s => ∀ x, Q.chain.diff 0 (s x) = h 0 x
      | _ + 1, _ => True)
    (fun n s s' => ∀ x, Q.chain.diff (n + 1) (s' x) = h (n + 1) x - s (P.chain.diff n x))
    (by
      obtain ⟨k, hk⟩ := projective_lift (P.projective 0) (Q.chain.diff 0) (h 0) (fun p =>
        Q.augExact _ (by
          show Q.augment (f.f 0 p - g.f 0 p) = 0
          rw [map_sub, hf, hg, sub_self]))
      refine ⟨k, fun x => ?_, hk⟩
      rw [map_sub, hk, hcomm, sub_self])
    (by
      rintro n s ⟨hs, -⟩
      obtain ⟨k, hk⟩ := projective_lift (P.projective (n + 1)) (Q.chain.diff (n + 1))
        (h (n + 1) - s.comp (P.chain.diff n)) (fun p => Q.acyclic n _ (hs p))
      refine ⟨k, hk, fun x => ?_, trivial⟩
      rw [map_sub, hk, ← hcomm]
      show _ - (h (n + 1) (P.chain.diff (n + 1) x) - s (P.chain.diff n (P.chain.diff (n + 1) x)))
        = 0
      rw [P.chain.dd, map_zero, sub_zero, sub_self])
  refine ⟨⟨s, fun x => Path.stepChain (h0.2 x), fun n x => Path.stepChain ?_⟩⟩
  rw [hs, sub_add_cancel]
  rfl

end

end ProjResData

/-- The terms of the resolution `0 → ℤ → ℤ → ℤ/m → 0`. -/
def CyclicTerm : Nat → Type
  | 0 => ℤ
  | 1 => ℤ
  | _ + 2 => PUnit

instance : ∀ n, AddCommGroup (CyclicTerm n)
  | 0 => inferInstanceAs (AddCommGroup ℤ)
  | 1 => inferInstanceAs (AddCommGroup ℤ)
  | _ + 2 => inferInstanceAs (AddCommGroup PUnit)

/-- The resolution of `ℤ/m` by multiplication by `m > 0`. -/
noncomputable def cyclicResolution (m : Nat) (hm : 0 < m) :
    ProjResData (ZMod m) CyclicTerm where
  chain :=
    { diff := fun n => match n with
        | 0 => (AddMonoidHom.mulLeft (m : ℤ) : ℤ →+ ℤ)
        | 1 => (0 : PUnit →+ ℤ)
        | _ + 2 => (0 : PUnit →+ PUnit)
      ddZero := fun n x => Path.stepChain (match n with
        | 0 => mul_zero (m : ℤ)
        | 1 => rfl
        | _ + 2 => rfl) }
  projective := fun n => match n with
    | 0 => inferInstanceAs (Module.Projective ℤ ℤ)
    | 1 => inferInstanceAs (Module.Projective ℤ ℤ)
    | _ + 2 => inferInstanceAs (Module.Projective ℤ PUnit)
  augment := (Int.castAddHom (ZMod m) : ℤ →+ ZMod m)
  augDZero := fun x => (SESData.mulInt m hm).exact x
  augSurject := (SESData.mulInt m hm).g_surjective
  augExact := fun x hx => ((SESData.mulInt m hm).g_eq_zero_iff x).1 hx
  acyclic := fun n x hx => match n, x, hx with
    | 0, (x : ℤ), hx => ⟨PUnit.unit, ((SESData.mulInt m hm).f_injective
        (hx.trans (map_zero (SESData.mulInt m hm).f).symm)).symm⟩
    | _ + 1, _, _ => ⟨PUnit.unit, rfl⟩

/-- The terms of the resolution of `ℤ` by itself. -/
def PointTerm : Nat → Type
  | 0 => ℤ
  | _ + 1 => PUnit

instance : ∀ n, AddCommGroup (PointTerm n)
  | 0 => inferInstanceAs (AddCommGroup ℤ)
  | _ + 1 => inferInstanceAs (AddCommGroup PUnit)

/-- The integers are their own resolution. -/
noncomputable def intResolution : ProjResData ℤ PointTerm where
  chain :=
    { diff := fun n => match n with
        | 0 => (0 : PUnit →+ ℤ)
        | _ + 1 => (0 : PUnit →+ PUnit)
      ddZero := fun n x => Path.stepChain (match n with
        | 0 => rfl
        | _ + 1 => rfl) }
  projective := fun n => match n with
    | 0 => inferInstanceAs (Module.Projective ℤ ℤ)
    | _ + 1 => inferInstanceAs (Module.Projective ℤ PUnit)
  augment := AddMonoidHom.id ℤ
  augDZero := fun _ => Path.refl _
  augSurject := fun x => ⟨x, rfl⟩
  augExact := fun _ hx => ⟨PUnit.unit, hx.symm⟩
  acyclic := fun _ _ _ => ⟨PUnit.unit, rfl⟩

/-! ### Complexes of multiplications

Complexes with `ℤ` in every degree, whose differentials are multiplications by integers. They
show what exactness in positive degrees adds to the homology in degree 0. -/

/-- The complex `… → ℤ → ℤ → ℤ` whose differential from degree `n + 1` to degree `n` is the
multiplication by `c n`. -/
noncomputable def mulComplex (c : Nat → ℤ) (h : ∀ n, c n * c (n + 1) = 0) :
    ChainComplexData (fun _ => ℤ) where
  diff := fun n => AddMonoidHom.mulLeft (c n)
  ddZero := fun n x => Path.stepChain (by
    show c n * (c (n + 1) * x) = 0
    rw [← mul_assoc, h, zero_mul])

theorem mulComplex_diff (c : Nat → ℤ) (h : ∀ n, c n * c (n + 1) = 0) (n : Nat) (x : ℤ) :
    (mulComplex c h).diff n x = c n * x := rfl

/-- The multiplications by `c 0, c 1, …` are the differentials of a complex exactly if the
products of consecutive factors are zero. -/
theorem exists_mulComplex_iff (c : Nat → ℤ) :
    (∃ C : ChainComplexData (fun _ => ℤ), ∀ n x, C.diff n x = c n * x) ↔
      ∀ n, c n * c (n + 1) = 0 := by
  constructor
  · rintro ⟨C, hC⟩ n
    have h1 := C.dd n (1 : ℤ)
    rwa [hC, hC, mul_one] at h1
  · intro h
    exact ⟨mulComplex c h, fun _ _ => rfl⟩

/-- If every factor 0 is followed by a unit, `mulComplex c h` resolves its homology in
degree 0. -/
noncomputable def mulResolution (c : Nat → ℤ) (h : ∀ n, c n * c (n + 1) = 0)
    (hc : ∀ n, c n = 0 → IsUnit (c (n + 1))) :
    ProjResData (ℤ ⧸ (mulComplex c h).boundaries 0) (fun _ => ℤ) where
  chain := mulComplex c h
  projective := fun _ => inferInstanceAs (Module.Projective ℤ ℤ)
  augment := QuotientAddGroup.mk' _
  augDZero := fun x => Path.stepChain ((QuotientAddGroup.eq_zero_iff _).2 ⟨x, rfl⟩)
  augSurject := QuotientAddGroup.mk'_surjective _
  augExact := fun x hx => (QuotientAddGroup.eq_zero_iff x).1 hx
  acyclic := fun n x hx => by
    have h1 : c n * x = 0 := hx
    rcases mul_eq_zero.1 h1 with h2 | h2
    · obtain ⟨u, hu⟩ := hc n h2
      refine ⟨(↑u⁻¹ : ℤ) * x, ?_⟩
      show c (n + 1) * ((↑u⁻¹ : ℤ) * x) = x
      rw [← hu, Units.mul_inv_cancel_left]
    · exact ⟨0, by rw [map_zero, h2]⟩

/-- A complex of multiplications resolves some group exactly if every factor 0 is followed by a
unit, that is by `1` or `-1`. -/
theorem mulComplex_isResolution_iff (c : Nat → ℤ) (h : ∀ n, c n * c (n + 1) = 0) :
    (∃ (M : Type) (_ : AddCommGroup M) (P : ProjResData M (fun _ => ℤ)),
      P.chain = mulComplex c h) ↔ ∀ n, c n = 0 → IsUnit (c (n + 1)) := by
  constructor
  · rintro ⟨M, _, P, hP⟩ n hn
    have h1 := P.acyclic n
    rw [hP] at h1
    obtain ⟨y, hy⟩ := h1 (1 : ℤ) (show c n * 1 = 0 by rw [hn, zero_mul])
    exact IsUnit.of_mul_eq_one y hy
  · intro hc
    exact ⟨_, _, mulResolution c h hc, rfl⟩

/-- The factors `2, 0, 2, 0, …`. -/
def doublingFactor (n : Nat) : ℤ := if n % 2 = 0 then 2 else 0

/-- The factors `2, 0, 1, 0, 1, 0, …`. -/
def resolvingFactor (n : Nat) : ℤ := if n = 0 then 2 else if n % 2 = 0 then 1 else 0

theorem doublingFactor_mul_succ (n : Nat) : doublingFactor n * doublingFactor (n + 1) = 0 := by
  unfold doublingFactor
  split_ifs <;> first | contradiction | omega

theorem resolvingFactor_mul_succ (n : Nat) :
    resolvingFactor n * resolvingFactor (n + 1) = 0 := by
  unfold resolvingFactor
  split_ifs <;> first | contradiction | omega

/-- The complex with the factors `2, 0, 2, 0, …`. -/
noncomputable def doublingComplex : ChainComplexData (fun _ => ℤ) :=
  mulComplex doublingFactor doublingFactor_mul_succ

/-- The complex with the factors `2, 0, 1, 0, 1, 0, …`. -/
noncomputable def resolvingComplex : ChainComplexData (fun _ => ℤ) :=
  mulComplex resolvingFactor resolvingFactor_mul_succ

/-- The two complexes have the same boundaries in degree 0, the even integers, and so the same
homology in degree 0. -/
theorem mem_boundaries_zero_iff (x : ℤ) :
    (x ∈ doublingComplex.boundaries 0 ↔ Even x) ∧
      (x ∈ resolvingComplex.boundaries 0 ↔ Even x) := by
  have key : (∃ y : ℤ, 2 * y = x) ↔ Even x := by
    rw [even_iff_two_dvd]
    exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩
  exact ⟨key, key⟩

/-- The complex with the factors `2, 0, 1, 0, 1, 0, …` is a resolution. -/
theorem resolvingComplex_isResolution :
    ∃ (M : Type) (_ : AddCommGroup M) (P : ProjResData M (fun _ => ℤ)),
      P.chain = resolvingComplex := by
  refine (mulComplex_isResolution_iff _ _).2 fun n hn => ?_
  have h1 : resolvingFactor (n + 1) = 1 := by
    unfold resolvingFactor at hn ⊢
    split_ifs at hn ⊢ <;> first | contradiction | omega
  rw [h1]
  exact isUnit_one

/-- The complex with the factors `2, 0, 2, 0, …` has the same homology in degree 0, but it isn't
a resolution of any group. -/
theorem doublingComplex_not_isResolution :
    ¬ ∃ (M : Type) (_ : AddCommGroup M) (P : ProjResData M (fun _ => ℤ)),
      P.chain = doublingComplex := by
  intro h
  have h1 : IsUnit (2 : ℤ) := (mulComplex_isResolution_iff _ _).1 h 1 rfl
  exact absurd (Int.isUnit_iff.1 h1) (by decide)

/-- In degree 2 the class of 1 isn't zero in the homology of the complex with the factors
`2, 0, 2, 0, …`, and the homology of the other complex is zero. So no chain map from the first
to the second is injective on homology in degree 2. -/
theorem doubling_homologyMap_not_injective (φ : ChainMapData doublingComplex resolvingComplex) :
    ¬ Function.Injective (φ.homologyMap 2) := by
  intro h
  have h1 : (1 : ℤ) ∈ doublingComplex.cycles 2 := show (0 : ℤ) * 1 = 0 from rfl
  have h2 : φ.homologyMap 2 (doublingComplex.homologyClass 2 (1 : ℤ) h1) = 0 := by
    rw [ChainMapData.homologyMap_class, ChainComplexData.homologyClass_eq_zero_iff]
    exact ⟨φ.f 2 (1 : ℤ), show (1 : ℤ) * φ.f 2 (1 : ℤ) = _ from one_mul _⟩
  obtain ⟨b, hb⟩ :=
    (doublingComplex.homologyClass_eq_zero_iff h1).1 (h (h2.trans (map_zero _).symm))
  have h3 : (2 : ℤ) * b = 1 := hb
  omega

/-- The two complexes aren't homotopy equivalent: no composite through the second complex is
homotopic to the identity of the first. -/
theorem doubling_not_homotopyEquiv_resolving :
    ¬ ∃ (φ : ChainMapData doublingComplex resolvingComplex)
        (ψ : ChainMapData resolvingComplex doublingComplex),
      Nonempty (ChainHomotopyData (ChainMapData.comp φ ψ)
        (ChainMapData.idMap doublingComplex)) := by
  rintro ⟨φ, ψ, ⟨H⟩⟩
  refine doubling_homologyMap_not_injective φ (Function.LeftInverse.injective
    (g := ψ.homologyMap 2) fun z => ?_)
  rw [← ChainMapData.homologyMap_comp, H.homologyMap_eq, ChainMapData.homologyMap_id]

/-- In particular they aren't isomorphic: no chain map from the first to the second has even a
left inverse. -/
theorem doubling_not_iso_resolving :
    ¬ ∃ (φ : ChainMapData doublingComplex resolvingComplex)
        (ψ : ChainMapData resolvingComplex doublingComplex),
      ∀ n x, ψ.f n (φ.f n x) = x := by
  rintro ⟨φ, ψ, h⟩
  refine doubling_not_homotopyEquiv_resolving ⟨φ, ψ, ⟨⟨fun _ => 0, fun x => ?_, fun n x => ?_⟩⟩⟩
  · exact Path.stepChain (by
      show doublingComplex.diff 0 0 = ψ.f 0 (φ.f 0 x) - x
      rw [h, sub_self, map_zero])
  · exact Path.stepChain (by
      show doublingComplex.diff (n + 1) 0 + 0 = ψ.f (n + 1) (φ.f (n + 1) x) - x
      rw [h, sub_self, map_zero, add_zero])

/-- An abelian group is injective if homomorphisms into it extend along injective ones. -/
def IsInjective (I : Type u) [AddCommGroup I] : Prop :=
  ∀ (X Y : Type u) [AddCommGroup X] [AddCommGroup Y] (i : X →+ Y), Function.Injective i →
    ∀ f : X →+ I, ∃ h : Y →+ I, ∀ x, h (i x) = f x

/-- The integers are not injective: the identity doesn't extend along multiplication by 2. -/
theorem int_not_isInjective : ¬ IsInjective ℤ := by
  intro h
  obtain ⟨k, hk⟩ := h ℤ ℤ (AddMonoidHom.mulLeft 2) (fun a b h => by
    have h' : (2 : ℤ) * a = 2 * b := h
    omega) (AddMonoidHom.id ℤ)
  have h1 : k (2 * 1) = 1 := hk 1
  rw [two_mul, map_add] at h1
  omega

/-- An injective resolution `0 → M → A 0 → A 1 → …` of an abelian group. -/
structure InjResData (M : Type u) [AddCommGroup M] (A : Nat → Type u)
    [∀ n, AddCommGroup (A n)] where
  /-- The complex. -/
  cochain : CochainComplexData A
  /-- Its terms are injective. -/
  injective : ∀ n, IsInjective (A n)
  /-- The inclusion of the resolved group. -/
  augment : M →+ A 0
  augDZero : ∀ x : M, Path (cochain.diff 0 (augment x)) 0
  augInject : Function.Injective augment
  /-- The cocycles of degree 0 come from the resolved group. -/
  augExact : ∀ x, cochain.diff 0 x = 0 → ∃ y, augment y = x
  /-- In positive degrees every cocycle is a coboundary. -/
  acyclic : ∀ n x, cochain.diff (n + 1) x = 0 → ∃ y, cochain.diff n y = x

/-! ## Left/Right Derived Functors -/

/-- An additive functor on abelian groups. -/
structure AddFunctor where
  /-- The value on a group. -/
  obj : ∀ (A : Type u) [AddCommGroup A], Type u
  [grp : ∀ (A : Type u) [AddCommGroup A], AddCommGroup (obj A)]
  /-- The value on a homomorphism. -/
  map : ∀ {A B : Type u} [AddCommGroup A] [AddCommGroup B], (A →+ B) → (obj A →+ obj B)
  map_id : ∀ {A : Type u} [AddCommGroup A] (x : obj A), map (AddMonoidHom.id A) x = x
  map_comp : ∀ {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) (x : obj A), map (g.comp f) x = map g (map f x)
  map_add : ∀ {A B : Type u} [AddCommGroup A] [AddCommGroup B] (f g : A →+ B) (x : obj A),
    map (f + g) x = map f x + map g x

attribute [instance] AddFunctor.grp

namespace AddFunctor

variable (F : AddFunctor.{u})

theorem map_zero' {A B : Type u} [AddCommGroup A] [AddCommGroup B] (x : F.obj A) :
    F.map (0 : A →+ B) x = 0 := by
  have h := F.map_add (0 : A →+ B) 0 x
  rw [add_zero] at h
  exact left_eq_add.1 h

theorem map_sub' {A B : Type u} [AddCommGroup A] [AddCommGroup B] (f g : A →+ B)
    (x : F.obj A) : F.map (f - g) x = F.map f x - F.map g x := by
  have h := F.map_add (f - g) g x
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- The functor keeps exact sequences `A → B → C → 0`. -/
def RightExact : Prop :=
  ∀ {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (f : A →+ B)
    (g : B →+ C), (∀ y, g y = 0 ↔ ∃ x, f x = y) → Function.Surjective g →
    (∀ y, F.map g y = 0 ↔ ∃ x, F.map f x = y) ∧ Function.Surjective (F.map g)

/-- The functor keeps exact sequences `0 → A → B → C`. -/
def LeftExact : Prop :=
  ∀ {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (f : A →+ B)
    (g : B →+ C), (∀ y, g y = 0 ↔ ∃ x, f x = y) → Function.Injective f →
    (∀ y, F.map g y = 0 ↔ ∃ x, F.map f x = y) ∧ Function.Injective (F.map f)

section
variable {A B : Nat → Type u} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]

/-- The functor applied to a chain complex. -/
noncomputable def onComplex (C : ChainComplexData A) :
    ChainComplexData (fun n => F.obj (A n)) where
  diff := fun n => F.map (C.diff n)
  ddZero := fun n x => Path.stepChain (by
    rw [← F.map_comp, show (C.diff n).comp (C.diff (n + 1)) = 0 from
      AddMonoidHom.ext (C.dd n), F.map_zero'])

/-- The functor applied to a cochain complex. -/
noncomputable def onCochain (C : CochainComplexData A) :
    CochainComplexData (fun n => F.obj (A n)) where
  diff := fun n => F.map (C.diff n)
  ddZero := fun n x => Path.stepChain (by
    rw [← F.map_comp, show (C.diff (n + 1)).comp (C.diff n) = 0 from
      AddMonoidHom.ext (fun x => (C.ddZero n x).toEq), F.map_zero'])

variable {C : ChainComplexData A} {D : ChainComplexData B}

/-- The functor applied to a chain map. -/
noncomputable def onMap (f : ChainMapData C D) :
    ChainMapData (F.onComplex C) (F.onComplex D) where
  f := fun n => F.map (f.f n)
  naturality := fun n x => Path.stepChain (by
    show F.map (f.f n) (F.map (C.diff n) x) = F.map (D.diff n) (F.map (f.f (n + 1)) x)
    rw [← F.map_comp, ← F.map_comp]
    exact _root_.congrArg (fun k => F.map k x) (AddMonoidHom.ext (f.comm n)))

/-- An additive functor keeps chain homotopies. -/
noncomputable def onHomotopy {f g : ChainMapData C D} (H : ChainHomotopyData f g) :
    ChainHomotopyData (F.onMap f) (F.onMap g) where
  s := fun n => F.map (H.s n)
  htpyZero := fun x => Path.stepChain (by
    show F.map (D.diff 0) (F.map (H.s 0) x) = F.map (f.f 0) x - F.map (g.f 0) x
    rw [← F.map_comp, ← F.map_sub']
    exact _root_.congrArg (fun k => F.map k x)
      (AddMonoidHom.ext fun x => (H.htpyZero x).toEq))
  htpy := fun n x => Path.stepChain (by
    show F.map (D.diff (n + 1)) (F.map (H.s (n + 1)) x) + F.map (H.s n) (F.map (C.diff n) x) =
      F.map (f.f (n + 1)) x - F.map (g.f (n + 1)) x
    rw [← F.map_comp, ← F.map_comp, ← F.map_add, ← F.map_sub']
    exact _root_.congrArg (fun k => F.map k x)
      (AddMonoidHom.ext fun x => (H.htpy n x).toEq))

end

/-- The tensor product with a group. -/
noncomputable def tensorRight (B : Type u) [AddCommGroup B] : AddFunctor.{u} where
  obj := fun A _ => TensorProduct ℤ A B
  map := fun f => (LinearMap.rTensor B f.toIntLinearMap).toAddMonoidHom
  map_id := fun x => by
    show LinearMap.rTensor B LinearMap.id x = x
    rw [LinearMap.rTensor_id]
    rfl
  map_comp := fun f g x => by
    show LinearMap.rTensor B (g.toIntLinearMap.comp f.toIntLinearMap) x = _
    rw [LinearMap.rTensor_comp]
    rfl
  map_add := fun f g x => by
    show LinearMap.rTensor B (f.toIntLinearMap + g.toIntLinearMap) x = _
    rw [LinearMap.rTensor_add]
    rfl

/-- The tensor product is right exact. -/
theorem tensorRight_rightExact (B : Type u) [AddCommGroup B] : (tensorRight B).RightExact := by
  intro A B' C _ _ _ f g hfg hg
  have h := rTensor_exact B (f := f.toIntLinearMap) (g := g.toIntLinearMap)
    (fun y => (hfg y).trans Iff.rfl) hg
  exact ⟨fun y => h y, LinearMap.rTensor_surjective B hg⟩

end AddFunctor

/-- The left derived functors of an additive functor, computed with a projective resolution. -/
structure LeftDerived (M : Type u) [AddCommGroup M] (A : Nat → Type u)
    [∀ n, AddCommGroup (A n)] where
  /-- The functor. -/
  func : AddFunctor.{u}
  /-- The resolution. -/
  res : ProjResData M A

namespace LeftDerived

variable {M : Type u} [AddCommGroup M] {A : Nat → Type u} [∀ n, AddCommGroup (A n)]
  (L : LeftDerived M A)

/-- The derived functor in degree `n`: the homology of the functor applied to the
resolution. -/
abbrev derived (n : Nat) : Type u := (L.func.onComplex L.res.chain).Homology n

/-- The augmentation induces a map from the derived functor of degree 0 to the functor. -/
noncomputable def toFunc : L.derived 0 →+ L.func.obj M :=
  QuotientAddGroup.lift _ ((L.func.map L.res.augment).comp (AddSubgroup.subtype _)) (by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    have hy' : L.func.map (L.res.chain.diff 0) y = x := hy
    show L.func.map L.res.augment x = 0
    rw [← hy', ← L.func.map_comp, show L.res.augment.comp (L.res.chain.diff 0) = 0 from
      AddMonoidHom.ext (fun x => (L.res.augDZero x).toEq), L.func.map_zero'])

/-- For a right exact functor the derived functor of degree 0 is the functor. -/
noncomputable def d0 (h : L.func.RightExact) : L.derived 0 ≃+ L.func.obj M :=
  AddEquiv.ofBijective L.toFunc (by
    have h1 := h (L.res.chain.diff 0) L.res.augment
      (fun y => ⟨L.res.augExact y, fun ⟨x, hx⟩ => by rw [← hx, (L.res.augDZero x).toEq]⟩)
      L.res.augSurject
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun y => ?_⟩
    · induction z using QuotientAddGroup.induction_on with
      | H x =>
        exact ((L.func.onComplex L.res.chain).homologyClass_eq_zero_iff x.2).2 ((h1.1 _).1 hz)
    · obtain ⟨x, hx⟩ := h1.2 y
      exact ⟨(L.func.onComplex L.res.chain).homologyClass 0 x trivial, hx⟩)

/-- The equivalence in degree 0 is induced by the augmentation. -/
noncomputable def leftDerivedZero (h : L.func.RightExact) (x : L.func.obj (A 0)) :
    Path (L.d0 h ((L.func.onComplex L.res.chain).homologyClass 0 x trivial))
      (L.func.map L.res.augment x) :=
  Path.refl _

noncomputable def ld0_rweq (h : L.func.RightExact) (x : L.func.obj (A 0)) :
    RwEq (Path.trans (L.leftDerivedZero h x) (Path.refl _)) (L.leftDerivedZero h x) :=
  hom_right_unit _

end LeftDerived

/-- Two lifts of the same homomorphism induce the same maps on derived functors. -/
noncomputable def ProjResData.uniquePath {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    {A B : Nat → Type u} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
    (P : ProjResData M A) (Q : ProjResData N B) (F : AddFunctor.{u}) {φ : M →+ N}
    {f g : ChainMapData P.chain Q.chain} (hf : P.Lifts Q φ f) (hg : P.Lifts Q φ g) (n : Nat)
    (z : (F.onComplex P.chain).Homology n) :
    Path ((F.onMap f).homologyMap n z) ((F.onMap g).homologyMap n z) :=
  Path.stepChain ((F.onHomotopy (P.lift_homotopic Q φ hf hg).some).homologyMap_eq n z)

/-- The right derived functors of an additive functor, computed with an injective
resolution. -/
structure RightDerived (M : Type u) [AddCommGroup M] (A : Nat → Type u)
    [∀ n, AddCommGroup (A n)] where
  /-- The functor. -/
  func : AddFunctor.{u}
  /-- The resolution. -/
  res : InjResData M A

namespace RightDerived

variable {M : Type u} [AddCommGroup M] {A : Nat → Type u} [∀ n, AddCommGroup (A n)]
  (R : RightDerived M A)

/-- The derived functor in degree `n`: the cohomology of the functor applied to the
resolution. -/
abbrev derived (n : Nat) : Type u := (R.func.onCochain R.res.cochain).Cohomology n

/-- The inclusion of the resolved group induces a map from the functor to its derived functor
of degree 0. -/
noncomputable def ofFunc : R.func.obj M →+ R.derived 0 :=
  (QuotientAddGroup.mk' _).comp ((R.func.map R.res.augment).codRestrict
    ((R.func.onCochain R.res.cochain).cocycles 0) (fun x => by
      show R.func.map (R.res.cochain.diff 0) (R.func.map R.res.augment x) = 0
      rw [← R.func.map_comp, show (R.res.cochain.diff 0).comp R.res.augment = 0 from
        AddMonoidHom.ext (fun x => (R.res.augDZero x).toEq), R.func.map_zero']))

/-- For a left exact functor the derived functor of degree 0 is the functor. -/
noncomputable def d0 (h : R.func.LeftExact) : R.func.obj M ≃+ R.derived 0 :=
  AddEquiv.ofBijective R.ofFunc (by
    have h1 := h R.res.augment (R.res.cochain.diff 0)
      (fun y => ⟨R.res.augExact y, fun ⟨x, hx⟩ => by rw [← hx, (R.res.augDZero x).toEq]⟩)
      R.res.augInject
    refine ⟨fun x y hxy => h1.2 ?_, fun z => ?_⟩
    · have h2 : R.func.map R.res.augment y - R.func.map R.res.augment x ∈ (⊥ : AddSubgroup _) :=
        ((R.func.onCochain R.res.cochain).cohomologyClass_eq_iff _ _).1 hxy
      exact (sub_eq_zero.1 h2).symm
    · induction z using QuotientAddGroup.induction_on with
      | H x =>
        obtain ⟨y, hy⟩ := (h1.1 x.1).1 x.2
        exact ⟨y, _root_.congrArg QuotientAddGroup.mk (Subtype.ext hy)⟩)

/-- The equivalence in degree 0 is induced by the inclusion of the resolved group. -/
noncomputable def rightDerivedZero (h : R.func.LeftExact) (x : R.func.obj M) :
    Path (R.d0 h x) (R.ofFunc x) := Path.refl _

noncomputable def rd0_rweq (h : R.func.LeftExact) (x : R.func.obj M) :
    RwEq (Path.trans (R.rightDerivedZero h x) (Path.refl _)) (R.rightDerivedZero h x) :=
  hom_right_unit _

end RightDerived

/-! ## Comparison -/

/-- Two projective resolutions of the same group. -/
structure ComparisonThm (M : Type u) [AddCommGroup M] (A B : Nat → Type u)
    [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)] where
  res1 : ProjResData M A
  res2 : ProjResData M B

namespace ComparisonThm

variable {M : Type u} [AddCommGroup M] {A B : Nat → Type u} [∀ n, AddCommGroup (A n)]
  [∀ n, AddCommGroup (B n)] (C : ComparisonThm M A B)

/-- A chain map over the identity, from the first resolution to the second. -/
noncomputable def there : ChainMapData C.res1.chain C.res2.chain :=
  (C.res1.exists_lift C.res2 (AddMonoidHom.id M)).choose

/-- A chain map over the identity in the other direction. -/
noncomputable def back : ChainMapData C.res2.chain C.res1.chain :=
  (C.res2.exists_lift C.res1 (AddMonoidHom.id M)).choose

/-- Going there and back is homotopic to the identity. -/
theorem back_there : Nonempty (ChainHomotopyData (ChainMapData.comp C.there C.back)
    (ChainMapData.idMap C.res1.chain)) :=
  C.res1.lift_homotopic C.res1 (AddMonoidHom.id M) (fun x =>
    ((C.res2.exists_lift C.res1 (AddMonoidHom.id M)).choose_spec _).trans
      ((C.res1.exists_lift C.res2 (AddMonoidHom.id M)).choose_spec x)) (fun _ => rfl)

/-- Two resolutions give the same derived functors: there and back is the identity on
homology. By symmetry the same holds from the other side. -/
noncomputable def comparison (F : AddFunctor.{u}) (n : Nat)
    (z : (F.onComplex C.res1.chain).Homology n) :
    Path ((F.onMap C.back).homologyMap n ((F.onMap C.there).homologyMap n z)) z :=
  Path.stepChain (by
    have h := (F.onHomotopy C.back_there.some).homologyMap_eq n z
    induction z using QuotientAddGroup.induction_on with
    | H x =>
      have h1 : (F.onMap (ChainMapData.comp C.there C.back)).homologyMap n (x : _ ⧸ _) =
          (F.onMap C.back).homologyMap n ((F.onMap C.there).homologyMap n (x : _ ⧸ _)) :=
        _root_.congrArg QuotientAddGroup.mk (Subtype.ext (F.map_comp _ _ x.1))
      have h2 : (F.onMap (ChainMapData.idMap C.res1.chain)).homologyMap n (x : _ ⧸ _) =
          (x : _ ⧸ _) := _root_.congrArg QuotientAddGroup.mk (Subtype.ext (F.map_id x.1))
      rw [← h1, h, h2])

noncomputable def comparison_rweq (F : AddFunctor.{u}) (n : Nat)
    (z : (F.onComplex C.res1.chain).Homology n) :
    RwEq (Path.trans (C.comparison F n z) (Path.refl _)) (C.comparison F n z) :=
  hom_right_unit _

noncomputable def comparison_roundtrip (F : AddFunctor.{u}) (n : Nat)
    (z : (F.onComplex C.res1.chain).Homology n) :
    RwEq (Path.trans (C.comparison F n z) (Path.symm (C.comparison F n z))) (Path.refl _) :=
  hom_inverse_cancel _

end ComparisonThm

/-! ## Ext and Tor -/

/-- `Ext` of two abelian groups, computed with a projective resolution of the first. -/
structure ExtFunctorData (M B : Type u) [AddCommGroup M] [AddCommGroup B] (A : Nat → Type u)
    [∀ n, AddCommGroup (A n)] where
  /-- The resolution. -/
  res : ProjResData M A

namespace ExtFunctorData

section
variable {M B : Type u} [AddCommGroup M] [AddCommGroup B] {A : Nat → Type u}
  [∀ n, AddCommGroup (A n)] (E : ExtFunctorData M B A)

/-- The complex of homomorphisms from the resolution to `B`. -/
noncomputable def homComplex : CochainComplexData (fun n => A n →+ B) where
  diff := fun n => AddMonoidHom.compHom.flip (E.res.chain.diff n)
  ddZero := fun n f => Path.stepChain (AddMonoidHom.ext fun x => by
    show f (E.res.chain.diff n (E.res.chain.diff (n + 1) x)) = 0
    rw [E.res.chain.dd, map_zero])

theorem homComplex_diff (n : Nat) (f : A n →+ B) (x : A (n + 1)) :
    E.homComplex.diff n f x = f (E.res.chain.diff n x) := rfl

/-- `Ext` in degree `n`: the cohomology of the complex of homomorphisms. -/
abbrev ext (n : Nat) : Type u := E.homComplex.Cohomology n

/-- The group of homomorphisms from `M` to `B`. -/
abbrev src (_ : ExtFunctorData M B A) : Type u := M →+ B

/-- A homomorphism from `M`, composed with the augmentation, is a cocycle. -/
noncomputable def ofHom : (M →+ B) →+ E.ext 0 :=
  (QuotientAddGroup.mk' _).comp
    ((AddMonoidHom.compHom.flip E.res.augment).codRestrict (E.homComplex.cocycles 0)
      (fun f => AddMonoidHom.ext fun x => by
        show f (E.res.augment (E.res.chain.diff 0 x)) = 0
        rw [(E.res.augDZero x).toEq, map_zero]))

/-- `Ext` in degree 0 is the group of homomorphisms. -/
noncomputable def ext0 : E.src ≃+ E.ext 0 :=
  AddEquiv.ofBijective E.ofHom (by
    constructor
    · intro f g h
      have h1 : g.comp E.res.augment - f.comp E.res.augment ∈ (⊥ : AddSubgroup (A 0 →+ B)) :=
        (E.homComplex.cohomologyClass_eq_iff _ _).1 h
      have h2 := sub_eq_zero.1 h1
      refine AddMonoidHom.ext fun x => ?_
      obtain ⟨y, rfl⟩ := E.res.augSurject x
      exact (DFunLike.congr_fun h2 y).symm
    · intro z
      induction z using QuotientAddGroup.induction_on with
      | H f =>
        have hf : ∀ x, f.1 (E.res.chain.diff 0 x) = 0 := fun x => DFunLike.congr_fun f.2 x
        have hker : E.res.augment.ker ≤ f.1.ker := fun x hx => by
          obtain ⟨y, rfl⟩ := E.res.augExact x hx
          exact hf y
        refine ⟨(QuotientAddGroup.lift _ f.1 hker).comp
          (QuotientAddGroup.quotientKerEquivOfSurjective _ E.res.augSurject).symm.toAddMonoidHom,
          _root_.congrArg QuotientAddGroup.mk (Subtype.ext (AddMonoidHom.ext fun x => ?_))⟩
        show QuotientAddGroup.lift _ f.1 hker
          ((QuotientAddGroup.quotientKerEquivOfSurjective _ E.res.augSurject).symm
            (E.res.augment x)) = f.1 x
        rw [show E.res.augment x = QuotientAddGroup.quotientKerEquivOfSurjective _
          E.res.augSurject (QuotientAddGroup.mk x) from rfl, AddEquiv.symm_apply_apply]
        rfl)

/-- The equivalence in degree 0 is composition with the augmentation. -/
noncomputable def extZero (f : E.src) : Path (E.ext0 f) (E.ofHom f) := Path.refl _

noncomputable def ext0_rweq (f : E.src) :
    RwEq (Path.trans (E.extZero f) (Path.refl _)) (E.extZero f) :=
  hom_right_unit _

/-- A homomorphism from the term of degree `n + 1` that is zero on boundaries has class zero
exactly when it extends along the differential. -/
theorem class_eq_zero_iff (n : Nat) {f : A (n + 1) →+ B}
    (hf : f ∈ E.homComplex.cocycles (n + 1)) :
    E.homComplex.cohomologyClass (n + 1) f hf = 0 ↔
      ∃ g : A n →+ B, ∀ x, g (E.res.chain.diff n x) = f x := by
  rw [show (0 : E.ext (n + 1)) = E.homComplex.cohomologyClass (n + 1) 0 (zero_mem _) from rfl,
    eq_comm, E.homComplex.cohomologyClass_eq_iff, sub_zero]
  exact ⟨fun ⟨g, hg⟩ => ⟨g, fun x => DFunLike.congr_fun hg x⟩,
    fun ⟨g, hg⟩ => ⟨g, AddMonoidHom.ext hg⟩⟩

end

section
variable {M B : Type u} [AddCommGroup M] [AddCommGroup B] {A A' : Nat → Type u}
  [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (A' n)] (E : ExtFunctorData M B A)
  (E' : ExtFunctorData M B A')

/-- Cocycles that vanish on one resolution vanish on the other: if every class of degree
`n + 1` is zero for one projective resolution, it is for all. -/
theorem ext_succ_subsingleton (n : Nat) (h : ∀ z : E.ext (n + 1), z = 0)
    (z : E'.ext (n + 1)) : z = 0 := by
  let C : ComparisonThm M A A' := ⟨E.res, E'.res⟩
  let C' : ComparisonThm M A' A := ⟨E'.res, E.res⟩
  induction z using QuotientAddGroup.induction_on with
  | H f =>
    have hf : ∀ x, f.1 (E'.res.chain.diff (n + 1) x) = 0 := fun x => DFunLike.congr_fun f.2 x
    obtain ⟨H⟩ := C'.back_there
    have h1 : f.1.comp (C'.back.f (n + 1)) ∈ E.homComplex.cocycles (n + 1) :=
      AddMonoidHom.ext fun x => by
        show f.1 (C'.back.f (n + 1) (E.res.chain.diff (n + 1) x)) = 0
        rw [C'.back.comm, hf]
    obtain ⟨g, hg⟩ := (E.class_eq_zero_iff n h1).1 (h _)
    refine (E'.class_eq_zero_iff n f.2).2 ⟨g.comp (C'.there.f n) - f.1.comp (H.s n), fun x => ?_⟩
    have h2 : E'.res.chain.diff (n + 1) (H.s (n + 1) x) + H.s n (E'.res.chain.diff n x) =
      C'.back.f (n + 1) (C'.there.f (n + 1) x) - x := (H.htpy n x).toEq
    have h3 := _root_.congrArg f.1 h2
    rw [map_add, hf, zero_add, map_sub] at h3
    show g (C'.there.f n (E'.res.chain.diff n x)) - f.1 (H.s n (E'.res.chain.diff n x)) = f.1 x
    rw [h3, C'.there.comm, hg]
    exact sub_sub_cancel _ _

end

/-- `Ext¹(ℤ/2, ℤ)` isn't zero: the identity of `ℤ` doesn't extend along multiplication
by 2. -/
theorem ext_two_int_ne_zero {A : Nat → Type} [∀ n, AddCommGroup (A n)]
    (E : ExtFunctorData (ZMod 2) ℤ A) : ¬ ∀ z : E.ext 1, z = 0 := by
  intro h
  let E' : ExtFunctorData (ZMod 2) ℤ CyclicTerm := ⟨cyclicResolution 2 (by decide)⟩
  have hid : (AddMonoidHom.id ℤ : CyclicTerm 1 →+ ℤ) ∈ E'.homComplex.cocycles 1 := rfl
  obtain ⟨g, hg⟩ := (E'.class_eq_zero_iff 0 hid).1 (E.ext_succ_subsingleton E' 0 h _)
  have h1 : (show ℤ →+ ℤ from g) (2 * 1) = 1 := hg (1 : ℤ)
  rw [two_mul, map_add] at h1
  omega

/-- `Extⁿ⁺¹(ℤ, B)` is zero. So `Ext` isn't symmetric. -/
theorem ext_int_eq_zero {B : Type} [AddCommGroup B] {A : Nat → Type} [∀ n, AddCommGroup (A n)]
    (E : ExtFunctorData ℤ B A) (n : Nat) (z : E.ext (n + 1)) : z = 0 := by
  refine ext_succ_subsingleton (⟨intResolution⟩ : ExtFunctorData ℤ B PointTerm) E n
    (fun z => ?_) z
  induction z using QuotientAddGroup.induction_on with
  | H f =>
    refine ((⟨intResolution⟩ : ExtFunctorData ℤ B PointTerm).class_eq_zero_iff n f.2).2
      ⟨0, fun x => ?_⟩
    have hx : x = 0 := rfl
    rw [hx, map_zero, map_zero, map_zero]

end ExtFunctorData

/-- `Tor` of two abelian groups, computed with a projective resolution of the first. -/
structure TorFunctorData (M B : Type u) [AddCommGroup M] [AddCommGroup B] (A : Nat → Type u)
    [∀ n, AddCommGroup (A n)] where
  /-- The resolution. -/
  res : ProjResData M A

namespace TorFunctorData

variable {M B : Type u} [AddCommGroup M] [AddCommGroup B] {A : Nat → Type u}
  [∀ n, AddCommGroup (A n)] (T : TorFunctorData M B A)

/-- `Tor` is the left derived functor of the tensor product. -/
noncomputable def leftDerived : LeftDerived M A where
  func := AddFunctor.tensorRight B
  res := T.res

/-- `Tor` in degree `n`: the homology of the resolution tensored with `B`. By
`ComparisonThm.comparison` it doesn't depend on the resolution. -/
abbrev tor (n : Nat) : Type u := T.leftDerived.derived n

/-- The tensor product of `M` and `B`. -/
abbrev src (_ : TorFunctorData M B A) : Type u := TensorProduct ℤ M B

/-- `Tor` in degree 0 is the tensor product. -/
noncomputable def tor0 : T.tor 0 ≃+ T.src :=
  T.leftDerived.d0 (AddFunctor.tensorRight_rightExact B)

/-- On pure tensors the equivalence applies the augmentation. -/
noncomputable def torZero (x : A 0) (b : B) :
    Path (T.tor0 ((T.leftDerived.func.onComplex T.res.chain).homologyClass 0
      (TensorProduct.tmul ℤ x b) trivial)) (TensorProduct.tmul ℤ (T.res.augment x) b) :=
  Path.refl _

noncomputable def tor0_rweq (x : A 0) (b : B) :
    RwEq (Path.trans (T.torZero x b) (Path.refl _)) (T.torZero x b) :=
  hom_right_unit _

/-- `Tor₁(ℤ/m, ℤ/m)` isn't zero for `m > 1`. -/
theorem tor_cyclic_ne_zero (m : Nat) (hm : 1 < m) :
    ∃ z : (⟨cyclicResolution m (by omega)⟩ : TorFunctorData (ZMod m) (ZMod m) CyclicTerm).tor 1,
      z ≠ 0 := by
  let T : TorFunctorData (ZMod m) (ZMod m) CyclicTerm := ⟨cyclicResolution m (by omega)⟩
  let K := T.leftDerived.func.onComplex T.res.chain
  let x : TensorProduct ℤ ℤ (ZMod m) := TensorProduct.tmul ℤ 1 1
  have hx : x ∈ K.cycles 1 := by
    show LinearMap.rTensor (ZMod m) (AddMonoidHom.mulLeft (m : ℤ)).toIntLinearMap x = 0
    show TensorProduct.tmul ℤ ((m : ℤ) * 1) (1 : ZMod m) = 0
    rw [show (m : ℤ) * 1 = (m : ℤ) • (1 : ℤ) from rfl, TensorProduct.smul_tmul,
      show (m : ℤ) • (1 : ZMod m) = 0 by simp, TensorProduct.tmul_zero]
  refine ⟨K.homologyClass 1 x hx, fun h => ?_⟩
  obtain ⟨b, hb⟩ := (K.homologyClass_eq_zero_iff hx).1 h
  have h0 : ∀ t : TensorProduct ℤ PUnit (ZMod m), t = 0 := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul p q => exact TensorProduct.zero_tmul PUnit q
    | add p q hp hq => rw [hp, hq, add_zero]
  have hb' : x = 0 := by
    rw [← hb, show b = 0 from h0 b]
    exact map_zero _
  have h1 := _root_.congrArg (TensorProduct.lid ℤ (ZMod m)) hb'
  have h2 : (1 : ZMod m) = 0 :=
    ((TensorProduct.lid_tmul (R := ℤ) (1 : ZMod m) 1).trans (one_smul ℤ 1)).symm.trans
      (h1.trans (map_zero _))
  have : Fact (1 < m) := ⟨hm⟩
  exact one_ne_zero h2

end TorFunctorData

/-! ## Long Exact Sequence -/

/-- A long exact sequence `… → C (n+1) → A n → B n → C n → A (n-1) → … → C 0 → 0` of abelian
groups. -/
structure LESData (A B C : Nat → Type u) [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
    [∀ n, AddCommGroup (C n)] where
  fStar : ∀ n, A n →+ B n
  gStar : ∀ n, B n →+ C n
  /-- The connecting homomorphism. -/
  delta : ∀ n, C (n + 1) →+ A n
  exactAtB : ∀ (n : Nat) (x : A n), Path (gStar n (fStar n x)) 0
  exactAtC : ∀ (n : Nat) (x : B (n + 1)), Path (delta n (gStar (n + 1) x)) 0
  exactAtA : ∀ (n : Nat) (x : C (n + 1)), Path (fStar n (delta n x)) 0
  /-- Exactness at `B`: the kernel lies in the image. -/
  exactAtBConv : ∀ n y, gStar n y = 0 → ∃ x, fStar n x = y
  /-- Exactness at `C`: the kernel lies in the image. -/
  exactAtCConv : ∀ n y, delta n y = 0 → ∃ x, gStar (n + 1) x = y
  /-- Exactness at `A`: the kernel lies in the image. -/
  exactAtAConv : ∀ n y, fStar n y = 0 → ∃ x, delta n x = y
  /-- The last map is surjective. -/
  gStarSurject : Function.Surjective (gStar 0)

namespace LESData

variable {A B C : Nat → Type u} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
    [∀ n, AddCommGroup (C n)] (L : LESData A B C)

noncomputable def gfZero (n : Nat) (x : A n) : Path (L.gStar n (L.fStar n x)) 0 :=
  L.exactAtB n x

noncomputable def deltaGZero (n : Nat) (x : B (n + 1)) :
    Path (L.delta n (L.gStar (n + 1) x)) 0 :=
  L.exactAtC n x

noncomputable def fDeltaZero (n : Nat) (x : C (n + 1)) : Path (L.fStar n (L.delta n x)) 0 :=
  L.exactAtA n x

noncomputable def fullCycle (n : Nat) (a : A n) (b : B (n + 1)) (c : C (n + 1)) :
    (Path (L.gStar n (L.fStar n a)) 0) ×
    (Path (L.delta n (L.gStar (n + 1) b)) 0) ×
    (Path (L.fStar n (L.delta n c)) 0) :=
  ⟨L.gfZero n a, L.deltaGZero n b, L.fDeltaZero n c⟩

/-- If all groups `B n` are zero, the connecting homomorphisms are bijective. -/
theorem delta_bijective (h : ∀ n (x : B n), x = 0) (n : Nat) :
    Function.Bijective (L.delta n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨y, rfl⟩ := L.exactAtCConv n x hx
    rw [h _ y, map_zero]
  · exact L.exactAtAConv n x (h _ _)

noncomputable def les_gf_rweq (n : Nat) (x : A n) :
    RwEq (Path.trans (L.exactAtB n x) (Path.refl _)) (L.exactAtB n x) :=
  hom_right_unit _

noncomputable def les_delta_rweq (n : Nat) (x : B (n + 1)) :
    RwEq (Path.trans (L.exactAtC n x) (Path.refl _)) (L.exactAtC n x) :=
  hom_right_unit _

noncomputable def les_assoc (n : Nat) (x : A n) (p q : Path (0 : C n) 0) :
    RwEq
      (Path.trans (Path.trans (L.exactAtB n x) p) q)
      (Path.trans (L.exactAtB n x) (Path.trans p q)) :=
  hom_assoc _ _ _

end LESData

/-- A homomorphism from a relation that is total, additive and has only one value at zero. -/
theorem exists_hom_of_relation {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    (R : X → Y → Prop) (total : ∀ x, ∃ y, R x y)
    (add : ∀ x x' y y', R x y → R x' y' → R (x + x') (y + y'))
    (neg : ∀ x y, R x y → R (-x) (-y)) (zero : ∀ y, R 0 y → y = 0) :
    ∃ f : X →+ Y, ∀ x y, R x y → f x = y := by
  have uniq : ∀ x y y', R x y → R x y' → y = y' := fun x y y' h h' => by
    have h1 := add _ _ _ _ h (neg _ _ h')
    rw [add_neg_cancel] at h1
    exact sub_eq_zero.1 ((sub_eq_add_neg y y').trans (zero _ h1))
  refine ⟨AddMonoidHom.mk' (fun x => (total x).choose) fun x x' => ?_, fun x y h => ?_⟩
  · exact uniq _ _ _ (total (x + x')).choose_spec
      (add _ _ _ _ (total x).choose_spec (total x').choose_spec)
  · exact uniq _ _ _ (total x).choose_spec h

/-- A short exact sequence of chain complexes. -/
structure SESComplexData (A B C : Nat → Type u) [∀ n, AddCommGroup (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, AddCommGroup (C n)] where
  chainA : ChainComplexData A
  chainB : ChainComplexData B
  chainC : ChainComplexData C
  f : ChainMapData chainA chainB
  g : ChainMapData chainB chainC
  f_injective : ∀ n, Function.Injective (f.f n)
  g_surjective : ∀ n, Function.Surjective (g.f n)
  exact : ∀ n y, g.f n y = 0 ↔ ∃ x, f.f n x = y

namespace SESComplexData

variable {A B C : Nat → Type u} [∀ n, AddCommGroup (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, AddCommGroup (C n)] (S : SESComplexData A B C)

/-- `b` is a preimage of a representative of `z`, and `a` is a representative of `w` with
`f a = d b`. -/
def Connects (n : Nat) (z : S.chainC.Homology (n + 1)) (w : S.chainA.Homology n) : Prop :=
  ∃ (b : B (n + 1)) (a : A n) (hb : S.g.f (n + 1) b ∈ S.chainC.cycles (n + 1))
    (ha : a ∈ S.chainA.cycles n), S.f.f n a = S.chainB.diff n b ∧
    S.chainC.homologyClass (n + 1) _ hb = z ∧ S.chainA.homologyClass n a ha = w

theorem mem_cycles_of_f : ∀ (n : Nat) {a : A n} {b : B (n + 1)},
    S.f.f n a = S.chainB.diff n b → a ∈ S.chainA.cycles n
  | 0, _, _, _ => trivial
  | n + 1, a, b, h => S.f_injective n (by
    rw [S.f.comm, h, S.chainB.dd, map_zero])

/-- The connecting homomorphism of a short exact sequence of complexes. -/
theorem exists_delta (n : Nat) : ∃ δ : S.chainC.Homology (n + 1) →+ S.chainA.Homology n,
    ∀ z w, S.Connects n z w → δ z = w := by
  refine exists_hom_of_relation (S.Connects n) (fun z => ?_) ?_ ?_ ?_
  · induction z using QuotientAddGroup.induction_on with
    | H c =>
      obtain ⟨c, hc⟩ := c
      obtain ⟨b, rfl⟩ := S.g_surjective (n + 1) c
      obtain ⟨a, ha⟩ := (S.exact n (S.chainB.diff n b)).1 (by rw [S.g.comm]; exact hc)
      exact ⟨S.chainA.homologyClass n a (S.mem_cycles_of_f n ha), b, a, hc, _, ha, rfl, rfl⟩
  · rintro _ _ _ _ ⟨b, a, hb, ha, h, rfl, rfl⟩ ⟨b', a', hb', ha', h', rfl, rfl⟩
    refine ⟨b + b', a + a', by rw [map_add]; exact add_mem hb hb', add_mem ha ha',
      by rw [map_add, map_add, h, h'], ?_, rfl⟩
    exact _root_.congrArg QuotientAddGroup.mk (Subtype.ext (map_add _ _ _))
  · rintro _ _ ⟨b, a, hb, ha, h, rfl, rfl⟩
    refine ⟨-b, -a, by rw [map_neg]; exact neg_mem hb, neg_mem ha,
      by rw [map_neg, map_neg, h], ?_, rfl⟩
    exact _root_.congrArg QuotientAddGroup.mk (Subtype.ext (map_neg _ _))
  · rintro _ ⟨b, a, hb, ha, h, hz, rfl⟩
    obtain ⟨e, he⟩ := (S.chainC.homologyClass_eq_zero_iff hb).1 hz
    obtain ⟨e', rfl⟩ := S.g_surjective (n + 2) e
    obtain ⟨x, hx⟩ := (S.exact (n + 1) (b - S.chainB.diff (n + 1) e')).1 (by
      rw [map_sub, S.g.comm, he, sub_self])
    refine (S.chainA.homologyClass_eq_zero_iff ha).2 ⟨x, S.f_injective n ?_⟩
    rw [S.f.comm, hx, map_sub, S.chainB.dd, sub_zero, h]

/-- The long exact homology sequence of a short exact sequence of complexes. -/
noncomputable def toLES : LESData S.chainA.Homology S.chainB.Homology S.chainC.Homology where
  fStar := S.f.homologyMap
  gStar := S.g.homologyMap
  delta := fun n => (S.exists_delta n).choose
  exactAtB := fun n z => Path.stepChain (by
    induction z using QuotientAddGroup.induction_on with
    | H x => exact _root_.congrArg QuotientAddGroup.mk (Subtype.ext ((S.exact n _).2 ⟨_, rfl⟩)))
  exactAtC := fun n z => Path.stepChain (by
    induction z using QuotientAddGroup.induction_on with
    | H x =>
      exact (S.exists_delta n).choose_spec _ _ ⟨x.1, 0, S.g.map_cycles (n + 1) x.2, zero_mem _,
        (map_zero _).trans (show S.chainB.diff n x.1 = 0 from x.2).symm, rfl, rfl⟩)
  exactAtA := fun n z => Path.stepChain (by
    induction z using QuotientAddGroup.induction_on with
    | H c =>
      obtain ⟨c, hc⟩ := c
      obtain ⟨b, rfl⟩ := S.g_surjective (n + 1) c
      obtain ⟨a, ha⟩ := (S.exact n (S.chainB.diff n b)).1 (by rw [S.g.comm]; exact hc)
      have h := (S.exists_delta n).choose_spec _ _
        ⟨b, a, hc, S.mem_cycles_of_f n ha, ha, rfl, rfl⟩
      refine (_root_.congrArg (S.f.homologyMap n) h).trans ?_
      exact (S.chainB.homologyClass_eq_zero_iff _).2 ⟨b, ha.symm⟩)
  exactAtBConv := fun n z hz => by
    induction z using QuotientAddGroup.induction_on with
    | H y =>
      obtain ⟨y, hy⟩ := y
      obtain ⟨e, he⟩ := (S.chainC.homologyClass_eq_zero_iff (S.g.map_cycles n hy)).1 hz
      obtain ⟨e', rfl⟩ := S.g_surjective (n + 1) e
      obtain ⟨x, hx⟩ := (S.exact n (y - S.chainB.diff n e')).1 (by
        rw [map_sub, S.g.comm, he, sub_self])
      have hxc : x ∈ S.chainA.cycles n := by
        cases n with
        | zero => trivial
        | succ n =>
          refine S.f_injective n ?_
          rw [S.f.comm, hx, map_sub, S.chainB.dd, show S.chainB.diff n y = 0 from hy, sub_zero,
            map_zero]
      refine ⟨S.chainA.homologyClass n x hxc, ?_⟩
      refine (S.chainB.homologyClass_eq_iff (S.f.map_cycles n hxc) hy).2 ⟨e', ?_⟩
      rw [hx, sub_sub_cancel]
  exactAtCConv := fun n z hz => by
    induction z using QuotientAddGroup.induction_on with
    | H c =>
      obtain ⟨c, hc⟩ := c
      obtain ⟨b, rfl⟩ := S.g_surjective (n + 1) c
      obtain ⟨a, ha⟩ := (S.exact n (S.chainB.diff n b)).1 (by rw [S.g.comm]; exact hc)
      have h := (S.exists_delta n).choose_spec _ _
        ⟨b, a, hc, S.mem_cycles_of_f n ha, ha, rfl, rfl⟩
      obtain ⟨x, hx⟩ := (S.chainA.homologyClass_eq_zero_iff _).1 (h.symm.trans hz)
      have hbc : b - S.f.f (n + 1) x ∈ S.chainB.cycles (n + 1) := by
        show S.chainB.diff n _ = 0
        rw [map_sub, ← S.f.comm, hx, ha, sub_self]
      refine ⟨S.chainB.homologyClass (n + 1) _ hbc,
        _root_.congrArg QuotientAddGroup.mk (Subtype.ext ?_)⟩
      show S.g.f (n + 1) (b - S.f.f (n + 1) x) = S.g.f (n + 1) b
      rw [map_sub, (S.exact (n + 1) _).2 ⟨x, rfl⟩, sub_zero]
  exactAtAConv := fun n z hz => by
    induction z using QuotientAddGroup.induction_on with
    | H a =>
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := (S.chainB.homologyClass_eq_zero_iff (S.f.map_cycles n ha)).1 hz
      have hc : S.g.f (n + 1) b ∈ S.chainC.cycles (n + 1) := by
        show S.chainC.diff n _ = 0
        rw [← S.g.comm, hb, (S.exact n _).2 ⟨a, rfl⟩]
      exact ⟨S.chainC.homologyClass (n + 1) _ hc,
        (S.exists_delta n).choose_spec _ _ ⟨b, a, hc, ha, hb.symm, rfl, rfl⟩⟩
  gStarSurject := fun z => by
    induction z using QuotientAddGroup.induction_on with
    | H c =>
      obtain ⟨c, hc⟩ := c
      obtain ⟨b, rfl⟩ := S.g_surjective 0 c
      exact ⟨S.chainB.homologyClass 0 b trivial, rfl⟩

end SESComplexData

/-! ## Horseshoe Lemma -/

/-- The data of the horseshoe lemma: a short exact sequence `0 → A → B → C → 0`, projective
resolutions of `A` and `C`, a lift `σ` of the augmentation of `C` to `B`, and the corner maps `θ`
of the differential on the sums `P n × R n`. By `HorseshoeData.exists_corner` such `σ` and `θ`
always exist. -/
structure HorseshoeData (A B C : Type u) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (P R : Nat → Type u) [∀ n, AddCommGroup (P n)] [∀ n, AddCommGroup (R n)] where
  ses : SESData A B C
  resA : ProjResData A P
  resC : ProjResData C R
  σ : R 0 →+ B
  θ : ∀ n, R (n + 1) →+ P n
  σ_lift : ∀ c, ses.g (σ c) = resC.augment c
  θ_zero : ∀ c, ses.f (resA.augment (θ 0 c)) = -σ (resC.chain.diff 0 c)
  θ_succ : ∀ n c, resA.chain.diff n (θ (n + 1) c) = -θ n (resC.chain.diff (n + 1) c)

namespace HorseshoeData

variable {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {P R : Nat → Type u} [∀ n, AddCommGroup (P n)] [∀ n, AddCommGroup (R n)]

section
variable (H : HorseshoeData A B C P R)

/-- The differential on the sums. -/
noncomputable def resBDiff (n : Nat) : P (n + 1) × R (n + 1) →+ P n × R n :=
  ((H.resA.chain.diff n).coprod (H.θ n)).prod
    ((H.resC.chain.diff n).comp (AddMonoidHom.snd _ _))

theorem resBDiff_apply (n : Nat) (x : P (n + 1) × R (n + 1)) :
    H.resBDiff n x = (H.resA.chain.diff n x.1 + H.θ n x.2, H.resC.chain.diff n x.2) := rfl

/-- Its square is zero. -/
noncomputable def resBDdZero (n : Nat) (x : P (n + 2) × R (n + 2)) :
    Path (H.resBDiff n (H.resBDiff (n + 1) x)) 0 :=
  Path.stepChain (by
    rw [resBDiff_apply, resBDiff_apply]
    refine Prod.ext ?_ (H.resC.chain.dd n x.2)
    show H.resA.chain.diff n (H.resA.chain.diff (n + 1) x.1 + H.θ (n + 1) x.2) +
      H.θ n (H.resC.chain.diff (n + 1) x.2) = 0
    rw [map_add, H.resA.chain.dd, H.θ_succ, zero_add, neg_add_cancel])

noncomputable def horseshoeDdZero (n : Nat) (x : P (n + 2) × R (n + 2)) :
    Path (H.resBDiff n (H.resBDiff (n + 1) x)) 0 :=
  H.resBDdZero n x

/-- The augmentation on the sum. -/
noncomputable def augmentB : P 0 × R 0 →+ B :=
  (H.ses.f.comp H.resA.augment).coprod H.σ

/-- On the first summand it is the augmentation of `A`, followed by the inclusion. -/
noncomputable def augCompat (x : P 0) :
    Path (H.augmentB (x, 0)) (H.ses.f (H.resA.augment x)) :=
  Path.stepChain (by
    show H.ses.f (H.resA.augment x) + H.σ 0 = _
    rw [map_zero, add_zero])

noncomputable def horseshoe_rweq (n : Nat) (x : P (n + 2) × R (n + 2)) :
    RwEq (Path.trans (H.resBDdZero n x) (Path.refl _)) (H.resBDdZero n x) :=
  hom_right_unit _

/-- The horseshoe lemma: the sums form a projective resolution of `B`. -/
noncomputable def middle : ProjResData B (fun n => P n × R n) where
  chain := ⟨H.resBDiff, H.resBDdZero⟩
  projective := fun n => by
    have := H.resA.projective n
    have := H.resC.projective n
    infer_instance
  augment := H.augmentB
  augDZero := fun x => Path.stepChain (by
    show H.ses.f (H.resA.augment (H.resA.chain.diff 0 x.1 + H.θ 0 x.2)) +
      H.σ (H.resC.chain.diff 0 x.2) = 0
    rw [map_add, (H.resA.augDZero x.1).toEq, zero_add, H.θ_zero, neg_add_cancel])
  augSurject := fun b => by
    obtain ⟨c, hc⟩ := H.resC.augSurject (H.ses.g b)
    obtain ⟨a, ha⟩ := (H.ses.g_eq_zero_iff (b - H.σ c)).1 (by
      rw [map_sub, H.σ_lift, hc, sub_self])
    obtain ⟨p, rfl⟩ := H.resA.augSurject a
    exact ⟨(p, c), by
      show H.ses.f (H.resA.augment p) + H.σ c = b
      rw [ha, sub_add_cancel]⟩
  augExact := fun x hx => by
    obtain ⟨p, c⟩ := x
    have hx' : H.ses.f (H.resA.augment p) + H.σ c = 0 := hx
    have h1 := _root_.congrArg H.ses.g hx'
    rw [map_add, (H.ses.exact _).toEq, zero_add, H.σ_lift, map_zero] at h1
    obtain ⟨c', rfl⟩ := H.resC.augExact c h1
    obtain ⟨p', hp'⟩ := H.resA.augExact (p - H.θ 0 c') (H.ses.f_injective (by
      rw [map_sub, map_sub, H.θ_zero, sub_neg_eq_add, hx', map_zero]))
    exact ⟨(p', c'), Prod.ext (by
      show H.resA.chain.diff 0 p' + H.θ 0 c' = p
      rw [hp', sub_add_cancel]) rfl⟩
  acyclic := fun n x hx => by
    obtain ⟨p, c⟩ := x
    have hp : H.resA.chain.diff n p + H.θ n c = 0 := _root_.congrArg Prod.fst hx
    obtain ⟨c', rfl⟩ := H.resC.acyclic n c (_root_.congrArg Prod.snd hx)
    obtain ⟨p', hp'⟩ := H.resA.acyclic n (p - H.θ (n + 1) c') (by
      rw [map_sub, H.θ_succ, sub_neg_eq_add, hp])
    exact ⟨(p', c'), Prod.ext (by
      show H.resA.chain.diff (n + 1) p' + H.θ (n + 1) c' = p
      rw [hp', sub_add_cancel]) rfl⟩

end

/-- The lift and the corner maps always exist. -/
theorem exists_corner (S : SESData A B C) (P' : ProjResData A P) (R' : ProjResData C R) :
    ∃ H : HorseshoeData A B C P R, H.ses = S ∧ H.resA = P' ∧ H.resC = R' := by
  obtain ⟨σ, hσ⟩ := projective_lift (R'.projective 0) S.g R'.augment
    (fun p => S.g_surjective _)
  obtain ⟨u, hu⟩ := projective_lift (R'.projective 1) S.f (-(σ.comp (R'.chain.diff 0)))
    (fun p => (S.g_eq_zero_iff _).1 (by
      show S.g (-σ (R'.chain.diff 0 p)) = 0
      rw [map_neg, hσ, (R'.augDZero p).toEq, neg_zero]))
  obtain ⟨θ, h0, hs⟩ := exists_sequence (X := fun n => R (n + 1) →+ P n)
    (fun n t => (∀ c, P'.IsClosed n (t (R'.chain.diff (n + 1) c))) ∧
      match n, t with
      | 0, t => ∀ c, P'.augment (t c) = u c
      | _ + 1, _ => True)
    (fun n t t' => ∀ c, P'.chain.diff n (t' c) = -t (R'.chain.diff (n + 1) c))
    (by
      obtain ⟨k, hk⟩ := projective_lift (R'.projective 1) P'.augment u
        (fun p => P'.augSurject _)
      refine ⟨k, fun c => ?_, hk⟩
      show P'.augment (k (R'.chain.diff 1 c)) = 0
      rw [hk]
      refine S.f_injective ?_
      rw [hu]
      show -σ (R'.chain.diff 0 (R'.chain.diff 1 c)) = S.f 0
      rw [R'.chain.dd, map_zero, neg_zero, map_zero])
    (by
      rintro n t ⟨ht, -⟩
      obtain ⟨k, hk⟩ := projective_lift (R'.projective (n + 2)) (P'.chain.diff n)
        (-(t.comp (R'.chain.diff (n + 1)))) (fun p => by
          obtain ⟨y, hy⟩ := P'.exists_of_isClosed n _ (ht p)
          exact ⟨-y, by rw [map_neg, hy]; rfl⟩)
      refine ⟨k, hk, fun c => ?_, trivial⟩
      show P'.chain.diff n (k (R'.chain.diff (n + 2) c)) = 0
      rw [hk]
      show -t (R'.chain.diff (n + 1) (R'.chain.diff (n + 2) c)) = 0
      rw [R'.chain.dd, map_zero, neg_zero])
  exact ⟨⟨S, P', R', σ, θ, hσ, fun c => by rw [h0.2, hu]; rfl, hs⟩, rfl, rfl, rfl⟩

end HorseshoeData

/-! ## Mapping Cone -/

/-- The terms of the mapping cone: `B 0` in degree 0 and `A n × B (n + 1)` in degree `n + 1`. -/
def ConeTerm (A B : Nat → Type u) : Nat → Type u
  | 0 => B 0
  | n + 1 => A n × B (n + 1)

instance {A B : Nat → Type u} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)] :
    ∀ n, AddCommGroup (ConeTerm A B n)
  | 0 => inferInstanceAs (AddCommGroup (B 0))
  | n + 1 => inferInstanceAs (AddCommGroup (A n × B (n + 1)))

/-- A chain map, whose mapping cone is taken. -/
structure MappingConeData (A B : Nat → Type u) [∀ n, AddCommGroup (A n)]
    [∀ n, AddCommGroup (B n)] where
  srcChain : ChainComplexData A
  tgtChain : ChainComplexData B
  coneMap : ChainMapData srcChain tgtChain

namespace MappingConeData

variable {A B : Nat → Type u} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
  (M : MappingConeData A B)

/-- The differential of the cone: `(a, b) ↦ (-d a, f a + d b)`. -/
noncomputable def coneDiff : ∀ n, ConeTerm A B (n + 1) →+ ConeTerm A B n
  | 0 => (M.coneMap.f 0).coprod (M.tgtChain.diff 0)
  | n + 1 => ((-(M.srcChain.diff n)).comp (AddMonoidHom.fst _ _)).prod
      ((M.coneMap.f (n + 1)).coprod (M.tgtChain.diff (n + 1)))

theorem coneDiff_zero (x : A 0 × B 1) :
    M.coneDiff 0 x = M.coneMap.f 0 x.1 + M.tgtChain.diff 0 x.2 := rfl

theorem coneDiff_succ (n : Nat) (x : A (n + 1) × B (n + 2)) :
    M.coneDiff (n + 1) x =
      (-M.srcChain.diff n x.1, M.coneMap.f (n + 1) x.1 + M.tgtChain.diff (n + 1) x.2) := rfl

/-- The square of the differential is zero. -/
noncomputable def coneDdZero : ∀ (n : Nat) (x : ConeTerm A B (n + 2)),
    Path (M.coneDiff n (M.coneDiff (n + 1) x)) 0
  | 0, x => Path.stepChain (by
      show M.coneMap.f 0 (-M.srcChain.diff 0 x.1) +
        M.tgtChain.diff 0 (M.coneMap.f 1 x.1 + M.tgtChain.diff 1 x.2) = 0
      rw [map_neg, M.coneMap.comm, map_add, M.tgtChain.dd, add_zero, neg_add_cancel])
  | n + 1, x => Path.stepChain (Prod.ext (by
      show -M.srcChain.diff n (-M.srcChain.diff (n + 1) x.1) = 0
      rw [map_neg, M.srcChain.dd, neg_zero, neg_zero]) (by
      show M.coneMap.f (n + 1) (-M.srcChain.diff (n + 1) x.1) +
        M.tgtChain.diff (n + 1) (M.coneMap.f (n + 2) x.1 + M.tgtChain.diff (n + 2) x.2) = 0
      rw [map_neg, M.coneMap.comm, map_add, M.tgtChain.dd, add_zero, neg_add_cancel]))

noncomputable def coneDdZeroAt (n : Nat) (x : ConeTerm A B (n + 2)) :
    Path (M.coneDiff n (M.coneDiff (n + 1) x)) 0 :=
  M.coneDdZero n x

noncomputable def toChainComplex : ChainComplexData (ConeTerm A B) where
  diff := M.coneDiff
  ddZero := M.coneDdZero

noncomputable def cone_rweq (n : Nat) (x : ConeTerm A B (n + 2)) :
    RwEq (Path.trans (M.coneDdZero n x) (Path.refl _)) (M.coneDdZero n x) :=
  hom_right_unit _

/-- If the cone has no homology, the map is injective on homology: a cycle whose image is a
boundary is a boundary. -/
theorem injective_of_acyclic
    (h : ∀ n, ∀ x ∈ M.toChainComplex.cycles n, ∃ y, M.coneDiff n y = x) (n : Nat)
    (z : M.srcChain.Homology n) (hz : M.coneMap.homologyMap n z = 0) : z = 0 := by
  induction z using QuotientAddGroup.induction_on with
  | H a =>
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := (M.tgtChain.homologyClass_eq_zero_iff (M.coneMap.map_cycles n ha)).1 hz
    obtain ⟨y, hy⟩ := h (n + 1) ((a, -b) : A n × B (n + 1)) (by
      cases n with
      | zero =>
        show M.coneMap.f 0 a + M.tgtChain.diff 0 (-b) = 0
        rw [map_neg, hb, add_neg_cancel]
      | succ n =>
        refine Prod.ext ?_ ?_
        · show -M.srcChain.diff n a = 0
          rw [show M.srcChain.diff n a = 0 from ha, neg_zero]
        · show M.coneMap.f (n + 1) a + M.tgtChain.diff (n + 1) (-b) = 0
          rw [map_neg, hb, add_neg_cancel])
    refine (M.srcChain.homologyClass_eq_zero_iff ha).2 ⟨-y.1, ?_⟩
    rw [map_neg]
    exact _root_.congrArg Prod.fst hy

/-- If the cone has no homology, the map is surjective on homology. -/
theorem surjective_of_acyclic
    (h : ∀ n, ∀ x ∈ M.toChainComplex.cycles n, ∃ y, M.coneDiff n y = x) (n : Nat) :
    Function.Surjective (M.coneMap.homologyMap n) := by
  intro z
  induction z using QuotientAddGroup.induction_on with
  | H b =>
    obtain ⟨b, hb⟩ := b
    cases n with
    | zero =>
      obtain ⟨y, hy⟩ := h 0 b trivial
      exact ⟨M.srcChain.homologyClass 0 y.1 trivial,
        (M.tgtChain.homologyClass_eq_iff _ hb).2 ⟨y.2, eq_sub_of_add_eq' hy⟩⟩
    | succ n =>
      obtain ⟨y, hy⟩ := h (n + 1) ((0, b) : A n × B (n + 1)) (by
        cases n with
        | zero =>
          show M.coneMap.f 0 0 + M.tgtChain.diff 0 b = 0
          rw [map_zero, zero_add]
          exact hb
        | succ n =>
          refine Prod.ext ?_ ?_
          · show -M.srcChain.diff n 0 = 0
            rw [map_zero, neg_zero]
          · show M.coneMap.f (n + 1) 0 + M.tgtChain.diff (n + 1) b = 0
            rw [map_zero, zero_add]
            exact hb)
      have hy1 : -M.srcChain.diff n y.1 = 0 := _root_.congrArg Prod.fst hy
      exact ⟨M.srcChain.homologyClass (n + 1) y.1 (neg_eq_zero.1 hy1),
        (M.tgtChain.homologyClass_eq_iff _ hb).2
          ⟨y.2, eq_sub_of_add_eq' (_root_.congrArg Prod.snd hy)⟩⟩

end MappingConeData

/-! ## Mapping Cylinder -/

/-- The terms of the mapping cylinder: `A 0 × B 0` in degree 0 and `A n × A (n + 1) × B (n + 1)`
in degree `n + 1`. -/
def CylTerm (A B : Nat → Type u) : Nat → Type u
  | 0 => A 0 × B 0
  | n + 1 => A n × A (n + 1) × B (n + 1)

instance {A B : Nat → Type u} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)] :
    ∀ n, AddCommGroup (CylTerm A B n)
  | 0 => inferInstanceAs (AddCommGroup (A 0 × B 0))
  | n + 1 => inferInstanceAs (AddCommGroup (A n × A (n + 1) × B (n + 1)))

/-- A chain map, whose mapping cylinder is taken. -/
structure MappingCylData (A B : Nat → Type u) [∀ n, AddCommGroup (A n)]
    [∀ n, AddCommGroup (B n)] where
  srcChain : ChainComplexData A
  tgtChain : ChainComplexData B
  cylMap : ChainMapData srcChain tgtChain

namespace MappingCylData

variable {A B : Nat → Type u} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
  (M : MappingCylData A B)

/-- The differential of the cylinder: `(a', a, b) ↦ (-d a', a' + d a, d b - f a')`. -/
noncomputable def cylDiff : ∀ n, CylTerm A B (n + 1) →+ CylTerm A B n
  | 0 => AddMonoidHom.mk' (fun x : A 0 × A 1 × B 1 =>
      ((x.1 + M.srcChain.diff 0 x.2.1, M.tgtChain.diff 0 x.2.2 - M.cylMap.f 0 x.1) : A 0 × B 0))
      (fun x y => Prod.ext (by
        show x.1 + y.1 + M.srcChain.diff 0 (x.2.1 + y.2.1) =
          x.1 + M.srcChain.diff 0 x.2.1 + (y.1 + M.srcChain.diff 0 y.2.1)
        rw [map_add]; abel) (by
        show M.tgtChain.diff 0 (x.2.2 + y.2.2) - M.cylMap.f 0 (x.1 + y.1) =
          M.tgtChain.diff 0 x.2.2 - M.cylMap.f 0 x.1 +
            (M.tgtChain.diff 0 y.2.2 - M.cylMap.f 0 y.1)
        rw [map_add, map_add]; abel))
  | n + 1 => AddMonoidHom.mk' (fun x : A (n + 1) × A (n + 2) × B (n + 2) =>
      ((-M.srcChain.diff n x.1, x.1 + M.srcChain.diff (n + 1) x.2.1,
        M.tgtChain.diff (n + 1) x.2.2 - M.cylMap.f (n + 1) x.1) : A n × A (n + 1) × B (n + 1)))
      (fun x y => Prod.ext (by
        show -M.srcChain.diff n (x.1 + y.1) = -M.srcChain.diff n x.1 + -M.srcChain.diff n y.1
        rw [map_add]; abel) (Prod.ext (by
        show x.1 + y.1 + M.srcChain.diff (n + 1) (x.2.1 + y.2.1) =
          x.1 + M.srcChain.diff (n + 1) x.2.1 + (y.1 + M.srcChain.diff (n + 1) y.2.1)
        rw [map_add]; abel) (by
        show M.tgtChain.diff (n + 1) (x.2.2 + y.2.2) - M.cylMap.f (n + 1) (x.1 + y.1) =
          M.tgtChain.diff (n + 1) x.2.2 - M.cylMap.f (n + 1) x.1 +
            (M.tgtChain.diff (n + 1) y.2.2 - M.cylMap.f (n + 1) y.1)
        rw [map_add, map_add]; abel)))

/-- The square of the differential is zero. -/
noncomputable def cylDdZero : ∀ (n : Nat) (x : CylTerm A B (n + 2)),
    Path (M.cylDiff n (M.cylDiff (n + 1) x)) 0
  | 0, x => Path.stepChain (Prod.ext (by
      show -M.srcChain.diff 0 x.1 + M.srcChain.diff 0 (x.1 + M.srcChain.diff 1 x.2.1) = 0
      rw [map_add, M.srcChain.dd]; abel) (by
      show M.tgtChain.diff 0 (M.tgtChain.diff 1 x.2.2 - M.cylMap.f 1 x.1) -
        M.cylMap.f 0 (-M.srcChain.diff 0 x.1) = 0
      rw [map_sub, M.tgtChain.dd, map_neg, M.cylMap.comm]; abel))
  | n + 1, x => Path.stepChain (Prod.ext (by
      show -M.srcChain.diff n (-M.srcChain.diff (n + 1) x.1) = 0
      rw [map_neg, M.srcChain.dd]; abel) (Prod.ext (by
      show -M.srcChain.diff (n + 1) x.1 +
        M.srcChain.diff (n + 1) (x.1 + M.srcChain.diff (n + 2) x.2.1) = 0
      rw [map_add, M.srcChain.dd]; abel) (by
      show M.tgtChain.diff (n + 1) (M.tgtChain.diff (n + 2) x.2.2 - M.cylMap.f (n + 2) x.1) -
        M.cylMap.f (n + 1) (-M.srcChain.diff (n + 1) x.1) = 0
      rw [map_sub, M.tgtChain.dd, map_neg, M.cylMap.comm]; abel)))

noncomputable def cylinderDdZero (n : Nat) (x : CylTerm A B (n + 2)) :
    Path (M.cylDiff n (M.cylDiff (n + 1) x)) 0 :=
  M.cylDdZero n x

noncomputable def toChainComplex : ChainComplexData (CylTerm A B) where
  diff := M.cylDiff
  ddZero := M.cylDdZero

noncomputable def cyl_rweq (n : Nat) (x : CylTerm A B (n + 2)) :
    RwEq (Path.trans (M.cylDdZero n x) (Path.refl _)) (M.cylDdZero n x) :=
  hom_right_unit _

/-- The projection of the cylinder to the target: `(a', a, b) ↦ f a + b`. -/
noncomputable def proj : ChainMapData M.toChainComplex M.tgtChain where
  f := fun n => match n with
    | 0 => (M.cylMap.f 0).coprod (AddMonoidHom.id _)
    | n + 1 => ((M.cylMap.f (n + 1)).coprod (AddMonoidHom.id _)).comp
        (AddMonoidHom.snd (A n) (A (n + 1) × B (n + 1)))
  naturality := fun n x => Path.stepChain (match n, x with
    | 0, x => by
      show M.cylMap.f 0 (x.1 + M.srcChain.diff 0 x.2.1) +
        (M.tgtChain.diff 0 x.2.2 - M.cylMap.f 0 x.1) =
        M.tgtChain.diff 0 (M.cylMap.f 1 x.2.1 + x.2.2)
      rw [map_add, map_add, M.cylMap.comm]; abel
    | n + 1, x => by
      show M.cylMap.f (n + 1) (x.1 + M.srcChain.diff (n + 1) x.2.1) +
        (M.tgtChain.diff (n + 1) x.2.2 - M.cylMap.f (n + 1) x.1) =
        M.tgtChain.diff (n + 1) (M.cylMap.f (n + 2) x.2.1 + x.2.2)
      rw [map_add, map_add, M.cylMap.comm]; abel)

/-- The inclusion of the target in the cylinder. -/
noncomputable def incl : ChainMapData M.tgtChain M.toChainComplex where
  f := fun n => match n with
    | 0 => AddMonoidHom.inr (A 0) (B 0)
    | n + 1 => (AddMonoidHom.inr (A n) (A (n + 1) × B (n + 1))).comp
        (AddMonoidHom.inr (A (n + 1)) (B (n + 1)))
  naturality := fun n b => Path.stepChain (match n, b with
    | 0, b => Prod.ext (by
        show (0 : A 0) = 0 + M.srcChain.diff 0 0
        rw [map_zero, add_zero]) (by
        show M.tgtChain.diff 0 b = M.tgtChain.diff 0 b - M.cylMap.f 0 0
        rw [map_zero, sub_zero])
    | n + 1, b => Prod.ext (by
        show (0 : A n) = -M.srcChain.diff n 0
        rw [map_zero, neg_zero]) (Prod.ext (by
        show (0 : A (n + 1)) = 0 + M.srcChain.diff (n + 1) 0
        rw [map_zero, add_zero]) (by
        show M.tgtChain.diff (n + 1) b = M.tgtChain.diff (n + 1) b - M.cylMap.f (n + 1) 0
        rw [map_zero, sub_zero])))

/-- The inclusion followed by the projection is the identity. -/
noncomputable def projInclPath : ∀ (n : Nat) (b : B n), Path (M.proj.f n (M.incl.f n b)) b
  | 0, b => Path.stepChain (by
      show M.cylMap.f 0 0 + b = b
      rw [map_zero, zero_add])
  | n + 1, b => Path.stepChain (by
      show M.cylMap.f (n + 1) 0 + b = b
      rw [map_zero, zero_add])

/-- The projection followed by the inclusion is homotopic to the identity, so the cylinder is
homotopy equivalent to the target. -/
noncomputable def cylinderHomotopy : ChainHomotopyData (ChainMapData.idMap M.toChainComplex)
    (ChainMapData.comp M.proj M.incl) where
  s := fun n => match n with
    | 0 => (AddMonoidHom.inl (A 0) (A 1 × B 1)).comp (AddMonoidHom.fst (A 0) (B 0))
    | n + 1 => (AddMonoidHom.inl (A (n + 1)) (A (n + 2) × B (n + 2))).comp
        ((AddMonoidHom.fst (A (n + 1)) (B (n + 1))).comp
          (AddMonoidHom.snd (A n) (A (n + 1) × B (n + 1))))
  htpyZero := fun x => Path.stepChain (Prod.ext (by
      show x.1 + M.srcChain.diff 0 0 = x.1 - 0
      rw [map_zero, add_zero, sub_zero]) (by
      show M.tgtChain.diff 0 0 - M.cylMap.f 0 x.1 = x.2 - (M.cylMap.f 0 x.1 + x.2)
      rw [map_zero]; abel))
  htpy := fun n x => Path.stepChain (match n, x with
    | 0, x => Prod.ext (by
        show -M.srcChain.diff 0 x.2.1 + (x.1 + M.srcChain.diff 0 x.2.1) = x.1 - 0
        abel) (Prod.ext (by
        show x.2.1 + M.srcChain.diff 1 0 + 0 = x.2.1 - 0
        rw [map_zero]; abel) (by
        show M.tgtChain.diff 1 0 - M.cylMap.f 1 x.2.1 + 0 = x.2.2 - (M.cylMap.f 1 x.2.1 + x.2.2)
        rw [map_zero]; abel))
    | n + 1, x => Prod.ext (by
        show -M.srcChain.diff (n + 1) x.2.1 + (x.1 + M.srcChain.diff (n + 1) x.2.1) = x.1 - 0
        abel) (Prod.ext (by
        show x.2.1 + M.srcChain.diff (n + 2) 0 + 0 = x.2.1 - 0
        rw [map_zero]; abel) (by
        show M.tgtChain.diff (n + 2) 0 - M.cylMap.f (n + 2) x.2.1 + 0 =
          x.2.2 - (M.cylMap.f (n + 2) x.2.1 + x.2.2)
        rw [map_zero]; abel)))

end MappingCylData

/-! ## Homology -/

/-- A chain complex, whose cycles, boundaries and homology are taken. -/
structure HomologyObjData (A : Nat → Type u) [∀ n, AddCommGroup (A n)] where
  chain : ChainComplexData A

namespace HomologyObjData

variable {A B : Nat → Type u} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
  (H : HomologyObjData A)

/-- The cycles of degree `n`. -/
def cycles (n : Nat) : AddSubgroup (A n) := H.chain.cycles n

/-- The boundaries of degree `n`. -/
def boundaries (n : Nat) : AddSubgroup (A n) := H.chain.boundaries n

/-- Boundaries are cycles. -/
theorem bdyIsCycle (n : Nat) (x : A (n + 1)) : H.chain.diff n x ∈ H.cycles n :=
  H.chain.boundaries_le_cycles n ⟨x, rfl⟩

/-- The class of a boundary is zero. -/
noncomputable def bdyCycle (n : Nat) (x : A (n + 1)) :
    Path (H.chain.homologyClass n (H.chain.diff n x) (H.bdyIsCycle n x)) 0 :=
  Path.stepChain ((H.chain.homologyClass_eq_zero_iff _).2 ⟨x, rfl⟩)

/-- The map on homology sends the class of a cycle to the class of its image. -/
noncomputable def functorialPath (D : HomologyObjData B) (f : ChainMapData H.chain D.chain)
    (n : Nat) (x : A n) (hx : x ∈ H.cycles n) :
    Path (f.homologyMap n (H.chain.homologyClass n x hx))
      (D.chain.homologyClass n (f.f n x) (f.map_cycles n hx)) :=
  Path.refl _

noncomputable def bdy_rweq (n : Nat) (x : A (n + 1)) :
    RwEq (Path.trans (H.bdyCycle n x) (Path.refl _)) (H.bdyCycle n x) :=
  hom_right_unit _

end HomologyObjData

/-! ## Koszul Complex -/

/-- A chain complex of modules over a commutative ring. -/
structure ModuleComplex (R : Type u) [CommRing R] where
  /-- The terms. -/
  term : Nat → Type u
  [grp : ∀ n, AddCommGroup (term n)]
  [mod : ∀ n, Module R (term n)]
  /-- The differential. -/
  diff : ∀ n, term (n + 1) →ₗ[R] term n
  /-- Its square is zero. -/
  dd : ∀ n x, diff n (diff (n + 1) x) = 0

attribute [instance] ModuleComplex.grp ModuleComplex.mod

namespace ModuleComplex

variable {R : Type u} [CommRing R]

/-- The ring in degree 0. -/
noncomputable def ofRing (R : Type u) [CommRing R] : ModuleComplex R where
  term := fun n => match n with
    | 0 => R
    | _ + 1 => PUnit
  grp := fun n => match n with
    | 0 => inferInstanceAs (AddCommGroup R)
    | _ + 1 => inferInstanceAs (AddCommGroup PUnit)
  mod := fun n => match n with
    | 0 => inferInstanceAs (Module R R)
    | _ + 1 => inferInstanceAs (Module R PUnit)
  diff := fun _ => 0
  dd := fun _ _ => rfl

instance (K : ModuleComplex R) : ∀ n, Module R (ConeTerm K.term K.term n)
  | 0 => inferInstanceAs (Module R (K.term 0))
  | n + 1 => inferInstanceAs (Module R (K.term n × K.term (n + 1)))

/-- The differential of the cone of `x` from degree 1 to degree 0. -/
noncomputable def coneDiffZero (K : ModuleComplex R) (x : R) :
    K.term 0 × K.term 1 →ₗ[R] K.term 0 :=
  (x • (LinearMap.id : K.term 0 →ₗ[R] K.term 0)).coprod (K.diff 0)

/-- The differential of the cone of `x` in higher degrees. -/
noncomputable def coneDiffSucc (K : ModuleComplex R) (x : R) (n : Nat) :
    K.term (n + 1) × K.term (n + 2) →ₗ[R] K.term n × K.term (n + 1) :=
  ((-(K.diff n)).comp (LinearMap.fst R (K.term (n + 1)) (K.term (n + 2)))).prod
    ((x • (LinearMap.id : K.term (n + 1) →ₗ[R] K.term (n + 1))).coprod (K.diff (n + 1)))

/-- The mapping cone of the multiplication by `x` on a complex. -/
noncomputable def coneOf (x : R) (K : ModuleComplex R) : ModuleComplex R where
  term := ConeTerm K.term K.term
  diff := fun n => match n with
    | 0 => K.coneDiffZero x
    | n + 1 => K.coneDiffSucc x n
  dd := fun n y => match n, y with
    | 0, y => by
      show x • (-K.diff 0 y.1) + K.diff 0 (x • y.1 + K.diff 1 y.2) = 0
      rw [map_add, K.dd, map_smul, smul_neg, add_zero, neg_add_cancel]
    | n + 1, y => Prod.ext (by
        show -K.diff n (-K.diff (n + 1) y.1) = 0
        rw [map_neg, K.dd, neg_zero, neg_zero]) (by
        show x • (-K.diff (n + 1) y.1) + K.diff (n + 1) (x • y.1 + K.diff (n + 2) y.2) = 0
        rw [map_add, K.dd, map_smul, smul_neg, add_zero, neg_add_cancel])

/-- There is no homology in positive degrees. -/
def Acyclic (K : ModuleComplex R) : Prop :=
  ∀ n x, K.diff n x = 0 → ∃ y, K.diff (n + 1) y = x

/-- Multiplication by `x` is injective on the homology of degree 0. -/
def RegularOn (x : R) (K : ModuleComplex R) : Prop :=
  ∀ c, (∃ y, K.diff 0 y = x • c) → ∃ y, K.diff 0 y = c

/-- If `K` has no homology in positive degrees and `x` is regular on its homology of degree 0,
the cone of `x` has no homology in positive degrees. -/
theorem coneOf_acyclic {x : R} {K : ModuleComplex R} (hK : K.Acyclic) (hx : K.RegularOn x) :
    (coneOf x K).Acyclic := by
  intro n y hy
  match n, y, hy with
  | 0, (a, b), hy =>
    have hy' : x • a + K.diff 0 b = 0 := hy
    obtain ⟨u, hu⟩ := hx a ⟨-b, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hy').symm⟩
    obtain ⟨v, hv⟩ := hK 0 (b + x • u) (by rw [map_add, map_smul, hu]; exact (add_comm _ _).trans hy')
    exact ⟨(-u, v), Prod.ext (by
      show -K.diff 0 (-u) = a
      rw [map_neg, neg_neg, hu]) (by
      show x • (-u) + K.diff 1 v = b
      rw [hv, smul_neg, add_comm b, neg_add_cancel_left])⟩
  | n + 1, (a, b), hy =>
    have h1 : -K.diff n a = 0 := _root_.congrArg Prod.fst hy
    have h2 : x • a + K.diff (n + 1) b = 0 := _root_.congrArg Prod.snd hy
    obtain ⟨u, hu⟩ := hK n a (neg_eq_zero.1 h1)
    obtain ⟨v, hv⟩ := hK (n + 1) (b + x • u) (by
      rw [map_add, map_smul, hu]; exact (add_comm _ _).trans h2)
    exact ⟨(-u, v), Prod.ext (by
      show -K.diff (n + 1) (-u) = a
      rw [map_neg, neg_neg, hu]) (by
      show x • (-u) + K.diff (n + 2) v = b
      rw [hv, smul_neg, add_comm b, neg_add_cancel_left])⟩

/-- The Koszul complex of a list: the ring for the empty list, and the cone of the
multiplication by `x` on the complex of `xs` for `x :: xs`. -/
noncomputable def koszul : List R → ModuleComplex R
  | [] => ofRing R
  | x :: xs => coneOf x (koszul xs)

/-- The list is a regular sequence, read from its end: each `x` is regular on the quotient of the
ring by the entries after it, which is the homology of degree 0 of their Koszul complex. The
quotient by all entries may be zero, which some authors exclude; the notion here is also called
weakly regular. -/
def IsRegular : List R → Prop
  | [] => True
  | x :: xs => IsRegular xs ∧ (koszul xs).RegularOn x

end ModuleComplex

/-- A list of elements of a commutative ring, whose Koszul complex is taken. -/
structure KoszulData (R : Type u) [CommRing R] where
  elems : List R

namespace KoszulData

variable {R : Type u} [CommRing R] (K : KoszulData R)

/-- The Koszul complex. -/
noncomputable def complex : ModuleComplex R := ModuleComplex.koszul K.elems

/-- The differential of the Koszul complex. -/
noncomputable def diff (n : Nat) : K.complex.term (n + 1) →ₗ[R] K.complex.term n :=
  K.complex.diff n

noncomputable def ddZero (n : Nat) (x : K.complex.term (n + 2)) :
    Path (K.diff n (K.diff (n + 1) x)) 0 :=
  Path.stepChain (K.complex.dd n x)

noncomputable def koszulDdZero (n : Nat) (x : K.complex.term (n + 2)) :
    Path (K.diff n (K.diff (n + 1) x)) 0 :=
  K.ddZero n x

/-- The Koszul complex of a regular sequence has no homology in positive degrees. -/
theorem regularAcyclic (h : ModuleComplex.IsRegular K.elems) : K.complex.Acyclic := by
  obtain ⟨xs⟩ := K
  show (ModuleComplex.koszul xs).Acyclic
  induction xs with
  | nil => exact fun _ _ _ => ⟨PUnit.unit, rfl⟩
  | cons x xs ih => exact ModuleComplex.coneOf_acyclic (ih h.1) h.2

noncomputable def koszul_rweq (n : Nat) (x : K.complex.term (n + 2)) :
    RwEq (Path.trans (K.ddZero n x) (Path.refl _)) (K.ddZero n x) :=
  hom_right_unit _

/-- One integer is a regular sequence exactly when it isn't zero. The integers 1 and -1 are
included, because the quotient may be zero. -/
theorem isRegular_int_iff (a : ℤ) : ModuleComplex.IsRegular [a] ↔ a ≠ 0 := by
  constructor
  · rintro ⟨-, h⟩ rfl
    obtain ⟨y, hy⟩ := h (1 : ℤ) ⟨PUnit.unit, (zero_mul (1 : ℤ)).symm⟩
    exact absurd (show (0 : ℤ) = 1 from hy) (by decide)
  · refine fun ha => ⟨trivial, fun (c : ℤ) ⟨_, hy⟩ => ⟨PUnit.unit, ?_⟩⟩
    have h : (0 : ℤ) = a * c := hy
    exact ((mul_eq_zero.1 h.symm).resolve_left ha).symm

/-- For the element 0 the Koszul complex has homology in degree 1. -/
theorem koszul_zero_not_acyclic : ¬ (KoszulData.mk [(0 : ℤ)]).complex.Acyclic := by
  intro h
  obtain ⟨y, hy⟩ := h 0 ((1 : ℤ), PUnit.unit) (by
    show (0 : ℤ) * 1 + 0 = 0
    decide)
  have h1 : -(0 : ℤ) = 1 := _root_.congrArg Prod.fst hy
  exact absurd h1 (by decide)

end KoszulData

/-! ## Double Complex -/

/-- A double complex of abelian groups: horizontal and vertical differentials that
anticommute. -/
structure DoubleComplexData (A : Nat → Nat → Type u) [∀ p q, AddCommGroup (A p q)] where
  dh : ∀ p q, A (p + 1) q →+ A p q
  dv : ∀ p q, A p (q + 1) →+ A p q
  dhdhZero : ∀ (p q : Nat) (x : A (p + 2) q), Path (dh p q (dh (p + 1) q x)) 0
  dvdvZero : ∀ (p q : Nat) (x : A p (q + 2)), Path (dv p q (dv p (q + 1) x)) 0
  antiComm : ∀ (p q : Nat) (x : A (p + 1) (q + 1)),
    Path (dh p q (dv (p + 1) q x)) (-dv p q (dh p (q + 1) x))

namespace DoubleComplexData

variable {A : Nat → Nat → Type u} [∀ p q, AddCommGroup (A p q)] (D : DoubleComplexData A)

noncomputable def dhSquaredZero (p q : Nat) (x : A (p + 2) q) :
    Path (D.dh p q (D.dh (p + 1) q x)) 0 :=
  D.dhdhZero p q x

noncomputable def dvSquaredZero (p q : Nat) (x : A p (q + 2)) :
    Path (D.dv p q (D.dv p (q + 1) x)) 0 :=
  D.dvdvZero p q x

noncomputable def dh_rweq (p q : Nat) (x : A (p + 2) q) :
    RwEq (Path.trans (D.dhdhZero p q x) (Path.refl _)) (D.dhdhZero p q x) :=
  hom_right_unit _

noncomputable def dv_rweq (p q : Nat) (x : A p (q + 2)) :
    RwEq (Path.trans (D.dvdvZero p q x) (Path.refl _)) (D.dvdvZero p q x) :=
  hom_right_unit _

end DoubleComplexData

/-! ## Total Complex -/

/-- The term of degree `n` of the total complex: a family of elements of the groups `A p q` with
`p + q = n`. -/
abbrev TotalTerm (A : Nat → Nat → Type u) (n : Nat) : Type u :=
  ∀ i : {i : Nat × Nat // i.1 + i.2 = n}, A i.1.1 i.1.2

/-- A double complex, whose total complex is taken. -/
structure TotalComplexData (A : Nat → Nat → Type u) [∀ p q, AddCommGroup (A p q)] where
  dbl : DoubleComplexData A

namespace TotalComplexData

variable {A : Nat → Nat → Type u} [∀ p q, AddCommGroup (A p q)] (T : TotalComplexData A)

/-- The differential of the total complex is the sum of the two differentials. -/
noncomputable def diff (n : Nat) : TotalTerm A (n + 1) →+ TotalTerm A n where
  toFun := fun x i =>
    T.dbl.dh i.1.1 i.1.2 (x ⟨(i.1.1 + 1, i.1.2), by have := i.2; dsimp only; omega⟩) +
    T.dbl.dv i.1.1 i.1.2 (x ⟨(i.1.1, i.1.2 + 1), by have := i.2; dsimp only; omega⟩)
  map_zero' := by
    funext i
    simp only [Pi.zero_apply, map_zero, add_zero]
  map_add' := fun x y => by
    funext i
    simp only [Pi.add_apply, map_add]
    abel

/-- Its square is zero, because the two differentials anticommute. -/
noncomputable def ddZero (n : Nat) (x : TotalTerm A (n + 2)) :
    Path (T.diff n (T.diff (n + 1) x)) 0 :=
  Path.stepChain (by
    funext ⟨⟨p, q⟩, hpq⟩
    show T.dbl.dh p q (T.dbl.dh (p + 1) q _ + T.dbl.dv (p + 1) q _) +
      T.dbl.dv p q (T.dbl.dh p (q + 1) _ + T.dbl.dv p (q + 1) _) = 0
    rw [map_add, map_add, (T.dbl.dhdhZero p q _).toEq, (T.dbl.dvdvZero p q _).toEq,
      (T.dbl.antiComm p q _).toEq, zero_add, add_zero, neg_add_cancel])

noncomputable def totalDdZero (n : Nat) (x : TotalTerm A (n + 2)) :
    Path (T.diff n (T.diff (n + 1) x)) 0 :=
  T.ddZero n x

noncomputable def toChainComplex : ChainComplexData (TotalTerm A) where
  diff := T.diff
  ddZero := T.ddZero

noncomputable def total_rweq (n : Nat) (x : TotalTerm A (n + 2)) :
    RwEq (Path.trans (T.ddZero n x) (Path.refl _)) (T.ddZero n x) :=
  hom_right_unit _

end TotalComplexData

/-! ## Spectral Sequence -/

/-- A homological spectral sequence in the first quadrant: groups `E r p q`, differentials from
`E r p q` to `E r (p - r) (q + r - 1)` with square zero, and each page is the homology of the page
before it. The indices of the target are arguments, with equations that relate them, because
subtraction of natural numbers stops at zero. -/
structure SpectralSeqPage (E : Nat → Nat → Nat → Type u) [∀ r p q, AddCommGroup (E r p q)] where
  /-- The differential of page `r`. -/
  pageDiff : ∀ (r : Nat) {p q p' q' : Nat}, p = p' + r → q' + 1 = q + r → E r p q →+ E r p' q'
  ddZero : ∀ (r : Nat) {p q p' q' p'' q'' : Nat} (h : p = p' + r) (k : q' + 1 = q + r)
    (h' : p' = p'' + r) (k' : q'' + 1 = q' + r) (x : E r p q),
    Path (pageDiff r h' k' (pageDiff r h k x)) 0
  /-- The class of a cycle on the next page. -/
  next : ∀ (r p q : Nat) (x : E r p q),
    (∀ {p' q'} (h : p = p' + r) (k : q' + 1 = q + r), pageDiff r h k x = 0) → E (r + 1) p q
  next_add : ∀ r p q x y hx hy hxy, next r p q (x + y) hxy = next r p q x hx + next r p q y hy
  /-- Every element of the next page is the class of a cycle. -/
  next_surjective : ∀ r p q z, ∃ x hx, next r p q x hx = z
  /-- A class is zero exactly for boundaries. If no differential arrives, only zero is a
  boundary. -/
  next_eq_zero_iff : ∀ r p q x hx, next r p q x hx = 0 ↔
    x = 0 ∨ ∃ p' q' h k, ∃ y : E r p' q', pageDiff r h k y = x

namespace SpectralSeqPage

variable {E : Nat → Nat → Nat → Type u} [∀ r p q, AddCommGroup (E r p q)]
  (SS : SpectralSeqPage E)

noncomputable def pageDdZero (r : Nat) {p q p' q' p'' q'' : Nat} (h : p = p' + r)
    (k : q' + 1 = q + r) (h' : p' = p'' + r) (k' : q'' + 1 = q' + r) (x : E r p q) :
    Path (SS.pageDiff r h' k' (SS.pageDiff r h k x)) 0 :=
  SS.ddZero r h k h' k' x

/-- For `r > p` and `r > q + 1` no differential of page `r` leaves or reaches the position
`(p, q)`, so the group there stays the same on the next page. -/
noncomputable def pageStabilize (r p q : Nat) (hp : p < r) (hq : q + 1 < r) :
    E r p q ≃+ E (r + 1) p q :=
  have hc : ∀ (x : E r p q) {p' q'} (h : p = p' + r) (k : q' + 1 = q + r),
      SS.pageDiff r h k x = 0 := fun _ {p' _} h _ => absurd h (by omega)
  AddEquiv.ofBijective (AddMonoidHom.mk' (fun x => SS.next r p q x (hc x))
    (fun x y => SS.next_add r p q x y (hc x) (hc y) (hc (x + y)))) (by
      refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun z => ?_⟩
      · rcases (SS.next_eq_zero_iff r p q x (hc x)).1 hx with h | ⟨p', q', h, k, -⟩
        · exact h
        · omega
      · obtain ⟨x, hx, h⟩ := SS.next_surjective r p q z
        exact ⟨x, h⟩)

noncomputable def page_rweq (r : Nat) {p q p' q' p'' q'' : Nat} (h : p = p' + r)
    (k : q' + 1 = q + r) (h' : p' = p'' + r) (k' : q'' + 1 = q' + r) (x : E r p q) :
    RwEq (Path.trans (SS.ddZero r h k h' k' x) (Path.refl _)) (SS.ddZero r h k h' k' x) :=
  hom_right_unit _

/-- The degenerate spectral sequence, with the same groups on all pages. -/
noncomputable def degenerate (G : Nat → Nat → Type u) [∀ p q, AddCommGroup (G p q)] :
    SpectralSeqPage (fun _ p q => G p q) where
  pageDiff := fun _ _ _ _ _ _ _ => 0
  ddZero := fun _ _ _ _ _ _ _ _ _ _ _ _ => Path.refl _
  next := fun _ _ _ x _ => x
  next_add := fun _ _ _ _ _ _ _ _ => rfl
  next_surjective := fun _ _ _ z => ⟨z, fun _ _ => rfl, rfl⟩
  next_eq_zero_iff := fun _ _ _ x _ =>
    ⟨Or.inl, fun h => h.elim id fun ⟨_, _, _, _, _, hy⟩ => hy.symm⟩

end SpectralSeqPage

/-! ## Exact Triangle -/

/-- Three homomorphisms `A → B → C → A` with the image of each equal to the kernel of the next,
like the maps on homology of a triangle with the degrees left out. -/
structure ExactTriData (A B C : Type u) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] where
  f : A →+ B
  g : B →+ C
  h : C →+ A
  gfZero : ∀ a : A, Path (g (f a)) 0
  hgZero : ∀ b : B, Path (h (g b)) 0
  fhZero : ∀ c : C, Path (f (h c)) 0
  exactB : ∀ b, g b = 0 → ∃ a, f a = b
  exactC : ∀ c, h c = 0 → ∃ b, g b = c
  exactA : ∀ a, f a = 0 → ∃ c, h c = a

namespace ExactTriData

variable {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  (T : ExactTriData A B C)

noncomputable def rotate : ExactTriData B C A where
  f := T.g; g := T.h; h := T.f
  gfZero := T.hgZero; hgZero := T.fhZero; fhZero := T.gfZero
  exactB := T.exactC; exactC := T.exactA; exactA := T.exactB

noncomputable def rotate2 : ExactTriData C A B := T.rotate.rotate

theorem rotate3_f : T.rotate2.rotate.f = T.f := rfl
theorem rotate3_g : T.rotate2.rotate.g = T.g := rfl
theorem rotate3_h : T.rotate2.rotate.h = T.h := rfl
/-- The zero of the first group is sent to zero by the map of the third rotation. -/
theorem rotate3_zero : T.rotate2.rotate.f 0 = 0 := map_zero _

/-- `f` is bijective exactly when the third group is zero. -/
theorem f_bijective_iff : Function.Bijective T.f ↔ ∀ c : C, c = 0 := by
  constructor
  · intro h c
    have h1 : T.h c = 0 := h.1 ((T.fhZero c).toEq.trans (map_zero _).symm)
    obtain ⟨b, rfl⟩ := T.exactC c h1
    obtain ⟨a, rfl⟩ := h.2 b
    exact (T.gfZero a).toEq
  · intro h
    refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun b => T.exactB b (h _)⟩
    obtain ⟨c, rfl⟩ := T.exactA a ha
    rw [h c, map_zero]

noncomputable def rotateGfZero (b : B) : Path (T.rotate.g (T.rotate.f b)) 0 :=
  T.rotate.gfZero b

noncomputable def gfZero_rweq (a : A) :
    RwEq (Path.trans (T.gfZero a) (Path.refl _)) (T.gfZero a) :=
  hom_right_unit _

noncomputable def hgZero_rweq (b : B) :
    RwEq (Path.trans (T.hgZero b) (Path.refl _)) (T.hgZero b) :=
  hom_right_unit _

noncomputable def fhZero_rweq (c : C) :
    RwEq (Path.trans (T.fhZero c) (Path.refl _)) (T.fhZero c) :=
  hom_right_unit _

end ExactTriData

/-! ## Named equations

The records from here on are not the theorems they are named after. Each holds values in a type
`A` and one or two equations between them, which are assumed. Nothing connects the values with a
complex, a resolution or a functor. -/

/-! ### Balancing Tor -/

/-- Two sequences with equal entries. That `Tor` can be computed from a resolution of either
variable isn't proved here. -/
structure BalancingTor (A : Type u) where
  torL : Nat → A
  torR : Nat → A
  balance : ∀ n : Nat, Path (torL n) (torR n)

namespace BalancingTor

variable {A : Type u} (B : BalancingTor A)

noncomputable def balanced (n : Nat) : Path (B.torL n) (B.torR n) := B.balance n
noncomputable def balancedSymm (n : Nat) : Path (B.torR n) (B.torL n) := Path.symm (B.balance n)

noncomputable def balance_roundtrip (n : Nat) :
    RwEq (Path.trans (B.balance n) (Path.symm (B.balance n))) (Path.refl _) :=
  hom_inverse_cancel _

noncomputable def balance_roundtrip_left (n : Nat) :
    RwEq (Path.trans (Path.symm (B.balance n)) (B.balance n)) (Path.refl _) :=
  hom_inverse_cancel_left _

end BalancingTor

/-! ### Yoneda Ext -/

/-- For each `n` an associative and commutative operation on the same type. The Baer sum of
extensions is an operation of this kind; extensions are not defined here. -/
structure YonedaExt (A : Type u) where
  baerSum : Nat → A → A → A
  baerAssoc : ∀ (n : Nat) (x y z : A),
    Path (baerSum n (baerSum n x y) z) (baerSum n x (baerSum n y z))
  baerComm : ∀ (n : Nat) (x y : A),
    Path (baerSum n x y) (baerSum n y x)

namespace YonedaExt

variable {A : Type u} (Y : YonedaExt A)

noncomputable def assoc (n : Nat) (x y z : A) :
    Path (Y.baerSum n (Y.baerSum n x y) z) (Y.baerSum n x (Y.baerSum n y z)) :=
  Y.baerAssoc n x y z

noncomputable def comm (n : Nat) (x y : A) :
    Path (Y.baerSum n x y) (Y.baerSum n y x) :=
  Y.baerComm n x y

noncomputable def pentagon (n : Nat) (w x y z : A) :
    Path (Y.baerSum n (Y.baerSum n (Y.baerSum n w x) y) z)
         (Y.baerSum n w (Y.baerSum n x (Y.baerSum n y z))) := by
  -- Step 1: assoc on outer: ((wx)y)z → (wx)(yz)
  have h1 := Y.baerAssoc n (Y.baerSum n w x) y z
  -- Step 2: assoc on left part: (wx)(yz) → w(x(yz))
  have h2 := Y.baerAssoc n w x (Y.baerSum n y z)
  exact Path.trans h1 h2

noncomputable def assoc_rweq (n : Nat) (x y z : A) :
    RwEq (Path.trans (Y.baerAssoc n x y z) (Path.refl _)) (Y.baerAssoc n x y z) :=
  hom_right_unit _

noncomputable def comm_rweq (n : Nat) (x y : A) :
    RwEq (Path.trans (Y.baerComm n x y) (Path.refl _)) (Y.baerComm n x y) :=
  hom_right_unit _

end YonedaExt

/-! ### UCT -/

/-- Three sequences with `cohomology n = homPart n + extPart n`. The universal coefficient theorem
is an exact sequence of groups; it isn't proved here. -/
structure UCTSplit (A : Type u) where
  add : A → A → A
  cohomology : Nat → A
  homPart : Nat → A
  extPart : Nat → A
  split : ∀ n : Nat, Path (cohomology n) (add (homPart n) (extPart n))

namespace UCTSplit

variable {A : Type u} (U : UCTSplit A)

noncomputable def uctSplit (n : Nat) : Path (U.cohomology n) (U.add (U.homPart n) (U.extPart n)) :=
  U.split n

noncomputable def uct_rweq (n : Nat) :
    RwEq (Path.trans (U.split n) (Path.refl _)) (U.split n) :=
  hom_right_unit _

end UCTSplit

/-! ### Künneth -/

/-- Three sequences with `tensorHom n = tensorSum n + torTerm n`. The Künneth theorem is an exact
sequence of groups; it isn't proved here. -/
structure KunnethSplit (A : Type u) where
  add : A → A → A
  tensorHom : Nat → A
  tensorSum : Nat → A
  torTerm : Nat → A
  split : ∀ n : Nat, Path (tensorHom n) (add (tensorSum n) (torTerm n))

namespace KunnethSplit

variable {A : Type u} (K : KunnethSplit A)

noncomputable def kunnethSplit (n : Nat) :
    Path (K.tensorHom n) (K.add (K.tensorSum n) (K.torTerm n)) :=
  K.split n

/-- If the `Tor` term is a neutral element, the other summand is all there is. -/
noncomputable def torFreeSplit (n : Nat) {zero : A} (addZero : ∀ x, Path (K.add x zero) x)
    (torZero : Path (K.torTerm n) zero) : Path (K.tensorHom n) (K.tensorSum n) :=
  Path.trans (K.split n)
    (Path.trans (Path.congrArg (K.add (K.tensorSum n)) torZero) (addZero _))

noncomputable def kunneth_rweq (n : Nat) :
    RwEq (Path.trans (K.split n) (Path.refl _)) (K.split n) :=
  hom_right_unit _

end KunnethSplit

/-! ### Dimension Shifting -/

/-- Two sequences, one of which is the other moved by one place. The isomorphism of `Ext` groups
of a syzygy isn't proved here. -/
structure DimShift (A : Type u) where
  ext : Nat → A
  extShifted : Nat → A
  shift : ∀ n : Nat, Path (ext (n + 1)) (extShifted n)

namespace DimShift

variable {A : Type u} (D : DimShift A)

noncomputable def dimShift (n : Nat) : Path (D.ext (n + 1)) (D.extShifted n) := D.shift n

noncomputable def shift_rweq (n : Nat) :
    RwEq (Path.trans (D.shift n) (Path.refl _)) (D.shift n) :=
  hom_right_unit _

noncomputable def shift_roundtrip (n : Nat) :
    RwEq (Path.trans (D.shift n) (Path.symm (D.shift n))) (Path.refl _) :=
  hom_inverse_cancel _

end DimShift

/-! ### Derived Localization -/

/-- A function `localize` with the same value at `x` and `qiso x`. -/
structure DerivedLoc (A : Type u) where
  localize : A → A
  qiso : A → A
  locQiso : ∀ x : A, Path (localize (qiso x)) (localize x)

namespace DerivedLoc

variable {A : Type u} (D : DerivedLoc A)

noncomputable def locQuasiIso (x : A) : Path (D.localize (D.qiso x)) (D.localize x) :=
  D.locQiso x

noncomputable def loc_rweq (x : A) :
    RwEq (Path.trans (D.locQiso x) (Path.refl _)) (D.locQiso x) :=
  hom_right_unit _

end DerivedLoc

/-! ## Grothendieck SS -/

/-- A spectral sequence whose second page is a given family of groups. In Grothendieck's
theorem these are the values `(Lₚ G)(L_q F)(A)`, and the sequence converges to the derived functors
of the composite. Neither is recorded here. -/
structure GrothendieckSS (E : Nat → Nat → Nat → Type u) [∀ r p q, AddCommGroup (E r p q)]
    (E2 : Nat → Nat → Type u) [∀ p q, AddCommGroup (E2 p q)] where
  ssData : SpectralSeqPage E
  e2Id : ∀ (p q : Nat), E 2 p q ≃+ E2 p q

namespace GrothendieckSS

variable {E : Nat → Nat → Nat → Type u} [∀ r p q, AddCommGroup (E r p q)]
    {E2 : Nat → Nat → Type u} [∀ p q, AddCommGroup (E2 p q)] (G : GrothendieckSS E E2)

/-- The given groups. -/
abbrev e2 (_ : GrothendieckSS E E2) : Nat → Nat → Type u := E2

noncomputable def e2Ident (p q : Nat) (x : E 2 p q) :
    Path ((G.e2Id p q).symm (G.e2Id p q x)) x :=
  Path.stepChain ((G.e2Id p q).symm_apply_apply x)

noncomputable def ssDdZero (r : Nat) {p q p' q' p'' q'' : Nat} (h : p = p' + r)
    (k : q' + 1 = q + r) (h' : p' = p'' + r) (k' : q'' + 1 = q' + r) (x : E r p q) :
    Path (G.ssData.pageDiff r h' k' (G.ssData.pageDiff r h k x)) 0 :=
  G.ssData.ddZero r h k h' k' x

noncomputable def e2_rweq (p q : Nat) (x : E 2 p q) :
    RwEq (Path.trans (G.e2Ident p q x) (Path.refl _)) (G.e2Ident p q x) :=
  hom_right_unit _

/-- If the second page has only the row `q = 0`, all differentials of the second page are
zero. -/
theorem pageDiff_two_eq_zero (h0 : ∀ p q (x : E2 p (q + 1)), x = 0) {p q p' q' : Nat}
    (h : p = p' + 2) (k : q' + 1 = q + 2) (x : E 2 p q) : G.ssData.pageDiff 2 h k x = 0 := by
  obtain rfl : q' = q + 1 := by omega
  refine (G.e2Id p' (q + 1)).injective ?_
  rw [h0 p' q (G.e2Id p' (q + 1) _), map_zero]

end GrothendieckSS

end

end Homological
end Path
end ComputationalPaths
