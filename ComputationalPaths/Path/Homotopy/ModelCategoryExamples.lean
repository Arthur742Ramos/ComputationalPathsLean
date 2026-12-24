/-
# Notions around model categories, with their action on paths

This file states notions that occur with model categories, each with its defining equations,
and the action of the maps involved on computational paths:

1. **Chain complexes** of abelian groups, with `d ∘ d = 0`, and chain maps
2. **Simplicial objects** with the simplicial identities
3. **Adjunctions** between types with their paths as maps
4. **Cylinder and path objects**, and the homotopies they define
5. **Weak factorization systems** on types, with injections and surjections as example
6. **Retracts**
7. **Derived functors** by cofibrant and fibrant replacement
8. **Preservation of weak equivalences**, for the trivial model structure on paths

No model structure on chain complexes or simplicial sets is constructed here.

The main development is in the namespace `ComputationalPaths.Path.Homotopy.ModelCategoryExamplesDeep`.
The end of the file restates some of its declarations in the namespace
`ComputationalPaths.Path.Homotopy.ModelCategoryExamples`,
and adds paths for some of their equations.
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.ModelCategory
import ComputationalPaths.Path.Homotopy.SimplicialSet
import ComputationalPaths.Path.Rewrite.TraceCollapse
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Logic.IsEmpty.Defs
import ComputationalPaths.Path.Homotopy.ModelCategory

namespace ComputationalPaths.Path.Homotopy.ModelCategoryExamplesDeep

open ComputationalPaths.Path

universe u v

noncomputable section

/-! ## §1  Chain Complex Basics -/

/-- A chain complex is a sequence of abelian groups with additive differentials that compose to
zero. -/
structure ChainComplex (C : Nat → Type u) where
  /-- The group structures. -/
  grp : (n : Nat) → AddCommGroup (C n)
  d : {n : Nat} → C (n + 1) → C n
  /-- The differential is additive. -/
  d_add : ∀ {n : Nat} (x y : C (n + 1)),
    d ((grp (n + 1)).toAdd.add x y) = (grp n).toAdd.add (d x) (d y)
  /-- The differential composes to zero. -/
  d_d : ∀ {n : Nat} (x : C (n + 2)), d (d x) = (grp n).toZero.zero

/-- The zero of degree `n`. -/
def ChainComplex.zero {C : Nat → Type u} (cx : ChainComplex C) (n : Nat) : C n :=
  (cx.grp n).toZero.zero

/-- `d (d x) = 0` as a path. -/
noncomputable def dd_zero_path {C : Nat → Type u} (cx : ChainComplex C) {n : Nat}
    (x : C (n + 2)) : Path (cx.d (cx.d x)) (cx.zero n) :=
  Path.stepChain (cx.d_d x)

/-- The chain complex with `ℤ` in every degree, multiplication by `k` from degree 1 to degree 0,
and zero maps above. -/
def timesComplex (k : Int) : ChainComplex (fun _ => Int) where
  grp := fun _ => inferInstance
  d := fun {n} x => if n = 0 then k * x else 0
  d_add := fun {n} x y => by
    change (if n = 0 then k * (x + y) else 0) =
      (if n = 0 then k * x else 0) + (if n = 0 then k * y else 0)
    split
    · exact Int.mul_add k x y
    · rfl
  d_d := fun {n} x => by
    change (if n = 0 then k * (if n + 1 = 0 then k * x else 0) else 0) = 0
    rw [if_neg (Nat.succ_ne_zero n), Int.mul_zero, ite_self]

/-- The identity in every degree is not the differential of a chain complex on `ℤ`. -/
theorem identity_not_differential :
    ¬ ∃ cx : ChainComplex (fun _ => Int), ∀ (n : Nat) (x : Int), cx.d (n := n) x = x := by
  rintro ⟨cx, h⟩
  have hz : ∀ x : Int, x = cx.zero 0 := fun x =>
    ((h 0 (cx.d (n := 1) x)).trans (h 1 x)).symm.trans (cx.d_d (n := 0) x)
  exact absurd ((hz 0).trans (hz 1).symm) (by decide)

/-- Graded element: a pair (n, x) where x : C n. -/
structure GradedElem (C : Nat → Type u) where
  degree : Nat
  elem   : C degree

/-- Apply differential to a path. -/
noncomputable def dMap {C : Nat → Type u} (cx : ChainComplex C)
    {n : Nat} {x y : C (n + 1)} (p : Path x y) : Path (cx.d x) (cx.d y) :=
  Path.congrArg cx.d p

/-- Differential respects reflexivity. -/
theorem dMap_refl {C : Nat → Type u} (cx : ChainComplex C)
    {n : Nat} (x : C (n + 1)) :
    dMap cx (Path.refl x) = Path.refl (cx.d x) := by
  simp [dMap]

/-- Differential distributes over composition. -/
theorem dMap_trans {C : Nat → Type u} (cx : ChainComplex C)
    {n : Nat} {x y z : C (n + 1)} (p : Path x y) (q : Path y z) :
    dMap cx (Path.trans p q) = Path.trans (dMap cx p) (dMap cx q) := by
  simp [dMap]

/-- Differential commutes with symmetry. -/
theorem dMap_symm {C : Nat → Type u} (cx : ChainComplex C)
    {n : Nat} {x y : C (n + 1)} (p : Path x y) :
    dMap cx (Path.symm p) = Path.symm (dMap cx p) := by
  simp [dMap]

/-- Double differential on paths. -/
noncomputable def ddMap {C : Nat → Type u} (cx : ChainComplex C)
    {n : Nat} {x y : C (n + 2)} (p : Path x y) :
    Path (cx.d (cx.d x)) (cx.d (cx.d y)) :=
  dMap cx (dMap cx p)

/-- Double differential on refl. -/
theorem ddMap_refl {C : Nat → Type u} (cx : ChainComplex C)
    {n : Nat} (x : C (n + 2)) :
    ddMap cx (Path.refl x) = Path.refl (cx.d (cx.d x)) := by
  simp [ddMap, dMap]

/-- Double differential distributes over trans. -/
theorem ddMap_trans {C : Nat → Type u} (cx : ChainComplex C)
    {n : Nat} {x y z : C (n + 2)} (p : Path x y) (q : Path y z) :
    ddMap cx (Path.trans p q) = Path.trans (ddMap cx p) (ddMap cx q) := by
  simp [ddMap, dMap]

/-! ## §2  Chain Maps -/

/-- A chain map between chain complexes: additive maps that commute with the differentials. -/
structure ChainMap {C D : Nat → Type u}
    (cC : ChainComplex C) (cD : ChainComplex D) where
  f : {n : Nat} → C n → D n
  /-- The maps are additive. -/
  f_add : ∀ {n : Nat} (x y : C n),
    f ((cC.grp n).toAdd.add x y) = (cD.grp n).toAdd.add (f x) (f y)
  /-- They commute with the differentials. -/
  comm : ∀ {n : Nat} (x : C (n + 1)), f (cC.d x) = cD.d (f x)

/-- The commuting square of a chain map as a path. -/
noncomputable def chainMap_comm_path {C D : Nat → Type u}
    {cC : ChainComplex C} {cD : ChainComplex D} (φ : ChainMap cC cD) {n : Nat} (x : C (n + 1)) :
    Path (φ.f (cC.d x)) (cD.d (φ.f x)) :=
  Path.stepChain (φ.comm x)

/-- A chain map sends cycles to cycles. -/
theorem chainMap_cycle {C D : Nat → Type u}
    {cC : ChainComplex C} {cD : ChainComplex D} (φ : ChainMap cC cD) {n : Nat} (x : C (n + 1))
    (hx : cC.d x = cC.zero n) : cD.d (φ.f x) = cD.zero n := by
  have h0 : φ.f (cC.zero n) = cD.zero n := by
    let _ := cC.grp n
    let _ := cD.grp n
    have h : φ.f (0 + 0 : C n) = φ.f (0 : C n) + φ.f (0 : C n) := φ.f_add 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  rw [← φ.comm, hx, h0]

/-- Chain map applied to paths. -/
noncomputable def chainMapPath {C D : Nat → Type u}
    {cC : ChainComplex C} {cD : ChainComplex D}
    (φ : ChainMap cC cD) {n : Nat} {x y : C n} (p : Path x y) :
    Path (φ.f x) (φ.f y) :=
  Path.congrArg φ.f p

/-- Chain map respects reflexivity. -/
theorem chainMapPath_refl {C D : Nat → Type u}
    {cC : ChainComplex C} {cD : ChainComplex D}
    (φ : ChainMap cC cD) {n : Nat} (x : C n) :
    chainMapPath φ (Path.refl x) = Path.refl (φ.f x) := by
  simp [chainMapPath]

/-- Chain map distributes over trans. -/
theorem chainMapPath_trans {C D : Nat → Type u}
    {cC : ChainComplex C} {cD : ChainComplex D}
    (φ : ChainMap cC cD) {n : Nat} {x y z : C n}
    (p : Path x y) (q : Path y z) :
    chainMapPath φ (Path.trans p q) =
    Path.trans (chainMapPath φ p) (chainMapPath φ q) := by
  simp [chainMapPath]

/-- Chain map commutes with symm. -/
theorem chainMapPath_symm {C D : Nat → Type u}
    {cC : ChainComplex C} {cD : ChainComplex D}
    (φ : ChainMap cC cD) {n : Nat} {x y : C n}
    (p : Path x y) :
    chainMapPath φ (Path.symm p) = Path.symm (chainMapPath φ p) := by
  simp [chainMapPath]

/-- Composition of chain maps. -/
noncomputable def chainMapComp {C D E : Nat → Type u}
    {cC : ChainComplex C} {cD : ChainComplex D} {cE : ChainComplex E}
    (ψ : ChainMap cD cE) (φ : ChainMap cC cD) : ChainMap cC cE where
  f := fun x => ψ.f (φ.f x)
  f_add := fun x y => (_root_.congrArg ψ.f (φ.f_add x y)).trans (ψ.f_add _ _)
  comm := fun x => (_root_.congrArg ψ.f (φ.comm x)).trans (ψ.comm _)

/-- Composition of chain maps on paths. -/
theorem chainMapComp_path {C D E : Nat → Type u}
    {cC : ChainComplex C} {cD : ChainComplex D} {cE : ChainComplex E}
    (ψ : ChainMap cD cE) (φ : ChainMap cC cD)
    {n : Nat} {x y : C n} (p : Path x y) :
    chainMapPath (chainMapComp ψ φ) p =
    Path.congrArg (fun z => ψ.f (φ.f z)) p := by
  simp [chainMapPath, chainMapComp]

/-- Identity chain map. -/
noncomputable def chainMapId {C : Nat → Type u}
    (cC : ChainComplex C) : ChainMap cC cC where
  f := fun x => x
  f_add := fun _ _ => rfl
  comm := fun _ => rfl

/-- Identity chain map acts trivially on paths. -/
theorem chainMapId_path {C : Nat → Type u}
    {cC : ChainComplex C} {n : Nat} {x y : C n} (p : Path x y) :
    chainMapPath (chainMapId cC) p = p := by
  simp [chainMapPath, chainMapId]

/-! ## §3  Simplicial Structure -/

/-- A simplicial object in types: a sequence of types with face and degeneracy maps that satisfy
the simplicial identities. -/
structure SimplicialObject (X : Nat → Type u) where
  face : {n : Nat} → (i : Fin (n + 2)) → X (n + 1) → X n
  degen : {n : Nat} → (i : Fin (n + 1)) → X n → X (n + 1)
  /-- The simplicial identities. -/
  identities : KanComplex.SimplicialIdentities ⟨X, fun _ i => face i, fun _ i => degen i⟩

/-- The nerve of a small category. -/
def nerveObject (C : NerveRealization.SmallCatData.{u}) :
    SimplicialObject (NerveRealization.nerve C).obj where
  face := fun {n} i => (NerveRealization.nerve C).face n i
  degen := fun {n} i => (NerveRealization.nerve C).degen n i
  identities := NerveRealization.nerve_identities C

/-- The identity `d_i d_j = d_{j-1} d_i` for `i < j`, as a path. -/
noncomputable def face_face_path {X : Nat → Type u} (S : SimplicialObject X)
    {n : Nat} (i j : Fin (n + 3)) (h : i.val < j.val) (x : X (n + 2)) :
    Path (S.face (⟨i.val, by omega⟩ : Fin (n + 2)) (S.face j x))
      (S.face (⟨j.val - 1, by omega⟩ : Fin (n + 2)) (S.face i x)) :=
  Path.stepChain (S.identities.face_face n i j h x)

/-- Face map applied to paths. -/
noncomputable def faceMap {X : Nat → Type u} (S : SimplicialObject X)
    {n : Nat} (i : Fin (n + 2)) {x y : X (n + 1)} (p : Path x y) :
    Path (S.face i x) (S.face i y) :=
  Path.congrArg (S.face i) p

/-- Face map respects refl. -/
theorem faceMap_refl {X : Nat → Type u} (S : SimplicialObject X)
    {n : Nat} (i : Fin (n + 2)) (x : X (n + 1)) :
    faceMap S i (Path.refl x) = Path.refl (S.face i x) := by
  simp [faceMap]

/-- Face map distributes over trans. -/
theorem faceMap_trans {X : Nat → Type u} (S : SimplicialObject X)
    {n : Nat} (i : Fin (n + 2)) {x y z : X (n + 1)}
    (p : Path x y) (q : Path y z) :
    faceMap S i (Path.trans p q) = Path.trans (faceMap S i p) (faceMap S i q) := by
  simp [faceMap]

/-- Degeneracy map applied to paths. -/
noncomputable def degenMap {X : Nat → Type u} (S : SimplicialObject X)
    {n : Nat} (i : Fin (n + 1)) {x y : X n} (p : Path x y) :
    Path (S.degen i x) (S.degen i y) :=
  Path.congrArg (S.degen i) p

/-- Degeneracy map respects refl. -/
theorem degenMap_refl {X : Nat → Type u} (S : SimplicialObject X)
    {n : Nat} (i : Fin (n + 1)) (x : X n) :
    degenMap S i (Path.refl x) = Path.refl (S.degen i x) := by
  simp [degenMap]

/-- Degeneracy map distributes over trans. -/
theorem degenMap_trans {X : Nat → Type u} (S : SimplicialObject X)
    {n : Nat} (i : Fin (n + 1)) {x y z : X n}
    (p : Path x y) (q : Path y z) :
    degenMap S i (Path.trans p q) = Path.trans (degenMap S i p) (degenMap S i q) := by
  simp [degenMap]

/-- Composite face-face map. -/
noncomputable def faceFace {X : Nat → Type u} (S : SimplicialObject X)
    {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 3))
    {x y : X (n + 2)} (p : Path x y) :
    Path (S.face i (S.face j x)) (S.face i (S.face j y)) :=
  faceMap S i (faceMap S j p)

/-- Composite face-face on refl. -/
theorem faceFace_refl {X : Nat → Type u} (S : SimplicialObject X)
    {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 3)) (x : X (n + 2)) :
    faceFace S i j (Path.refl x) = Path.refl (S.face i (S.face j x)) := by
  simp [faceFace, faceMap]

/-! ## §4  Quillen Adjunction -/

/-- Data for an adjunction L ⊣ R between two types with their paths as maps.  In the trivial model
structure on paths every path belongs to every class, so L and R preserve the classes
(`quillenAdj_preserves`).  The triangle identities hold up to `RwEq`
(`quillenAdj_triangles`), because parallel paths of a type are related by `RwEq`; that they
hold for the traces is the extra condition `TriangleId`.  Since the unit and the counit are
paths, L and R are inverse to each other on points. -/
structure QuillenAdjData (A B : Type u) where
  L : A → B
  R : B → A
  unit : (a : A) → Path a (R (L a))
  counit : (b : B) → Path (L (R b)) b

/-- Left functor on paths. -/
noncomputable def leftPath {A B : Type u} (Q : QuillenAdjData A B)
    {a₁ a₂ : A} (p : Path a₁ a₂) : Path (Q.L a₁) (Q.L a₂) :=
  Path.congrArg Q.L p

/-- Any two parallel paths are related by `RwEq`. -/
theorem parallel_rweq {A : Type u} {a b : A} (p q : Path a b) : Nonempty (RwEq p q) :=
  ⟨QuotientPathInduction.rweqAny p q⟩

/-- Right functor on paths. -/
noncomputable def rightPath {A B : Type u} (Q : QuillenAdjData A B)
    {b₁ b₂ : B} (p : Path b₁ b₂) : Path (Q.R b₁) (Q.R b₂) :=
  Path.congrArg Q.R p

/-- The identity adjunction. -/
noncomputable def quillenAdjId (A : Type u) : QuillenAdjData A A where
  L := fun a => a
  R := fun a => a
  unit := fun a => Path.refl a
  counit := fun a => Path.refl a

/-- There is no such adjunction between types with different numbers of points. -/
theorem quillenAdj_bool_unit : IsEmpty (QuillenAdjData Bool Unit) :=
  ⟨fun Q => absurd ((Q.unit true).toEq.trans (Q.unit false).toEq.symm) (by decide)⟩

/-- Both functors preserve cofibrations, fibrations and weak equivalences of the trivial model
structure. -/
theorem quillenAdj_preserves {A B : Type u} (Q : QuillenAdjData A B) :
    (∀ {a₁ a₂ : A} (p : Path a₁ a₂), (pathModelCategory B).cof (leftPath Q p) ∧
      (pathModelCategory B).weq (leftPath Q p)) ∧
    ∀ {b₁ b₂ : B} (p : Path b₁ b₂), (pathModelCategory A).fib (rightPath Q p) ∧
      (pathModelCategory A).weq (rightPath Q p) :=
  ⟨fun p => ⟨rfl, path_is_weak_equivalence B (leftPath Q p)⟩,
    fun p => ⟨rfl, path_is_weak_equivalence A (rightPath Q p)⟩⟩

/-- The triangle identities up to `RwEq`. -/
theorem quillenAdj_triangles {A B : Type u} (Q : QuillenAdjData A B) (a : A) (b : B) :
    Nonempty (RwEq (Path.trans (leftPath Q (Q.unit a)) (Q.counit (Q.L a))) (Path.refl (Q.L a))) ∧
      Nonempty (RwEq (Path.trans (Q.unit (Q.R b)) (rightPath Q (Q.counit b)))
        (Path.refl (Q.R b))) :=
  ⟨parallel_rweq _ _, parallel_rweq _ _⟩

/-- Left functor respects refl. -/
theorem leftPath_refl {A B : Type u} (Q : QuillenAdjData A B) (a : A) :
    leftPath Q (Path.refl a) = Path.refl (Q.L a) := by
  simp [leftPath]

/-- Right functor respects refl. -/
theorem rightPath_refl {A B : Type u} (Q : QuillenAdjData A B) (b : B) :
    rightPath Q (Path.refl b) = Path.refl (Q.R b) := by
  simp [rightPath]

/-- Left functor distributes over trans. -/
theorem leftPath_trans {A B : Type u} (Q : QuillenAdjData A B)
    {a₁ a₂ a₃ : A} (p : Path a₁ a₂) (q : Path a₂ a₃) :
    leftPath Q (Path.trans p q) = Path.trans (leftPath Q p) (leftPath Q q) := by
  simp [leftPath]

/-- Right functor distributes over trans. -/
theorem rightPath_trans {A B : Type u} (Q : QuillenAdjData A B)
    {b₁ b₂ b₃ : B} (p : Path b₁ b₂) (q : Path b₂ b₃) :
    rightPath Q (Path.trans p q) = Path.trans (rightPath Q p) (rightPath Q q) := by
  simp [rightPath]

/-- Left functor commutes with symm. -/
theorem leftPath_symm {A B : Type u} (Q : QuillenAdjData A B)
    {a₁ a₂ : A} (p : Path a₁ a₂) :
    leftPath Q (Path.symm p) = Path.symm (leftPath Q p) := by
  simp [leftPath]

/-- Right functor commutes with symm. -/
theorem rightPath_symm {A B : Type u} (Q : QuillenAdjData A B)
    {b₁ b₂ : B} (p : Path b₁ b₂) :
    rightPath Q (Path.symm p) = Path.symm (rightPath Q p) := by
  simp [rightPath]

/-- Round-trip R ∘ L on paths. -/
noncomputable def roundTripRL {A B : Type u} (Q : QuillenAdjData A B)
    {a₁ a₂ : A} (p : Path a₁ a₂) : Path (Q.R (Q.L a₁)) (Q.R (Q.L a₂)) :=
  rightPath Q (leftPath Q p)

/-- Round-trip RL on refl. -/
theorem roundTripRL_refl {A B : Type u} (Q : QuillenAdjData A B) (a : A) :
    roundTripRL Q (Path.refl a) = Path.refl (Q.R (Q.L a)) := by
  simp [roundTripRL, leftPath, rightPath]

/-- Round-trip L ∘ R on paths. -/
noncomputable def roundTripLR {A B : Type u} (Q : QuillenAdjData A B)
    {b₁ b₂ : B} (p : Path b₁ b₂) : Path (Q.L (Q.R b₁)) (Q.L (Q.R b₂)) :=
  leftPath Q (rightPath Q p)

/-- Round-trip LR on refl. -/
theorem roundTripLR_refl {A B : Type u} (Q : QuillenAdjData A B) (b : B) :
    roundTripLR Q (Path.refl b) = Path.refl (Q.L (Q.R b)) := by
  simp [roundTripLR, leftPath, rightPath]

/-- Round-trip RL distributes over trans. -/
theorem roundTripRL_trans {A B : Type u} (Q : QuillenAdjData A B)
    {a₁ a₂ a₃ : A} (p : Path a₁ a₂) (q : Path a₂ a₃) :
    roundTripRL Q (Path.trans p q) =
    Path.trans (roundTripRL Q p) (roundTripRL Q q) := by
  simp [roundTripRL, leftPath, rightPath]

/-! ## §5  Unit-Counit Triangle Identities -/

/-- The triangle identities, as equations between paths with their traces:
    L(unit(a)) followed by counit(L a) is refl(L a), and the same for R. -/
structure TriangleId (Q : QuillenAdjData A B) where
  leftTriangle : (a : A) →
    Path.trans (leftPath Q (Q.unit a)) (Q.counit (Q.L a)) = Path.refl (Q.L a)
  rightTriangle : (b : B) →
    Path.trans (Q.unit (Q.R b)) (rightPath Q (Q.counit b)) = Path.refl (Q.R b)

/-- From triangle identity, extract left triangle for a specific point. -/
theorem triangleLeft {A B : Type u} (Q : QuillenAdjData A B)
    (tri : TriangleId Q) (a : A) :
    Path.trans (leftPath Q (Q.unit a)) (Q.counit (Q.L a)) = Path.refl (Q.L a) :=
  tri.leftTriangle a

/-- From triangle identity, extract right triangle for a specific point. -/
theorem triangleRight {A B : Type u} (Q : QuillenAdjData A B)
    (tri : TriangleId Q) (b : B) :
    Path.trans (Q.unit (Q.R b)) (rightPath Q (Q.counit b)) = Path.refl (Q.R b) :=
  tri.rightTriangle b

/-! ## §6  Cylinder Objects -/

/-- A cylinder object for a type A: both ends of the cylinder project to the identity.  That the
projection is a weak equivalence isn't asked for, since no model structure on types is given. -/
structure CylinderObj (A : Type u) where
  cyl : Type u
  i₀ : A → cyl
  i₁ : A → cyl
  proj : cyl → A
  /-- The projection is a retraction of the first end. -/
  proj_i₀ : ∀ a, proj (i₀ a) = a
  /-- The projection is a retraction of the second end. -/
  proj_i₁ : ∀ a, proj (i₁ a) = a

/-- Two copies of `A` as a cylinder. -/
def twoCopies (A : Type u) : CylinderObj A where
  cyl := A × Bool
  i₀ := fun a => (a, false)
  i₁ := fun a => (a, true)
  proj := Prod.fst
  proj_i₀ := fun _ => rfl
  proj_i₁ := fun _ => rfl

/-- The two ends over the same point have the same projection. -/
noncomputable def cylEnds_path {A : Type u} (C : CylinderObj A) (a : A) :
    Path (C.proj (C.i₀ a)) (C.proj (C.i₁ a)) :=
  Path.trans (Path.stepChain (C.proj_i₀ a)) (Path.symm (Path.stepChain (C.proj_i₁ a)))

/-- Cylinder inclusion i₀ on paths. -/
noncomputable def cylI₀Path {A : Type u} (C : CylinderObj A)
    {a₁ a₂ : A} (p : Path a₁ a₂) : Path (C.i₀ a₁) (C.i₀ a₂) :=
  Path.congrArg C.i₀ p

/-- Cylinder inclusion i₁ on paths. -/
noncomputable def cylI₁Path {A : Type u} (C : CylinderObj A)
    {a₁ a₂ : A} (p : Path a₁ a₂) : Path (C.i₁ a₁) (C.i₁ a₂) :=
  Path.congrArg C.i₁ p

/-- Cylinder projection on paths. -/
noncomputable def cylProjPath {A : Type u} (C : CylinderObj A)
    {x y : C.cyl} (p : Path x y) : Path (C.proj x) (C.proj y) :=
  Path.congrArg C.proj p

/-- Cylinder i₀ respects refl. -/
theorem cylI₀Path_refl {A : Type u} (C : CylinderObj A) (a : A) :
    cylI₀Path C (Path.refl a) = Path.refl (C.i₀ a) := by simp [cylI₀Path]

/-- Cylinder i₁ respects refl. -/
theorem cylI₁Path_refl {A : Type u} (C : CylinderObj A) (a : A) :
    cylI₁Path C (Path.refl a) = Path.refl (C.i₁ a) := by simp [cylI₁Path]

/-- Cylinder projection respects refl. -/
theorem cylProjPath_refl {A : Type u} (C : CylinderObj A) (x : C.cyl) :
    cylProjPath C (Path.refl x) = Path.refl (C.proj x) := by simp [cylProjPath]

/-- Cylinder i₀ distributes over trans. -/
theorem cylI₀Path_trans {A : Type u} (C : CylinderObj A)
    {a₁ a₂ a₃ : A} (p : Path a₁ a₂) (q : Path a₂ a₃) :
    cylI₀Path C (Path.trans p q) =
    Path.trans (cylI₀Path C p) (cylI₀Path C q) := by simp [cylI₀Path]

/-! ## §7  Path Objects -/

/-- A path object for a type B: the diagonal is constant at both ends. -/
structure PathObj (B : Type u) where
  pathSpace : Type u
  ev₀ : pathSpace → B
  ev₁ : pathSpace → B
  diag : B → pathSpace
  /-- The diagonal starts at its point. -/
  ev₀_diag : ∀ b, ev₀ (diag b) = b
  /-- The diagonal ends at its point. -/
  ev₁_diag : ∀ b, ev₁ (diag b) = b

/-- The type of all computational paths in `B`. -/
def computationalPathObj (B : Type u) : PathObj B where
  pathSpace := Σ (x y : B), Path x y
  ev₀ := fun p => p.1
  ev₁ := fun p => p.2.1
  diag := fun b => ⟨b, b, Path.refl b⟩
  ev₀_diag := fun _ => rfl
  ev₁_diag := fun _ => rfl

/-- Path object ev₀ on paths. -/
noncomputable def pathObjEv₀ {B : Type u} (P : PathObj B)
    {x y : P.pathSpace} (p : Path x y) : Path (P.ev₀ x) (P.ev₀ y) :=
  Path.congrArg P.ev₀ p

/-- Path object ev₁ on paths. -/
noncomputable def pathObjEv₁ {B : Type u} (P : PathObj B)
    {x y : P.pathSpace} (p : Path x y) : Path (P.ev₁ x) (P.ev₁ y) :=
  Path.congrArg P.ev₁ p

/-- Path object diagonal on paths. -/
noncomputable def pathObjDiag {B : Type u} (P : PathObj B)
    {b₁ b₂ : B} (p : Path b₁ b₂) : Path (P.diag b₁) (P.diag b₂) :=
  Path.congrArg P.diag p

/-- Path object ev₀ ∘ diag on refl. -/
theorem pathObjEv₀Diag_refl {B : Type u} (P : PathObj B) (b : B) :
    pathObjEv₀ P (pathObjDiag P (Path.refl b)) = Path.refl (P.ev₀ (P.diag b)) := by
  simp [pathObjEv₀, pathObjDiag]

/-! ## §8  Fibrant/Cofibrant Replacement -/

/-- Fibrant replacement data, for the points of a type: the replacement is joined to the point by
a path. -/
structure FibReplacement (A : Type u) where
  fibRepl : A → A
  replMap : (a : A) → Path a (fibRepl a)

/-- Cofibrant replacement data, for the points of a type. -/
structure CofReplacement (A : Type u) where
  cofRepl : A → A
  replMap : (a : A) → Path (cofRepl a) a

/-- Fibrant replacement on paths. -/
noncomputable def fibReplPath {A : Type u} (F : FibReplacement A)
    {a₁ a₂ : A} (p : Path a₁ a₂) : Path (F.fibRepl a₁) (F.fibRepl a₂) :=
  Path.congrArg F.fibRepl p

/-- Fibrant replacement respects refl. -/
theorem fibReplPath_refl {A : Type u} (F : FibReplacement A) (a : A) :
    fibReplPath F (Path.refl a) = Path.refl (F.fibRepl a) := by
  simp [fibReplPath]

/-- Fibrant replacement distributes over trans. -/
theorem fibReplPath_trans {A : Type u} (F : FibReplacement A)
    {a₁ a₂ a₃ : A} (p : Path a₁ a₂) (q : Path a₂ a₃) :
    fibReplPath F (Path.trans p q) =
    Path.trans (fibReplPath F p) (fibReplPath F q) := by
  simp [fibReplPath]

/-- Cofibrant replacement on paths. -/
noncomputable def cofReplPath {A : Type u} (C : CofReplacement A)
    {a₁ a₂ : A} (p : Path a₁ a₂) : Path (C.cofRepl a₁) (C.cofRepl a₂) :=
  Path.congrArg C.cofRepl p

/-- Cofibrant replacement respects refl. -/
theorem cofReplPath_refl {A : Type u} (C : CofReplacement A) (a : A) :
    cofReplPath C (Path.refl a) = Path.refl (C.cofRepl a) := by
  simp [cofReplPath]

/-! ## §9  Retract Data -/

/-- A retract diagram: i : A → B, r : B → A with r ∘ i = id. -/
structure RetractData (A B : Type u) where
  i : A → B
  r : B → A
  retract : (a : A) → r (i a) = a

/-- Retract section on paths. -/
noncomputable def retractI {A B : Type u} (R : RetractData A B)
    {a₁ a₂ : A} (p : Path a₁ a₂) : Path (R.i a₁) (R.i a₂) :=
  Path.congrArg R.i p

/-- Retract retraction on paths. -/
noncomputable def retractR {A B : Type u} (R : RetractData A B)
    {b₁ b₂ : B} (p : Path b₁ b₂) : Path (R.r b₁) (R.r b₂) :=
  Path.congrArg R.r p

/-- Retract witness path. -/
noncomputable def retractWitness {A B : Type u} (R : RetractData A B) (a : A) :
    Path (R.r (R.i a)) a :=
  Path.stepChain (R.retract a)

/-- Retract i respects refl. -/
theorem retractI_refl {A B : Type u} (R : RetractData A B) (a : A) :
    retractI R (Path.refl a) = Path.refl (R.i a) := by simp [retractI]

/-- Retract r respects refl. -/
theorem retractR_refl {A B : Type u} (R : RetractData A B) (b : B) :
    retractR R (Path.refl b) = Path.refl (R.r b) := by simp [retractR]

/-- Round-trip r ∘ i on paths. -/
noncomputable def retractRI {A B : Type u} (R : RetractData A B)
    {a₁ a₂ : A} (p : Path a₁ a₂) : Path (R.r (R.i a₁)) (R.r (R.i a₂)) :=
  retractR R (retractI R p)

/-- Round-trip r ∘ i on refl. -/
theorem retractRI_refl {A B : Type u} (R : RetractData A B) (a : A) :
    retractRI R (Path.refl a) = Path.refl (R.r (R.i a)) := by
  simp [retractRI, retractR, retractI]

/-! ## §10  Weak Factorization System -/

/-- `i` lifts against `p`: every commuting square of functions has a diagonal. -/
def Lifts {A B C D : Type u} (i : A → B) (p : C → D) : Prop :=
  ∀ (f : A → C) (g : B → D), (∀ a, p (f a) = g (i a)) →
    ∃ h : B → C, (∀ a, h (i a) = f a) ∧ ∀ b, p (h b) = g b

/-- A weak factorization system on types: two classes of functions, each the class of functions
with the lifting property against the other, such that every function factors. -/
structure WeakFactorizationSystem where
  left : {A B : Type u} → (A → B) → Prop
  right : {A B : Type u} → (A → B) → Prop
  left_iff : ∀ {A B : Type u} (i : A → B),
    left i ↔ ∀ {C D : Type u} (p : C → D), right p → Lifts i p
  right_iff : ∀ {C D : Type u} (p : C → D),
    right p ↔ ∀ {A B : Type u} (i : A → B), left i → Lifts i p
  factor : ∀ {A B : Type u} (f : A → B), ∃ (M : Type u) (i : A → M) (p : M → B),
    left i ∧ right p ∧ ∀ a, p (i a) = f a

/-- Injections lift against surjections. -/
theorem injective_lifts_surjective {A B C D : Type u} {i : A → B} {p : C → D}
    (hi : Function.Injective i) (hp : Function.Surjective p) : Lifts i p := by
  classical
  intro f g h
  refine ⟨fun b => if hb : ∃ a, i a = b then f hb.choose else (hp (g b)).choose, ?_, ?_⟩
  · intro a
    have ha : ∃ a', i a' = i a := ⟨a, rfl⟩
    exact (dif_pos ha).trans (_root_.congrArg f (hi ha.choose_spec))
  · intro b
    by_cases hb : ∃ a, i a = b
    · exact (_root_.congrArg p (dif_pos hb)).trans
        ((h _).trans (_root_.congrArg g hb.choose_spec))
    · exact (_root_.congrArg p (dif_neg hb)).trans (hp (g b)).choose_spec

/-- The function from the disjoint union of `A` and `B` to `B` that is `f` on `A`. -/
def sumMap {A B : Type u} (f : A → B) : A ⊕ B → B := Sum.elim f fun b => b

theorem sumMap_surjective {A B : Type u} (f : A → B) : Function.Surjective (sumMap f) :=
  fun b => ⟨Sum.inr b, rfl⟩

/-- Injections and surjections form a weak factorization system on types. -/
def injectiveSurjective : WeakFactorizationSystem.{u} where
  left := Function.Injective
  right := Function.Surjective
  left_iff := fun i => by
    constructor
    · exact fun hi _ _ p hp => injective_lifts_surjective hi hp
    · intro h a a' haa
      obtain ⟨k, hk, -⟩ := h (sumMap i) (sumMap_surjective i) Sum.inl (fun b => b) fun _ => rfl
      exact Sum.inl.inj ((hk a).symm.trans ((_root_.congrArg k haa).trans (hk a')))
  right_iff := fun p => by
    constructor
    · exact fun hp _ _ i hi => injective_lifts_surjective hi hp
    · intro h d
      obtain ⟨k, -, hk⟩ := h (fun e : PEmpty => (e.elim : PUnit)) (fun e => e.elim)
        (fun e => e.elim) (fun _ => d) fun e => e.elim
      exact ⟨k ⟨⟩, hk ⟨⟩⟩
  factor := fun f => ⟨_, Sum.inl, sumMap f, fun _ _ h => Sum.inl.inj h, sumMap_surjective f, fun _ => rfl⟩

/-- The factorization of a map A → B in a weak factorization system: the map is a map of the left
class followed by one of the right class. -/
structure WFS (A B : Type u) where
  /-- The weak factorization system. -/
  system : WeakFactorizationSystem.{u}
  /-- The map that is factored. -/
  map : A → B
  mid : Type u
  leftMap : A → mid
  rightMap : mid → B
  left_mem : system.left leftMap
  right_mem : system.right rightMap
  /-- The composite is the given map. -/
  factor : ∀ a, rightMap (leftMap a) = map a

/-- The factorization of `f` as an injection into the disjoint union and a surjection. -/
def wfsSum {A B : Type u} (f : A → B) : WFS A B where
  system := injectiveSurjective
  map := f
  mid := A ⊕ B
  leftMap := Sum.inl
  rightMap := sumMap f
  left_mem := fun _ _ h => Sum.inl.inj h
  right_mem := sumMap_surjective f
  factor := fun _ => rfl

/-- The factorization at a point, as a path. -/
noncomputable def wfsFactor_path {A B : Type u} (w : WFS A B) (a : A) :
    Path (w.rightMap (w.leftMap a)) (w.map a) :=
  Path.stepChain (w.factor a)

/-- The left map lifts against the right map. -/
theorem wfs_lifts {A B : Type u} (w : WFS A B) : Lifts w.leftMap w.rightMap :=
  (w.system.left_iff w.leftMap).mp w.left_mem w.rightMap w.right_mem

/-- Left map on paths. -/
noncomputable def wfsLeftPath {A B : Type u} (w : WFS A B)
    {a₁ a₂ : A} (p : Path a₁ a₂) : Path (w.leftMap a₁) (w.leftMap a₂) :=
  Path.congrArg w.leftMap p

/-- Right map on paths. -/
noncomputable def wfsRightPath {A B : Type u} (w : WFS A B)
    {x y : w.mid} (p : Path x y) : Path (w.rightMap x) (w.rightMap y) :=
  Path.congrArg w.rightMap p

/-- The composite of the two maps of a factorization, on paths. -/
noncomputable def wfsComposite {A B : Type u} (w : WFS A B)
    {a₁ a₂ : A} (p : Path a₁ a₂) :
    Path (w.rightMap (w.leftMap a₁)) (w.rightMap (w.leftMap a₂)) :=
  wfsRightPath w (wfsLeftPath w p)

/-- WFS composite respects refl. -/
theorem wfsComposite_refl {A B : Type u} (w : WFS A B) (a : A) :
    wfsComposite w (Path.refl a) = Path.refl (w.rightMap (w.leftMap a)) := by
  simp [wfsComposite, wfsRightPath, wfsLeftPath]

/-- WFS composite distributes over trans. -/
theorem wfsComposite_trans {A B : Type u} (w : WFS A B)
    {a₁ a₂ a₃ : A} (p : Path a₁ a₂) (q : Path a₂ a₃) :
    wfsComposite w (Path.trans p q) =
    Path.trans (wfsComposite w p) (wfsComposite w q) := by
  simp [wfsComposite, wfsRightPath, wfsLeftPath]

/-! ## §11  Homotopy Classes -/

/-- Left homotopy between maps, witnessed by a cylinder. -/
structure LeftHomotopy {A B : Type u} (C : CylinderObj A) (f g : A → B) where
  hom : C.cyl → B
  hom_i₀ : (a : A) → hom (C.i₀ a) = f a
  hom_i₁ : (a : A) → hom (C.i₁ a) = g a

/-- Left homotopy witness as path for i₀. -/
noncomputable def leftHom_i₀_path {A B : Type u} {C : CylinderObj A}
    {f g : A → B} (H : LeftHomotopy C f g) (a : A) :
    Path (H.hom (C.i₀ a)) (f a) :=
  Path.stepChain (H.hom_i₀ a)

/-- Left homotopy witness as path for i₁. -/
noncomputable def leftHom_i₁_path {A B : Type u} {C : CylinderObj A}
    {f g : A → B} (H : LeftHomotopy C f g) (a : A) :
    Path (H.hom (C.i₁ a)) (g a) :=
  Path.stepChain (H.hom_i₁ a)

/-- With two copies of `A` as cylinder any two maps are left homotopic, which is why a cylinder in
a model category has to be weakly equivalent to `A`. -/
def twoCopies_homotopy {A B : Type u} (f g : A → B) : LeftHomotopy (twoCopies A) f g where
  hom := fun x => if x.2 then g x.1 else f x.1
  hom_i₀ := fun _ => rfl
  hom_i₁ := fun _ => rfl

/-- Right homotopy between maps, witnessed by a path object. -/
structure RightHomotopy {A B : Type u} (P : PathObj B) (f g : A → B) where
  hom : A → P.pathSpace
  hom_ev₀ : (a : A) → P.ev₀ (hom a) = f a
  hom_ev₁ : (a : A) → P.ev₁ (hom a) = g a

/-- Right homotopy witness as path for ev₀. -/
noncomputable def rightHom_ev₀_path {A B : Type u} {P : PathObj B}
    {f g : A → B} (H : RightHomotopy P f g) (a : A) :
    Path (P.ev₀ (H.hom a)) (f a) :=
  Path.stepChain (H.hom_ev₀ a)

/-- Right homotopy witness as path for ev₁. -/
noncomputable def rightHom_ev₁_path {A B : Type u} {P : PathObj B}
    {f g : A → B} (H : RightHomotopy P f g) (a : A) :
    Path (P.ev₁ (H.hom a)) (g a) :=
  Path.stepChain (H.hom_ev₁ a)

/-- Maps that are right homotopic for the object of computational paths are joined by a path at
every point. -/
noncomputable def rightHomotopy_path {A B : Type u} {f g : A → B}
    (H : RightHomotopy (computationalPathObj B) f g) (a : A) : Path (f a) (g a) :=
  Path.trans (Path.symm (rightHom_ev₀_path H a))
    (Path.trans (H.hom a).2.2 (rightHom_ev₁_path H a))

/-! ## §12  Preservation of weak equivalences -/

/-- A function preserves weak equivalences of the trivial model structures on paths. -/
structure PathEquivPreserving {A B : Type u} (F : A → B) : Prop where
  preserves : ∀ {a₁ a₂ : A} (p : Path a₁ a₂),
    pathWeakEquivalence A p → pathWeakEquivalence B (Path.congrArg F p)

/-- Every function does: its action on paths respects composites and inverses, so it sends an
inverse of `p` to one of `F p`. -/
theorem pathEquivPreserving {A B : Type u} (F : A → B) : PathEquivPreserving F where
  preserves := fun p _ => path_is_weak_equivalence B (Path.congrArg F p)

/-- Composition of path-equiv-preserving functors. -/
theorem pathEquivPresComp {A B C : Type u}
    (F : A → B) (G : B → C)
    (pF : PathEquivPreserving F) (pG : PathEquivPreserving G) :
    PathEquivPreserving (G ∘ F) where
  preserves := fun p hp => by
    have h := pG.preserves (Path.congrArg F p) (pF.preserves p hp)
    rwa [← Path.congrArg_comp] at h

/-! ## §13  Derived Functors -/

/-- The left derived functor of F, by a cofibrant replacement Q in the source: a ↦ F (Q a). -/
structure LeftDerived (A B : Type u) where
  cofRepl : CofReplacement A
  F : A → B

/-- The derived functor on points. -/
def LeftDerived.derived {A B : Type u} (D : LeftDerived A B) (a : A) : B :=
  D.F (D.cofRepl.cofRepl a)

/-- The comparison from the derived functor to the functor. -/
noncomputable def LeftDerived.comparison {A B : Type u} (D : LeftDerived A B) (a : A) :
    Path (D.derived a) (D.F a) :=
  Path.congrArg D.F (D.cofRepl.replMap a)

/-- Apply left derived to paths. -/
noncomputable def leftDerivedPath {A B : Type u} (D : LeftDerived A B)
    {a₁ a₂ : A} (p : Path a₁ a₂) : Path (D.derived a₁) (D.derived a₂) :=
  Path.congrArg D.F (cofReplPath D.cofRepl p)

/-- Left derived on refl. -/
theorem leftDerivedPath_refl {A B : Type u} (D : LeftDerived A B) (a : A) :
    leftDerivedPath D (Path.refl a) = Path.refl (D.derived a) := by
  simp [leftDerivedPath, cofReplPath, LeftDerived.derived]

/-- The right derived functor of G, by a fibrant replacement R in the source: a ↦ G (R a). -/
structure RightDerived (A B : Type u) where
  fibRepl : FibReplacement A
  G : A → B

/-- The derived functor on points. -/
def RightDerived.derived {A B : Type u} (D : RightDerived A B) (a : A) : B :=
  D.G (D.fibRepl.fibRepl a)

/-- The comparison from the functor to the derived functor. -/
noncomputable def RightDerived.comparison {A B : Type u} (D : RightDerived A B) (a : A) :
    Path (D.G a) (D.derived a) :=
  Path.congrArg D.G (D.fibRepl.replMap a)

/-- Apply right derived to paths. -/
noncomputable def rightDerivedPath {A B : Type u} (D : RightDerived A B)
    {a₁ a₂ : A} (p : Path a₁ a₂) : Path (D.derived a₁) (D.derived a₂) :=
  Path.congrArg D.G (fibReplPath D.fibRepl p)

/-- Right derived on refl. -/
theorem rightDerivedPath_refl {A B : Type u} (D : RightDerived A B) (a : A) :
    rightDerivedPath D (Path.refl a) = Path.refl (D.derived a) := by
  simp [rightDerivedPath, fibReplPath, RightDerived.derived]

/-! ## §14  Localization at Weak Equivalences -/

/-- Localization data: a class of maps to invert. -/
structure LocalizationData (A : Type u) where
  isWeak : {a b : A} → Path a b → Prop

/-- A weak equivalence has an inverse (up to paths). -/
structure WeakEquiv {A : Type u} (f : A → A) where
  inv : A → A
  leftInv : (a : A) → inv (f a) = a
  rightInv : (a : A) → f (inv a) = a

/-- Left inverse witness as path. -/
noncomputable def weakEquiv_leftInv_path {A : Type u}
    {f : A → A} (w : WeakEquiv f) (a : A) :
    Path (w.inv (f a)) a :=
  Path.stepChain (w.leftInv a)

/-- Right inverse witness as path. -/
noncomputable def weakEquiv_rightInv_path {A : Type u}
    {f : A → A} (w : WeakEquiv f) (a : A) :
    Path (f (w.inv a)) a :=
  Path.stepChain (w.rightInv a)

/-- Weak equivalences compose: if f and g are weak, so is g ∘ f. -/
noncomputable def weakEquivComp {A : Type u}
    {f g : A → A} (wf : WeakEquiv f) (wg : WeakEquiv g) :
    WeakEquiv (g ∘ f) where
  inv := wf.inv ∘ wg.inv
  leftInv := fun a => by
    show wf.inv (wg.inv (g (f a))) = a
    rw [wg.leftInv (f a), wf.leftInv a]
  rightInv := fun a => by
    show g (f (wf.inv (wg.inv a))) = a
    rw [wf.rightInv (wg.inv a), wg.rightInv a]

/-- Weak equivalence identity. -/
noncomputable def weakEquivId (A : Type u) : WeakEquiv (id : A → A) where
  inv := id
  leftInv := fun _ => rfl
  rightInv := fun _ => rfl

/-- The naturality square of the comparison, up to `RwEq`: the derived functor on `p` followed by
the comparison, and the comparison followed by the functor on `p`.  Any two parallel paths are
related by `RwEq` (`parallel_rweq`), so this says nothing about the replacement or the functor
beyond the ends of the four paths. -/
theorem leftDerived_cofRepl {A B : Type u} (D : LeftDerived A B) {a₁ a₂ : A} (p : Path a₁ a₂) :
    Nonempty (RwEq (Path.trans (leftDerivedPath D p) (D.comparison a₂))
      (Path.trans (D.comparison a₁) (Path.congrArg D.F p))) :=
  parallel_rweq _ _

end

end ComputationalPaths.Path.Homotopy.ModelCategoryExamplesDeep

namespace ComputationalPaths.Path.Homotopy.ModelCategoryExamples

open ComputationalPaths.Path

universe u

abbrev ChainComplex (C : Nat → Type u) :=
  ComputationalPaths.Path.Homotopy.ModelCategoryExamplesDeep.ChainComplex C

abbrev ChainMap {C D : Nat → Type u}
    (cC : ChainComplex C) (cD : ChainComplex D) :=
  ComputationalPaths.Path.Homotopy.ModelCategoryExamplesDeep.ChainMap cC cD

abbrev QuillenAdjData (A B : Type u) :=
  ComputationalPaths.Path.Homotopy.ModelCategoryExamplesDeep.QuillenAdjData A B

abbrev CylinderObj (A : Type u) :=
  ComputationalPaths.Path.Homotopy.ModelCategoryExamplesDeep.CylinderObj A

abbrev WFS (A B : Type u) :=
  ComputationalPaths.Path.Homotopy.ModelCategoryExamplesDeep.WFS A B

abbrev WeakEquiv {A : Type u} (f : A → A) :=
  ComputationalPaths.Path.Homotopy.ModelCategoryExamplesDeep.WeakEquiv f

abbrev LeftDerived (A B : Type u) :=
  ComputationalPaths.Path.Homotopy.ModelCategoryExamplesDeep.LeftDerived A B

/-! ## Representative model-category example paths -/

@[inline] noncomputable def dMap {C : Nat → Type u} (cx : ChainComplex C)
    {n : Nat} {x y : C (n + 1)} (p : Path x y) :=
  ComputationalPaths.Path.Homotopy.ModelCategoryExamplesDeep.dMap cx p

theorem dMap_refl {C : Nat → Type u} (cx : ChainComplex C)
    {n : Nat} (x : C (n + 1)) :
    dMap cx (Path.refl x) = Path.refl (cx.d x) :=
  ComputationalPaths.Path.Homotopy.ModelCategoryExamplesDeep.dMap_refl cx x

noncomputable def dMap_refl_path {C : Nat → Type u} (cx : ChainComplex C)
    {n : Nat} (x : C (n + 1)) :
    Path (dMap cx (Path.refl x)) (Path.refl (cx.d x)) :=
  Path.stepChain (dMap_refl cx x)

theorem dMap_trans {C : Nat → Type u} (cx : ChainComplex C)
    {n : Nat} {x y z : C (n + 1)} (p : Path x y) (q : Path y z) :
    dMap cx (Path.trans p q) = Path.trans (dMap cx p) (dMap cx q) :=
  ComputationalPaths.Path.Homotopy.ModelCategoryExamplesDeep.dMap_trans cx p q

noncomputable def dMap_trans_path {C : Nat → Type u} (cx : ChainComplex C)
    {n : Nat} {x y z : C (n + 1)} (p : Path x y) (q : Path y z) :
    Path (dMap cx (Path.trans p q)) (Path.trans (dMap cx p) (dMap cx q)) :=
  Path.stepChain (dMap_trans cx p q)

@[inline] noncomputable def chainMapPath {C D : Nat → Type u}
    {cC : ChainComplex C} {cD : ChainComplex D}
    (φ : ChainMap cC cD) {n : Nat} {x y : C n} (p : Path x y) :=
  ComputationalPaths.Path.Homotopy.ModelCategoryExamplesDeep.chainMapPath φ p

theorem chainMapPath_symm {C D : Nat → Type u}
    {cC : ChainComplex C} {cD : ChainComplex D}
    (φ : ChainMap cC cD) {n : Nat} {x y : C n} (p : Path x y) :
    chainMapPath φ (Path.symm p) = Path.symm (chainMapPath φ p) :=
  ComputationalPaths.Path.Homotopy.ModelCategoryExamplesDeep.chainMapPath_symm φ p

noncomputable def chainMapPath_symm_path {C D : Nat → Type u}
    {cC : ChainComplex C} {cD : ChainComplex D}
    (φ : ChainMap cC cD) {n : Nat} {x y : C n} (p : Path x y) :
    Path (chainMapPath φ (Path.symm p)) (Path.symm (chainMapPath φ p)) :=
  Path.stepChain (chainMapPath_symm φ p)

@[inline] noncomputable def roundTripRL {A B : Type u} (Q : QuillenAdjData A B)
    {a₁ a₂ : A} (p : Path a₁ a₂) :=
  ComputationalPaths.Path.Homotopy.ModelCategoryExamplesDeep.roundTripRL Q p

theorem roundTripRL_refl {A B : Type u} (Q : QuillenAdjData A B) (a : A) :
    roundTripRL Q (Path.refl a) = Path.refl (Q.R (Q.L a)) :=
  ComputationalPaths.Path.Homotopy.ModelCategoryExamplesDeep.roundTripRL_refl Q a

noncomputable def roundTripRL_refl_path {A B : Type u} (Q : QuillenAdjData A B) (a : A) :
    Path (roundTripRL Q (Path.refl a)) (Path.refl (Q.R (Q.L a))) :=
  Path.stepChain (roundTripRL_refl Q a)

theorem roundTripRL_trans {A B : Type u} (Q : QuillenAdjData A B)
    {a₁ a₂ a₃ : A} (p : Path a₁ a₂) (q : Path a₂ a₃) :
    roundTripRL Q (Path.trans p q) =
      Path.trans (roundTripRL Q p) (roundTripRL Q q) :=
  ComputationalPaths.Path.Homotopy.ModelCategoryExamplesDeep.roundTripRL_trans Q p q

noncomputable def roundTripRL_trans_path {A B : Type u} (Q : QuillenAdjData A B)
    {a₁ a₂ a₃ : A} (p : Path a₁ a₂) (q : Path a₂ a₃) :
    Path (roundTripRL Q (Path.trans p q))
      (Path.trans (roundTripRL Q p) (roundTripRL Q q)) :=
  Path.stepChain (roundTripRL_trans Q p q)

@[inline] noncomputable def cylI₀Path {A : Type u} (C : CylinderObj A)
    {a₁ a₂ : A} (p : Path a₁ a₂) :=
  ComputationalPaths.Path.Homotopy.ModelCategoryExamplesDeep.cylI₀Path C p

theorem cylI₀Path_trans {A : Type u} (C : CylinderObj A)
    {a₁ a₂ a₃ : A} (p : Path a₁ a₂) (q : Path a₂ a₃) :
    cylI₀Path C (Path.trans p q) =
      Path.trans (cylI₀Path C p) (cylI₀Path C q) :=
  ComputationalPaths.Path.Homotopy.ModelCategoryExamplesDeep.cylI₀Path_trans C p q

noncomputable def cylI₀Path_trans_path {A : Type u} (C : CylinderObj A)
    {a₁ a₂ a₃ : A} (p : Path a₁ a₂) (q : Path a₂ a₃) :
    Path (cylI₀Path C (Path.trans p q))
      (Path.trans (cylI₀Path C p) (cylI₀Path C q)) :=
  Path.stepChain (cylI₀Path_trans C p q)

@[inline] noncomputable def retractWitness {A B : Type u}
    (R : ComputationalPaths.Path.Homotopy.ModelCategoryExamplesDeep.RetractData A B)
    (a : A) :=
  ComputationalPaths.Path.Homotopy.ModelCategoryExamplesDeep.retractWitness R a

@[inline] noncomputable def wfsComposite {A B : Type u} (w : WFS A B)
    {a₁ a₂ : A} (p : Path a₁ a₂) :=
  ComputationalPaths.Path.Homotopy.ModelCategoryExamplesDeep.wfsComposite w p

theorem wfsComposite_refl {A B : Type u} (w : WFS A B) (a : A) :
    wfsComposite w (Path.refl a) = Path.refl (w.rightMap (w.leftMap a)) :=
  ComputationalPaths.Path.Homotopy.ModelCategoryExamplesDeep.wfsComposite_refl w a

noncomputable def wfsComposite_refl_path {A B : Type u} (w : WFS A B) (a : A) :
    Path (wfsComposite w (Path.refl a)) (Path.refl (w.rightMap (w.leftMap a))) :=
  Path.stepChain (wfsComposite_refl w a)

theorem wfsComposite_trans {A B : Type u} (w : WFS A B)
    {a₁ a₂ a₃ : A} (p : Path a₁ a₂) (q : Path a₂ a₃) :
    wfsComposite w (Path.trans p q) =
      Path.trans (wfsComposite w p) (wfsComposite w q) :=
  ComputationalPaths.Path.Homotopy.ModelCategoryExamplesDeep.wfsComposite_trans w p q

noncomputable def wfsComposite_trans_path {A B : Type u} (w : WFS A B)
    {a₁ a₂ a₃ : A} (p : Path a₁ a₂) (q : Path a₂ a₃) :
    Path (wfsComposite w (Path.trans p q))
      (Path.trans (wfsComposite w p) (wfsComposite w q)) :=
  Path.stepChain (wfsComposite_trans w p q)

@[inline] noncomputable def weakEquiv_leftInv_path {A : Type u}
    {f : A → A} (w : WeakEquiv f) (a : A) :=
  ComputationalPaths.Path.Homotopy.ModelCategoryExamplesDeep.weakEquiv_leftInv_path w a

@[inline] noncomputable def weakEquiv_rightInv_path {A : Type u}
    {f : A → A} (w : WeakEquiv f) (a : A) :=
  ComputationalPaths.Path.Homotopy.ModelCategoryExamplesDeep.weakEquiv_rightInv_path w a

@[inline] noncomputable def leftDerivedPath {A B : Type u}
    (D : LeftDerived A B) {a₁ a₂ : A} (p : Path a₁ a₂) :=
  ComputationalPaths.Path.Homotopy.ModelCategoryExamplesDeep.leftDerivedPath D p

theorem leftDerivedPath_refl {A B : Type u} (D : LeftDerived A B) (a : A) :
    leftDerivedPath D (Path.refl a) = Path.refl (D.derived a) :=
  ComputationalPaths.Path.Homotopy.ModelCategoryExamplesDeep.leftDerivedPath_refl D a

noncomputable def leftDerivedPath_refl_path {A B : Type u} (D : LeftDerived A B) (a : A) :
    Path (leftDerivedPath D (Path.refl a)) (Path.refl (D.derived a)) :=
  Path.stepChain (leftDerivedPath_refl D a)

end ComputationalPaths.Path.Homotopy.ModelCategoryExamples
