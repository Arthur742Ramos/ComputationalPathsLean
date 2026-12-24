/-
  ComputationalPaths/Path/Category/InfinityCategDeep.lean

  Infinity Categories and Higher Coherence via Computational Paths

  Quasi-categories (infinity categories), with computational paths as witnesses that
  two cells agree.

  Simplicial sets satisfy the simplicial identities, an inner horn is a family of faces that
  agree on their common faces, and functors commute with faces and degeneracies.  Zero
  objects, fibre and cofibre sequences and localizations are stated by universal properties,
  with the definitions of `ComputationalPaths.InfinityCategoryPaths`.  Zero is a zero object
  of the idempotent completion of any semigroup with zero (`zeroObjectIdempotents`), and the
  nerve of a partial order with two different elements has no zero object
  (`nerve_zeroObject_unique`).

  Author: armada-350 (InfinityCategDeep)
  Date: 2026-02-16
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.InfinityCategoryNerves

/-!
# Quasi-categories with paths

* `SSet`, `InnerHorn`, `QuasiCategory`, `QFunctor`, with conversions to the definitions of
  `InfinityCategoryPaths`.
* `ZeroObject`, `FiberSeq`, `CofiberSeq` and `Localization`, stated by universal properties.
  `zeroObjectIdempotents` and `pointFiberSeq` give examples, `nerve_zeroObject_unique` and
  `nerve_isInvertible_eq` show limits on what exists.
-/

namespace ComputationalPaths.Path.Category.InfinityCategDeep

open ComputationalPaths.Path

universe u

-- ============================================================
-- §1. Simplicial Sets
-- ============================================================

/-- A simplicial set: cells, faces and degeneracies with the simplicial identities. -/
structure SSet where
  obj : Nat → Type u
  face : {n : Nat} → (i : Fin (n + 2)) → obj (n + 1) → obj n
  degen : {n : Nat} → (i : Fin (n + 1)) → obj n → obj (n + 1)
  face_face : {n : Nat} → (i j : Fin (n + 2)) → i ≤ j → (σ : obj (n + 2)) →
    face i (face j.succ σ) = face j (face i.castSucc σ)
  face_degen_self : {n : Nat} → (i : Fin (n + 1)) → (σ : obj n) →
    face i.castSucc (degen i σ) = σ
  face_degen_succ : {n : Nat} → (i : Fin (n + 1)) → (σ : obj n) →
    face i.succ (degen i σ) = σ
  face_degen_lt : {n : Nat} → (i : Fin (n + 2)) → (j : Fin (n + 1)) → i ≤ j.castSucc →
    (σ : obj (n + 1)) → face i.castSucc (degen j.succ σ) = degen j (face i σ)
  face_degen_gt : {n : Nat} → (i : Fin (n + 2)) → (j : Fin (n + 1)) → j.castSucc < i →
    (σ : obj (n + 1)) → face i.succ (degen j.castSucc σ) = degen j (face i σ)
  degen_degen : {n : Nat} → (i j : Fin (n + 1)) → i ≤ j → (σ : obj n) →
    degen i.castSucc (degen j σ) = degen j.succ (degen i σ)

/-- The same simplicial set, in the form used by `InfinityCategoryPaths`. -/
def SSet.simplicial (X : SSet.{u}) : InfinityCategoryPaths.SSet.{u} where
  cells := X.obj
  face := X.face
  face_face := X.face_face
  degen := X.degen
  face_degen_self := X.face_degen_self
  face_degen_succ := X.face_degen_succ
  face_degen_lt := X.face_degen_lt
  face_degen_gt := X.face_degen_gt
  degen_degen := X.degen_degen

/-- The converse of `SSet.simplicial`. -/
def SSet.ofSimplicial (X : InfinityCategoryPaths.SSet.{u}) : SSet.{u} where
  obj := X.cells
  face := X.face
  face_face := X.face_face
  degen := X.degen
  face_degen_self := X.face_degen_self
  face_degen_succ := X.face_degen_succ
  face_degen_lt := X.face_degen_lt
  face_degen_gt := X.face_degen_gt
  degen_degen := X.degen_degen

/-- The faces number `i` and `j + 1` of a horn, for `i ≤ j`, agree on their common face: paths
join `overlapFace` to face `i` of the one and to face `j` of the other. -/
structure HornCompatibilityCert
    (X : SSet.{u}) (n : Nat) (k : Fin (n + 3))
    (faces : (i : Fin (n + 3)) → i ≠ k → X.obj (n + 1))
    (i j : Fin (n + 2)) (hi : i.castSucc ≠ k) (hj : j.succ ≠ k) where
  overlapFace : X.obj n
  leftTrace : Path overlapFace (X.face i (faces j.succ hj))
  rightTrace : Path overlapFace (X.face j (faces i.castSucc hi))

/-- Extract the Path between the two copies of the common face from compatibility data. -/
noncomputable def HornCompatibilityCert.boundaryPath
    {X : SSet.{u}} {n : Nat} {k : Fin (n + 3)}
    {faces : (i : Fin (n + 3)) → i ≠ k → X.obj (n + 1)}
    {i j : Fin (n + 2)} {hi : i.castSucc ≠ k} {hj : j.succ ≠ k}
    (cert : HornCompatibilityCert X n k faces i j hi hj)
    : Path (X.face i (faces j.succ hj)) (X.face j (faces i.castSucc hi)) :=
  Path.trans (Path.symm cert.leftTrace) cert.rightTrace

-- ============================================================
-- §2. Horns and Quasi-Categories
-- ============================================================

/-- Compatibility data for all pairs of faces.  The faces of a horn in dimension 1 are single
points, with nothing to compare. -/
def HornCompatible (X : SSet.{u}) : (n : Nat) → (k : Fin (n + 2)) →
    ((i : Fin (n + 2)) → i ≠ k → X.obj n) → Type u
  | 0, _, _ => PUnit
  | n + 1, k, faces => ∀ (i j : Fin (n + 2)), i ≤ j → ∀ (hi : i.castSucc ≠ k) (hj : j.succ ≠ k),
      HornCompatibilityCert X n k faces i j hi hj

/-- A horn: all faces of a simplex but the one number `k`, which agree on their common
faces.  It is an inner horn if `0 < k < n + 1`. -/
structure InnerHorn (X : SSet.{u}) (n : Nat) (k : Fin (n + 2)) where
  faces : (i : Fin (n + 2)) → i ≠ k → X.obj n
  compat : HornCompatible X n k faces

/-- Path between the two copies of a common face of two horn faces. -/
noncomputable def InnerHorn.compatPath
    {X : SSet.{u}} {n : Nat} {k : Fin (n + 3)}
    (horn : InnerHorn X (n + 1) k)
    (i j : Fin (n + 2)) (hi : i.castSucc ≠ k) (hj : j.succ ≠ k)
    (hij : i ≤ j)
    : Path (X.face i (horn.faces j.succ hj)) (X.face j (horn.faces i.castSucc hi)) :=
  HornCompatibilityCert.boundaryPath (horn.compat i j hij hi hj)

theorem InnerHorn.isHorn {X : SSet.{u}} : {n : Nat} → {k : Fin (n + 2)} →
    (horn : InnerHorn X n k) →
      InfinityCategoryPaths.IsHorn X.simplicial.toFaceSet n k horn.faces
  | 0, _, _ => trivial
  | _ + 1, _, horn => fun i j hij hi hj => (horn.compatPath i j hi hj hij).proof

/-- A compatible family of faces, as a horn. -/
noncomputable def InnerHorn.ofIsHorn {X : SSet.{u}} : {n : Nat} → {k : Fin (n + 2)} →
    (x : (j : Fin (n + 2)) → j ≠ k → X.obj n) →
      InfinityCategoryPaths.IsHorn X.simplicial.toFaceSet n k x → InnerHorn X n k
  | 0, _, x, _ => ⟨x, PUnit.unit⟩
  | _ + 1, _, x, hx => ⟨x, fun i j hij hi hj =>
      ⟨X.face i (x j.succ hj), Path.refl _, Path.ofEq (hx i j hij hi hj)⟩⟩

theorem InnerHorn.ofIsHorn_faces {X : SSet.{u}} : {n : Nat} → {k : Fin (n + 2)} →
    (x : (j : Fin (n + 2)) → j ≠ k → X.obj n) →
    (hx : InfinityCategoryPaths.IsHorn X.simplicial.toFaceSet n k x) →
      (InnerHorn.ofIsHorn x hx).faces = x
  | 0, _, _, _ => rfl
  | _ + 1, _, _, _ => rfl

/-- Witness that an inner horn has a filler -/
structure HornFiller (X : SSet.{u}) (n : Nat) (k : Fin (n + 2))
    (horn : InnerHorn X n k) where
  filler : X.obj (n + 1)
  fills : ∀ (i : Fin (n + 2)) (hi : i ≠ k),
    X.face i filler = horn.faces i hi

/-- A simplicial set is an inner Kan complex (quasi-category) -/
structure QuasiCategory extends SSet.{u} where
  innerKan : ∀ (n : Nat) (k : Fin (n + 2)),
    0 < k.val → k.val < n + 1 →
    ∀ (horn : InnerHorn toSSet n k), HornFiller toSSet n k horn

/-- The same quasi-category, in the form used by `InfinityCategoryPaths`. -/
def QuasiCategory.toQCat (Q : QuasiCategory.{u}) : InfinityCategoryPaths.QCat.{u} where
  under := Q.toSSet.simplicial
  innerFill := fun n k hk x hx => by
    have hf := InnerHorn.ofIsHorn_faces (X := Q.toSSet) x hx
    obtain ⟨σ, hσ⟩ := Q.innerKan n k hk.1 hk.2 (InnerHorn.ofIsHorn (X := Q.toSSet) x hx)
    exact ⟨σ, fun j hj => (hσ j hj).trans (congrFun (congrFun hf j) hj)⟩

/-- A quasi-category from `InfinityCategoryPaths`, with chosen fillers. -/
noncomputable def QuasiCategory.ofQCat (C : InfinityCategoryPaths.QCat.{u}) :
    QuasiCategory.{u} where
  toSSet := SSet.ofSimplicial C.under
  innerKan := fun n k h0 h1 horn =>
    have h := C.innerFill n k ⟨h0, h1⟩ horn.faces horn.isHorn
    ⟨h.choose, h.choose_spec⟩

/-- An edge with an inverse: an edge back, and two triangles that show both composites to be
identities. -/
def QuasiCategory.IsInvertible (Q : QuasiCategory.{u}) (f : Q.obj 1) : Prop :=
  ∃ e : Q.toQCat.Equiv, e.forward = f

-- ============================================================
-- §3. Functors Between Quasi-Categories
-- ============================================================

/-- A simplicial map (functor between quasi-categories) -/
structure QFunctor (C D : QuasiCategory.{u}) where
  mapSimp : (n : Nat) → C.obj n → D.obj n
  map_face : {n : Nat} → (i : Fin (n + 2)) → (σ : C.obj (n + 1)) →
    mapSimp n (C.face i σ) = D.face i (mapSimp (n + 1) σ)
  map_degen : {n : Nat} → (i : Fin (n + 1)) → (σ : C.obj n) →
    mapSimp (n + 1) (C.degen i σ) = D.degen i (mapSimp n σ)

/-- The identity functor. -/
def QFunctor.id (C : QuasiCategory.{u}) : QFunctor C C :=
  ⟨fun _ σ => σ, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Composition: first `F`, then `G`. -/
def QFunctor.comp {C D E : QuasiCategory.{u}} (G : QFunctor D E) (F : QFunctor C D) :
    QFunctor C E where
  mapSimp := fun n σ => G.mapSimp n (F.mapSimp n σ)
  map_face := fun i σ => by rw [F.map_face, G.map_face]
  map_degen := fun i σ => by rw [F.map_degen, G.map_degen]

-- ============================================================
-- §4. Zero Objects, Fibre and Cofibre Sequences
-- ============================================================

/-- A zero object: a vertex that is terminal and initial (Lurie, *Higher Algebra*, Definition
1.1.1.1).  A vertex `z` is terminal if every boundary of a simplex with last vertex `z` has a
filler.  In dimension 1 this gives an edge from every vertex to `z`, in dimension 2 a homotopy
between any two such edges. -/
structure ZeroObject (Q : QuasiCategory.{u}) where
  zero : Q.obj 0
  isTerminal : Q.toSSet.simplicial.IsTerminal zero
  isInitial : Q.toSSet.simplicial.IsInitial zero

namespace ZeroObject

variable {Q : QuasiCategory.{u}} (Z : ZeroObject Q)

theorem exists_fromAny (x : Q.obj 0) : ∃ f : Q.obj 1, Q.face 1 f = x ∧ Q.face 0 f = Z.zero := by
  obtain ⟨σ, hσ⟩ := Z.isTerminal 0 (fun j : Fin 2 => if j = 0 then Z.zero else x) trivial rfl
  exact ⟨σ, hσ 1, hσ 0⟩

theorem exists_toAny (x : Q.obj 0) : ∃ f : Q.obj 1, Q.face 1 f = Z.zero ∧ Q.face 0 f = x := by
  obtain ⟨σ, hσ⟩ := (InfinityCategoryPaths.FaceSet.isInitial_iff _ _).mp Z.isInitial 0
    (fun j : Fin 2 => if j = 0 then x else Z.zero) trivial rfl
  exact ⟨σ, hσ 1, hσ 0⟩

/-- Two edges `f`, `g` from `x` to the zero object are homotopic: there is a triangle with sides
`f`, the identity of the zero object, and `g`. -/
theorem homotopic_to_zero {f g : Q.obj 1} (h : Q.face 1 f = Q.face 1 g)
    (hf : Q.face 0 f = Z.zero) (hg : Q.face 0 g = Z.zero) :
    ∃ σ : Q.obj 2, Q.face 2 σ = f ∧ Q.face 0 σ = Q.degen 0 Z.zero ∧ Q.face 1 σ = g := by
  have h0 : Q.face 0 (Q.degen 0 Z.zero) = Z.zero := Q.face_degen_self 0 _
  have h1 : Q.face 1 (Q.degen 0 Z.zero) = Z.zero := Q.face_degen_succ 0 _
  obtain ⟨σ, hσ⟩ := Z.isTerminal 1
    (fun j : Fin 3 => if j = 0 then Q.degen 0 Z.zero else if j = 1 then g else f) (by
      intro i j hij
      match i, j, hij with
      | 0, 0, _ => exact hg.trans h0.symm
      | 0, 1, _ => exact hf.trans h1.symm
      | 1, 1, _ => exact h) h0
  exact ⟨σ, hσ 2, hσ 0, hσ 1⟩

/-- Two edges `f`, `g` from the zero object to `x` are homotopic. -/
theorem homotopic_from_zero {f g : Q.obj 1} (h : Q.face 0 f = Q.face 0 g)
    (hf : Q.face 1 f = Z.zero) (hg : Q.face 1 g = Z.zero) :
    ∃ σ : Q.obj 2, Q.face 2 σ = Q.degen 0 Z.zero ∧ Q.face 0 σ = f ∧ Q.face 1 σ = g := by
  have h0 : Q.face 0 (Q.degen 0 Z.zero) = Z.zero := Q.face_degen_self 0 _
  have h1 : Q.face 1 (Q.degen 0 Z.zero) = Z.zero := Q.face_degen_succ 0 _
  obtain ⟨σ, hσ⟩ := (InfinityCategoryPaths.FaceSet.isInitial_iff _ _).mp Z.isInitial 1
    (fun j : Fin 3 => if j = 0 then f else if j = 1 then g else Q.degen 0 Z.zero) (by
      intro i j hij
      match i, j, hij with
      | 0, 0, _ => exact h.symm
      | 0, 1, _ => exact h0.trans hf.symm
      | 1, 1, _ => exact h1.trans hg.symm) h1
  exact ⟨σ, hσ 2, hσ 0, hσ 1⟩

end ZeroObject

/-- In the idempotent completion of a semigroup with zero, `0` is a zero object.  An object
`e ≠ 0` is not one, by `InfinityCategoryPaths.idempotents_isTerminal_iff`. -/
noncomputable def zeroObjectIdempotents (A : Type u) [SemigroupWithZero A] :
    ZeroObject (QuasiCategory.ofQCat (InfinityCategoryPaths.idempotentsQCat A)) where
  zero := ⟨fun _ _ _ => 0, fun _ _ _ _ _ => mul_zero 0⟩
  isTerminal := (InfinityCategoryPaths.idempotents_isTerminal_iff _).mpr rfl
  isInitial := InfinityCategoryPaths.idempotents_isInitial _ rfl

/-- If the nerve of a partial order has a zero object, the order has only one element. -/
theorem nerve_zeroObject_unique {P : Type u} [PartialOrder P]
    (Z : ZeroObject (QuasiCategory.ofQCat (InfinityCategoryPaths.nerveQCat P))) (a b : P) :
    a = b := by
  have h1 := (InfinityCategoryPaths.nerve_isTerminal_iff _).mp Z.isTerminal
  have h2 := (InfinityCategoryPaths.nerve_isInitial_iff _).mp Z.isInitial
  exact le_antisymm ((h1 a).trans (h2 b)) ((h1 b).trans (h2 a))

/-- A fibre sequence `fib → total → base`: a pullback square with corners `fib`, `total`, a zero
object and `base` (Lurie, *Higher Algebra*, Definition 1.1.1.4). -/
structure FiberSeq (Q : QuasiCategory.{u}) where
  zeroObject : ZeroObject Q
  square : Q.toSSet.simplicial.toFaceSet.Square
  corner : Q.face 0 square.left = zeroObject.zero
  isPullback : square.IsPullback

namespace FiberSeq

variable {Q : QuasiCategory.{u}} (fs : FiberSeq Q)

/-- The map from the fibre to the total object. -/
def inclusion : Q.obj 1 := fs.square.top

/-- The map from the total object to the base. -/
def projection : Q.obj 1 := fs.square.right

/-- The total object. -/
def total : Q.obj 0 := Q.face 0 fs.inclusion

/-- The composite of inclusion and projection: the long side of the upper triangle. -/
def compPI : Q.obj 1 := Q.face 1 fs.square.upper

/-- The projection starts where the inclusion ends. -/
noncomputable def projection_source : Path (Q.face 1 fs.projection) fs.total :=
  Path.symm (Path.ofEq (Q.face_face 0 1 (Fin.zero_le _) fs.square.upper))

/-- The composite factors through the zero object. -/
theorem compPI_factorsThrough :
    Q.toSSet.simplicial.FactorsThrough fs.zeroObject.zero fs.compPI :=
  ⟨fs.square.lower, fs.square.diagonal.symm, fs.corner⟩

end FiberSeq

/-- The composite of a fibre sequence in an idempotent completion is `0`.  So
`e → e → e`, with both maps the identity of an idempotent `e ≠ 0`, is not a fibre sequence. -/
theorem idempotents_fiberSeq_comp {A : Type u} [SemigroupWithZero A]
    (fs : FiberSeq (QuasiCategory.ofQCat (InfinityCategoryPaths.idempotentsQCat A))) :
    fs.inclusion.1 0 1 (Fin.zero_le _) * fs.projection.1 0 1 (Fin.zero_le _) = 0 := by
  have hz := (InfinityCategoryPaths.idempotents_isTerminal_iff _).mp fs.zeroObject.isTerminal
  rw [← fs.corner] at hz
  have hz : fs.square.lower.1 1 1 le_rfl = 0 := hz
  have h1 := fs.square.upper.2 0 1 2 (Fin.zero_le _) (by decide)
  have h2 := fs.square.lower.2 0 1 2 (Fin.zero_le _) (by decide)
  have h3 := fs.square.lower.2 0 1 1 (Fin.zero_le _) le_rfl
  have h4 : fs.square.upper.1 0 2 (Fin.zero_le _) = fs.square.lower.1 0 2 (Fin.zero_le _) :=
    congrFun (congrFun (congrFun (_root_.congrArg Subtype.val fs.square.diagonal) 0) 1)
      (Fin.zero_le _)
  refine h1.trans (h4.trans (h2.symm.trans ?_))
  rw [← h3, hz, mul_zero, zero_mul]

/-- A cofibre sequence `total → cofib → susp`: a pushout square with corners `total`, `cofib`, a
zero object and `susp`, so `susp` is the cofibre of the first map.  In a stable ∞-category, if
`total → cofib` continues a fibre sequence `fib → total → cofib`, then `susp` is the suspension
of `fib`; without stability this can fail. -/
structure CofiberSeq (Q : QuasiCategory.{u}) where
  zeroObject : ZeroObject Q
  square : Q.toSSet.simplicial.toFaceSet.Square
  corner : Q.face 0 square.left = zeroObject.zero
  isPushout : square.IsPushout

/-- The quasi-category with one cell in each dimension. -/
noncomputable def pointQuasiCategory : QuasiCategory.{u} :=
  QuasiCategory.ofQCat (InfinityCategoryPaths.KanCx.discrete PUnit.{u + 1}).toQCat

theorem point_isTerminal (S : InfinityCategoryPaths.FaceSet.{u})
    (h : S.cells = fun _ => PUnit.{u + 1}) (v : S.cells 0) : S.IsTerminal v := by
  have : ∀ n, Subsingleton (S.cells n) := fun n => by rw [h]; infer_instance
  have : ∀ n, Nonempty (S.cells n) := fun n => by rw [h]; infer_instance
  exact InfinityCategoryPaths.isTerminal_of_subsingleton S v

/-- Its only vertex is a zero object. -/
noncomputable def pointZeroObject : ZeroObject pointQuasiCategory.{u} where
  zero := PUnit.unit
  isTerminal := point_isTerminal _ rfl _
  isInitial := point_isTerminal _ rfl _

/-- The fibre sequence `0 → 0 → 0`. -/
noncomputable def pointFiberSeq : FiberSeq pointQuasiCategory.{u} where
  zeroObject := pointZeroObject
  square := ⟨PUnit.unit, PUnit.unit, rfl⟩
  corner := rfl
  isPullback := InfinityCategoryPaths.isPullback_discrete_unit _

-- ============================================================
-- §5. Localization
-- ============================================================

/-- A class of edges to invert -/
structure EdgeClass (Q : QuasiCategory.{u}) where
  isInClass : Q.obj 1 → Prop

/-- Two functors `F, G : C → E` are equivalent if some map `C × Δ¹ → E` is `F` at `0` and `G` at
`1`, and the edge of every vertex of `C` is invertible. -/
def QFunctor.Equivalent {C E : QuasiCategory.{u}} (F G : QFunctor C E) : Prop :=
  ∃ T : InfinityCategoryPaths.SMap
      (C.toSSet.simplicial.prod (InfinityCategoryPaths.SSet.stdSimplex 1)) E.toSSet.simplicial,
    (∀ (n : Nat) (σ : C.obj n),
      T.mapCells (σ, InfinityCategoryPaths.SSet.nerveConst 0 n) = F.mapSimp n σ) ∧
    (∀ (n : Nat) (σ : C.obj n),
      T.mapCells (σ, InfinityCategoryPaths.SSet.nerveConst 1 n) = G.mapSimp n σ) ∧
    ∀ x : C.obj 0, E.IsInvertible (T.mapCells (C.degen 0 x, InfinityCategoryPaths.SSet.arrow))

/-- Identities are invertible. -/
theorem QuasiCategory.isInvertible_degen (Q : QuasiCategory.{u}) (x : Q.obj 0) :
    Q.IsInvertible (Q.degen 0 x) := by
  have h0 : Q.face 0 (Q.degen 0 (Q.degen 0 x)) = Q.degen 0 x := Q.face_degen_self 0 _
  have h1 : Q.face 1 (Q.degen 0 (Q.degen 0 x)) = Q.degen 0 x := Q.face_degen_succ 0 _
  have h2 : Q.face 2 (Q.degen 0 (Q.degen 0 x)) = Q.degen 0 x :=
    (Q.face_degen_gt 1 0 (by decide) _).trans (_root_.congrArg _ (Q.face_degen_succ 0 x))
  have hs : Q.face 1 (Q.degen 0 x) = x := Q.face_degen_succ 0 x
  have ht : Q.face 0 (Q.degen 0 x) = x := Q.face_degen_self 0 x
  exact ⟨{
    forward := Q.degen 0 x
    backward := Q.degen 0 x
    leftInv := Q.degen 0 (Q.degen 0 x)
    rightInv := Q.degen 0 (Q.degen 0 x)
    leftInv_first := h2
    leftInv_second := h0
    leftInv_long := h1.trans (_root_.congrArg (Q.degen 0) hs.symm)
    rightInv_first := h2
    rightInv_second := h0
    rightInv_long := h1.trans (_root_.congrArg (Q.degen 0) ht.symm) }, rfl⟩

theorem QFunctor.Equivalent.refl {C E : QuasiCategory.{u}} (F : QFunctor C E) :
    F.Equivalent F := by
  refine ⟨⟨fun {n} σ => F.mapSimp n σ.1, fun i σ => F.map_face i σ.1,
    fun i σ => F.map_degen i σ.1⟩, fun _ _ => rfl, fun _ _ => rfl, fun x => ?_⟩
  change E.IsInvertible (F.mapSimp 1 (C.degen 0 x))
  rw [F.map_degen]
  exact E.isInvertible_degen _

/-- A localization of `Q` at a class `W` of edges: a functor `Q → Q[W⁻¹]` that sends the edges in
`W` to invertible edges and is universal with this property.  Every functor from `Q` that
inverts `W` factors through it up to equivalence, and two functors from `Q[W⁻¹]` are
equivalent if their restrictions to `Q` are.

This is Kerodon, Definition 6.3.1.9 (tag 01MP), on equivalence classes of functors.  Kerodon
asks for fully faithful restriction functors; applied to all target quasi-categories in the
universe, which include functor categories, the two conditions agree (not proved here). -/
structure Localization (Q : QuasiCategory.{u}) (W : EdgeClass Q) where
  locCat : QuasiCategory.{u}
  locFunctor : QFunctor Q locCat
  invWitness : (e : Q.obj 1) → W.isInClass e →
    { E : locCat.toQCat.Equiv // E.forward = locFunctor.mapSimp 1 e }
  factor : ∀ (E : QuasiCategory.{u}) (G : QFunctor Q E),
    (∀ e, W.isInClass e → E.IsInvertible (G.mapSimp 1 e)) →
      ∃ H : QFunctor locCat E, (H.comp locFunctor).Equivalent G
  factor_unique : ∀ (E : QuasiCategory.{u}) (H H' : QFunctor locCat E),
    (H.comp locFunctor).Equivalent (H'.comp locFunctor) → H.Equivalent H'

/-- The localization functor inverts the edges of the class. -/
theorem Localization.isInvertible {Q : QuasiCategory.{u}} {W : EdgeClass Q}
    (loc : Localization Q W) (e : Q.obj 1) (he : W.isInClass e) :
    loc.locCat.IsInvertible (loc.locFunctor.mapSimp 1 e) :=
  ⟨(loc.invWitness e he).1, (loc.invWitness e he).2⟩

/-- If the edges of the class are already invertible, `Q` is its own localization. -/
noncomputable def Localization.self (Q : QuasiCategory.{u}) (W : EdgeClass Q)
    (hW : ∀ e, W.isInClass e → Q.IsInvertible e) : Localization Q W where
  locCat := Q
  locFunctor := QFunctor.id Q
  invWitness := fun e he => ⟨(hW e he).choose, (hW e he).choose_spec⟩
  factor := fun _ G _ => ⟨G, QFunctor.Equivalent.refl G⟩
  factor_unique := fun _ _ _ h => h

/-- The edge from `a` to `b` in the nerve of a partial order is invertible only if `a = b`.
So the identity functor of the nerve of `0 < 1` does not invert the edge from `0` to `1`. -/
theorem nerve_isInvertible_eq {P : Type u} [PartialOrder P]
    (f : (QuasiCategory.ofQCat (InfinityCategoryPaths.nerveQCat P)).obj 1)
    (h : (QuasiCategory.ofQCat (InfinityCategoryPaths.nerveQCat P)).IsInvertible f) :
    f.1 0 = f.1 1 := by
  obtain ⟨e, rfl⟩ := h
  have h1 : e.forward.1 0 ≤ e.forward.1 1 := e.forward.2 (Fin.zero_le _)
  have h2 : e.backward.1 0 ≤ e.backward.1 1 := e.backward.2 (Fin.zero_le _)
  have h3 : e.backward.1 0 = e.forward.1 1 :=
    congrFun (_root_.congrArg Subtype.val e.src_backward) 0
  have h4 : e.backward.1 1 = e.forward.1 0 :=
    congrFun (_root_.congrArg Subtype.val e.tgt_backward) 0
  exact le_antisymm h1 (by rwa [h3, h4] at h2)

end ComputationalPaths.Path.Category.InfinityCategDeep
