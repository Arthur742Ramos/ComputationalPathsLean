/-
# Simplicial Identities and Degeneracy Operations via Computational Paths

This module formalizes core simplicial homotopy theory using computational paths:
face maps, degeneracy maps, simplicial identities, horns and Kan fillers, the Moore
complex of a simplicial abelian group, the object part of the Dold-Kan
correspondence, realizations, and simplicial homotopies.

## Mathematical Background

A simplicial set is a functor Δ^op → Set, where Δ is the simplex category.
The structure is determined by face maps d_i and degeneracy maps s_j satisfying
the simplicial identities:

  d_i ∘ d_j = d_{j-1} ∘ d_i  for i < j
  s_i ∘ s_j = s_{j+1} ∘ s_i  for i ≤ j
  d_i ∘ s_j = s_{j-1} ∘ d_i  for i < j
  d_j ∘ s_j = id = d_{j+1} ∘ s_j
  d_i ∘ s_j = s_j ∘ d_{i-1}  for i > j+1

They are stated once, in `Homotopy.KanComplex.SimplicialIdentities`, and a
`SimplicialData` has to satisfy them.  Lists of vertices satisfy them
(`listSimplicial`): faces remove an element and degeneracies repeat one.

## Key Results

| Definition/Theorem | Description |
|---|---|
| `faceMap` | i-th face map: remove i-th element |
| `degeneracyMap` | j-th degeneracy: duplicate j-th element |
| `face_face_identity` | d_i ∘ d_{j+1} = d_j ∘ d_i for i ≤ j, on lists |
| `degen_degen_identity` | s_i ∘ s_j = s_{j+1} ∘ s_i for i ≤ j, on lists |
| `SimplicialData` | Simplicial set structure |
| `listSimplicial` | Lists of length n + 1 as n-simplices |
| `KanCondition` | Every horn has a filler |
| `MooreComplexData.boundary` | The alternating sum of the faces |
| `MooreComplexData.boundary_sq` | It squares to zero |
| `DoldKanData` | A chain complex as the normalized complex of a simplicial abelian group |
| `SimplicialHomotopy` | Homotopy between simplicial maps, by prism maps |
| `degeneracySplitting` | Every simplex is an iterated degeneracy of a nondegenerate one |
| `realization` | The realization with respect to a family of cells |

The Dold-Kan equivalence of categories is not proved here.

The main development is in the namespace `ComputationalPaths.Path.Algebra.SimplicialDeep`.
The end of the file restates some of its declarations in the namespace
`ComputationalPaths.Path.Algebra.Simplicial`,
with the number of steps of each path.

## References

- May, "Simplicial Objects in Algebraic Topology"
- Goerss & Jardine, "Simplicial Homotopy Theory"
- Friedman, "An Elementary Illustrated Introduction to Simplicial Sets"
-/

import ComputationalPaths.Path.Homotopy.KanComplex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace SimplicialDeep

universe u v

open ComputationalPaths.Path
open ComputationalPaths.Path.Homotopy.KanComplex (SSetData SimplicialIdentities HornCompatible)

/-! ## Section 1: Face and Degeneracy Maps on Lists -/

/-- Remove the i-th element from a list (0-indexed face map). -/
noncomputable def faceMap {A : Type u} (i : Nat) (xs : List A) : List A :=
  xs.take i ++ xs.drop (i + 1)

/-- Duplicate the j-th element (0-indexed degeneracy map). -/
noncomputable def degeneracyMap {A : Type u} (j : Nat) (xs : List A) : List A :=
  match xs[j]? with
  | some v => xs.take (j + 1) ++ [v] ++ xs.drop (j + 1)
  | none   => xs

/-- Face map on empty list is empty. -/
theorem faceMap_nil {A : Type u} (i : Nat) :
    faceMap i ([] : List A) = [] := by
  simp [faceMap]

/-- Degeneracy on empty list is empty. -/
theorem degeneracyMap_nil {A : Type u} (j : Nat) :
    degeneracyMap j ([] : List A) = [] := by
  simp [degeneracyMap]

/-! ## Section 2: Path-Level Face Map Properties -/

/-- Face map at index 0 drops the head. -/
theorem faceMap_zero_cons {A : Type u} (x : A) (xs : List A) :
    faceMap 0 (x :: xs) = xs := by
  simp [faceMap, List.take, List.drop]

/-- Path witnessing face map at 0 drops head. -/
noncomputable def faceMap_zero_cons_path {A : Type u} (x : A) (xs : List A) :
    Path (faceMap 0 (x :: xs)) xs :=
  Path.mk [Step.mk (faceMap 0 (x :: xs)) xs (faceMap_zero_cons x xs)] (faceMap_zero_cons x xs)

/-- Face map at index beyond length is identity. -/
theorem faceMap_large {A : Type u} (xs : List A) (i : Nat) (h : i ≥ xs.length) :
    faceMap i xs = xs := by
  simp [faceMap, List.take_of_length_le (by omega : xs.length ≤ i),
        List.drop_of_length_le (by omega : xs.length ≤ i + 1)]

/-- Path for face map beyond length. -/
noncomputable def faceMap_large_path {A : Type u} (xs : List A) (i : Nat) (h : i ≥ xs.length) :
    Path (faceMap i xs) xs :=
  Path.mk [Step.mk _ _ (faceMap_large xs i h)] (faceMap_large xs i h)

/-! ### The simplicial identities for lists -/

/-- A face other than the first keeps the head. -/
theorem faceMap_succ_cons {A : Type u} (i : Nat) (x : A) (xs : List A) :
    faceMap (i + 1) (x :: xs) = x :: faceMap i xs := by
  simp [faceMap]

theorem degeneracyMap_zero_cons {A : Type u} (x : A) (xs : List A) :
    degeneracyMap 0 (x :: xs) = x :: x :: xs := by
  simp [degeneracyMap]

theorem degeneracyMap_succ_cons {A : Type u} (j : Nat) (x : A) (xs : List A) :
    degeneracyMap (j + 1) (x :: xs) = x :: degeneracyMap j xs := by
  unfold degeneracyMap
  rw [List.getElem?_cons_succ]
  cases xs[j]? <;> simp

/-- `d_i d_{j+1} = d_j d_i` for `i ≤ j`. -/
theorem face_face_identity {A : Type u} : (i j : Nat) → i ≤ j → (xs : List A) →
    faceMap i (faceMap (j + 1) xs) = faceMap j (faceMap i xs)
  | _, _, _, [] => by simp only [faceMap_nil]
  | 0, _, _, x :: xs => by simp only [faceMap_succ_cons, faceMap_zero_cons]
  | i + 1, j + 1, h, x :: xs => by
      simp only [faceMap_succ_cons, face_face_identity i j (Nat.le_of_succ_le_succ h) xs]

/-- `s_i s_j = s_{j+1} s_i` for `i ≤ j`. -/
theorem degen_degen_identity {A : Type u} : (i j : Nat) → i ≤ j → (xs : List A) →
    degeneracyMap i (degeneracyMap j xs) = degeneracyMap (j + 1) (degeneracyMap i xs)
  | _, _, _, [] => by simp only [degeneracyMap_nil]
  | 0, 0, _, x :: xs => by simp only [degeneracyMap_succ_cons, degeneracyMap_zero_cons]
  | 0, j + 1, _, x :: xs => by simp only [degeneracyMap_succ_cons, degeneracyMap_zero_cons]
  | i + 1, j + 1, h, x :: xs => by
      simp only [degeneracyMap_succ_cons,
        degen_degen_identity i j (Nat.le_of_succ_le_succ h) xs]

/-- `d_i s_i = id`. -/
theorem face_degen_self_identity {A : Type u} : (i : Nat) → (xs : List A) →
    faceMap i (degeneracyMap i xs) = xs
  | _, [] => by simp only [degeneracyMap_nil, faceMap_nil]
  | 0, x :: xs => by simp only [degeneracyMap_zero_cons, faceMap_zero_cons]
  | i + 1, x :: xs => by
      simp only [degeneracyMap_succ_cons, faceMap_succ_cons, face_degen_self_identity i xs]

/-- `d_{i+1} s_i = id`. -/
theorem face_degen_succ_identity {A : Type u} : (i : Nat) → (xs : List A) →
    faceMap (i + 1) (degeneracyMap i xs) = xs
  | _, [] => by simp only [degeneracyMap_nil, faceMap_nil]
  | 0, x :: xs => by simp only [degeneracyMap_zero_cons, faceMap_succ_cons, faceMap_zero_cons]
  | i + 1, x :: xs => by
      simp only [degeneracyMap_succ_cons, faceMap_succ_cons, face_degen_succ_identity i xs]

/-- `d_i s_{j+1} = s_j d_i` for `i ≤ j`. -/
theorem face_degen_lt_identity {A : Type u} : (i j : Nat) → i ≤ j → (xs : List A) →
    faceMap i (degeneracyMap (j + 1) xs) = degeneracyMap j (faceMap i xs)
  | _, _, _, [] => by simp only [degeneracyMap_nil, faceMap_nil]
  | 0, _, _, x :: xs => by simp only [degeneracyMap_succ_cons, faceMap_zero_cons]
  | i + 1, j + 1, h, x :: xs => by
      simp only [degeneracyMap_succ_cons, faceMap_succ_cons,
        face_degen_lt_identity i j (Nat.le_of_succ_le_succ h) xs]

/-- `d_{i+1} s_j = s_j d_i` for `i > j`. -/
theorem face_degen_gt_identity {A : Type u} : (i j : Nat) → j < i → (xs : List A) →
    faceMap (i + 1) (degeneracyMap j xs) = degeneracyMap j (faceMap i xs)
  | _, _, _, [] => by simp only [degeneracyMap_nil, faceMap_nil]
  | i + 1, 0, _, x :: xs => by simp only [degeneracyMap_zero_cons, faceMap_succ_cons]
  | i + 1, j + 1, h, x :: xs => by
      simp only [degeneracyMap_succ_cons, faceMap_succ_cons,
        face_degen_gt_identity i j (Nat.lt_of_succ_lt_succ h) xs]

theorem faceMap_length {A : Type u} (i : Nat) (xs : List A) (h : i < xs.length) :
    (faceMap i xs).length = xs.length - 1 := by
  simp [faceMap]; omega

theorem degeneracyMap_length {A : Type u} (j : Nat) (xs : List A) (h : j < xs.length) :
    (degeneracyMap j xs).length = xs.length + 1 := by
  simp [degeneracyMap, List.getElem?_eq_getElem h]; omega

/-! ## Section 3: Simplicial Data Structure -/

/-- A simplicial set given by graded sets with face and degeneracy maps that satisfy the
    simplicial identities.  `A n` is the set of n-simplices. -/
structure SimplicialData (A : Nat → Type u) where
  /-- i-th face map from (n+1)-simplices to n-simplices. -/
  face : (n : Nat) → Fin (n + 2) → A (n + 1) → A n
  /-- j-th degeneracy map from n-simplices to (n+1)-simplices. -/
  degen : (n : Nat) → Fin (n + 1) → A n → A (n + 1)
  /-- The simplicial identities. -/
  identities : SimplicialIdentities ⟨A, face, degen⟩

/-- The underlying faces and degeneracies. -/
def SimplicialData.toSSet {A : Nat → Type u} (S : SimplicialData A) : SSetData.{u} :=
  ⟨A, S.face, S.degen⟩

/-- The simplicial identity d_i ∘ d_j = d_{j-1} ∘ d_i for i < j, for given faces,
    expressed as a propositional equality. -/
def FaceFaceIdentity (S : SSetData.{u})
    (n : Nat) (i j : Fin (n + 3)) (h : i.val < j.val) : Prop :=
  ∀ x : S.obj (n + 2),
    S.face n ⟨i.val, by omega⟩ (S.face (n + 1) j x) =
    S.face n ⟨j.val - 1, by omega⟩ (S.face (n + 1) i x)

/-- The simplicial identity for degeneracies: s_i ∘ s_j = s_{j+1} ∘ s_i for i ≤ j. -/
def DegenDegenIdentity (S : SSetData.{u})
    (n : Nat) (i j : Fin (n + 1)) (_h : i.val ≤ j.val) : Prop :=
  ∀ x : S.obj n,
    S.degen (n + 1) ⟨i.val, by omega⟩ (S.degen n j x) =
    S.degen (n + 1) ⟨j.val + 1, by omega⟩ (S.degen n i x)

/-- Mixed identity: d_j ∘ s_j = id. -/
def FaceDegenIdentity (S : SSetData.{u}) (n : Nat) (j : Fin (n + 1)) : Prop :=
  ∀ x : S.obj n, S.face n ⟨j.val, by omega⟩ (S.degen n j x) = x

/-- A simplicial set satisfies all three. -/
theorem SimplicialData.satisfies {A : Nat → Type u} (S : SimplicialData A) (n : Nat) :
    (∀ i j h, FaceFaceIdentity S.toSSet n i j h) ∧
      (∀ i j h, DegenDegenIdentity S.toSSet n i j h) ∧ ∀ j, FaceDegenIdentity S.toSSet n j :=
  ⟨S.identities.face_face n, S.identities.degen_degen n, S.identities.face_degen_self n⟩

/-- Lists of `n + 1` vertices as `n`-simplices. -/
noncomputable def listSimplicial (A : Type u) :
    SimplicialData (fun n => {xs : List A // xs.length = n + 1}) where
  face := fun n i xs => ⟨faceMap i.val xs.1, by
    rw [faceMap_length _ _ (by rw [xs.2]; exact i.2), xs.2]; rfl⟩
  degen := fun n j xs => ⟨degeneracyMap j.val xs.1, by
    rw [degeneracyMap_length _ _ (by rw [xs.2]; exact j.2), xs.2]⟩
  identities :=
    { face_face := fun _ i j h xs => Subtype.ext (by
        have e := face_face_identity i.val (j.val - 1) (by omega) xs.1
        rwa [show j.val - 1 + 1 = j.val by omega] at e)
      face_degen_self := fun _ i xs => Subtype.ext (face_degen_self_identity i.val xs.1)
      face_degen_succ := fun _ i xs => Subtype.ext (face_degen_succ_identity i.val xs.1)
      face_degen_lt := fun _ i j h xs => Subtype.ext (by
        have e := face_degen_lt_identity i.val (j.val - 1) (by omega) xs.1
        rwa [show j.val - 1 + 1 = j.val by omega] at e)
      face_degen_gt := fun _ i j h xs => Subtype.ext (by
        have e := face_degen_gt_identity (i.val - 1) j.val (by omega) xs.1
        rwa [show i.val - 1 + 1 = i.val by omega] at e)
      degen_degen := fun _ i j h xs => Subtype.ext (degen_degen_identity i.val j.val h xs.1) }

/-- The constant simplicial set: all faces and degeneracies are the identity. -/
def constantSimplicial (X : Type u) : SimplicialData (fun _ => X) where
  face := fun _ _ x => x
  degen := fun _ _ x => x
  identities :=
    { face_face := fun _ _ _ _ _ => rfl
      face_degen_self := fun _ _ _ => rfl
      face_degen_succ := fun _ _ _ => rfl
      face_degen_lt := fun _ _ _ _ _ => rfl
      face_degen_gt := fun _ _ _ _ _ => rfl
      degen_degen := fun _ _ _ _ _ => rfl }

/-! ## Section 4: Path-Level Simplicial Identities -/

/-- A simplicial set with all identities witnessed by chosen paths. -/
structure SimplicialPathData (A : Nat → Type u) extends SimplicialData A where
  /-- Face-face identity as paths: d_i ∘ d_j = d_{j-1} ∘ d_i for i < j. -/
  face_face_path : (n : Nat) → (i j : Fin (n + 3)) → (h : i.val < j.val) →
    (x : A (n + 2)) →
    Path (face n ⟨i.val, by omega⟩ (face (n + 1) j x))
         (face n ⟨j.val - 1, by omega⟩ (face (n + 1) i x))
  /-- Degeneracy-degeneracy identity as paths: s_i ∘ s_j = s_{j+1} ∘ s_i for i ≤ j. -/
  degen_degen_path : (n : Nat) → (i j : Fin (n + 1)) → (h : i.val ≤ j.val) →
    (x : A n) →
    Path (degen (n + 1) ⟨i.val, by omega⟩ (degen n j x))
         (degen (n + 1) ⟨j.val + 1, by omega⟩ (degen n i x))
  /-- Face-degeneracy identity: d_j ∘ s_j = id. -/
  face_degen_path : (n : Nat) → (j : Fin (n + 1)) →
    (x : A n) →
    Path (face n ⟨j.val, by omega⟩ (degen n j x)) x
  /-- Face-degeneracy identity: d_{j+1} ∘ s_j = id. -/
  face_degen_succ_path : (n : Nat) → (j : Fin (n + 1)) →
    (x : A n) →
    Path (face n ⟨j.val + 1, by omega⟩ (degen n j x)) x
  /-- Mixed identity: d_i ∘ s_j = s_{j-1} ∘ d_i for i < j. -/
  face_degen_lt_path : (n : Nat) → (i j : Fin (n + 2)) → (h : i.val < j.val) →
    (x : A (n + 1)) →
    Path (face (n + 1) ⟨i.val, by omega⟩ (degen (n + 1) j x))
         (degen n ⟨j.val - 1, by omega⟩ (face n i x))
  /-- Mixed identity: d_i ∘ s_j = s_j ∘ d_{i-1} for i > j + 1. -/
  face_degen_gt_path : (n : Nat) → (i : Fin (n + 3)) → (j : Fin (n + 1)) →
    (h : j.val + 1 < i.val) → (x : A (n + 1)) →
    Path (face (n + 1) i (degen (n + 1) ⟨j.val, by omega⟩ x))
         (degen n j (face n ⟨i.val - 1, by omega⟩ x))

/-- Every simplicial set, with each identity as a path of one step. -/
noncomputable def SimplicialData.toPathData {A : Nat → Type u} (S : SimplicialData A) :
    SimplicialPathData A where
  toSimplicialData := S
  face_face_path := fun n i j h x => Path.stepChain (S.identities.face_face n i j h x)
  degen_degen_path := fun n i j h x => Path.stepChain (S.identities.degen_degen n i j h x)
  face_degen_path := fun n j x => Path.stepChain (S.identities.face_degen_self n j x)
  face_degen_succ_path := fun n j x => Path.stepChain (S.identities.face_degen_succ n j x)
  face_degen_lt_path := fun n i j h x => Path.stepChain (S.identities.face_degen_lt n i j h x)
  face_degen_gt_path := fun n i j h x => Path.stepChain (S.identities.face_degen_gt n i j h x)

/-- Three face maps in a row, with `i < j < k`: move `d_i` to the inside by two face-face
paths, `d_i d_j d_k = d_{j-1} d_i d_k = d_{j-1} d_{k-1} d_i`. -/
noncomputable def face_face_face_path {A : Nat → Type u} (S : SimplicialPathData A)
    (n : Nat) (i j k : Fin (n + 4)) (hij : i.val < j.val) (hjk : j.val < k.val) (x : A (n + 3)) :
    Path (S.face n ⟨i.val, by omega⟩ (S.face (n + 1) ⟨j.val, by omega⟩ (S.face (n + 2) k x)))
      (S.face n ⟨j.val - 1, by omega⟩ (S.face (n + 1) ⟨k.val - 1, by omega⟩
        (S.face (n + 2) i x))) :=
  Path.trans
    (S.face_face_path n ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij (S.face (n + 2) k x))
    (Path.congrArg (S.face n ⟨j.val - 1, by omega⟩)
      (S.face_face_path (n + 1) i k (Nat.lt_trans hij hjk) x))

/-- Theorem 1: Face maps `d_i d_j d_k` with `i < j < k` can be reversed to
`d_{k-2} d_{j-1} d_i`. -/
theorem face_face_compose {A : Nat → Type u} (S : SimplicialPathData A)
    (n : Nat) (i j k : Fin (n + 4)) (hij : i.val < j.val) (hjk : j.val < k.val) (x : A (n + 3)) :
    S.face n ⟨i.val, by omega⟩ (S.face (n + 1) ⟨j.val, by omega⟩ (S.face (n + 2) k x)) =
      S.face n ⟨k.val - 2, by omega⟩ (S.face (n + 1) ⟨j.val - 1, by omega⟩
        (S.face (n + 2) i x)) :=
  (face_face_face_path S n i j k hij hjk x).toEq.trans
    ((S.face_face_path n ⟨j.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩
      (show j.val - 1 < k.val - 1 by omega) (S.face (n + 2) i x)).toEq)

/-- Theorem 2: Face-degeneracy path composed with its symm gives refl toEq. -/
theorem face_degen_roundtrip_toEq {A : Nat → Type u} (S : SimplicialPathData A)
    (n : Nat) (j : Fin (n + 1)) (x : A n) :
    Path.toEq (Path.trans (S.face_degen_path n j x)
                          (Path.symm (S.face_degen_path n j x))) = rfl := by
  simp

/-! ## Section 5: Simplicial Map and Path Coherence -/

/-- A simplicial map between two simplicial sets. -/
structure SimplicialMap {A B : Nat → Type u}
    (S : SimplicialData A) (T : SimplicialData B) where
  /-- Component maps at each level. -/
  mapLevel : (n : Nat) → A n → B n
  /-- Commutes with face maps. -/
  comm_face : (n : Nat) → (i : Fin (n + 2)) → (x : A (n + 1)) →
    mapLevel n (S.face n i x) = T.face n i (mapLevel (n + 1) x)
  /-- Commutes with degeneracy maps. -/
  comm_degen : (n : Nat) → (j : Fin (n + 1)) → (x : A n) →
    mapLevel (n + 1) (S.degen n j x) = T.degen n j (mapLevel n x)

/-- Path witnessing that a simplicial map commutes with face. -/
noncomputable def simplicialMap_face_path {A B : Nat → Type u}
    {S : SimplicialData A} {T : SimplicialData B}
    (f : SimplicialMap S T)
    (n : Nat) (i : Fin (n + 2)) (x : A (n + 1)) :
    Path (f.mapLevel n (S.face n i x))
         (T.face n i (f.mapLevel (n + 1) x)) :=
  Path.mk [Step.mk _ _ (f.comm_face n i x)] (f.comm_face n i x)

/-- Path witnessing that a simplicial map commutes with degeneracy. -/
noncomputable def simplicialMap_degen_path {A B : Nat → Type u}
    {S : SimplicialData A} {T : SimplicialData B}
    (f : SimplicialMap S T)
    (n : Nat) (j : Fin (n + 1)) (x : A n) :
    Path (f.mapLevel (n + 1) (S.degen n j x))
         (T.degen n j (f.mapLevel n x)) :=
  Path.mk [Step.mk _ _ (f.comm_degen n j x)] (f.comm_degen n j x)

/-- Theorem 3: Composing simplicial maps preserves face commutativity paths. -/
noncomputable def simplicialMap_compose_face_path {A B C : Nat → Type u}
    {SA : SimplicialData A} {SB : SimplicialData B} {SC : SimplicialData C}
    (f : SimplicialMap SA SB) (g : SimplicialMap SB SC)
    (n : Nat) (i : Fin (n + 2)) (x : A (n + 1)) :
    Path (g.mapLevel n (f.mapLevel n (SA.face n i x)))
         (SC.face n i (g.mapLevel (n + 1) (f.mapLevel (n + 1) x))) :=
  Path.trans
    (Path.congrArg (g.mapLevel n) (simplicialMap_face_path f n i x))
    (simplicialMap_face_path g n i (f.mapLevel (n + 1) x))

/-- Theorem 4: Composing simplicial maps preserves degeneracy commutativity paths. -/
noncomputable def simplicialMap_compose_degen_path {A B C : Nat → Type u}
    {SA : SimplicialData A} {SB : SimplicialData B} {SC : SimplicialData C}
    (f : SimplicialMap SA SB) (g : SimplicialMap SB SC)
    (n : Nat) (j : Fin (n + 1)) (x : A n) :
    Path (g.mapLevel (n + 1) (f.mapLevel (n + 1) (SA.degen n j x)))
         (SC.degen n j (g.mapLevel n (f.mapLevel n x))) :=
  Path.trans
    (Path.congrArg (g.mapLevel (n + 1)) (simplicialMap_degen_path f n j x))
    (simplicialMap_degen_path g n j (f.mapLevel n x))

/-! ## Section 6: Identity and Composition of Simplicial Maps -/

/-- The identity simplicial map. -/
noncomputable def simplicialMap_id {A : Nat → Type u} (S : SimplicialData A) :
    SimplicialMap S S where
  mapLevel := fun _ x => x
  comm_face := fun _ _ _ => rfl
  comm_degen := fun _ _ _ => rfl

/-- Theorem 5: Identity map face path has trivial toEq. -/
theorem simplicialMap_id_face_toEq {A : Nat → Type u} (S : SimplicialData A)
    (n : Nat) (i : Fin (n + 2)) (x : A (n + 1)) :
    Path.toEq (simplicialMap_face_path (simplicialMap_id S) n i x) = rfl := by
  simp [simplicialMap_id]

/-- Theorem 6: Identity map degen path has trivial toEq. -/
theorem simplicialMap_id_degen_toEq {A : Nat → Type u} (S : SimplicialData A)
    (n : Nat) (j : Fin (n + 1)) (x : A n) :
    Path.toEq (simplicialMap_degen_path (simplicialMap_id S) n j x) = rfl := by
  simp [simplicialMap_id]

/-! ## Section 7: Kan Conditions -/

/-- A horn Λ^{n+1}_k in a simplicial set: an n-simplex for each face of Δ[n+1] except the k-th,
    which agree on their common faces. -/
structure HornData (A : Nat → Type u) (S : SimplicialData A) (n : Nat) (k : Fin (n + 2)) where
  /-- The faces of the horn (all except the k-th). -/
  faces : (i : Fin (n + 2)) → i ≠ k → A n
  /-- Shared faces agree. -/
  compat : HornCompatible S.toSSet n k faces

/-- A Kan filler is an (n+1)-simplex whose faces match the horn data. -/
structure KanFiller {A : Nat → Type u} (S : SimplicialData A)
    (n : Nat) (k : Fin (n + 2)) (horn : HornData A S n k) where
  /-- The filling simplex. -/
  filler : A (n + 1)
  /-- Each non-k face of the filler matches the horn data. -/
  face_match : (i : Fin (n + 2)) → (h : i ≠ k) →
    S.face n i filler = horn.faces i h

/-- The Kan condition: every horn has a filler. -/
def KanCondition {A : Nat → Type u} (S : SimplicialData A) : Prop :=
  ∀ (n : Nat) (k : Fin (n + 2)) (horn : HornData A S n k), Nonempty (KanFiller S n k horn)

/-- A constant simplicial set satisfies the Kan condition. -/
theorem constantSimplicial_kan (X : Type u) : KanCondition (constantSimplicial X) := by
  intro n k horn
  exact ⟨⟨((Homotopy.KanComplex.discreteKan X).fill n k ⟨horn.faces, horn.compat⟩).simplex,
    ((Homotopy.KanComplex.discreteKan X).fill n k ⟨horn.faces, horn.compat⟩).face_match⟩⟩

/-- Path-witnessed Kan filler: the face conditions are paths. -/
structure KanFillerPath {A : Nat → Type u} (S : SimplicialData A)
    (n : Nat) (k : Fin (n + 2)) (horn : HornData A S n k) where
  filler : A (n + 1)
  face_match_path : (i : Fin (n + 2)) → (h : i ≠ k) →
    Path (S.face n i filler) (horn.faces i h)

/-- Theorem 7: A Kan filler yields a path from any non-k face to the horn data. -/
noncomputable def kanFiller_to_path {A : Nat → Type u} {S : SimplicialData A}
    {n : Nat} {k : Fin (n + 2)} {horn : HornData A S n k}
    (kf : KanFiller S n k horn) (i : Fin (n + 2)) (h : i ≠ k) :
    Path (S.face n i kf.filler) (horn.faces i h) :=
  Path.mk [Step.mk _ _ (kf.face_match i h)] (kf.face_match i h)

/-- Theorem 8: Two Kan fillers yield a path between their face images. -/
noncomputable def kanFiller_face_path {A : Nat → Type u} {S : SimplicialData A}
    {n : Nat} {k : Fin (n + 2)} {horn : HornData A S n k}
    (kf1 kf2 : KanFiller S n k horn) (i : Fin (n + 2)) (h : i ≠ k) :
    Path (S.face n i kf1.filler) (S.face n i kf2.filler) :=
  Path.trans
    (kanFiller_to_path kf1 i h)
    (Path.symm (kanFiller_to_path kf2 i h))

/-- Theorem 9: Kan filler face path is transitive via horn data. -/
theorem kanFiller_face_path_via_horn {A : Nat → Type u} {S : SimplicialData A}
    {n : Nat} {k : Fin (n + 2)} {horn : HornData A S n k}
    (kf1 kf2 : KanFiller S n k horn) (i : Fin (n + 2)) (h : i ≠ k) :
    Path.toEq (kanFiller_face_path kf1 kf2 i h) =
    (kf1.face_match i h).trans (kf2.face_match i h).symm := by
  apply Subsingleton.elim

/-! ## Section 8: Chain Complex for Dold-Kan -/

/-- Abelian group structure (minimal). -/
structure AbGroupStr (A : Type u) where
  zero : A
  add : A → A → A
  neg : A → A
  add_zero : ∀ a, add a zero = a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a

namespace AbGroupStr

/-- The group as an instance of Mathlib's class. -/
@[instance_reducible]
def toAddCommGroup {A : Type u} (G : AbGroupStr A) : AddCommGroup A where
  zero := G.zero
  add := G.add
  neg := G.neg
  add_assoc := G.add_assoc
  zero_add := G.zero_add
  add_zero := G.add_zero
  add_comm := G.add_comm
  neg_add_cancel := fun a => (G.add_comm (G.neg a) a).trans (G.add_neg a)
  nsmul := @nsmulRec A ⟨G.zero⟩ ⟨G.add⟩
  zsmul := @zsmulRec A ⟨G.zero⟩ ⟨G.add⟩ ⟨G.neg⟩ (@nsmulRec A ⟨G.zero⟩ ⟨G.add⟩)

/-- An abelian group in Mathlib's sense gives the structure. -/
def ofAddCommGroup (A : Type u) [AddCommGroup A] : AbGroupStr A where
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  add_zero := _root_.add_zero
  zero_add := _root_.zero_add
  add_neg := add_neg_cancel
  add_assoc := _root_.add_assoc
  add_comm := _root_.add_comm

/-- An additive map between two such groups. -/
def IsAdditive {A : Type u} {B : Type v} (G : AbGroupStr A) (H : AbGroupStr B) (f : A → B) :
    Prop :=
  ∀ a b, f (G.add a b) = H.add (f a) (f b)

/-- An additive map as a homomorphism in Mathlib's sense. -/
def IsAdditive.toHom {A : Type u} {B : Type v} {G : AbGroupStr A} {H : AbGroupStr B} {f : A → B}
    (h : IsAdditive G H f) :
    letI := G.toAddCommGroup
    letI := H.toAddCommGroup
    A →+ B :=
  letI := G.toAddCommGroup
  letI := H.toAddCommGroup
  AddMonoidHom.mk' f h

/-- An additive map sends zero to zero. -/
theorem IsAdditive.map_zero {A : Type u} {B : Type v} {G : AbGroupStr A} {H : AbGroupStr B}
    {f : A → B} (h : IsAdditive G H f) : f G.zero = H.zero :=
  letI := G.toAddCommGroup
  letI := H.toAddCommGroup
  (h.toHom).map_zero

end AbGroupStr

/-- Non-negatively graded chain complex of abelian groups. -/
structure ChainComplexData (A : Nat → Type u) where
  abGrp : (n : Nat) → AbGroupStr (A n)
  differential : (n : Nat) → A (n + 1) → A n
  /-- The differential is additive. -/
  differential_add : (n : Nat) → (abGrp (n + 1)).IsAdditive (abGrp n) (differential n)
  boundary_sq : (n : Nat) → (x : A (n + 2)) →
    differential n (differential (n + 1) x) = (abGrp n).zero

/-- Path witnessing ∂² = 0 in a chain complex. -/
noncomputable def boundary_sq_path {A : Nat → Type u} (C : ChainComplexData A)
    (n : Nat) (x : A (n + 2)) :
    Path (C.differential n (C.differential (n + 1) x))
         ((C.abGrp n).zero) :=
  Path.mk [Step.mk _ _ (C.boundary_sq n x)] (C.boundary_sq n x)

/-- Theorem 10: ∂² path composed with symm gives refl toEq. -/
theorem boundary_sq_path_roundtrip {A : Nat → Type u} (C : ChainComplexData A)
    (n : Nat) (x : A (n + 2)) :
    Path.toEq (Path.trans (boundary_sq_path C n x)
                          (Path.symm (boundary_sq_path C n x))) = rfl := by
  simp

/-- Theorem 11: A chain map `f` from `C` to `D` sends `∂∂x` to zero, along
`f(∂∂x) = ∂(f(∂x)) = ∂∂(f x) = 0`. -/
noncomputable def boundary_sq_congrArg {A B : Nat → Type u}
    (C : ChainComplexData A) (D : ChainComplexData B) (f : (n : Nat) → A n → B n)
    (comm : (n : Nat) → (x : A (n + 1)) → f n (C.differential n x) = D.differential n (f (n + 1) x))
    (n : Nat) (x : A (n + 2)) :
    Path (f n (C.differential n (C.differential (n + 1) x)))
         (D.abGrp n).zero :=
  Path.trans (Path.stepChain (comm n (C.differential (n + 1) x)))
    (Path.trans (Path.congrArg (D.differential n) (Path.stepChain (comm (n + 1) x)))
      (boundary_sq_path D n (f (n + 2) x)))

/-! ## Section 9: The Moore complex of a simplicial abelian group -/

/-- A simplicial abelian group: faces and degeneracies are additive.  Its Moore complex has the
    boundary ∂ = Σ (-1)^i d_i, see `MooreComplexData.boundary`. -/
structure MooreComplexData (A : Nat → Type u) where
  abGrp : (n : Nat) → AbGroupStr (A n)
  simpl : SimplicialData A
  /-- Faces are additive. -/
  face_add : (n : Nat) → (i : Fin (n + 2)) → (abGrp (n + 1)).IsAdditive (abGrp n) (simpl.face n i)
  /-- Degeneracies are additive. -/
  degen_add : (n : Nat) → (i : Fin (n + 1)) →
    (abGrp n).IsAdditive (abGrp (n + 1)) (simpl.degen n i)

/-- The double sum `Σ (-1)^{i+j} a i j` over `i < N` and `j ≤ N` vanishes if
`a i (j+1) = a j i` for `i ≤ j`. -/
private theorem alternating_double_sum {G : Type u} [AddCommGroup G] (N : Nat) :
    ∀ a : Nat → Nat → G, (∀ i j, i ≤ j → j < N → a i (j + 1) = a j i) →
      (∑ i ∈ Finset.range N, (-1 : ℤ) ^ i • ∑ j ∈ Finset.range (N + 1), (-1 : ℤ) ^ j • a i j) = 0 := by
  induction N with
  | zero => intro a _; simp
  | succ N ih =>
      intro a h
      have h' := ih (fun i j => a (i + 1) (j + 1))
        (fun i j hij hj => h (i + 1) (j + 1) (by omega) (by omega))
      rw [Finset.sum_range_succ']
      have row : ∀ i, (∑ j ∈ Finset.range (N + 1 + 1), (-1 : ℤ) ^ j • a i j) =
          a i 0 - ∑ j ∈ Finset.range (N + 1), (-1 : ℤ) ^ j • a i (j + 1) := by
        intro i
        rw [Finset.sum_range_succ']
        simp only [pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib, pow_zero,
          one_smul]
        abel
      simp only [row, smul_sub, Finset.sum_sub_distrib]
      have first : (∑ j ∈ Finset.range (N + 1), (-1 : ℤ) ^ j • a 0 (j + 1)) =
          a 0 0 - ∑ j ∈ Finset.range N, (-1 : ℤ) ^ j • a (j + 1) 0 := by
        rw [Finset.sum_congr rfl fun j hj =>
          _root_.congrArg _ (h 0 j (Nat.zero_le j) (Finset.mem_range.mp hj)),
          Finset.sum_range_succ']
        simp only [pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib, pow_zero,
          one_smul]
        abel
      rw [first]
      have h2 : (∑ i ∈ Finset.range N, (-1 : ℤ) ^ (i + 1) •
          ∑ j ∈ Finset.range (N + 1), (-1 : ℤ) ^ j • a (i + 1) (j + 1)) = 0 := by
        simp only [pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib]
        rw [h', neg_zero]
      rw [h2]
      simp only [pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib, pow_zero,
        one_smul]
      abel

namespace MooreComplexData

/-- The Moore boundary: the alternating sum of the face maps, `∂x = Σ (-1)^i d_i x`. -/
noncomputable def boundary {A : Nat → Type u} (M : MooreComplexData A) (n : Nat)
    (x : A (n + 1)) : A n :=
  letI := (M.abGrp n).toAddCommGroup
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • M.simpl.face n i x

/-- The boundary is additive. -/
theorem boundary_add {A : Nat → Type u} (M : MooreComplexData A) (n : Nat) :
    (M.abGrp (n + 1)).IsAdditive (M.abGrp n) (M.boundary n) := by
  intro x y
  let _ := (M.abGrp n).toAddCommGroup
  change (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • M.simpl.face n i ((M.abGrp (n + 1)).add x y)) =
    (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • M.simpl.face n i x) +
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • M.simpl.face n i y
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_add]
  exact _root_.congrArg _ (M.face_add n i x y)

/-- The boundary squares to zero. -/
theorem boundary_sq {A : Nat → Type u} (M : MooreComplexData A) (n : Nat) (x : A (n + 2)) :
    M.boundary n (M.boundary (n + 1) x) = (M.abGrp n).zero := by
  let _ := (M.abGrp n).toAddCommGroup
  let _ := (M.abGrp (n + 1)).toAddCommGroup
  have inner : ∀ i : Fin (n + 2), M.simpl.face n i (M.boundary (n + 1) x) =
      ∑ j : Fin (n + 3), (-1 : ℤ) ^ j.val • M.simpl.face n i (M.simpl.face (n + 1) j x) := by
    intro i
    change (M.face_add n i).toHom (∑ j : Fin (n + 3), (-1 : ℤ) ^ j.val •
      M.simpl.face (n + 1) j x) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => map_zsmul _ _ _
  change (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • M.simpl.face n i (M.boundary (n + 1) x)) =
    (0 : A n)
  let a : Nat → Nat → A n := fun i j =>
    if h : i < n + 2 ∧ j < n + 3 then
      M.simpl.face n ⟨i, h.1⟩ (M.simpl.face (n + 1) ⟨j, h.2⟩ x) else 0
  have ha : ∀ i j, i ≤ j → j < n + 2 → a i (j + 1) = a j i := by
    intro i j hij hj
    simp only [a]
    rw [dif_pos ⟨by omega, by omega⟩, dif_pos ⟨by omega, by omega⟩]
    exact M.simpl.identities.face_face n ⟨i, by omega⟩ ⟨j + 1, by omega⟩
      (show i < j + 1 by omega) x
  rw [← alternating_double_sum (n + 2) a ha, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner, Finset.sum_range]
  refine _root_.congrArg _ (Finset.sum_congr rfl fun j _ => _root_.congrArg _ ?_)
  simp only [a]
  rw [dif_pos ⟨i.2, j.2⟩]

/-- The Moore complex. -/
noncomputable def toChainComplex {A : Nat → Type u} (M : MooreComplexData A) :
    ChainComplexData A where
  abGrp := M.abGrp
  differential := M.boundary
  differential_add := M.boundary_add
  boundary_sq := M.boundary_sq

/-- The constant simplicial abelian group. -/
def constant {G : Type u} (H : AbGroupStr G) : MooreComplexData (fun _ => G) where
  abGrp := fun _ => H
  simpl := constantSimplicial G
  face_add := fun _ _ _ _ => rfl
  degen_add := fun _ _ _ _ => rfl

/-- On edges the boundary is `d₀ - d₁`. -/
theorem boundary_zero {A : Nat → Type u} (M : MooreComplexData A) (x : A 1) :
    M.boundary 0 x = (M.abGrp 0).add (M.simpl.face 0 0 x)
      ((M.abGrp 0).neg (M.simpl.face 0 1 x)) := by
  let _ := (M.abGrp 0).toAddCommGroup
  change (∑ i : Fin 2, (-1 : ℤ) ^ i.val • M.simpl.face 0 i x) =
    M.simpl.face 0 0 x + -M.simpl.face 0 1 x
  rw [Fin.sum_univ_two]
  simp

end MooreComplexData

/-- Theorem 12: Moore complex boundary² = 0 as Path. -/
noncomputable def moore_boundary_sq_path {A : Nat → Type u} (M : MooreComplexData A)
    (n : Nat) (x : A (n + 2)) :
    Path (M.boundary n (M.boundary (n + 1) x))
         ((M.abGrp n).zero) :=
  Path.mk [Step.mk _ _ (M.boundary_sq n x)] (M.boundary_sq n x)

/-- Theorem 13: The Moore boundary is natural: a map of simplicial abelian groups commutes
    with it. -/
theorem moore_boundary_natural {A B : Nat → Type u}
    (M : MooreComplexData A) (N : MooreComplexData B) (f : SimplicialMap M.simpl N.simpl)
    (hf : (n : Nat) → (M.abGrp n).IsAdditive (N.abGrp n) (f.mapLevel n))
    (n : Nat) (x : A (n + 1)) :
    f.mapLevel n (M.boundary n x) = N.boundary n (f.mapLevel (n + 1) x) := by
  let _ := (M.abGrp n).toAddCommGroup
  let _ := (N.abGrp n).toAddCommGroup
  change (hf n).toHom (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • M.simpl.face n i x) =
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • N.simpl.face n i (f.mapLevel (n + 1) x)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  exact _root_.congrArg _ (f.comm_face n i x)

/-- The naturality of the Moore boundary as a path. -/
noncomputable def moore_boundary_functorial {A B : Nat → Type u}
    (M : MooreComplexData A) (N : MooreComplexData B) (f : SimplicialMap M.simpl N.simpl)
    (hf : (n : Nat) → (M.abGrp n).IsAdditive (N.abGrp n) (f.mapLevel n))
    (n : Nat) (x : A (n + 1)) :
    Path (f.mapLevel n (M.boundary n x)) (N.boundary n (f.mapLevel (n + 1) x)) :=
  Path.stepChain (moore_boundary_natural M N f hf n x)

/-! ## Section 10: Simplicial Homotopy -/

/-- A simplicial homotopy between two simplicial maps f, g : S → T
    is a family of prism maps h_j : A n → B (n + 1) for j = 0, ..., n
    with the usual face and degeneracy laws (May, Definition 5.1). -/
structure SimplicialHomotopy {A B : Nat → Type u}
    (S : SimplicialData A) (T : SimplicialData B)
    (f g : SimplicialMap S T) where
  /-- Homotopy operators. -/
  homotopy : (n : Nat) → Fin (n + 1) → A n → B (n + 1)
  /-- d_0 ∘ h_0 = f. -/
  bottom : (n : Nat) → (x : A n) →
    T.face n 0 (homotopy n 0 x) = f.mapLevel n x
  /-- d_{n+1} ∘ h_n = g (for the top face). -/
  top : (n : Nat) → (x : A n) →
    T.face n (Fin.last (n + 1)) (homotopy n (Fin.last n) x) = g.mapLevel n x
  /-- d_i ∘ h_j = h_{j-1} ∘ d_i for i < j. -/
  face_lt : (n : Nat) → (i j : Fin (n + 2)) → (h : i.val < j.val) → (x : A (n + 1)) →
    T.face (n + 1) ⟨i.val, by omega⟩ (homotopy (n + 1) j x) =
      homotopy n ⟨j.val - 1, by omega⟩ (S.face n i x)
  /-- d_{j+1} ∘ h_{j+1} = d_{j+1} ∘ h_j. -/
  face_mid : (n : Nat) → (j : Fin n) → (x : A n) →
    T.face n ⟨j.val + 1, by omega⟩ (homotopy n ⟨j.val + 1, by omega⟩ x) =
      T.face n ⟨j.val + 1, by omega⟩ (homotopy n ⟨j.val, by omega⟩ x)
  /-- d_i ∘ h_j = h_j ∘ d_{i-1} for i > j + 1. -/
  face_gt : (n : Nat) → (i : Fin (n + 3)) → (j : Fin (n + 1)) → (h : j.val + 1 < i.val) →
    (x : A (n + 1)) →
    T.face (n + 1) i (homotopy (n + 1) ⟨j.val, by omega⟩ x) =
      homotopy n j (S.face n ⟨i.val - 1, by omega⟩ x)
  /-- s_i ∘ h_j = h_{j+1} ∘ s_i for i ≤ j. -/
  degen_le : (n : Nat) → (i j : Fin (n + 1)) → (h : i.val ≤ j.val) → (x : A n) →
    T.degen (n + 1) ⟨i.val, by omega⟩ (homotopy n j x) =
      homotopy (n + 1) ⟨j.val + 1, by omega⟩ (S.degen n i x)
  /-- s_i ∘ h_j = h_j ∘ s_{i-1} for i > j. -/
  degen_gt : (n : Nat) → (i : Fin (n + 2)) → (j : Fin (n + 1)) → (h : j.val < i.val) →
    (x : A n) →
    T.degen (n + 1) i (homotopy n j x) =
      homotopy (n + 1) ⟨j.val, by omega⟩ (S.degen n ⟨i.val - 1, by omega⟩ x)

/-- Theorem 14: The bottom condition gives a Path from face to f. -/
noncomputable def homotopy_bottom_path {A B : Nat → Type u}
    {S : SimplicialData A} {T : SimplicialData B}
    {f g : SimplicialMap S T}
    (H : SimplicialHomotopy S T f g)
    (n : Nat) (x : A n) :
    Path (T.face n 0 (H.homotopy n 0 x))
         (f.mapLevel n x) :=
  Path.mk [Step.mk _ _ (H.bottom n x)] (H.bottom n x)

/-- Theorem 15: The top condition gives a Path from face to g. -/
noncomputable def homotopy_top_path {A B : Nat → Type u}
    {S : SimplicialData A} {T : SimplicialData B}
    {f g : SimplicialMap S T}
    (H : SimplicialHomotopy S T f g)
    (n : Nat) (x : A n) :
    Path (T.face n (Fin.last (n + 1)) (H.homotopy n (Fin.last n) x))
         (g.mapLevel n x) :=
  Path.mk [Step.mk _ _ (H.top n x)] (H.top n x)

/-- On vertices a homotopy is an edge: `h_0 x` has the ends `g x` and `f x`.  A homotopy
gives no computational path from `f x` to `g x`, which would make them equal: it joins
them by the simplices `h_0 x, …, h_n x`.  For different maps that are homotopic see
`ComputationalPaths.Path.indiscreteHomotopy`. -/
theorem homotopy_edge {A B : Nat → Type u}
    {S : SimplicialData A} {T : SimplicialData B} {f g : SimplicialMap S T}
    (H : SimplicialHomotopy S T f g) (x : A 0) :
    T.face 0 0 (H.homotopy 0 0 x) = f.mapLevel 0 x ∧
      T.face 0 1 (H.homotopy 0 0 x) = g.mapLevel 0 x :=
  ⟨H.bottom 0 x, H.top 0 x⟩

/-- Theorem 17: Simplicial homotopy is reflexive, with the degeneracies as prism maps. -/
def simplicialHomotopy_refl {A B : Nat → Type u}
    (S : SimplicialData A) (T : SimplicialData B)
    (f : SimplicialMap S T) :
    SimplicialHomotopy S T f f where
  homotopy := fun n j x => T.degen n j (f.mapLevel n x)
  bottom := fun n x => T.identities.face_degen_self n ⟨0, by omega⟩ (f.mapLevel n x)
  top := fun n x => T.identities.face_degen_succ n ⟨n, by omega⟩ (f.mapLevel n x)
  face_lt := fun n i j h x => (T.identities.face_degen_lt n i j h (f.mapLevel (n + 1) x)).trans
    (_root_.congrArg (T.degen n _) (f.comm_face n i x)).symm
  face_mid := fun n j x =>
    (T.identities.face_degen_self n ⟨j.val + 1, by omega⟩ (f.mapLevel n x)).trans
      (T.identities.face_degen_succ n ⟨j.val, by omega⟩ (f.mapLevel n x)).symm
  face_gt := fun n i j h x => (T.identities.face_degen_gt n i j h (f.mapLevel (n + 1) x)).trans
    (_root_.congrArg (T.degen n _) (f.comm_face n _ x)).symm
  degen_le := fun n i j h x => (T.identities.degen_degen n i j h (f.mapLevel n x)).trans
    (_root_.congrArg (T.degen (n + 1) _) (f.comm_degen n i x)).symm
  degen_gt := fun n i j h x => by
    have e := T.identities.degen_degen n j ⟨i.val - 1, by omega⟩
      (show j.val ≤ i.val - 1 by omega) (f.mapLevel n x)
    have hi : (⟨i.val - 1 + 1, by omega⟩ : Fin (n + 2)) = i :=
      Fin.ext (show i.val - 1 + 1 = i.val by omega)
    change T.degen (n + 1) _ _ = T.degen (n + 1) ⟨i.val - 1 + 1, _⟩ _ at e
    rw [hi] at e
    exact e.symm.trans (_root_.congrArg (T.degen (n + 1) _) (f.comm_degen n _ x)).symm

/-! ## Section 11: Geometric Realization Paths -/

/-- A realization of a simplicial set with respect to a family of cells `stdSimplex n`: a type `X`
    with a map from the n-cell for every n-simplex, compatible with faces and degeneracies, and
    universal among such types.  If the cells are the topological simplices, `X` is the set of
    points of the geometric realization; its topology is not recorded. -/
structure GeometricRealizationData (A : Nat → Type u) (X : Type v) where
  simpl : SimplicialData A
  /-- The standard n-simplex representation. -/
  stdSimplex : Nat → Type v
  /-- Characteristic map for each simplex. -/
  charMap : (n : Nat) → A n → (stdSimplex n → X)
  /-- Face inclusion maps. -/
  faceIncl : (n : Nat) → Fin (n + 2) → stdSimplex n → stdSimplex (n + 1)
  /-- The projections that collapse an edge. -/
  degenProj : (n : Nat) → Fin (n + 1) → stdSimplex (n + 1) → stdSimplex n
  /-- Face compatibility: charMap ∘ face = charMap ∘ faceIncl. -/
  face_compat : (n : Nat) → (i : Fin (n + 2)) → (x : A (n + 1)) → (t : stdSimplex n) →
    charMap n (simpl.face n i x) t = charMap (n + 1) x (faceIncl n i t)
  /-- Degeneracy compatibility: charMap ∘ degen = charMap ∘ degenProj. -/
  degen_compat : (n : Nat) → (j : Fin (n + 1)) → (x : A n) → (t : stdSimplex (n + 1)) →
    charMap (n + 1) (simpl.degen n j x) t = charMap n x (degenProj n j t)
  /-- Universal property: compatible maps out of the cells give a map out of `X`. -/
  desc : {Y : Type v} → (g : (n : Nat) → A n → stdSimplex n → Y) →
    (∀ n i x t, g n (simpl.face n i x) t = g (n + 1) x (faceIncl n i t)) →
    (∀ n j x t, g (n + 1) (simpl.degen n j x) t = g n x (degenProj n j t)) → X → Y
  /-- It has the given values on the cells. -/
  desc_charMap : ∀ {Y : Type v} (g : (n : Nat) → A n → stdSimplex n → Y) hf hd n x t,
    desc g hf hd (charMap n x t) = g n x t
  /-- Every point of `X` lies in a cell. -/
  charMap_surjective : ∀ p : X, ∃ n x t, charMap n x t = p

/-- The map out of a realization is determined by its values on the cells. -/
theorem GeometricRealizationData.desc_unique {A : Nat → Type u} {X Y : Type v}
    (G : GeometricRealizationData A X) (g : (n : Nat) → A n → G.stdSimplex n → Y) (hf) (hd)
    (k : X → Y) (hk : ∀ n x t, k (G.charMap n x t) = g n x t) : k = G.desc g hf hd := by
  funext p
  obtain ⟨n, x, t, rfl⟩ := G.charMap_surjective p
  exact (hk n x t).trans (G.desc_charMap g hf hd n x t).symm

/-- The gluing relations between the cells of a simplicial set. -/
inductive RealizationRel {A : Nat → Type u} (S : SimplicialData A) (cell : Nat → Type u)
    (faceIncl : (n : Nat) → Fin (n + 2) → cell n → cell (n + 1))
    (degenProj : (n : Nat) → Fin (n + 1) → cell (n + 1) → cell n) :
    (Σ n, A n × cell n) → (Σ n, A n × cell n) → Prop where
  | face (n : Nat) (i : Fin (n + 2)) (x : A (n + 1)) (t : cell n) :
      RealizationRel S cell faceIncl degenProj ⟨n, S.face n i x, t⟩ ⟨n + 1, x, faceIncl n i t⟩
  | degen (n : Nat) (j : Fin (n + 1)) (x : A n) (t : cell (n + 1)) :
      RealizationRel S cell faceIncl degenProj ⟨n + 1, S.degen n j x, t⟩ ⟨n, x, degenProj n j t⟩

/-- The realization of a simplicial set with respect to any family of cells: glue one copy of
the n-cell for every n-simplex. -/
def realization {A : Nat → Type u} (S : SimplicialData A) (cell : Nat → Type u)
    (faceIncl : (n : Nat) → Fin (n + 2) → cell n → cell (n + 1))
    (degenProj : (n : Nat) → Fin (n + 1) → cell (n + 1) → cell n) :
    GeometricRealizationData A (Quot (RealizationRel S cell faceIncl degenProj)) where
  simpl := S
  stdSimplex := cell
  charMap := fun n x t => Quot.mk _ ⟨n, x, t⟩
  faceIncl := faceIncl
  degenProj := degenProj
  face_compat := fun n i x t => Quot.sound (.face n i x t)
  degen_compat := fun n j x t => Quot.sound (.degen n j x t)
  desc := fun g hf hd => Quot.lift (fun p => g p.1 p.2.1 p.2.2) (by
    rintro _ _ (⟨n, i, x, t⟩ | ⟨n, j, x, t⟩)
    · exact hf n i x t
    · exact hd n j x t)
  desc_charMap := fun _ _ _ _ _ _ => rfl
  charMap_surjective := fun p => by
    induction p using Quot.ind with
    | _ p => exact ⟨p.1, p.2.1, p.2.2, rfl⟩

/-- The realization of a constant simplicial set with one-point cells keeps the points
apart. -/
theorem realization_constant_injective (X : Type u) :
    Function.Injective ((realization (constantSimplicial X) (fun _ => PUnit) (fun _ _ t => t)
      (fun _ _ t => t)).charMap 0 · ⟨⟩) := by
  intro x y h
  have e := _root_.congrArg ((realization (constantSimplicial X) (fun _ => PUnit) (fun _ _ t => t)
    (fun _ _ t => t)).desc (fun _ x _ => x) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)) h
  exact e

/-- Theorem 18: Face compatibility as a Path. -/
noncomputable def face_compat_path {A : Nat → Type u} {X : Type v}
    (G : GeometricRealizationData A X) (n : Nat) (i : Fin (n + 2))
    (x : A (n + 1)) (t : G.stdSimplex n) :
    Path (G.charMap n (G.simpl.face n i x) t)
         (G.charMap (n + 1) x (G.faceIncl n i t)) :=
  Path.mk [Step.mk _ _ (G.face_compat n i x t)] (G.face_compat n i x t)

/-- Theorem 19: Composing two face compatibilities yields a coherent path. -/
noncomputable def face_compat_compose {A : Nat → Type u} {X : Type v}
    (G : GeometricRealizationData A X)
    (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 3))
    (x : A (n + 2)) (t : G.stdSimplex n) :
    Path (G.charMap n (G.simpl.face n i (G.simpl.face (n + 1) j x)) t)
         (G.charMap (n + 2) x (G.faceIncl (n + 1) j (G.faceIncl n i t))) :=
  Path.trans
    (face_compat_path G n i (G.simpl.face (n + 1) j x) t)
    (face_compat_path G (n + 1) j x (G.faceIncl n i t))

/-! ## Section 12: Coskeletal Conditions -/

/-- The boundary of an (m+1)-simplex: m + 2 simplices of dimension m that agree on their common
    faces. -/
def IsBoundary {A : Nat → Type u} (S : SimplicialData A) :
    (m : Nat) → (Fin (m + 2) → A m) → Prop
  | 0, _ => True
  | m + 1, x => ∀ (i j : Fin (m + 3)) (h : i.val < j.val),
      S.face m ⟨i.val, by omega⟩ (x j) = S.face m ⟨j.val - 1, by omega⟩ (x i)

/-- A simplicial set is n-coskeletal if it is determined by its n-skeleton: above dimension n
    every boundary has exactly one filler.  We index by m+1 to avoid subtraction. -/
structure CoskeletalData (A : Nat → Type u) (S : SimplicialData A) (n : Nat) where
  /-- Above dimension n every boundary has a filler. -/
  fill : (m : Nat) → (h : m + 1 > n) → (x : Fin (m + 2) → A m) → IsBoundary S m x → A (m + 1)
  /-- Its faces are the given simplices. -/
  fill_face : (m : Nat) → (h : m + 1 > n) → (x : Fin (m + 2) → A m) → (hx : IsBoundary S m x) →
    ∀ i, S.face m i (fill m h x hx) = x i
  /-- Above level n, simplices are determined by their faces. -/
  determined : (m : Nat) → (h : m + 1 > n) → (x y : A (m + 1)) →
    (∀ i, S.face m i x = S.face m i y) → x = y

/-- A constant simplicial set is 1-coskeletal. -/
def constantCoskeletal (X : Type u) : CoskeletalData (fun _ => X) (constantSimplicial X) 1 where
  fill := fun _ _ x _ => x 0
  fill_face := fun m h x hx i => by
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    by_cases hi : i.val = 0
    · exact _root_.congrArg x (Fin.ext (by simpa using hi.symm))
    · exact (hx 0 i (Nat.pos_of_ne_zero hi)).symm
  determined := fun _ _ _ _ h => h 0

/-- It is not 0-coskeletal if there are two points: they are the ends of no edge. -/
theorem constant_not_coskeletal {X : Type u} {a b : X} (hab : a ≠ b) :
    IsEmpty (CoskeletalData (fun _ => X) (constantSimplicial X) 0) := by
  refine ⟨fun C => hab ?_⟩
  have h := C.fill_face 0 (by omega) (fun i => if i = 0 then a else b) trivial
  exact (h 0).symm.trans (h 1)

/-- Theorem 20: In an n-coskeletal simplicial set, higher simplices
    with matching faces are connected by paths. -/
noncomputable def coskeletal_path {A : Nat → Type u} {S : SimplicialData A}
    {n : Nat} (C : CoskeletalData A S n)
    (m : Nat) (h : m + 1 > n) (x y : A (m + 1))
    (faces_eq : ∀ i, S.face m i x = S.face m i y) :
    Path x y :=
  let eq := C.determined m h x y faces_eq
  Path.mk [Step.mk _ _ eq] eq

/-! ## Section 13: Simplicial Kernel and Image -/

/-- Kernel of a simplicial map at level n. -/
noncomputable def simplicialKernel {A B : Nat → Type u}
    {S : SimplicialData A} {T : SimplicialData B}
    (f : SimplicialMap S T) (n : Nat) (grp : AbGroupStr (B n)) :
    A n → Prop :=
  fun x => f.mapLevel n x = grp.zero

/-- Theorem 21: If x is in the kernel, we get a Path to zero. -/
noncomputable def kernel_path {A B : Nat → Type u}
    {S : SimplicialData A} {T : SimplicialData B}
    (f : SimplicialMap S T) (n : Nat) (grp : AbGroupStr (B n))
    (x : A n) (hx : simplicialKernel f n grp x) :
    Path (f.mapLevel n x) grp.zero :=
  Path.mk [Step.mk _ _ hx] hx

/-- Theorem 22: Kernel is preserved under face maps that send zero to zero. -/
theorem kernel_face_compat {A B : Nat → Type u}
    {S : SimplicialData A} {T : SimplicialData B}
    (f : SimplicialMap S T)
    (n : Nat) (i : Fin (n + 2))
    (grpN : AbGroupStr (B (n + 1))) (grpNm1 : AbGroupStr (B n))
    (x : A (n + 1))
    (hx : simplicialKernel f (n + 1) grpN x)
    (face_zero : T.face n i grpN.zero = grpNm1.zero) :
    simplicialKernel f n grpNm1 (S.face n i x) := by
  unfold simplicialKernel at *
  rw [f.comm_face n i x, hx, face_zero]

/-- Theorem 23: Path from kernel element through face to zero. -/
noncomputable def kernel_face_path {A B : Nat → Type u}
    {S : SimplicialData A} {T : SimplicialData B}
    (f : SimplicialMap S T)
    (n : Nat) (i : Fin (n + 2))
    (grpN : AbGroupStr (B (n + 1))) (grpNm1 : AbGroupStr (B n))
    (x : A (n + 1))
    (hx : simplicialKernel f (n + 1) grpN x)
    (face_zero : T.face n i grpN.zero = grpNm1.zero) :
    Path (f.mapLevel n (S.face n i x)) grpNm1.zero :=
  Path.trans
    (simplicialMap_face_path f n i x)
    (Path.trans
      (Path.congrArg (T.face n i) (kernel_path f (n + 1) grpN x hx))
      (Path.mk [Step.mk _ _ face_zero] face_zero))

/-! ## Section 14: Degeneracy Splitting -/

/-- A simplex is degenerate if it is `s_j y` for some `j` and `y`. -/
def IsDegenerate {A : Nat → Type u} (S : SimplicialData A) : (n : Nat) → A n → Prop
  | 0, _ => False
  | n + 1, x => ∃ (j : Fin (n + 1)) (y : A n), x = S.degen n j y

/-- Apply the degeneracies with the listed indices, one after another.  An index that is out of
range is skipped. -/
def iterDegen {A : Nat → Type u} (S : SimplicialData A) :
    List Nat → (m : Nat) → A m → (n : Nat) × A n
  | [], m, x => ⟨m, x⟩
  | j :: js, m, x =>
      if h : j < m + 1 then iterDegen S js (m + 1) (S.degen m ⟨j, h⟩ x) else iterDegen S js m x

/-- The result is the simplex at the start, or it is degenerate. -/
theorem iterDegen_eq_or_isDegenerate {A : Nat → Type u} (S : SimplicialData A) :
    (js : List Nat) → (m : Nat) → (x : A m) →
      iterDegen S js m x = ⟨m, x⟩ ∨ IsDegenerate S (iterDegen S js m x).1 (iterDegen S js m x).2
  | [], _, _ => Or.inl rfl
  | j :: js, m, x => by
      by_cases h : j < m + 1
      · have h' : iterDegen S (j :: js) m x = iterDegen S js (m + 1) (S.degen m ⟨j, h⟩ x) :=
          dif_pos h
        rw [h']
        rcases iterDegen_eq_or_isDegenerate S js (m + 1) (S.degen m ⟨j, h⟩ x) with e | e
        · right
          rw [e]
          exact ⟨⟨j, h⟩, x, rfl⟩
        · exact Or.inr e
      · have h' : iterDegen S (j :: js) m x = iterDegen S js m x := dif_neg h
        rw [h']
        exact iterDegen_eq_or_isDegenerate S js m x

/-- Applying one more degeneracy at the end. -/
theorem iterDegen_append {A : Nat → Type u} (S : SimplicialData A) :
    (js : List Nat) → (m : Nat) → (x : A m) → (n : Nat) → (y : A n) →
      iterDegen S js m x = ⟨n, y⟩ → (j : Fin (n + 1)) →
      iterDegen S (js ++ [j.val]) m x = ⟨n + 1, S.degen n j y⟩
  | [], _, _, _, _, h, j => by
      cases h
      exact dif_pos j.2
  | i :: js, m, x, n, y, h, j => by
      change (if h : i < m + 1 then _ else _) = _ at h
      change (if h : i < m + 1 then _ else _) = _
      split at h
      · next hi => rw [dif_pos hi]; exact iterDegen_append S js _ _ n y h j
      · next hi => rw [dif_neg hi]; exact iterDegen_append S js _ _ n y h j

/-- A degeneracy splitting: a way to write every simplex as an iterated degeneracy of a
    non-degenerate one, its core.  The core is in fact unique (the Eilenberg-Zilber lemma); that
    is not recorded. -/
structure DegeneracySplitting (A : Nat → Type u) (S : SimplicialData A) where
  /-- The dimension of the core, the core, and the indices of the degeneracies. -/
  decompose : (n : Nat) → A n → (m : Nat) × (A m × List Nat)
  /-- The core is non-degenerate. -/
  core_nondegenerate : (n : Nat) → (x : A n) →
    ¬ IsDegenerate S (decompose n x).1 (decompose n x).2.1
  /-- The degeneracies of the core give back the simplex. -/
  reconstruct : (n : Nat) → (x : A n) →
    iterDegen S (decompose n x).2.2 (decompose n x).1 (decompose n x).2.1 = ⟨n, x⟩

/-- Whether a simplex is non-degenerate. -/
def DegeneracySplitting.isNonDegenerate {A : Nat → Type u} {S : SimplicialData A}
    (_D : DegeneracySplitting A S) (n : Nat) (x : A n) : Prop := ¬ IsDegenerate S n x

/-- Every simplicial set has a degeneracy splitting. -/
theorem exists_core {A : Nat → Type u} (S : SimplicialData A) : (n : Nat) → (x : A n) →
    ∃ d : (m : Nat) × (A m × List Nat), ¬ IsDegenerate S d.1 d.2.1 ∧
      iterDegen S d.2.2 d.1 d.2.1 = ⟨n, x⟩
  | 0, x => ⟨⟨0, x, []⟩, id, rfl⟩
  | n + 1, x => by
      by_cases h : IsDegenerate S (n + 1) x
      · obtain ⟨j, y, rfl⟩ := h
        obtain ⟨⟨m, c, js⟩, hc, hy⟩ := exists_core S n y
        exact ⟨⟨m, c, js ++ [j.val]⟩, hc, iterDegen_append S js m c n y hy j⟩
      · exact ⟨⟨n + 1, x, []⟩, h, rfl⟩

/-- A chosen degeneracy splitting. -/
noncomputable def degeneracySplitting {A : Nat → Type u} (S : SimplicialData A) :
    DegeneracySplitting A S where
  decompose := fun n x => (exists_core S n x).choose
  core_nondegenerate := fun n x => (exists_core S n x).choose_spec.1
  reconstruct := fun n x => (exists_core S n x).choose_spec.2

/-- Theorem 24: The core of a non-degenerate simplex is the simplex itself. -/
theorem nondegenerate_core {A : Nat → Type u}
    {S : SimplicialData A}
    (D : DegeneracySplitting A S) (n : Nat) (x : A n)
    (hx : D.isNonDegenerate n x) :
    (⟨(D.decompose n x).1, (D.decompose n x).2.1⟩ : (m : Nat) × A m) = ⟨n, x⟩ := by
  have hr := D.reconstruct n x
  rcases iterDegen_eq_or_isDegenerate S (D.decompose n x).2.2 (D.decompose n x).1
    (D.decompose n x).2.1 with h | h
  · exact h.symm.trans hr
  · rw [hr] at h
    exact absurd h hx

/-- The dimension of the core of a non-degenerate simplex, as a path. -/
noncomputable def nondegenerate_decompose_path {A : Nat → Type u}
    {S : SimplicialData A}
    (D : DegeneracySplitting A S) (n : Nat) (x : A n)
    (hx : D.isNonDegenerate n x) :
    Path (D.decompose n x).1 n :=
  Path.stepChain (_root_.congrArg Sigma.fst (nondegenerate_core D n x hx))

/-! ## Section 15: Simplicial Object Functor Laws -/

/-- Composition of simplicial maps. -/
noncomputable def simplicialMap_compose {A B C : Nat → Type u}
    {SA : SimplicialData A} {SB : SimplicialData B} {SC : SimplicialData C}
    (f : SimplicialMap SA SB) (g : SimplicialMap SB SC) :
    SimplicialMap SA SC where
  mapLevel := fun n x => g.mapLevel n (f.mapLevel n x)
  comm_face := fun n i x => by
    rw [f.comm_face n i x, g.comm_face n i (f.mapLevel (n + 1) x)]
  comm_degen := fun n j x => by
    rw [f.comm_degen n j x, g.comm_degen n j (f.mapLevel n x)]

/-- Theorem 25: Left identity law path for simplicial map composition. -/
theorem simplicialMap_compose_id_left {A B : Nat → Type u}
    {SA : SimplicialData A} {SB : SimplicialData B}
    (f : SimplicialMap SA SB) :
    (simplicialMap_compose (simplicialMap_id SA) f).mapLevel =
    f.mapLevel := rfl

/-- Theorem 26: Right identity law for simplicial map composition. -/
theorem simplicialMap_compose_id_right {A B : Nat → Type u}
    {SA : SimplicialData A} {SB : SimplicialData B}
    (f : SimplicialMap SA SB) :
    (simplicialMap_compose f (simplicialMap_id SB)).mapLevel =
    f.mapLevel := rfl

/-- Theorem 27: Associativity of simplicial map composition at level functions. -/
theorem simplicialMap_compose_assoc {A B C D : Nat → Type u}
    {SA : SimplicialData A} {SB : SimplicialData B}
    {SC : SimplicialData C} {SD : SimplicialData D}
    (f : SimplicialMap SA SB) (g : SimplicialMap SB SC)
    (h : SimplicialMap SC SD) :
    (simplicialMap_compose (simplicialMap_compose f g) h).mapLevel =
    (simplicialMap_compose f (simplicialMap_compose g h)).mapLevel := rfl

/-! ## Section 16: Nerve of a Category via Paths -/

/-- A small category structure. -/
structure SmallCatData (Ob : Type u) where
  Mor : Ob → Ob → Type u
  idMor : (a : Ob) → Mor a a
  comp : {a b c : Ob} → Mor a b → Mor b c → Mor a c
  id_comp : {a b : Ob} → (f : Mor a b) → comp (idMor a) f = f
  comp_id : {a b : Ob} → (f : Mor a b) → comp f (idMor b) = f
  comp_assoc : {a b c d : Ob} → (f : Mor a b) → (g : Mor b c) → (h : Mor c d) →
    comp (comp f g) h = comp f (comp g h)

/-- The same category in the form used for nerves. -/
def SmallCatData.toBundled {Ob : Type u} (C : SmallCatData Ob) :
    Homotopy.NerveRealization.SmallCatData.{u} where
  Obj := Ob
  Hom := C.Mor
  id := C.idMor
  comp := C.comp
  id_comp := C.id_comp
  comp_id := C.comp_id
  comp_assoc := C.comp_assoc

/-- The nerve: n-simplices are composable chains of n morphisms, each starting where the one
    before ends. -/
noncomputable def nerveSimplices (Ob : Type u) (C : SmallCatData Ob) : Nat → Type u :=
  (Homotopy.NerveRealization.nerve C.toBundled).obj

/-- The nerve is a simplicial set. -/
noncomputable def nerveData {Ob : Type u} (C : SmallCatData Ob) :
    SimplicialData (nerveSimplices Ob C) where
  face := (Homotopy.NerveRealization.nerve C.toBundled).face
  degen := (Homotopy.NerveRealization.nerve C.toBundled).degen
  identities := Homotopy.NerveRealization.nerve_identities C.toBundled

/-- The 2-simplex of two composable morphisms. -/
def nervePair {Ob : Type u} (C : SmallCatData Ob) {a b c : Ob} (f : C.Mor a b) (g : C.Mor b c) :
    nerveSimplices Ob C 2 := ⟨a, b, f, c, g, ⟨⟩⟩

/-- Its inner face is the composite. -/
theorem nervePair_face_one {Ob : Type u} (C : SmallCatData Ob) {a b c : Ob} (f : C.Mor a b)
    (g : C.Mor b c) :
    (nerveData C).face 1 ⟨1, by omega⟩ (nervePair C f g) = ⟨a, c, C.comp f g, ⟨⟩⟩ := rfl

/-- Theorem 28: Identity composition path in nerve. -/
noncomputable def nerve_id_comp_path {Ob : Type u} (C : SmallCatData Ob) (a b : Ob) (f : C.Mor a b) :
    Path (C.comp (C.idMor a) f) f :=
  Path.mk [Step.mk _ _ (C.id_comp f)] (C.id_comp f)

/-- Theorem 29: Composition identity path in nerve. -/
noncomputable def nerve_comp_id_path {Ob : Type u} (C : SmallCatData Ob) (a b : Ob) (f : C.Mor a b) :
    Path (C.comp f (C.idMor b)) f :=
  Path.mk [Step.mk _ _ (C.comp_id f)] (C.comp_id f)

/-- Theorem 30: Associativity path in nerve. -/
noncomputable def nerve_assoc_path {Ob : Type u} (C : SmallCatData Ob)
    {a b c d : Ob} (f : C.Mor a b) (g : C.Mor b c) (h : C.Mor c d) :
    Path (C.comp (C.comp f g) h) (C.comp f (C.comp g h)) :=
  Path.mk [Step.mk _ _ (C.comp_assoc f g h)] (C.comp_assoc f g h)

/-- Theorem 31: Pentagon coherence for nerve associator (it's trivially coherent
    since all equalities in Prop are proof-irrelevant). -/
theorem nerve_pentagon_coherence {Ob : Type u} (C : SmallCatData Ob)
    {a b c d e : Ob} (f : C.Mor a b) (g : C.Mor b c)
    (h : C.Mor c d) (k : C.Mor d e)
    (p1 p2 : C.comp (C.comp (C.comp f g) h) k =
             C.comp f (C.comp g (C.comp h k))) :
    p1 = p2 := by
  rfl

/-- Theorem 32: Left and right unit compose to give associator path. -/
noncomputable def nerve_triangle_path {Ob : Type u} (C : SmallCatData Ob)
    {a b c : Ob} (f : C.Mor a b) (g : C.Mor b c) :
    Path (C.comp (C.comp f (C.idMor b)) g)
         (C.comp f g) :=
  Path.congrArg (fun x => C.comp x g) (nerve_comp_id_path C a b f)

/-! ## Section 17: Dold-Kan Correspondence Structure -/

/-- An element of a simplicial abelian group is normalized if all its faces except d_0 vanish. -/
def IsNormalized {A : Nat → Type u} (M : MooreComplexData A) : (n : Nat) → A n → Prop
  | 0, _ => True
  | n + 1, x => ∀ i : Fin (n + 2), i ≠ 0 → M.simpl.face n i x = (M.abGrp n).zero

/-- A chain complex B as the normalized chain complex of a simplicial abelian group A.  This is
    the object part of the Dold-Kan correspondence: `inverse` embeds B in A with the normalized
    elements as image, and `normalize` is the projection of A along the degenerate elements.
    The two are inverse to each other only on normalized elements.  The equivalence between the
    categories of simplicial abelian groups and of chain complexes is not stated here. -/
structure DoldKanData (A : Nat → Type u) (B : Nat → Type u) where
  /-- The simplicial abelian group. -/
  moore : MooreComplexData A
  chain : ChainComplexData B
  /-- The projection onto the normalized complex. -/
  normalize : (n : Nat) → A n → B n
  /-- The inclusion of the normalized complex. -/
  inverse : (n : Nat) → B n → A n
  /-- Both are additive. -/
  normalize_add : (n : Nat) → (moore.abGrp n).IsAdditive (chain.abGrp n) (normalize n)
  inverse_add : (n : Nat) → (chain.abGrp n).IsAdditive (moore.abGrp n) (inverse n)
  /-- The projection kills degenerate elements. -/
  normalize_degen : (n : Nat) → (j : Fin (n + 1)) → (x : A n) →
    normalize (n + 1) (moore.simpl.degen n j x) = (chain.abGrp (n + 1)).zero
  /-- The inclusion has normalized values. -/
  inverse_normalized : (n : Nat) → (x : B n) → IsNormalized moore n (inverse n x)
  /-- The differential of B is d_0. -/
  inverse_differential : (n : Nat) → (x : B (n + 1)) →
    inverse n (chain.differential n x) = moore.simpl.face n 0 (inverse (n + 1) x)
  /-- Projection after inclusion is the identity. -/
  roundtrip_NGam : (n : Nat) → (x : B n) →
    normalize n (inverse n x) = x
  /-- Inclusion after projection is the identity on normalized elements. -/
  roundtrip_GamN : (n : Nat) → (x : A n) → IsNormalized moore n x →
    inverse n (normalize n x) = x

/-- The simplicial abelian group of a `DoldKanData`. -/
def DoldKanData.simpl {A B : Nat → Type u} (DK : DoldKanData A B) : SimplicialData A :=
  DK.moore.simpl

/-- The chain complex with the group `G` in degree 0 and nothing else. -/
def concentratedComplex {G : Type u} (H : AbGroupStr G) :
    ChainComplexData (fun n => match n with | 0 => G | _ + 1 => PUnit.{u + 1}) where
  abGrp := fun n => match n with
    | 0 => H
    | _ + 1 => ⟨⟨⟩, fun _ _ => ⟨⟩, fun _ => ⟨⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun _ _ _ => rfl, fun _ _ => rfl⟩
  differential := fun n _ => match n with
    | 0 => H.zero
    | _ + 1 => ⟨⟩
  differential_add := fun n => match n with
    | 0 => fun _ _ => (H.add_zero H.zero).symm
    | _ + 1 => fun _ _ => rfl
  boundary_sq := fun n _ => match n with
    | 0 => rfl
    | _ + 1 => rfl

/-- The normalized complex of a constant simplicial abelian group is concentrated in degree
0. -/
def constantDoldKan {G : Type u} (H : AbGroupStr G) :
    DoldKanData (fun _ => G) (fun n => match n with | 0 => G | _ + 1 => PUnit.{u + 1}) where
  moore := .constant H
  chain := concentratedComplex H
  normalize := fun n x => match n with
    | 0 => x
    | _ + 1 => ⟨⟩
  inverse := fun n x => match n, x with
    | 0, x => x
    | _ + 1, _ => H.zero
  normalize_add := fun n => match n with
    | 0 => fun _ _ => rfl
    | _ + 1 => fun _ _ => rfl
  inverse_add := fun n => match n with
    | 0 => fun _ _ => rfl
    | _ + 1 => fun _ _ => (H.add_zero H.zero).symm
  normalize_degen := fun _ _ _ => rfl
  inverse_normalized := fun n x => match n with
    | 0 => trivial
    | _ + 1 => fun _ _ => rfl
  inverse_differential := fun n x => match n with
    | 0 => rfl
    | _ + 1 => rfl
  roundtrip_NGam := fun n x => match n with
    | 0 => rfl
    | _ + 1 => rfl
  roundtrip_GamN := fun n x hx => match n with
    | 0 => rfl
    | _ + 1 => (hx 1 (by simp)).symm

/-- `roundtrip_GamN` fails for elements that are not normalized: in the constant simplicial
group a nonzero element of degree 1 is not normalized. -/
theorem constantDoldKan_roundtrip {G : Type u} (H : AbGroupStr G) (x : G) (hx : x ≠ H.zero) :
    (constantDoldKan H).inverse 1 ((constantDoldKan H).normalize 1 x) ≠ x := fun h => hx h.symm

/-- Theorem 33: N ∘ Gam roundtrip as Path. -/
noncomputable def doldkan_NGam_path {A B : Nat → Type u}
    (DK : DoldKanData A B) (n : Nat) (x : B n) :
    Path (DK.normalize n (DK.inverse n x)) x :=
  Path.mk [Step.mk _ _ (DK.roundtrip_NGam n x)] (DK.roundtrip_NGam n x)

/-- Theorem 34: Gam ∘ N roundtrip as Path, for a normalized element. -/
noncomputable def doldkan_GamN_path {A B : Nat → Type u}
    (DK : DoldKanData A B) (n : Nat) (x : A n) (hx : IsNormalized DK.moore n x) :
    Path (DK.inverse n (DK.normalize n x)) x :=
  Path.mk [Step.mk _ _ (DK.roundtrip_GamN n x hx)] (DK.roundtrip_GamN n x hx)

/-- Theorem 35: Full roundtrip N ∘ Gam ∘ N = N via trans of paths. -/
noncomputable def doldkan_full_roundtrip {A B : Nat → Type u}
    (DK : DoldKanData A B) (n : Nat) (x : A n) :
    Path (DK.normalize n (DK.inverse n (DK.normalize n x)))
         (DK.normalize n x) :=
  doldkan_NGam_path DK n (DK.normalize n x)

/-- Theorem 36: Alternative path via congrArg, for a normalized element. -/
noncomputable def doldkan_roundtrip_congrArg {A B : Nat → Type u}
    (DK : DoldKanData A B) (n : Nat) (x : A n) (hx : IsNormalized DK.moore n x) :
    Path (DK.normalize n (DK.inverse n (DK.normalize n x)))
         (DK.normalize n x) :=
  Path.congrArg (DK.normalize n) (doldkan_GamN_path DK n x hx)

/-- Theorem 37: The two roundtrip paths have the same toEq. -/
theorem doldkan_roundtrip_eq {A B : Nat → Type u}
    (DK : DoldKanData A B) (n : Nat) (x : A n) (hx : IsNormalized DK.moore n x) :
    Path.toEq (doldkan_full_roundtrip DK n x) =
    Path.toEq (doldkan_roundtrip_congrArg DK n x hx) := by
  simp

/-! ## Section 18: Simplicial Homotopy Groups -/

/-- Based simplicial set: a simplicial set with a chosen basepoint. -/
structure BasedSimplicialData (A : Nat → Type u) extends SimplicialData A where
  basepoint : (n : Nat) → A n
  /-- Basepoint is compatible with face maps. -/
  face_base : (n : Nat) → (i : Fin (n + 2)) → face n i (basepoint (n + 1)) = basepoint n
  /-- Basepoint is compatible with degeneracy maps. -/
  degen_base : (n : Nat) → (j : Fin (n + 1)) → degen n j (basepoint n) = basepoint (n + 1)

/-- Theorem 38: Face of basepoint path. -/
noncomputable def face_basepoint_path {A : Nat → Type u} (BS : BasedSimplicialData A)
    (n : Nat) (i : Fin (n + 2)) :
    Path (BS.face n i (BS.basepoint (n + 1))) (BS.basepoint n) :=
  Path.mk [Step.mk _ _ (BS.face_base n i)] (BS.face_base n i)

/-- Theorem 39: Degen of basepoint path. -/
noncomputable def degen_basepoint_path {A : Nat → Type u} (BS : BasedSimplicialData A)
    (n : Nat) (j : Fin (n + 1)) :
    Path (BS.degen n j (BS.basepoint n)) (BS.basepoint (n + 1)) :=
  Path.mk [Step.mk _ _ (BS.degen_base n j)] (BS.degen_base n j)

/-- Theorem 40: Face then degen on basepoint gives basepoint path. -/
noncomputable def face_degen_basepoint_path {A : Nat → Type u} (BS : BasedSimplicialData A)
    (n : Nat) (i : Fin (n + 3)) (j : Fin (n + 2)) :
    Path (BS.face (n + 1) i (BS.degen (n + 1) j (BS.basepoint (n + 1))))
         (BS.face (n + 1) i (BS.basepoint (n + 2))) :=
  Path.congrArg (BS.face (n + 1) i) (degen_basepoint_path BS (n + 1) j)

/-- Theorem 41: Composing face-base and degen-base paths. -/
noncomputable def basepoint_face_degen_roundtrip {A : Nat → Type u} (BS : BasedSimplicialData A)
    (n : Nat) (j : Fin (n + 1)) :
    Path (BS.face n j.castSucc (BS.degen n j (BS.basepoint n)))
         (BS.basepoint n) :=
  Path.trans
    (Path.congrArg (BS.face n j.castSucc) (degen_basepoint_path BS n j))
    (face_basepoint_path BS n j.castSucc)

/-! ## Section 19: Augmented Simplicial Objects -/

/-- An augmented simplicial object has an extra level (-1). -/
structure AugmentedSimplicialData (A : Nat → Type u) (A_neg1 : Type u) where
  simpl : SimplicialData A
  /-- Augmentation map ε : A_0 → A_{-1}. -/
  augmentation : A 0 → A_neg1
  /-- Augmentation is compatible: ε ∘ d_0 = ε ∘ d_1. -/
  aug_compat : (x : A 1) →
    augmentation (simpl.face 0 0 x) = augmentation (simpl.face 0 1 x)

/-- Theorem 42: Augmentation compatibility as Path. -/
noncomputable def augmentation_compat_path {A : Nat → Type u} {A_neg1 : Type u}
    (Aug : AugmentedSimplicialData A A_neg1) (x : A 1) :
    Path (Aug.augmentation (Aug.simpl.face 0 0 x))
         (Aug.augmentation (Aug.simpl.face 0 1 x)) :=
  Path.mk [Step.mk _ _ (Aug.aug_compat x)] (Aug.aug_compat x)

/-- Theorem 43: Augmentation compatibility composed with congrArg. -/
noncomputable def augmentation_compat_functorial {A : Nat → Type u} {A_neg1 B : Type u}
    (Aug : AugmentedSimplicialData A A_neg1)
    (f : A_neg1 → B) (x : A 1) :
    Path (f (Aug.augmentation (Aug.simpl.face 0 0 x)))
         (f (Aug.augmentation (Aug.simpl.face 0 1 x))) :=
  Path.congrArg f (augmentation_compat_path Aug x)

/-! ## Section 20: Extra Degeneracy and Contractibility -/

/-- Extra degeneracy: a contraction of an augmented simplicial set onto its augmentation, by maps
    s_{-1} in all degrees that satisfy the simplicial identities with index -1. -/
structure ExtraDegeneracyData (A : Nat → Type u) (A_neg1 : Type u)
    (Aug : AugmentedSimplicialData A A_neg1) where
  /-- Extra degeneracy s_{-1} : A_{-1} → A_0. -/
  extraDegen : A_neg1 → A 0
  /-- Extra degeneracy s_{-1} : A_n → A_{n+1}. -/
  extra : (n : Nat) → A n → A (n + 1)
  /-- ε ∘ s_{-1} = id. -/
  aug_extra : (x : A_neg1) → Aug.augmentation (extraDegen x) = x
  /-- d_0 ∘ s_{-1} = id. -/
  face_extra : (n : Nat) → (x : A n) → Aug.simpl.face n 0 (extra n x) = x
  /-- d_1 ∘ s_{-1} = s_{-1} ∘ ε on A_0. -/
  face_one_extra : (x : A 0) → Aug.simpl.face 0 1 (extra 0 x) = extraDegen (Aug.augmentation x)
  /-- d_{i+1} ∘ s_{-1} = s_{-1} ∘ d_i. -/
  face_succ_extra : (n : Nat) → (i : Fin (n + 2)) → (x : A (n + 1)) →
    Aug.simpl.face (n + 1) i.succ (extra (n + 1) x) = extra n (Aug.simpl.face n i x)
  /-- s_0 ∘ s_{-1} = s_{-1} ∘ s_{-1}. -/
  degen_zero_extra : (n : Nat) → (x : A n) →
    Aug.simpl.degen (n + 1) 0 (extra n x) = extra (n + 1) (extra n x)
  /-- s_{i+1} ∘ s_{-1} = s_{-1} ∘ s_i. -/
  degen_succ_extra : (n : Nat) → (i : Fin (n + 1)) → (x : A n) →
    Aug.simpl.degen (n + 1) i.succ (extra n x) = extra (n + 1) (Aug.simpl.degen n i x)

/-- Lists of vertices over a point. -/
noncomputable def listAugmented (A : Type u) :
    AugmentedSimplicialData (fun n => {xs : List A // xs.length = n + 1}) PUnit.{u + 1} where
  simpl := listSimplicial A
  augmentation := fun _ => ⟨⟩
  aug_compat := fun _ => rfl

/-- A vertex `a` gives an extra degeneracy for lists: put `a` in front. -/
noncomputable def listExtraDegeneracy {A : Type u} (a : A) :
    ExtraDegeneracyData _ _ (listAugmented A) where
  extraDegen := fun _ => ⟨[a], rfl⟩
  extra := fun _ xs => ⟨a :: xs.1, _root_.congrArg (· + 1) xs.2⟩
  aug_extra := fun _ => rfl
  face_extra := fun _ xs => Subtype.ext (faceMap_zero_cons a xs.1)
  face_one_extra := fun xs => Subtype.ext (by
    obtain ⟨xs, hx⟩ := xs
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hx
    rfl)
  face_succ_extra := fun _ i xs => Subtype.ext (faceMap_succ_cons i.val a xs.1)
  degen_zero_extra := fun _ xs => Subtype.ext (degeneracyMap_zero_cons a xs.1)
  degen_succ_extra := fun _ i xs => Subtype.ext (degeneracyMap_succ_cons i.val a xs.1)

/-- With an extra degeneracy every vertex is joined by an edge to one that depends only on its
value in A_{-1}. -/
theorem ExtraDegeneracyData.exists_edge {A : Nat → Type u} {A_neg1 : Type u}
    {Aug : AugmentedSimplicialData A A_neg1} (ED : ExtraDegeneracyData A A_neg1 Aug) (x : A 0) :
    ∃ e : A 1, Aug.simpl.face 0 0 e = x ∧
      Aug.simpl.face 0 1 e = ED.extraDegen (Aug.augmentation x) :=
  ⟨ED.extra 0 x, ED.face_extra 0 x, ED.face_one_extra x⟩

/-- Theorem 44: Extra degeneracy roundtrip as Path. -/
noncomputable def extra_degen_roundtrip_path {A : Nat → Type u} {A_neg1 : Type u}
    {Aug : AugmentedSimplicialData A A_neg1}
    (ED : ExtraDegeneracyData A A_neg1 Aug) (x : A_neg1) :
    Path (Aug.augmentation (ED.extraDegen x)) x :=
  Path.mk [Step.mk _ _ (ED.aug_extra x)] (ED.aug_extra x)

/-- Theorem 45: d_0 ∘ s_{-1} = id as Path. -/
noncomputable def face_extra_roundtrip_path {A : Nat → Type u} {A_neg1 : Type u}
    {Aug : AugmentedSimplicialData A A_neg1}
    (ED : ExtraDegeneracyData A A_neg1 Aug) (n : Nat) (x : A n) :
    Path (Aug.simpl.face n 0 (ED.extra n x)) x :=
  Path.mk [Step.mk _ _ (ED.face_extra n x)] (ED.face_extra n x)

/-- Theorem 46: Augmentation through extra degen via congrArg. -/
noncomputable def extra_degen_aug_congrArg {A : Nat → Type u} {A_neg1 : Type u}
    {Aug : AugmentedSimplicialData A A_neg1}
    (ED : ExtraDegeneracyData A A_neg1 Aug) (f : A_neg1 → A_neg1) (x : A_neg1) :
    Path (f (Aug.augmentation (ED.extraDegen x))) (f x) :=
  Path.congrArg f (extra_degen_roundtrip_path ED x)

/-! ## Section 21: Simplicial Path Algebra -/

/-- Theorem 47: Trans of simplicial face paths is associative. -/
theorem simplicial_face_path_assoc {A : Nat → Type u} (S : SimplicialPathData A)
    (n : Nat) (i j : Fin (n + 3)) (h : i.val < j.val) (x : A (n + 2))
    (p : Path (S.face n ⟨j.val - 1, by omega⟩ (S.face (n + 1) i x))
              (S.face n ⟨j.val - 1, by omega⟩ (S.face (n + 1) i x))) :
    Path.trans (Path.trans (S.face_face_path n i j h x) p)
               (Path.symm (S.face_face_path n i j h x)) =
    Path.trans (S.face_face_path n i j h x)
               (Path.trans p (Path.symm (S.face_face_path n i j h x))) := by
  rw [Path.trans_assoc]

/-- Theorem 48: Face-degen path symm then trans is refl toEq. -/
theorem face_degen_path_cancel {A : Nat → Type u} (S : SimplicialPathData A)
    (n : Nat) (j : Fin (n + 1)) (x : A n) :
    Path.toEq (Path.trans (Path.symm (S.face_degen_path n j x))
                          (S.face_degen_path n j x)) = rfl := by
  simp

/-- Theorem 49: CongrArg distributes over face_face_path trans. -/
theorem congrArg_face_face_trans {A B : Nat → Type u}
    (S : SimplicialPathData A) (f : A 0 → B 0)
    (i j : Fin 3) (h : i.val < j.val) (x : A 2) :
    Path.congrArg f (Path.trans (S.face_face_path 0 i j h x)
                                (Path.symm (S.face_face_path 0 i j h x))) =
    Path.trans (Path.congrArg f (S.face_face_path 0 i j h x))
               (Path.congrArg f (Path.symm (S.face_face_path 0 i j h x))) := by
  rw [Path.congrArg_trans]

/-- Theorem 50: CongrArg commutes with symm on face_degen_path. -/
theorem congrArg_symm_face_degen {A B : Nat → Type u}
    (S : SimplicialPathData A) (f : A 0 → B 0)
    (j : Fin 1) (x : A 0) :
    Path.congrArg f (Path.symm (S.face_degen_path 0 j x)) =
    Path.symm (Path.congrArg f (S.face_degen_path 0 j x)) := by
  rw [Path.congrArg_symm]

/-- Theorem 51: Path symmetry involution on nerve assoc. -/
theorem nerve_assoc_symm_symm {Ob : Type u} (C : SmallCatData Ob)
    {a b c d : Ob} (f : C.Mor a b) (g : C.Mor b c) (h : C.Mor c d) :
    Path.symm (Path.symm (nerve_assoc_path C f g h)) =
    nerve_assoc_path C f g h := by
  rw [Path.symm_symm]

/-- Theorem 52: Trans of nerve id paths gives assoc-like path. -/
noncomputable def nerve_id_comp_trans {Ob : Type u} (C : SmallCatData Ob)
    {a b c : Ob} (f : C.Mor a b) (g : C.Mor b c) :
    Path (C.comp (C.idMor a) (C.comp f g))
         (C.comp f g) :=
  nerve_id_comp_path C a _ (C.comp f g)

/-- Theorem 53: Boundary square path composed via congrArg. -/
noncomputable def boundary_sq_double_congrArg {A B : Nat → Type u}
    (C : ChainComplexData A)
    (f : A 0 → B 0)
    (x : A 2) :
    Path (f (C.differential 0 (C.differential 1 x)))
         (f (C.abGrp 0).zero) :=
  Path.congrArg f (boundary_sq_path C 0 x)

/-- Theorem 54: Dold-Kan roundtrip trans with symm. -/
theorem doldkan_roundtrip_cancel {A B : Nat → Type u}
    (DK : DoldKanData A B) (n : Nat) (x : B n) :
    Path.toEq (Path.trans (doldkan_NGam_path DK n x)
                          (Path.symm (doldkan_NGam_path DK n x))) = rfl := by
  simp

/-- Theorem 55: Homotopy bottom symm-trans cancel. -/
theorem homotopy_bottom_cancel {A B : Nat → Type u}
    {S : SimplicialData A} {T : SimplicialData B}
    {f g : SimplicialMap S T}
    (H : SimplicialHomotopy S T f g)
    (n : Nat) (x : A n) :
    Path.toEq (Path.trans (Path.symm (homotopy_bottom_path H n x))
                          (homotopy_bottom_path H n x)) = rfl := by
  simp

/-- Theorem 56: Kan filler path symm-trans. -/
theorem kan_filler_path_symm_trans {A : Nat → Type u} {S : SimplicialData A}
    {n : Nat} {k : Fin (n + 2)} {horn : HornData A S n k}
    (kf : KanFiller S n k horn) (i : Fin (n + 2)) (h : i ≠ k) :
    Path.toEq (Path.trans (kanFiller_to_path kf i h)
                          (Path.symm (kanFiller_to_path kf i h))) = rfl := by
  simp

/-- Theorem 57: CongrArg composition on doldkan paths. -/
theorem doldkan_congrArg_comp {A B C : Nat → Type u}
    (DK : DoldKanData A B)
    (f : B 0 → C 0) (g : C 0 → C 0) (x : B 0) :
    Path.congrArg (fun y => g (f y)) (doldkan_NGam_path DK 0 x) =
    Path.congrArg g (Path.congrArg f (doldkan_NGam_path DK 0 x)) := by
  rw [Path.congrArg_comp]

/-- Theorem 58: Face basepoint path trans with symm cancels. -/
theorem face_basepoint_cancel {A : Nat → Type u} (BS : BasedSimplicialData A)
    (n : Nat) (i : Fin (n + 2)) :
    Path.toEq (Path.trans (face_basepoint_path BS n i)
                          (Path.symm (face_basepoint_path BS n i))) = rfl := by
  simp

/-- Theorem 59: Augmentation compatibility path has consistent toEq. -/
theorem augmentation_path_toEq {A : Nat → Type u} {A_neg1 : Type u}
    (Aug : AugmentedSimplicialData A A_neg1) (x : A 1) :
    Path.toEq (augmentation_compat_path Aug x) = Aug.aug_compat x := by
  rfl

/-- Theorem 60: Extra degen roundtrip path refl left. -/
theorem extra_degen_refl_left {A : Nat → Type u} {A_neg1 : Type u}
    {Aug : AugmentedSimplicialData A A_neg1}
    (ED : ExtraDegeneracyData A A_neg1 Aug) (x : A_neg1) :
    Path.trans (Path.refl (Aug.augmentation (ED.extraDegen x)))
               (extra_degen_roundtrip_path ED x) =
    extra_degen_roundtrip_path ED x := by
  rw [Path.trans_refl_left]

end SimplicialDeep
end Algebra
end Path
end ComputationalPaths

namespace ComputationalPaths.Path.Algebra.Simplicial

/-! ## Representative simplicial paths -/

@[inline] noncomputable def faceMap_zero_cons_path {A : Type u}
    (x : A) (xs : List A) :=
  ComputationalPaths.Path.Algebra.SimplicialDeep.faceMap_zero_cons_path x xs

theorem faceMap_zero_cons_path_length {A : Type u}
    (x : A) (xs : List A) :
    _root_.ComputationalPaths.Path.length (faceMap_zero_cons_path x xs) = 1 := rfl

@[inline] noncomputable def faceMap_large_path {A : Type u}
    (xs : List A) (i : Nat) (h : i >= xs.length) :=
  ComputationalPaths.Path.Algebra.SimplicialDeep.faceMap_large_path xs i h

theorem faceMap_large_path_length {A : Type u}
    (xs : List A) (i : Nat) (h : i >= xs.length) :
    _root_.ComputationalPaths.Path.length (faceMap_large_path xs i h) = 1 := rfl

@[inline] noncomputable def simplicialMap_compose_face_path {A B C : Nat → Type u}
    {SA : ComputationalPaths.Path.Algebra.SimplicialDeep.SimplicialData A}
    {SB : ComputationalPaths.Path.Algebra.SimplicialDeep.SimplicialData B}
    {SC : ComputationalPaths.Path.Algebra.SimplicialDeep.SimplicialData C}
    (f : ComputationalPaths.Path.Algebra.SimplicialDeep.SimplicialMap SA SB)
    (g : ComputationalPaths.Path.Algebra.SimplicialDeep.SimplicialMap SB SC)
    (n : Nat) (i : Fin (n + 2)) (x : A (n + 1)) :=
  ComputationalPaths.Path.Algebra.SimplicialDeep.simplicialMap_compose_face_path f g n i x

theorem simplicialMap_compose_face_path_length {A B C : Nat → Type u}
    {SA : ComputationalPaths.Path.Algebra.SimplicialDeep.SimplicialData A}
    {SB : ComputationalPaths.Path.Algebra.SimplicialDeep.SimplicialData B}
    {SC : ComputationalPaths.Path.Algebra.SimplicialDeep.SimplicialData C}
    (f : ComputationalPaths.Path.Algebra.SimplicialDeep.SimplicialMap SA SB)
    (g : ComputationalPaths.Path.Algebra.SimplicialDeep.SimplicialMap SB SC)
    (n : Nat) (i : Fin (n + 2)) (x : A (n + 1)) :
    _root_.ComputationalPaths.Path.length (simplicialMap_compose_face_path f g n i x) = 2 := by
  simp [simplicialMap_compose_face_path,
    ComputationalPaths.Path.Algebra.SimplicialDeep.simplicialMap_compose_face_path,
    ComputationalPaths.Path.Algebra.SimplicialDeep.simplicialMap_face_path]

@[inline] noncomputable def kanFiller_face_path {A : Nat → Type u}
    {S : ComputationalPaths.Path.Algebra.SimplicialDeep.SimplicialData A}
    {n : Nat} {k : Fin (n + 2)}
    {horn : ComputationalPaths.Path.Algebra.SimplicialDeep.HornData A S n k}
    (kf1 kf2 : ComputationalPaths.Path.Algebra.SimplicialDeep.KanFiller S n k horn)
    (i : Fin (n + 2)) (h : i ≠ k) :=
  ComputationalPaths.Path.Algebra.SimplicialDeep.kanFiller_face_path kf1 kf2 i h

theorem kanFiller_face_path_length {A : Nat → Type u}
    {S : ComputationalPaths.Path.Algebra.SimplicialDeep.SimplicialData A}
    {n : Nat} {k : Fin (n + 2)}
    {horn : ComputationalPaths.Path.Algebra.SimplicialDeep.HornData A S n k}
    (kf1 kf2 : ComputationalPaths.Path.Algebra.SimplicialDeep.KanFiller S n k horn)
    (i : Fin (n + 2)) (h : i ≠ k) :
    _root_.ComputationalPaths.Path.length (kanFiller_face_path kf1 kf2 i h) = 2 := by
  simp [kanFiller_face_path,
    ComputationalPaths.Path.Algebra.SimplicialDeep.kanFiller_face_path,
    ComputationalPaths.Path.Algebra.SimplicialDeep.kanFiller_to_path]

@[inline] noncomputable def boundary_sq_path {A : Nat → Type u}
    (C : ComputationalPaths.Path.Algebra.SimplicialDeep.ChainComplexData A)
    (n : Nat) (x : A (n + 2)) :=
  ComputationalPaths.Path.Algebra.SimplicialDeep.boundary_sq_path C n x

theorem boundary_sq_path_length {A : Nat → Type u}
    (C : ComputationalPaths.Path.Algebra.SimplicialDeep.ChainComplexData A)
    (n : Nat) (x : A (n + 2)) :
    _root_.ComputationalPaths.Path.length (boundary_sq_path C n x) = 1 := rfl

@[inline] noncomputable def doldkan_roundtrip_congrArg {A B : Nat → Type u}
    (DK : ComputationalPaths.Path.Algebra.SimplicialDeep.DoldKanData A B)
    (n : Nat) (x : A n)
    (hx : ComputationalPaths.Path.Algebra.SimplicialDeep.IsNormalized DK.moore n x) :=
  ComputationalPaths.Path.Algebra.SimplicialDeep.doldkan_roundtrip_congrArg DK n x hx

theorem doldkan_roundtrip_congrArg_length {A B : Nat → Type u}
    (DK : ComputationalPaths.Path.Algebra.SimplicialDeep.DoldKanData A B)
    (n : Nat) (x : A n)
    (hx : ComputationalPaths.Path.Algebra.SimplicialDeep.IsNormalized DK.moore n x) :
    _root_.ComputationalPaths.Path.length (doldkan_roundtrip_congrArg DK n x hx) = 1 := by
  simp [doldkan_roundtrip_congrArg,
    ComputationalPaths.Path.Algebra.SimplicialDeep.doldkan_roundtrip_congrArg,
    ComputationalPaths.Path.Algebra.SimplicialDeep.doldkan_GamN_path]

theorem doldkan_roundtrip_eq {A B : Nat → Type u}
    (DK : ComputationalPaths.Path.Algebra.SimplicialDeep.DoldKanData A B)
    (n : Nat) (x : A n)
    (hx : ComputationalPaths.Path.Algebra.SimplicialDeep.IsNormalized DK.moore n x) :
    _root_.ComputationalPaths.Path.toEq
        (ComputationalPaths.Path.Algebra.SimplicialDeep.doldkan_full_roundtrip DK n x) =
      _root_.ComputationalPaths.Path.toEq
        (ComputationalPaths.Path.Algebra.SimplicialDeep.doldkan_roundtrip_congrArg DK n x hx) :=
  ComputationalPaths.Path.Algebra.SimplicialDeep.doldkan_roundtrip_eq DK n x hx

@[inline] noncomputable def basepoint_face_degen_roundtrip {A : Nat → Type u}
    (BS : ComputationalPaths.Path.Algebra.SimplicialDeep.BasedSimplicialData A)
    (n : Nat) (j : Fin (n + 1)) :=
  ComputationalPaths.Path.Algebra.SimplicialDeep.basepoint_face_degen_roundtrip BS n j

theorem basepoint_face_degen_roundtrip_length {A : Nat → Type u}
    (BS : ComputationalPaths.Path.Algebra.SimplicialDeep.BasedSimplicialData A)
    (n : Nat) (j : Fin (n + 1)) :
    _root_.ComputationalPaths.Path.length (basepoint_face_degen_roundtrip BS n j) = 2 := by
  simp [basepoint_face_degen_roundtrip,
    ComputationalPaths.Path.Algebra.SimplicialDeep.basepoint_face_degen_roundtrip,
    ComputationalPaths.Path.Algebra.SimplicialDeep.degen_basepoint_path,
    ComputationalPaths.Path.Algebra.SimplicialDeep.face_basepoint_path]

@[inline] noncomputable def extra_degen_aug_congrArg {A : Nat → Type u} {A_neg1 : Type u}
    {Aug : ComputationalPaths.Path.Algebra.SimplicialDeep.AugmentedSimplicialData A A_neg1}
    (ED : ComputationalPaths.Path.Algebra.SimplicialDeep.ExtraDegeneracyData A A_neg1 Aug)
    (f : A_neg1 → A_neg1) (x : A_neg1) :=
  ComputationalPaths.Path.Algebra.SimplicialDeep.extra_degen_aug_congrArg ED f x

theorem extra_degen_aug_congrArg_length {A : Nat → Type u} {A_neg1 : Type u}
    {Aug : ComputationalPaths.Path.Algebra.SimplicialDeep.AugmentedSimplicialData A A_neg1}
    (ED : ComputationalPaths.Path.Algebra.SimplicialDeep.ExtraDegeneracyData A A_neg1 Aug)
    (f : A_neg1 → A_neg1) (x : A_neg1) :
    _root_.ComputationalPaths.Path.length (extra_degen_aug_congrArg ED f x) = 1 := by
  simp [extra_degen_aug_congrArg,
    ComputationalPaths.Path.Algebra.SimplicialDeep.extra_degen_aug_congrArg,
    ComputationalPaths.Path.Algebra.SimplicialDeep.extra_degen_roundtrip_path]

end ComputationalPaths.Path.Algebra.Simplicial
