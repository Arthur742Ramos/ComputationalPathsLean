/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Tactic.SplitIfs

/-!
# Cubical sets

Cubical sets with faces, degeneracies and connections; the identities between
faces and degeneracies, and for the faces of connections, as `Path`s between the
two sides; open boxes and Kan fillers; cubical spheres. Identities between
connections and degeneracies are not included.

The example is `vertexCubes A`, whose `n`-cells are the functions
`{0,1}^n → A`:

1. **Faces and degeneracies** fix a coordinate of a vertex, or forget one.
2. **Connections** replace two neighbouring coordinates by their minimum
   (`conn_meet`) or maximum (`conn_join`).
3. **Kan condition**: every open box has a filler (`vertexCubesKan`).
4. **Triangulation**: an `n`-cube has a simplex on the vertices
   `0 ≤ e₁ ≤ e₁ + e₂ ≤ ⋯` (`vertexCubesTriangulation`). The triangulation
   functor on all cubical sets, the left adjoint of the cubical singular
   functor, is not constructed.

## Key Results

| Definition/Theorem        | Description                                    |
|--------------------------|------------------------------------------------|
| `CubicalSetData`         | Faces, degeneracies, connections               |
| `CubicalIdentities`      | The faces of connections                       |
| `OpenBox` / `BoxFiller`  | Cubical Kan condition                          |
| `CubicalKanComplex`      | Cubical sets with all fillers                  |
| `CubicalSphereHomotopy`  | Homotopies of cubical spheres                  |
| `vertexCubes`            | Functions on the vertices of the cube          |
| `vertexCubesKan`         | It is a Kan complex                            |
| `vertexCubes_lower_ne_upper` | The two faces of an edge can differ        |
| `meet_wrong_face`        | `conn_meet` has no identity law at the lower face |

## References

- Kan, "Abstract homotopy. I"
- Jardine, "Cubical homotopy theory: a beginning"
- Buchholtz-Morehouse, "Varieties of cubical sets"
- Grandis-Mauri, "Cubical sets and their site"
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace CubicalSets

universe u

/-! ## The Cube Category -/

/-- A cube dimension. -/
structure CubeDim where
  dim : Nat
  deriving DecidableEq

/-- Face direction: lower (0) or upper (1). -/
inductive FaceDir where
  | lower : FaceDir
  | upper : FaceDir
  deriving DecidableEq

/-- Graded cubical data: a type for each dimension. -/
structure CubeGraded (C : Type u) where
  cells : Nat → Type u

/-! ## Cubical Set Structure -/

/-- Face map data: for each dimension n, direction ε, and index i, a map
    from n-cubes to (n-1)-cubes. -/
structure FaceMapData (C : Type u) where
  graded : CubeGraded C
  face : (n : Nat) → (i : Fin (n + 1)) → FaceDir → (graded.cells (n + 1) → graded.cells n)

/-- Degeneracy map data: for each dimension n and index i, a map
    from n-cubes to (n+1)-cubes. -/
structure DegeneracyData (C : Type u) extends FaceMapData C where
  degen : (n : Nat) → (i : Fin (n + 1)) → (graded.cells n → graded.cells (n + 1))

/-- Connection data: meet and join.  They replace the neighbouring coordinates `i` and
`i + 1` by their minimum or maximum, so they are defined on cells of dimension at least
one. -/
structure ConnectionData (C : Type u) extends DegeneracyData C where
  conn_meet : (n : Nat) → (i : Fin (n + 1)) → (graded.cells (n + 1) → graded.cells (n + 2))
  conn_join : (n : Nat) → (i : Fin (n + 1)) → (graded.cells (n + 1) → graded.cells (n + 2))

/-- Full cubical set data. -/
structure CubicalSetData (C : Type u) extends ConnectionData C where
  /-- Path witness: face-face commutation `δᵢᵉ δⱼ₊₁ᵈ = δⱼᵈ δᵢᵉ` for `i ≤ j`. -/
  face_face_comm : ∀ (n : Nat) (i j : Fin (n + 1)) (_ : i.val ≤ j.val)
    (ε δ_dir : FaceDir) (x : graded.cells (n + 2)),
    Path
      (face n i ε (face (n + 1) j.succ δ_dir x))
      (face n j δ_dir (face (n + 1) i.castSucc ε x))
  /-- Path witness: degeneracy-face cancellation -/
  degen_face_cancel : ∀ (n : Nat) (i : Fin (n + 1)) (ε : FaceDir)
    (x : graded.cells n),
    Path
      (face n i ε (degen n i x)) x
  /-- A face below the degenerate direction: `δᵢ σⱼ₊₁ = σⱼ δᵢ` for `i ≤ j`. -/
  face_degen_lt : ∀ (n : Nat) (i j : Fin (n + 1)) (_ : i.val ≤ j.val)
    (ε : FaceDir) (x : graded.cells (n + 1)),
    Path
      (face (n + 1) i.castSucc ε (degen (n + 1) j.succ x))
      (degen n j (face n i ε x))
  /-- A face above the degenerate direction: `δᵢ₊₁ σⱼ = σⱼ δᵢ` for `j ≤ i`. -/
  face_degen_gt : ∀ (n : Nat) (i j : Fin (n + 1)) (_ : j.val ≤ i.val)
    (ε : FaceDir) (x : graded.cells (n + 1)),
    Path
      (face (n + 1) i.succ ε (degen (n + 1) j.castSucc x))
      (degen n j (face n i ε x))
  /-- Degeneracies commute: `σᵢ σⱼ = σⱼ₊₁ σᵢ` for `i ≤ j`. -/
  degen_degen : ∀ (n : Nat) (i j : Fin (n + 1)) (_ : i.val ≤ j.val)
    (x : graded.cells n),
    Path
      (degen (n + 1) i.castSucc (degen n j x))
      (degen (n + 1) j.succ (degen n i x))

/-! ## Cubical Identities -/

/-- The cubical identities as a structure with all Path witnesses. -/
structure CubicalIdentities (C : Type u) extends CubicalSetData C where
  /-- The minimum with one is the identity: `δᵢ¹ γᵢ = id`. -/
  face_conn_meet_id : ∀ (n : Nat) (i : Fin (n + 1)) (x : graded.cells (n + 1)),
    Path (face (n + 1) i.castSucc FaceDir.upper (conn_meet n i x)) x
  /-- The minimum with zero is zero: `δᵢ⁰ γᵢ = σᵢ δᵢ⁰`. -/
  face_conn_meet_degen : ∀ (n : Nat) (i : Fin (n + 1)) (x : graded.cells (n + 1)),
    Path (face (n + 1) i.castSucc FaceDir.lower (conn_meet n i x))
      (degen n i (face n i FaceDir.lower x))
  /-- The maximum with zero is the identity. -/
  face_conn_join_id : ∀ (n : Nat) (i : Fin (n + 1)) (x : graded.cells (n + 1)),
    Path (face (n + 1) i.castSucc FaceDir.lower (conn_join n i x)) x
  /-- The maximum with one is one. -/
  face_conn_join_degen : ∀ (n : Nat) (i : Fin (n + 1)) (x : graded.cells (n + 1)),
    Path (face (n + 1) i.castSucc FaceDir.upper (conn_join n i x))
      (degen n i (face n i FaceDir.upper x))
  /-- The same four laws at the other coordinate of the merged pair. -/
  face_succ_conn_meet_id : ∀ (n : Nat) (i : Fin (n + 1)) (x : graded.cells (n + 1)),
    Path (face (n + 1) i.succ FaceDir.upper (conn_meet n i x)) x
  face_succ_conn_meet_degen : ∀ (n : Nat) (i : Fin (n + 1))
    (x : graded.cells (n + 1)),
    Path (face (n + 1) i.succ FaceDir.lower (conn_meet n i x))
      (degen n i (face n i FaceDir.lower x))
  face_succ_conn_join_id : ∀ (n : Nat) (i : Fin (n + 1)) (x : graded.cells (n + 1)),
    Path (face (n + 1) i.succ FaceDir.lower (conn_join n i x)) x
  face_succ_conn_join_degen : ∀ (n : Nat) (i : Fin (n + 1))
    (x : graded.cells (n + 1)),
    Path (face (n + 1) i.succ FaceDir.upper (conn_join n i x))
      (degen n i (face n i FaceDir.upper x))
  /-- A face below the merged pair commutes with the connection. -/
  face_conn_meet_lt : ∀ (n : Nat) (i j : Fin (n + 1)) (_ : i.val ≤ j.val)
    (ε : FaceDir) (x : graded.cells (n + 2)),
    Path (face (n + 2) i.castSucc.castSucc ε (conn_meet (n + 1) j.succ x))
      (conn_meet n j (face (n + 1) i.castSucc ε x))
  face_conn_join_lt : ∀ (n : Nat) (i j : Fin (n + 1)) (_ : i.val ≤ j.val)
    (ε : FaceDir) (x : graded.cells (n + 2)),
    Path (face (n + 2) i.castSucc.castSucc ε (conn_join (n + 1) j.succ x))
      (conn_join n j (face (n + 1) i.castSucc ε x))
  /-- A face above the merged pair commutes with the connection. -/
  face_conn_meet_gt : ∀ (n : Nat) (i j : Fin (n + 1)) (_ : j.val ≤ i.val)
    (ε : FaceDir) (x : graded.cells (n + 2)),
    Path (face (n + 2) i.succ.succ ε (conn_meet (n + 1) j.castSucc x))
      (conn_meet n j (face (n + 1) i.succ ε x))
  face_conn_join_gt : ∀ (n : Nat) (i j : Fin (n + 1)) (_ : j.val ≤ i.val)
    (ε : FaceDir) (x : graded.cells (n + 2)),
    Path (face (n + 2) i.succ.succ ε (conn_join (n + 1) j.castSucc x))
      (conn_join n j (face (n + 1) i.succ ε x))

/-! ## Open Boxes and Kan Fillers -/

/-- An open box in dimension `n + 2` with the `i`-th face in direction `ε` removed.  The
value of `faces` at the removed face is not used. -/
structure OpenBox (C : Type u) (csd : CubicalSetData C) (n : Nat)
    (i : Fin (n + 2)) (ε : FaceDir) where
  /-- The faces of the box. -/
  faces : (j : Fin (n + 2)) → (δ_dir : FaceDir) → csd.graded.cells (n + 1)
  /-- Compatibility: two faces of the box agree on their common face. -/
  compat : ∀ (j k : Fin (n + 1)) (δ₁ δ₂ : FaceDir), j.val ≤ k.val →
    (k.succ, δ₂) ≠ (i, ε) → (j.castSucc, δ₁) ≠ (i, ε) →
    Path (csd.face n j δ₁ (faces k.succ δ₂)) (csd.face n k δ₂ (faces j.castSucc δ₁))

/-- A box filler: a cube whose faces match the open box. -/
structure BoxFiller (C : Type u) (csd : CubicalSetData C) (n : Nat)
    (i : Fin (n + 2)) (ε : FaceDir) (box : OpenBox C csd n i ε) where
  filler : csd.graded.cells (n + 2)
  /-- Each face of the filler except the removed one matches the box. -/
  boundary_match : ∀ (j : Fin (n + 2)) (δ_dir : FaceDir), (j, δ_dir) ≠ (i, ε) →
    Path
      (csd.face (n + 1) j δ_dir filler) (box.faces j δ_dir)

/-- A cubical Kan complex: all open boxes have fillers.  Boxes of dimension one always do,
by a degeneracy. -/
structure CubicalKanComplex (C : Type u) extends CubicalSetData C where
  kan_fill : ∀ (n : Nat) (i : Fin (n + 2)) (ε : FaceDir)
    (box : OpenBox C toCubicalSetData n i ε),
    BoxFiller C toCubicalSetData n i ε box

/-! ## Cubical Homotopy Groups -/

/-- The iterated degeneracy of a vertex. -/
def constCell {C : Type u} (csd : CubicalSetData C) (basepoint : csd.graded.cells 0) :
    (n : Nat) → csd.graded.cells n
  | 0 => basepoint
  | n + 1 => csd.degen n 0 (constCell csd basepoint n)

/-- A cubical n-sphere: an n-cube whose entire boundary is degenerate. -/
structure CubicalSphere (C : Type u) (csd : CubicalSetData C) (n : Nat)
    (basepoint : csd.graded.cells 0) where
  cell : csd.graded.cells n
  /-- All faces are degenerate from the basepoint. -/
  boundary_trivial : ∀ (m : Nat) (h : n = m + 1) (i : Fin (m + 1)) (ε : FaceDir),
    Path (csd.face m i ε (h ▸ cell)) (constCell csd basepoint m)

/-- A homotopy between cubical spheres: an `(n+1)`-cube with the two spheres as
its faces in the first direction, and all other faces constant. -/
structure CubicalSphereHomotopy (C : Type u) (csd : CubicalSetData C) (n : Nat)
    (basepoint : csd.graded.cells 0)
    (s₁ s₂ : CubicalSphere C csd n basepoint) where
  homotopy_cell : csd.graded.cells (n + 1)
  source_face : Path
    (csd.face n ⟨0, Nat.zero_lt_succ n⟩ FaceDir.lower homotopy_cell) s₁.cell
  target_face : Path
    (csd.face n ⟨0, Nat.zero_lt_succ n⟩ FaceDir.upper homotopy_cell) s₂.cell
  other_faces : ∀ (i : Fin (n + 1)), i.val ≠ 0 → ∀ (ε : FaceDir),
    Path (csd.face n i ε homotopy_cell) (constCell csd basepoint n)

/-! ## Triangulation -/

/-- Simplicial graded data for comparison. -/
structure SimplexGraded (S : Type u) where
  simplices : Nat → Type u
  /-- The face opposite to the first vertex. -/
  faceFirst : (n : Nat) → simplices (n + 1) → simplices n
  /-- The face opposite to the last vertex. -/
  faceLast : (n : Nat) → simplices (n + 1) → simplices n

/-- Triangulation data: `triang` sends a cube to its simplex `0 ≤ e₁ ≤ e₁ + e₂ ≤ ⋯`. -/
structure TriangulationData (C S : Type u) where
  source : FaceMapData C
  target : SimplexGraded S
  triang : (n : Nat) → source.graded.cells n → target.simplices n
  /-- Leaving out the vertex zero gives the simplex of the first upper face. -/
  face_first : ∀ (n : Nat) (x : source.graded.cells (n + 1)),
    Path (target.faceFirst n (triang (n + 1) x))
      (triang n (source.face n 0 FaceDir.upper x))
  /-- Leaving out the last vertex gives the simplex of the last lower face. -/
  face_last : ∀ (n : Nat) (x : source.graded.cells (n + 1)),
    Path (target.faceLast n (triang (n + 1) x))
      (triang n (source.face n (Fin.last n) FaceDir.lower x))

/-! ## Connection Coherence -/

/-- Associativity of minimum and maximum: applying a connection twice at `i` is applying it
at `i` and then at `i + 1`. -/
structure ConnectionCoherence (C : Type u) extends ConnectionData C where
  meet_assoc : ∀ (n : Nat) (i : Fin (n + 1)) (x : graded.cells (n + 1)),
    Path (conn_meet (n + 1) i.castSucc (conn_meet n i x))
      (conn_meet (n + 1) i.succ (conn_meet n i x))
  join_assoc : ∀ (n : Nat) (i : Fin (n + 1)) (x : graded.cells (n + 1)),
    Path (conn_join (n + 1) i.castSucc (conn_join n i x))
      (conn_join (n + 1) i.succ (conn_join n i x))

/-! ## Cubical Set Morphisms -/

/-- A morphism of cubical sets: a family of maps commuting with face/degen. -/
structure CubicalMorphism (C : Type u) (src tgt : CubicalSetData C) where
  map : (n : Nat) → src.graded.cells n → tgt.graded.cells n
  face_comm : ∀ (n : Nat) (i : Fin (n + 1)) (ε : FaceDir) (x : src.graded.cells (n + 1)),
    Path
      (tgt.face n i ε (map (n + 1) x))
      (map n (src.face n i ε x))
  degen_comm : ∀ (n : Nat) (i : Fin (n + 1)) (x : src.graded.cells n),
    Path
      (tgt.degen n i (map n x))
      (map (n + 1) (src.degen n i x))

/-- Identity cubical morphism. -/
noncomputable def CubicalMorphism.id (C : Type u) (csd : CubicalSetData C) :
    CubicalMorphism C csd csd :=
  { map := fun _ x => x
    face_comm := fun _ _ _ _ => Path.refl _
    degen_comm := fun _ _ _ => Path.refl _ }

/-! ## Functions on the vertices of the cube -/

/-- Insert the value `a` at position `i`. -/
def insertAt {n : Nat} (i : Nat) (a : Bool) (v : Fin n → Bool) (k : Fin (n + 1)) : Bool :=
  if h : k.val < i ∧ k.val < n then v ⟨k.val, h.2⟩
  else if h : i < k.val then v ⟨k.val - 1, by omega⟩ else a

/-- Remove position `i`. -/
def removeAt {n : Nat} (i : Nat) (v : Fin (n + 1) → Bool) (k : Fin n) : Bool :=
  if k.val < i then v k.castSucc else v k.succ

/-- Combine positions `i` and `i + 1` with `op`. -/
def combineAt {n : Nat} (op : Bool → Bool → Bool) (i : Nat) (v : Fin (n + 2) → Bool)
    (k : Fin (n + 1)) : Bool :=
  if k.val < i then v k.castSucc
  else if k.val = i then op (v k.castSucc) (v k.succ) else v k.succ

/-- The value of a coordinate on a face. -/
def FaceDir.toBool : FaceDir → Bool
  | .lower => false
  | .upper => true

theorem removeAt_insertAt {n : Nat} (i : Fin (n + 1)) (a : Bool) (v : Fin n → Bool) :
    removeAt i.val (insertAt i.val a v) = v := by
  funext k
  simp only [removeAt, insertAt, Fin.val_castSucc, Fin.val_succ]
  split <;> split <;> first | rfl | (split <;> first | rfl | omega) | omega

theorem insertAt_insertAt {n : Nat} (i j : Fin (n + 1)) (h : i.val ≤ j.val) (a b : Bool)
    (v : Fin n → Bool) :
    insertAt j.succ.val b (insertAt i.val a v) =
      insertAt i.castSucc.val a (insertAt j.val b v) := by
  funext k
  have hj := j.isLt
  have hk := k.isLt
  simp only [insertAt, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | rfl | omega

theorem combineAt_insertAt {n : Nat} (op : Bool → Bool → Bool) (i : Fin (n + 1)) (a : Bool)
    (v : Fin (n + 1) → Bool) (k : Fin (n + 1)) :
    combineAt op i.val (insertAt i.castSucc.val a v) k =
      if k.val = i.val then op a (v k) else v k := by
  have hk := k.isLt
  simp only [combineAt, insertAt, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | rfl | omega

theorem combineAt_insertAt_succ {n : Nat} (op : Bool → Bool → Bool)
    (i : Fin (n + 1)) (a : Bool) (v : Fin (n + 1) → Bool) (k : Fin (n + 1)) :
    combineAt op i.val (insertAt i.succ.val a v) k =
      if k.val = i.val then op (v k) a else v k := by
  have hk := k.isLt
  simp only [combineAt, insertAt, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | rfl | omega

theorem removeAt_insertAt_lt {n : Nat} (i j : Fin (n + 1)) (h : i.val ≤ j.val)
    (a : Bool) (v : Fin (n + 1) → Bool) :
    removeAt j.succ.val (insertAt i.castSucc.val a v) =
      insertAt i.val a (removeAt j.val v) := by
  funext k
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  simp only [removeAt, insertAt, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first
    | rfl | omega | (refine _root_.congrArg v (Fin.ext ?_); simp; omega)

theorem removeAt_insertAt_gt {n : Nat} (i j : Fin (n + 1)) (h : j.val ≤ i.val)
    (a : Bool) (v : Fin (n + 1) → Bool) :
    removeAt j.castSucc.val (insertAt i.succ.val a v) =
      insertAt i.val a (removeAt j.val v) := by
  funext k
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  simp only [removeAt, insertAt, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first
    | rfl | omega | (refine _root_.congrArg v (Fin.ext ?_); simp; omega)

theorem removeAt_removeAt {n : Nat} (i j : Fin (n + 1)) (h : i.val ≤ j.val)
    (v : Fin (n + 2) → Bool) :
    removeAt j.val (removeAt i.castSucc.val v) =
      removeAt i.val (removeAt j.succ.val v) := by
  funext k
  have hk := k.isLt
  simp only [removeAt, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | rfl | omega

theorem combineAt_insertAt_lt {n : Nat} (op : Bool → Bool → Bool)
    (i j : Fin (n + 1)) (h : i.val ≤ j.val) (a : Bool) (v : Fin (n + 2) → Bool) :
    combineAt op j.succ.val (insertAt i.castSucc.castSucc.val a v) =
      insertAt i.castSucc.val a (combineAt op j.val v) := by
  funext k
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  simp only [combineAt, insertAt, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first
    | rfl | omega
    | (refine _root_.congrArg v (Fin.ext ?_); simp; omega)
    | (congr 1 <;> exact _root_.congrArg v (Fin.ext (by simp <;> omega)))

theorem combineAt_insertAt_gt {n : Nat} (op : Bool → Bool → Bool)
    (i j : Fin (n + 1)) (h : j.val ≤ i.val) (a : Bool) (v : Fin (n + 2) → Bool) :
    combineAt op j.castSucc.val (insertAt i.succ.succ.val a v) =
      insertAt i.succ.val a (combineAt op j.val v) := by
  funext k
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  simp only [combineAt, insertAt, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first
    | rfl | omega
    | (refine _root_.congrArg v (Fin.ext ?_); simp; omega)

theorem combineAt_assoc {n : Nat} (op : Bool → Bool → Bool)
    (hop : ∀ a b c, op (op a b) c = op a (op b c)) (i : Fin (n + 1))
    (v : Fin (n + 3) → Bool) :
    combineAt op i.val (combineAt op i.castSucc.val v) =
      combineAt op i.val (combineAt op i.succ.val v) := by
  funext k
  simp only [combineAt, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | rfl | omega | exact hop _ _ _

/-- The cubical set whose `n`-cells are the functions `{0,1}^n → A`. -/
noncomputable def vertexCubes (A : Type) : CubicalIdentities A where
  graded := ⟨fun n => (Fin n → Bool) → A⟩
  face := fun _ i ε x v => x (insertAt i.val ε.toBool v)
  degen := fun _ i x v => x (removeAt i.val v)
  conn_meet := fun _ i x v => x (combineAt (· && ·) i.val v)
  conn_join := fun _ i x v => x (combineAt (· || ·) i.val v)
  face_face_comm := fun _ i j h ε δ x => Path.stepChain (by
    funext v
    exact _root_.congrArg x (insertAt_insertAt i j h ε.toBool δ.toBool v))
  degen_face_cancel := fun _ i ε x => Path.stepChain (by
    funext v
    exact _root_.congrArg x (removeAt_insertAt i ε.toBool v))
  face_degen_lt := fun _ i j h ε x => Path.stepChain (by
    funext v
    exact _root_.congrArg x (removeAt_insertAt_lt i j h ε.toBool v))
  face_degen_gt := fun _ i j h ε x => Path.stepChain (by
    funext v
    exact _root_.congrArg x (removeAt_insertAt_gt i j h ε.toBool v))
  degen_degen := fun _ i j h x => Path.stepChain (by
    funext v
    exact _root_.congrArg x (removeAt_removeAt i j h v))
  face_conn_meet_id := fun _ i x => Path.stepChain (by
    funext v
    refine _root_.congrArg x (funext fun k => ?_)
    rw [combineAt_insertAt]
    split <;> simp [FaceDir.toBool])
  face_conn_meet_degen := fun _ i x => Path.stepChain (by
    funext v
    refine _root_.congrArg x (funext fun k => ?_)
    rw [combineAt_insertAt]
    simp only [insertAt, removeAt, FaceDir.toBool]
    split_ifs <;> first | rfl | omega | (refine _root_.congrArg v (Fin.ext ?_); simp; omega))
  face_conn_join_id := fun _ i x => Path.stepChain (by
    funext v
    refine _root_.congrArg x (funext fun k => ?_)
    rw [combineAt_insertAt]
    split <;> simp [FaceDir.toBool])
  face_conn_join_degen := fun _ i x => Path.stepChain (by
    funext v
    refine _root_.congrArg x (funext fun k => ?_)
    rw [combineAt_insertAt]
    simp only [insertAt, removeAt, FaceDir.toBool]
    split_ifs <;> first | rfl | omega | (refine _root_.congrArg v (Fin.ext ?_); simp; omega))
  face_succ_conn_meet_id := fun _ i x => Path.stepChain (by
    funext v
    refine _root_.congrArg x (funext fun k => ?_)
    rw [combineAt_insertAt_succ]
    split <;> simp [FaceDir.toBool])
  face_succ_conn_meet_degen := fun _ i x => Path.stepChain (by
    funext v
    refine _root_.congrArg x (funext fun k => ?_)
    rw [combineAt_insertAt_succ]
    simp only [insertAt, removeAt, FaceDir.toBool, Bool.and_false]
    split_ifs <;> first | rfl | omega | (refine _root_.congrArg v (Fin.ext ?_); simp; omega))
  face_succ_conn_join_id := fun _ i x => Path.stepChain (by
    funext v
    refine _root_.congrArg x (funext fun k => ?_)
    rw [combineAt_insertAt_succ]
    split <;> simp [FaceDir.toBool])
  face_succ_conn_join_degen := fun _ i x => Path.stepChain (by
    funext v
    refine _root_.congrArg x (funext fun k => ?_)
    rw [combineAt_insertAt_succ]
    simp only [insertAt, removeAt, FaceDir.toBool, Bool.or_true]
    split_ifs <;> first | rfl | omega | (refine _root_.congrArg v (Fin.ext ?_); simp; omega))
  face_conn_meet_lt := fun _ i j h ε x => Path.stepChain (by
    funext v
    exact _root_.congrArg x (combineAt_insertAt_lt _ i j h ε.toBool v))
  face_conn_join_lt := fun _ i j h ε x => Path.stepChain (by
    funext v
    exact _root_.congrArg x (combineAt_insertAt_lt _ i j h ε.toBool v))
  face_conn_meet_gt := fun _ i j h ε x => Path.stepChain (by
    funext v
    exact _root_.congrArg x (combineAt_insertAt_gt _ i j h ε.toBool v))
  face_conn_join_gt := fun _ i j h ε x => Path.stepChain (by
    funext v
    exact _root_.congrArg x (combineAt_insertAt_gt _ i j h ε.toBool v))

/-! ## Fillers for vertex cubes -/

/-- On a vertex of the face `j`, the value of a box on the face `j₀` through the
same vertex agrees with its value on the face `j`. -/
theorem box_faces_agree {A : Type} {n : Nat} {i : Fin (n + 2)} {ε : FaceDir}
    (box : OpenBox A (vertexCubes A).toCubicalSetData n i ε)
    (j₀ j : Fin (n + 2)) (hj₀ : j₀ ≠ i) (δ : FaceDir) (hj : (j, δ) ≠ (i, ε))
    (w : Fin (n + 1) → Bool) (δ₀ : FaceDir)
    (hδ₀ : insertAt j.val δ.toBool w j₀ = δ₀.toBool) :
    (box.faces j₀ δ₀ : (Fin (n + 1) → Bool) → A)
        (removeAt j₀.val (insertAt j.val δ.toBool w)) =
      (box.faces j δ : (Fin (n + 1) → Bool) → A) w := by
  have hne : (j₀, δ₀) ≠ (i, ε) := fun h => hj₀ (Prod.mk.inj h).1
  rcases Nat.lt_trichotomy j₀.val j.val with hlt | heq | hgt
  · obtain ⟨a, rfl⟩ : ∃ a : Fin (n + 1), a.castSucc = j₀ :=
      ⟨⟨j₀.val, by omega⟩, rfl⟩
    obtain ⟨b, rfl⟩ : ∃ b : Fin (n + 1), b.succ = j :=
      ⟨⟨j.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
    simp only [Fin.val_castSucc, Fin.val_succ] at hlt
    have hab : a.val ≤ b.val := by omega
    have c := _root_.congrFun (box.compat a b δ₀ δ hab hj hne).toEq
      (removeAt a.val w)
    change (box.faces b.succ δ : (Fin (n + 1) → Bool) → A)
        (insertAt a.val δ₀.toBool (removeAt a.val w)) =
      (box.faces a.castSucc δ₀ : (Fin (n + 1) → Bool) → A)
        (insertAt b.val δ.toBool (removeAt a.val w)) at c
    have e₁ : insertAt a.val δ₀.toBool (removeAt a.val w) = w := by
      rw [← hδ₀]
      funext k
      have hk := k.isLt
      simp only [insertAt, removeAt, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> first
        | rfl | omega | (refine _root_.congrArg w (Fin.ext ?_); simp <;> omega)
    have e₂ : removeAt a.castSucc.val (insertAt b.succ.val δ.toBool w) =
        insertAt b.val δ.toBool (removeAt a.val w) :=
      removeAt_insertAt_gt b a hab δ.toBool w
    rw [e₂, ← c, e₁]
  · obtain rfl : j₀ = j := Fin.ext heq
    have hδ : δ₀ = δ := by
      have : insertAt j₀.val δ.toBool w j₀ = δ.toBool := by
        simp only [insertAt]
        split_ifs <;> first | rfl | omega
      rw [this] at hδ₀
      cases δ <;> cases δ₀ <;> first | rfl | exact absurd hδ₀ (by decide)
    subst hδ
    rw [removeAt_insertAt]
  · obtain ⟨a, rfl⟩ : ∃ a : Fin (n + 1), a.castSucc = j :=
      ⟨⟨j.val, by omega⟩, rfl⟩
    obtain ⟨b, rfl⟩ : ∃ b : Fin (n + 1), b.succ = j₀ :=
      ⟨⟨j₀.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
    simp only [Fin.val_castSucc, Fin.val_succ] at hgt
    have hab : a.val ≤ b.val := by omega
    have c := _root_.congrFun (box.compat a b δ δ₀ hab hne hj).toEq
      (removeAt b.val w)
    change (box.faces b.succ δ₀ : (Fin (n + 1) → Bool) → A)
        (insertAt a.val δ.toBool (removeAt b.val w)) =
      (box.faces a.castSucc δ : (Fin (n + 1) → Bool) → A)
        (insertAt b.val δ₀.toBool (removeAt b.val w)) at c
    have e₁ : insertAt b.val δ₀.toBool (removeAt b.val w) = w := by
      rw [← hδ₀]
      funext k
      have hk := k.isLt
      simp only [insertAt, removeAt, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> first
        | rfl | omega | (refine _root_.congrArg w (Fin.ext ?_); simp <;> omega)
    have e₂ : removeAt b.succ.val (insertAt a.castSucc.val δ.toBool w) =
        insertAt a.val δ.toBool (removeAt b.val w) :=
      removeAt_insertAt_lt a b hab δ.toBool w
    rw [e₂, c, e₁]

/-- The face direction with a given coordinate value. -/
def FaceDir.ofBool : Bool → FaceDir
  | false => .lower
  | true => .upper

theorem FaceDir.toBool_ofBool (b : Bool) : (FaceDir.ofBool b).toBool = b := by
  cases b <;> rfl

/-- A direction other than the missing one. -/
def otherDirection {n : Nat} (i : Fin (n + 2)) : Fin (n + 2) :=
  if i = 0 then 1 else 0

theorem otherDirection_ne {n : Nat} (i : Fin (n + 2)) : otherDirection i ≠ i := by
  unfold otherDirection
  split
  next h =>
    subst h
    exact fun k => absurd (_root_.congrArg Fin.val k) (by simp)
  next h => exact fun k => h k.symm

/-- `vertexCubes A` is a Kan complex. A box has dimension at least two, so every
vertex lies on a face in a direction other than the missing one, and the filler
takes its value there. -/
noncomputable def vertexCubesKan (A : Type) : CubicalKanComplex A where
  toCubicalSetData := (vertexCubes A).toCubicalSetData
  kan_fill := fun _ i _ box =>
    { filler := fun v =>
        (box.faces (otherDirection i) (FaceDir.ofBool (v (otherDirection i))) :
          _ → A) (removeAt (otherDirection i).val v)
      boundary_match := fun j δ h => Path.stepChain (by
        funext w
        exact box_faces_agree box (otherDirection i) j (otherDirection_ne i) δ h w
          _ (FaceDir.toBool_ofBool _).symm) }

/-! ## Triangulation of vertex cubes -/

/-- The vertex `e₁ + ⋯ + e_k` of the `n`-cube. -/
def simplexVertex (n : Nat) (k : Fin (n + 1)) (j : Fin n) : Bool :=
  decide (j.val < k.val)

/-- Simplices labelled by their vertices. -/
def vertexSimplices (A : Type) : SimplexGraded A where
  simplices := fun n => Fin (n + 1) → A
  faceFirst := fun _ s k => s k.succ
  faceLast := fun _ s k => s k.castSucc

/-- Restricting a vertex cube to the vertices `0 ≤ e₁ ≤ e₁ + e₂ ≤ ⋯`. -/
noncomputable def vertexCubesTriangulation (A : Type) : TriangulationData A A where
  source := (vertexCubes A).toFaceMapData
  target := vertexSimplices A
  triang := fun n x k => (x : (Fin n → Bool) → A) (simplexVertex n k)
  face_first := fun n x => Path.stepChain (by
    funext k
    refine _root_.congrArg (x : (Fin (n + 1) → Bool) → A) (funext fun j => ?_)
    have hj := j.isLt
    by_cases h : 0 < j.val
    · simp [simplexVertex, insertAt, h]
      omega
    · have h0 : j.val = 0 := by omega
      simp [simplexVertex, insertAt, FaceDir.toBool, h0])
  face_last := fun n x => Path.stepChain (by
    funext k
    refine _root_.congrArg (x : (Fin (n + 1) → Bool) → A) (funext fun j => ?_)
    have hj := j.isLt
    have hk := k.isLt
    simp only [simplexVertex, insertAt, FaceDir.toBool, Fin.val_castSucc,
      Fin.val_last]
    split_ifs <;> simp <;> omega)

/-- The connections of `vertexCubes A` are associative. -/
noncomputable def vertexCubes_coherence (A : Type) : ConnectionCoherence A where
  toConnectionData := (vertexCubes A).toConnectionData
  meet_assoc := fun _ i x => Path.stepChain (by
    funext v
    exact _root_.congrArg x (combineAt_assoc _ Bool.and_assoc i v))
  join_assoc := fun _ i x => Path.stepChain (by
    funext v
    exact _root_.congrArg x (combineAt_assoc _ Bool.or_assoc i v))

/-- The edge from `false` to `true` in `vertexCubes Bool`. -/
def boolEdge : (vertexCubes Bool).graded.cells 1 := fun v : Fin 1 → Bool => v 0

/-- The two faces of this edge are different. -/
theorem vertexCubes_lower_ne_upper :
    (vertexCubes Bool).face 0 0 .lower boolEdge ≠
      (vertexCubes Bool).face 0 0 .upper boolEdge := by
  intro h
  have h' : false = true := congrFun h (Fin.elim0 : Fin 0 → Bool)
  exact absurd h' (by decide)

/-- The lower face of a minimum is not the identity, so `face_conn_meet_id` needs the upper
face. -/
theorem meet_wrong_face :
    (vertexCubes Bool).face 1 0 .lower ((vertexCubes Bool).conn_meet 0 0 boolEdge) ≠
      boolEdge := by
  intro h
  have h' : false = true := congrFun h (fun _ : Fin 1 => true)
  exact absurd h' (by decide)

end CubicalSets
end Homotopy
end Path
end ComputationalPaths
