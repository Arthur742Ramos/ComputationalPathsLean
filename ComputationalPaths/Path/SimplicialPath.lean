/-
# Simplicial Structure on Computational Paths

This module states simplicial structures on indexed families with the simplicial identities
as computational paths, and defines the notions around them: augmented and truncated
objects, simplicial maps, homotopies by prism maps, and coskeletal objects.

A `SimplicialPath` is a simplicial set in the sense of
`ComputationalPaths.Path.Homotopy.SimplicialSet`, where the identities are stated once as
equalities: `SimplicialPath.toSSet` and `SimplicialPath.ofIdentities` go back and forth.

## Key Results

- `SimplicialPath`: faces, degeneracies and the simplicial identities as paths
- `simplicialPath`: the constant simplicial set on the loops at a point
- `nerveSimplicialPath`: the nerve of the category with one object and the loops at a point
  as morphisms; `nerve_inner_face` says that its inner face composes
- `indiscrete`: the simplicial set whose `n`-simplices are lists of `n + 1` points
- `SimplicialHomotopy`: homotopies by prism maps
- `indiscreteHomotopy`: any two maps into an indiscrete simplicial set are homotopic
- `homotopy_into_constant`: homotopic maps into a constant simplicial set are equal
- `IsCoskeletal`: every compatible boundary above level `k` has exactly one filler
- `constant_is_1_coskeletal`, `constant_not_0_coskeletal`, `indiscrete_is_0_coskeletal`

## References

- May, "Simplicial objects in algebraic topology"
- Friedman, "An elementary illustrated introduction to simplicial sets"
- de Queiroz et al., "Propositional equality, identity types, and direct computational paths"
-/

import ComputationalPaths.Path.Homotopy.SimplicialSet
import Batteries.Tactic.Alias

namespace ComputationalPaths
namespace Path

open Homotopy.KanComplex (SSetData SimplicialIdentities)
open Homotopy.NerveRealization (SmallCatData nerve nerve_identities)

universe u v

/-! ## Simplicial data -/

/-- A simplicial structure on an indexed family.  A simplex in `X n` has `n + 1` vertices, so
there are `n + 2` faces `X (n + 1) → X n` and `n + 1` degeneracies `X n → X (n + 1)`. -/
structure SimplicialPath (X : Nat → Type u) where
  /-- Face maps. -/
  face : (n : Nat) → Fin (n + 2) → X (n + 1) → X n
  /-- Degeneracy maps. -/
  degeneracy : (n : Nat) → Fin (n + 1) → X n → X (n + 1)
  /-- `d_i d_j = d_{j-1} d_i` for `i < j`. -/
  face_face :
    ∀ (n : Nat) (i j : Fin (n + 3)) (_h : i.val < j.val) (x : X (n + 2)),
      Path (face n ⟨i.val, by omega⟩ (face (n + 1) j x))
        (face n ⟨j.val - 1, by omega⟩ (face (n + 1) i x))
  /-- `s_i s_j = s_{j+1} s_i` for `i ≤ j`. -/
  degeneracy_degeneracy :
    ∀ (n : Nat) (i j : Fin (n + 1)) (_h : i.val ≤ j.val) (x : X n),
      Path (degeneracy (n + 1) ⟨i.val, by omega⟩ (degeneracy n j x))
        (degeneracy (n + 1) ⟨j.val + 1, by omega⟩ (degeneracy n i x))
  /-- `d_i s_i = 1`. -/
  face_degeneracy :
    ∀ (n : Nat) (i : Fin (n + 1)) (x : X n),
      Path (face n ⟨i.val, by omega⟩ (degeneracy n i x)) x
  /-- `d_{i+1} s_i = 1`. -/
  face_degeneracy_succ :
    ∀ (n : Nat) (i : Fin (n + 1)) (x : X n),
      Path (face n ⟨i.val + 1, by omega⟩ (degeneracy n i x)) x
  /-- `d_i s_j = s_{j-1} d_i` for `i < j`. -/
  face_degeneracy_lt :
    ∀ (n : Nat) (i j : Fin (n + 2)) (_h : i.val < j.val) (x : X (n + 1)),
      Path (face (n + 1) ⟨i.val, by omega⟩ (degeneracy (n + 1) j x))
        (degeneracy n ⟨j.val - 1, by omega⟩ (face n i x))
  /-- `d_i s_j = s_j d_{i-1}` for `i > j + 1`. -/
  face_degeneracy_gt :
    ∀ (n : Nat) (i : Fin (n + 3)) (j : Fin (n + 1)) (_h : j.val + 1 < i.val) (x : X (n + 1)),
      Path (face (n + 1) i (degeneracy (n + 1) ⟨j.val, by omega⟩ x))
        (degeneracy n j (face n ⟨i.val - 1, by omega⟩ x))

namespace SimplicialPath

/-- The underlying faces and degeneracies. -/
def toSSet {X : Nat → Type u} (S : SimplicialPath X) : SSetData.{u} where
  obj := X
  face := S.face
  degen := S.degeneracy

/-- They satisfy the simplicial identities. -/
theorem toSSet_identities {X : Nat → Type u} (S : SimplicialPath X) :
    SimplicialIdentities S.toSSet where
  face_face := fun n i j h x => (S.face_face n i j h x).toEq
  face_degen_self := fun n i x => (S.face_degeneracy n i x).toEq
  face_degen_succ := fun n i x => (S.face_degeneracy_succ n i x).toEq
  face_degen_lt := fun n i j h x => (S.face_degeneracy_lt n i j h x).toEq
  face_degen_gt := fun n i j h x => (S.face_degeneracy_gt n i j h x).toEq
  degen_degen := fun n i j h x => (S.degeneracy_degeneracy n i j h x).toEq

/-- A simplicial set, with each identity as a path of one step. -/
noncomputable def ofIdentities (S : SSetData.{u}) (h : SimplicialIdentities S) :
    SimplicialPath S.obj where
  face := S.face
  degeneracy := S.degen
  face_face := fun n i j hij x => Path.stepChain (h.face_face n i j hij x)
  degeneracy_degeneracy := fun n i j hij x => Path.stepChain (h.degen_degen n i j hij x)
  face_degeneracy := fun n i x => Path.stepChain (h.face_degen_self n i x)
  face_degeneracy_succ := fun n i x => Path.stepChain (h.face_degen_succ n i x)
  face_degeneracy_lt := fun n i j hij x => Path.stepChain (h.face_degen_lt n i j hij x)
  face_degeneracy_gt := fun n i j hij x => Path.stepChain (h.face_degen_gt n i j hij x)

theorem toSSet_ofIdentities (S : SSetData.{u}) (h : SimplicialIdentities S) :
    (ofIdentities S h).toSSet = S := rfl

/-- The simplicial identities exclude `d₀ d₁ = d₁ d₀`: it fails in the standard 2-simplex. -/
theorem stdSimplex_faces_not_commute :
    ∃ x, (ofIdentities _ (Homotopy.NerveRealization.stdSimplex_identities 2)).face 0
          ⟨0, by decide⟩ ((ofIdentities _
            (Homotopy.NerveRealization.stdSimplex_identities 2)).face 1 ⟨1, by decide⟩ x) ≠
        (ofIdentities _ (Homotopy.NerveRealization.stdSimplex_identities 2)).face 0
          ⟨1, by decide⟩ ((ofIdentities _
            (Homotopy.NerveRealization.stdSimplex_identities 2)).face 1 ⟨0, by decide⟩ x) :=
  ⟨Homotopy.NerveRealization.topTriangle,
    Homotopy.NerveRealization.stdSimplex_faces_not_commute⟩

end SimplicialPath

/-! ## Simplicial paths -/

/-- Constant family of loop paths at a basepoint. -/
noncomputable def pathSimplices (A : Type u) (a : A) : Nat → Type u :=
  fun _ => Path a a

/-- The constant simplicial structure on the loops: all faces and degeneracies are the
identity. -/
noncomputable def simplicialPath (A : Type u) (a : A) :
    SimplicialPath (pathSimplices A a) where
  face := fun _ _ x => x
  degeneracy := fun _ _ x => x
  face_face := fun _ _ _ _ x => Path.refl x
  degeneracy_degeneracy := fun _ _ _ _ x => Path.refl x
  face_degeneracy := fun _ _ x => Path.refl x
  face_degeneracy_succ := fun _ _ x => Path.refl x
  face_degeneracy_lt := fun _ _ _ _ x => Path.refl x
  face_degeneracy_gt := fun _ _ _ _ x => Path.refl x

/-- The indiscrete simplicial set on `P`: an `n`-simplex is any list of `n + 1` points, faces
leave out a point and degeneracies repeat one. -/
noncomputable def indiscrete (P : Type u) : SimplicialPath (fun n => Fin (n + 1) → P) where
  face := fun n i x a => x ⟨if a.val < i.val then a.val else a.val + 1, by split <;> omega⟩
  degeneracy := fun n i x a => x ⟨if a.val ≤ i.val then a.val else a.val - 1, by split <;> omega⟩
  face_face := fun n i j h x => Path.stepChain (funext fun a => _root_.congrArg x (Fin.ext (by
    dsimp only; (repeat' split) <;> omega)))
  degeneracy_degeneracy := fun n i j h x =>
    Path.stepChain (funext fun a => _root_.congrArg x (Fin.ext (by
      dsimp only; (repeat' split) <;> omega)))
  face_degeneracy := fun n i x => Path.stepChain (funext fun a => _root_.congrArg x (Fin.ext (by
    dsimp only; (repeat' split) <;> omega)))
  face_degeneracy_succ := fun n i x =>
    Path.stepChain (funext fun a => _root_.congrArg x (Fin.ext (by
      dsimp only; (repeat' split) <;> omega)))
  face_degeneracy_lt := fun n i j h x =>
    Path.stepChain (funext fun a => _root_.congrArg x (Fin.ext (by
      dsimp only; (repeat' split) <;> omega)))
  face_degeneracy_gt := fun n i j h x =>
    Path.stepChain (funext fun a => _root_.congrArg x (Fin.ext (by
      dsimp only; (repeat' split) <;> omega)))

/-! ## Simplicial identities -/

/-- The face-face identity `d_i d_j = d_{j-1} d_i`, for `i < j`, as a path. -/
noncomputable def face_face_path {X : Nat → Type u} (S : SimplicialPath X)
    (n : Nat) (i j : Fin (n + 3)) (h : i.val < j.val) (x : X (n + 2)) :
    Path (S.face n ⟨i.val, by omega⟩ (S.face (n + 1) j x))
         (S.face n ⟨j.val - 1, by omega⟩ (S.face (n + 1) i x)) :=
  S.face_face n i j h x

/-- The degeneracy-degeneracy identity `s_i s_j = s_{j+1} s_i`, for `i ≤ j`, as a path. -/
noncomputable def degeneracy_degeneracy_path {X : Nat → Type u} (S : SimplicialPath X)
    (n : Nat) (i j : Fin (n + 1)) (h : i.val ≤ j.val) (x : X n) :
    Path (S.degeneracy (n + 1) ⟨i.val, by omega⟩ (S.degeneracy n j x))
         (S.degeneracy (n + 1) ⟨j.val + 1, by omega⟩ (S.degeneracy n i x)) :=
  S.degeneracy_degeneracy n i j h x

/-- The identity `d_i s_i = 1` as a path. -/
noncomputable def face_degeneracy_path {X : Nat → Type u} (S : SimplicialPath X)
    (n : Nat) (i : Fin (n + 1)) (x : X n) :
    Path (S.face n ⟨i.val, by omega⟩ (S.degeneracy n i x)) x :=
  S.face_degeneracy n i x

/-! ## Augmented simplicial objects -/

/-- An augmented simplicial path structure includes an augmentation map
from the 0-simplices to a base type. -/
structure AugmentedSimplicialPath (X : Nat → Type u) (B : Type u) extends
    SimplicialPath X where
  /-- Augmentation map. -/
  augmentation : X 0 → B
  /-- The augmentation has the same value on both ends of a 1-simplex: `ε d₁ = ε d₀`. -/
  augmentation_face :
    ∀ (i : Fin 2) (x : X 1),
      Path (augmentation (face 0 i x)) (augmentation (face 0 0 x))

/-- Augmented simplicial structure on the constant path family. -/
noncomputable def augmentedSimplicialPath (A : Type u) (a : A) :
    AugmentedSimplicialPath (pathSimplices A a) (Path a a) where
  toSimplicialPath := simplicialPath A a
  augmentation := fun x => x
  augmentation_face := by
    intro i x
    exact Path.refl x

/-- An augmentation of an indiscrete simplicial set is constant. -/
theorem indiscrete_augmentation_constant {P B : Type u}
    (E : AugmentedSimplicialPath (fun n => Fin (n + 1) → P) B)
    (hE : E.toSimplicialPath = indiscrete P) (x y : Fin 1 → P) :
    E.augmentation x = E.augmentation y := by
  have h := (E.augmentation_face 1 fun a => if a = 0 then x 0 else y 0).toEq
  have h1 : E.face 0 1 (fun a => if a = 0 then x 0 else y 0) = x := by
    rw [hE]
    funext a
    obtain rfl : a = 0 := Fin.ext (by omega)
    rfl
  have h0 : E.face 0 0 (fun a => if a = 0 then x 0 else y 0) = y := by
    rw [hE]
    funext a
    obtain rfl : a = 0 := Fin.ext (by omega)
    rfl
  rwa [h1, h0] at h

/-! ## Truncated simplicial objects -/

/-- A truncated simplicial path structure up to level `n`: the part of a simplicial structure
in the dimensions `0, …, n`. -/
structure TruncatedSimplicialPath {n : Nat} (X : Fin (n + 1) → Type u) where
  /-- Face maps. -/
  face : (k : Nat) → (hk : k + 1 < n + 1) → Fin (k + 2) → X ⟨k + 1, hk⟩ → X ⟨k, by omega⟩
  /-- Degeneracy maps. -/
  degeneracy : (k : Nat) → (hk : k + 1 < n + 1) → Fin (k + 1) → X ⟨k, by omega⟩ → X ⟨k + 1, hk⟩
  /-- `d_i d_j = d_{j-1} d_i` for `i < j`. -/
  face_face :
    ∀ (k : Nat) (hk : k + 2 < n + 1) (i j : Fin (k + 3)) (_h : i.val < j.val) (x : X ⟨k + 2, hk⟩),
      Path (face k (by omega) ⟨i.val, by omega⟩ (face (k + 1) hk j x))
        (face k (by omega) ⟨j.val - 1, by omega⟩ (face (k + 1) hk i x))
  /-- `s_i s_j = s_{j+1} s_i` for `i ≤ j`. -/
  degeneracy_degeneracy :
    ∀ (k : Nat) (hk : k + 2 < n + 1) (i j : Fin (k + 1)) (_h : i.val ≤ j.val)
      (x : X ⟨k, by omega⟩),
      Path (degeneracy (k + 1) hk ⟨i.val, by omega⟩ (degeneracy k (by omega) j x))
        (degeneracy (k + 1) hk ⟨j.val + 1, by omega⟩ (degeneracy k (by omega) i x))
  /-- `d_i s_i = 1`. -/
  face_degeneracy :
    ∀ (k : Nat) (hk : k + 1 < n + 1) (i : Fin (k + 1)) (x : X ⟨k, by omega⟩),
      Path (face k hk ⟨i.val, by omega⟩ (degeneracy k hk i x)) x
  /-- `d_{i+1} s_i = 1`. -/
  face_degeneracy_succ :
    ∀ (k : Nat) (hk : k + 1 < n + 1) (i : Fin (k + 1)) (x : X ⟨k, by omega⟩),
      Path (face k hk ⟨i.val + 1, by omega⟩ (degeneracy k hk i x)) x
  /-- `d_i s_j = s_{j-1} d_i` for `i < j`. -/
  face_degeneracy_lt :
    ∀ (k : Nat) (hk : k + 2 < n + 1) (i j : Fin (k + 2)) (_h : i.val < j.val)
      (x : X ⟨k + 1, by omega⟩),
      Path (face (k + 1) hk ⟨i.val, by omega⟩ (degeneracy (k + 1) hk j x))
        (degeneracy k (by omega) ⟨j.val - 1, by omega⟩ (face k (by omega) i x))
  /-- `d_i s_j = s_j d_{i-1}` for `i > j + 1`. -/
  face_degeneracy_gt :
    ∀ (k : Nat) (hk : k + 2 < n + 1) (i : Fin (k + 3)) (j : Fin (k + 1))
      (_h : j.val + 1 < i.val) (x : X ⟨k + 1, by omega⟩),
      Path (face (k + 1) hk i (degeneracy (k + 1) hk ⟨j.val, by omega⟩ x))
        (degeneracy k (by omega) j (face k (by omega) ⟨i.val - 1, by omega⟩ x))

/-- The truncation of a simplicial structure. -/
def SimplicialPath.truncate {X : Nat → Type u} (S : SimplicialPath X) (n : Nat) :
    TruncatedSimplicialPath (n := n) (fun k => X k.val) where
  face := fun k _ => S.face k
  degeneracy := fun k _ => S.degeneracy k
  face_face := fun k _ => S.face_face k
  degeneracy_degeneracy := fun k _ => S.degeneracy_degeneracy k
  face_degeneracy := fun k _ => S.face_degeneracy k
  face_degeneracy_succ := fun k _ => S.face_degeneracy_succ k
  face_degeneracy_lt := fun k _ => S.face_degeneracy_lt k
  face_degeneracy_gt := fun k _ => S.face_degeneracy_gt k

/-- 0-truncated simplicial object: just a type. -/
noncomputable def trivialTruncated (A : Type u) :
    TruncatedSimplicialPath (n := 0) (fun _ => A) where
  face := fun _ hk => absurd hk (by omega)
  degeneracy := fun _ hk => absurd hk (by omega)
  face_face := fun _ hk => absurd hk (by omega)
  degeneracy_degeneracy := fun _ hk => absurd hk (by omega)
  face_degeneracy := fun _ hk => absurd hk (by omega)
  face_degeneracy_succ := fun _ hk => absurd hk (by omega)
  face_degeneracy_lt := fun _ hk => absurd hk (by omega)
  face_degeneracy_gt := fun _ hk => absurd hk (by omega)

/-! ## Nerve construction -/

/-- The category with one object whose morphisms are the loops at `a`.  Composition of paths
is strictly associative and unital. -/
noncomputable def loopCategory (A : Type u) (a : A) : SmallCatData.{u} where
  Obj := PUnit
  Hom := fun _ _ => Path a a
  id := fun _ => Path.refl a
  comp := fun p q => Path.trans p q
  id_comp := fun p => Path.trans_refl_left p
  comp_id := fun p => Path.trans_refl_right p
  comp_assoc := fun p q r => Path.trans_assoc p q r

/-- The simplices of the nerve of `loopCategory A a`: an `n`-simplex is a list of `n`
composable loops at `a`. -/
noncomputable def nerveSimplices (A : Type u) (a : A) : Nat → Type u :=
  (nerve (loopCategory A a)).obj

/-- The simplicial structure of the nerve: the outer faces drop the first or the last loop,
the inner faces compose neighbours, and the degeneracies insert the empty path. -/
noncomputable def nerveSimplicialPath (A : Type u) (a : A) :
    SimplicialPath (nerveSimplices A a) :=
  SimplicialPath.ofIdentities _ (nerve_identities (loopCategory A a))

/-- The 1-simplex of a loop. -/
noncomputable def nerveLoop {A : Type u} {a : A} (p : Path a a) : nerveSimplices A a 1 :=
  ⟨⟨⟩, ⟨⟩, p, ⟨⟩⟩

/-- The 2-simplex of two loops. -/
noncomputable def nervePair {A : Type u} {a : A} (p q : Path a a) : nerveSimplices A a 2 :=
  ⟨⟨⟩, ⟨⟩, p, ⟨⟩, q, ⟨⟩⟩

/-- The inner face of a pair of loops is their composite. -/
theorem nerve_inner_face {A : Type u} {a : A} (p q : Path a a) :
    (nerveSimplicialPath A a).face 1 ⟨1, by decide⟩ (nervePair p q) =
      nerveLoop (Path.trans p q) := rfl

/-- The outer faces are the two loops. -/
theorem nerve_outer_faces {A : Type u} {a : A} (p q : Path a a) :
    (nerveSimplicialPath A a).face 1 ⟨0, by decide⟩ (nervePair p q) = nerveLoop q ∧
      (nerveSimplicialPath A a).face 1 ⟨2, by decide⟩ (nervePair p q) = nerveLoop p :=
  ⟨rfl, rfl⟩

/-- Different loops give different 1-simplices. -/
theorem nerveLoop_injective {A : Type u} {a : A} {p q : Path a a}
    (h : nerveLoop p = nerveLoop q) : p = q :=
  _root_.congrArg (fun x : nerveSimplices A a 1 =>
    (show Path a a from (show (loopCategory A a).Chain 1 _ from x.2).2.1)) h

/-! ## Simplicial maps -/

/-- A simplicial map between two simplicial path structures. -/
structure SimplicialMap {X : Nat → Type u} {Y : Nat → Type v}
    (S : SimplicialPath X) (T : SimplicialPath Y) where
  /-- The map on each level. -/
  map : (n : Nat) → X n → Y n
  /-- Compatibility with face maps (up to Path). -/
  map_face : ∀ (n : Nat) (i : Fin (n + 2)) (x : X (n + 1)),
    Path (map n (S.face n i x)) (T.face n i (map (n + 1) x))
  /-- Compatibility with degeneracy maps (up to Path). -/
  map_degeneracy : ∀ (n : Nat) (i : Fin (n + 1)) (x : X n),
    Path (map (n + 1) (S.degeneracy n i x)) (T.degeneracy n i (map n x))

/-- The identity simplicial map. -/
noncomputable def SimplicialMap.id {X : Nat → Type u} (S : SimplicialPath X) :
    SimplicialMap S S where
  map := fun _ x => x
  map_face := by
    intro n i x
    exact Path.refl _
  map_degeneracy := by
    intro n i x
    exact Path.refl _

/-- Composition of simplicial maps. -/
noncomputable def SimplicialMap.comp {X Y Z : Nat → Type u}
    {S : SimplicialPath X} {T : SimplicialPath Y} {U : SimplicialPath Z}
    (f : SimplicialMap S T) (g : SimplicialMap T U) :
    SimplicialMap S U where
  map := fun n x => g.map n (f.map n x)
  map_face := by
    intro n i x
    exact Path.trans
      (Path.congrArg (g.map n) (f.map_face n i x))
      (g.map_face n i (f.map (n + 1) x))
  map_degeneracy := by
    intro n i x
    exact Path.trans
      (Path.congrArg (g.map (n + 1)) (f.map_degeneracy n i x))
      (g.map_degeneracy n i (f.map n x))

/-! ## Simplicial homotopy -/

/-- A simplicial homotopy from `f` to `g`, by its prism maps `h_0, …, h_n` on `n`-simplices
(May, Definition 5.1). -/
structure SimplicialHomotopy {X : Nat → Type u} {Y : Nat → Type v}
    {S : SimplicialPath X} {T : SimplicialPath Y}
    (f g : SimplicialMap S T) where
  /-- The prism maps. -/
  homotopy : (n : Nat) → Fin (n + 1) → X n → Y (n + 1)
  /-- `d_0 h_0 = f`. -/
  face_first : ∀ (n : Nat) (x : X n),
    Path (T.face n ⟨0, by omega⟩ (homotopy n ⟨0, by omega⟩ x)) (f.map n x)
  /-- `d_{n+1} h_n = g`. -/
  face_last : ∀ (n : Nat) (x : X n),
    Path (T.face n ⟨n + 1, by omega⟩ (homotopy n ⟨n, by omega⟩ x)) (g.map n x)
  /-- `d_i h_j = h_{j-1} d_i` for `i < j`. -/
  face_lt : ∀ (n : Nat) (i j : Fin (n + 2)) (_h : i.val < j.val) (x : X (n + 1)),
    Path (T.face (n + 1) ⟨i.val, by omega⟩ (homotopy (n + 1) j x))
      (homotopy n ⟨j.val - 1, by omega⟩ (S.face n i x))
  /-- `d_{j+1} h_{j+1} = d_{j+1} h_j`. -/
  face_mid : ∀ (n : Nat) (j : Fin n) (x : X n),
    Path (T.face n ⟨j.val + 1, by omega⟩ (homotopy n ⟨j.val + 1, by omega⟩ x))
      (T.face n ⟨j.val + 1, by omega⟩ (homotopy n ⟨j.val, by omega⟩ x))
  /-- `d_i h_j = h_j d_{i-1}` for `i > j + 1`. -/
  face_gt : ∀ (n : Nat) (i : Fin (n + 3)) (j : Fin (n + 1)) (_h : j.val + 1 < i.val)
      (x : X (n + 1)),
    Path (T.face (n + 1) i (homotopy (n + 1) ⟨j.val, by omega⟩ x))
      (homotopy n j (S.face n ⟨i.val - 1, by omega⟩ x))
  /-- `s_i h_j = h_{j+1} s_i` for `i ≤ j`. -/
  degeneracy_le : ∀ (n : Nat) (i j : Fin (n + 1)) (_h : i.val ≤ j.val) (x : X n),
    Path (T.degeneracy (n + 1) ⟨i.val, by omega⟩ (homotopy n j x))
      (homotopy (n + 1) ⟨j.val + 1, by omega⟩ (S.degeneracy n i x))
  /-- `s_i h_j = h_j s_{i-1}` for `i > j`. -/
  degeneracy_gt : ∀ (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 1)) (_h : j.val < i.val) (x : X n),
    Path (T.degeneracy (n + 1) i (homotopy n j x))
      (homotopy (n + 1) ⟨j.val, by omega⟩ (S.degeneracy n ⟨i.val - 1, by omega⟩ x))

section Homotopies

variable {X : Nat → Type u} {Y : Nat → Type v} {S : SimplicialPath X} {T : SimplicialPath Y}

/-- The trivial homotopy, with the degeneracies as prism maps. -/
noncomputable def SimplicialHomotopy.refl (f : SimplicialMap S T) : SimplicialHomotopy f f where
  homotopy := fun n j x => T.degeneracy n j (f.map n x)
  face_first := fun n x => T.face_degeneracy n ⟨0, by omega⟩ (f.map n x)
  face_last := fun n x => T.face_degeneracy_succ n ⟨n, by omega⟩ (f.map n x)
  face_lt := fun n i j h x => Path.trans (T.face_degeneracy_lt n i j h (f.map (n + 1) x))
    (Path.symm (Path.congrArg (T.degeneracy n _) (f.map_face n i x)))
  face_mid := fun n j x => Path.trans (T.face_degeneracy n ⟨j.val + 1, by omega⟩ (f.map n x))
    (Path.symm (T.face_degeneracy_succ n ⟨j.val, by omega⟩ (f.map n x)))
  face_gt := fun n i j h x => Path.trans (T.face_degeneracy_gt n i j h (f.map (n + 1) x))
    (Path.symm (Path.congrArg (T.degeneracy n _) (f.map_face n _ x)))
  degeneracy_le := fun n i j h x => Path.trans (T.degeneracy_degeneracy n i j h (f.map n x))
    (Path.symm (Path.congrArg (T.degeneracy (n + 1) _) (f.map_degeneracy n i x)))
  degeneracy_gt := fun n i j h x => by
    have p := Path.trans (T.degeneracy_degeneracy n j ⟨i.val - 1, by omega⟩
        (show j.val ≤ i.val - 1 by omega) (f.map n x))
      (Path.stepChain (_root_.congrArg (fun k => T.degeneracy (n + 1) k (T.degeneracy n j (f.map n x)))
        (Fin.ext (show i.val - 1 + 1 = i.val by omega))))
    exact Path.trans (Path.symm p)
      (Path.symm (Path.congrArg (T.degeneracy (n + 1) _) (f.map_degeneracy n _ x)))

/-- A finite sequence of homotopies, each in one of the two directions.  Homotopy of
simplicial maps is neither symmetric nor transitive in general, and this is the equivalence
relation that it generates.  For maps into a Kan complex it is no larger than homotopy; that is
not proved here. -/
inductive HomotopyChain : SimplicialMap S T → SimplicialMap S T → Type (max u v) where
  /-- The empty sequence. -/
  | nil (f : SimplicialMap S T) : HomotopyChain f f
  /-- A homotopy, then a sequence. -/
  | cons {f g k : SimplicialMap S T} :
      SimplicialHomotopy f g → HomotopyChain g k → HomotopyChain f k
  /-- A homotopy in the other direction, then a sequence. -/
  | consRev {f g k : SimplicialMap S T} :
      SimplicialHomotopy g f → HomotopyChain g k → HomotopyChain f k

/-- One sequence of homotopies after another. -/
noncomputable def HomotopyChain.append {f g k : SimplicialMap S T} :
    HomotopyChain f g → HomotopyChain g k → HomotopyChain f k
  | .nil _, c => c
  | .cons h c, c' => .cons h (c.append c')
  | .consRev h c, c' => .consRev h (c.append c')

/-- A sequence of homotopies read backwards. -/
noncomputable def HomotopyChain.reverse {f g : SimplicialMap S T} :
    HomotopyChain f g → HomotopyChain g f
  | .nil f => .nil f
  | .cons h c => c.reverse.append (.consRev h (.nil _))
  | .consRev h c => c.reverse.append (.cons h (.nil _))

/-- A homotopy from `f` to `g` joins `g` to `f` in the equivalence relation generated by
homotopy.  There need not be a homotopy from `g` to `f`. -/
noncomputable def SimplicialHomotopy.symm {f g : SimplicialMap S T}
    (h : SimplicialHomotopy f g) : HomotopyChain g f :=
  .consRev h (.nil f)

/-- Two homotopies in a row join their ends in the equivalence relation generated by
homotopy.  There need not be a single homotopy. -/
noncomputable def SimplicialHomotopy.trans {f g h : SimplicialMap S T}
    (hfg : SimplicialHomotopy f g)
    (hgh : SimplicialHomotopy g h) : HomotopyChain f h :=
  .cons hfg (.cons hgh (.nil h))

/-- Any two maps into an indiscrete simplicial set are homotopic: `h_j x` is the list of the
first `j + 1` vertices of `g x` followed by the vertices of `f x` from place `j` on. -/
noncomputable def indiscreteHomotopy {P : Type v} (f g : SimplicialMap S (indiscrete P)) :
    SimplicialHomotopy f g := by
  have ff : ∀ (n : Nat) (i : Fin (n + 2)) (x : X (n + 1)) (a : Fin (n + 1)),
      f.map n (S.face n i x) a =
        f.map (n + 1) x ⟨if a.val < i.val then a.val else a.val + 1, by split <;> omega⟩ :=
    fun n i x a => _root_.congrFun (f.map_face n i x).toEq a
  have gf : ∀ (n : Nat) (i : Fin (n + 2)) (x : X (n + 1)) (a : Fin (n + 1)),
      g.map n (S.face n i x) a =
        g.map (n + 1) x ⟨if a.val < i.val then a.val else a.val + 1, by split <;> omega⟩ :=
    fun n i x a => _root_.congrFun (g.map_face n i x).toEq a
  have fd : ∀ (n : Nat) (i : Fin (n + 1)) (x : X n) (a : Fin (n + 2)),
      f.map (n + 1) (S.degeneracy n i x) a =
        f.map n x ⟨if a.val ≤ i.val then a.val else a.val - 1, by split <;> omega⟩ :=
    fun n i x a => _root_.congrFun (f.map_degeneracy n i x).toEq a
  have gd : ∀ (n : Nat) (i : Fin (n + 1)) (x : X n) (a : Fin (n + 2)),
      g.map (n + 1) (S.degeneracy n i x) a =
        g.map n x ⟨if a.val ≤ i.val then a.val else a.val - 1, by split <;> omega⟩ :=
    fun n i x a => _root_.congrFun (g.map_degeneracy n i x).toEq a
  exact
  { homotopy := fun n j x a =>
      if h : a.val ≤ j.val then g.map n x ⟨a.val, by omega⟩ else f.map n x ⟨a.val - 1, by omega⟩
    face_first := fun n x => Path.stepChain (funext fun a => by
      dsimp only [indiscrete]
      refine (dif_neg (by split <;> omega)).trans (_root_.congrArg (f.map n x) (Fin.ext ?_))
      dsimp only; split <;> omega)
    face_last := fun n x => Path.stepChain (funext fun a => by
      dsimp only [indiscrete]
      refine (dif_pos (by split <;> omega)).trans (_root_.congrArg (g.map n x) (Fin.ext ?_))
      dsimp only; split <;> omega)
    face_lt := fun n i j h x => Path.stepChain (funext fun a => by
      dsimp only [indiscrete]
      by_cases ha : a.val < i.val
      · simp only [ff, gf, ha, if_true]
        rw [dif_pos (by omega), dif_pos (by omega)]
      · simp only [ff, gf, ha, if_false]
        by_cases hb : a.val + 1 ≤ j.val
        · rw [dif_pos hb, dif_pos (by omega)]
        · rw [dif_neg hb, dif_neg (by omega)]
          exact _root_.congrArg _ (Fin.ext (by dsimp only; split <;> omega)))
    face_mid := fun n j x => Path.stepChain (funext fun a => by
      dsimp only [indiscrete]
      by_cases ha : a.val < j.val + 1
      · simp only [ha, if_true]
        rw [dif_pos (by omega), dif_pos (by omega)]
      · simp only [ha, if_false]
        rw [dif_neg (by omega), dif_neg (by omega)])
    face_gt := fun n i j h x => Path.stepChain (funext fun a => by
      dsimp only [indiscrete]
      by_cases ha : a.val ≤ j.val
      · have hi : a.val < i.val := by omega
        simp only [ff, gf, hi, if_true]
        rw [dif_pos ha, dif_pos ha]
        exact _root_.congrArg _ (Fin.ext (by dsimp only; split <;> omega))
      · refine (dif_neg (by split <;> omega)).trans (Eq.trans ?_ (dif_neg ha).symm)
        refine Eq.trans ?_ (ff n _ x _).symm
        exact _root_.congrArg (f.map (n + 1) x)
          (Fin.ext (by dsimp only; (repeat' split) <;> omega)))
    degeneracy_le := fun n i j h x => Path.stepChain (funext fun a => by
      dsimp only [indiscrete]
      by_cases ha : a.val ≤ j.val + 1
      · rw [dif_pos (by split <;> omega), dif_pos ha, gd]
      · rw [dif_neg (by split <;> omega), dif_neg ha, fd]
        exact _root_.congrArg _ (Fin.ext (by dsimp only; (repeat' split) <;> omega)))
    degeneracy_gt := fun n i j h x => Path.stepChain (funext fun a => by
      dsimp only [indiscrete]
      by_cases ha : a.val ≤ j.val
      · rw [dif_pos (by split <;> omega), dif_pos ha, gd]
        exact _root_.congrArg _ (Fin.ext (by dsimp only; (repeat' split) <;> omega))
      · rw [dif_neg (by split <;> omega), dif_neg ha, fd]
        exact _root_.congrArg _ (Fin.ext (by dsimp only; (repeat' split) <;> omega))) }

/-- Homotopic maps into a constant simplicial set are equal. -/
theorem homotopy_into_constant {A : Type v} {a : A} {f g : SimplicialMap S (simplicialPath A a)}
    (h : SimplicialHomotopy f g) (n : Nat) (x : X n) : f.map n x = g.map n x := by
  have step : ∀ (j : Nat) (hj : j < n + 1),
      h.homotopy n ⟨j, hj⟩ x = h.homotopy n ⟨0, by omega⟩ x := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
        exact fun hj => (h.face_mid n ⟨j, by omega⟩ x).toEq.trans (ih (by omega))
  exact (h.face_first n x).toEq.symm.trans
    ((step n (by omega)).symm.trans (h.face_last n x).toEq)

end Homotopies

/-! ## Coskeletal properties -/

/-- A simplicial path structure is `k`-coskeletal if above level `k` every compatible boundary
of a simplex has exactly one filler. -/
structure IsCoskeletal {X : Nat → Type u} (S : SimplicialPath X)
    (k : Nat) : Prop where
  /-- For `n ≥ k`, the boundary of an `(n + 1)`-simplex has a unique filler. -/
  existsUnique_filler :
    ∀ (n : Nat) (_hn : k ≤ n) (x : Fin (n + 2) → X n),
      (∀ (m : Nat) (hm : n = m + 1) (i j : Fin (m + 3)) (_h : i.val < j.val),
        S.face m ⟨i.val, by omega⟩ (hm ▸ x ⟨j.val, by omega⟩) =
          S.face m ⟨j.val - 1, by omega⟩ (hm ▸ x ⟨i.val, by omega⟩)) →
      ∃ σ : X (n + 1), (∀ i, S.face n i σ = x i) ∧ ∀ τ, (∀ i, S.face n i τ = x i) → τ = σ

/-- In a `k`-coskeletal structure a simplex above level `k` is determined by its faces. -/
theorem IsCoskeletal.face_determines {X : Nat → Type u} {S : SimplicialPath X} {k : Nat}
    (hS : IsCoskeletal S k) (x y : X (k + 1))
    (h : ∀ i, S.face k i x = S.face k i y) : x = y := by
  obtain ⟨σ, -, hσ⟩ := hS.existsUnique_filler k (Nat.le_refl k) (fun i => S.face k i x) (by
    rintro m rfl i j hij
    exact (S.face_face m i j hij x).toEq)
  exact (hσ x fun _ => rfl).trans (hσ y fun i => (h i).symm).symm

/-- In the constant simplicial structure the faces of a 1-simplex determine it.

This is the uniqueness half of being 0-coskeletal, for 1-simplices only.  The other half fails
(`constant_not_0_coskeletal`), but the structure is 1-coskeletal
(`constant_is_1_coskeletal`). -/
theorem constant_faces_determine_edge (A : Type u) (a : A) (x y : pathSimplices A a 1)
    (h : ∀ i, (simplicialPath A a).face 0 i x = (simplicialPath A a).face 0 i y) : x = y :=
  h 0

/-- The constant simplicial structure is 1-coskeletal. -/
theorem constant_is_1_coskeletal (A : Type u) (a : A) :
    IsCoskeletal (simplicialPath A a) 1 where
  existsUnique_filler := fun n hn x hx => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨x 0, fun i => ?_, fun τ h => h 0⟩
    by_cases hi : i.val = 0
    · exact _root_.congrArg x (Fin.ext (by simpa using hi.symm))
    · exact (hx m rfl 0 i (Nat.pos_of_ne_zero hi)).symm

/-- The constant simplicial structure is not 0-coskeletal: two different loops are the ends of
no 1-simplex. -/
theorem constant_not_0_coskeletal (A : Type u) (a : A) :
    ¬ IsCoskeletal (simplicialPath A a) 0 := by
  intro h
  obtain ⟨σ, hσ, -⟩ := h.existsUnique_filler 0 (Nat.le_refl 0)
    (fun i => if i = 0 then Path.refl a else Path.stepChain rfl) (fun m hm => absurd hm (by omega))
  have h0 : σ = Path.refl a := hσ 0
  have h1 : σ = Path.stepChain rfl := hσ 1
  have h2 := _root_.congrArg (fun p : Path a a => p.steps.length) (h0.symm.trans h1)
  exact absurd h2 (by simp [Path.refl, Path.stepChain])

/-- An indiscrete simplicial set is 0-coskeletal. -/
theorem indiscrete_is_0_coskeletal (P : Type u) : IsCoskeletal (indiscrete P) 0 where
  existsUnique_filler := fun n _ x hx => by
    -- the vertex `a` read in the face `i ≠ a`
    let read : (i a : Fin (n + 2)) → i ≠ a → P := fun i a h =>
      x i ⟨if a.val < i.val then a.val else a.val - 1, by
        have : i.val ≠ a.val := fun e => h (Fin.ext e)
        split <;> omega⟩
    have hlt : ∀ (i j a : Fin (n + 2)) (hi : i ≠ a) (hj : j ≠ a), i.val < j.val →
        read i a hi = read j a hj := by
      intro i j a hi hj hij
      have hi' : i.val ≠ a.val := fun e => hi (Fin.ext e)
      have hj' : j.val ≠ a.val := fun e => hj (Fin.ext e)
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have h := _root_.congrFun (hx m rfl i j hij)
        ⟨if a.val < i.val then a.val else if a.val < j.val then a.val - 1 else a.val - 2, by
          (repeat' split) <;> omega⟩
      refine Eq.trans ?_ (h.symm.trans ?_)
      · exact _root_.congrArg (x i) (Fin.ext (by dsimp only; (repeat' split) <;> omega))
      · exact _root_.congrArg (x j) (Fin.ext (by dsimp only; (repeat' split) <;> omega))
    have hread : ∀ (i j a : Fin (n + 2)) (hi : i ≠ a) (hj : j ≠ a),
        read i a hi = read j a hj := by
      intro i j a hi hj
      rcases Nat.lt_trichotomy i.val j.val with h | h | h
      · exact hlt i j a hi hj h
      · obtain rfl : i = j := Fin.ext h
        rfl
      · exact (hlt j i a hj hi h).symm
    let other : Fin (n + 2) → Fin (n + 2) := fun a =>
      if a.val = 0 then ⟨n + 1, by omega⟩ else ⟨0, by omega⟩
    have hother : ∀ a, other a ≠ a := fun a h => by
      have h' := _root_.congrArg Fin.val h
      dsimp only [other] at h'
      split at h' <;> dsimp only at h' <;> omega
    refine ⟨fun a => read (other a) a (hother a), fun i => funext fun b => ?_, fun τ h =>
      funext fun a => ?_⟩
    · let a : Fin (n + 2) := ⟨if b.val < i.val then b.val else b.val + 1, by split <;> omega⟩
      have ha : i ≠ a := fun h => by
        have h' : i.val = if b.val < i.val then b.val else b.val + 1 := _root_.congrArg Fin.val h
        split at h' <;> omega
      refine (hread (other a) i a (hother a) ha).trans ?_
      exact _root_.congrArg (x i) (Fin.ext (by dsimp only [a]; (repeat' split) <;> omega))
    · have ho : (other a).val ≠ a.val := fun e => hother a (Fin.ext e)
      have h1 := _root_.congrFun (h (other a))
        ⟨if a.val < (other a).val then a.val else a.val - 1, by split <;> omega⟩
      refine Eq.trans ?_ h1
      exact _root_.congrArg τ (Fin.ext (by dsimp only; (repeat' split) <;> omega))

/-! ## The type of all simplices -/

set_option linter.unusedVariables false in
/-- The type of all simplices, of every dimension: the disjoint union of the `X n`.  This
is not the geometric realization, which glues a topological simplex for each element of
`X n` along the faces and degeneracies. -/
def AllSimplices {X : Nat → Type u} (S : SimplicialPath X) : Type u :=
  (n : Nat) × X n

/-- Inclusion of n-simplices into the type of all simplices. -/
noncomputable def includeSimplices {X : Nat → Type u}
    (S : SimplicialPath X) (n : Nat) (x : X n) :
    AllSimplices S :=
  ⟨n, x⟩

/-- The dimension of a simplex. -/
noncomputable def simplexDimension {X : Nat → Type u}
    (_S : SimplicialPath X) (σ : AllSimplices _S) : Nat :=
  σ.1

/-! ## Summary -/

/-!
We stated simplicial structures with the simplicial identities as paths, and gave the constant
structure on loops, the nerve of the category of loops and the indiscrete simplicial sets as
examples.  We defined augmented and truncated simplicial objects, simplicial maps, homotopies by
prism maps and coskeletal objects.
-/

/-! ## Former names -/

@[deprecated constant_faces_determine_edge (since := "2026-12-23")]
alias constant_is_0_coskeletal := constant_faces_determine_edge
@[deprecated AllSimplices (since := "2026-12-23"), reducible]
alias GeometricRealizationType := AllSimplices

end Path
end ComputationalPaths
