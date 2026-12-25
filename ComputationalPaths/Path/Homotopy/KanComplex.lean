/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.SimplicialHomotopy
import ComputationalPaths.Path.Homotopy.SimplicialSet
import ComputationalPaths.Path.Rewrite.SimpleEquiv
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Kan Complexes in the Computational Paths Framework

This module formalizes Kan complexes, extending the simplicial homotopy module.
We define inner and outer horn fillers, Kan fibrations, minimal Kan complexes,
and homotopy groups of Kan complexes.

## Mathematical Background

A Kan complex is a simplicial set where every horn has a filler. More precisely:
- An inner horn Λ^n_k (0 < k < n) is a horn that omits an interior face
- An outer horn has k = 0 or k = n
- A Kan complex fills all horns (inner and outer)
- An inner Kan complex (quasi-category) fills only inner horns

### Key Properties

1. Every topological space gives a Kan complex via its singular complex
2. The homotopy groups of a Kan complex agree with those of its realization
3. In a minimal Kan complex the missing face of a horn does not depend on the filler

## Key Results

| Definition/Theorem | Statement |
|-------------------|-----------|
| `HornData` | Horn inclusion data |
| `InnerHorn` | Inner horn predicate |
| `OuterHorn` | Outer horn predicate |
| `KanFillerProperty` | Every horn has a filler |
| `InnerKanProperty` | Only inner horns need fillers (quasi-category) |
| `KanFibrationData` | Kan fibration between simplicial sets |
| `MinimalKanData` | Minimal Kan complex structure |
| `KanHomotopyGroupData` | The set `π_{n+1}`, from `(n+1)`-simplices with trivial boundary |

## References

- Goerss & Jardine, "Simplicial Homotopy Theory"
- May, "Simplicial Objects in Algebraic Topology"
- Joyal, "Quasi-categories and Kan complexes"
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace KanComplex

universe u v w

/-! ## Simplicial sets

`SSetData` and `SimplicialIdentities` are defined in
`ComputationalPaths.Path.Homotopy.SimplicialSet`.
-/

/-! ## Horns

A horn Λ^n_k consists of all faces of the standard n-simplex except face k.
-/

/-- Compatibility of the faces of a horn: `d_i x_j = d_{j-1} x_i` for `i < j`, both
    different from `k`.  In dimension 0 the faces are vertices and there is nothing to
    compare. -/
def HornCompatible (S : SSetData.{u}) :
    (n : Nat) → (k : Fin (n + 2)) → ((i : Fin (n + 2)) → i ≠ k → S.obj n) → Prop
  | 0, _, _ => True
  | m + 1, k, x =>
      ∀ (i j : Fin (m + 3)) (hi : i ≠ k) (hj : j ≠ k) (h : i.val < j.val),
        S.face m ⟨i.val, by omega⟩ (x j hj) = S.face m ⟨j.val - 1, by omega⟩ (x i hi)

/-- Horn data: a compatible family of (n-1)-simplices omitting face k. -/
structure HornData (S : SSetData) (n : Nat) (k : Fin (n + 2)) where
  /-- The faces present in the horn (all except face k). -/
  faces : (i : Fin (n + 2)) → i ≠ k → S.obj n
  /-- Compatibility: shared faces agree. -/
  compat : HornCompatible S n k faces

/-- A horn filler: an (n+1)-simplex whose faces (except face k) match the horn. -/
structure HornFiller (S : SSetData) (n : Nat) (k : Fin (n + 2))
    (horn : HornData S n k) where
  /-- The filling simplex. -/
  simplex : S.obj (n + 1)
  /-- Each non-k face of the filler matches the horn. -/
  face_match : ∀ (i : Fin (n + 2)) (hi : i ≠ k),
    S.face n i simplex = horn.faces i hi

/-- The faces of a simplex form a horn, for each `k`. -/
def HornData.ofSimplex {S : SSetData.{u}} (hS : SimplicialIdentities S) (n : Nat)
    (k : Fin (n + 2)) (x : S.obj (n + 1)) : HornData S n k where
  faces := fun i _ => S.face n i x
  compat := by
    cases n with
    | zero => exact trivial
    | succ m => exact fun i j _ _ h => hS.face_face m i j h x

/-- The simplex fills the horn of its own faces. -/
def HornFiller.ofSimplex {S : SSetData.{u}} (hS : SimplicialIdentities S) (n : Nat)
    (k : Fin (n + 2)) (x : S.obj (n + 1)) :
    HornFiller S n k (HornData.ofSimplex hS n k x) where
  simplex := x
  face_match := fun _ _ => rfl

/-! ## Inner and Outer Horns -/

/-- An inner horn has 0 < k < n+1. -/
noncomputable def InnerHorn (n : Nat) (k : Fin (n + 2)) : Prop :=
  0 < k.val ∧ k.val < n + 1

/-- An outer horn has k = 0 or k = n+1. -/
noncomputable def OuterHorn (n : Nat) (k : Fin (n + 2)) : Prop :=
  k.val = 0 ∨ k.val = n + 1

/-- Every horn is either inner or outer (when n ≥ 1). -/
theorem inner_or_outer (n : Nat) (_hn : n ≥ 1) (k : Fin (n + 2)) :
    InnerHorn n k ∨ OuterHorn n k := by
  by_cases h0 : k.val = 0
  · right; left; exact h0
  · by_cases hn1 : k.val = n + 1
    · right; right; exact hn1
    · left
      constructor
      · omega
      · omega

/-! ## Kan Complex Property -/

/-- A simplicial set is a Kan complex if every horn has a filler. -/
structure KanFillerProperty (S : SSetData) where
  /-- Every horn has at least one filler. -/
  fill : ∀ (n : Nat) (k : Fin (n + 2)) (horn : HornData S n k),
    HornFiller S n k horn

/-- A simplicial set is an inner Kan complex (quasi-category) if every
    inner horn has a filler. -/
structure InnerKanProperty (S : SSetData) where
  /-- Every inner horn has a filler. -/
  fill : ∀ (n : Nat) (k : Fin (n + 2)),
    InnerHorn n k →
    ∀ (horn : HornData S n k), HornFiller S n k horn

/-- Every Kan complex is an inner Kan complex. -/
noncomputable def kanToInnerKan (S : SSetData) (kan : KanFillerProperty S) :
    InnerKanProperty S where
  fill := fun n k _ horn => kan.fill n k horn

/-! ## Kan Fibrations

A Kan fibration is a map of simplicial sets with the horn lifting property.
-/

/-- A map of simplicial sets. -/
structure SSetMap (S : SSetData.{u}) (T : SSetData.{v}) where
  /-- The map on each dimension. -/
  map : ∀ n, S.obj n → T.obj n
  /-- Commutes with face maps. -/
  map_face : ∀ n (i : Fin (n + 2)) (x : S.obj (n + 1)),
    map n (S.face n i x) = T.face n i (map (n + 1) x)
  /-- Commutes with degeneracy maps. -/
  map_degen : ∀ n (i : Fin (n + 1)) (x : S.obj n),
    map (n + 1) (S.degen n i x) = T.degen n i (map n x)

/-- The identity map. -/
def SSetMap.id (S : SSetData.{u}) : SSetMap S S where
  map := fun _ x => x
  map_face := fun _ _ _ => rfl
  map_degen := fun _ _ _ => rfl

/-- The composite of two maps. -/
def SSetMap.comp {S : SSetData.{u}} {T : SSetData.{v}} {U : SSetData.{w}}
    (F : SSetMap S T) (G : SSetMap T U) : SSetMap S U where
  map := fun n x => G.map n (F.map n x)
  map_face := fun n i x => by rw [F.map_face, G.map_face]
  map_degen := fun n i x => by rw [F.map_degen, G.map_degen]

/-- The image of a horn under a map of simplicial sets. -/
def HornData.map {S : SSetData.{u}} {T : SSetData.{v}} (F : SSetMap S T) {n : Nat}
    {k : Fin (n + 2)} (horn : HornData S n k) : HornData T n k where
  faces := fun i hi => F.map n (horn.faces i hi)
  compat := by
    cases n with
    | zero => exact trivial
    | succ m =>
      intro i j hi hj h
      rw [← F.map_face, ← F.map_face, horn.compat i j hi hj h]

/-- Kan fibration: a map of simplicial sets with the right lifting property
    with respect to all horn inclusions. -/
structure KanFibrationData (S T : SSetData) where
  /-- The underlying map. -/
  map : SSetMap S T
  /-- Lifting property: given a horn in S and a filler in T,
      there exists a filler in S that maps to the given filler. -/
  lift : ∀ (n : Nat) (k : Fin (n + 2))
    (horn : HornData S n k) (tFiller : HornFiller T n k (horn.map map)),
    ∃ (sFiller : HornFiller S n k horn),
      map.map (n + 1) sFiller.simplex = tFiller.simplex

/-! ## Minimal Kan Complexes

A Kan complex is minimal if the missing face of a horn does not depend on the filler
(May, "Simplicial Objects in Algebraic Topology", Definition 9.1).  The filler itself need not
be unique: the nerve of the group with two elements is minimal and has two 1-simplices with
the same faces.  See `NerveRealization.signNerve_minimal` and
`NerveRealization.signNerve_same_faces`.
-/

/-- Minimal Kan complex: two simplices that agree on all faces but one agree on that
    face too. -/
structure MinimalKanData (S : SSetData) extends KanFillerProperty S where
  /-- Two fillers of the same horn have the same missing face. -/
  minimal : ∀ (n : Nat) (k : Fin (n + 2)) (horn : HornData S n k)
    (f1 f2 : HornFiller S n k horn),
    S.face n k f1.simplex = S.face n k f2.simplex

namespace MinimalKanData

variable {S : SSetData}

/-- In a minimal Kan complex, two fillers of a horn have the same missing face. -/
theorem filler_unique (mk : MinimalKanData S) (n : Nat)
    (k : Fin (n + 2)) (horn : HornData S n k)
    (f1 f2 : HornFiller S n k horn) :
    S.face n k f1.simplex = S.face n k f2.simplex :=
  mk.minimal n k horn f1 f2

/-- The same as a `Path`. -/
noncomputable def filler_unique_path (mk : MinimalKanData S) (n : Nat)
    (k : Fin (n + 2)) (horn : HornData S n k)
    (f1 f2 : HornFiller S n k horn) :
    Path (S.face n k f1.simplex) (S.face n k f2.simplex) :=
  Path.stepChain (filler_unique mk n k horn f1 f2)

/-- In a minimal Kan complex, two simplices that share all faces but one share the whole
boundary. -/
theorem boundary_eq (mk : MinimalKanData S) (hS : SimplicialIdentities S) (n : Nat)
    (k : Fin (n + 2)) (x y : S.obj (n + 1))
    (h : ∀ i, i ≠ k → S.face n i x = S.face n i y) (i : Fin (n + 2)) :
    S.face n i x = S.face n i y := by
  by_cases hi : i = k
  · subst hi
    exact mk.minimal n i (HornData.ofSimplex hS n i x) (HornFiller.ofSimplex hS n i x)
      { simplex := y, face_match := fun j hj => (h j hj).symm }
  · exact h i hi

end MinimalKanData

/-! ## Homotopy Groups of Kan Complexes

An `(n+1)`-simplex whose faces are all the basepoint represents an element of `π_{n+1}`.  The
index `n` below is one less than the dimension of the sphere.  Only the set of classes is
defined here, and no group structure on it.
-/

/-- A basepoint for a simplicial set. -/
structure SSetBasepoint (S : SSetData) where
  /-- Basepoint in dimension 0. -/
  base : S.obj 0
  /-- Degenerate basepoints in each dimension. -/
  baseN : ∀ n, S.obj n
  /-- baseN 0 is base. -/
  base_zero : baseN 0 = base
  /-- baseN is degenerate. -/
  base_degen : ∀ n (i : Fin (n + 1)),
    S.degen n i (baseN n) = baseN (n + 1)

/-- An `(n+1)`-sphere in a Kan complex: an `(n+1)`-simplex whose faces are all the
    basepoint. -/
structure KanSphere (S : SSetData) (bp : SSetBasepoint S) (n : Nat) where
  /-- The underlying simplex. -/
  simplex : S.obj (n + 1)
  /-- All faces map to the basepoint. -/
  boundary : ∀ (i : Fin (n + 2)), S.face n i simplex = bp.baseN n

/-- The faces of the degenerate basepoints are basepoints. -/
theorem SSetBasepoint.face_baseN {S : SSetData.{u}} (hS : SimplicialIdentities S)
    (bp : SSetBasepoint S) (n : Nat) (i : Fin (n + 2)) :
    S.face n i (bp.baseN (n + 1)) = bp.baseN n := by
  by_cases h : i.val < n + 1
  · rw [← bp.base_degen n ⟨i.val, h⟩]
    exact hS.face_degen_self n ⟨i.val, h⟩ _
  · have hi : i = ⟨n + 1, Nat.lt_succ_self _⟩ := Fin.ext (by
      show i.val = n + 1
      have := i.2
      omega)
    rw [← bp.base_degen n ⟨n, Nat.lt_succ_self _⟩, hi]
    exact hS.face_degen_succ n ⟨n, Nat.lt_succ_self _⟩ _

/-- Homotopy between two spheres: a simplex one dimension higher whose last two faces
    are the spheres and whose other faces are the degenerate basepoint. -/
structure KanSphereHomotopy (S : SSetData) (bp : SSetBasepoint S) (n : Nat)
    (σ τ : KanSphere S bp n) where
  /-- The homotopy simplex. -/
  simplex : S.obj (n + 2)
  /-- The face before the last is σ. -/
  face_first : S.face (n + 1) ⟨n + 1, by omega⟩ simplex = σ.simplex
  /-- The last face is τ. -/
  face_last : S.face (n + 1) ⟨n + 2, by omega⟩ simplex = τ.simplex
  /-- The other faces are the basepoint. -/
  face_base : ∀ i : Fin (n + 3), i.val < n + 1 →
    S.face (n + 1) i simplex = bp.baseN (n + 1)

/-- Homotopy is reflexive: the last degeneracy of a sphere is a homotopy. -/
def kanSphereHomotopyRefl {S : SSetData.{u}} (hS : SimplicialIdentities S)
    {bp : SSetBasepoint S} {n : Nat} (σ : KanSphere S bp n) :
    KanSphereHomotopy S bp n σ σ where
  simplex := S.degen (n + 1) ⟨n + 1, by omega⟩ σ.simplex
  face_first := hS.face_degen_self (n + 1) ⟨n + 1, by omega⟩ σ.simplex
  face_last := hS.face_degen_succ (n + 1) ⟨n + 1, by omega⟩ σ.simplex
  face_base := fun i hi => by
    refine (hS.face_degen_lt n ⟨i.val, by omega⟩ ⟨n + 1, by omega⟩ hi σ.simplex).trans ?_
    rw [σ.boundary]
    exact bp.base_degen n _

/-- The horn that compares two homotopies with the same first sphere. -/
def homotopyHorn {S : SSetData.{u}} (hS : SimplicialIdentities S)
    {bp : SSetBasepoint S} {n : Nat} {σ τ ρ : KanSphere S bp n}
    (H : KanSphereHomotopy S bp n σ τ) (K : KanSphereHomotopy S bp n σ ρ) :
    HornData S (n + 2) ⟨n + 3, by omega⟩ where
  faces := fun i _ =>
    if i.val < n + 1 then bp.baseN (n + 2)
    else if i.val = n + 1 then H.simplex else K.simplex
  compat := by
    intro i j hi hj h
    have hi3 : i.val ≠ n + 3 := fun e => hi (Fin.ext e)
    have hj3 : j.val ≠ n + 3 := fun e => hj (Fin.ext e)
    have hj4 : j.val < n + 4 := j.2
    by_cases hi1 : i.val < n + 1
    · simp only [hi1, if_true]
      rw [bp.face_baseN hS]
      by_cases hj1 : j.val < n + 1
      · simp only [hj1, if_true]
        exact bp.face_baseN hS _ _
      · by_cases hj2 : j.val = n + 1
        · simp only [hj2, if_true]
          simp only [Nat.lt_irrefl, if_false]
          exact H.face_base _ hi1
        · simp only [hj1, hj2, if_false]
          exact K.face_base _ hi1
    · have ei : i.val = n + 1 := by omega
      have ej : j.val = n + 2 := by omega
      have e1 : ¬ n + 2 < n + 1 := by omega
      have e2 : ¬ n + 2 = n + 1 := by omega
      simp only [ei, ej, e1, e2, Nat.lt_irrefl, if_true, if_false]
      exact K.face_first.trans H.face_first.symm

/-- In a Kan complex, two spheres homotopic to the same sphere are homotopic: the
missing face of the filler is a homotopy between them. -/
def KanSphereHomotopy.compare {S : SSetData.{u}} (hS : SimplicialIdentities S)
    (kan : KanFillerProperty S) {bp : SSetBasepoint S} {n : Nat}
    {σ τ ρ : KanSphere S bp n} (H : KanSphereHomotopy S bp n σ τ)
    (K : KanSphereHomotopy S bp n σ ρ) : KanSphereHomotopy S bp n τ ρ :=
  let F := kan.fill (n + 2) ⟨n + 3, by omega⟩ (homotopyHorn hS H K)
  { simplex := S.face (n + 2) ⟨n + 3, by omega⟩ F.simplex
    face_first := by
      have h := F.face_match ⟨n + 1, by omega⟩
        (fun e => by have := _root_.congrArg Fin.val e; simp at this)
      refine (hS.face_face (n + 1) ⟨n + 1, by omega⟩ ⟨n + 3, by omega⟩
        (by show n + 1 < n + 3; omega) F.simplex).trans ?_
      refine (_root_.congrArg _ h).trans ?_
      show S.face (n + 1) _ (if n + 1 < n + 1 then _ else if n + 1 = n + 1 then _ else _) = _
      simp only [Nat.lt_irrefl, if_true, if_false]
      exact H.face_last
    face_last := by
      have h := F.face_match ⟨n + 2, by omega⟩
        (fun e => by have := _root_.congrArg Fin.val e; simp at this)
      refine (hS.face_face (n + 1) ⟨n + 2, by omega⟩ ⟨n + 3, by omega⟩
        (by show n + 2 < n + 3; omega) F.simplex).trans ?_
      refine (_root_.congrArg _ h).trans ?_
      have e1 : ¬ n + 2 < n + 1 := by omega
      have e2 : ¬ n + 2 = n + 1 := by omega
      show S.face (n + 1) _ (if n + 2 < n + 1 then _ else if n + 2 = n + 1 then _ else _) = _
      simp only [e1, e2, if_false]
      exact K.face_last
    face_base := fun i hi => by
      have h := F.face_match ⟨i.val, by omega⟩
        (fun e => by have := _root_.congrArg Fin.val e; simp at this; omega)
      refine (hS.face_face (n + 1) ⟨i.val, by omega⟩ ⟨n + 3, by omega⟩
        (by show i.val < n + 3; omega) F.simplex).trans ?_
      refine (_root_.congrArg _ h).trans ?_
      show S.face (n + 1) _ (if i.val < n + 1 then _ else _) = _
      simp only [hi, if_true]
      exact bp.face_baseN hS _ _ }

/-- The data for the set `π_{n+1}` of a Kan complex at a basepoint: homotopy of
    `(n+1)`-spheres as an equivalence relation.  The group structure is not recorded. -/
structure KanHomotopyGroupData (S : SSetData) (bp : SSetBasepoint S) (n : Nat) where
  /-- The Kan property. -/
  kan : KanFillerProperty S
  /-- The set `π_{n+1}` is the quotient of the `(n+1)`-spheres by this relation. -/
  rel : KanSphere S bp n → KanSphere S bp n → Prop
  /-- The relation is homotopy. -/
  rel_iff : ∀ σ τ, rel σ τ ↔ Nonempty (KanSphereHomotopy S bp n σ τ)
  /-- The relation is reflexive. -/
  rel_refl : ∀ σ, rel σ σ
  /-- The relation is symmetric. -/
  rel_symm : ∀ σ τ, rel σ τ → rel τ σ
  /-- The relation is transitive. -/
  rel_trans : ∀ σ τ ρ, rel σ τ → rel τ ρ → rel σ ρ

/-- In every Kan complex homotopy of spheres is an equivalence relation. -/
def kanHomotopyGroupData {S : SSetData.{u}} (hS : SimplicialIdentities S)
    (kan : KanFillerProperty S) (bp : SSetBasepoint S) (n : Nat) :
    KanHomotopyGroupData S bp n where
  kan := kan
  rel := fun σ τ => Nonempty (KanSphereHomotopy S bp n σ τ)
  rel_iff := fun _ _ => Iff.rfl
  rel_refl := fun σ => ⟨kanSphereHomotopyRefl hS σ⟩
  rel_symm := fun σ _ ⟨H⟩ => ⟨H.compare hS kan (kanSphereHomotopyRefl hS σ)⟩
  rel_trans := fun σ _ _ ⟨H⟩ ⟨K⟩ =>
    ⟨(H.compare hS kan (kanSphereHomotopyRefl hS σ)).compare hS kan K⟩

namespace KanHomotopyGroupData

variable {S : SSetData} {bp : SSetBasepoint S} {n : Nat}

/-- The set `π_{n+1}` as a quotient type. -/
noncomputable def piN (kh : KanHomotopyGroupData S bp n) : Type u :=
  Quot kh.rel

/-- Homotopic spheres have the same class. -/
noncomputable def piN_path (kh : KanHomotopyGroupData S bp n) {σ τ : KanSphere S bp n}
    (H : KanSphereHomotopy S bp n σ τ) : Path (Quot.mk kh.rel σ) (Quot.mk kh.rel τ) :=
  Path.stepChain (Quot.sound ((kh.rel_iff σ τ).2 ⟨H⟩))

/-- Spheres with the same class are homotopic. -/
theorem homotopic_of_piN_eq (kh : KanHomotopyGroupData S bp n) {σ τ : KanSphere S bp n}
    (h : Quot.mk kh.rel σ = Quot.mk kh.rel τ) : Nonempty (KanSphereHomotopy S bp n σ τ) :=
  (kh.rel_iff σ τ).1
    (Quotient.exact (s := ⟨kh.rel, kh.rel_refl, @fun a b => kh.rel_symm a b,
      @fun a b c => kh.rel_trans a b c⟩) h)

end KanHomotopyGroupData

/-! ## Isomorphisms -/

/-- An isomorphism of simplicial sets: a simplicial map with a levelwise inverse. -/
structure SSetIso (S : SSetData.{u}) (T : SSetData.{v}) where
  /-- The map. -/
  toMap : SSetMap S T
  /-- The inverse in each dimension. -/
  inv : ∀ n, T.obj n → S.obj n
  left_inv : ∀ n x, inv n (toMap.map n x) = x
  right_inv : ∀ n y, toMap.map n (inv n y) = y

namespace SSetIso

variable {S : SSetData.{u}} {T : SSetData.{v}} (e : SSetIso S T)

theorem injective (n : Nat) {x y : S.obj n} (h : e.toMap.map n x = e.toMap.map n y) :
    x = y := by
  rw [← e.left_inv n x, h, e.left_inv]

/-- The inverse as a simplicial map. -/
def invMap : SSetMap T S where
  map := e.inv
  map_face := fun n i y => e.injective n (by
    rw [e.right_inv, e.toMap.map_face, e.right_inv])
  map_degen := fun n i y => e.injective (n + 1) (by
    rw [e.right_inv, e.toMap.map_degen, e.right_inv])

include e in
/-- The simplicial identities pass along an isomorphism. -/
theorem identities (hT : SimplicialIdentities T) : SimplicialIdentities S where
  face_face := fun m i j h x => e.injective _ (by
    rw [e.toMap.map_face, e.toMap.map_face, e.toMap.map_face, e.toMap.map_face]
    exact hT.face_face m i j h _)
  face_degen_self := fun n i x => e.injective _ (by
    rw [e.toMap.map_face, e.toMap.map_degen]
    exact hT.face_degen_self n i _)
  face_degen_succ := fun n i x => e.injective _ (by
    rw [e.toMap.map_face, e.toMap.map_degen]
    exact hT.face_degen_succ n i _)
  face_degen_lt := fun n i j h x => e.injective _ (by
    rw [e.toMap.map_face, e.toMap.map_degen, e.toMap.map_degen, e.toMap.map_face]
    exact hT.face_degen_lt n i j h _)
  face_degen_gt := fun n i j h x => e.injective _ (by
    rw [e.toMap.map_face, e.toMap.map_degen, e.toMap.map_degen, e.toMap.map_face]
    exact hT.face_degen_gt n i j h _)
  degen_degen := fun n i j h x => e.injective _ (by
    rw [e.toMap.map_degen, e.toMap.map_degen, e.toMap.map_degen, e.toMap.map_degen]
    exact hT.degen_degen n i j h _)

/-- A filler of the image of a horn gives a filler of the horn. -/
def pullFiller {n : Nat} {k : Fin (n + 2)} (horn : HornData S n k)
    (F : HornFiller T n k (horn.map e.toMap)) : HornFiller S n k horn where
  simplex := e.inv (n + 1) F.simplex
  face_match := fun i hi => e.injective n (by
    rw [e.toMap.map_face, e.right_inv]
    exact F.face_match i hi)

/-- The Kan condition passes along an isomorphism. -/
def kan (hT : KanFillerProperty T) : KanFillerProperty S where
  fill := fun n k horn => e.pullFiller horn (hT.fill n k _)

/-- The inner Kan condition passes along an isomorphism. -/
def innerKan (hT : InnerKanProperty T) : InnerKanProperty S where
  fill := fun n k hk horn => e.pullFiller horn (hT.fill n k hk _)

end SSetIso

/-! ## Discrete simplicial sets -/

/-- The discrete simplicial set on a type: every simplex is constant. -/
def discreteSSet (X : Type u) : SSetData.{u} where
  obj := fun _ => X
  face := fun _ _ x => x
  degen := fun _ _ x => x

/-- It satisfies the simplicial identities. -/
theorem discreteSSet_identities (X : Type u) : SimplicialIdentities (discreteSSet X) where
  face_face := fun _ _ _ _ _ => rfl
  face_degen_self := fun _ _ _ => rfl
  face_degen_succ := fun _ _ _ => rfl
  face_degen_lt := fun _ _ _ _ _ => rfl
  face_degen_gt := fun _ _ _ _ _ => rfl
  degen_degen := fun _ _ _ _ _ => rfl

/-- All faces of a horn in a discrete simplicial set are equal. -/
theorem discrete_horn_faces_eq {X : Type u} {n : Nat} {k : Fin (n + 2)}
    (horn : HornData (discreteSSet X) n k) (i j : Fin (n + 2)) (hi : i ≠ k) (hj : j ≠ k) :
    horn.faces i hi = horn.faces j hj := by
  rcases Nat.lt_trichotomy i.val j.val with h | h | h
  · cases n with
    | zero =>
        exfalso
        have hik : i.val ≠ k.val := fun e => hi (Fin.ext e)
        have hjk : j.val ≠ k.val := fun e => hj (Fin.ext e)
        omega
    | succ m => exact (horn.compat i j hi hj h).symm
  · have e : i = j := Fin.ext h
    cases e
    rfl
  · cases n with
    | zero =>
        exfalso
        have hik : i.val ≠ k.val := fun e => hi (Fin.ext e)
        have hjk : j.val ≠ k.val := fun e => hj (Fin.ext e)
        omega
    | succ m => exact horn.compat j i hj hi h

/-- A face other than `k`. -/
def otherFace {n : Nat} (k : Fin (n + 2)) : Fin (n + 2) :=
  if k.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

theorem otherFace_ne {n : Nat} (k : Fin (n + 2)) : otherFace k ≠ k := by
  intro h
  have hv := _root_.congrArg Fin.val h
  unfold otherFace at hv
  split at hv
  · next h0 => simp only [h0] at hv; exact absurd hv (by decide)
  · next h0 => exact h0 hv.symm

/-- A discrete simplicial set is a Kan complex. -/
def discreteKan (X : Type u) : KanFillerProperty (discreteSSet X) where
  fill := fun _ k horn =>
    { simplex := horn.faces (otherFace k) (otherFace_ne k)
      face_match := fun i hi => discrete_horn_faces_eq horn _ i _ hi }

/-- A discrete simplicial set has only the constant sphere, so its homotopy groups in
positive degree are trivial. -/
theorem discrete_piN_eq {X : Type u} {bp : SSetBasepoint (discreteSSet X)} {n : Nat}
    (kh : KanHomotopyGroupData (discreteSSet X) bp n) (a b : kh.piN) : a = b := by
  induction a using Quot.ind with
  | _ σ =>
    induction b using Quot.ind with
    | _ τ =>
      have h : σ = τ := by
        cases σ with
        | mk x hx =>
          cases τ with
          | mk y hy =>
            have e : x = y := (hx ⟨0, Nat.succ_pos _⟩).trans (hy ⟨0, Nat.succ_pos _⟩).symm
            cases e
            rfl
      rw [h]

/-- Compatibility can't be dropped: in the discrete simplicial set on `Bool` no
simplex has `true` as its face 1 and `false` as its face 2. -/
theorem discrete_incompatible_faces :
    ¬ ∃ x : (discreteSSet Bool).obj 2,
        (discreteSSet Bool).face 1 ⟨1, by decide⟩ x = true ∧
        (discreteSSet Bool).face 1 ⟨2, by decide⟩ x = false := by
  rintro ⟨x, h1, h2⟩
  exact Bool.noConfusion ((show x = true from h1).symm.trans (show x = false from h2))

/-! ## The interval

The nerve of the ordered set `0 < 1`.  An `n`-simplex is a chain of `n + 1` elements,
which is given by the number of zeros it starts with. -/

/-- Remove vertex `i` from a chain with `z` leading zeros. -/
def dropVertex (i z : Nat) : Nat :=
  if i < z then z - 1 else z

/-- Repeat vertex `i` in a chain with `z` leading zeros. -/
def repeatVertex (i z : Nat) : Nat :=
  if i < z then z + 1 else z

/-- The nerve of `0 < 1`. -/
def intervalSSet : SSetData.{0} where
  obj := fun n => {z : Nat // z ≤ n + 1}
  face := fun n i x => ⟨dropVertex i.val x.val, by
    have hx := x.2
    have hi := i.2
    unfold dropVertex
    split <;> omega⟩
  degen := fun n i x => ⟨repeatVertex i.val x.val, by
    have hx := x.2
    unfold repeatVertex
    split <;> omega⟩

/-- It satisfies the simplicial identities. -/
theorem intervalSSet_identities : SimplicialIdentities intervalSSet where
  face_face := fun m i j h x => Subtype.ext (by
    show dropVertex i.val (dropVertex j.val x.val) =
      dropVertex (j.val - 1) (dropVertex i.val x.val)
    unfold dropVertex
    repeat' split
    all_goals omega)
  face_degen_self := fun n i x => Subtype.ext (by
    show dropVertex i.val (repeatVertex i.val x.val) = x.val
    unfold dropVertex repeatVertex
    repeat' split
    all_goals omega)
  face_degen_succ := fun n i x => Subtype.ext (by
    show dropVertex (i.val + 1) (repeatVertex i.val x.val) = x.val
    unfold dropVertex repeatVertex
    repeat' split
    all_goals omega)
  face_degen_lt := fun n i j h x => Subtype.ext (by
    show dropVertex i.val (repeatVertex j.val x.val) =
      repeatVertex (j.val - 1) (dropVertex i.val x.val)
    unfold dropVertex repeatVertex
    repeat' split
    all_goals omega)
  face_degen_gt := fun n i j h x => Subtype.ext (by
    show dropVertex i.val (repeatVertex j.val x.val) =
      repeatVertex j.val (dropVertex (i.val - 1) x.val)
    unfold dropVertex repeatVertex
    repeat' split
    all_goals omega)
  degen_degen := fun n i j h x => Subtype.ext (by
    show repeatVertex i.val (repeatVertex j.val x.val) =
      repeatVertex (j.val + 1) (repeatVertex i.val x.val)
    unfold repeatVertex
    repeat' split
    all_goals omega)

/-- The chain that fills an inner horn, from its first and last faces: vertex 0 is
read off the last face and the other vertices off the first. -/
def innerFill (first last : Nat) : Nat :=
  if last = 0 then 0 else first + 1

/-- The filler has the given first face. -/
theorem innerFill_first {m b c : Nat} (hb : b ≤ m + 2)
    (h : dropVertex 0 c = dropVertex (m + 1) b) : dropVertex 0 (innerFill b c) = b := by
  unfold dropVertex innerFill at *
  revert h
  repeat' split
  all_goals intros
  all_goals omega

/-- The filler has the given last face. -/
theorem innerFill_last {m b c : Nat} (hb : b ≤ m + 2) (hc : c ≤ m + 2)
    (h : dropVertex 0 c = dropVertex (m + 1) b) :
    dropVertex (m + 2) (innerFill b c) = c := by
  unfold dropVertex innerFill at *
  revert h
  repeat' split
  all_goals intros
  all_goals omega

/-- The filler has any other face that is compatible with the first and the last. -/
theorem innerFill_middle {m i a b c : Nat} (hi : 0 < i) (hi' : i < m + 2)
    (ha : a ≤ m + 2) (hb : b ≤ m + 2) (_hc : c ≤ m + 2)
    (h0 : dropVertex 0 a = dropVertex (i - 1) b)
    (h1 : dropVertex i c = dropVertex (m + 1) a) :
    dropVertex i (innerFill b c) = a := by
  unfold dropVertex innerFill at *
  revert h0 h1
  repeat' split
  all_goals intros
  all_goals omega

/-- The first face index. -/
def firstFace (n : Nat) : Fin (n + 2) := ⟨0, Nat.succ_pos _⟩

/-- The last face index. -/
def lastFace (n : Nat) : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self _⟩

theorem firstFace_ne {n : Nat} {k : Fin (n + 2)} (hk : InnerHorn n k) :
    firstFace n ≠ k := by
  intro e
  have h1 : 0 < k.val := hk.1
  have h2 : 0 = k.val := _root_.congrArg Fin.val e
  omega

theorem lastFace_ne {n : Nat} {k : Fin (n + 2)} (hk : InnerHorn n k) :
    lastFace n ≠ k := by
  intro e
  have h1 : k.val < n + 1 := hk.2
  have h2 : n + 1 = k.val := _root_.congrArg Fin.val e
  omega

/-- The simplex that fills an inner horn of the interval. -/
def intervalFill {n : Nat} {k : Fin (n + 2)} (hk : InnerHorn n k)
    (horn : HornData intervalSSet n k) : intervalSSet.obj (n + 1) :=
  ⟨innerFill (horn.faces (firstFace n) (firstFace_ne hk)).val
      (horn.faces (lastFace n) (lastFace_ne hk)).val, by
    have h := (horn.faces (firstFace n) (firstFace_ne hk)).2
    unfold innerFill
    split <;> omega⟩

/-- It has the faces of the horn. -/
theorem intervalFill_face {n : Nat} {k : Fin (n + 2)} (hk : InnerHorn n k)
    (horn : HornData intervalSSet n k) (i : Fin (n + 2)) (hi : i ≠ k) :
    intervalSSet.face n i (intervalFill hk horn) = horn.faces i hi := by
  cases n with
  | zero =>
      exfalso
      have h1 : 0 < k.val := hk.1
      have h2 : k.val < 0 + 1 := hk.2
      omega
  | succ m =>
      apply Subtype.ext
      show dropVertex i.val (innerFill (horn.faces (firstFace (m + 1)) (firstFace_ne hk)).val
        (horn.faces (lastFace (m + 1)) (lastFace_ne hk)).val) = (horn.faces i hi).val
      have hb := (horn.faces (firstFace (m + 1)) (firstFace_ne hk)).2
      have hc := (horn.faces (lastFace (m + 1)) (lastFace_ne hk)).2
      have hbc : dropVertex 0 (horn.faces (lastFace (m + 1)) (lastFace_ne hk)).val =
          dropVertex (m + 1) (horn.faces (firstFace (m + 1)) (firstFace_ne hk)).val :=
        _root_.congrArg Subtype.val
          (horn.compat (firstFace (m + 1)) (lastFace (m + 1)) _ _ (Nat.succ_pos _))
      by_cases e0 : i = firstFace (m + 1)
      · subst e0
        exact innerFill_first hb hbc
      · by_cases el : i = lastFace (m + 1)
        · subst el
          exact innerFill_last hb hc hbc
        · have h0 : 0 < i.val :=
            Nat.pos_of_ne_zero (fun e => e0 (Fin.ext e))
          have h1 : i.val < m + 2 := by
            have h2 : i.val ≠ m + 2 := fun e => el (Fin.ext e)
            omega
          exact innerFill_middle h0 h1 (horn.faces i hi).2 hb hc
            (_root_.congrArg Subtype.val
              (horn.compat (firstFace (m + 1)) i (firstFace_ne hk) hi h0))
            (_root_.congrArg Subtype.val
              (horn.compat i (lastFace (m + 1)) hi (lastFace_ne hk) h1))

/-- The interval is an inner Kan complex. -/
def intervalInnerKan : InnerKanProperty intervalSSet where
  fill := fun _ _ hk horn =>
    { simplex := intervalFill hk horn
      face_match := intervalFill_face hk horn }

/-- The horn in the interval with edges `0 → 0` and `0 → 1` out of the same vertex. -/
def intervalOuterHorn : HornData intervalSSet 1 ⟨0, by decide⟩ where
  faces := fun i _ => if i.val = 1 then ⟨2, by decide⟩ else ⟨1, by decide⟩
  compat := by
    intro i j hi hj h
    have hi0 : i.val ≠ 0 := fun e => hi (Fin.ext e)
    have hj2 : j.val < 3 := j.2
    have ei : i.val = 1 := by omega
    have ej : j.val = 2 := by omega
    apply Subtype.ext
    show dropVertex i.val (if j.val = 1 then (⟨2, by decide⟩ : {z : Nat // z ≤ 2})
        else ⟨1, by decide⟩).val =
      dropVertex (j.val - 1) (if i.val = 1 then (⟨2, by decide⟩ : {z : Nat // z ≤ 2})
        else ⟨1, by decide⟩).val
    rw [ei, ej]
    decide

/-- That horn has no filler: it would contain an edge `1 → 0`. -/
theorem intervalOuterHorn_no_filler :
    ¬ Nonempty (HornFiller intervalSSet 1 ⟨0, by decide⟩ intervalOuterHorn) := by
  rintro ⟨F⟩
  have h1 : dropVertex 1 F.simplex.val = 2 :=
    _root_.congrArg Subtype.val (F.face_match ⟨1, by decide⟩ (by decide))
  have h2 : dropVertex 2 F.simplex.val = 1 :=
    _root_.congrArg Subtype.val (F.face_match ⟨2, by decide⟩ (by decide))
  unfold dropVertex at h1 h2
  revert h1 h2
  repeat' split
  all_goals intros
  all_goals omega

/-- So the interval is not a Kan complex. -/
theorem interval_not_kan : ¬ Nonempty (KanFillerProperty intervalSSet) :=
  fun ⟨K⟩ => intervalOuterHorn_no_filler ⟨K.fill 1 ⟨0, by decide⟩ intervalOuterHorn⟩

/-! ## Gluing along the first and the last face -/

/-- A simplicial set in which two simplices with a common face glue along the first and the
last face, and in which these two faces determine a simplex of dimension at least 2. -/
structure EndGluing (S : SSetData.{u}) where
  /-- The simplex with first face `b` and last face `c`. -/
  glue : ∀ (n : Nat) (b c : S.obj (n + 1)),
    S.face n (firstFace n) c = S.face n (lastFace n) b → S.obj (n + 2)
  glue_first : ∀ n b c h, S.face (n + 1) (firstFace (n + 1)) (glue n b c h) = b
  glue_last : ∀ n b c h, S.face (n + 1) (lastFace (n + 1)) (glue n b c h) = c
  /-- The first and the last face determine the simplex. -/
  ext : ∀ (n : Nat) (x y : S.obj (n + 2)),
    S.face (n + 1) (firstFace (n + 1)) x = S.face (n + 1) (firstFace (n + 1)) y →
    S.face (n + 1) (lastFace (n + 1)) x = S.face (n + 1) (lastFace (n + 1)) y → x = y

/-- A simplex with the first and the last face of an inner horn has all the faces of the
horn. -/
theorem EndGluing.face_eq {S : SSetData.{u}} (E : EndGluing S) (hS : SimplicialIdentities S)
    {m : Nat} {k : Fin (m + 3)} (hk : InnerHorn (m + 1) k) (horn : HornData S (m + 1) k)
    (x : S.obj (m + 2))
    (h0 : S.face (m + 1) (firstFace (m + 1)) x = horn.faces _ (firstFace_ne hk))
    (hl : S.face (m + 1) (lastFace (m + 1)) x = horn.faces _ (lastFace_ne hk))
    (i : Fin (m + 3)) (hi : i ≠ k) : S.face (m + 1) i x = horn.faces i hi := by
  by_cases e0 : i = firstFace (m + 1)
  · subst e0; exact h0
  by_cases el : i = lastFace (m + 1)
  · subst el; exact hl
  have i0 : 0 < i.val := Nat.pos_of_ne_zero (fun e => e0 (Fin.ext e))
  have i1 : i.val < m + 2 := by
    have h2 : i.val ≠ m + 2 := fun e => el (Fin.ext e)
    omega
  cases m with
  | zero =>
      have h1 : 0 < k.val := hk.1
      have h2 : k.val < 0 + 2 := hk.2
      exact absurd (Fin.ext (by omega)) hi
  | succ p =>
      refine E.ext p _ _ ?_ ?_
      · refine (hS.face_face (p + 1) (firstFace _) i i0 x).trans ?_
        rw [h0]
        exact (horn.compat (firstFace _) i _ hi i0).symm
      · refine (hS.face_face (p + 1) i (lastFace _) i1 x).symm.trans ?_
        rw [hl]
        exact horn.compat i (lastFace _) hi _ i1

/-- Such a simplicial set fills inner horns: glue the first and the last face of the horn. -/
def EndGluing.innerKan {S : SSetData.{u}} (E : EndGluing S) (hS : SimplicialIdentities S) :
    InnerKanProperty S where
  fill := fun n k hk horn => match n, k, hk, horn with
    | 0, _, hk, _ => absurd (Nat.lt_of_lt_of_le hk.1 (Nat.le_of_lt_succ hk.2))
        (Nat.lt_irrefl 0)
    | m + 1, _, hk, horn =>
      { simplex := E.glue m (horn.faces _ (firstFace_ne hk)) (horn.faces _ (lastFace_ne hk))
          (horn.compat (firstFace _) (lastFace _) _ _ (Nat.succ_pos _))
        face_match := E.face_eq hS hk horn _ (E.glue_first _ _ _ _) (E.glue_last _ _ _ _) }

/-! ## Summary

We have formalized:
- Horn data and horn fillers
- Inner and outer horn classification
- Kan complex property (all horns have fillers)
- Inner Kan property (quasi-categories)
- Kan fibrations between simplicial sets
- Minimal Kan complexes, where the missing face of a horn is unique
- The sets `π_{n+1}` of a Kan complex via spheres and homotopy
- Path witnesses for uniqueness and identity properties
- Discrete simplicial sets, which are Kan
- The interval, which is inner Kan but not Kan
-/

end KanComplex
end Homotopy
end Path
end ComputationalPaths
