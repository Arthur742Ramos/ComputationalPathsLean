/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.KanComplex
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Simplicial categories with Kan mapping spaces

A simplicial category is given by its mapping spaces, which are simplicial sets, and by
identities and composition in every degree.  Here each mapping space is also a Kan complex.

## Key Results

- `MappingSpaceData`: mapping spaces with the simplicial identities and Kan fillers.
- `SimplicialEnrichment`: composition in every degree, commuting with faces and
  degeneracies, unital and associative.
- `discreteEnrichment`: a monoid as a simplicial category with one object.
- `natEnrichment`: the natural numbers under addition.
- `interval_not_mappingSpace`: mapping spaces are Kan, and the interval isn't.

## References

- Dwyer and Kan, "Function complexes in homotopical algebra"
- Hirschhorn, "Model Categories and Their Localizations"
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace SimplicialModel

open KanComplex

universe u v

/-! ## Mapping spaces -/

/-- Mapping spaces valued in simplicial sets, each with a Kan filler property. -/
structure MappingSpaceData.{u_1} (A : Type u) where
  /-- Mapping space simplicial set. -/
  map : A → A → SSetData.{u_1}
  /-- The simplicial identities. -/
  identities : ∀ a b : A, SimplicialIdentities (map a b)
  /-- Each mapping space is a Kan complex. -/
  kan : ∀ a b : A, KanFillerProperty (map a b)

/-! ## Simplicial categories -/

/-- The `n`-simplex obtained from a vertex by repeated degeneracies. -/
def degenerateOn (S : SSetData) (x : S.obj 0) : (n : Nat) → S.obj n
  | 0 => x
  | n + 1 => S.degen n 0 (degenerateOn S x n)

/-- A simplicial category with Kan mapping spaces.  The identity `n`-simplex of `a` is
`degenerateOn (map a a) (id0 a) n`. -/
structure SimplicialEnrichment.{u_1} (A : Type u) extends MappingSpaceData.{_, u_1} A where
  /-- Identity 0-simplex. -/
  id0 : ∀ a : A, (map a a).obj 0
  /-- Composition in every degree. -/
  comp : ∀ {a b c : A} (n : Nat), (map a b).obj n → (map b c).obj n → (map a c).obj n
  /-- Composition commutes with faces. -/
  comp_face : ∀ {a b c : A} (n : Nat) (i : Fin (n + 2)) (f : (map a b).obj (n + 1))
    (g : (map b c).obj (n + 1)),
    Path ((map a c).face n i (comp (n + 1) f g))
      (comp n ((map a b).face n i f) ((map b c).face n i g))
  /-- Composition commutes with degeneracies. -/
  comp_degen : ∀ {a b c : A} (n : Nat) (i : Fin (n + 1)) (f : (map a b).obj n)
    (g : (map b c).obj n),
    Path ((map a c).degen n i (comp n f g))
      (comp (n + 1) ((map a b).degen n i f) ((map b c).degen n i g))
  /-- Left identity law in every degree. -/
  id_comp : ∀ {a b : A} (n : Nat) (f : (map a b).obj n),
    Path (comp n (degenerateOn (map a a) (id0 a) n) f) f
  /-- Right identity law in every degree. -/
  comp_id : ∀ {a b : A} (n : Nat) (f : (map a b).obj n),
    Path (comp n f (degenerateOn (map b b) (id0 b) n)) f
  /-- Associativity in every degree. -/
  comp_assoc : ∀ {a b c d : A} (n : Nat) (f : (map a b).obj n) (g : (map b c).obj n)
    (h : (map c d).obj n),
    Path (comp n (comp n f g) h) (comp n f (comp n g h))

/-! ## Examples of mapping spaces -/

/-- In a discrete simplicial set the degeneracies of a vertex are the vertex itself. -/
theorem degenerateOn_discrete (X : Type v) (x : X) (n : Nat) :
    degenerateOn (discreteSSet X) x n = x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- A type with a unital and associative operation, as a simplicial category with one
object.  The mapping space is discrete, so it is a Kan complex. -/
noncomputable def discreteEnrichment (X : Type v) (e : X) (op : X → X → X)
    (hl : ∀ x, op e x = x) (hr : ∀ x, op x e = x)
    (ha : ∀ x y z, op (op x y) z = op x (op y z)) :
    SimplicialEnrichment.{0, v} Unit where
  map := fun _ _ => discreteSSet X
  identities := fun _ _ => discreteSSet_identities X
  kan := fun _ _ => discreteKan X
  id0 := fun _ => e
  comp := fun _ x y => op x y
  comp_face := fun _ _ x y => Path.refl (op x y)
  comp_degen := fun _ _ x y => Path.refl (op x y)
  id_comp := fun n x => Path.stepChain
    ((_root_.congrArg (fun z => op z x) (degenerateOn_discrete X e n)).trans (hl x))
  comp_id := fun n x => Path.stepChain
    ((_root_.congrArg (op x) (degenerateOn_discrete X e n)).trans (hr x))
  comp_assoc := fun _ x y z => Path.stepChain (ha x y z)

/-- The natural numbers under addition. -/
noncomputable def natEnrichment : SimplicialEnrichment.{0, 0} Unit :=
  discreteEnrichment Nat 0 (fun x y => x + y) Nat.zero_add Nat.add_zero Nat.add_assoc

/-- Composition there is addition, in every degree. -/
noncomputable def natEnrichment_comp (n : Nat) :
    Path (natEnrichment.comp (a := ()) (b := ()) (c := ()) n (2 : Nat) (3 : Nat))
      (5 : Nat) :=
  Path.refl (5 : Nat)

/-- The interval can't be a mapping space, because it isn't a Kan complex. -/
theorem interval_not_mappingSpace {A : Type u} (M : MappingSpaceData.{u, 0} A) (a b : A) :
    M.map a b ≠ intervalSSet := by
  intro h
  exact interval_not_kan ⟨h ▸ M.kan a b⟩

end SimplicialModel
end Homotopy
end Path
end ComputationalPaths
