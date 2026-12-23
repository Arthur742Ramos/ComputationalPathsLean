/-
# Operadic Algebras

This module formalizes operadic algebras, A-infinity algebras via operads,
E-infinity algebras, and formality in the computational paths framework.

## Key Results

- `AlgOverOperad`: algebras over operads with path-valued equivariance
- `EInfinityOperad`, `EInfinityAlgebra`: E-infinity structures
- `ContractibleOperad`: contractibility of operad spaces
- `Formality`: maps to a complex with zero differentials (quasi-isomorphism isn't recorded)
- `OperadAlgMorphism`: morphisms of operadic algebras

## References

- Loday & Vallette, "Algebraic Operads"
- Stasheff, "Homotopy associativity of H-spaces"
- Kadeishvili, "On the homology theory of fibre spaces"
-/

import ComputationalPaths.Path.Algebra.OperadTheory
import ComputationalPaths.Path.Algebra.AInfinityAlgebra

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace OperadicAlgebra

open OperadTheory
open OperadicStructure

universe u v

/-! ## Algebras over operads with Path witnesses -/

/-- An algebra over a symmetric operad with Path-valued unit law, associativity and
equivariance. -/
structure AlgOverOperad (O : CleanOperad) where
  /-- The carrier type. -/
  carrier : Type u
  /-- The structure map: an arity-n operation acts on n-tuples. -/
  act : {n : Nat} → O.ops n → (Fin n → carrier) → carrier
  /-- Unit law: acting by the operadic unit returns the input. -/
  unit_act : ∀ x : carrier,
    Path (act O.unit (fun _ => x)) x
  /-- Equivariance, witnessed by Path. -/
  equivariant : {n : Nat} → ∀ (σ : Perm n) (θ : O.ops n) (xs : Fin n → carrier),
    Path (act (O.action σ θ) xs) (act θ (xs ∘ σ.toFun))
  /-- A composite acts by substitution, witnessed by Path. -/
  act_comp : {n N : Nat} → ∀ (θ : O.ops n) (k : Fin n → Nat) (φ : ∀ j, O.ops (k j))
    (e : InputLabelling k N) (xs : Fin N → carrier),
    Path (act (O.comp θ k φ e) xs)
      (act θ (fun j => act (φ j) (fun i => xs (e.toFun j i))))

/-- The trivial Path-valued algebra over any operad. -/
noncomputable def AlgOverOperad.trivial (O : CleanOperad) : AlgOverOperad O where
  carrier := Unit
  act := fun _ _ => ()
  unit_act := fun _ => Path.refl ()
  equivariant := fun _ _ _ => Path.refl ()
  act_comp := fun _ _ _ _ _ => Path.refl ()

/-! ## A-infinity algebras from operadic perspective -/

/-- One generating operation, with two inputs. -/
inductive BinaryGenerator : Nat → Type u
  | mul : BinaryGenerator 2

/-- The operad of parenthesizations: binary trees with the leaves numbered by the inputs.  Its
operations of arity `n` are the vertices of the associahedron K_n, one copy for each order of
the inputs.  The operad that governs A-infinity algebras also has the higher faces of the
associahedra, which are not recorded here. -/
noncomputable def associahedraOperad : CleanOperad.{u} :=
  freeOperad ⟨BinaryGenerator⟩

/-- Operations on a type indexed by trees and lists.  This is not an algebra over
`associahedraOperad`, and the length of a list is not tied to the arity of a tree. -/
structure AInfinityOperadic.{u_1} where
  /-- The carrier type. -/
  carrier : Type u
  /-- Multiary multiplication indexed by trees. -/
  mul : AssocTree.{u_1} → List carrier → carrier
  /-- Unit element. -/
  unit : carrier
  /-- The leaf tree acts as the identity. -/
  leaf_act : ∀ x : carrier, Path (mul AssocTree.leaf [x]) x
  /-- Tree composition is compatible with multiplication. -/
  tree_compat : ∀ (t₁ t₂ : AssocTree) (xs : List carrier),
    Path (mul (AssocTree.node t₁ t₂) xs)
      (mul t₁ (xs.take (AssocTree.arity t₁) ++ [mul t₂ (xs.drop (AssocTree.arity t₁))]))

/-! ## E-infinity algebras -/

/-- Contractibility data for an operad: any two operations of the same arity are connected by a
    Path.  A Path carries an equality, so there is at most one operation of each arity. -/
structure ContractibleOperad (O : CleanOperad) where
  /-- Any two operations of the same arity are connected by a Path. -/
  connected : {n : Nat} → ∀ (θ₁ θ₂ : O.ops n), Path θ₁ θ₂

/-- An E-infinity operad: a symmetric operad that is contractible. -/
structure EInfinityOperad.{u_1} extends CleanOperad.{u_1} where
  /-- Contractibility witness. -/
  contractible : ContractibleOperad toCleanOperad

/-- An E-infinity algebra: an algebra over an E-infinity operad. -/
structure EInfinityAlgebra.{u_1, u_2} where
  /-- The underlying E-infinity operad. -/
  operad : EInfinityOperad.{u_1}
  /-- The algebra structure. -/
  algebra : AlgOverOperad.{u_2, _} operad.toCleanOperad

/-- The trivial E-infinity operad (one operation per arity). -/
noncomputable def trivialEInfOperad : EInfinityOperad where
  toCleanOperad := CleanOperad.trivial
  contractible := { connected := fun _ _ => Path.refl () }

/-- The trivial E-infinity algebra. -/
noncomputable def trivialEInfAlgebra : EInfinityAlgebra where
  operad := trivialEInfOperad
  algebra := AlgOverOperad.trivial trivialEInfOperad.toCleanOperad

/-- An E-infinity algebra is commutative up to coherent homotopy.
    The contractibility of the operad ensures that any two ways of
    multiplying elements are connected by a path. -/
noncomputable def einfinity_commutative (E : EInfinityAlgebra) {n : Nat}
    (θ₁ θ₂ : E.operad.ops n) (xs : Fin n → E.algebra.carrier) :
    Path (E.algebra.act θ₁ xs) (E.algebra.act θ₂ xs) :=
  Path.congrArg (fun θ => E.algebra.act θ xs) (E.operad.contractible.connected θ₁ θ₂)

/-! ## Formality -/

/-- A chain complex modeled as graded types with a differential. -/
structure ChainData where
  /-- Objects at each degree. -/
  obj : Nat → Type u
  /-- Zero element at each degree. -/
  zero : ∀ n, obj n
  /-- The differential. -/
  d : ∀ n, obj (n + 1) → obj n
  /-- d ∘ d = 0. -/
  d_squared : ∀ n (x : obj (n + 2)),
    d n (d (n + 1) x) = zero n

/-- A graded type with a zero in each degree, meant as the place for the homology of `C`.  No
relation between it and `C` is recorded, so this is not the homology itself. -/
structure CohomologyData (C : ChainData) where
  /-- The cohomology at each degree. -/
  carrier : Nat → Type u
  /-- Zero in cohomology. -/
  zero : ∀ n, carrier n

/-- Degreewise maps between chain complexes that preserve zero.  That they commute with the
differentials and induce bijections on homology is not recorded, so these are not yet
quasi-isomorphisms. -/
structure QuasiIso (C D : ChainData) where
  /-- The maps. -/
  map : ∀ n, C.obj n → D.obj n
  /-- Preserves zero. -/
  map_zero : ∀ n, map n (C.zero n) = D.zero n

/-- The shape of the data for formality: zero-preserving maps from C to a chain complex with zero
    differentials.  C is formal when the maps are quasi-isomorphisms, which `QuasiIso` does not
    record, so having this structure does not show that C is formal. -/
structure Formality.{u_1, u_2, u_3} (C : ChainData.{u_1}) where
  /-- The cohomology. -/
  cohomology : CohomologyData.{u_2, _} C
  /-- The cohomology as a chain complex with zero differentials. -/
  cohomologyChain : ChainData.{u_3}
  /-- d = 0 in the cohomology chain complex. -/
  d_zero : ∀ n (x : cohomologyChain.obj (n + 1)),
    cohomologyChain.d n x = cohomologyChain.zero n
  /-- The maps to the complex with zero differentials. -/
  qi : QuasiIso C cohomologyChain

/-! ## Morphisms of operadic algebras -/

/-- A morphism of algebras over the same operad. -/
structure OperadAlgMorphism {O : CleanOperad} (A B : AlgOverOperad O) where
  /-- The underlying function. -/
  toFun : A.carrier → B.carrier
  /-- Compatibility with the operad action, witnessed by Path. -/
  map_act : {n : Nat} → ∀ (θ : O.ops n) (xs : Fin n → A.carrier),
    Path (toFun (A.act θ xs)) (B.act θ (toFun ∘ xs))

/-- Identity morphism. -/
noncomputable def OperadAlgMorphism.id {O : CleanOperad} (A : AlgOverOperad O) :
    OperadAlgMorphism A A where
  toFun := _root_.id
  map_act := fun _ _ => Path.refl _

/-- Composition of operadic algebra morphisms. -/
noncomputable def OperadAlgMorphism.comp {O : CleanOperad} {A B C : AlgOverOperad O}
    (g : OperadAlgMorphism B C) (f : OperadAlgMorphism A B) :
    OperadAlgMorphism A C where
  toFun := g.toFun ∘ f.toFun
  map_act := fun θ xs =>
    Path.trans (Path.congrArg g.toFun (f.map_act θ xs)) (g.map_act θ (f.toFun ∘ xs))

/-! ## Summary -/

end OperadicAlgebra
end Algebra
end Path
end ComputationalPaths

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace OperadicAlgebra

theorem operadicAlgebra_trivialAlg_carrier
    (O : _root_.ComputationalPaths.Path.Algebra.OperadTheory.CleanOperad) :
    (AlgOverOperad.trivial O).carrier = Unit := rfl

theorem operadicAlgebra_trivialAlg_act
    (O : _root_.ComputationalPaths.Path.Algebra.OperadTheory.CleanOperad)
    {n : Nat} (θ : O.ops n) (xs : Fin n → (AlgOverOperad.trivial O).carrier) :
    (AlgOverOperad.trivial O).act θ xs = () := rfl

theorem operadicAlgebra_associahedraOperad_unit_fixed :
    associahedraOperad.unit = associahedraOperad.unit := rfl

theorem operadicAlgebra_trivialEInfOperad_unit :
    trivialEInfOperad.unit = () := rfl

theorem operadicAlgebra_trivialEInfAlgebra_operad :
    trivialEInfAlgebra.operad = trivialEInfOperad := rfl

theorem operadicAlgebra_operadAlgMorphism_id_apply
    {O : _root_.ComputationalPaths.Path.Algebra.OperadTheory.CleanOperad}
    (A : AlgOverOperad O) (x : A.carrier) :
    (OperadAlgMorphism.id A).toFun x = x := rfl

theorem operadicAlgebra_operadAlgMorphism_comp_apply
    {O : _root_.ComputationalPaths.Path.Algebra.OperadTheory.CleanOperad}
    {A B C : AlgOverOperad O} (g : OperadAlgMorphism B C)
    (f : OperadAlgMorphism A B) (x : A.carrier) :
    (OperadAlgMorphism.comp g f).toFun x = g.toFun (f.toFun x) := rfl






theorem operadicAlgebra_trivialEInfAlgebra_act {n : Nat}
    (θ : trivialEInfOperad.ops n) (xs : Fin n → trivialEInfAlgebra.algebra.carrier) :
    trivialEInfAlgebra.algebra.act θ xs = () := rfl

end OperadicAlgebra
end Algebra
end Path
end ComputationalPaths
