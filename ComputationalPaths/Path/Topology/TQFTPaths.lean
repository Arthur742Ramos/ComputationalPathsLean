/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Ring

/-!
# TQFTs

This module formalizes two-dimensional topological quantum field theories
(TQFTs) using computational paths. We define cobordism categories and TQFT
functors, and compute the partition functions of closed surfaces from a
commutative Frobenius algebra.

## Mathematical Background

A TQFT is a symmetric monoidal functor from a cobordism category to a target
monoidal category (typically vector spaces). The Atiyah-Segal axioms encode
functoriality, monoidality, and gluing of cobordisms. In dimension two, TQFTs
are classified by commutative Frobenius algebras.

The disjoint union is not part of `CobordismCategory` and `TQFTFunctor`, which are a
plain category and a plain functor. It only enters in `partition_disjoint_union`, for
the numbers of closed surfaces. The classification is not proved.

## Main results

- `partition_disjoint_union`: the partition function is multiplicative
- `neck_cutting`: the gluing formula along a circle
- `torus_partition`: the torus gives the rank of the algebra
- `genusFunctor`: the functor on the cobordisms of a circle with itself
- `dualNumbers_partition`: for the algebra `ℤ[x]/x²` the genera 0, 1, 2 give 0, 2, 0
- `no_dual_basis`: with the wrong counit this algebra is not a Frobenius algebra

## References

- Atiyah, "Topological quantum field theories"
- Segal, "The definition of conformal field theory"
- Kock, "Frobenius algebras and 2D TQFTs"
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace TQFTPaths

universe u v

/-! ## Cobordism categories -/

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- A category, with the names of a category of cobordisms.  Any category is an example: that the
morphisms are cobordisms isn't required, and the monoidal structure given by disjoint union is
not included. -/
structure CobordismCategory where
  /-- The closed manifolds. -/
  Obj : Type u
  /-- The cobordisms. -/
  Hom : Obj → Obj → Type v
  /-- The cylinders. -/
  id : (X : Obj) → Hom X X
  /-- Gluing. -/
  comp : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  /-- Gluing is associative. -/
  assoc : {W X Y Z : Obj} → (f : Hom W X) → (g : Hom X Y) → (h : Hom Y Z) →
    Path (comp (comp f g) h) (comp f (comp g h))
  /-- A cylinder is neutral on the left. -/
  left_id : {X Y : Obj} → (f : Hom X Y) → Path (comp (id X) f) f
  /-- A cylinder is neutral on the right. -/
  right_id : {X Y : Obj} → (f : Hom X Y) → Path (comp f (id Y)) f

/-- Rewrite steps between glued cobordisms. -/
inductive TQFTStep (C : CobordismCategory.{u, v}) :
    {X Y : C.Obj} → C.Hom X Y → C.Hom X Y → Type (max u v)
  /-- Reassociation. -/
  | assoc {W X Y Z : C.Obj} (f : C.Hom W X) (g : C.Hom X Y) (h : C.Hom Y Z) :
      TQFTStep C (C.comp (C.comp f g) h) (C.comp f (C.comp g h))
  /-- A cylinder on the left is removed. -/
  | left_id {X Y : C.Obj} (f : C.Hom X Y) : TQFTStep C (C.comp (C.id X) f) f
  /-- A cylinder on the right is removed. -/
  | right_id {X Y : C.Obj} (f : C.Hom X Y) : TQFTStep C (C.comp f (C.id Y)) f

/-- A step gives a path. -/
noncomputable def tqftStepPath {C : CobordismCategory.{u, v}} {X Y : C.Obj}
    {f g : C.Hom X Y} : TQFTStep C f g → Path f g
  | TQFTStep.assoc f g h => C.assoc f g h
  | TQFTStep.left_id f => C.left_id f
  | TQFTStep.right_id f => C.right_id f

/-- A functor between two such categories.  A TQFT is moreover symmetric monoidal, which is not
recorded here. -/
structure TQFTFunctor (C D : CobordismCategory.{u, v}) where
  /-- The values on manifolds. -/
  objMap : C.Obj → D.Obj
  /-- The values on cobordisms. -/
  morMap : {X Y : C.Obj} → C.Hom X Y → D.Hom (objMap X) (objMap Y)
  /-- Cylinders give identities. -/
  map_id : (X : C.Obj) → Path (morMap (C.id X)) (D.id (objMap X))
  /-- Gluing gives composition. -/
  map_comp : {X Y Z : C.Obj} → (f : C.Hom X Y) → (g : C.Hom Y Z) →
    Path (morMap (C.comp f g)) (D.comp (morMap f) (morMap g))

/-- The connected cobordisms of a circle with itself: their genera add up. -/
noncomputable def genusCategory : CobordismCategory.{0, 0} where
  Obj := Unit
  Hom := fun _ _ => Nat
  id := fun _ => 0
  comp := fun g h => g + h
  assoc := fun f g h => Path.stepChain (Nat.add_assoc f g h)
  left_id := fun f => Path.stepChain (Nat.zero_add f)
  right_id := fun f => Path.stepChain (Nat.add_zero f)

/-- The category of a ring with one object: its elements act by multiplication. -/
noncomputable def ringCategory (A : Type) [CommRing A] : CobordismCategory.{0, 0} where
  Obj := Unit
  Hom := fun _ _ => A
  id := fun _ => 1
  comp := fun a b => a * b
  assoc := fun f g h => Path.stepChain (mul_assoc f g h)
  left_id := fun f => Path.stepChain (one_mul f)
  right_id := fun f => Path.stepChain (mul_one f)

/-! ## Frobenius algebras -/

/-- A commutative Frobenius algebra of rank `n`, by a basis and its dual basis for the
counit. -/
structure FrobeniusAlgebra (A : Type u) [CommRing A] (n : Nat) where
  /-- The counit: the value of a disc. -/
  counit : A →+ Int
  /-- A basis. -/
  basis : Fin n → A
  /-- The dual basis. -/
  dual : Fin n → A
  /-- The bases are dual. -/
  orthogonal : ∀ i j, Path (counit (basis i * dual j)) (if i = j then 1 else 0)
  /-- They span the algebra. -/
  expand : ∀ x, Path x (∑ i, counit (x * basis i) • dual i)

namespace FrobeniusAlgebra

variable {A : Type u} [CommRing A] {n : Nat} (F : FrobeniusAlgebra A n)

/-- The handle element: the value of a torus with a hole. -/
def handle : A :=
  ∑ i, F.basis i * F.dual i

/-- The partition function of a closed connected surface of genus `g`. -/
def surface (g : Nat) : Int :=
  F.counit (F.handle ^ g)

/-- The partition function of a closed surface, given by the genera of its components. -/
def partitionFunction (l : List Nat) : Int :=
  (l.map F.surface).prod

/-- It is multiplicative. -/
noncomputable def partition_disjoint_union (l m : List Nat) :
    Path (F.partitionFunction (l ++ m)) (F.partitionFunction l * F.partitionFunction m) :=
  Path.stepChain (by
    unfold partitionFunction
    rw [List.map_append, List.prod_append])

/-- The torus gives the rank of the algebra. -/
noncomputable def torus_partition : Path (F.surface 1) (n : Int) :=
  Path.stepChain (by
    unfold surface handle
    rw [pow_one, map_sum, Finset.sum_congr rfl (fun i _ => (F.orthogonal i i).toEq)]
    simp)

/-- The pairing of two elements from their pairings with the bases. -/
theorem counit_mul (x y : A) :
    F.counit (x * y) = ∑ i, F.counit (x * F.basis i) * F.counit (F.dual i * y) := by
  conv_lhs => rw [(F.expand x).toEq]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_mul_assoc, map_zsmul, smul_eq_mul]

/-- The gluing formula: a surface of genus `g + h` is cut along a circle into surfaces with
one hole, and one sums over the bases. -/
noncomputable def neck_cutting (g h : Nat) :
    Path (F.surface (g + h))
      (∑ i, F.counit (F.handle ^ g * F.basis i) * F.counit (F.dual i * F.handle ^ h)) :=
  Path.stepChain (by
    unfold surface
    rw [pow_add, F.counit_mul])

end FrobeniusAlgebra

/-- The functor of a Frobenius algebra on the cobordisms of a circle with itself. -/
noncomputable def genusFunctor {A : Type} [CommRing A] {n : Nat} (F : FrobeniusAlgebra A n) :
    TQFTFunctor genusCategory (ringCategory A) where
  objMap := fun _ => ()
  morMap := fun g : Nat => F.handle ^ g
  map_id := fun _ => Path.stepChain (pow_zero F.handle)
  map_comp := fun g h => Path.stepChain (pow_add F.handle g h)

/-! ## Examples -/

/-- The integers with the counit `x ↦ x`. -/
noncomputable def trivialTheory : FrobeniusAlgebra Int 1 where
  counit := AddMonoidHom.id Int
  basis := fun _ => 1
  dual := fun _ => 1
  orthogonal := fun i j => Path.stepChain (by
    rw [Subsingleton.elim i j]
    simp)
  expand := fun x => Path.stepChain (by simp)

/-- All its partition functions are 1. -/
theorem trivialTheory_partition (g : Nat) : trivialTheory.surface g = 1 := by
  have h : trivialTheory.handle = 1 := by
    show (∑ _i : Fin 1, (1 : Int) * 1) = 1
    simp
  unfold FrobeniusAlgebra.surface
  rw [h, one_pow]
  rfl

open DualNumber TrivSqZeroExt

/-- The second coordinate of a dual number. -/
def sndHom : DualNumber Int →+ Int where
  toFun := fun x => snd x
  map_zero' := rfl
  map_add' := fun _ _ => rfl

@[simp] theorem sndHom_apply (x : DualNumber Int) : sndHom x = snd x := rfl

/-- The algebra `ℤ[x]/x²` with the counit that takes the coefficient of `x`: the cohomology of
the sphere. -/
noncomputable def dualNumbers : FrobeniusAlgebra (DualNumber Int) 2 where
  counit := sndHom
  basis := ![1, ε]
  dual := ![ε, 1]
  orthogonal := fun i j => Path.stepChain (by
    fin_cases i <;> fin_cases j <;> simp)
  expand := fun x => Path.stepChain (by
    ext <;> simp [Fin.sum_univ_two])

/-- The handle element is `2 x`. -/
theorem dualNumbers_handle : dualNumbers.handle = 2 • ε := by
  show (∑ i : Fin 2, (![1, ε] : Fin 2 → DualNumber Int) i * (![ε, 1] : Fin 2 →
    DualNumber Int) i) = _
  rw [Fin.sum_univ_two]
  simp [two_mul]

/-- The sphere gives 0, the torus 2, and all other surfaces 0. -/
theorem dualNumbers_partition : dualNumbers.surface 0 = 0 ∧ dualNumbers.surface 1 = 2 ∧
    ∀ g, dualNumbers.surface (g + 2) = 0 := by
  refine ⟨?_, dualNumbers.torus_partition.toEq, fun g => ?_⟩
  · unfold FrobeniusAlgebra.surface
    rw [pow_zero]
    rfl
  · unfold FrobeniusAlgebra.surface
    have h : dualNumbers.handle ^ 2 = 0 := by
      rw [dualNumbers_handle, pow_two, smul_mul_smul_comm, DualNumber.eps_mul_eps, smul_zero]
    rw [pow_add, h, mul_zero, map_zero]

/-- With the counit that takes the constant coefficient there are no dual bases, because the
pairing of `x` with everything is 0. -/
theorem no_dual_basis {n : Nat} (F : FrobeniusAlgebra (DualNumber Int) n)
    (h : ∀ x, F.counit x = fst x) : False := by
  have h1 := (F.expand ε).toEq
  have h2 : ∀ i, F.counit (ε * F.basis i) = 0 := by
    intro i
    rw [h]
    simp
  rw [Finset.sum_congr rfl (fun i _ => by rw [h2 i, zero_smul]), Finset.sum_const_zero] at h1
  have h3 := _root_.congrArg snd h1
  simp at h3

end TQFTPaths
end Topology
end Path
end ComputationalPaths
