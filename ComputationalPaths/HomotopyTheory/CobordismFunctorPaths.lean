/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Ring.Int.Defs

/-!
# Cobordism functors

A topological field theory in the sense of Atiyah is a symmetric monoidal functor from a category
of cobordisms, with disjoint union as tensor product, to vector spaces. This module defines
symmetric monoidal categories and symmetric monoidal functors with `Path`-valued laws, and gives
Step-based path chains for functoriality.

`CobordismCategory` is the structure that a category of cobordisms has. Every symmetric monoidal
category is an example, and no category of manifolds and cobordisms is constructed here. The
example `eulerCobordisms` keeps from a cobordism between circles only its Euler characteristic,
which is added under gluing along circles and under disjoint union.

## Key Results

- `CobordismCategory`, `CobordismFunctor`: symmetric monoidal categories and functors
- `eulerTheory`: for an element `t` of an abelian group, the theory with the value `t^χ`
- `eulerTheory_surface`: its value on a closed surface of genus `g` is `t^(2 - 2g)`
- `constant_not_monoidal`: a functor that doesn't respect the tensor product is excluded

## References

- Atiyah, "Topological quantum field theories"
- Mac Lane, "Categories for the Working Mathematician", Chapter XI
-/

namespace ComputationalPaths
namespace TFT
namespace CobordismFunctorPaths

open Path

universe u₁ v₁ u₂ v₂

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- A symmetric monoidal category, which is the structure of a category of cobordisms: `comp` is
gluing and `tensorObj`, `tensorHom` are disjoint union. Composites are written in the order of the
arrows. -/
structure CobordismCategory where
  Obj : Type u₁
  Hom : Obj → Obj → Type v₁
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  assoc : {W X Y Z : Obj} → (f : Hom W X) → (g : Hom X Y) → (h : Hom Y Z) →
    Path (comp (comp f g) h) (comp f (comp g h))
  left_id : {X Y : Obj} → (f : Hom X Y) → Path (comp (id X) f) f
  right_id : {X Y : Obj} → (f : Hom X Y) → Path (comp f (id Y)) f
  unitObj : Obj
  tensorObj : Obj → Obj → Obj
  tensorHom : {X Y X' Y' : Obj} → Hom X Y → Hom X' Y' → Hom (tensorObj X X') (tensorObj Y Y')
  tensor_id : (X Y : Obj) → Path (tensorHom (id X) (id Y)) (id (tensorObj X Y))
  tensor_comp : {X Y Z X' Y' Z' : Obj} → (f : Hom X Y) → (g : Hom Y Z) → (f' : Hom X' Y') →
    (g' : Hom Y' Z') →
    Path (tensorHom (comp f g) (comp f' g')) (comp (tensorHom f f') (tensorHom g g'))
  associator : (X Y Z : Obj) →
    Hom (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
  associatorInv : (X Y Z : Obj) →
    Hom (tensorObj X (tensorObj Y Z)) (tensorObj (tensorObj X Y) Z)
  associator_inv : (X Y Z : Obj) →
    Path (comp (associator X Y Z) (associatorInv X Y Z)) (id _)
  inv_associator : (X Y Z : Obj) →
    Path (comp (associatorInv X Y Z) (associator X Y Z)) (id _)
  associator_natural : {X Y Z X' Y' Z' : Obj} → (f : Hom X X') → (g : Hom Y Y') → (h : Hom Z Z') →
    Path (comp (tensorHom (tensorHom f g) h) (associator X' Y' Z'))
      (comp (associator X Y Z) (tensorHom f (tensorHom g h)))
  leftUnitor : (X : Obj) → Hom (tensorObj unitObj X) X
  leftUnitorInv : (X : Obj) → Hom X (tensorObj unitObj X)
  leftUnitor_inv : (X : Obj) → Path (comp (leftUnitor X) (leftUnitorInv X)) (id _)
  inv_leftUnitor : (X : Obj) → Path (comp (leftUnitorInv X) (leftUnitor X)) (id _)
  leftUnitor_natural : {X Y : Obj} → (f : Hom X Y) →
    Path (comp (tensorHom (id unitObj) f) (leftUnitor Y)) (comp (leftUnitor X) f)
  rightUnitor : (X : Obj) → Hom (tensorObj X unitObj) X
  rightUnitorInv : (X : Obj) → Hom X (tensorObj X unitObj)
  rightUnitor_inv : (X : Obj) → Path (comp (rightUnitor X) (rightUnitorInv X)) (id _)
  inv_rightUnitor : (X : Obj) → Path (comp (rightUnitorInv X) (rightUnitor X)) (id _)
  rightUnitor_natural : {X Y : Obj} → (f : Hom X Y) →
    Path (comp (tensorHom f (id unitObj)) (rightUnitor Y)) (comp (rightUnitor X) f)
  pentagon : (W X Y Z : Obj) →
    Path
      (comp (comp (tensorHom (associator W X Y) (id Z)) (associator W (tensorObj X Y) Z))
        (tensorHom (id W) (associator X Y Z)))
      (comp (associator (tensorObj W X) Y Z) (associator W X (tensorObj Y Z)))
  triangle : (X Y : Obj) →
    Path (comp (associator X unitObj Y) (tensorHom (id X) (leftUnitor Y)))
      (tensorHom (rightUnitor X) (id Y))
  braiding : (X Y : Obj) → Hom (tensorObj X Y) (tensorObj Y X)
  braiding_natural : {X Y X' Y' : Obj} → (f : Hom X X') → (g : Hom Y Y') →
    Path (comp (tensorHom f g) (braiding X' Y')) (comp (braiding X Y) (tensorHom g f))
  symmetry : (X Y : Obj) → Path (comp (braiding X Y) (braiding Y X)) (id _)
  hexagon : (X Y Z : Obj) →
    Path
      (comp (comp (associator X Y Z) (braiding X (tensorObj Y Z))) (associator Y Z X))
      (comp (comp (tensorHom (braiding X Y) (id Z)) (associator Y X Z))
        (tensorHom (id Y) (braiding X Z)))

/-- A symmetric monoidal functor: it preserves identities and gluing, and it has isomorphisms
`1 → F 1` and `F X ⊗ F Y → F (X ⊗ Y)` that are natural and compatible with the associators, the
units and the braidings. -/
structure CobordismFunctor (C : CobordismCategory.{u₁, v₁})
    (D : CobordismCategory.{u₂, v₂}) where
  objMap : C.Obj → D.Obj
  morMap : {X Y : C.Obj} → C.Hom X Y → D.Hom (objMap X) (objMap Y)
  map_id : (X : C.Obj) → Path (morMap (C.id X)) (D.id (objMap X))
  map_comp : {X Y Z : C.Obj} → (f : C.Hom X Y) → (g : C.Hom Y Z) →
    Path (morMap (C.comp f g)) (D.comp (morMap f) (morMap g))
  unitIso : D.Hom D.unitObj (objMap C.unitObj)
  unitIsoInv : D.Hom (objMap C.unitObj) D.unitObj
  unitIso_inv : Path (D.comp unitIso unitIsoInv) (D.id _)
  inv_unitIso : Path (D.comp unitIsoInv unitIso) (D.id _)
  tensorIso : (X Y : C.Obj) → D.Hom (D.tensorObj (objMap X) (objMap Y)) (objMap (C.tensorObj X Y))
  tensorIsoInv : (X Y : C.Obj) →
    D.Hom (objMap (C.tensorObj X Y)) (D.tensorObj (objMap X) (objMap Y))
  tensorIso_inv : (X Y : C.Obj) → Path (D.comp (tensorIso X Y) (tensorIsoInv X Y)) (D.id _)
  inv_tensorIso : (X Y : C.Obj) → Path (D.comp (tensorIsoInv X Y) (tensorIso X Y)) (D.id _)
  tensorIso_natural : {X Y X' Y' : C.Obj} → (f : C.Hom X X') → (g : C.Hom Y Y') →
    Path (D.comp (D.tensorHom (morMap f) (morMap g)) (tensorIso X' Y'))
      (D.comp (tensorIso X Y) (morMap (C.tensorHom f g)))
  map_associator : (X Y Z : C.Obj) →
    Path
      (D.comp (D.comp (D.tensorHom (tensorIso X Y) (D.id (objMap Z)))
        (tensorIso (C.tensorObj X Y) Z)) (morMap (C.associator X Y Z)))
      (D.comp (D.comp (D.associator (objMap X) (objMap Y) (objMap Z))
        (D.tensorHom (D.id (objMap X)) (tensorIso Y Z))) (tensorIso X (C.tensorObj Y Z)))
  map_leftUnitor : (X : C.Obj) →
    Path
      (D.comp (D.comp (D.tensorHom unitIso (D.id (objMap X))) (tensorIso C.unitObj X))
        (morMap (C.leftUnitor X)))
      (D.leftUnitor (objMap X))
  map_rightUnitor : (X : C.Obj) →
    Path
      (D.comp (D.comp (D.tensorHom (D.id (objMap X)) unitIso) (tensorIso X C.unitObj))
        (morMap (C.rightUnitor X)))
      (D.rightUnitor (objMap X))
  map_braiding : (X Y : C.Obj) →
    Path (D.comp (tensorIso X Y) (morMap (C.braiding X Y)))
      (D.comp (D.braiding (objMap X) (objMap Y)) (tensorIso Y X))

namespace CobordismFunctor

variable {C : CobordismCategory.{u₁, v₁}} {D : CobordismCategory.{u₂, v₂}}
variable (F : CobordismFunctor C D)

/-- Step witness: right-unit normalization for mapped identities. -/
noncomputable def mapId_step (X : C.Obj) :
    Path.Step
      (Path.trans (F.map_id X) (Path.refl (D.id (F.objMap X))))
      (F.map_id X) :=
  Path.Step.trans_refl_right (F.map_id X)

/-- The path `map_id`, composed with the reflexive path, reduces to itself. -/
noncomputable def mapId_rweq (X : C.Obj) :
    RwEq
      (Path.trans (F.map_id X) (Path.refl (D.id (F.objMap X))))
      (F.map_id X) :=
  rweq_of_step (F.mapId_step X)

/-- Middle leg in the functorial gluing coherence chain. -/
noncomputable def mapCompMiddle {W X Y Z : C.Obj}
    (f : C.Hom W X) (g : C.Hom X Y) (h : C.Hom Y Z) :
    Path
      (D.comp (F.morMap (C.comp f g)) (F.morMap h))
      (D.comp (D.comp (F.morMap f) (F.morMap g)) (F.morMap h)) :=
  Path.congrArg (fun t => D.comp t (F.morMap h)) (F.map_comp f g)

/-- Final leg in the functorial gluing coherence chain. -/
noncomputable def mapCompLast {W X Y Z : C.Obj}
    (f : C.Hom W X) (g : C.Hom X Y) (h : C.Hom Y Z) :
    Path
      (D.comp (D.comp (F.morMap f) (F.morMap g)) (F.morMap h))
      (D.comp (F.morMap f) (D.comp (F.morMap g) (F.morMap h))) :=
  D.assoc (F.morMap f) (F.morMap g) (F.morMap h)

/-- Left-associated threefold coherence chain for mapped composition. -/
noncomputable def mapCompChainLeft {W X Y Z : C.Obj}
    (f : C.Hom W X) (g : C.Hom X Y) (h : C.Hom Y Z) :
    Path
      (F.morMap (C.comp (C.comp f g) h))
      (D.comp (F.morMap f) (D.comp (F.morMap g) (F.morMap h))) :=
  Path.trans
    (Path.trans (F.map_comp (C.comp f g) h) (F.mapCompMiddle f g h))
    (F.mapCompLast f g h)

/-- Right-associated threefold coherence chain for mapped composition. -/
noncomputable def mapCompChainRight {W X Y Z : C.Obj}
    (f : C.Hom W X) (g : C.Hom X Y) (h : C.Hom Y Z) :
    Path
      (F.morMap (C.comp (C.comp f g) h))
      (D.comp (F.morMap f) (D.comp (F.morMap g) (F.morMap h))) :=
  Path.trans
    (F.map_comp (C.comp f g) h)
    (Path.trans (F.mapCompMiddle f g h) (F.mapCompLast f g h))

/-- Associativity of the coherence chain as a primitive Step witness. -/
noncomputable def mapComp_assoc_step {W X Y Z : C.Obj}
    (f : C.Hom W X) (g : C.Hom X Y) (h : C.Hom Y Z) :
    Path.Step (F.mapCompChainLeft f g h) (F.mapCompChainRight f g h) := by
  simpa [mapCompChainLeft, mapCompChainRight] using
    (Path.Step.trans_assoc
      (F.map_comp (C.comp f g) h)
      (F.mapCompMiddle f g h)
      (F.mapCompLast f g h))

/-- Rewrite-equivalence form of functorial coherence associativity. -/
noncomputable def mapComp_assoc_rweq {W X Y Z : C.Obj}
    (f : C.Hom W X) (g : C.Hom X Y) (h : C.Hom Y Z) :
    RwEq (F.mapCompChainLeft f g h) (F.mapCompChainRight f g h) :=
  rweq_of_step (F.mapComp_assoc_step f g h)

/-- The inverse of `mapCompChainRight`, composed with it, is trivial. -/
noncomputable def mapComp_cancel_rweq {W X Y Z : C.Obj}
    (f : C.Hom W X) (g : C.Hom X Y) (h : C.Hom Y Z) :
    RwEq
      (Path.trans (Path.symm (F.mapCompChainRight f g h)) (F.mapCompChainRight f g h))
      (Path.refl (D.comp (F.morMap f) (D.comp (F.morMap g) (F.morMap h)))) :=
  rweq_cmpA_inv_left (F.mapCompChainRight f g h)

end CobordismFunctor

/-! ## Euler characteristics -/

/-- A symmetric monoidal category made from an abelian group `G` and a type `S` of objects with any
operation as tensor product: every set of morphisms is `G`, and both composition and tensor product
multiply. All structural isomorphisms are 1. -/
noncomputable def scalars (S : Type u₁) (unit : S) (tensor : S → S → S) (G : Type v₁)
    [CommGroup G] : CobordismCategory where
  Obj := S
  Hom := fun _ _ => G
  id := fun _ => 1
  comp := fun f g => f * g
  assoc := fun f g h => Path.stepChain (mul_assoc f g h)
  left_id := fun f => Path.stepChain (one_mul f)
  right_id := fun f => Path.stepChain (mul_one f)
  unitObj := unit
  tensorObj := tensor
  tensorHom := fun f g => f * g
  tensor_id := fun _ _ => Path.stepChain (one_mul _)
  tensor_comp := fun f g f' g' => Path.stepChain (mul_mul_mul_comm f g f' g')
  associator := fun _ _ _ => 1
  associatorInv := fun _ _ _ => 1
  associator_inv := fun _ _ _ => Path.stepChain (one_mul _)
  inv_associator := fun _ _ _ => Path.stepChain (one_mul _)
  associator_natural := fun f g h => Path.stepChain (by rw [mul_one, one_mul, mul_assoc])
  leftUnitor := fun _ => 1
  leftUnitorInv := fun _ => 1
  leftUnitor_inv := fun _ => Path.stepChain (one_mul _)
  inv_leftUnitor := fun _ => Path.stepChain (one_mul _)
  leftUnitor_natural := fun f => Path.stepChain (mul_one _)
  rightUnitor := fun _ => 1
  rightUnitorInv := fun _ => 1
  rightUnitor_inv := fun _ => Path.stepChain (one_mul _)
  inv_rightUnitor := fun _ => Path.stepChain (one_mul _)
  rightUnitor_natural := fun f => Path.stepChain (by rw [mul_one, mul_one, one_mul])
  pentagon := fun _ _ _ _ => Path.stepChain (by simp only [mul_one])
  triangle := fun _ _ => Path.stepChain (by simp only [mul_one])
  braiding := fun _ _ => 1
  braiding_natural := fun f g => Path.stepChain (by rw [mul_one, one_mul, mul_comm])
  symmetry := fun _ _ => Path.stepChain (one_mul _)
  hexagon := fun _ _ _ => Path.stepChain (by simp only [mul_one])

/-- Cobordisms between circles, of which only the Euler characteristic is kept. The object `n`
stands for `n` circles and a morphism is an integer, written multiplicatively. The Euler
characteristic of the circle is 0, so it is added when surfaces are glued along circles, and the
cylinder, which is the identity, has the value 0. Integers that belong to no surface are not
excluded. -/
noncomputable def eulerCobordisms : CobordismCategory :=
  scalars Nat 0 (fun m n => m + n) (Multiplicative Int)

/-- The Euler characteristic of a morphism. -/
def euler {m n : eulerCobordisms.Obj} (f : eulerCobordisms.Hom m n) : Int :=
  (Multiplicative.toAdd : Multiplicative Int ≃ Int) f

/-- The disc as a cobordism from no circle to one, with Euler characteristic 1. -/
def disc : eulerCobordisms.Hom (0 : Nat) (1 : Nat) := Multiplicative.ofAdd (1 : Int)

/-- The disc as a cobordism from one circle to none. -/
def codisc : eulerCobordisms.Hom (1 : Nat) (0 : Nat) := Multiplicative.ofAdd (1 : Int)

/-- The torus with two holes as a cobordism from one circle to one, with Euler characteristic
`-2`. -/
def handle : eulerCobordisms.Hom (1 : Nat) (1 : Nat) := Multiplicative.ofAdd (-2 : Int)

/-- `g` handles glued in a row. -/
noncomputable def handles : Nat → eulerCobordisms.Hom (1 : Nat) (1 : Nat)
  | 0 => eulerCobordisms.id (1 : Nat)
  | g + 1 => eulerCobordisms.comp (handles g) handle

/-- The closed surface of genus `g`: two discs and `g` handles. -/
noncomputable def surface (g : Nat) : eulerCobordisms.Hom (0 : Nat) (0 : Nat) :=
  eulerCobordisms.comp (eulerCobordisms.comp disc (handles g)) codisc

/-- The Euler characteristic of the closed surface of genus `g` is `2 - 2g`. -/
noncomputable def surface_euler (g : Nat) :
    Path (euler (surface g)) (2 - 2 * (g : Int)) :=
  Path.stepChain (by
    have h : ∀ g : Nat, euler (handles g) = -2 * (g : Int) := by
      intro g
      induction g with
      | zero => rfl
      | succ g ih =>
        show euler (handles g) + -2 = _
        rw [ih]
        push_cast
        omega
    show 1 + euler (handles g) + 1 = _
    rw [h]
    omega)

/-- The theory with the value `t^χ` on a cobordism with Euler characteristic `χ`. Every object goes
to the one object of the target. -/
noncomputable def eulerTheory {G : Type v₂} [CommGroup G] (t : G) :
    CobordismFunctor eulerCobordisms
      (scalars PUnit.{u₂ + 1} PUnit.unit (fun _ _ => PUnit.unit) G) where
  objMap := fun _ => PUnit.unit
  morMap := fun f => t ^ euler f
  map_id := fun _ => Path.stepChain (zpow_zero t)
  map_comp := fun f g => Path.stepChain (zpow_add t _ _)
  unitIso := (1 : G)
  unitIsoInv := (1 : G)
  unitIso_inv := Path.stepChain (one_mul (1 : G))
  inv_unitIso := Path.stepChain (one_mul (1 : G))
  tensorIso := fun _ _ => (1 : G)
  tensorIsoInv := fun _ _ => (1 : G)
  tensorIso_inv := fun _ _ => Path.stepChain (one_mul (1 : G))
  inv_tensorIso := fun _ _ => Path.stepChain (one_mul (1 : G))
  tensorIso_natural := fun f g => Path.stepChain (by
    show t ^ euler f * t ^ euler g * 1 = 1 * t ^ (euler f + euler g)
    rw [zpow_add, mul_one, one_mul])
  map_associator := fun _ _ _ => Path.stepChain (by
    show (1 : G) * 1 * 1 * t ^ (0 : Int) = 1 * (1 * 1) * 1
    simp only [zpow_zero, mul_one])
  map_leftUnitor := fun _ => Path.stepChain (by
    show (1 : G) * 1 * 1 * t ^ (0 : Int) = 1
    simp only [zpow_zero, mul_one])
  map_rightUnitor := fun _ => Path.stepChain (by
    show (1 : G) * 1 * 1 * t ^ (0 : Int) = 1
    simp only [zpow_zero, mul_one])
  map_braiding := fun _ _ => Path.stepChain (by
    show (1 : G) * t ^ (0 : Int) = 1 * 1
    rw [zpow_zero])

/-- The value of the theory on the closed surface of genus `g` is `t^(2 - 2g)`. -/
noncomputable def eulerTheory_surface {G : Type v₂} [CommGroup G] (t : G) (g : Nat) :
    Path ((eulerTheory.{u₂} t).morMap (surface g) : G) (t ^ (2 - 2 * (g : Int))) :=
  Path.congrArg (fun k : Int => t ^ k) (surface_euler g)

/-! ## A functor that isn't monoidal -/

/-- The natural numbers with only the identities as morphisms and addition as tensor product. -/
noncomputable def discreteNat : CobordismCategory where
  Obj := Nat
  Hom := fun m n => PLift (m = n)
  id := fun _ => ⟨rfl⟩
  comp := fun f g => ⟨f.down.trans g.down⟩
  assoc := fun _ _ _ => Path.refl _
  left_id := fun _ => Path.refl _
  right_id := fun _ => Path.refl _
  unitObj := 0
  tensorObj := fun m n => m + n
  tensorHom := fun f g => ⟨by rw [f.down, g.down]⟩
  tensor_id := fun _ _ => Path.refl _
  tensor_comp := fun _ _ _ _ => Path.refl _
  associator := fun _ _ _ => ⟨Nat.add_assoc _ _ _⟩
  associatorInv := fun _ _ _ => ⟨(Nat.add_assoc _ _ _).symm⟩
  associator_inv := fun _ _ _ => Path.refl _
  inv_associator := fun _ _ _ => Path.refl _
  associator_natural := fun _ _ _ => Path.refl _
  leftUnitor := fun _ => ⟨Nat.zero_add _⟩
  leftUnitorInv := fun _ => ⟨(Nat.zero_add _).symm⟩
  leftUnitor_inv := fun _ => Path.refl _
  inv_leftUnitor := fun _ => Path.refl _
  leftUnitor_natural := fun _ => Path.refl _
  rightUnitor := fun _ => ⟨Nat.add_zero _⟩
  rightUnitorInv := fun _ => ⟨(Nat.add_zero _).symm⟩
  rightUnitor_inv := fun _ => Path.refl _
  inv_rightUnitor := fun _ => Path.refl _
  rightUnitor_natural := fun _ => Path.refl _
  pentagon := fun _ _ _ _ => Path.refl _
  triangle := fun _ _ => Path.refl _
  braiding := fun _ _ => ⟨Nat.add_comm _ _⟩
  braiding_natural := fun _ _ => Path.refl _
  symmetry := fun _ _ => Path.refl _
  hexagon := fun _ _ _ => Path.refl _

/-- The functor that sends every object of `discreteNat` to 1 preserves identities and composites,
but it can't be made monoidal, since the unit 0 isn't isomorphic to 1. -/
theorem constant_not_monoidal :
    ¬ ∃ F : CobordismFunctor discreteNat discreteNat, F.objMap = fun _ : Nat => (1 : Nat) := by
  rintro ⟨F, h⟩
  have h1 : (0 : Nat) = F.objMap (0 : Nat) := F.unitIso.down
  rw [h] at h1
  exact absurd h1 (by decide)

end CobordismFunctorPaths
end TFT
end ComputationalPaths
