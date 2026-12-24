/-
# Computational-path adjunction triangles

This module provides lightweight infrastructure for encoding adjunction
unit/counit triangles directly as computational paths. The zigzag identities
are proved as `RwEq` derivations by explicit rewriting and cancellation.

The unit and the counit are paths, so they are equalities: the two functions of
an `AdjunctionData` are inverse to each other (`AdjunctionData.equiv`), and a
function that isn't bijective has no adjoint in this sense
(`not_left_adjoint_natAbs`). The zigzag identities are no further condition,
because any two paths with the same ends are `RwEq`.
-/

import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Logic.Equiv.Defs

/-!
# Unit and counit data as computational paths

`AdjunctionData C D F G` asks for paths `x = G (F x)` and `F (G y) = y`, so `F` and `G`
are inverse functions (`AdjunctionData.equiv`, `AdjunctionData.adjoint_iff`). This is much
stronger than an adjunction between categories.

- `Zigzag` states the triangle identities as `RwEq`; any two parallel paths are `RwEq`,
  so they add no condition. `zigzag_of_inverse` derives them from assumed inverse laws.
- Examples: `shiftAdjunction` on `Int`, and `not_left_adjoint_natAbs`.
-/

namespace ComputationalPaths
namespace Adjunction

open Path

universe u v

/-- Unit/counit data for an adjunction in computational-path form. -/
structure AdjunctionData (C : Type u) (D : Type v)
    (F : C → D) (G : D → C) where
  unit : ∀ x : C, Path x (G (F x))
  counit : ∀ y : D, Path (F (G y)) y

namespace AdjunctionData

variable {C : Type u} {D : Type v}
variable {F : C → D} {G : D → C}

/-- Left triangle `ε_{F x} ∘ Fηₓ`. -/
noncomputable def leftTriangle (adj : AdjunctionData C D F G) (x : C) : Path (F x) (F x) :=
  Path.trans (Path.congrArg F (adj.unit x)) (adj.counit (F x))

/-- Right triangle `Gεᵧ ∘ η_{G y}`. -/
noncomputable def rightTriangle (adj : AdjunctionData C D F G) (y : D) : Path (G y) (G y) :=
  Path.trans (adj.unit (G y)) (Path.congrArg G (adj.counit y))

/-- Counit components rewrite to inverses of `F`-mapped unit components. -/
noncomputable def LeftCounitInverse (adj : AdjunctionData C D F G) : Type _ :=
  ∀ x : C, RwEq (adj.counit (F x)) (Path.symm (Path.congrArg F (adj.unit x)))

/-- Unit components rewrite to inverses of `G`-mapped counit components. -/
noncomputable def RightUnitInverse (adj : AdjunctionData C D F G) : Type _ :=
  ∀ y : D, RwEq (adj.unit (G y)) (Path.symm (Path.congrArg G (adj.counit y)))

/-- Triangle (zigzag) identities packaged together. -/
structure Zigzag (adj : AdjunctionData C D F G) where
  left : ∀ x : C, RwEq (adj.leftTriangle x) (Path.refl (F x))
  right : ∀ y : D, RwEq (adj.rightTriangle y) (Path.refl (G y))

/-- Left zigzag by explicit rewriting and inverse cancellation. -/
noncomputable def left_zigzag_of_inverse
    (adj : AdjunctionData C D F G)
    (hε : LeftCounitInverse adj) :
    ∀ x : C, RwEq (adj.leftTriangle x) (Path.refl (F x)) := by
  intro x
  change
    RwEq
      (Path.trans (Path.congrArg F (adj.unit x)) (adj.counit (F x)))
      (Path.refl (F x))
  have hrewrite :
      RwEq
        (Path.trans (Path.congrArg F (adj.unit x)) (adj.counit (F x)))
        (Path.trans (Path.congrArg F (adj.unit x))
          (Path.symm (Path.congrArg F (adj.unit x)))) :=
    rweq_trans_congr_right (Path.congrArg F (adj.unit x)) (hε x)
  exact rweq_trans hrewrite (rweq_cmpA_inv_right (Path.congrArg F (adj.unit x)))

/-- Right zigzag by explicit rewriting and inverse cancellation. -/
noncomputable def right_zigzag_of_inverse
    (adj : AdjunctionData C D F G)
    (hη : RightUnitInverse adj) :
    ∀ y : D, RwEq (adj.rightTriangle y) (Path.refl (G y)) := by
  intro y
  change
    RwEq
      (Path.trans (adj.unit (G y)) (Path.congrArg G (adj.counit y)))
      (Path.refl (G y))
  have hrewrite :
      RwEq
        (Path.trans (adj.unit (G y)) (Path.congrArg G (adj.counit y)))
        (Path.trans
          (Path.symm (Path.congrArg G (adj.counit y)))
          (Path.congrArg G (adj.counit y))) :=
    rweq_trans_congr_left (Path.congrArg G (adj.counit y)) (hη y)
  exact rweq_trans hrewrite (rweq_cmpA_inv_left (Path.congrArg G (adj.counit y)))

/-- Build both zigzag identities from inverse-style unit/counit rewrites. -/
noncomputable def zigzag_of_inverse
    (adj : AdjunctionData C D F G)
    (hε : LeftCounitInverse adj)
    (hη : RightUnitInverse adj) :
    Zigzag adj where
  left := left_zigzag_of_inverse (adj := adj) hε
  right := right_zigzag_of_inverse (adj := adj) hη

/-- The two functions of an adjunction are inverse to each other. -/
def equiv (adj : AdjunctionData C D F G) : C ≃ D where
  toFun := F
  invFun := G
  left_inv := fun x => (adj.unit x).toEq.symm
  right_inv := fun y => (adj.counit y).toEq

/-- `F x = y` holds exactly if `x = G y`. -/
theorem adjoint_iff (adj : AdjunctionData C D F G) (x : C) (y : D) : F x = y ↔ x = G y :=
  ⟨fun h => (adj.unit x).toEq.trans (_root_.congrArg G h),
    fun h => (_root_.congrArg F h).trans (adj.counit y).toEq⟩

end AdjunctionData

/-- The shift of the integers by one is adjoint to the shift back. -/
noncomputable def shiftAdjunction : AdjunctionData Int Int (fun n => n + 1) (fun n => n - 1) where
  unit := fun n => Path.stepChain (show n = n + 1 - 1 by omega)
  counit := fun n => Path.stepChain (show n - 1 + 1 = n by omega)

/-- The absolute value has no right adjoint, because 1 and -1 have the same one. -/
theorem not_left_adjoint_natAbs (G : Nat → Int) : IsEmpty (AdjunctionData Int Nat Int.natAbs G) :=
  ⟨fun adj => by
    have h : (1 : Int) = -1 := adj.equiv.injective (show Int.natAbs 1 = Int.natAbs (-1) from rfl)
    exact absurd h (by decide)⟩

end Adjunction
end ComputationalPaths
