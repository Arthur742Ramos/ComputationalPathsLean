/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# Lie Algebra Representations

This module formalizes Lie algebra representations using computational paths:
Lie algebras over the integers and their representations, the adjoint
representation, the shift of weights by a root vector, and the root systems of
rank two with the braid relations of their reflections. Verma modules for `sl₂`
are in `CategoryO`.

## Key Constructions

| Definition/Theorem        | Description                                       |
|---------------------------|---------------------------------------------------|
| `LieAlgebra`              | Lie algebra with Path-valued axioms               |
| `LieAlgebra.ofRing`       | The commutator of a ring                          |
| `LieAlgebraRep`           | Lie algebra representation                        |
| `adjoint`                 | The adjoint representation                        |
| `LieAlgebraRep.weight_add` | A root vector shifts the weight                  |
| `reflect₁`, `reflect₂`    | The reflections of a root system of rank two      |
| `reflection_square`       | They are involutions                              |
| `braid_A2`, `braid_B2`, `braid_G2` | Their braid relations                    |
| `reflections_not_commute` | They don't commute                                |
| `roots_closed`            | The roots of the three types are closed under them |

## References

- Humphreys, "Introduction to Lie Algebras and Representation Theory"
- Bernstein–Gelfand–Gelfand, "Differential Operators on the Base Affine Space"
-/

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace LieAlgebraReps

universe u v

/-! ## Lie algebras -/

/-- A Lie algebra over the integers. -/
structure LieAlgebra (𝔤 : Type u) [AddCommGroup 𝔤] where
  /-- The bracket. -/
  bracket : 𝔤 →+ 𝔤 →+ 𝔤
  /-- The bracket of an element with itself is zero. -/
  bracket_self : ∀ x, Path (bracket x x) 0
  /-- The Jacobi identity. -/
  jacobi : ∀ x y z,
    Path (bracket x (bracket y z) + (bracket y (bracket z x) + bracket z (bracket x y))) 0

namespace LieAlgebra

variable {𝔤 : Type u} [AddCommGroup 𝔤] (L : LieAlgebra 𝔤)

/-- The bracket is antisymmetric. -/
noncomputable def antisymm (x y : 𝔤) : Path (L.bracket x y) (-L.bracket y x) :=
  Path.stepChain (by
    have h := (L.bracket_self (x + y)).toEq
    rw [map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply,
      (L.bracket_self x).toEq, (L.bracket_self y).toEq, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h)

/-- The commutator of a ring. -/
noncomputable def ofRing (A : Type u) [Ring A] : LieAlgebra A where
  bracket := AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => x * y - y * x) (fun y z => by
    noncomm_ring)) (fun x y => by
    ext z
    show (x + y) * z - z * (x + y) = (x * z - z * x) + (y * z - z * y)
    noncomm_ring)
  bracket_self := fun x => Path.stepChain (sub_self (x * x))
  jacobi := fun x y z => Path.stepChain (by
    show x * (y * z - z * y) - (y * z - z * y) * x + (y * (z * x - x * z) - (z * x - x * z) * y +
      (z * (x * y - y * x) - (x * y - y * x) * z)) = 0
    noncomm_ring)

end LieAlgebra

/-! ## Representations -/

/-- A representation of a Lie algebra. -/
structure LieAlgebraRep {𝔤 : Type u} [AddCommGroup 𝔤] (L : LieAlgebra 𝔤) (V : Type v)
    [AddCommGroup V] where
  /-- The action. -/
  action : 𝔤 →+ V →+ V
  /-- The bracket acts by the commutator. -/
  bracket_action : ∀ x y v,
    Path (action (L.bracket x y) v) (action x (action y v) - action y (action x v))

/-- The adjoint representation.  Its law is the Jacobi identity. -/
noncomputable def adjoint {𝔤 : Type u} [AddCommGroup 𝔤] (L : LieAlgebra 𝔤) :
    LieAlgebraRep L 𝔤 where
  action := L.bracket
  bracket_action := fun x y z => Path.stepChain (by
    have h := (L.jacobi x y z).toEq
    rw [(L.antisymm z (L.bracket x y)).toEq, (L.antisymm z x).toEq, map_neg] at h
    rw [← sub_eq_zero, ← neg_eq_zero, ← h]
    abel)

namespace LieAlgebraRep

variable {𝔤 : Type u} [AddCommGroup 𝔤] {L : LieAlgebra 𝔤} {V : Type v} [AddCommGroup V]
  (ρ : LieAlgebraRep L V)

/-- A vector has the weight `n` for an element `h`. -/
def HasWeight (h : 𝔤) (n : Int) (v : V) : Prop := ρ.action h v = n • v

/-- If `x` has the weight `k` in the adjoint representation, then it maps vectors of weight `n`
to vectors of weight `n + k`. -/
theorem weight_add {h x : 𝔤} {k n : Int} {v : V} (hx : (adjoint L).HasWeight h k x)
    (hv : ρ.HasWeight h n v) : ρ.HasWeight h (n + k) (ρ.action x v) := by
  have h1 := (ρ.bracket_action h x v).toEq
  have h2 : L.bracket h x = k • x := hx
  have h3 : ρ.action h v = n • v := hv
  show ρ.action h (ρ.action x v) = (n + k) • ρ.action x v
  rw [h2, h3, map_zsmul, map_zsmul, AddMonoidHom.zsmul_apply] at h1
  rw [add_smul, eq_add_of_sub_eq h1.symm, add_comm]

end LieAlgebraRep

/-! ## Root systems of rank two -/

/-- The first reflection of the root lattice with the simple roots as its basis.  The number `a`
is minus the pairing of the second simple root with the first coroot. -/
def reflect₁ (a : Int) (v : Int × Int) : Int × Int := (-v.1 + a * v.2, v.2)

/-- The second reflection. -/
def reflect₂ (b : Int) (v : Int × Int) : Int × Int := (v.1, -v.2 + b * v.1)

/-- The reflections are involutions, and each changes the sign of its root. -/
theorem reflection_square (a b : Int) (v : Int × Int) :
    reflect₁ a (reflect₁ a v) = v ∧ reflect₂ b (reflect₂ b v) = v ∧
      reflect₁ a (1, 0) = (-1, 0) ∧ reflect₂ b (0, 1) = (0, -1) := by
  refine ⟨Prod.ext ?_ rfl, Prod.ext rfl ?_, ?_, ?_⟩
  · show -(-v.1 + a * v.2) + a * v.2 = v.1
    omega
  · show -(-v.2 + b * v.1) + b * v.1 = v.2
    omega
  · simp [reflect₁]
  · simp [reflect₂]

/-- The product of the two reflections. -/
def coxeter (a b : Int) (v : Int × Int) : Int × Int := reflect₁ a (reflect₂ b v)

/-- Type A₂: the reflections satisfy the braid relation of length 3. -/
noncomputable def braid_A2 (v : Int × Int) :
    Path (reflect₁ 1 (reflect₂ 1 (reflect₁ 1 v))) (reflect₂ 1 (reflect₁ 1 (reflect₂ 1 v))) :=
  Path.stepChain (by
    refine Prod.ext ?_ ?_ <;> simp only [reflect₁, reflect₂] <;> omega)

/-- Type B₂: the braid relation has length 4. -/
noncomputable def braid_B2 (v : Int × Int) :
    Path (reflect₁ 2 (reflect₂ 1 (reflect₁ 2 (reflect₂ 1 v))))
      (reflect₂ 1 (reflect₁ 2 (reflect₂ 1 (reflect₁ 2 v)))) :=
  Path.stepChain (by
    refine Prod.ext ?_ ?_ <;> simp only [reflect₁, reflect₂] <;> omega)

/-- Type G₂: the braid relation has length 6. -/
noncomputable def braid_G2 (v : Int × Int) :
    Path (coxeter 3 1 (coxeter 3 1 (coxeter 3 1 v)))
      (reflect₂ 1 (reflect₁ 3 (reflect₂ 1 (reflect₁ 3 (reflect₂ 1 (reflect₁ 3 v)))))) :=
  Path.stepChain (by
    refine Prod.ext ?_ ?_ <;> simp only [coxeter, reflect₁, reflect₂] <;> omega)

/-- The reflections don't commute if the simple roots aren't orthogonal, and the relation of
type A₂ fails in type B₂. -/
theorem reflections_not_commute :
    reflect₁ 1 (reflect₂ 1 (1, 0)) ≠ reflect₂ 1 (reflect₁ 1 (1, 0)) ∧
      reflect₁ 2 (reflect₂ 1 (reflect₁ 2 (1, 0))) ≠
        reflect₂ 1 (reflect₁ 2 (reflect₂ 1 (1, 0))) := by
  decide

/-- The positive roots of the types A₂, B₂ and G₂, where `a` is 1, 2 or 3. -/
def positiveRoots : Int → List (Int × Int)
  | 1 => [(1, 0), (0, 1), (1, 1)]
  | 2 => [(1, 0), (0, 1), (1, 1), (2, 1)]
  | 3 => [(1, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2)]
  | _ => []

/-- The positive roots and their negatives. -/
def roots (a : Int) : List (Int × Int) :=
  positiveRoots a ++ (positiveRoots a).map (fun v => (-v.1, -v.2))

/-- The roots are closed under both reflections, and a reflection makes only its own positive
root negative. -/
theorem roots_closed : ∀ a ∈ [1, 2, 3],
    (∀ v ∈ roots a, reflect₁ a v ∈ roots a ∧ reflect₂ 1 v ∈ roots a) ∧
      ∀ v ∈ positiveRoots a, (reflect₁ a v ∈ positiveRoots a ↔ v ≠ (1, 0)) ∧
        (reflect₂ 1 v ∈ positiveRoots a ↔ v ≠ (0, 1)) := by
  have nil_all {α : Type} (p : α → Prop) :
      (∀ x ∈ ([] : List α), p x) ↔ True :=
    ⟨fun _ => trivial, fun _ => List.forall_mem_nil p⟩
  simp only [List.forall_mem_cons, nil_all, and_true, roots, positiveRoots,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  repeat' apply And.intro
  all_goals decide

/-- For the product 4 of the two numbers the group is infinite: the product of the reflections
adds a multiple of a fixed vector. -/
theorem affine_infinite (n : Nat) :
    (coxeter 2 2)^[n] (1, 0) = (2 * (n : Int) + 1, 2 * (n : Int)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      refine Prod.ext ?_ ?_ <;> simp only [coxeter, reflect₁, reflect₂] <;> push_cast <;> omega

end LieAlgebraReps
end Algebra
end Path
end ComputationalPaths
