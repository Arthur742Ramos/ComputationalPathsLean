/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lagrangian Topology

This module formalizes Lagrangian topology using the computational paths
framework, for linear Lagrangians. The vectors form a lattice: an abelian group,
`ℤ²` in the examples, with a symplectic form that takes integer values. We define
Lagrangian sublattices and their intersections, the Maslov index of three lines,
Weinstein coordinates, and the first A∞ relations.

## Mathematical Background

A Lagrangian submanifold L ⊂ (M, ω) has dim L = ½ dim M and ω|_L = 0:
- **Lagrangian**: maximal isotropic submanifold
- **Maslov index**: measures winding of Lagrangian planes
- **Fukaya category**: objects = Lagrangians, morphisms = Floer cochains
- **A∞ operations**: higher compositions μₖ satisfying A∞ relations
- **Weinstein neighborhood**: L has a neighborhood symplectomorphic to T*L

## Main results

- `line`: every line through 0 in the plane is Lagrangian, and `plane_not_isotropic`
  shows that the whole plane is not
- `LagrangianSubmanifold.add_mem`: a Lagrangian is closed under addition
- `transverse_iff`: two lines meet in 0 only exactly if the form doesn't vanish on them
- `maslov_swap`, `maslov_neg`, `maslov_positive`: the Maslov index of three lines
- `weinsteinShear`: coordinates in which a graph becomes the zero section
- `AInfinityOps.assoc_up_to_boundary`: the product is associative on homology
- `bigon_acyclic`: two curves that bound a bigon have no Floer homology

## References

- Auroux, "A Beginner's Introduction to Fukaya Categories"
- Seidel, "Fukaya Categories and Picard-Lefschetz Theory"
- Weinstein, "Symplectic manifolds and their Lagrangian submanifolds"
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace LagrangianPaths

universe u

/-! ## Symplectic Background -/

/-- A symplectic form on a group of tangent vectors, with integer values. -/
structure SymplecticBase where
  /-- The tangent vectors. -/
  tangent : Type u
  /-- Their addition. -/
  [addCommGroup : AddCommGroup tangent]
  /-- The form, additive in both arguments. -/
  omega : tangent →+ tangent →+ Int
  /-- It is alternating. -/
  alternating : ∀ v, Path (omega v v) 0
  /-- Only 0 is orthogonal to everything. -/
  nondegenerate : ∀ v, (∀ w, omega v w = 0) → Path v 0

attribute [instance] SymplecticBase.addCommGroup

/-- The form is antisymmetric. -/
noncomputable def SymplecticBase.skew (M : SymplecticBase.{u}) (v w : M.tangent) :
    Path (M.omega v w) (-(M.omega w v)) :=
  Path.stepChain (by
    have h := (M.alternating (v + w)).toEq
    simp only [map_add, AddMonoidHom.add_apply] at h
    rw [(M.alternating v).toEq, (M.alternating w).toEq] at h
    omega)

/-- The area form of the plane. -/
def area (v w : Int × Int) : Int :=
  v.1 * w.2 - v.2 * w.1

/-- The area form, as a map that is additive in both arguments. -/
def areaHom : (Int × Int) →+ (Int × Int) →+ Int :=
  AddMonoidHom.mk'
    (fun v => AddMonoidHom.mk' (area v) (fun w w' => by
      simp only [area, Prod.fst_add, Prod.snd_add]
      ring))
    (fun v v' => AddMonoidHom.ext (fun w => by
      show area (v + v') w = area v w + area v' w
      simp only [area, Prod.fst_add, Prod.snd_add]
      ring))

/-- The symplectic plane. -/
noncomputable def plane : SymplecticBase.{0} where
  tangent := Int × Int
  omega := areaHom
  alternating := fun v => Path.stepChain (by
    show area v v = 0
    unfold area
    ring)
  nondegenerate := fun v h => Path.stepChain (by
    have h1 : area v (1, 0) = 0 := h ((1 : Int), (0 : Int))
    have h2 : area v (0, 1) = 0 := h ((0 : Int), (1 : Int))
    simp only [area] at h1 h2
    refine Prod.ext ?_ ?_
    · show v.1 = 0
      linarith
    · show v.2 = 0
      linarith)

/-! ## Lagrangian Submanifolds -/

/-- A set of vectors is isotropic if the form vanishes on it. -/
def IsIsotropic (M : SymplecticBase.{u}) (L : M.tangent → Prop) : Prop :=
  ∀ v w, L v → L w → M.omega v w = 0

/-- A linear Lagrangian: a maximal isotropic set. -/
structure LagrangianSubmanifold (M : SymplecticBase.{u}) where
  /-- The tangent vectors of the Lagrangian. -/
  mem : M.tangent → Prop
  /-- The form vanishes on it. -/
  isotropic : ∀ v w, mem v → mem w → Path (M.omega v w) 0
  /-- A vector that is orthogonal to the Lagrangian lies in it. -/
  maximal : ∀ v, (∀ w, mem w → M.omega v w = 0) → mem v

/-- A Lagrangian that lies in another one is equal to it. -/
theorem LagrangianSubmanifold.eq_of_le {M : SymplecticBase.{u}}
    (L L' : LagrangianSubmanifold M) (h : ∀ v, L.mem v → L'.mem v) (v : M.tangent) :
    L.mem v ↔ L'.mem v :=
  ⟨h v, fun hv => L.maximal v (fun w hw => (L'.isotropic v w hv (h w hw)).toEq)⟩

/-- A Lagrangian is closed under addition: a sum of two of its vectors is orthogonal to
it, so it lies in it by maximality. -/
theorem LagrangianSubmanifold.add_mem {M : SymplecticBase.{u}} (L : LagrangianSubmanifold M)
    {v w : M.tangent} (hv : L.mem v) (hw : L.mem w) : L.mem (v + w) :=
  L.maximal _ (fun z hz => by
    rw [map_add, AddMonoidHom.add_apply, (L.isotropic v z hv hz).toEq,
      (L.isotropic w z hw hz).toEq, add_zero])

/-- Vectors on the same line through 0 span no area. -/
theorem area_eq_zero_of_line (e v w : Int × Int) (he : e ≠ (0, 0)) (hv : area v e = 0)
    (hw : area w e = 0) : area v w = 0 := by
  unfold area at *
  by_cases h1 : e.1 = 0
  · have h2 : e.2 ≠ 0 := fun h2 => he (Prod.ext h1 h2)
    apply mul_left_cancel₀ h2
    linear_combination w.2 * hv - v.2 * hw
  · apply mul_left_cancel₀ h1
    linear_combination w.1 * hv - v.1 * hw

/-- The line through a vector `e` is Lagrangian. -/
noncomputable def line (e : Int × Int) (he : e ≠ (0, 0)) : LagrangianSubmanifold plane where
  mem := fun v => area v e = 0
  isotropic := fun v w hv hw => Path.stepChain (area_eq_zero_of_line e v w he hv hw)
  maximal := fun v h => h e (by
    show area e e = 0
    unfold area
    ring)

/-- The whole plane is not isotropic. -/
theorem plane_not_isotropic : ¬ IsIsotropic plane (fun _ => True) := by
  intro h
  have h1 : area (1, 0) (0, 1) = 0 :=
    h ((1 : Int), (0 : Int)) ((0 : Int), (1 : Int)) trivial trivial
  exact absurd h1 (by decide)

/-- The set `{0}` is isotropic, but not Lagrangian. -/
theorem zero_not_lagrangian :
    ¬ ∃ L : LagrangianSubmanifold plane, ∀ v, L.mem v ↔ v = ((0 : Int), (0 : Int)) := by
  rintro ⟨L, h⟩
  have h1 : L.mem ((1 : Int), (0 : Int)) := L.maximal _ (fun w hw => by
    rw [(h w).1 hw]
    show area (1, 0) (0, 0) = 0
    decide)
  exact absurd ((h _).1 h1) (by
    intro h2
    exact absurd (_root_.congrArg Prod.fst h2) (show (1 : Int) ≠ 0 by decide))

/-! ## Lagrangian Intersection Theory -/

/-- Common vectors of two Lagrangians. -/
def LagrangianIntersection {M : SymplecticBase.{u}} (L₀ L₁ : LagrangianSubmanifold M) :
    M.tangent → Prop :=
  fun v => L₀.mem v ∧ L₁.mem v

/-- Two lines meet only in 0 exactly if their area is not 0. -/
theorem transverse_iff (e f : Int × Int) (he : e ≠ (0, 0)) (hf : f ≠ (0, 0)) :
    (∀ v, LagrangianIntersection (line e he) (line f hf) v → v = ((0 : Int), (0 : Int))) ↔
      area e f ≠ 0 := by
  constructor
  · intro h h0
    refine he (h e ⟨?_, h0⟩)
    show area e e = 0
    unfold area
    ring
  · intro h v hv
    have h1 : area v e = 0 := hv.1
    have h2 : area v f = 0 := hv.2
    unfold area at *
    refine Prod.ext ?_ ?_
    · show v.1 = 0
      apply mul_left_cancel₀ h
      linear_combination e.1 * h2 - f.1 * h1
    · show v.2 = 0
      apply mul_left_cancel₀ h
      linear_combination e.2 * h2 - f.2 * h1

/-! ## Maslov Index -/

/-- The Maslov index of three lines in the plane. -/
def maslov (a b c : Int × Int) : Int :=
  (area a b * area b c * area c a).sign

/-- It changes its sign when two lines are exchanged. -/
theorem maslov_swap (a b c : Int × Int) : maslov b a c = - maslov a b c := by
  unfold maslov
  rw [← Int.sign_neg]
  congr 1
  unfold area
  ring

/-- It depends on the lines only: a vector can be replaced by its negative. -/
theorem maslov_neg (a b c : Int × Int) : maslov (-a.1, -a.2) b c = maslov a b c := by
  unfold maslov
  congr 1
  unfold area
  ring

/-- It doesn't change under maps of determinant 1. -/
theorem maslov_symplectic (p q r s : Int) (h : p * s - q * r = 1) (a b c : Int × Int) :
    maslov (p * a.1 + q * a.2, r * a.1 + s * a.2) (p * b.1 + q * b.2, r * b.1 + s * b.2)
      (p * c.1 + q * c.2, r * c.1 + s * c.2) = maslov a b c := by
  have h1 : ∀ v w : Int × Int, area (p * v.1 + q * v.2, r * v.1 + s * v.2)
      (p * w.1 + q * w.2, r * w.1 + s * w.2) = area v w := by
    intro v w
    unfold area
    linear_combination (v.1 * w.2 - v.2 * w.1) * h
  unfold maslov
  rw [h1, h1, h1]

/-- For the two axes and the diagonal it is not 0. -/
theorem maslov_positive : maslov (1, 0) (1, 1) (0, 1) = -1 ∧ maslov (0, 1) (1, 1) (1, 0) = 1 := by
  decide

/-! ## Weinstein Neighborhood -/

/-- Symplectic coordinates in which one Lagrangian becomes another one. -/
structure WeinsteinNeighborhood (M : SymplecticBase.{u}) (L Z : LagrangianSubmanifold M) where
  /-- The coordinates. -/
  phi : M.tangent → M.tangent
  /-- Their inverse. -/
  phiInv : M.tangent → M.tangent
  /-- It is a left inverse. -/
  left_inv : ∀ x, Path (phiInv (phi x)) x
  /-- It is a right inverse. -/
  right_inv : ∀ y, Path (phi (phiInv y)) y
  /-- The coordinates keep the form. -/
  symplectic : ∀ v w, Path (M.omega (phi v) (phi w)) (M.omega v w)
  /-- They take the first Lagrangian to the second one. -/
  maps_to_zero : ∀ v, L.mem v ↔ Z.mem (phi v)

/-- The zero section of the cotangent bundle of a line. -/
noncomputable def zeroSection : LagrangianSubmanifold plane :=
  line (1, 0) (by decide)

/-- The graph of the linear 1-form `k q`. -/
noncomputable def graph (k : Int) : LagrangianSubmanifold plane :=
  line (1, k) (fun h => absurd (_root_.congrArg Prod.fst h) (show (1 : Int) ≠ 0 by decide))

/-- The shear `(q, p) ↦ (q, p - k q)` takes the graph to the zero section. -/
noncomputable def weinsteinShear (k : Int) :
    WeinsteinNeighborhood plane (graph k) zeroSection where
  phi := fun v : Int × Int => (v.1, v.2 - k * v.1)
  phiInv := fun v : Int × Int => (v.1, v.2 + k * v.1)
  left_inv := fun v => Path.stepChain (Prod.ext rfl (by
    show v.2 - k * v.1 + k * v.1 = v.2
    ring))
  right_inv := fun v => Path.stepChain (Prod.ext rfl (by
    show v.2 + k * v.1 - k * v.1 = v.2
    ring))
  symplectic := fun v w => Path.stepChain (by
    show area (v.1, v.2 - k * v.1) (w.1, w.2 - k * w.1) = area v w
    unfold area
    ring)
  maps_to_zero := fun v => by
    show area v (1, k) = 0 ↔ area (v.1, v.2 - k * v.1) (1, 0) = 0
    unfold area
    constructor <;> intro h <;> linarith

/-- Two Lagrangians that the same coordinates take to the same Lagrangian are equal. -/
theorem WeinsteinNeighborhood.mem_iff {M : SymplecticBase.{u}}
    {L L' Z : LagrangianSubmanifold M} (W : WeinsteinNeighborhood M L Z)
    (h : ∀ v, L'.mem v ↔ Z.mem (W.phi v)) (v : M.tangent) : L.mem v ↔ L'.mem v :=
  (W.maps_to_zero v).trans (h v).symm

/-! ## Fukaya Category -/

/-- The first three operations of an A∞-algebra in characteristic two. -/
structure AInfinityOps (A : Type u) [AddCommGroup A] where
  /-- The group has characteristic two, so there are no signs. -/
  two : ∀ x : A, Path (x + x) 0
  /-- The differential. -/
  mu1 : A →+ A
  /-- The product. -/
  mu2 : A →+ A →+ A
  /-- The homotopy for associativity. -/
  mu3 : A →+ A →+ A →+ A
  /-- The differential squares to 0. -/
  rel1 : ∀ x, Path (mu1 (mu1 x)) 0
  /-- The differential is a derivation. -/
  rel2 : ∀ x y, Path (mu1 (mu2 x y)) (mu2 (mu1 x) y + mu2 x (mu1 y))
  /-- The third relation. -/
  rel3 : ∀ x y z, Path (mu2 (mu2 x y) z + mu2 x (mu2 y z))
    (mu1 (mu3 x y z) + mu3 (mu1 x) y z + mu3 x (mu1 y) z + mu3 x y (mu1 z))

namespace AInfinityOps

variable {A : Type u} [AddCommGroup A] (F : AInfinityOps A)

/-- The product of two cycles is a cycle. -/
theorem mul_cycle (x y : A) (hx : F.mu1 x = 0) (hy : F.mu1 y = 0) :
    F.mu1 (F.mu2 x y) = 0 := by
  rw [(F.rel2 x y).toEq, hx, hy]
  simp

/-- The product of a boundary and a cycle is a boundary. -/
theorem mul_boundary (x y : A) (hy : F.mu1 y = 0) :
    F.mu2 (F.mu1 x) y = F.mu1 (F.mu2 x y) := by
  rw [(F.rel2 x y).toEq, hy]
  simp

/-- On cycles the product is associative up to a boundary. -/
noncomputable def assoc_up_to_boundary (x y z : A) (hx : F.mu1 x = 0) (hy : F.mu1 y = 0)
    (hz : F.mu1 z = 0) :
    Path (F.mu2 (F.mu2 x y) z) (F.mu2 x (F.mu2 y z) + F.mu1 (F.mu3 x y z)) :=
  Path.stepChain (by
    have h := (F.rel3 x y z).toEq
    simp only [hx, hy, hz, map_zero, AddMonoidHom.zero_apply, add_zero] at h
    rw [← h]
    have h2 := (F.two (F.mu2 x (F.mu2 y z))).toEq
    rw [add_left_comm, h2, add_zero])

end AInfinityOps

/-- A Floer complex over the field with two elements: finitely many intersection points and
the parity of the number of strips between them. -/
structure LagrangianFloer (n : Nat) where
  /-- The parity of the number of strips. -/
  differential : Fin n → Fin n → Bool
  /-- The differential squares to 0. -/
  d_squared : ∀ x z,
    Path ((List.finRange n).foldr (fun y s => xor (differential x y && differential y z) s)
      false) false

/-- The differential of a sum of intersection points. -/
def LagrangianFloer.boundary {n : Nat} (C : LagrangianFloer n) (a : Fin n → Bool) :
    Fin n → Bool :=
  fun y => (List.finRange n).foldr (fun x s => xor (a x && C.differential x y) s) false

/-- Two curves that meet in two points and bound one bigon. -/
noncomputable def bigon : LagrangianFloer 2 where
  differential := fun x y => x == 0 && y == 1
  d_squared := fun x z => Path.stepChain (by
    revert x z
    decide)

/-- Every cycle is a boundary: the curves can be moved apart. -/
theorem bigon_acyclic (a : Fin 2 → Bool) (h : bigon.boundary a = fun _ => false) :
    ∃ b, bigon.boundary b = a := by
  have h1 : bigon.boundary a 1 = false := congrFun h 1
  have h2 : a 0 = false := by
    have h3 : bigon.boundary a 1 = a 0 := by
      show xor (a 0 && ((0 : Fin 2) == 0 && (1 : Fin 2) == 1))
        (xor (a 1 && ((1 : Fin 2) == 0 && (1 : Fin 2) == 1)) false) = a 0
      simp
    rw [← h3, h1]
  refine ⟨fun _ => a 1, funext (fun y => ?_)⟩
  show xor (a 1 && ((0 : Fin 2) == 0 && y == 1))
    (xor (a 1 && ((1 : Fin 2) == 0 && y == 1)) false) = a y
  match y with
  | 0 => simp [h2]
  | 1 => simp

/-- One point with a strip from itself to itself is not a Floer complex. -/
theorem no_self_strip (C : LagrangianFloer 1) : C.differential 0 0 = false := by
  have h := (C.d_squared 0 0).toEq
  have h1 : xor (C.differential 0 0 && C.differential 0 0) false = false := h
  simpa using h1

end LagrangianPaths
end Topology
end Path
end ComputationalPaths
