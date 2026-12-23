/-
# Spin Geometry via Computational Paths

This module formalizes spin geometry in the computational paths framework.
We define Clifford algebras, the integral unit quaternions, which are a finite
subgroup of the spin group in dimension three, the square of a Dirac operator,
and the consequences of the Lichnerowicz formula and of the index theorem.

## Mathematical Background

Spin geometry studies manifolds equipped with spin structures, which lift
the frame bundle from SO(n) to Spin(n). Key concepts:
- **Clifford algebra**: Cl(V, q) = T(V) / (v⊗v + q(v)·1)
- **Spin group**: Spin(n) ⊂ Cl(ℝⁿ) as the double cover of SO(n)
- **Spinor bundle**: associated bundle via the spin representation
- **Dirac operator**: D = Σ eᵢ · ∇ᵢ, first-order elliptic differential operator
- **Index theorem**: ind(D) = Â(M) (Atiyah-Singer for spin manifolds)
- **Lichnerowicz formula**: D² = ∇*∇ + κ/4 (κ = scalar curvature)

## Main results

- `CliffordAlgebra.anticommute`: `u v + v u = - 2 ⟨u, v⟩`
- `quaternionClifford`: the Clifford algebra of the plane, which is not commutative
- `conj_norm`, `cover_kernel`: conjugation by an integral unit quaternion keeps the norm, and
  only 1 and -1 act trivially
- `dirac_sq`: the square of a Dirac operator in the plane is the Laplacian and a curvature
  term
- `Lichnerowicz.no_harmonic`: with positive scalar curvature there are no harmonic spinors
- `SpinFourManifold.signature_dvd`: the signature of a spin manifold of dimension four is
  divisible by 16, so the projective plane has no spin structure

## References

- Lawson–Michelsohn, "Spin Geometry"
- Berline–Getzler–Vergne, "Heat Kernels and Dirac Operators"
- Atiyah–Singer, "The Index of Elliptic Operators"
-/

import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

namespace ComputationalPaths
namespace Path
namespace Topology
namespace SpinGeometry

universe u v

open Quaternion

/-! ## Quadratic Forms and Clifford Algebras -/

/-- A quadratic form with its bilinear form. -/
structure QuadraticForm (V : Type u) [AddCommGroup V] where
  /-- The form. -/
  eval : V → Int
  /-- The scalar product.  It is additive in both arguments. -/
  bilin : V →+ V →+ Int
  /-- The scalar product is symmetric. -/
  symmetric : ∀ v w, Path (bilin v w) (bilin w v)
  /-- The form is the scalar product of a vector with itself. -/
  eval_self : ∀ v, Path (eval v) (bilin v v)

/-- The form of a sum. -/
noncomputable def QuadraticForm.eval_add {V : Type u} [AddCommGroup V] (q : QuadraticForm V)
    (v w : V) : Path (q.eval (v + w)) (q.eval v + 2 * q.bilin v w + q.eval w) :=
  Path.stepChain (by
    rw [(q.eval_self (v + w)).toEq, (q.eval_self v).toEq, (q.eval_self w).toEq]
    simp only [map_add, AddMonoidHom.add_apply]
    rw [(q.symmetric w v).toEq]
    ring)

/-- The form vanishes at 0. -/
theorem QuadraticForm.eval_zero {V : Type u} [AddCommGroup V] (q : QuadraticForm V) :
    q.eval 0 = 0 := by
  rw [(q.eval_self 0).toEq, map_zero]

/-- A Clifford algebra: a ring that contains the vectors, with `v² = - q(v)`. -/
structure CliffordAlgebra (V : Type u) [AddCommGroup V] (q : QuadraticForm V) (A : Type v)
    [Ring A] where
  /-- The vectors in the algebra. -/
  embed : V →+ A
  /-- The Clifford relation. -/
  clifford_rel : ∀ v, Path (embed v * embed v) (-((q.eval v : Int) : A))

/-- Two vectors anticommute up to their scalar product. -/
noncomputable def CliffordAlgebra.anticommute {V : Type u} [AddCommGroup V]
    {q : QuadraticForm V} {A : Type v} [Ring A] (cl : CliffordAlgebra V q A) (v w : V) :
    Path (cl.embed v * cl.embed w + cl.embed w * cl.embed v)
      (-(((2 * q.bilin v w : Int)) : A)) :=
  Path.stepChain (by
    have h := (cl.clifford_rel (v + w)).toEq
    rw [map_add, (q.eval_add v w).toEq, mul_add, add_mul, add_mul, (cl.clifford_rel v).toEq,
      (cl.clifford_rel w).toEq] at h
    push_cast at h ⊢
    have h2 : cl.embed v * cl.embed w + cl.embed w * cl.embed v =
        (-((q.eval v : Int) : A) + cl.embed w * cl.embed v +
          (cl.embed v * cl.embed w + -((q.eval w : Int) : A))) +
          (((q.eval v : Int) : A) + ((q.eval w : Int) : A)) := by abel
    rw [h2, h]
    abel)

/-- The square of the length in the plane. -/
noncomputable def planeForm : QuadraticForm (Int × Int) where
  eval := fun v => v.1 * v.1 + v.2 * v.2
  bilin := AddMonoidHom.mk' (fun v => AddMonoidHom.mk' (fun w => v.1 * w.1 + v.2 * w.2) (by
      intro a b
      show v.1 * (a.1 + b.1) + v.2 * (a.2 + b.2) = _
      ring)) (by
    intro a b
    refine AddMonoidHom.ext (fun w => ?_)
    show (a.1 + b.1) * w.1 + (a.2 + b.2) * w.2 =
      (a.1 * w.1 + a.2 * w.2) + (b.1 * w.1 + b.2 * w.2)
    ring)
  symmetric := fun v w => Path.stepChain (by
    show v.1 * w.1 + v.2 * w.2 = w.1 * v.1 + w.2 * v.2
    ring)
  eval_self := fun _ => Path.stepChain rfl

/-- A vector of the plane as a quaternion `x i + y j`. -/
def planeVector : (Int × Int) →+ ℍ[ℤ] where
  toFun := fun v => ⟨0, v.1, v.2, 0⟩
  map_zero' := rfl
  map_add' := fun _ _ =>
    QuaternionAlgebra.ext (add_zero (0 : Int)).symm rfl rfl (add_zero (0 : Int)).symm

@[simp] theorem planeVector_re (v : Int × Int) : (planeVector v).re = 0 := rfl

@[simp] theorem planeVector_imI (v : Int × Int) : (planeVector v).imI = v.1 := rfl

@[simp] theorem planeVector_imJ (v : Int × Int) : (planeVector v).imJ = v.2 := rfl

@[simp] theorem planeVector_imK (v : Int × Int) : (planeVector v).imK = 0 := rfl

/-- The integral quaternions are a Clifford algebra of the plane. -/
noncomputable def quaternionClifford : CliffordAlgebra (Int × Int) planeForm ℍ[ℤ] where
  embed := planeVector
  clifford_rel := fun v => Path.stepChain (by
    show planeVector v * planeVector v = -((v.1 * v.1 + v.2 * v.2 : Int) : ℍ[ℤ])
    ext <;> simp <;> ring)

/-- It is not commutative. -/
theorem quaternionClifford_not_comm :
    quaternionClifford.embed (1, 0) * quaternionClifford.embed (0, 1) ≠
      quaternionClifford.embed (0, 1) * quaternionClifford.embed (1, 0) := by
  intro h
  have h1 := _root_.congrArg QuaternionAlgebra.imK h
  simp [quaternionClifford] at h1

/-- In a commutative ring without 2-torsion orthogonal vectors have product 0. -/
theorem commutative_clifford {V : Type u} [AddCommGroup V] {q : QuadraticForm V} {A : Type v}
    [CommRing A] (cl : CliffordAlgebra V q A) (h2 : ∀ a : A, a + a = 0 → a = 0) (v w : V)
    (h : q.bilin v w = 0) : cl.embed v * cl.embed w = 0 := by
  apply h2
  have h1 := (cl.anticommute v w).toEq
  rw [h, mul_comm (cl.embed w)] at h1
  simpa using h1

/-! ## Spin Group -/

/-- An integral quaternion of norm 1.  All unit quaternions together are the spin group in
dimension three.  The integral ones are a finite subgroup, the quaternion group. -/
structure SpinElement where
  /-- The quaternion. -/
  val : ℍ[ℤ]
  /-- Its norm is 1. -/
  norm_one : Path (val * star val) 1

/-- The product. -/
noncomputable def SpinElement.mul (g h : SpinElement) : SpinElement where
  val := g.val * h.val
  norm_one := Path.stepChain (by
    rw [star_mul, mul_assoc, ← mul_assoc h.val, h.norm_one.toEq, one_mul, g.norm_one.toEq])

/-- The rotation of a vector: `x ↦ g x g*`. -/
def SpinElement.rotate (g : SpinElement) (x : ℍ[ℤ]) : ℍ[ℤ] :=
  g.val * x * star g.val

/-- The product acts as the composition. -/
noncomputable def rotate_mul (g h : SpinElement) (x : ℍ[ℤ]) :
    Path ((g.mul h).rotate x) (g.rotate (h.rotate x)) :=
  Path.stepChain (by
    show g.val * h.val * x * star (g.val * h.val) = g.val * (h.val * x * star h.val) * star g.val
    rw [star_mul]
    simp only [mul_assoc])

/-- The other product with the conjugate is also 1. -/
theorem SpinElement.star_mul_self (g : SpinElement) : star g.val * g.val = 1 := by
  have h := g.norm_one.toEq
  have h1 := _root_.congrArg QuaternionAlgebra.re h
  simp at h1
  ext <;> simp <;> linarith

/-- The action keeps the norm `x x*`, because this is an integer and commutes with `g`. -/
noncomputable def conj_norm (g : SpinElement) (x : ℍ[ℤ]) :
    Path (g.rotate x * star (g.rotate x)) (x * star x) :=
  Path.stepChain (by
    unfold SpinElement.rotate
    rw [star_mul, star_mul, star_star]
    calc g.val * x * star g.val * (g.val * (star x * star g.val))
        = g.val * x * (star g.val * g.val) * star x * star g.val := by
          simp only [mul_assoc]
      _ = g.val * (x * star x) * star g.val := by
          rw [g.star_mul_self, mul_one]
          simp only [mul_assoc]
      _ = x * star x := by
          rw [Quaternion.self_mul_star x,
            ← Quaternion.coe_commutes (Quaternion.normSq x) g.val, mul_assoc,
            g.norm_one.toEq, mul_one])

/-- Among the integral unit quaternions only 1 and -1 act trivially.  This is the kernel of the
action of this finite subgroup, and not the double cover of the whole rotation group. -/
theorem cover_kernel (g : SpinElement) :
    (∀ x, g.rotate x = x) ↔ g.val = 1 ∨ g.val = -1 := by
  constructor
  · intro h
    have hc : ∀ x, g.val * x = x * g.val := by
      intro x
      have h1 := _root_.congrArg (· * g.val) (h x)
      simp only [SpinElement.rotate, mul_assoc] at h1
      rw [g.star_mul_self, mul_one] at h1
      exact h1
    have hi := hc (planeVector (1, 0))
    have hj := hc (planeVector (0, 1))
    have a1 := _root_.congrArg QuaternionAlgebra.imJ hi
    have a2 := _root_.congrArg QuaternionAlgebra.imK hi
    have a3 := _root_.congrArg QuaternionAlgebra.imK hj
    have hn := _root_.congrArg QuaternionAlgebra.re g.norm_one.toEq
    simp at a1 a2 a3 hn
    have b1 : g.val.imK = 0 := by omega
    have b2 : g.val.imJ = 0 := by omega
    have b3 : g.val.imI = 0 := by omega
    rw [b1, b2, b3] at hn
    have hr : g.val.re * g.val.re = 1 := by linarith
    rcases mul_self_eq_one_iff.1 hr with h1 | h1
    · left
      ext <;> simp [h1, b1, b2, b3]
    · right
      ext <;> simp [h1, b1, b2, b3]
  · rintro (h | h) x <;> simp [SpinElement.rotate, h]

/-! ## Dirac Operator -/

/-- The square of the Dirac operator `e₁ ∇₁ + e₂ ∇₂` in the plane.  The first term is the
Laplacian, and the second one is the curvature `[∇₁, ∇₂]` times `e₁ e₂`. -/
noncomputable def dirac_sq {A : Type u} [Ring A] (e₁ e₂ d₁ d₂ : A)
    (h₁ : e₁ * e₁ = -1) (h₂ : e₂ * e₂ = -1) (h₁₂ : e₂ * e₁ = -(e₁ * e₂))
    (c₁₁ : d₁ * e₁ = e₁ * d₁) (c₁₂ : d₁ * e₂ = e₂ * d₁) (c₂₁ : d₂ * e₁ = e₁ * d₂)
    (c₂₂ : d₂ * e₂ = e₂ * d₂) :
    Path ((e₁ * d₁ + e₂ * d₂) * (e₁ * d₁ + e₂ * d₂))
      (-(d₁ * d₁ + d₂ * d₂) + e₁ * e₂ * (d₁ * d₂ - d₂ * d₁)) :=
  Path.stepChain (by
    have a1 : e₁ * d₁ * (e₁ * d₁) = -(d₁ * d₁) := by
      rw [mul_assoc, ← mul_assoc d₁, c₁₁, mul_assoc, ← mul_assoc, h₁]
      noncomm_ring
    have a2 : e₂ * d₂ * (e₂ * d₂) = -(d₂ * d₂) := by
      rw [mul_assoc, ← mul_assoc d₂, c₂₂, mul_assoc, ← mul_assoc, h₂]
      noncomm_ring
    have a3 : e₁ * d₁ * (e₂ * d₂) = e₁ * e₂ * (d₁ * d₂) := by
      rw [mul_assoc, ← mul_assoc d₁, c₁₂]
      simp only [mul_assoc]
    have a4 : e₂ * d₂ * (e₁ * d₁) = -(e₁ * e₂ * (d₂ * d₁)) := by
      rw [mul_assoc, ← mul_assoc d₂, c₂₁, mul_assoc, ← mul_assoc, h₁₂]
      noncomm_ring
    rw [add_mul, mul_add, mul_add, a1, a2, a3, a4, mul_sub]
    abel)

/-- On a flat bundle the square is the Laplacian. -/
theorem dirac_sq_flat {A : Type u} [Ring A] (e₁ e₂ d₁ d₂ : A)
    (h₁ : e₁ * e₁ = -1) (h₂ : e₂ * e₂ = -1) (h₁₂ : e₂ * e₁ = -(e₁ * e₂))
    (c₁₁ : d₁ * e₁ = e₁ * d₁) (c₁₂ : d₁ * e₂ = e₂ * d₁) (c₂₁ : d₂ * e₁ = e₁ * d₂)
    (c₂₂ : d₂ * e₂ = e₂ * d₂) (hf : d₁ * d₂ = d₂ * d₁) :
    (e₁ * d₁ + e₂ * d₂) * (e₁ * d₁ + e₂ * d₂) = -(d₁ * d₁ + d₂ * d₂) := by
  rw [(dirac_sq e₁ e₂ d₁ d₂ h₁ h₂ h₁₂ c₁₁ c₁₂ c₂₁ c₂₂).toEq, hf, sub_self, mul_zero, add_zero]

/-! ## Lichnerowicz Formula -/

/-- The integrated Lichnerowicz formula: `|D s|² = |∇ s|² + κ/4 |s|²`. -/
structure Lichnerowicz (Spinor : Type u) [Zero Spinor] where
  /-- The Dirac operator. -/
  dirac : Spinor → Spinor
  /-- The square of the norm. -/
  normSq : Spinor → Int
  /-- It is 0 only for 0. -/
  normSq_pos : ∀ s, s ≠ 0 → 0 < normSq s
  /-- The norm of 0. -/
  normSq_zero : Path (normSq 0) 0
  /-- The square of the norm of the derivative. -/
  gradSq : Spinor → Int
  /-- It isn't negative. -/
  gradSq_nonneg : ∀ s, 0 ≤ gradSq s
  /-- The scalar curvature. -/
  scalarCurvature : Int
  /-- The formula, multiplied by 4. -/
  formula : ∀ s,
    Path (4 * normSq (dirac s)) (4 * gradSq s + scalarCurvature * normSq s)

/-- With positive scalar curvature every harmonic spinor is 0. -/
theorem Lichnerowicz.no_harmonic {Spinor : Type u} [Zero Spinor] (L : Lichnerowicz Spinor)
    (hk : 0 < L.scalarCurvature) (s : Spinor) (h : L.dirac s = 0) : s = 0 := by
  by_contra hs
  have h1 := (L.formula s).toEq
  rw [h, L.normSq_zero.toEq] at h1
  have h2 := L.gradSq_nonneg s
  have h3 := mul_pos hk (L.normSq_pos s hs)
  linarith

/-- With curvature 0 a harmonic spinor is parallel. -/
theorem Lichnerowicz.harmonic_parallel {Spinor : Type u} [Zero Spinor]
    (L : Lichnerowicz Spinor) (hk : L.scalarCurvature = 0) (s : Spinor) (h : L.dirac s = 0) :
    L.gradSq s = 0 := by
  have h1 := (L.formula s).toEq
  rw [h, L.normSq_zero.toEq, hk] at h1
  linarith

/-! ## Index Theory -/

/-- The index theorem for a closed spin manifold of dimension four: the index of the Dirac
operator is minus the signature divided by 8.  The spinors are quaternionic, so the kernels
have even dimension. -/
structure SpinFourManifold where
  /-- The signature. -/
  signature : Int
  /-- Quaternionic dimension of the kernel. -/
  kernel : Nat
  /-- Quaternionic dimension of the cokernel. -/
  cokernel : Nat
  /-- The index theorem. -/
  index_theorem : Path (8 * (2 * (kernel : Int) - 2 * cokernel)) (-signature)

/-- Rokhlin's theorem: the signature is divisible by 16. -/
theorem SpinFourManifold.signature_dvd (M : SpinFourManifold) : (16 : Int) ∣ M.signature := by
  have h := M.index_theorem.toEq
  exact ⟨(M.cokernel : Int) - M.kernel, by linarith⟩

/-- The K3 surface has signature -16 and index 2. -/
noncomputable def k3 : SpinFourManifold where
  signature := -16
  kernel := 1
  cokernel := 0
  index_theorem := Path.stepChain (by decide)

/-- The projective plane has signature 1, so it is not spin. -/
theorem no_spin_projective_plane (M : SpinFourManifold) : M.signature ≠ 1 := by
  intro h
  have h1 := M.signature_dvd
  rw [h] at h1
  exact absurd h1 (by decide)

/-- With positive scalar curvature both kernels are 0, and the signature vanishes.  So the K3
surface has no metric of positive scalar curvature. -/
theorem signature_of_no_harmonic (M : SpinFourManifold) (h : M.kernel = 0)
    (h' : M.cokernel = 0) : M.signature = 0 := by
  have h1 := M.index_theorem.toEq
  rw [h, h'] at h1
  simp at h1
  exact h1

end SpinGeometry
end Topology
end Path
end ComputationalPaths
