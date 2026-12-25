/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Algebra.DerivedAlgebraicGeometry
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Ring

/-!
# Adams operations

Adams operations on a commutative ring: ring endomorphisms `ψ^k` with `ψ^1 = id`,
`ψ^k ψ^l = ψ^(k l)` and `ψ^2 x ≡ x²` modulo two.  These conditions do not pin the
operations down, and no ring is built here from vector bundles.  The ring `K⁰(S²)` is
written down as `ℤ ⊕ ℤ b` with `b² = 0`, with `ψ^k b = k b`.

## Key Results

- `AdamsOperationRingHom`: the record of operations on a commutative ring
- `identity_adamsOperations_iff`: the identity maps form such a record exactly when every
  `x²` is `x` plus twice something; this holds for `ℤ` (`int_identity_adamsOperations`)
  and fails for `K⁰(S²)` (`sphere_no_identity_adamsOperations`)
- `sphereRing`, `spherePsi`, `sphereAdams`: `K⁰(S²)` and its operations
- `KillsAdamsDifferences`: the statement of the Adams conjecture, that a map `j` kills
  `k^N (ψ^k x - x)` for some `N`
- `sphere_adamsConjecture`: it holds on `K⁰(S²)` for the map to `ℤ ⊕ ℤ/2`, and
  `sphere_adams_power_needed`: it fails without the factor `k^N`.  The target of this map
  is put in by hand; no sphere fibrations or J-homomorphism are constructed.

## References

- Adams, "On the Groups J(X)"
- Atiyah, "K-Theory"
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace AdamsOperations

open Algebra.DerivedAlgebraicGeometry

universe u

/-! ## Adams operations as ring homomorphisms -/

/-- Adams operations on a commutative ring.  Only the congruence at the prime 2 is asked
(`psi_two_square`), not the one `ψ^p x ≡ x^p` mod `p` at every prime, so this is weaker than
the structure carried by K-theory. -/
structure AdamsOperationRingHom {A : Type u} (R : CommRingData A) where
  /-- The operation `ψ^k`, a ring endomorphism. -/
  psi : Nat → RingHom R R
  /-- `ψ^1` is the identity. -/
  psi_one : ∀ x, (psi 1).toFun x = x
  /-- `ψ^k ψ^l = ψ^(k l)`. -/
  psi_comp : ∀ k l x, (psi k).toFun ((psi l).toFun x) = (psi (k * l)).toFun x
  /-- `x²` is `ψ^2 x` plus twice something. -/
  psi_two_square : ∀ x, ∃ y, R.mul x x = R.add ((psi 2).toFun x) (R.add y y)

namespace AdamsOperationRingHom

/-- Extract the ring homomorphism for `ψ^k`. -/
def psiRingHom {A : Type u} {R : CommRingData A} (Ψ : AdamsOperationRingHom R) (k : Nat) :
    RingHom R R :=
  Ψ.psi k

/-- `ψ^k` as a ring homomorphism acts by the Adams operation. -/
theorem psiRingHom_apply {A : Type u} {R : CommRingData A} (Ψ : AdamsOperationRingHom R)
    (k : Nat) (x : A) : (psiRingHom Ψ k).toFun x = (Ψ.psi k).toFun x :=
  rfl

end AdamsOperationRingHom

/-- The identity endomorphism. -/
def ringHomId {A : Type u} (R : CommRingData A) : RingHom R R where
  toFun x := x
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

/-- The identity maps are Adams operations on `R` if and only if every `x²` is `x` plus
twice something. -/
theorem identity_adamsOperations_iff {A : Type u} (R : CommRingData A) :
    (∃ Ψ : AdamsOperationRingHom R, ∀ k x, (Ψ.psi k).toFun x = x) ↔
      ∀ x, ∃ y, R.mul x x = R.add x (R.add y y) := by
  constructor
  · rintro ⟨Ψ, h⟩ x
    obtain ⟨y, hy⟩ := Ψ.psi_two_square x
    rw [h] at hy
    exact ⟨y, hy⟩
  · intro h
    exact ⟨⟨fun _ => ringHomId R, fun _ => rfl, fun _ _ _ => rfl, h⟩, fun _ _ => rfl⟩

/-- An integer and its square have the same parity. -/
private theorem int_square_eq (a : Int) : ∃ c, a * a = a + (c + c) := by
  rcases Int.even_or_odd' a with ⟨t, rfl | rfl⟩
  · exact ⟨2 * t * t - t, by ring⟩
  · exact ⟨2 * t * t + t, by ring⟩

/-- On `ℤ` the identity maps are Adams operations. -/
theorem int_identity_adamsOperations :
    ∃ Ψ : AdamsOperationRingHom (CommRingData.of Int), ∀ k x, (Ψ.psi k).toFun x = x :=
  (identity_adamsOperations_iff _).2 int_square_eq

/-! ## Adams conjecture -/

/-- Add `x` to itself `n` times. -/
def nsmul {A : Type u} (R : CommRingData A) : Nat → A → A
  | 0, _ => R.zero
  | n + 1, x => R.add (nsmul R n x) x

/-- The statement of the Adams conjecture for operations `psi` and a map `j` to the
group of spherical fibrations: for all `k` and `x`, a multiple `k^N (ψ^k x - x)` is in
the kernel of `j`. -/
def KillsAdamsDifferences {A : Type u} (R : CommRingData A) (psi : Nat → A → A)
    {J : Type u} (j : A → J) : Prop :=
  ∀ k x, ∃ N, j (nsmul R (k ^ N) (R.add (psi k x) (R.neg x))) = j R.zero

/-! ## The 2-sphere

`K⁰(S²)` is `ℤ ⊕ ℤ b` with `b² = 0`, where `b + 1` is the class of the Hopf bundle.  The
pair `(a, m)` stands for `a + m b`.  The operation `ψ^k` multiplies `b` by `k`. -/

/-- The ring `K⁰(S²)`. -/
def sphereRing : CommRingData (Int × Int) where
  zero := (0, 0)
  one := (1, 0)
  add x y := (x.1 + y.1, x.2 + y.2)
  mul x y := (x.1 * y.1, x.1 * y.2 + x.2 * y.1)
  neg x := (-x.1, -x.2)
  add_assoc x y z := Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  add_comm x y := Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)
  add_zero x := Prod.ext (Int.add_zero _) (Int.add_zero _)
  add_neg x := Prod.ext (Int.add_right_neg _) (Int.add_right_neg _)
  mul_assoc x y z := Prod.ext (by ring) (by ring)
  mul_comm x y := Prod.ext (by ring) (by ring)
  mul_one x := Prod.ext (by ring) (by ring)
  mul_add x y z := Prod.ext (by ring) (by ring)

/-- The Adams operation `ψ^k` on `K⁰(S²)`. -/
def spherePsi (k : Nat) : RingHom sphereRing sphereRing where
  toFun x := (x.1, k * x.2)
  map_zero := Prod.ext rfl (Int.mul_zero _)
  map_one := Prod.ext rfl (Int.mul_zero _)
  map_add x y := Prod.ext rfl (Int.mul_add _ _ _)
  map_mul x y := Prod.ext rfl (by simp only [sphereRing]; ring)

/-- `ψ^k ψ^l = ψ^(k l)`. -/
theorem spherePsi_comp (k l : Nat) (x : Int × Int) :
    (spherePsi k).toFun ((spherePsi l).toFun x) = (spherePsi (k * l)).toFun x :=
  Prod.ext rfl (by simp only [spherePsi]; push_cast; ring)

/-- `ψ^k ψ^l = ψ^(k l)` as a computational path. -/
noncomputable def spherePsi_comp_path (k l : Nat) (x : Int × Int) :
    Path ((spherePsi k).toFun ((spherePsi l).toFun x)) ((spherePsi (k * l)).toFun x) :=
  Path.stepChain (spherePsi_comp k l x)

/-- `ψ^k` determines `k`.  In particular `ψ^2` is not the identity. -/
theorem spherePsi_iff (k l : Nat) :
    (spherePsi k).toFun = (spherePsi l).toFun ↔ k = l := by
  constructor
  · intro h
    have h' := _root_.congrArg Prod.snd (congrFun h (0, 1))
    simp only [spherePsi, Int.mul_one] at h'
    omega
  · rintro rfl
    rfl

/-- `ψ^2 x` and `x²` agree modulo two. -/
theorem spherePsi_two_square (x : Int × Int) :
    ∃ y, sphereRing.mul x x = sphereRing.add ((spherePsi 2).toFun x) (sphereRing.add y y) := by
  obtain ⟨a, m⟩ := x
  obtain ⟨c, hc⟩ := int_square_eq a
  exact ⟨(c, a * m - m), Prod.ext hc (by simp only [sphereRing, spherePsi]; push_cast; ring)⟩

/-- The operations `spherePsi` are Adams operations on `K⁰(S²)`. -/
def sphereAdams : AdamsOperationRingHom sphereRing where
  psi := spherePsi
  psi_one x := Prod.ext rfl (by simp [spherePsi])
  psi_comp := spherePsi_comp
  psi_two_square := spherePsi_two_square

/-- On `K⁰(S²)` the identity maps are not Adams operations: `b² = 0`, and `b` is not
twice anything. -/
theorem sphere_no_identity_adamsOperations :
    ¬ ∃ Ψ : AdamsOperationRingHom sphereRing, ∀ k x, (Ψ.psi k).toFun x = x := by
  rw [identity_adamsOperations_iff]
  intro h
  obtain ⟨y, hy⟩ := h (0, 1)
  have h2 : (0 : Int) = 1 + (y.2 + y.2) := _root_.congrArg Prod.snd hy
  omega

/-- Squaring is not additive, so it is not `ψ^2`. -/
theorem sphere_square_not_additive :
    ¬ ∀ x y, sphereRing.mul (sphereRing.add x y) (sphereRing.add x y) =
      sphereRing.add (sphereRing.mul x x) (sphereRing.mul y y) := by
  intro h
  exact absurd (h (1, 0) (1, 0)) (by decide)

/-- Multiples in `K⁰(S²)`. -/
theorem sphere_nsmul (n : Nat) (x : Int × Int) : nsmul sphereRing n x = (n * x.1, n * x.2) := by
  induction n with
  | zero => simp [nsmul, sphereRing]
  | succ n ih =>
    rw [nsmul, ih]
    exact Prod.ext (by simp only [sphereRing]; push_cast; ring)
      (by simp only [sphereRing]; push_cast; ring)

/-- The rank and the reduction of the reduced part modulo two.  This is the map to
`ℤ ⊕ ℤ/2`, where `ℤ/2` is the first stable stem. -/
def sphereJ (x : Int × Int) : Int × Int := (x.1, x.2 % 2)

/-- The Adams conjecture on `S²`, with `N = 1`: `k (k - 1)` is even. -/
theorem sphere_adamsConjecture :
    KillsAdamsDifferences sphereRing (fun k => (spherePsi k).toFun) sphereJ := by
  intro k x
  refine ⟨1, ?_⟩
  obtain ⟨a, m⟩ := x
  rw [sphere_nsmul]
  have h : (k : Int) * (k * m + -m) % 2 = 0 := by
    rcases Int.even_or_odd' (k : Int) with ⟨t, ht | ht⟩ <;> rw [ht]
    · rw [show 2 * t * (2 * t * m + -m) = 2 * (t * (2 * t * m + -m)) by ring]
      exact Int.mul_emod_right _ _
    · rw [show (2 * t + 1) * ((2 * t + 1) * m + -m) = 2 * ((2 * t + 1) * (t * m)) by ring]
      exact Int.mul_emod_right _ _
  refine Prod.ext ?_ ?_
  · simp [sphereJ, sphereRing, spherePsi]
  · simpa [sphereJ, sphereRing, spherePsi] using h

/-- The factor `k^N` can't be left out: `ψ^2 b - b = b` is not in the kernel. -/
theorem sphere_adams_power_needed :
    sphereJ (sphereRing.add ((spherePsi 2).toFun (0, 1)) (sphereRing.neg (0, 1))) ≠
      sphereJ sphereRing.zero := by
  decide

end AdamsOperations
end Homotopy
end Path
end ComputationalPaths
