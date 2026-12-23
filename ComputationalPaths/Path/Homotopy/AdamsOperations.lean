/-
# Adams Operations on K-Theory

This module records Adams operations on K-theory together with ring homomorphism
data, a statement of the Adams conjecture, and a lightweight interface for the
image of the J-homomorphism.  The 2-sphere is worked out as an example.

## Key Results

- `KTheoryRing`: commutative ring data on K0
- `AdamsOperationRingHom`: Adams operations as ring homomorphisms
- `JImageMap`: image of J mapped into K-theory
- `AdamsConjecture`: the statement that a map `j` kills `k^N (ψ^k x - x)` for some `N`
- `sphereRing`, `spherePsi`: K0 of the 2-sphere and its Adams operations
- `sphere_adamsConjecture`: the statement holds on the sphere for reduction mod 2, and
  `sphere_adams_power_needed`: it fails without the factor `k^N`

## References

- Adams, "On the Groups J(X)"
- Atiyah, "K-Theory"
- Quillen, "Higher algebraic K-theory: I"
-/

import ComputationalPaths.Path.Homotopy.BottPeriodicity
import ComputationalPaths.Path.Algebra.KTheory
import ComputationalPaths.Path.Algebra.DerivedAlgebraicGeometry
import ComputationalPaths.Path.Homotopy.StableHomotopyGroups
import ComputationalPaths.Path.Algebra.GroupStructures
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Ring

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace AdamsOperations

open Algebra
open Algebra.DerivedAlgebraicGeometry
open BottPeriodicity
open StableHomotopyGroups

universe u

/-! ## K-theory ring data -/

/-- K-theory K0 equipped with a commutative ring structure. -/
structure KTheoryRing {M : Type u} (S : StrictMonoid M) where
  /-- Ring structure on K0(S). -/
  ring : CommRingData (KTheory.K0 S)

namespace KTheoryRing

/-- Identity ring homomorphism. -/
noncomputable def ringHomId {R : Type u} (RR : CommRingData R) : RingHom RR RR where
  toFun := fun x => x
  map_zero := rfl
  map_one := rfl
  map_add := by intro _ _; rfl
  map_mul := by intro _ _; rfl

end KTheoryRing

/-! ## Adams operations as ring homomorphisms -/

/-- Adams operations on K0 together with ring-homomorphism structure. -/
structure AdamsOperationRingHom {M : Type u} (S : StrictMonoid M) (R : KTheoryRing S)
    extends BottPeriodicity.AdamsOperation S where
  /-- Ring homomorphism witnessing psi^k. -/
  psi_hom : (k : Nat) → RingHom R.ring R.ring
  /-- psi^k agrees with the underlying ring homomorphism. -/
  psi_hom_spec : ∀ k x, psi k x = (psi_hom k).toFun x

namespace AdamsOperationRingHom

/-- Extract the ring homomorphism for psi^k. -/
noncomputable def psiRingHom {M : Type u} {S : StrictMonoid M} {R : KTheoryRing S}
    (A : AdamsOperationRingHom S R) (k : Nat) : RingHom R.ring R.ring :=
  A.psi_hom k

/-- psi^k as a ring homomorphism acts by the Adams operation. -/
theorem psiRingHom_apply {M : Type u} {S : StrictMonoid M} {R : KTheoryRing S}
    (A : AdamsOperationRingHom S R) (k : Nat) (x : KTheory.K0 S) :
    (psiRingHom A k).toFun x = A.psi k x := by
  symm
  exact A.psi_hom_spec k x

/-- The trivial Adams operations as ring homomorphisms. -/
noncomputable def trivial {M : Type u} (S : StrictMonoid M) (R : KTheoryRing S) :
    AdamsOperationRingHom S R where
  psi := fun _ x => x
  psi_one := by intro _; rfl
  psi_zero := rfl
  psi_add := fun _ _ _ => rfl
  psi_comp := fun _ _ _ => rfl
  psi_hom := fun _ => KTheoryRing.ringHomId R.ring
  psi_hom_spec := by intro _ _; rfl


end AdamsOperationRingHom

/-! ## J-homomorphism image -/

/-- A map from the image of J into K-theory. -/
structure JImageMap {M : Type u} (S : StrictMonoid M) where
  /-- Map from ImageOfJ to K0. -/
  map : (n : Nat) → ImageOfJ n → KTheory.K0 S
  /-- Base image in K-theory. -/
  map_base : ∀ n, map n (imageOfJBase n) = KTheory.zero S

namespace JImageMap

/-- The constant J-image map landing at zero. -/
noncomputable def trivial {M : Type u} (S : StrictMonoid M) : JImageMap S where
  map := fun _ _ => KTheory.zero S
  map_base := by intro _; rfl

/-- Extend the J-homomorphism source to K-theory via the image map. -/
noncomputable def fromSource {M : Type u} {S : StrictMonoid M} (J : JImageMap S) (n : Nat) :
    JSource n → KTheory.K0 S :=
  fun x => J.map n (imageOfJMap n x)

end JImageMap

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

/-- Adams conjecture data relating Adams operations to the J-homomorphism. -/
structure AdamsConjecture {M : Type u} (S : StrictMonoid M) (R : KTheoryRing S) where
  /-- Adams operations as ring homomorphisms. -/
  adams : AdamsOperationRingHom S R
  /-- Image of J inside K-theory. -/
  jImage : JImageMap S
  /-- The group of spherical fibrations up to stable equivalence. -/
  fibrations : Type u
  /-- The map that sends a bundle to its sphere fibration. -/
  j : KTheory.K0 S → fibrations
  /-- `j` kills a multiple `k^N (ψ^k x - x)` for all `k` and `x`. -/
  compatibility : KillsAdamsDifferences R.ring adams.psi j

/-- For trivial Adams operations the statement holds with `N = 0`, for every `j`. -/
noncomputable def adamsConjectureTrivial {M : Type u} (S : StrictMonoid M) (R : KTheoryRing S) :
    AdamsConjecture S R where
  adams := AdamsOperationRingHom.trivial S R
  jImage := JImageMap.trivial S
  fibrations := KTheory.K0 S
  j := id
  compatibility := fun k x => ⟨0, by
    show R.ring.add R.ring.zero (R.ring.add x (R.ring.neg x)) = R.ring.zero
    rw [R.ring.add_neg, R.ring.add_zero]⟩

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
  obtain ⟨c, hc⟩ : ∃ c, a * a = a + (c + c) := by
    rcases Int.even_or_odd' a with ⟨t, rfl | rfl⟩
    · exact ⟨2 * t * t - t, by ring⟩
    · exact ⟨2 * t * t + t, by ring⟩
  exact ⟨(c, a * m - m), Prod.ext hc (by simp only [sphereRing, spherePsi]; push_cast; ring)⟩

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

/-! ## Summary -/

-- We recorded Adams operations on K0 as ring homomorphisms, a minimal interface
-- for the J-image in K-theory, and the statement of the Adams conjecture.

end AdamsOperations
end Homotopy
end Path
end ComputationalPaths
