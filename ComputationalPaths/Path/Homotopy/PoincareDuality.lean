/-
# Poincaré Duality for Computational Paths

Poincaré duality relates the homology and cohomology of an oriented closed
manifold of dimension `n`: `Hᵏ(M) ≅ H_{n-k}(M)` for `k ≤ n`.  This module records
the duality isomorphisms as computational paths and derives what they say about
Betti numbers and Euler characteristics.

## Key Results

- `PoincareDualityData.homology_unique`: duality determines homology from
  cohomology
- `circleDuality`: duality for the circle with coefficients mod 2
- `interval_no_duality`: the interval, which has a boundary, has no duality in
  dimension 1
- `eulerSum_eq_zero`: with duality in odd dimension the Euler characteristic is 0
- `IntersectionForm.signature_mod_two`: the signature has the parity of the rank
- `cp2_ne_reversed`: the complex projective plane and its reverse have different
  signatures
-/
import ComputationalPaths.Path.Homotopy.HomologicalAlgebra
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Parity

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace PoincareDuality

universe u

/-! ## Oriented Manifold Data -/

/-- Homology and cohomology groups of a space. -/
structure HomCohomGroups where
  /-- Homology at degree k. -/
  homology : Nat → Type u
  /-- Cohomology at degree k. -/
  cohomology : Nat → Type u
  /-- Zero in homology. -/
  homZero : (k : Nat) → homology k
  /-- Zero in cohomology. -/
  cohomZero : (k : Nat) → cohomology k

/-- An abstract oriented closed manifold of dimension `n`: its homology and
cohomology, with a fundamental class in the top degree. -/
structure OrientedManifold (n : Nat) where
  /-- Carrier type. -/
  carrier : Type u
  /-- Homology and cohomology groups. -/
  groups : HomCohomGroups.{u}
  /-- The fundamental class, in degree `n`. -/
  fundamentalClass : groups.homology n

/-! ## Cap Product -/

/-- The cap product pairing homology with cohomology. -/
structure CapProduct (G : HomCohomGroups.{u}) where
  /-- The cap product: H_n ⊗ Hᵏ → H_{n-k}. -/
  cap : (n k : Nat) → G.homology n → G.cohomology k → G.homology (n - k)
  /-- Cap with zero cohomology class is zero. -/
  cap_zero : ∀ n k (x : G.homology n), cap n k x (G.cohomZero k) = G.homZero (n - k)

/-! ## Poincaré Duality Data -/

/-- Poincaré duality data: the isomorphism Hᵏ(M) ≅ H_{n-k}(M) for `k ≤ n`.  Above
`n` the index `n - k` is no longer a degree, so nothing is asked there. -/
structure PoincareDualityData (n : Nat) where
  /-- Homology/cohomology of the manifold. -/
  groups : HomCohomGroups.{u}
  /-- The duality map: Hᵏ → H_{n-k}. -/
  dualityMap : (k : Nat) → groups.cohomology k → groups.homology (n - k)
  /-- The inverse map. -/
  dualityInv : (k : Nat) → groups.homology (n - k) → groups.cohomology k
  /-- The round trip on cohomology. -/
  left_inv : ∀ k, k ≤ n → ∀ x, Path (dualityInv k (dualityMap k x)) x
  /-- The round trip on homology. -/
  right_inv : ∀ k, k ≤ n → ∀ y, Path (dualityMap k (dualityInv k y)) y

/-- If cohomology in degree `k` has one element, so has homology in the dual
degree. -/
theorem PoincareDualityData.homology_unique {n : Nat} (D : PoincareDualityData.{u} n)
    {k : Nat} (hk : k ≤ n) (h : ∀ x y : D.groups.cohomology k, x = y)
    (a b : D.groups.homology (n - k)) : a = b :=
  (D.right_inv k hk a).toEq.symm.trans
    ((_root_.congrArg (D.dualityMap k) (h _ _)).trans (D.right_inv k hk b).toEq)

/-- Poincaré duality for a point (n = 0). -/
noncomputable def pointDuality : PoincareDualityData 0 where
  groups := {
    homology := fun _ => PUnit
    cohomology := fun _ => PUnit
    homZero := fun _ => PUnit.unit
    cohomZero := fun _ => PUnit.unit
  }
  dualityMap := fun _ _ => PUnit.unit
  dualityInv := fun _ _ => PUnit.unit
  left_inv := fun _ _ x => Path.refl x
  right_inv := fun _ _ y => Path.refl y

/-- Groups with two elements in the degrees where `b` is true, and one element
elsewhere: homology mod 2 with Betti numbers 0 or 1. -/
def groupsOfBits (b : Nat → Bool) : HomCohomGroups.{0} where
  homology := fun k => {x : Bool // x = true → b k = true}
  cohomology := fun k => {x : Bool // x = true → b k = true}
  homZero := fun _ => ⟨false, fun h => Bool.noConfusion h⟩
  cohomZero := fun _ => ⟨false, fun h => Bool.noConfusion h⟩

/-- Move a class between two degrees whose bits agree when `P` holds; without `P`
the result is zero. -/
def moveClass (P : Prop) [Decidable P] {c c' : Bool} (h : P → c = c')
    (x : {x : Bool // x = true → c = true}) : {x : Bool // x = true → c' = true} :=
  if hP : P then ⟨x.1, fun hx => (h hP).symm.trans (x.2 hx)⟩
  else ⟨false, fun h => Bool.noConfusion h⟩

/-- Moving a class there and back gives it back. -/
theorem moveClass_moveClass (P : Prop) [Decidable P] {c c' : Bool} (h : P → c = c')
    (h' : P → c' = c) (hP : P) (x : {x : Bool // x = true → c = true}) :
    moveClass P h' (moveClass P h x) = x := by
  simp [moveClass, hP]

/-- Betti numbers that are symmetric about the middle dimension give duality mod
2. -/
noncomputable def dualityOfBits (b : Nat → Bool) (n : Nat)
    (h : ∀ k, k ≤ n → b k = b (n - k)) : PoincareDualityData.{0} n where
  groups := groupsOfBits b
  dualityMap := fun k x => moveClass (k ≤ n) (h k) x
  dualityInv := fun k y => moveClass (k ≤ n) (fun hk => (h k hk).symm) y
  left_inv := fun _ hk x => Path.stepChain (moveClass_moveClass _ _ _ hk x)
  right_inv := fun _ hk y => Path.stepChain (moveClass_moveClass _ _ _ hk y)

/-- The circle has one class in degree 0 and one in degree 1. -/
def circleBits : Nat → Bool
  | 0 => true
  | 1 => true
  | _ + 2 => false

/-- Poincaré duality mod 2 for the circle. -/
noncomputable def circleDuality : PoincareDualityData.{0} 1 :=
  dualityOfBits circleBits 1
    (fun k hk => by
      match k, hk with
      | 0, _ => rfl
      | 1, _ => rfl)

/-- The interval has one class, in degree 0. -/
def intervalBits : Nat → Bool
  | 0 => true
  | _ + 1 => false

/-- The interval has a boundary, and its groups admit no duality in dimension 1. -/
theorem interval_no_duality :
    ¬ ∃ D : PoincareDualityData.{0} 1, D.groups = groupsOfBits intervalBits := by
  rintro ⟨D, hD⟩
  have key : ∀ G : HomCohomGroups.{0}, G = groupsOfBits intervalBits →
      (∀ x y : G.cohomology 1, x = y) ∧ ¬ ∀ a b : G.homology 0, a = b := by
    rintro G rfl
    constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩
      cases x with
      | true => exact absurd (hx rfl) (by decide)
      | false =>
        cases y with
        | true => exact absurd (hy rfl) (by decide)
        | false => rfl
    · intro h
      have h' := _root_.congrArg Subtype.val
        (h ⟨true, fun _ => rfl⟩ ⟨false, fun h => Bool.noConfusion h⟩)
      exact Bool.noConfusion h'
  obtain ⟨h1, h2⟩ := key D.groups hD
  exact h2 (D.homology_unique (k := 1) (Nat.le_refl 1) h1)

/-! ## Euler Characteristic -/

/-- The alternating sum of the Betti numbers up to degree `n`. -/
def eulerSum (b : Nat → Nat) (n : Nat) : Int :=
  ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (b k : Int)

/-- The powers of -1, by parity of the exponent. -/
theorem neg_one_pow_eq_ite (k : Nat) :
    (-1 : Int) ^ k = if k % 2 = 0 then 1 else -1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Int.pow_succ, ih]
      split <;> split <;> omega

/-- For Betti numbers symmetric about an odd dimension, the alternating sum
vanishes: the terms in degrees `k` and `n - k` cancel. -/
theorem eulerSum_eq_zero (b : Nat → Nat) (n : Nat) (hn : Odd n)
    (h : ∀ k, k ≤ n → b k = b (n - k)) : eulerSum b n = 0 := by
  have hr := Finset.sum_range_reflect (fun k => (-1 : Int) ^ k * (b k : Int)) (n + 1)
  have hneg : ∑ k ∈ Finset.range (n + 1),
        (-1 : Int) ^ (n + 1 - 1 - k) * (b (n + 1 - 1 - k) : Int) =
      -∑ k ∈ Finset.range (n + 1), (-1 : Int) ^ k * (b k : Int) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.add_sub_cancel, ← h k hk']
    have hs : (-1 : Int) ^ (n - k) = -(-1) ^ k := by
      rw [neg_one_pow_eq_ite, neg_one_pow_eq_ite]
      rw [Nat.odd_iff] at hn
      split <;> split <;> omega
    rw [hs]
    exact Int.neg_mul _ _
  have hz : eulerSum b n = -eulerSum b n := by
    unfold eulerSum
    rw [← hneg]
    exact hr.symm
  omega

/-- Euler characteristic data. -/
structure EulerCharacteristic where
  /-- The top dimension. -/
  dim : Nat
  /-- Betti numbers. -/
  betti : Nat → Nat
  /-- The Euler characteristic. -/
  chi : Int
  /-- It is the alternating sum of the Betti numbers. -/
  chi_eq : Path chi (eulerSum betti dim)

/-- An odd-dimensional closed oriented manifold, seen through its Betti numbers:
they are symmetric about the middle dimension. -/
structure OddDimensionalEuler where
  /-- Euler characteristic. -/
  euler : EulerCharacteristic
  /-- The dimension is odd. -/
  dim_odd : Odd euler.dim
  /-- Poincaré duality for Betti numbers. -/
  betti_symm : ∀ k, k ≤ euler.dim → euler.betti k = euler.betti (euler.dim - k)

/-- For an odd-dimensional closed oriented manifold, χ = 0. -/
noncomputable def OddDimensionalEuler.chi_zero (E : OddDimensionalEuler) :
    Path E.euler.chi 0 :=
  Path.trans E.euler.chi_eq
    (Path.stepChain (eulerSum_eq_zero _ _ E.dim_odd E.betti_symm))

/-- Betti numbers of the circle. -/
def circleBetti : Nat → Nat
  | 0 => 1
  | 1 => 1
  | _ + 2 => 0

/-- Example: the circle, with χ(S¹) = 1 - 1. -/
noncomputable def circleEuler : OddDimensionalEuler where
  euler :=
    { dim := 1
      betti := circleBetti
      chi := 1 - 1
      chi_eq := Path.stepChain (by decide) }
  dim_odd := by decide
  betti_symm := fun k hk => by
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl

/-- The interval has Euler characteristic 1, so its Betti numbers can't be
symmetric in dimension 1. -/
theorem interval_eulerSum : eulerSum (fun k => if k = 0 then 1 else 0) 1 = 1 := by
  decide

/-! ## Intersection Form -/

/-- The intersection form of a closed oriented `4k`-manifold, diagonalized over the
rationals: the list of signs of its diagonal entries, `true` for a positive one. -/
structure IntersectionForm where
  /-- The signs of the diagonal entries. -/
  signs : List Bool

namespace IntersectionForm

/-- Rank of the middle homology. -/
def rank (Q : IntersectionForm) : Nat :=
  Q.signs.length

/-- The contribution of one diagonal entry to the signature. -/
def signValue (b : Bool) : Int :=
  if b then 1 else -1

/-- Signature: the number of positive entries minus the number of negative ones. -/
def signature (Q : IntersectionForm) : Int :=
  (Q.signs.map signValue).sum

/-- The form of the same manifold with the opposite orientation. -/
def reversed (Q : IntersectionForm) : IntersectionForm :=
  ⟨Q.signs.map Bool.not⟩

/-- The signature and the rank have the same parity. -/
theorem signature_mod_two (Q : IntersectionForm) :
    Q.signature % 2 = (Q.rank : Int) % 2 := by
  obtain ⟨l⟩ := Q
  show (l.map signValue).sum % 2 = (l.length : Int) % 2
  induction l with
  | nil => rfl
  | cons b l ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons]
      have hb : signValue b % 2 = 1 := by cases b <;> decide
      push_cast
      omega

/-- Reversing the orientation negates the signature. -/
theorem signature_reversed (Q : IntersectionForm) :
    Q.reversed.signature = -Q.signature := by
  obtain ⟨l⟩ := Q
  show ((l.map Bool.not).map signValue).sum = -(l.map signValue).sum
  induction l with
  | nil => rfl
  | cons b l ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
      cases b <;> simp [signValue] <;> omega

/-- `signature_reversed` as a computational path. -/
noncomputable def signature_reversed_path (Q : IntersectionForm) :
    Path Q.reversed.signature (-Q.signature) :=
  Path.stepChain Q.signature_reversed

end IntersectionForm

/-- The intersection form of S⁴. -/
def s4IntersectionForm : IntersectionForm :=
  ⟨[]⟩

/-- The intersection form of the complex projective plane. -/
def cp2IntersectionForm : IntersectionForm :=
  ⟨[true]⟩

/-- The complex projective plane and its reverse have different signatures, so it
has no orientation-reversing self-equivalence. -/
theorem cp2_ne_reversed :
    cp2IntersectionForm.signature ≠ cp2IntersectionForm.reversed.signature := by
  decide

end PoincareDuality
end Homotopy
end Path

end ComputationalPaths
