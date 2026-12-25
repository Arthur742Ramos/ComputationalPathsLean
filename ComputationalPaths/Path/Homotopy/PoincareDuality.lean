/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.HomologicalAlgebra
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# Poincaré Duality for Computational Paths

Poincaré duality relates the homology and cohomology of an oriented closed
manifold of dimension `n`: the cap product with the fundamental class is an
isomorphism `Hᵏ(M) ≅ H_{n-k}(M)` for `k ≤ n`.  Here the groups, the cap product and
the fundamental class are data, with the condition that this map has an inverse.
The module derives what this says about homology, Betti numbers and Euler
characteristics.  That manifolds satisfy it is not proved, and the groups are not
computed from a space.

## Key Results

- `PoincareDualityData.dualityMap_one`: the unit class goes to the fundamental class
- `PoincareDualityData.fundamentalClass_ne_zero`: the fundamental class is not zero
- `PoincareDualityData.homology_unique`: duality determines homology from
  cohomology
- `circleDuality`: duality for the circle with coefficients mod 2
- `interval_no_duality`: the interval, which has a boundary, has no duality in
  dimension 1
- `circleDuality_fundamental`: the fundamental class of the circle is its nonzero class
- `eulerSum_eq_zero`: with duality in odd dimension the Euler characteristic is 0
- `IntersectionForm.signature_mod_two`: the signature has the parity of the rank
- `cp2_ne_reversed`: the complex projective plane and its reverse have different
  signatures

## References

- Hatcher, *Algebraic Topology*, Section 3.3
-/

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
  [homGroup : ∀ k, AddCommGroup (homology k)]
  [cohomGroup : ∀ k, AddCommGroup (cohomology k)]

attribute [instance] HomCohomGroups.homGroup HomCohomGroups.cohomGroup

/-- Zero in homology. -/
def HomCohomGroups.homZero (G : HomCohomGroups.{u}) (k : Nat) : G.homology k := 0

/-- Zero in cohomology. -/
def HomCohomGroups.cohomZero (G : HomCohomGroups.{u}) (k : Nat) : G.cohomology k := 0

/-! ## Cap Product -/

/-- The cap product `H_m ⊗ Hᵏ → H_{m-k}` (Hatcher, Section 3.3): it is additive in both
arguments, the unit class acts as the identity, and it is zero if `k` is greater than `m`, where
the target is not the group with index `m - k`.  The compatibility with the cup product is not
recorded. -/
structure CapProduct (G : HomCohomGroups.{u}) where
  /-- The cap product: H_m ⊗ Hᵏ → H_{m-k}. -/
  cap : (m k : Nat) → G.homology m →+ G.cohomology k →+ G.homology (m - k)
  /-- The unit class in H⁰. -/
  one : G.cohomology 0
  /-- Cap with the unit class is the identity. -/
  cap_one : ∀ m (x : G.homology m), cap m 0 x one = x
  /-- Above the diagonal the product is zero. -/
  cap_above : ∀ m k, m < k → ∀ x y, cap m k x y = 0

/-- Cap with the zero cohomology class is zero. -/
theorem CapProduct.cap_zero {G : HomCohomGroups.{u}} (C : CapProduct G) (m k : Nat)
    (x : G.homology m) : C.cap m k x (G.cohomZero k) = G.homZero (m - k) :=
  map_zero _

/-! ## Poincaré Duality Data -/

/-- Poincaré duality in dimension `n`: groups with a cap product and a fundamental class `[M]` in
degree `n`, such that `x ↦ [M] ∩ x` is an isomorphism Hᵏ(M) ≅ H_{n-k}(M) for `k ≤ n` (Hatcher,
Theorem 3.30).  Above `n` the index `n - k` is no longer a degree, so nothing is asked there. -/
structure PoincareDualityData (n : Nat) where
  /-- Homology/cohomology of the manifold. -/
  groups : HomCohomGroups.{u}
  /-- The cap product. -/
  cap : CapProduct groups
  /-- The fundamental class, in degree `n`. -/
  fundamentalClass : groups.homology n
  /-- The inverse map. -/
  dualityInv : (k : Nat) → groups.homology (n - k) → groups.cohomology k
  /-- The round trip on cohomology. -/
  left_inv : ∀ k, k ≤ n → ∀ x, Path (dualityInv k (cap.cap n k fundamentalClass x)) x
  /-- The round trip on homology. -/
  right_inv : ∀ k, k ≤ n → ∀ y, Path (cap.cap n k fundamentalClass (dualityInv k y)) y

/-- The duality map Hᵏ → H_{n-k}: the cap product with the fundamental class. -/
def PoincareDualityData.dualityMap {n : Nat} (D : PoincareDualityData.{u} n) (k : Nat) :
    D.groups.cohomology k →+ D.groups.homology (n - k) :=
  D.cap.cap n k D.fundamentalClass

/-- An oriented closed manifold of dimension `n`, seen through its homology: a type with groups
that satisfy Poincaré duality.  The groups are recorded, not computed from the carrier. -/
structure OrientedManifold (n : Nat) extends PoincareDualityData.{u} n where
  /-- Carrier type. -/
  carrier : Type u

/-- If cohomology in degree `k` has one element, so has homology in the dual
degree. -/
theorem PoincareDualityData.homology_unique {n : Nat} (D : PoincareDualityData.{u} n)
    {k : Nat} (hk : k ≤ n) (h : ∀ x y : D.groups.cohomology k, x = y)
    (a b : D.groups.homology (n - k)) : a = b :=
  (D.right_inv k hk a).toEq.symm.trans
    ((_root_.congrArg (D.dualityMap k) (h _ _)).trans (D.right_inv k hk b).toEq)

/-- Duality sends the unit class to the fundamental class. -/
noncomputable def PoincareDualityData.dualityMap_one {n : Nat} (D : PoincareDualityData.{u} n) :
    Path (D.dualityMap 0 D.cap.one) D.fundamentalClass :=
  Path.stepChain (D.cap.cap_one n D.fundamentalClass)

/-- If the unit class is not zero, neither is the fundamental class. -/
theorem PoincareDualityData.fundamentalClass_ne_zero {n : Nat} (D : PoincareDualityData.{u} n)
    (h : D.cap.one ≠ 0) : D.fundamentalClass ≠ 0 := by
  intro h₀
  apply h
  rw [← (D.left_inv 0 (Nat.zero_le n) D.cap.one).toEq,
    ← (D.left_inv 0 (Nat.zero_le n) 0).toEq, h₀, map_zero, AddMonoidHom.zero_apply,
    AddMonoidHom.zero_apply]

/-! ### Groups with one bit in each degree -/

/-- The group with two elements if `c` is true, and with one element otherwise. -/
abbrev Bit (c : Bool) : Type := {x : Bool // x = true → c = true}

/-- Addition is exclusive or. -/
instance bitGroup (c : Bool) : AddCommGroup (Bit c) :=
  let _ : Zero (Bit c) := ⟨⟨false, fun h => Bool.noConfusion h⟩⟩
  let _ : Add (Bit c) := ⟨fun x y => ⟨xor x.1 y.1, by
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    cases x
    · exact fun h => hy (by simpa using h)
    · exact fun _ => hx rfl⟩⟩
  let _ : Neg (Bit c) := ⟨fun x => x⟩
  { AddGroup.ofLeftAxioms (fun x y z : Bit c => Subtype.ext (Bool.xor_assoc x.1 y.1 z.1))
      (fun x => Subtype.ext (Bool.false_xor x.1)) (fun x => Subtype.ext (Bool.xor_self x.1)) with
    add_comm := fun x y => Subtype.ext (Bool.xor_comm x.1 y.1) }

@[simp] theorem bit_add_val {c : Bool} (x y : Bit c) : (x + y).1 = xor x.1 y.1 := rfl

@[simp] theorem bit_zero_val {c : Bool} : (0 : Bit c).1 = false := rfl

/-- Multiplication of bits, switched on by `g`. -/
def bitMul (g : Bool) {c c' c'' : Bool} (h : g = true → c = true → c' = true → c'' = true) :
    Bit c →+ Bit c' →+ Bit c'' :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => ⟨g && (x.1 && y.1), fun e => by
      rw [Bool.and_eq_true, Bool.and_eq_true] at e
      exact h e.1 (x.2 e.2.1) (y.2 e.2.2)⟩)
    (fun y z => Subtype.ext (by
      show (g && (x.1 && xor y.1 z.1)) = xor (g && (x.1 && y.1)) (g && (x.1 && z.1))
      cases g <;> cases x.1 <;> cases y.1 <;> cases z.1 <;> rfl)))
    (fun x y => AddMonoidHom.ext fun z => Subtype.ext (by
      show (g && (xor x.1 y.1 && z.1)) = xor (g && (x.1 && z.1)) (g && (y.1 && z.1))
      cases g <;> cases x.1 <;> cases y.1 <;> cases z.1 <;> rfl))

@[simp] theorem bitMul_val (g : Bool) {c c' c'' : Bool}
    (h : g = true → c = true → c' = true → c'' = true) (x : Bit c) (y : Bit c') :
    (bitMul g h x y).1 = (g && (x.1 && y.1)) := rfl

/-- Groups with two elements in the degrees where `b` is true, and one element
elsewhere: homology mod 2 with Betti numbers 0 or 1. -/
def groupsOfBits (b : Nat → Bool) : HomCohomGroups.{0} where
  homology := fun k => Bit (b k)
  cohomology := fun k => Bit (b k)

/-- A cap product for Betti numbers 0 and 1 that are symmetric about the middle dimension.  It has
the products with the unit class and the products of the class in degree `n`; all others are set to
zero.  For a point and a sphere there are no others.  For the complex projective plane this is not
the cap product of the space, where the class in `H₂` and the one in `H²` have a nonzero product. -/
def capOfBits (b : Nat → Bool) (n : Nat) (h0 : b 0 = true)
    (h : ∀ k, k ≤ n → b k = b (n - k)) : CapProduct (groupsOfBits b) where
  cap := fun m k => bitMul (decide (k ≤ m) && (decide (k = 0) || decide (m = n))) (by
    intro hg hm hk
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hg
    obtain ⟨hkm, rfl | rfl⟩ := hg
    · exact hm
    · rw [← h k hkm]; exact hk)
  one := ⟨true, fun _ => h0⟩
  cap_one := fun m x => Subtype.ext (by
    show (decide (0 ≤ m) && (decide (0 = 0) || decide (m = n)) && (x.1 && true)) = x.1
    simp)
  cap_above := fun m k hk x y => Subtype.ext (by
    show (decide (k ≤ m) && (decide (k = 0) || decide (m = n)) && (x.1 && y.1)) = false
    rw [decide_eq_false (Nat.not_le.2 hk)]
    rfl)

/-- Move a class between two degrees whose bits agree when `P` holds; without `P`
the result is zero. -/
def moveClass (P : Prop) [Decidable P] {c c' : Bool} (h : P → c = c')
    (x : {x : Bool // x = true → c = true}) : {x : Bool // x = true → c' = true} :=
  if hP : P then ⟨x.1, fun hx => (h hP).symm.trans (x.2 hx)⟩
  else ⟨false, fun h => Bool.noConfusion h⟩

theorem moveClass_val (P : Prop) [Decidable P] {c c' : Bool} (h : P → c = c') (hP : P)
    (x : {x : Bool // x = true → c = true}) : (moveClass P h x).1 = x.1 := by
  simp [moveClass, hP]

/-- Moving a class there and back gives it back. -/
theorem moveClass_moveClass (P : Prop) [Decidable P] {c c' : Bool} (h : P → c = c')
    (h' : P → c' = c) (hP : P) (x : {x : Bool // x = true → c = true}) :
    moveClass P h' (moveClass P h x) = x := by
  simp [moveClass, hP]

/-- Betti numbers that are symmetric about the middle dimension, with one class in degree 0, give
duality mod 2. -/
noncomputable def dualityOfBits (b : Nat → Bool) (n : Nat) (h0 : b 0 = true)
    (h : ∀ k, k ≤ n → b k = b (n - k)) : PoincareDualityData.{0} n where
  groups := groupsOfBits b
  cap := capOfBits b n h0 h
  fundamentalClass := ⟨true, fun _ => by rw [h n (Nat.le_refl n), Nat.sub_self]; exact h0⟩
  dualityInv := fun k y => moveClass (k ≤ n) (fun hk => (h k hk).symm) y
  left_inv := fun k hk x => Path.stepChain (Subtype.ext (by
    refine (moveClass_val _ _ hk _).trans ?_
    show (decide (k ≤ n) && (decide (k = 0) || decide (n = n)) && (true && x.1)) = x.1
    simp [hk]))
  right_inv := fun k hk y => Path.stepChain (Subtype.ext (by
    refine (_root_.congrArg (fun z : Bool => decide (k ≤ n) &&
      (decide (k = 0) || decide (n = n)) && (true && z)) (moveClass_val _ _ hk _)).trans ?_
    simp [hk]))

/-- Poincaré duality mod 2 for a point (n = 0): one class, in degree 0. -/
noncomputable def pointDuality : PoincareDualityData.{0} 0 :=
  dualityOfBits (fun k => decide (k = 0)) 0 rfl
    (fun k hk => by rw [Nat.le_zero.1 hk])

/-- The circle has one class in degree 0 and one in degree 1. -/
def circleBits : Nat → Bool
  | 0 => true
  | 1 => true
  | _ + 2 => false

/-- Poincaré duality mod 2 for the circle. -/
noncomputable def circleDuality : PoincareDualityData.{0} 1 :=
  dualityOfBits circleBits 1 rfl
    (fun k hk => by
      match k, hk with
      | 0, _ => rfl
      | 1, _ => rfl)

/-- The fundamental class of the circle is not zero. -/
theorem circleDuality_fundamental : circleDuality.fundamentalClass ≠ 0 :=
  circleDuality.fundamentalClass_ne_zero fun h =>
    Bool.noConfusion (_root_.congrArg Subtype.val h : true = false)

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
