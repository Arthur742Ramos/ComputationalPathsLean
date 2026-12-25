/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Tactic.Ring

/-!
# Derived Algebraic Geometry Basics

This module formalizes the foundations of derived algebraic geometry in the
computational paths framework. We formalize the first two levels of a simplicial
commutative ring with its π₀, and square-zero extensions with their sections.

## Mathematical Background

Derived algebraic geometry extends algebraic geometry by replacing commutative
rings with simplicial commutative rings (or E_∞-ring spectra). Key ideas:

1. **Simplicial commutative rings**: commutative ring objects in simplicial sets
2. **Derived schemes**: locally ringed ∞-topoi with affine covers
3. **Cotangent complex**: L_{B/A} measures infinitesimal deformations
4. **Deformation theory**: controlled by the cotangent complex

Schemes and the cotangent complex itself are not formalized; what is here is the
affine case in degree 0 and the derivations that the complex classifies.

## Key Results

| Definition/Theorem | Description |
|-------------------|-------------|
| `CommRingData`, `RingHom` | Commutative rings and homomorphisms |
| `SimplicialRing` | The levels 0 and 1 of a simplicial commutative ring |
| `SimplicialRing.pi0_eq_iff` | Two elements are equal in π₀ exactly if an edge joins them |
| `ofIdeal` | A simplicial resolution of a quotient ring |
| `pi0_ofIdeal` | Its π₀ is the quotient by the ideal |
| `SquareZeroExtension` | Square-zero extensions |
| `section_iff` | The sections of the dual numbers are the derivations |

## References

- Lurie, "Derived Algebraic Geometry"
- Toën–Vezzosi, "Homotopical Algebraic Geometry II"
- Illusie, "Complexe cotangent et déformations"
-/

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace DerivedAlgebraicGeometry

universe u v

/-! ## Commutative rings -/

/-- A commutative ring (data-level). -/
structure CommRingData (R : Type u) where
  /-- Zero. -/
  zero : R
  /-- One. -/
  one : R
  /-- Addition. -/
  add : R → R → R
  /-- Multiplication. -/
  mul : R → R → R
  /-- Negation. -/
  neg : R → R
  /-- Additive associativity. -/
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  /-- Additive commutativity. -/
  add_comm : ∀ a b, add a b = add b a
  /-- Additive identity. -/
  add_zero : ∀ a, add a zero = a
  /-- Additive inverse. -/
  add_neg : ∀ a, add a (neg a) = zero
  /-- Multiplicative associativity. -/
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  /-- Multiplicative commutativity. -/
  mul_comm : ∀ a b, mul a b = mul b a
  /-- Multiplicative identity. -/
  mul_one : ∀ a, mul a one = a
  /-- Distributivity. -/
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Ring homomorphism. -/
structure RingHom {R S : Type u} (RR : CommRingData R) (RS : CommRingData S) where
  /-- Underlying function. -/
  toFun : R → S
  /-- Preserves zero. -/
  map_zero : toFun RR.zero = RS.zero
  /-- Preserves one. -/
  map_one : toFun RR.one = RS.one
  /-- Preserves addition. -/
  map_add : ∀ a b, toFun (RR.add a b) = RS.add (toFun a) (toFun b)
  /-- Preserves multiplication. -/
  map_mul : ∀ a b, toFun (RR.mul a b) = RS.mul (toFun a) (toFun b)

/-- The data of a commutative ring of Mathlib. -/
def CommRingData.of (R : Type u) [CommRing R] : CommRingData R where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := Neg.neg
  add_assoc := _root_.add_assoc
  add_comm := _root_.add_comm
  add_zero := _root_.add_zero
  add_neg := add_neg_cancel
  mul_assoc := _root_.mul_assoc
  mul_comm := _root_.mul_comm
  mul_one := _root_.mul_one
  mul_add := _root_.mul_add

/-! ## Simplicial Commutative Rings -/

/-- The levels 0 and 1 of a simplicial commutative ring.  They determine `π₀`. -/
structure SimplicialRing (R₀ : Type u) (R₁ : Type v) [CommRing R₀] [CommRing R₁] where
  /-- The face map to the first vertex of an edge. -/
  source : R₁ →+* R₀
  /-- The face map to the second vertex. -/
  target : R₁ →+* R₀
  /-- The degeneracy map. -/
  degen : R₀ →+* R₁
  /-- The simplicial identity for the first face. -/
  source_degen : ∀ a, Path (source (degen a)) a
  /-- The simplicial identity for the second face. -/
  target_degen : ∀ a, Path (target (degen a)) a

namespace SimplicialRing

variable {R₀ : Type u} {R₁ : Type v} [CommRing R₀] [CommRing R₁] (R : SimplicialRing R₀ R₁)

/-- Two vertices are joined if there is an edge between them. -/
def Joined (a b : R₀) : Prop := ∃ c, R.source c = a ∧ R.target c = b

/-- `π₀` of a simplicial ring: the coequalizer of the two face maps. -/
def Pi0 : Type u := Quot R.Joined

/-- In a simplicial ring this is an equivalence relation already: the horns can be filled with
the ring operations. -/
theorem joined_equivalence : Equivalence R.Joined where
  refl := fun a => ⟨R.degen a, (R.source_degen a).toEq, (R.target_degen a).toEq⟩
  symm := by
    rintro a b ⟨c, rfl, rfl⟩
    refine ⟨R.degen (R.source c) - c + R.degen (R.target c), ?_, ?_⟩
    · rw [map_add, map_sub, (R.source_degen _).toEq, (R.source_degen _).toEq, sub_self,
        zero_add]
    · rw [map_add, map_sub, (R.target_degen _).toEq, (R.target_degen _).toEq,
        sub_add_cancel]
  trans := by
    rintro a b d ⟨c, rfl, h⟩ ⟨c', h', rfl⟩
    refine ⟨c + c' - R.degen b, ?_, ?_⟩
    · rw [map_sub, map_add, (R.source_degen _).toEq, h', add_sub_cancel_right]
    · rw [map_sub, map_add, (R.target_degen _).toEq, h, add_sub_cancel_left]

/-- Two elements are equal in `π₀` exactly if one edge joins them. -/
theorem pi0_eq_iff (a b : R₀) :
    (Quot.mk R.Joined a : R.Pi0) = Quot.mk R.Joined b ↔ R.Joined a b :=
  ⟨fun h => (Equivalence.eqvGen_iff R.joined_equivalence).1 (Quot.eqvGen_exact h),
    fun h => Quot.sound h⟩

/-- The multiplication of `π₀`. -/
def pi0Mul : R.Pi0 → R.Pi0 → R.Pi0 :=
  Quot.map₂ (· * ·)
    (by
      rintro a _ _ ⟨c, rfl, rfl⟩
      exact ⟨R.degen a * c, by rw [map_mul, (R.source_degen a).toEq],
        by rw [map_mul, (R.target_degen a).toEq]⟩)
    (by
      rintro _ _ b ⟨c, rfl, rfl⟩
      exact ⟨c * R.degen b, by rw [map_mul, (R.source_degen b).toEq],
        by rw [map_mul, (R.target_degen b).toEq]⟩)

end SimplicialRing

/-- The pairs of elements that are congruent modulo an ideal. -/
def congruentPairs {A : Type u} [CommRing A] (I : Ideal A) : Subring (A × A) where
  carrier := { x | x.1 - x.2 ∈ I }
  zero_mem' := by
    show (0 : A) - 0 ∈ I
    rw [sub_zero]
    exact I.zero_mem
  one_mem' := by
    show (1 : A) - 1 ∈ I
    rw [sub_self]
    exact I.zero_mem
  add_mem' := fun {x y} hx hy => by
    show x.1 + y.1 - (x.2 + y.2) ∈ I
    rw [show x.1 + y.1 - (x.2 + y.2) = (x.1 - x.2) + (y.1 - y.2) by ring]
    exact I.add_mem hx hy
  neg_mem' := fun {x} hx => by
    show -x.1 - -x.2 ∈ I
    rw [show -x.1 - -x.2 = -(x.1 - x.2) by ring]
    exact I.neg_mem hx
  mul_mem' := fun {x y} hx hy => by
    show x.1 * y.1 - x.2 * y.2 ∈ I
    rw [show x.1 * y.1 - x.2 * y.2 = y.1 * (x.1 - x.2) + x.2 * (y.1 - y.2) by ring]
    exact I.add_mem (I.mul_mem_left _ hx) (I.mul_mem_left _ hy)

/-- The simplicial ring of an ideal: its edges are the congruent pairs. -/
noncomputable def ofIdeal {A : Type u} [CommRing A] (I : Ideal A) :
    SimplicialRing A (congruentPairs I) where
  source := (_root_.RingHom.fst A A).comp (congruentPairs I).subtype
  target := (_root_.RingHom.snd A A).comp (congruentPairs I).subtype
  degen := ((_root_.RingHom.id A).prod (_root_.RingHom.id A)).codRestrict _ (fun a => by
    show a - a ∈ I
    rw [sub_self]
    exact I.zero_mem)
  source_degen := fun _ => Path.refl _
  target_degen := fun _ => Path.refl _

/-- Its `π₀` identifies two elements exactly if their difference is in the ideal, that is, if
they are equal in the quotient ring. -/
theorem pi0_ofIdeal {A : Type u} [CommRing A] (I : Ideal A) (a b : A) :
    (Quot.mk (ofIdeal I).Joined a : (ofIdeal I).Pi0) = Quot.mk (ofIdeal I).Joined b ↔
      Ideal.Quotient.mk I a = Ideal.Quotient.mk I b := by
  rw [(ofIdeal I).pi0_eq_iff, Ideal.Quotient.eq]
  constructor
  · rintro ⟨c, rfl, rfl⟩
    exact c.2
  · exact fun h => ⟨⟨(a, b), h⟩, rfl, rfl⟩

/-- For the ideal zero, which gives the constant simplicial ring, `π₀` is the ring itself. -/
theorem pi0_constant {A : Type u} [CommRing A] (a b : A) :
    (Quot.mk (ofIdeal (⊥ : Ideal A)).Joined a : (ofIdeal (⊥ : Ideal A)).Pi0) =
      Quot.mk (ofIdeal (⊥ : Ideal A)).Joined b ↔ a = b := by
  rw [pi0_ofIdeal, Ideal.Quotient.eq, Submodule.mem_bot, sub_eq_zero]

/-- For the even integers `π₀` identifies 0 with 2 and not with 1. -/
theorem pi0_even :
    let R := ofIdeal (Ideal.span {(2 : Int)})
    (Quot.mk R.Joined 0 : R.Pi0) = Quot.mk R.Joined 2 ∧
      (Quot.mk R.Joined 0 : R.Pi0) ≠ Quot.mk R.Joined 1 := by
  constructor
  · rw [pi0_ofIdeal, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    decide
  · rw [Ne, pi0_ofIdeal, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    decide

/-! ## Square-zero extensions -/

/-- A square-zero extension of a ring. -/
structure SquareZeroExtension {R S : Type u} (RR : CommRingData R) (RS : CommRingData S) where
  /-- The projection. -/
  proj : RingHom RR RS
  /-- It is surjective. -/
  surj : ∀ s, ∃ r, proj.toFun r = s
  /-- The product of two elements of the kernel is zero. -/
  square_zero : ∀ x y, proj.toFun x = RS.zero → proj.toFun y = RS.zero →
    Path (RR.mul x y) RR.zero

open DualNumber TrivSqZeroExt

/-- The dual numbers. -/
noncomputable def dualNumbers (A : Type u) [CommRing A] :
    SquareZeroExtension (CommRingData.of (DualNumber A)) (CommRingData.of A) where
  proj :=
    { toFun := fst
      map_zero := rfl
      map_one := rfl
      map_add := fun _ _ => rfl
      map_mul := fun _ _ => rfl }
  surj := fun a => ⟨inl a, rfl⟩
  square_zero := fun x y hx hy => Path.stepChain (by
    have hx' : fst x = 0 := hx
    have hy' : fst y = 0 := hy
    show x * y = 0
    ext <;> simp [hx', hy'])

/-- The first projection of a componentwise product is no square-zero extension. -/
theorem componentwise_not_square_zero :
    ¬ ∃ X : SquareZeroExtension (CommRingData.of (Int × Int)) (CommRingData.of Int),
      ∀ x, X.proj.toFun x = x.1 := by
  rintro ⟨X, h⟩
  have h1 := (X.square_zero (0, 1) (0, 1) (h _) (h _)).toEq
  exact absurd (_root_.congrArg Prod.snd h1) (by decide)

/-- A map `D` gives a section `a ↦ a + D a ε` of the dual numbers exactly if it is a
derivation.  The cotangent complex classifies these sections in degree 0. -/
theorem section_iff {A : Type u} [CommRing A] (D : A → A) :
    (∃ s : RingHom (CommRingData.of A) (CommRingData.of (DualNumber A)),
        ∀ a, s.toFun a = inl a + inr (D a)) ↔
      (∀ a b, D (a + b) = D a + D b) ∧ ∀ a b, D (a * b) = a * D b + D a * b := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨fun a b => ?_, fun a b => ?_⟩
    · have h : s.toFun (a + b) = s.toFun a + s.toFun b := s.map_add a b
      rw [hs, hs, hs] at h
      simpa using _root_.congrArg snd h
    · have h : s.toFun (a * b) = s.toFun a * s.toFun b := s.map_mul a b
      rw [hs, hs, hs] at h
      simpa [mul_comm] using _root_.congrArg snd h
  · rintro ⟨hadd, hmul⟩
    have h0 : D 0 = 0 := by simpa using hadd 0 0
    have h1 : D 1 = 0 := by simpa using hmul 1 1
    exact ⟨{ toFun := fun a => inl a + inr (D a)
             map_zero := by
              show (inl 0 + inr (D 0) : DualNumber A) = 0
              rw [h0, inl_zero, inr_zero, add_zero]
             map_one := by
              show (inl 1 + inr (D 1) : DualNumber A) = 1
              rw [h1, inl_one, inr_zero, add_zero]
             map_add := fun a b => by
              show (inl (a + b) + inr (D (a + b)) : DualNumber A) =
                inl a + inr (D a) + (inl b + inr (D b))
              rw [hadd]
              ext <;> simp
             map_mul := fun a b => by
              show (inl (a * b) + inr (D (a * b)) : DualNumber A) =
                (inl a + inr (D a)) * (inl b + inr (D b))
              rw [hmul]
              ext <;> simp [mul_comm] }, fun _ => rfl⟩

end DerivedAlgebraicGeometry
end Algebra
end Path
end ComputationalPaths
