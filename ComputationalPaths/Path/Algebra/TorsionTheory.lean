/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Torsion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Torsion Theories with Path-valued Exact Sequences

This module formalizes torsion pairs on abelian groups: two classes of groups
without homomorphisms from the first to the second one, such that every group is
an extension of a group in the second class by one in the first. The examples are
the torsion groups and the groups that a number annihilates. The last section has
the mutation of clusters of type A₂, which belongs to the tilting theory of the
quiver with two vertices and one arrow.

## Key Results

- `TorsionPair`: torsion pair with `Path`-valued orthogonality (`Hom = 0`)
- `TorsionPair.radical_greatest`, `TorsionPair.radical_unique`: the torsion part is
  the greatest subgroup in the first class, so it is determined by the classes
- `TorsionPair.radical_map`: it is preserved by homomorphisms
- `standard`: the torsion pair of torsion groups and torsion-free groups
- `swapped_not_orthogonal`: with exchanged classes orthogonality fails
- `ClusterSeed.mutate_five`: five mutations of a cluster of type A₂ return to it
- `ClusterSeed.mutate_not_two`: two of them don't

## References

- Assem–Simson–Skowroński, *Elements of the Representation Theory of
  Associative Algebras*
- Buan–Marsh–Reineke–Reiten–Todorov, *Tilting Theory and Cluster Combinatorics*
- Dickson, *A Torsion Theory for Abelian Categories*
-/

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace TorsionTheory

universe u

/-! ## Torsion pairs -/

/-- A torsion pair on the abelian groups. -/
structure TorsionPair where
  /-- The torsion groups. -/
  Torsion : ∀ (A : Type u) [AddCommGroup A], Prop
  /-- The torsion-free groups. -/
  Free : ∀ (A : Type u) [AddCommGroup A], Prop
  /-- Orthogonality: homomorphisms from a torsion group to a torsion-free one are zero. -/
  orthogonal : ∀ (A B : Type u) [AddCommGroup A] [AddCommGroup B], Torsion A → Free B →
    ∀ (f : A →+ B) (a : A), Path (f a) 0
  /-- The torsion part of a group. -/
  radical : ∀ (A : Type u) [AddCommGroup A], AddSubgroup A
  /-- It is a torsion group. -/
  radical_torsion : ∀ (A : Type u) [AddCommGroup A], Torsion (radical A)
  /-- The quotient by it is torsion-free. -/
  quotient_free : ∀ (A : Type u) [AddCommGroup A], Free (A ⧸ radical A)

namespace TorsionPair

variable (P : TorsionPair.{u})

/-- The exact sequence of a group: the composite of the inclusion of the torsion part and the
projection is zero. -/
noncomputable def sequence_zero (A : Type u) [AddCommGroup A] (a : P.radical A) :
    Path (QuotientAddGroup.mk' (P.radical A) a) 0 :=
  P.orthogonal _ _ (P.radical_torsion A) (P.quotient_free A)
    ((QuotientAddGroup.mk' (P.radical A)).comp (P.radical A).subtype) a

/-- The torsion part contains every subgroup that is a torsion group. -/
theorem radical_greatest (A : Type u) [AddCommGroup A] (H : AddSubgroup A) (h : P.Torsion H) :
    H ≤ P.radical A := by
  intro x hx
  have h1 := (P.orthogonal _ _ h (P.quotient_free A)
    ((QuotientAddGroup.mk' (P.radical A)).comp H.subtype) ⟨x, hx⟩).toEq
  exact (QuotientAddGroup.eq_zero_iff x).1 h1

/-- So it is determined by the first class. -/
theorem radical_unique (Q : TorsionPair.{u})
    (h : ∀ (A : Type u) [AddCommGroup A], P.Torsion A ↔ Q.Torsion A) (A : Type u)
    [AddCommGroup A] : P.radical A = Q.radical A :=
  le_antisymm (Q.radical_greatest A _ ((h _).1 (P.radical_torsion A)))
    (P.radical_greatest A _ ((h _).2 (Q.radical_torsion A)))

/-- A homomorphism maps the torsion part into the torsion part. -/
theorem radical_map {A B : Type u} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (a : A)
    (ha : a ∈ P.radical A) : f a ∈ P.radical B := by
  have h1 := (P.orthogonal _ _ (P.radical_torsion A) (P.quotient_free B)
    ((QuotientAddGroup.mk' (P.radical B)).comp (f.comp (P.radical A).subtype)) ⟨a, ha⟩).toEq
  exact (QuotientAddGroup.eq_zero_iff (f a)).1 h1

/-- A group in both classes is zero. -/
theorem both_classes {A : Type u} [AddCommGroup A] (h : P.Torsion A) (h' : P.Free A) (a : A) :
    a = 0 :=
  (P.orthogonal A A h h' (AddMonoidHom.id A) a).toEq

end TorsionPair

/-- The groups in which every element has a positive multiple that is zero, and the groups in
which only zero has one. -/
noncomputable def standard : TorsionPair.{u} where
  Torsion := fun A _ => ∀ a : A, ∃ n : Nat, 0 < n ∧ n • a = 0
  Free := fun A _ => ∀ a : A, ∀ n : Nat, 0 < n → n • a = 0 → a = 0
  orthogonal := fun A B _ _ hA hB f a => Path.stepChain (by
    obtain ⟨n, hn, h⟩ := hA a
    exact hB (f a) n hn (by rw [← map_nsmul, h, map_zero]))
  radical := fun A _ =>
    { carrier := { a | ∃ n : Nat, 0 < n ∧ n • a = 0 }
      zero_mem' := ⟨1, Nat.one_pos, smul_zero _⟩
      add_mem' := by
        rintro a b ⟨n, hn, ha⟩ ⟨m, hm, hb⟩
        refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
        rw [smul_add, mul_comm n m, mul_nsmul', ha, smul_zero, mul_comm m n, mul_nsmul', hb,
          smul_zero, add_zero]
      neg_mem' := by
        rintro a ⟨n, hn, ha⟩
        exact ⟨n, hn, by rw [smul_neg, ha, neg_zero]⟩ }
  radical_torsion := fun A _ => by
    rintro ⟨a, n, hn, h⟩
    exact ⟨n, hn, Subtype.ext h⟩
  quotient_free := fun A _ => by
    intro x n hn h
    induction x using QuotientAddGroup.induction_on with
    | H a =>
        have h1 : (QuotientAddGroup.mk (n • a) : A ⧸ _) = 0 := h
        obtain ⟨m, hm, h2⟩ := (QuotientAddGroup.eq_zero_iff (n • a)).1 h1
        exact (QuotientAddGroup.eq_zero_iff a).2 ⟨m * n, Nat.mul_pos hm hn, by
          rw [mul_nsmul', h2]⟩

/-- In `ℤ × ℤ/2` the torsion part consists of the elements with first entry 0. -/
theorem radical_example (x : Int × ZMod 2) :
    x ∈ standard.radical (Int × ZMod 2) ↔ x.1 = 0 := by
  constructor
  · rintro ⟨n, hn, h⟩
    have h1 : n • x.1 = 0 := _root_.congrArg Prod.fst h
    rw [nsmul_eq_mul] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · omega
    · exact h2
  · intro h
    refine ⟨2, by decide, Prod.ext ?_ ?_⟩
    · show 2 • x.1 = 0
      rw [h, smul_zero]
    · exact (show ∀ y : ZMod 2, 2 • y = 0 by decide) x.2

/-- With the two classes exchanged orthogonality fails: the projection of the integers to the
integers modulo 2 is not zero. -/
theorem swapped_not_orthogonal :
    ¬ ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B], standard.Free A → standard.Torsion B →
      ∀ (f : A →+ B) (a : A), f a = 0 := by
  intro h
  refine absurd (h Int (ZMod 2) ?_ ?_ (Int.castAddHom (ZMod 2)) 1) (by decide)
  · intro a n hn h1
    rw [nsmul_eq_mul] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · omega
    · exact h2
  · exact fun a => ⟨2, by decide, (show ∀ y : ZMod 2, 2 • y = 0 by decide) a⟩

/-! ## Mutation of type A₂ -/

/-- A cluster of type A₂ with values in a field. -/
@[ext] structure ClusterSeed (K : Type u) where
  /-- The variable that is replaced next. -/
  x : K
  /-- The other variable. -/
  y : K

namespace ClusterSeed

variable {K : Type u} [Field K]

/-- The mutation: the exchange relation is `x x' = 1 + y`. -/
def mutate (s : ClusterSeed K) : ClusterSeed K := ⟨s.y, (1 + s.y) / s.x⟩

/-- The exchange relation. -/
noncomputable def exchange (s : ClusterSeed K) (h : s.x ≠ 0) :
    Path (s.x * s.mutate.y) (1 + s.y) :=
  Path.stepChain (mul_div_cancel₀ _ h)

/-- Five mutations return to the cluster, if the variables that occur are not zero.  They
correspond to the five clusters, or the five tilting objects of the cluster category. -/
noncomputable def mutate_five (s : ClusterSeed K) (hx : s.x ≠ 0) (hy : s.y ≠ 0)
    (h1 : 1 + s.y ≠ 0) (h2 : 1 + s.x ≠ 0) (h3 : 1 + s.x + s.y ≠ 0) :
    Path s.mutate.mutate.mutate.mutate.mutate s :=
  Path.stepChain (by
    have e3 : s.mutate.mutate = ⟨(1 + s.y) / s.x, (1 + s.x + s.y) / (s.x * s.y)⟩ := by
      ext
      · rfl
      · show (1 + (1 + s.y) / s.x) / s.y = _
        field_simp
        ring
    have e4 : s.mutate.mutate.mutate =
        ⟨(1 + s.x + s.y) / (s.x * s.y), (1 + s.x) / s.y⟩ := by
      rw [e3]
      ext
      · rfl
      · show (1 + (1 + s.x + s.y) / (s.x * s.y)) / ((1 + s.y) / s.x) = (1 + s.x) / s.y
        field_simp
        ring
    have e5 : s.mutate.mutate.mutate.mutate = ⟨(1 + s.x) / s.y, s.x⟩ := by
      rw [e4]
      ext
      · rfl
      · show (1 + (1 + s.x) / s.y) / ((1 + s.x + s.y) / (s.x * s.y)) = s.x
        have h4 : 1 + (1 + s.x) / s.y = (1 + s.x + s.y) / s.y := by
          field_simp
          ring
        rw [h4]
        field_simp
    rw [e5]
    ext
    · rfl
    · show (1 + s.x) / ((1 + s.x) / s.y) = s.y
      field_simp)

/-- Two mutations don't. -/
theorem mutate_not_two :
    (⟨1, 1⟩ : ClusterSeed Rat).mutate.mutate = ⟨2, 3⟩ := by
  ext <;> norm_num [mutate]

end ClusterSeed

end TorsionTheory
end Algebra
end Path
end ComputationalPaths
