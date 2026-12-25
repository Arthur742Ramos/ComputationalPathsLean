/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Tactic.Group
import ComputationalPaths.Path.Basic

/-!
# The plus construction on the fundamental group

Quillen's plus construction `X ↦ X⁺` kills a perfect normal subgroup `N` of `π₁(X)`
without changing homology; algebraic K-theory applies it to `BGL(R)`.  This file
treats only the effect on the fundamental group, and on homology in degree one:
`π₁(X⁺)` is the quotient `π₁(X)/N`, and every homomorphism from `π₁(X)` to an
abelian group factors uniquely through it.  No space `BGL(R)⁺` is built, and no
K-group is defined.

A group is given by the data of `SpaceWithPi1` (multiplication, identity, inverse
and three laws).

## Main results

| Name | Statement |
|------|-----------|
| `PerfectSubgroup.eq_one_of_comm` | a perfect subgroup of an abelian group is trivial |
| `circle_not_perfect` | `1 : ℤ` lies in no perfect subgroup of `ℤ` |
| `PerfectSubgroup.a5` | the alternating group on five letters is a perfect subgroup of itself |
| `PlusConstruction.ofPerfect` | the quotient by any perfect normal subgroup |
| `PlusConstruction.quotMul_pi1_map` | the product on that quotient |
| `plus_construction_preserves_homology` | maps to abelian groups factor uniquely through `π₁(X⁺)` |
| `PlusConstruction.factor_quotMul` | the factorisation is a homomorphism |

## References

- Quillen, "Higher algebraic K-theory: I"
- Weibel, "The K-book", Chapter IV
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace AlgebraicKTheoryHomotopy

open scoped commutatorElement

universe u

/-! ## Fundamental groups and perfect subgroups -/

/-- The group data of a fundamental group. -/
structure SpaceWithPi1 where
  /-- Fundamental group elements. -/
  pi1 : Type u
  /-- Group multiplication. -/
  mul : pi1 → pi1 → pi1
  /-- Identity. -/
  one : pi1
  /-- Inverse. -/
  inv : pi1 → pi1
  /-- Associativity. -/
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  /-- Left identity. -/
  one_mul : ∀ a, mul one a = a
  /-- Left inverse. -/
  inv_mul : ∀ a, mul (inv a) a = one

/-- The commutator `b c b⁻¹ c⁻¹`. -/
def SpaceWithPi1.commutator (S : SpaceWithPi1) (b c : S.pi1) : S.pi1 :=
  S.mul (S.mul b c) (S.mul (S.inv b) (S.inv c))

/-- Products of commutators of elements that satisfy `mem`. -/
inductive CommutatorProduct (S : SpaceWithPi1) (mem : S.pi1 → Prop) : S.pi1 → Prop where
  | one : CommutatorProduct S mem S.one
  | mul (b c : S.pi1) {a : S.pi1} : mem b → mem c → CommutatorProduct S mem a →
      CommutatorProduct S mem (S.mul (S.commutator b c) a)

/-- A perfect subgroup: equal to its own commutator subgroup. -/
structure PerfectSubgroup (S : SpaceWithPi1) where
  /-- Membership predicate for the subgroup. -/
  mem : S.pi1 → Prop
  /-- Contains identity. -/
  mem_one : mem S.one
  /-- Closed under multiplication. -/
  mem_mul : ∀ a b, mem a → mem b → mem (S.mul a b)
  /-- Closed under inverse. -/
  mem_inv : ∀ a, mem a → mem (S.inv a)
  /-- Normal: closed under conjugation. -/
  normal : ∀ a g, mem a → mem (S.mul (S.mul g a) (S.inv g))
  /-- Perfect: every element is a product of commutators within the subgroup. -/
  perfect : ∀ a, mem a → CommutatorProduct S mem a

/-- The group laws determine the right inverse. -/
theorem SpaceWithPi1.mul_inv (S : SpaceWithPi1) (a : S.pi1) : S.mul a (S.inv a) = S.one := by
  have h : S.mul (S.mul (S.inv (S.inv a)) (S.inv a)) (S.mul a (S.inv a)) =
      S.mul (S.inv (S.inv a)) (S.inv a) := by
    rw [S.mul_assoc, ← S.mul_assoc (S.inv a) a, S.inv_mul, S.one_mul]
  rwa [S.inv_mul, S.one_mul] at h

/-- In an abelian group every product of commutators is trivial. -/
theorem CommutatorProduct.eq_one {S : SpaceWithPi1} {mem : S.pi1 → Prop}
    (hc : ∀ a b, S.mul a b = S.mul b a) {a : S.pi1} (h : CommutatorProduct S mem a) :
    a = S.one := by
  induction h with
  | one => rfl
  | mul b c _ _ _ ih =>
    rw [ih, hc _ S.one, S.one_mul, SpaceWithPi1.commutator, hc b c, S.mul_assoc,
      ← S.mul_assoc b, S.mul_inv, S.one_mul, S.mul_inv]

/-- A perfect subgroup of an abelian group is trivial. -/
theorem PerfectSubgroup.eq_one_of_comm {S : SpaceWithPi1} (N : PerfectSubgroup S)
    (hc : ∀ a b, S.mul a b = S.mul b a) {a : S.pi1} (h : N.mem a) : a = S.one :=
  (N.perfect a h).eq_one hc

/-- The trivial subgroup is perfect. -/
def PerfectSubgroup.trivial (S : SpaceWithPi1) : PerfectSubgroup S where
  mem a := a = S.one
  mem_one := rfl
  mem_mul := by
    rintro _ _ rfl rfl
    exact S.one_mul _
  mem_inv := by
    rintro _ rfl
    have h := S.inv_mul S.one
    have h' := S.mul_inv S.one
    rwa [S.one_mul] at h'
  normal := by
    rintro _ g rfl
    have h : S.mul g S.one = g := by
      rw [← S.inv_mul g, ← S.mul_assoc, S.mul_inv, S.one_mul]
    rw [h, S.mul_inv]
  perfect := by
    rintro _ rfl
    exact .one

/-- The integers, classically the fundamental group of the circle, as group data: a test case
for statements about the group.  Nothing here ties it to a circle or to a loop quotient. -/
def circleSpace : SpaceWithPi1 where
  pi1 := Int
  mul := (· + ·)
  one := 0
  inv := (- ·)
  mul_assoc := Int.add_assoc
  one_mul := Int.zero_add
  inv_mul := Int.add_left_neg

/-- The whole group `ℤ` is not perfect, so the plus construction can't kill it. -/
theorem circle_not_perfect (N : PerfectSubgroup circleSpace) : ¬ N.mem (1 : Int) := by
  intro h
  have h' : (1 : Int) = 0 := N.eq_one_of_comm Int.add_comm h
  exact absurd h' (by decide)

/-! ## A perfect subgroup that is not trivial -/

/-- The alternating group on five letters, as group data. -/
def a5Space : SpaceWithPi1 where
  pi1 := alternatingGroup (Fin 5)
  mul := (· * ·)
  one := 1
  inv := (·⁻¹)
  mul_assoc := mul_assoc
  one_mul := one_mul
  inv_mul := inv_mul_cancel

/-- The whole of `A₅` is perfect: it is its own commutator subgroup. -/
def PerfectSubgroup.a5 : PerfectSubgroup a5Space where
  mem _ := True
  mem_one := True.intro
  mem_mul _ _ _ _ := True.intro
  mem_inv _ _ := True.intro
  normal _ _ _ := True.intro
  perfect a _ := by
    have step : ∀ b c y : alternatingGroup (Fin 5),
        CommutatorProduct a5Space (fun _ => True) y →
        CommutatorProduct a5Space (fun _ => True) (⁅b, c⁆ * y : alternatingGroup (Fin 5)) := by
      intro b c y hy
      have h := CommutatorProduct.mul (S := a5Space) (mem := fun _ => True) b c
        True.intro True.intro hy
      have e : (⁅b, c⁆ * y : alternatingGroup (Fin 5)) = b * c * (b⁻¹ * c⁻¹) * y := by
        rw [commutatorElement_def]; group
      rw [e]
      exact h
    have key : ∀ x : alternatingGroup (Fin 5),
        x ∈ Subgroup.closure (commutatorSet (alternatingGroup (Fin 5))) →
        CommutatorProduct a5Space (fun _ => True) x := by
      intro x h
      induction h using Subgroup.closure_induction_left with
      | one => exact .one
      | mul_left x hx y _ ih =>
        obtain ⟨b, c, rfl⟩ := hx
        exact step b c y ih
      | inv_mul_cancel x hx y _ ih =>
        obtain ⟨b, c, rfl⟩ := hx
        rw [commutatorElement_inv]
        exact step c b y ih
    refine key a ?_
    rw [← commutator_eq_closure, commutator_alternatingGroup_eq_top (by simp)]
    exact Subgroup.mem_top _

/-- The perfect subgroup `A₅` has elements other than the identity. -/
theorem a5_perfect_nontrivial :
    ∃ a : a5Space.pi1, PerfectSubgroup.a5.mem a ∧ a ≠ a5Space.one := by
  have h : Nontrivial (alternatingGroup (Fin 5)) :=
    alternatingGroup.nontrivial_of_three_le_card (by simp)
  obtain ⟨a, ha⟩ := exists_ne (1 : alternatingGroup (Fin 5))
  exact ⟨a, True.intro, ha⟩

/-! ## The plus construction -/

/-- The effect of the plus construction on `π₁`: `X⁺` kills the perfect normal subgroup `N`. -/
structure PlusConstruction (S : SpaceWithPi1.{u}) where
  /-- The perfect normal subgroup to kill. -/
  subgroup : PerfectSubgroup S
  /-- π₁(X⁺) is the quotient π₁(X)/N. -/
  pi1_quotient : Type u
  /-- The map π₁(X) → π₁(X⁺). -/
  pi1_map : S.pi1 → pi1_quotient
  /-- The map is surjective. -/
  pi1_surjective : ∀ y, ∃ g, pi1_map g = y
  /-- Two elements have the same image exactly when they differ by an element of N. -/
  pi1_exact : ∀ g h, pi1_map g = pi1_map h ↔ subgroup.mem (S.mul g (S.inv h))

/-- Elements of N map to the identity of π₁(X⁺). -/
theorem PlusConstruction.kills_subgroup {S : SpaceWithPi1} (P : PlusConstruction S)
    {g : S.pi1} (hg : P.subgroup.mem g) : P.pi1_map g = P.pi1_map S.one := by
  rw [P.pi1_exact]
  exact P.subgroup.mem_mul _ _ hg (P.subgroup.mem_inv _ P.subgroup.mem_one)

/-- The computational path from the image of an element of N to the identity. -/
noncomputable def PlusConstruction.kills_subgroup_path {S : SpaceWithPi1}
    (P : PlusConstruction S) {g : S.pi1} (hg : P.subgroup.mem g) :
    Path (P.pi1_map g) (P.pi1_map S.one) :=
  Path.stepChain (P.kills_subgroup hg)

/-- A homomorphism to an abelian group sends products of commutators to the identity. -/
theorem CommutatorProduct.map_eq {S T : SpaceWithPi1} (hc : ∀ a b, T.mul a b = T.mul b a)
    (f : S.pi1 → T.pi1) (hf : ∀ a b, f (S.mul a b) = T.mul (f a) (f b))
    {mem : S.pi1 → Prop} {a : S.pi1} (h : CommutatorProduct S mem a) : f a = T.one := by
  have cancel : ∀ x, T.mul x x = x → x = T.one := by
    intro x hx
    have h : T.mul (T.inv x) (T.mul x x) = T.mul (T.inv x) x := by rw [hx]
    rwa [← T.mul_assoc, T.inv_mul, T.one_mul] at h
  have one : f S.one = T.one := cancel _ (by rw [← hf, S.one_mul])
  have inv : ∀ b, T.mul (f b) (f (S.inv b)) = T.one := fun b => by
    rw [← hf, S.mul_inv, one]
  induction h with
  | one => exact one
  | mul b c _ _ _ ih =>
    rw [hf, ih, hc _ T.one, T.one_mul, SpaceWithPi1.commutator, hf, hf, hf, hc (f b),
      T.mul_assoc, ← T.mul_assoc (f b), inv, T.one_mul, inv]

/-! ## The quotient by a perfect normal subgroup -/

/-- The group structure on `π₁` described by the data. -/
@[reducible] def SpaceWithPi1.toGroup (S : SpaceWithPi1) : Group S.pi1 :=
  letI : Mul S.pi1 := ⟨S.mul⟩
  letI : Inv S.pi1 := ⟨S.inv⟩
  letI : One S.pi1 := ⟨S.one⟩
  Group.ofLeftAxioms S.mul_assoc S.one_mul S.inv_mul

/-- The relation "`g h⁻¹` lies in `N`". -/
def PerfectSubgroup.setoid {S : SpaceWithPi1} (N : PerfectSubgroup S) : Setoid S.pi1 where
  r g h := N.mem (S.mul g (S.inv h))
  iseqv := by
    let _ : Group S.pi1 := S.toGroup
    refine ⟨fun g => ?_, fun {g h} e => ?_, fun {g h k} e₁ e₂ => ?_⟩
    · change N.mem (g * g⁻¹)
      rw [mul_inv_cancel]
      exact N.mem_one
    · have e' : N.mem (g * h⁻¹)⁻¹ := N.mem_inv _ e
      rw [mul_inv_rev, inv_inv] at e'
      exact e'
    · have e : N.mem (g * h⁻¹ * (h * k⁻¹)) := N.mem_mul _ _ e₁ e₂
      rw [mul_assoc, inv_mul_cancel_left] at e
      exact e

/-- Every perfect normal subgroup has a plus construction on `π₁`. -/
def PlusConstruction.ofPerfect (S : SpaceWithPi1) (N : PerfectSubgroup S) :
    PlusConstruction S where
  subgroup := N
  pi1_quotient := Quotient N.setoid
  pi1_map := Quotient.mk N.setoid
  pi1_surjective y := Quotient.exists_rep y
  pi1_exact _ _ := ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩

/-- The product on `π₁(X)/N`, well defined because `N` is normal. -/
def PlusConstruction.quotMul {S : SpaceWithPi1} (N : PerfectSubgroup S) :
    (ofPerfect S N).pi1_quotient → (ofPerfect S N).pi1_quotient →
      (ofPerfect S N).pi1_quotient :=
  Quotient.map₂ (sa := N.setoid) (sb := N.setoid) (sc := N.setoid) S.mul
    (fun a b hab c d hcd => by
      let _ : Group S.pi1 := S.toGroup
      have h : N.mem (a * (c * d⁻¹) * a⁻¹ * (a * b⁻¹)) :=
        N.mem_mul _ _ (N.normal _ a hcd) hab
      have e : a * (c * d⁻¹) * a⁻¹ * (a * b⁻¹) = a * c * (b * d)⁻¹ := by group
      rw [e] at h
      exact h)

/-- The quotient map takes products to products. -/
theorem PlusConstruction.quotMul_pi1_map {S : SpaceWithPi1} (N : PerfectSubgroup S)
    (g h : S.pi1) :
    quotMul N ((ofPerfect S N).pi1_map g) ((ofPerfect S N).pi1_map h) =
      (ofPerfect S N).pi1_map (S.mul g h) :=
  Quotient.map₂_mk _ _ _ _

/-- The plus construction preserves homology in degree one: a homomorphism from π₁(X) to
an abelian group factors uniquely through π₁(X⁺). -/
theorem plus_construction_preserves_homology (S : SpaceWithPi1)
    (P : PlusConstruction S) (T : SpaceWithPi1) (hc : ∀ a b, T.mul a b = T.mul b a)
    (f : S.pi1 → T.pi1) (hf : ∀ a b, f (S.mul a b) = T.mul (f a) (f b)) :
    ∃ φ : P.pi1_quotient → T.pi1, (∀ g, φ (P.pi1_map g) = f g) ∧
      ∀ ψ : P.pi1_quotient → T.pi1, (∀ g, ψ (P.pi1_map g) = f g) → ψ = φ := by
  have key : ∀ g h, P.pi1_map g = P.pi1_map h → f g = f h := by
    intro g h e
    have h₁ : f (S.mul g (S.inv h)) = T.one :=
      (P.subgroup.perfect _ ((P.pi1_exact g h).mp e)).map_eq hc f hf
    have h₂ : S.mul (S.mul g (S.inv h)) h = g := by
      rw [S.mul_assoc, S.inv_mul, ← S.inv_mul g, ← S.mul_assoc, S.mul_inv, S.one_mul]
    rw [← h₂, hf, h₁, T.one_mul]
  refine ⟨fun y => f (P.pi1_surjective y).choose, fun g => ?_, fun ψ hψ => ?_⟩
  · exact key _ _ (P.pi1_surjective (P.pi1_map g)).choose_spec
  · funext y
    have h := (P.pi1_surjective y).choose_spec
    rw [← hψ, h]

/-- A factorisation of a homomorphism through `π₁(X)/N` is again a homomorphism. -/
theorem PlusConstruction.factor_quotMul {S T : SpaceWithPi1} (N : PerfectSubgroup S)
    (f : S.pi1 → T.pi1) (hf : ∀ a b, f (S.mul a b) = T.mul (f a) (f b))
    (φ : (ofPerfect S N).pi1_quotient → T.pi1)
    (hφ : ∀ g, φ ((ofPerfect S N).pi1_map g) = f g)
    (y z : (ofPerfect S N).pi1_quotient) :
    φ (quotMul N y z) = T.mul (φ y) (φ z) := by
  obtain ⟨g, rfl⟩ := (ofPerfect S N).pi1_surjective y
  obtain ⟨h, rfl⟩ := (ofPerfect S N).pi1_surjective z
  rw [quotMul_pi1_map, hφ, hφ, hφ, hf]

end AlgebraicKTheoryHomotopy
end Homotopy
end Path
end ComputationalPaths
