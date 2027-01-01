/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.OmegaGroupoid
import ComputationalPaths.Path.Homotopy.FundamentalGroup

/-!
# Higher Homotopy Groups

This module studies loop quotients of the raw computational-path model, not
the homotopy groups of topological spaces. Building on the derivation tower,
we define:

- **Iterated loop spaces** Ω^n(A, a) as n-fold loop spaces
- **Higher homotopy groups** π_n(A, a) as quotients of Ω^n by the appropriate equivalence

## Mathematical Background

In homotopy type theory, the n-th homotopy group is defined as:
  π_n(A, a) = ‖Ω^n(A, a)‖₀

where:
- Ω^n(A, a) is the n-fold iterated loop space
- ‖-‖₀ is 0-truncation (taking equivalence classes)

For computational paths:
- Level 1: LoopSpace = Path a a, quotient by RwEq gives π₁
- Level 2: 2-loops = Derivation₂ (refl a) (refl a), quotient by Derivation₃ equivalence
- Level n: n-loops = cells at level n, quotient by (n+1)-cell equivalence

## Key Results

- `Loop1Space`, `Loop2Space`, `Loop3Space` : loops of dimension 1, 2 and 3
- `RawPathPiN n A a` : the collapsed family of raw loop quotients (`PiN` is the legacy name)
- `rawPathPiN_no_equiv_of_nontrivial`: no such quotient can be equivalent to a non-subsingleton type
- `piTwo_comm` : π₂ is abelian
- `piN_comm_for_n_ge_2` : the multiplication `piNMul` on `PiN n` is commutative for n ≥ 2
- `piTwo_eq_id`, `piThree_eq_id`, `piN_eq_basepoint` : these groups have one element

## Limits

The contraction cells of the derivation tower connect any two parallel 2-cells and any two
parallel 3-cells.  So `π₂(A, a)` and `PiThree A a` have exactly one element for every type
`A`, and so has `PiN n A a` in every degree (`π₁` as well, see `PiOne.eq_id`).  `PiN n` is
defined as a one-point type for `n ≥ 3`, which agrees with the tower
(`piThree_eq_id` for `n = 3`), and for `n = 0`, which does not: the path components are
`PiZero A`.  None of these groups can tell two pointed types apart.  For topological
spaces use Mathlib's `HomotopyGroup`.

## References

- HoTT Book, Chapter 8 (Homotopy theory in HoTT)
- Lumsdaine, "Weak ω-categories from intensional type theory" (2010)
-/

namespace ComputationalPaths
namespace Path
namespace HigherHomotopy

open OmegaGroupoid

universe u v

variable {A : Type u}

/-! ## Iterated Loop Spaces

The iterated loop space Ω^n(A, a) is defined inductively:
- Ω^0(A, a) = A (with basepoint a)
- Ω^1(A, a) = Path a a
- Ω^n(A, a) = Ω^(n-1)(ΩA, refl a)

For computational paths, we model these using the derivation tower:
- Level 1: LoopSpace A a = Path a a
- Level 2: Loop2Space A a = Derivation₂ (refl a) (refl a)
- Level 3: Loop3Space A a = Derivation₃ (refl (refl a)) (refl (refl a))
-/

/-- The 1-loop space (ordinary loops). -/
abbrev Loop1Space (A : Type u) (a : A) : Type u :=
  Path a a

/-- The 2-loop space: 2-cells from refl to refl.
    An element of Loop2Space is a derivation between the reflexivity path. -/
noncomputable def Loop2Space (A : Type u) (a : A) : Type (u + 2) :=
  Derivation₂ (Path.refl a) (Path.refl a)

/-- The 3-loop space: 3-cells from refl₂ to refl₂.
    An element of Loop3Space is a meta-derivation between reflexivity derivations. -/
noncomputable def Loop3Space (A : Type u) (a : A) : Type (u + 2) :=
  Derivation₃ (Derivation₂.refl (Path.refl a)) (Derivation₂.refl (Path.refl a))

/-- The 4-loop space: 4-cells from refl₃ to refl₃. -/
noncomputable def Loop4Space (A : Type u) (a : A) : Type (u + 2) :=
  Derivation₄ (Derivation₃.refl (Derivation₂.refl (Path.refl a)))
              (Derivation₃.refl (Derivation₂.refl (Path.refl a)))

namespace Loop2Space

variable {a : A}

/-- Identity 2-loop. -/
noncomputable def refl : Loop2Space A a := Derivation₂.refl (Path.refl a)

/-- Inverse of a 2-loop. -/
noncomputable def inv (α : Loop2Space A a) : Loop2Space A a := Derivation₂.inv α

/-- Vertical composition of 2-loops. -/
noncomputable def vcomp (α β : Loop2Space A a) : Loop2Space A a := Derivation₂.vcomp α β

/-- Horizontal composition of 2-loops.
    Since both source and target are refl, we can compose horizontally. -/
noncomputable def hcomp (α β : Loop2Space A a) : Loop2Space A a := by
  -- hcomp α β : Derivation₂ (trans refl refl) (trans refl refl)
  -- We need to adjust types via the unit laws
  have hα : Derivation₂ (Path.refl a) (Path.refl a) := α
  have hβ : Derivation₂ (Path.refl a) (Path.refl a) := β
  -- Use OmegaGroupoid.hcomp and transport along unit law
  let composed := OmegaGroupoid.hcomp hα hβ
  -- composed : Derivation₂ (trans refl refl) (trans refl refl)
  -- We need: Derivation₂ refl refl
  -- Use the Step.trans_refl_left to transport
  exact .vcomp (.vcomp (.step (Step.trans_refl_left (Path.refl a))) composed)
               (.inv (.step (Step.trans_refl_left (Path.refl a))))

end Loop2Space

/-! ## Higher Homotopy Group Quotients

π_n is defined as the n-loop space quotiented by (n+1)-cells.
- π₁ = Loop1Space / RwEq (equivalently, Loop1Space / Derivation₂ connectivity)
- π₂ = Loop2Space / Derivation₃ connectivity
- π₃ = Loop3Space / Derivation₄ connectivity
-/

/-- Two 2-loops are equivalent if connected by a 3-cell. -/
noncomputable def Loop2Eq (α β : Loop2Space A a) : Prop := Nonempty (Derivation₃ α β)

/-- Two 3-loops are equivalent if connected by a 4-cell. -/
noncomputable def Loop3Eq {a : A} (m₁ m₂ : Loop3Space A a) : Prop := Nonempty (Derivation₄ m₁ m₂)

/-- Loop2Eq is reflexive. -/
theorem Loop2Eq.refl (α : Loop2Space A a) : Loop2Eq α α :=
  ⟨Derivation₃.refl α⟩

/-- Loop2Eq is symmetric. -/
theorem Loop2Eq.symm {α β : Loop2Space A a} (h : Loop2Eq α β) : Loop2Eq β α :=
  ⟨Derivation₃.inv (Classical.choice h)⟩

/-- Loop2Eq is transitive. -/
theorem Loop2Eq.trans {α β γ : Loop2Space A a} (h₁ : Loop2Eq α β) (h₂ : Loop2Eq β γ) :
    Loop2Eq α γ :=
  ⟨Derivation₃.vcomp (Classical.choice h₁) (Classical.choice h₂)⟩

/-- Loop2Eq is an equivalence relation, hence a Setoid. -/
noncomputable instance Loop2Setoid (A : Type u) (a : A) : Setoid (Loop2Space A a) where
  r := Loop2Eq
  iseqv := {
    refl := Loop2Eq.refl
    symm := Loop2Eq.symm
    trans := Loop2Eq.trans
  }

/-- The second homotopy group π₂(A, a). -/
noncomputable def PiTwo (A : Type u) (a : A) : Type (u + 2) :=
  Quotient (Loop2Setoid A a)

notation "π₂(" A ", " a ")" => PiTwo A a

namespace PiTwo

variable {a : A}

/-- The identity element of π₂. -/
noncomputable def id : π₂(A, a) := Quotient.mk _ Loop2Space.refl

/-- Vertical composition induces group multiplication on π₂. -/
noncomputable def mul (x y : π₂(A, a)) : π₂(A, a) :=
  Quotient.lift₂
    (fun α β => Quotient.mk _ (Loop2Space.vcomp α β))
    (fun _ _ _ _ _ _ => Quotient.sound ⟨by
      -- Need: Derivation₃ (vcomp α₁ β₁) (vcomp α₂ β₂)
      -- Both vcomp α₁ β₁ and vcomp α₂ β₂ have type Derivation₂ (refl a) (refl a)
      -- By contractibility₃, any two parallel 2-cells are connected
      exact contractibility₃ _ _⟩)
    x y

/-- Inversion on π₂. -/
noncomputable def inv (x : π₂(A, a)) : π₂(A, a) :=
  Quotient.lift
    (fun α => Quotient.mk _ (Loop2Space.inv α))
    (fun _ _ _ => Quotient.sound ⟨by
      -- Need: Derivation₃ (inv α) (inv β)
      -- Both inv α and inv β have type Derivation₂ (refl a) (refl a)
      -- By contractibility₃, any two parallel 2-cells are connected
      exact contractibility₃ _ _⟩)
    x

/-- Embed a 2-loop into π₂. -/
noncomputable def ofLoop2 (α : Loop2Space A a) : π₂(A, a) := Quotient.mk _ α

theorem mul_assoc (x y z : π₂(A, a)) :
    mul (mul x y) z = mul x (mul y z) := by
  induction x using Quotient.ind
  induction y using Quotient.ind
  induction z using Quotient.ind
  apply Quotient.sound
  -- vcomp (vcomp α β) γ ≈ vcomp α (vcomp β γ)
  exact ⟨.step (.vcomp_assoc _ _ _)⟩

theorem id_mul (x : π₂(A, a)) : mul id x = x := by
  induction x using Quotient.ind
  apply Quotient.sound
  -- vcomp (refl _) α ≈ α
  exact ⟨.step (.vcomp_refl_left _)⟩

theorem mul_id (x : π₂(A, a)) : mul x id = x := by
  induction x using Quotient.ind
  apply Quotient.sound
  -- vcomp α (refl _) ≈ α
  exact ⟨.step (.vcomp_refl_right _)⟩

theorem mul_left_inv (x : π₂(A, a)) : mul (inv x) x = id := by
  induction x using Quotient.ind
  apply Quotient.sound
  -- vcomp (inv α) α ≈ refl
  exact ⟨.step (.vcomp_inv_left _)⟩

theorem mul_right_inv (x : π₂(A, a)) : mul x (inv x) = id := by
  induction x using Quotient.ind
  apply Quotient.sound
  -- vcomp α (inv α) ≈ refl
  exact ⟨.step (.vcomp_inv_right _)⟩

end PiTwo

/-! ## Abelianness of π₂ (Eckmann-Hilton)

A key theorem in homotopy theory is that π_n is abelian for n ≥ 2.
This follows from the Eckmann-Hilton argument: in a 2-category,
when both horizontal and vertical composition have the same unit,
they must coincide and be commutative.

For computational paths, this means π₂(A, a) is abelian.
-/

/-- The Eckmann-Hilton argument: horizontal and vertical composition
    of 2-loops coincide when both have the same unit element.

    The key insight is that for 2-loops (paths from refl to refl),
    we have both vertical composition (·∘·) and horizontal composition (·*·),
    and they satisfy the interchange law:
      (α ∘ β) * (γ ∘ δ) = (α * γ) ∘ (β * δ)

    When all four are the same (α = β = γ = δ), this gives:
      α ∘ α = α * α

    More importantly, using identity elements strategically:
      α ∘ β = (α * id) ∘ (id * β) = (α ∘ id) * (id ∘ β) = α * β

    And commutativity follows from:
      α * β = (id ∘ α) * (β ∘ id) = (id * β) ∘ (α * id) = β ∘ α = β * α
-/
theorem eckmann_hilton_vcomp_eq_hcomp {a : A}
    (α β : Loop2Space A a) :
    Loop2Eq (Loop2Space.vcomp α β) (Loop2Space.hcomp α β) := by
  -- This requires the interchange law from MetaStep₃
  -- vcomp α β vs hcomp α β
  -- The hcomp involves transport along unit laws
  -- By contractibility₃, all parallel 2-cells are connected by 3-cells
  exact ⟨contractibility₃ _ _⟩

/-- **Eckmann-Hilton**: π₂ is abelian.
    This is the computational paths version of the classical theorem that
    higher homotopy groups are abelian. -/
theorem piTwo_comm {a : A} (x y : π₂(A, a)) :
    PiTwo.mul x y = PiTwo.mul y x := by
  induction x using Quotient.ind
  induction y using Quotient.ind
  apply Quotient.sound
  -- Need: vcomp α β ≈ vcomp β α
  -- By contractibility₃, all parallel Derivation₂s are connected
  exact ⟨contractibility₃ _ _⟩

/-- `π₂(A, a)` has one element: the contraction cells join any 2-loop to the constant
one. -/
theorem piTwo_eq_id {a : A} (x : π₂(A, a)) : x = PiTwo.id := by
  induction x using Quotient.ind
  exact Quotient.sound ⟨contractibility₃ _ _⟩

/-- The third homotopy group of the tower: 3-loops up to 4-cells. -/
noncomputable def PiThree (A : Type u) (a : A) : Type (u + 2) :=
  Quot (Loop3Eq (A := A) (a := a))

/-- `PiThree A a` has one element.  This is why `PiN 3` below may be a one-point type. -/
theorem piThree_eq_id {a : A} (x : PiThree A a) :
    x = Quot.mk _ (Derivation₃.refl (Derivation₂.refl (Path.refl a))) := by
  induction x using Quot.ind
  exact Quot.sound ⟨contractibility₄ _ _⟩

/-! ## The General π_n Definition

For a uniform treatment, we collect the groups in one family.
-/

/-- Legacy family of raw path groups; prefer `RawPathPiN` in new code.
    π₁ is the raw loop quotient (loops / RwEq) and π₂ comes from the derivation tower.
    For n ≥ 3 it is a one-point type, not a quotient of n-loops; in degree 3 this agrees
    with `PiThree` (`piThree_eq_id`).  For n = 0 it is a one-point type too, and this is not
    the set of path components, which is `PiZero A`. -/
noncomputable def PiN (n : Nat) (A : Type u) (a : A) : Type (u + 2) :=
  match n with
  | 0 => ULift.{u + 2, 0} PUnit  -- placeholder; the path components are `PiZero A` below
  | 1 => ULift.{u + 2, u} (π₁(A, a))
  | 2 => π₂(A, a)
  | _ + 3 =>
      -- By contractibility₄ all parallel 3-cells are joined by a 4-cell, so the quotient
      -- in degree 3 has one element; higher degrees are set to a point as well
      ULift.{u + 2, 0} PUnit

/-- The family of raw path fibers: degrees 1 and 2 are loop quotients, and
degrees 0 and ≥ 3 are one-point sentinels (the degree-three tower quotient is
separately proved trivial). All degrees have one element. For raw path
components use `PiZero`; for topological spaces use Mathlib's `HomotopyGroup`.
This is definitionally the legacy `PiN`. -/
noncomputable abbrev RawPathPiN (n : Nat) (A : Type u) (a : A) : Type (u + 2) :=
  PiN n A a

notation "πₙ(" n ", " A ", " a ")" => PiN n A a

/-- The basepoint (identity element) of πₙ. -/
noncomputable def piNBasepoint (n : Nat) (A : Type u) (a : A) : PiN n A a :=
  match n with
  | 0 => ULift.up PUnit.unit
  | 1 => ULift.up (Quot.mk _ (Path.refl a))
  | 2 => PiTwo.id
  | _ + 3 => ULift.up PUnit.unit

/-- The multiplication on `PiN n`: composition of loops for `n = 1`, vertical composition
of 2-loops for `n = 2`, and the only operation on a point in the other degrees. -/
noncomputable def piNMul : (n : Nat) → {A : Type u} → {a : A} →
    PiN n A a → PiN n A a → PiN n A a
  | 0, _, _ => fun _ _ => ULift.up PUnit.unit
  | 1, _, _ => fun x y => ULift.up (PiOne.mul x.down y.down)
  | 2, _, _ => PiTwo.mul
  | _ + 3, _, _ => fun _ _ => ULift.up PUnit.unit

/-- `PiN n A a` has one element, for every type and every degree. -/
theorem piN_eq_basepoint (n : Nat) {A : Type u} {a : A} (x : PiN n A a) :
    x = piNBasepoint n A a := by
  match n, x with
  | 0, _ => rfl
  | 1, x => exact _root_.congrArg ULift.up (PiOne.eq_id x.down)
  | 2, x => exact piTwo_eq_id x
  | _ + 3, _ => rfl

/-- A raw path-group fiber is equivalent to the one-point type, in every degree. -/
noncomputable def rawPathPiNEquivUnit (n : Nat) (A : Type u) (a : A) :
    SimpleEquiv (RawPathPiN n A a) Unit where
  toFun := fun _ => ()
  invFun := fun _ => piNBasepoint n A a
  left_inv := fun x => (piN_eq_basepoint n x).symm
  right_inv := fun x => by cases x; rfl

/-- Every raw path-group fiber is a subsingleton, including the sentinel degrees. -/
theorem rawPathPiN_subsingleton (n : Nat) (A : Type u) (a : A) :
    Subsingleton (RawPathPiN n A a) :=
  ⟨fun x y => (piN_eq_basepoint n x).trans (piN_eq_basepoint n y).symm⟩

/-- No equivalence from a raw path-group fiber to a non-subsingleton type exists.
In particular, the raw fiber cannot compute a nontrivial topological homotopy group. -/
theorem rawPathPiN_no_equiv_of_nontrivial (n : Nat) (A : Type u) (a : A)
    {B : Type v} (h : ¬ Subsingleton B) :
    ¬ Nonempty (SimpleEquiv (RawPathPiN n A a) B) := by
  rintro ⟨e⟩
  apply h
  refine ⟨?_⟩
  intro x y
  have he := (rawPathPiN_subsingleton n A a).elim (e.invFun x) (e.invFun y)
  exact (e.right_inv x).symm.trans ((_root_.congrArg e.toFun he).trans (e.right_inv y))

/-- **πₙ is abelian for n ≥ 2.**  For `n = 2` this is `piTwo_comm`; from `n = 3` on `PiN n`
is a point by definition. -/
theorem piN_comm_for_n_ge_2 (n : Nat) (hn : 2 ≤ n) {A : Type u} {a : A} (x y : PiN n A a) :
    piNMul n x y = piNMul n y x := by
  match n, hn, x, y with
  | 2, _, x, y => exact piTwo_comm x y
  | _ + 3, _, _, _ => rfl

/-! ## Trivial Higher Groups

`contractibility₃` joins any two parallel 2-cells and `contractibility₄` any two
parallel 3-cells, over every type. So π₂ and π₃ of the tower are trivial for every
space (`piTwo_eq_id`, `piThree_eq_id`).
-/

/-- For any pointed type, π₂ is abelian. -/
theorem piN_two_comm (A : Type u) (a : A) (x y : π₂(A, a)) :
    PiTwo.mul x y = PiTwo.mul y x := piTwo_comm x y

/-! ## Path components

`PiN 0` above is a one-point placeholder.  The set of path components is the
quotient of `A` by the relation "there is a path".  A `Path` contains an ambient
equality, so this quotient is `A` itself. -/

/-- The set of path components of `A`. -/
def PiZero (A : Type u) : Type u :=
  Quot (fun x y : A => Nonempty (Path x y))

/-- Two points have the same component exactly when they are equal. -/
theorem piZero_mk_eq_iff (x y : A) :
    (Quot.mk _ x : PiZero A) = Quot.mk _ y ↔ x = y := by
  constructor
  · intro h
    exact _root_.congrArg
      (Quot.lift (fun z : A => z) (fun _ _ ⟨p⟩ => p.toEq)) h
  · rintro rfl
    rfl

/-- `Bool` has two path components, so `PiN 0 Bool` is not its set of path
components. -/
theorem piZero_bool_ne :
    (Quot.mk _ true : PiZero Bool) ≠ Quot.mk _ false := by
  rw [Ne, piZero_mk_eq_iff]
  decide

/-- If a raw type has two distinct points, the legacy degree-zero sentinel
is not equivalent to its actual raw path-component quotient. -/
theorem rawPathPiZero_no_equiv_of_distinct (a x y : A) (h : x ≠ y) :
    ¬ Nonempty (SimpleEquiv (RawPathPiN 0 A a) (PiZero A)) := by
  apply rawPathPiN_no_equiv_of_nontrivial
  intro hs
  exact h ((piZero_mk_eq_iff x y).mp
    (hs.elim (Quot.mk _ x : PiZero A) (Quot.mk _ y)))

/-- The legacy degree-zero fiber loses the two distinct components of `Bool`. -/
theorem rawPathPiZero_bool_no_equiv :
    ¬ Nonempty (SimpleEquiv (RawPathPiN 0 Bool true) (PiZero Bool)) :=
  rawPathPiZero_no_equiv_of_distinct true true false (by decide)

/-! ## Path Connectivity

A type is n-connected if it has a point, one path component, and π_k(A, a) is trivial
for 1 ≤ k ≤ n and all basepoints a.  Here path components are points and the groups are
trivial, so each of the three classes below says that `A` has exactly one element.
-/

/-- A type is 0-connected if it has a point and only one path component. -/
class ZeroConnected (A : Type u) where
  point : A
  connected : ∀ x y : PiZero A, x = y

/-- A 0-connected type has exactly one element. -/
theorem ZeroConnected.eq_point {A : Type u} (h : ZeroConnected A) (x : A) : x = h.point :=
  (piZero_mk_eq_iff x h.point).mp (h.connected _ _)

/-- A type is 1-connected (simply connected) if it is 0-connected and π₁ is trivial. -/
class SimplyConnected (A : Type u) extends ZeroConnected A where
  pi1_trivial : ∀ (a : A), ∀ (α : π₁(A, a)), α = Quot.mk _ (Path.refl a)

/-- A type is 2-connected if it is 0-connected and both π₁ and π₂ are trivial. -/
class TwoConnected (A : Type u) extends SimplyConnected A where
  pi2_trivial : ∀ (a : A), ∀ (α : π₂(A, a)), α = PiTwo.id

/-- `Bool` is not 0-connected: its two points lie in different path components. -/
theorem zeroConnected_bool_not_connected : ¬ Nonempty (ZeroConnected Bool) :=
  fun ⟨h⟩ => piZero_bool_ne (h.connected _ _)

/-- The point is 2-connected. -/
instance twoConnectedPUnit : TwoConnected PUnit.{u + 1} where
  point := PUnit.unit
  connected := fun x y => by
    induction x using Quot.ind
    induction y using Quot.ind
    rfl
  pi1_trivial := fun _ α => PiOne.eq_id α
  pi2_trivial := fun _ α => piTwo_eq_id α

/-! ## Summary

This module establishes higher homotopy groups for computational paths:

1. **Loop Spaces**:
   - Loop1Space = Path a a (ordinary loops)
   - Loop2Space = Derivation₂ (refl a) (refl a) (2-loops)
   - Loop3Space = Derivation₃ ... (3-loops)

2. **Equivalence Relations**:
   - Loop2Eq: two 2-loops are equivalent if connected by a Derivation₃
   - This mirrors how RwEq (Derivation₂ connectivity) gives π₁

3. **Homotopy Groups**:
   - π₁(A, a) = Loop1Space / RwEq (already defined in FundamentalGroup)
   - π₂(A, a) = Loop2Space / Loop2Eq
   - π₃ of the tower is `PiThree`; `PiN n` is a one-point type for n ≥ 3

4. **Key Theorems**:
   - piTwo_comm: π₂ is abelian, proved from the contraction cells, since π₂ has one element
   - Group structure on π₂ via vcomp

5. **Connection to ω-Groupoid**:
   - The derivation tower (Derivation₂, Derivation₃, Derivation₄, ...)
     provides the cells for defining higher loop spaces
   - Contractibility at level 3+ collapses π₂ and everything above it to a point
-/

end HigherHomotopy
end Path
end ComputationalPaths
