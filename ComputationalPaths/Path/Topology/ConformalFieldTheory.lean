/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Fintype.BigOperators
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conformal Field Theory

This module formalizes parts of conformal field theory (CFT) using the computational paths
framework: the Virasoro algebra and its highest weight vectors, vertex algebras, actions of a
groupoid of mapping classes, and fusion rules with Verlinde's formula.

## Mathematical Background

Conformal field theory studies quantum fields invariant under conformal transformations:
- **Virasoro algebra**: central extension of the Witt algebra `L_n`
- **Vertex algebra**: states with a product in each integer degree
- **Modular functor**: conformal blocks of surfaces with an action of the mapping classes
- **Fusion rules**: `N_ij^k`, controlling the products of primary fields

Conformal blocks aren't constructed here as sections of a bundle; only their dimensions
occur, as `FusionRules.blockDim`.  A `ModularFunctor` is only an action of a groupoid on sets,
without vector spaces, disjoint unions or gluing.

`ComputationalPaths/RepresentationTheory/OPEPaths.lean` has the products of a vertex algebra with the
identity of Borcherds.  `VertexAlgebra` here asks for two cases of that identity, the
commutator and associativity formulas.  What is proved here beyond that file is
`modes_commute`, `vacuum_unique` and `translation_mode`.

## Main results

- `virasoro_cocycle`: the central term `m³ - m` satisfies the Jacobi identity
- `fifth_power_not_cocycle`: the term `m⁵` does not
- `wittAlgebra`: the vector fields on the circle, with central charge 0
- `VirasoroModule.level_one`, `VirasoroModule.level_two`: norms in a highest weight module
- `kac_ising`: the level 2 determinant vanishes at the weights of the Ising model
- `isingFusion`, `isingVerlinde`: its fusion rules, and Verlinde's formula for them
- `VerlindeFormula.coeff_unique`: Verlinde's formula determines the fusion rules
- `RingVertexAlgebra`: a commutative ring is a vertex algebra
- `VertexAlgebra.translation_mode`: the modes of the derivative `a_(-2) 1` of a state `a`

## References

- Di Francesco-Mathieu-Sénéchal, "Conformal Field Theory"
- Frenkel-Ben Zvi, "Vertex Algebras and Algebraic Curves"
- Bakalov-Kirillov, "Lectures on Tensor Categories and Modular Functors"
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace ConformalFieldTheory

universe u v

/-! ## The central term -/

/-- The Jacobi identity for a central term `f(m)` in the bracket of `L_m` and `L_{-m}`,
with `m + n + k = 0`. -/
def IsVirasoroCocycle (f : Int → Int) : Prop :=
  ∀ m n k : Int, m + n + k = 0 →
    (m - n) * f (m + n) + (n - k) * f (n + k) + (k - m) * f (k + m) = 0

/-- The central term `m³ - m` satisfies it. -/
theorem virasoro_cocycle : IsVirasoroCocycle (fun m => m ^ 3 - m) := by
  intro m n k h
  have hk : k = -m - n := by omega
  subst hk
  ring

/-- The central term `m⁵` doesn't. -/
theorem fifth_power_not_cocycle : ¬ IsVirasoroCocycle (fun m => m ^ 5) := by
  intro h
  exact absurd (h 1 2 (-3) (by decide)) (by decide)

/-! ## Virasoro Algebra -/

/-- A Lie ring with elements `L_n` and a central element that satisfy the relations of the
Virasoro algebra.  The central element is `c/12`, so that all coefficients are integers.
The elements need not generate the Lie ring. -/
structure VirasoroAlgebra where
  /-- The elements. -/
  carrier : Type u
  /-- The addition and the Lie bracket. -/
  lieRing : LieRing carrier
  /-- The generators `L_n`. -/
  gen : Int → carrier
  /-- The central element. -/
  central : carrier
  /-- The Virasoro relation. -/
  virasoro_rel : ∀ m n : Int,
    Path ⁅gen m, gen n⁆
      ((m - n) • gen (m + n) + (if m + n = 0 then m ^ 3 - m else 0) • central)
  /-- The central element commutes with everything. -/
  central_rel : ∀ x : carrier, Path ⁅x, central⁆ 0

instance (V : VirasoroAlgebra.{u}) : LieRing V.carrier := V.lieRing

/-- The bracket. -/
def VirasoroAlgebra.bracket (V : VirasoroAlgebra.{u}) (x y : V.carrier) : V.carrier :=
  ⁅x, y⁆

/-- The generators `L_{-1}, L_0, L_1` have no central term. -/
theorem VirasoroAlgebra.sl_two (V : VirasoroAlgebra.{u}) :
    V.bracket (V.gen 1) (V.gen (-1)) = (2 : Int) • V.gen 0 := by
  show ⁅V.gen 1, V.gen (-1)⁆ = _
  rw [(V.virasoro_rel 1 (-1)).toEq]
  norm_num

/-- The bracket of `L_2` and `L_{-2}` contains the central element. -/
theorem VirasoroAlgebra.central_term (V : VirasoroAlgebra.{u}) :
    V.bracket (V.gen 2) (V.gen (-2)) = (4 : Int) • V.gen 0 + (6 : Int) • V.central := by
  show ⁅V.gen 2, V.gen (-2)⁆ = _
  rw [(V.virasoro_rel 2 (-2)).toEq]
  norm_num

/-- The vector field `L_n` on the circle, acting on Fourier coefficients. -/
def wittOperator (n : Int) : AddMonoid.End (Int → Int) where
  toFun := fun f k => (n - k) * f (k - n)
  map_zero' := by
    funext k
    show (n - k) * 0 = 0
    ring
  map_add' := fun f g => by
    funext k
    show (n - k) * (f (k - n) + g (k - n)) = (n - k) * f (k - n) + (n - k) * g (k - n)
    ring

/-- The Virasoro relation for the vector fields, with central element 0. -/
theorem witt_relation (m n : Int) :
    wittOperator m * wittOperator n - wittOperator n * wittOperator m =
      (m - n) • wittOperator (m + n) +
        (if m + n = 0 then m ^ 3 - m else 0) • (0 : AddMonoid.End (Int → Int)) := by
  have h0 : ∀ z : Int, z • (0 : AddMonoid.End (Int → Int)) = 0 := fun z => zsmul_zero z
  rw [h0, add_zero]
  ext f k
  show (m - k) * ((n - (k - m)) * f (k - m - n)) - (n - k) * ((m - (k - n)) * f (k - n - m)) =
    (m - n) • ((m + n - k) * f (k - (m + n)))
  rw [show k - m - n = k - (m + n) by ring, show k - n - m = k - (m + n) by ring,
    smul_eq_mul]
  ring

/-- The Witt algebra: vector fields on the circle, with central charge 0. -/
noncomputable def wittAlgebra : VirasoroAlgebra.{0} where
  carrier := AddMonoid.End (Int → Int)
  lieRing := LieRing.ofAssociativeRing
  gen := wittOperator
  central := 0
  virasoro_rel := fun m n => Path.stepChain (witt_relation m n)
  central_rel := fun x => Path.stepChain (by
    show x * 0 - 0 * x = 0
    rw [mul_zero, zero_mul, sub_zero])

/-- The generators of the Witt algebra don't commute. -/
theorem witt_not_commutative :
    wittAlgebra.bracket (wittAlgebra.gen 1) (wittAlgebra.gen 0) ≠ 0 := by
  intro h
  have h1 : wittOperator 1 * wittOperator 0 - wittOperator 0 * wittOperator 1 = 0 := h
  have h2 := congrFun (DFunLike.congr_fun h1 (fun _ => (1 : Int))) (0 : Int)
  exact absurd h2 (by decide)

/-- A module of the Virasoro algebra over the rational numbers with a highest weight vector,
which is not zero.  The vector is not required to generate the module.  The number `c` is
the central charge. -/
structure VirasoroModule where
  /-- The vectors. -/
  carrier : Type u
  /-- Addition. -/
  addGroup : AddCommGroup carrier
  /-- Scalars. -/
  module : Module ℚ carrier
  /-- The action of `L_n`. -/
  act : Int → carrier →ₗ[ℚ] carrier
  /-- The central charge. -/
  charge : ℚ
  /-- The Virasoro relation. -/
  relation : ∀ (m n : Int) (x : carrier),
    Path (act m (act n x) - act n (act m x))
      (((m - n : Int) : ℚ) • act (m + n) x +
        (if m + n = 0 then ((m ^ 3 - m : Int) : ℚ) * charge / 12 else 0) • x)
  /-- The highest weight vector. -/
  hwVector : carrier
  /-- It is not zero. -/
  hw_ne_zero : hwVector ≠ 0
  /-- The conformal weight. -/
  confWeight : ℚ
  /-- It is the eigenvalue of `L_0`. -/
  l0_eigen : Path (act 0 hwVector) (confWeight • hwVector)
  /-- The operators `L_n` with `n > 0` kill the highest weight vector. -/
  annihilation : ∀ n : Int, 0 < n → Path (act n hwVector) 0

instance (V : VirasoroModule.{u}) : AddCommGroup V.carrier := V.addGroup

instance (V : VirasoroModule.{u}) : Module ℚ V.carrier := V.module

/-- The rational numbers with all operators 0, central charge 0 and weight 0. -/
noncomputable def trivialVirasoroModule : VirasoroModule.{0} where
  carrier := ℚ
  addGroup := inferInstance
  module := inferInstance
  act := fun _ => 0
  charge := 0
  relation := fun m n x => Path.stepChain (by simp)
  hwVector := (1 : ℚ)
  hw_ne_zero := one_ne_zero
  confWeight := 0
  l0_eigen := Path.stepChain (by simp)
  annihilation := fun _ _ => Path.stepChain rfl

/-- At level 1: `L_1 L_{-1} v = 2 h v`. -/
theorem VirasoroModule.level_one (V : VirasoroModule.{u}) :
    V.act 1 (V.act (-1) V.hwVector) = (2 * V.confWeight) • V.hwVector := by
  have h := (V.relation 1 (-1) V.hwVector).toEq
  rw [(V.annihilation 1 (by decide)).toEq, map_zero, sub_zero] at h
  rw [h]
  norm_num
  rw [V.l0_eigen.toEq, smul_smul]

/-- At level 2: `L_2 L_{-2} v = (4 h + c / 2) v`. -/
theorem VirasoroModule.level_two (V : VirasoroModule.{u}) :
    V.act 2 (V.act (-2) V.hwVector) =
      (4 * V.confWeight + V.charge / 2) • V.hwVector := by
  have h := (V.relation 2 (-2) V.hwVector).toEq
  rw [(V.annihilation 2 (by decide)).toEq, map_zero, sub_zero] at h
  rw [h]
  norm_num
  rw [V.l0_eigen.toEq, smul_smul, ← add_smul]
  congr 1
  ring

/-- The determinant of the inner products of `L_{-1}² v` and `L_{-2} v`. -/
def kacLevelTwo (h c : ℚ) : ℚ :=
  4 * h * (2 * h + 1) * (4 * h + c / 2) - (6 * h) ^ 2

/-- At central charge 1/2 it vanishes at the weights 0, 1/2 and 1/16 of the Ising
model. -/
theorem kac_ising (h : ℚ) :
    kacLevelTwo h (1 / 2) = 0 ↔ h = 0 ∨ h = 1 / 2 ∨ h = 1 / 16 := by
  have hf : kacLevelTwo h (1 / 2) = 32 * (h * ((h - 1 / 2) * (h - 1 / 16))) := by
    unfold kacLevelTwo
    ring
  rw [hf, mul_eq_zero, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  norm_num

/-! ## Vertex Algebras -/

/-- The sign `(-1)ᵏ` of an integer `k`. -/
def modeSign (k : Int) : Int :=
  if k % 2 = 0 then 1 else -1

/-- A vertex algebra over the integers: states with biadditive products `a_(n) b` for all
integers `n`.  The commutator and associativity formulas are the cases `k = 0` and `m = 0`
of the Borcherds identity, which follows from them by Pascal's rule. -/
structure VertexAlgebra where
  /-- The states. -/
  states : Type u
  /-- Addition. -/
  addGroup : AddCommGroup states
  /-- The vacuum. -/
  vacuum : states
  /-- The products. -/
  mode : states → Int → states → states
  /-- They are additive in the first state. -/
  mode_add_left : ∀ a a' n b, Path (mode (a + a') n b) (mode a n b + mode a' n b)
  /-- They are additive in the second state. -/
  mode_add_right : ∀ a n b b', Path (mode a n (b + b')) (mode a n b + mode a n b')
  /-- The vacuum acts as the identity, in degree -1. -/
  vacuum_axiom : ∀ n b, Path (mode vacuum n b) (if n = -1 then b else 0)
  /-- A state is obtained from the vacuum. -/
  creation : ∀ a, Path (mode a (-1) vacuum) a
  /-- The products with the vacuum vanish in degrees `n ≥ 0`. -/
  creation_regular : ∀ a (n : Nat), Path (mode a n vacuum) 0
  /-- The products vanish from this degree on. -/
  order : states → states → Nat
  /-- They do. -/
  truncation : ∀ a b (n : Nat), order a b ≤ n → Path (mode a n b) 0
  /-- The commutator formula. -/
  commutator : ∀ a b c (m n : Int),
    Path (mode a m (mode b n c) - mode b n (mode a m c))
      (∑ j ∈ Finset.range (order a b),
        Ring.choose m j • mode (mode a j b) (m + n - j) c)
  /-- The associativity formula for the modes of `a_(k) b`.  All later terms of the sum
  vanish. -/
  associativity : ∀ a b c (k n : Int) (N : Nat),
    (order b c : Int) ≤ n + N → order a c ≤ N →
    Path (mode (mode a k b) n c)
      (∑ j ∈ Finset.range N, ((-1) ^ j * Ring.choose k j) •
        (mode a (k - j) (mode b (n + j) c) -
          modeSign k • mode b (n + k - j) (mode a j c)))

instance (V : VertexAlgebra.{u}) : AddCommGroup V.states := V.addGroup

/-- If all products of two states in degrees `n ≥ 0` vanish, their modes commute. -/
theorem VertexAlgebra.modes_commute (V : VertexAlgebra.{u}) (a b : V.states)
    (h : V.order a b = 0) (m n : Int) (c : V.states) :
    V.mode a m (V.mode b n c) = V.mode b n (V.mode a m c) := by
  have h1 := (V.commutator a b c m n).toEq
  rw [h, Finset.range_zero, Finset.sum_empty] at h1
  exact sub_eq_zero.1 h1

/-- The associativity formula for a commutative ring. -/
theorem ring_associativity {R : Type u} [CommRing R] (a b c : R) (k n : Int) (N : Nat)
    (hN : ((0 : Nat) : Int) ≤ n + N) :
    (if n = -1 then (if k = -1 then a * b else 0) * c else 0) =
      ∑ j ∈ Finset.range N, ((-1) ^ j * Ring.choose k j) •
        ((if k - j = -1 then a * (if n + j = -1 then b * c else 0) else 0) -
          modeSign k • (if n + k - j = -1 then b * (if (j : Int) = -1 then a * c else 0)
            else 0)) := by
  have hterm : ∀ j : Nat, ((-1) ^ j * Ring.choose k j) •
        ((if k - j = -1 then a * (if n + j = -1 then b * c else 0) else 0) -
          modeSign k • (if n + k - j = -1 then b * (if (j : Int) = -1 then a * c else 0)
            else 0)) =
      if j = 0 ∧ k = -1 ∧ n = -1 then a * b * c else 0 := by
    intro j
    rw [if_neg (show ¬ (j : Int) = -1 by omega), mul_zero, ite_self, smul_zero, sub_zero]
    by_cases hk : k - j = -1
    · by_cases hn : n + j = -1
      · rw [if_pos hk, if_pos hn]
        rcases j with _ | j
        · rw [if_pos ⟨rfl, by omega, by omega⟩, pow_zero, one_mul, Ring.choose_zero_right,
            one_smul, mul_assoc]
        · have hkj : k = (j : Int) := by omega
          rw [if_neg (by omega), hkj, Ring.choose_natCast, Nat.choose_succ_self,
            Nat.cast_zero, mul_zero, zero_smul]
      · rw [if_neg hn, mul_zero, ite_self, smul_zero, if_neg (by omega)]
    · rw [if_neg hk, smul_zero, if_neg (by omega)]
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  by_cases h : k = -1 ∧ n = -1
  · obtain ⟨rfl, rfl⟩ := h
    rw [Finset.sum_eq_single 0 (fun j _ hj => if_neg (by omega))
      (fun h0 => absurd (Finset.mem_range.2 (by omega)) h0)]
    simp
  · rw [Finset.sum_eq_zero (fun j _ => if_neg (by omega))]
    by_cases hn : n = -1
    · rw [if_pos hn, if_neg (by omega), zero_mul]
    · rw [if_neg hn]

/-- A commutative ring is a vertex algebra in which only the product in degree -1 is not
zero. -/
noncomputable def RingVertexAlgebra (R : Type u) [CommRing R] : VertexAlgebra.{u} where
  states := R
  addGroup := inferInstance
  vacuum := 1
  mode := fun a n b => if n = -1 then a * b else 0
  vacuum_axiom := fun n b => Path.stepChain (by simp)
  mode_add_left := fun a a' n b => Path.stepChain (by
    by_cases hn : n = -1 <;> simp [hn, add_mul])
  mode_add_right := fun a n b b' => Path.stepChain (by
    by_cases hn : n = -1 <;> simp [hn, mul_add])
  creation := fun a => Path.stepChain (by simp)
  creation_regular := fun a n => Path.stepChain (if_neg (by omega))
  order := fun _ _ => 0
  truncation := fun a b n _ => Path.stepChain (if_neg (by omega))
  commutator := fun a b c m n => Path.stepChain (by
    rw [Finset.range_zero, Finset.sum_empty]
    by_cases hm : m = -1 <;> by_cases hn : n = -1 <;> simp [hm, hn]
    ring)
  associativity := fun a b c k n N hN _ => Path.stepChain (ring_associativity a b c k n N hN)

/-- The vacuum of a vertex algebra is determined by the products. -/
theorem VertexAlgebra.vacuum_unique (V : VertexAlgebra.{u}) (e : V.states)
    (h : ∀ b, V.mode e (-1) b = b) : e = V.vacuum :=
  (V.creation e).toEq.symm.trans (h V.vacuum)

/-- Products with the zero state vanish. -/
theorem VertexAlgebra.mode_zero_right (V : VertexAlgebra.{u}) (a : V.states) (n : Int) :
    V.mode a n 0 = 0 := by
  have h := (V.mode_add_right a n 0 0).toEq
  rw [add_zero] at h
  exact left_eq_add.1 h

/-- The binomial coefficients of -2. -/
theorem choose_neg_two (j : Nat) : (-1) ^ j * Ring.choose (-2 : Int) j = j + 1 := by
  induction j with
  | zero => rw [pow_zero, one_mul, Ring.choose_zero_right, Nat.cast_zero, zero_add]
  | succ j ih =>
      have h1 : ∀ i : Nat, (-1) ^ i * Ring.choose (-1 : Int) i = 1 := by
        intro i
        induction i with
        | zero => rw [pow_zero, one_mul, Ring.choose_zero_right]
        | succ i ih =>
            have h := Ring.choose_succ_succ (-1 : Int) i
            rw [show (-1 : Int) + 1 = 0 by decide, Ring.choose_zero_succ ℤ] at h
            have h' : Ring.choose (-1 : Int) (i + 1) = - Ring.choose (-1 : Int) i := by
              omega
            rw [h', pow_succ]
            linear_combination ih
      have h := Ring.choose_succ_succ (-2 : Int) j
      rw [show (-2 : Int) + 1 = -1 by decide] at h
      have h' : Ring.choose (-2 : Int) (j + 1) =
          Ring.choose (-1 : Int) (j + 1) - Ring.choose (-2 : Int) j := by
        omega
      have h2 := h1 (j + 1)
      rw [h', mul_sub, h2, pow_succ]
      push_cast
      linear_combination ih

/-- The state `a_(-2) 1` is the derivative of `a`: its modes are `-n a_(n-1)`. -/
theorem VertexAlgebra.translation_mode (V : VertexAlgebra.{u}) (a c : V.states) (n : Int) :
    V.mode (V.mode a (-2) V.vacuum) n c = (-n) • V.mode a (n - 1) c := by
  have h := (V.associativity a V.vacuum c (-2) n
    (V.order V.vacuum c + V.order a c + n.natAbs + 1) (by omega) (by omega)).toEq
  rw [h]
  have hterm : ∀ j : Nat, ((-1) ^ j * Ring.choose (-2 : Int) j) •
        (V.mode a (-2 - j) (V.mode V.vacuum (n + j) c) -
          modeSign (-2) • V.mode V.vacuum (n + -2 - j) (V.mode a j c)) =
      if j + 1 = n.natAbs then (-n) • V.mode a (n - 1) c else 0 := by
    intro j
    rw [choose_neg_two, (V.vacuum_axiom (n + j) c).toEq,
      (V.vacuum_axiom (n + -2 - j) (V.mode a j c)).toEq,
      show modeSign (-2) = 1 by decide, one_smul]
    by_cases hj : j + 1 = n.natAbs
    · rw [if_pos hj]
      by_cases hn : n < 0
      · rw [if_pos (by omega), if_neg (by omega), sub_zero,
          show (-2 - j : Int) = n - 1 by omega, show ((j : Int) + 1) = -n by omega]
      · rw [if_neg (by omega), if_pos (by omega), V.mode_zero_right, zero_sub, smul_neg,
          ← neg_smul, show (j : Int) = n - 1 by omega, show -(n - 1 + 1) = -n by omega]
    · rw [if_neg hj, if_neg (by omega), if_neg (by omega), V.mode_zero_right, sub_zero,
        smul_zero]
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  by_cases hn : n = 0
  · subst hn
    rw [neg_zero, zero_smul]
    simp
  · rw [Finset.sum_eq_single (n.natAbs - 1) (fun j _ hj => if_neg (by omega))
      (fun h0 => absurd (Finset.mem_range.2 (by omega)) h0), if_pos (by omega)]

/-! ## CFT Rewrite Steps -/

/-- Rewrite steps on the states of a vertex algebra. -/
inductive CFTStep (V : VertexAlgebra.{u}) : V.states → V.states → Type u
  /-- The vacuum acts as the identity. -/
  | vacuum_left (b : V.states) : CFTStep V (V.mode V.vacuum (-1) b) b
  /-- A state is obtained from the vacuum. -/
  | vacuum_right (a : V.states) : CFTStep V (V.mode a (-1) V.vacuum) a
  /-- Modes commute if the products of the states vanish. -/
  | commute (a b c : V.states) (m n : Int) (h : V.order a b = 0) :
      CFTStep V (V.mode a m (V.mode b n c)) (V.mode b n (V.mode a m c))

/-- Interpret a step as a path. -/
noncomputable def cftStepPath {V : VertexAlgebra.{u}} {a b : V.states} :
    CFTStep V a b → Path a b
  | CFTStep.vacuum_left b =>
      Path.trans (V.vacuum_axiom (-1) b) (Path.stepChain (if_pos rfl))
  | CFTStep.vacuum_right a => V.creation a
  | CFTStep.commute a b c m n h => Path.stepChain (V.modes_commute a b h m n c)

/-- The steps of `a b 1 → b a 1 → b a`, for commuting states. -/
noncomputable def cft_two_steps {V : VertexAlgebra.{u}} (a b : V.states)
    (h : V.order a b = 0) :
    Path (V.mode a (-1) (V.mode b (-1) V.vacuum)) (V.mode b (-1) a) :=
  Path.trans (cftStepPath (CFTStep.commute a b V.vacuum (-1) (-1) h))
    (Path.congrArg (V.mode b (-1)) (cftStepPath (CFTStep.vacuum_right a)))

/-! ## Modular Functor -/

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- A groupoid of surfaces and mapping classes. -/
structure ModularGroupoid where
  /-- The surfaces. -/
  Obj : Type u
  /-- The mapping classes. -/
  Hom : Obj → Obj → Type v
  /-- Identity. -/
  id : (X : Obj) → Hom X X
  /-- Composition. -/
  comp : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  /-- Inverse. -/
  inv : {X Y : Obj} → Hom X Y → Hom Y X
  /-- The identity is a left unit. -/
  id_comp : {X Y : Obj} → (f : Hom X Y) → Path (comp (id X) f) f
  /-- The identity is a right unit. -/
  comp_id : {X Y : Obj} → (f : Hom X Y) → Path (comp f (id Y)) f
  /-- Associativity. -/
  assoc : {W X Y Z : Obj} → (f : Hom W X) → (g : Hom X Y) → (h : Hom Y Z) →
    Path (comp (comp f g) h) (comp f (comp g h))
  /-- The inverse law. -/
  comp_inv : {X Y : Obj} → (f : Hom X Y) → Path (comp f (inv f)) (id X)
  /-- The other inverse law. -/
  inv_comp : {X Y : Obj} → (f : Hom X Y) → Path (comp (inv f) f) (id Y)

/-- A modular functor, as far as it is recorded here: an action of the groupoid on sets, one
for each surface.  There are no vector spaces, disjoint unions or gluing. -/
structure ModularFunctor (G : ModularGroupoid.{u, v}) where
  /-- The conformal blocks of a surface. -/
  objMap : G.Obj → Type u
  /-- The action of a mapping class. -/
  morMap : {X Y : G.Obj} → G.Hom X Y → objMap X → objMap Y
  /-- It respects composition. -/
  map_comp : {X Y Z : G.Obj} → (f : G.Hom X Y) → (g : G.Hom Y Z) →
    ∀ v, Path (morMap (G.comp f g) v) (morMap g (morMap f v))
  /-- It respects identities. -/
  map_id : (X : G.Obj) → ∀ v, Path (morMap (G.id X) v) v

/-- A mapping class acts by a bijection. -/
def ModularFunctor.equiv {G : ModularGroupoid.{u, v}} (F : ModularFunctor G) {X Y : G.Obj}
    (f : G.Hom X Y) : F.objMap X ≃ F.objMap Y where
  toFun := F.morMap f
  invFun := F.morMap (G.inv f)
  left_inv := fun x => by
    rw [← (F.map_comp f (G.inv f) x).toEq, (G.comp_inv f).toEq, (F.map_id X x).toEq]
  right_inv := fun y => by
    rw [← (F.map_comp (G.inv f) f y).toEq, (G.inv_comp f).toEq, (F.map_id Y y).toEq]

/-! ## Primary Fields and Fusion Rules -/

/-- Fusion rules for finitely many primary fields. -/
structure FusionRules where
  /-- The labels of the primary fields. -/
  label : Type u
  /-- There are finitely many. -/
  fintype : Fintype label
  /-- The vacuum. -/
  vacuum : label
  /-- The multiplicity of `k` in the product of `i` and `j`. -/
  fusionCoeff : label → label → label → Nat
  /-- The product of the vacuum and `j` contains `j` once. -/
  fusion_unit : ∀ j, Path (fusionCoeff vacuum j j) 1
  /-- It contains nothing else. -/
  fusion_unit_ne : ∀ j k, j ≠ k → Path (fusionCoeff vacuum j k) 0
  /-- The conjugate of a field. -/
  dual : label → label
  /-- The product of `i` and its conjugate contains the vacuum once. -/
  fusion_dual : ∀ i, Path (fusionCoeff i (dual i) vacuum) 1
  /-- The product of `i` and any other field doesn't contain the vacuum. -/
  fusion_dual_ne : ∀ i j, j ≠ dual i → Path (fusionCoeff i j vacuum) 0
  /-- Commutativity. -/
  fusion_comm : ∀ i j k, Path (fusionCoeff i j k) (fusionCoeff j i k)
  /-- Associativity. -/
  fusion_assoc : ∀ i j k l,
    Path (∑ m, fusionCoeff i j m * fusionCoeff m k l)
      (∑ m, fusionCoeff j k m * fusionCoeff i m l)

instance (F : FusionRules.{u}) : Fintype F.label := F.fintype

/-- The dimension of the conformal blocks on a sphere with incoming fields `i, j, k` and
outgoing field `l`, from the channel in which `i` and `j` are fused first. -/
def FusionRules.blockDim (F : FusionRules.{u}) (i j k l : F.label) : Nat :=
  ∑ m, F.fusionCoeff i j m * F.fusionCoeff m k l

/-- Crossing symmetry: the dimension doesn't depend on the order of the fields. -/
theorem FusionRules.blockDim_crossing (F : FusionRules.{u}) (i j k l : F.label) :
    F.blockDim i j k l = F.blockDim j k i l := by
  unfold FusionRules.blockDim
  rw [(F.fusion_assoc i j k l).toEq]
  exact Finset.sum_congr rfl (fun m _ => by rw [(F.fusion_comm i m l).toEq])

/-- The fusion rules of the Ising model.  The labels 0, 1 and 2 are the vacuum, the
fermion `ψ` and the spin field `σ`, with `σ σ = 1 + ψ`. -/
def isingCoeff (i j k : Fin 3) : Nat :=
  if i = 0 then (if j = k then 1 else 0)
  else if j = 0 then (if i = k then 1 else 0)
  else if i = 1 ∧ j = 1 then (if k = 0 then 1 else 0)
  else if i = 2 ∧ j = 2 then (if k = 2 then 0 else 1)
  else (if k = 2 then 1 else 0)

/-- They are commutative and associative, and each field is its own conjugate. -/
noncomputable def isingFusion : FusionRules.{0} where
  label := Fin 3
  fintype := inferInstance
  vacuum := 0
  fusionCoeff := isingCoeff
  fusion_unit := fun j => Path.stepChain (by revert j; decide)
  fusion_unit_ne := fun j k hjk => Path.stepChain (by revert j k; decide)
  dual := fun i => i
  fusion_dual := fun i => Path.stepChain (by revert i; decide)
  fusion_dual_ne := fun i j hij => Path.stepChain (by revert i j; decide)
  fusion_comm := fun i j k => Path.stepChain (by revert i j k; decide)
  fusion_assoc := fun i j k l => Path.stepChain (by revert i j k l; decide)

/-- Four spin fields have a two-dimensional space of conformal blocks. -/
theorem ising_four_spins :
    isingFusion.blockDim (2 : Fin 3) (2 : Fin 3) (2 : Fin 3) (2 : Fin 3) = 2 := by
  decide

/-- With `σ σ = 1` instead of `1 + ψ` the fusion rules are not associative. -/
theorem ising_without_fermion_not_assoc :
    ¬ ∀ i j k l : Fin 3,
      (∑ m, (if i = 2 ∧ j = 2 ∧ m = 1 then 0 else isingCoeff i j m) *
          (if m = 2 ∧ k = 2 ∧ l = 1 then 0 else isingCoeff m k l)) =
        ∑ m, (if j = 2 ∧ k = 2 ∧ m = 1 then 0 else isingCoeff j k m) *
          (if i = 2 ∧ m = 2 ∧ l = 1 then 0 else isingCoeff i m l) := by
  decide

/-! ## Verlinde's formula -/

/-- Verlinde's formula, without denominators: the columns of the matrix `S` are common
eigenvectors of the fusion rules, and the formula can be solved for the coefficients. -/
structure VerlindeFormula (F : FusionRules.{u}) where
  /-- The coefficients. -/
  scalar : Type v
  /-- They form a commutative ring. -/
  ring : CommRing scalar
  /-- It contains the integers. -/
  charZero : CharZero scalar
  /-- The matrix `S`, up to a common factor. -/
  sMatrix : F.label → F.label → scalar
  /-- The square of the common factor. -/
  scale : scalar
  /-- It is symmetric. -/
  s_symm : ∀ i j, Path (sMatrix i j) (sMatrix j i)
  /-- Its rows are orthogonal. -/
  s_orthogonal : ∀ i j, i ≠ j → Path (∑ a, sMatrix i a * sMatrix a j) 0
  /-- The rows have the same length. -/
  s_norm : ∀ i, Path (∑ a, sMatrix i a * sMatrix a i) scale
  /-- The formula `S_ia S_ja = S_0a ∑ₖ N_ijᵏ S_ka`. -/
  verlinde : ∀ i j a, Path (sMatrix i a * sMatrix j a)
    (sMatrix F.vacuum a * ∑ k, (F.fusionCoeff i j k : scalar) * sMatrix k a)
  /-- The common factor can be cancelled, so `S` is not degenerate. -/
  scale_cancel : ∀ x : scalar, scale * x = 0 → x = 0
  /-- The entries of the vacuum row can be cancelled. -/
  vacuum_cancel : ∀ a (x : scalar), sMatrix F.vacuum a * x = 0 → x = 0

instance {F : FusionRules.{u}} (V : VerlindeFormula.{u, v} F) : CommRing V.scalar := V.ring

/-- The matrix `S` determines the fusion rules: the only solution of the formula is the
multiplicity. -/
theorem VerlindeFormula.coeff_unique {F : FusionRules.{u}} (V : VerlindeFormula.{u, v} F)
    (i j : F.label) (N : F.label → Nat)
    (h : ∀ a, V.sMatrix i a * V.sMatrix j a =
      V.sMatrix F.vacuum a * ∑ k, (N k : V.scalar) * V.sMatrix k a) (k : F.label) :
    N k = F.fusionCoeff i j k := by
  have := V.charZero
  let D : F.label → V.scalar := fun m => (N m : V.scalar) - (F.fusionCoeff i j m : V.scalar)
  have h1 : ∀ a, ∑ m, D m * V.sMatrix m a = 0 := by
    intro a
    apply V.vacuum_cancel a
    have h2 : ∑ m, D m * V.sMatrix m a = ∑ m, (N m : V.scalar) * V.sMatrix m a -
        ∑ m, (F.fusionCoeff i j m : V.scalar) * V.sMatrix m a := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun m _ => sub_mul _ _ _)
    rw [h2, mul_sub, ← h a, ← (V.verlinde i j a).toEq, sub_self]
  have h3 : ∑ a, (∑ m, D m * V.sMatrix m a) * V.sMatrix a k = D k * V.scale := by
    have h4 : ∀ m, ∑ a, D m * V.sMatrix m a * V.sMatrix a k =
        D m * ∑ a, V.sMatrix m a * V.sMatrix a k := by
      intro m
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun a _ => mul_assoc _ _ _)
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_mul _ _ _), Finset.sum_comm,
      Finset.sum_congr rfl (fun m _ => h4 m),
      Finset.sum_eq_single k
        (fun m _ hm => by rw [(V.s_orthogonal m k hm).toEq, mul_zero])
        (fun hk => absurd (Finset.mem_univ k) hk),
      (V.s_norm k).toEq]
  rw [Finset.sum_congr rfl (fun a _ => by rw [h1 a, zero_mul]), Finset.sum_const_zero] at h3
  have h5 : D k = 0 := V.scale_cancel (D k) (by rw [mul_comm]; exact h3.symm)
  exact_mod_cast sub_eq_zero.1 h5

/-- The matrix `S` of the Ising model, times 2.  The coefficients are the numbers
`a + b √2`. -/
def isingS (i j : Fin 3) : ℤ√2 :=
  if i = 2 ∧ j = 2 then 0
  else if i = 2 then (if j = 0 then ⟨0, 1⟩ else ⟨0, -1⟩)
  else if j = 2 then (if i = 0 then ⟨0, 1⟩ else ⟨0, -1⟩)
  else 1

/-- Verlinde's formula for the Ising model. -/
noncomputable def isingVerlinde : VerlindeFormula.{0, 0} isingFusion where
  scalar := ℤ√2
  ring := inferInstance
  charZero := inferInstance
  sMatrix := isingS
  scale := 4
  s_symm := fun i j => Path.stepChain (by
    have h : ∀ i j : Fin 3, isingS i j = isingS j i := by decide
    exact h i j)
  s_orthogonal := fun i j hij => Path.stepChain (by
    have h : ∀ i j : Fin 3, i ≠ j → (∑ a, isingS i a * isingS a j) = 0 := by decide
    exact h i j hij)
  s_norm := fun i => Path.stepChain (by
    have h : ∀ i : Fin 3, (∑ a, isingS i a * isingS a i) = 4 := by decide
    exact h i)
  verlinde := fun i j a => Path.stepChain (by
    have h : ∀ i j a : Fin 3, isingS i a * isingS j a =
        isingS 0 a * ∑ k, (isingCoeff i j k : ℤ√2) * isingS k a := by decide
    exact h i j a)
  scale_cancel := fun x h => by
    have h1 := _root_.congrArg Zsqrtd.re h
    have h2 := _root_.congrArg Zsqrtd.im h
    simp at h1 h2
    exact Zsqrtd.ext h1 h2
  vacuum_cancel := fun a x h => by
    have h' : isingS 0 a * x = 0 := h
    have hr := _root_.congrArg Zsqrtd.re h'
    have hi := _root_.congrArg Zsqrtd.im h'
    rw [Zsqrtd.re_mul] at hr
    rw [Zsqrtd.im_mul] at hi
    have h01 : ∀ a : Fin 3, isingS 0 a = 1 ∨ isingS 0 a = ⟨0, 1⟩ := by decide
    have ha := h01 a
    apply Zsqrtd.ext
    · show x.re = 0
      rcases ha with ha | ha <;> rw [ha] at hr hi <;> simp at hr hi <;> omega
    · show x.im = 0
      rcases ha with ha | ha <;> rw [ha] at hr hi <;> simp at hr hi <;> omega

end ConformalFieldTheory
end Topology
end Path
end ComputationalPaths
