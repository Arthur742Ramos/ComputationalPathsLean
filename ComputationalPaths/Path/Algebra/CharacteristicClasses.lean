/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Rewrite.SimpleEquiv
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Characteristic Classes for Computational Paths

Chern classes, Stiefel-Whitney classes, Euler classes and Pontryagin classes by their axioms, for
an abstract theory of vector bundles over a family of base spaces.

## Mathematical Background

### Chern Classes

For a complex vector bundle E of rank n over X, the Chern classes are
  c_k(E) ∈ H^{2k}(X; ℤ),  0 ≤ k ≤ n

They are determined by:
1. c_0(E) = 1, and c_k(E) = 0 for k > rank(E)
2. Naturality: f*(c_k(E)) = c_k(f*E)
3. Whitney sum: c(E ⊕ F) = c(E) · c(F)
4. Normalization: c_1 of the hyperplane bundle on ℂP^∞ is a generator of H²

### Stiefel-Whitney Classes

For a real vector bundle E of rank n over X:
  w_k(E) ∈ H^k(X; ℤ/2),  0 ≤ k ≤ n

with the same axioms, and the line bundle on ℝP^∞.

### Euler Class

The Euler class e(E) ∈ H^n(X; ℤ) of an oriented rank-n bundle is natural and multiplicative.

## What is here

`BundleTheory` records base spaces with their cohomology rings and bundles with their sums and
pullbacks.  Nothing is constructed from topological spaces.  As an example, `splitBundles` has
sums of line bundles over one infinite projective space, where a line bundle is given by its first
class.  There the classes are elementary symmetric functions, and the axioms are proved.

## Key Results

| Definition/Theorem | Statement |
|-------------------|-----------|
| `GradedRing` | Graded commutative ring |
| `BundleTheory`, `Bundle` | Bundles over base spaces, with sums and pullbacks |
| `ChernClassData` | Chern class axioms |
| `StiefelWhitneyData` | Stiefel-Whitney class axioms |
| `whitney_sum_chern_trivial` | c(E ⊕ trivial) = c(E), from the sum formula |
| `ChernClassData.chern_one_ne_zero` | c_1 is not always zero |
| `ChernClassData.chern_line_generates` | c_1 of the hyperplane bundle generates H² |
| `no_stiefelWhitney_klein` | No classes w_k if H¹ of the normalization is `ℤ/2 × ℤ/2` |
| `EulerClassData` | Euler class axioms |
| `PontryaginClassData`, `EulerSquare` | Pontryagin classes, and e(E)² = p_n(E) |
| `splitChern`, `splitStiefelWhitney`, `splitEuler`, `splitPontryagin` | The example |

## References

- Milnor & Stasheff, "Characteristic Classes"
- Hatcher, "Vector Bundles and K-Theory"
- Bott & Tu, "Differential Forms in Algebraic Topology"
-/

namespace ComputationalPaths
namespace CharacteristicClasses

universe u

/-! ## Graded Commutative Rings

Characteristic classes live in cohomology rings. We define a graded
commutative ring abstractly.  Laws that compare classes of degrees such as
`p + q + r` and `p + (q + r)` are heterogeneous equations.
-/

/-- A graded commutative ring, with `x y = (-1)^{pq} y x` for `x` of degree `p` and `y` of
degree `q`. -/
structure GradedRing where
  /-- The carrier at each degree. -/
  carrier : Nat → Type u
  /-- Zero element at each degree. -/
  zero : ∀ n, carrier n
  /-- One element in degree 0. -/
  one : carrier 0
  /-- Addition at each degree. -/
  add : ∀ n, carrier n → carrier n → carrier n
  /-- Negation at each degree. -/
  neg : ∀ n, carrier n → carrier n
  /-- Multiplication: degree p × degree q → degree (p + q). -/
  mul : ∀ p q, carrier p → carrier q → carrier (p + q)
  /-- Addition is commutative. -/
  add_comm : ∀ n (x y : carrier n), add n x y = add n y x
  /-- Addition is associative. -/
  add_assoc : ∀ n (x y z : carrier n), add n (add n x y) z = add n x (add n y z)
  /-- Zero is left identity. -/
  zero_add : ∀ n (x : carrier n), add n (zero n) x = x
  /-- Left inverse. -/
  add_left_neg : ∀ n (x : carrier n), add n (neg n x) x = zero n
  /-- One is a left unit. -/
  one_mul : ∀ n (x : carrier n), HEq (mul 0 n one x) x
  /-- One is a right unit. -/
  mul_one : ∀ n (x : carrier n), mul n 0 x one = x
  /-- Multiplication is associative. -/
  mul_assoc : ∀ p q r (x : carrier p) (y : carrier q) (z : carrier r),
    HEq (mul (p + q) r (mul p q x y) z) (mul p (q + r) x (mul q r y z))
  /-- Left distributivity. -/
  mul_add : ∀ p q (x : carrier p) (y z : carrier q),
    mul p q x (add q y z) = add (p + q) (mul p q x y) (mul p q x z)
  /-- Right distributivity. -/
  add_mul : ∀ p q (x y : carrier p) (z : carrier q),
    mul p q (add p x y) z = add (p + q) (mul p q x z) (mul p q y z)
  /-- Graded commutativity. -/
  mul_comm : ∀ p q (x : carrier p) (y : carrier q),
    HEq (mul p q x y)
      (if p * q % 2 = 0 then mul q p y x else neg (q + p) (mul q p y x))

namespace GradedRing

variable (R : GradedRing)

/-- Zero is right identity (derived). -/
theorem add_zero (n : Nat) (x : R.carrier n) : R.add n x (R.zero n) = x := by
  rw [R.add_comm]
  exact R.zero_add n x

/-- Right inverse (derived). -/
theorem add_right_neg (n : Nat) (x : R.carrier n) : R.add n x (R.neg n x) = R.zero n := by
  rw [R.add_comm]
  exact R.add_left_neg n x

/-- Adding an element to its negation gives zero. -/
theorem neg_add_cancel (n : Nat) (x : R.carrier n) : R.add n (R.neg n x) x = R.zero n :=
  R.add_left_neg n x

/-- Negation of zero is zero. -/
theorem neg_zero (n : Nat) : R.neg n (R.zero n) = R.zero n := by
  have h : R.add n (R.neg n (R.zero n)) (R.zero n) = R.zero n :=
    R.add_left_neg n (R.zero n)
  rw [R.add_zero] at h
  exact h

/-- An element that equals its double is zero. -/
theorem eq_zero_of_add_self (n : Nat) (x : R.carrier n) (h : R.add n x x = x) :
    x = R.zero n := by
  have h1 := congrArg (R.add n (R.neg n x)) h
  rwa [← R.add_assoc, R.add_left_neg, R.zero_add] at h1

/-- A product with zero is zero. -/
theorem mul_zero (p q : Nat) (x : R.carrier p) : R.mul p q x (R.zero q) = R.zero (p + q) :=
  R.eq_zero_of_add_self _ _ (by rw [← R.mul_add, R.zero_add])

/-- A product with zero is zero. -/
theorem zero_mul (p q : Nat) (y : R.carrier q) : R.mul p q (R.zero p) y = R.zero (p + q) :=
  R.eq_zero_of_add_self _ _ (by rw [← R.add_mul, R.zero_add])

/-- Move a class to an equal degree. -/
def move {m n : Nat} (h : m = n) (x : R.carrier m) : R.carrier n :=
  cast (congrArg R.carrier h) x

theorem move_zero {m n : Nat} (h : m = n) : R.move h (R.zero m) = R.zero n := by
  subst h
  rfl

/-- The sum of the first `m` terms of a sequence of classes. -/
def sum {n : Nat} (f : Nat → R.carrier n) : Nat → R.carrier n
  | 0 => R.zero n
  | m + 1 => R.add n (sum f m) (f m)

/-- The product of two sequences of classes, `Σ_{i + j = k} a_i b_j`, where the `k`th class has
degree `g k`. -/
def cauchy (g : Nat → Nat) (hg : ∀ i j, g i + g j = g (i + j)) (a b : (k : Nat) → R.carrier (g k))
    (k : Nat) : R.carrier (g k) :=
  R.sum (fun i => if h : i ≤ k then
      R.move ((hg i (k - i)).trans (congrArg g (Nat.add_sub_cancel' h)))
        (R.mul (g i) (g (k - i)) (a i) (b (k - i)))
    else R.zero (g k)) (k + 1)

/-- If all but the last term are zero, the sum is the last term. -/
theorem sum_last {n : Nat} (f : Nat → R.carrier n) (m : Nat) (h : ∀ i, i < m → f i = R.zero n) :
    R.sum f (m + 1) = f m := by
  have h0 : ∀ k, k ≤ m → R.sum f k = R.zero n := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; rw [sum, ih (by omega), h k hk, R.zero_add]
  rw [sum, h0 m (Nat.le_refl m), R.zero_add]

/-- Multiplication by the sequence `1, 0, 0, …` changes nothing. -/
theorem cauchy_one (g : Nat → Nat) (hg : ∀ i j, g i + g j = g (i + j))
    (a b : (k : Nat) → R.carrier (g k)) (h0 : g 0 = 0) (hb0 : R.move h0 (b 0) = R.one)
    (hb : ∀ k, 0 < k → b k = R.zero (g k)) (k : Nat) : R.cauchy g hg a b k = a k := by
  unfold cauchy
  rw [R.sum_last _ k]
  · have key : ∀ (j : Nat) (hj : j = 0) (h : g k + g j = g k),
        R.move h (R.mul (g k) (g j) (a k) (b j)) = a k := by
      intro j hj h
      subst hj
      have key2 : ∀ (d : Nat) (hd : d = 0) (y : R.carrier d) (_ : R.move hd y = R.one)
          (h : g k + d = g k), R.move h (R.mul (g k) d (a k) y) = a k := by
        intro d hd y hy h
        subst hd
        have hy' : y = R.one := hy
        rw [hy']
        exact R.mul_one _ _
      exact key2 (g 0) h0 (b 0) hb0 h
    rw [dif_pos (Nat.le_refl k)]
    exact key (k - k) (Nat.sub_self k) _
  · intro i hi
    rw [dif_pos (Nat.le_of_lt hi), hb (k - i) (Nat.sub_pos_of_lt hi), R.mul_zero, R.move_zero]

end GradedRing

/-! ## Bundles over base spaces -/

/-- A theory of vector bundles: base spaces with cohomology rings, maps between them, and vector
bundles with direct sums, trivial bundles and pullbacks.

A bundle is meant up to isomorphism.  The laws are the ones that the axioms of
characteristic classes need. -/
structure BundleTheory where
  /-- Base spaces. -/
  Base : Type u
  /-- Maps of base spaces. -/
  Map : Base → Base → Type u
  /-- Vector bundles over a base space. -/
  Vect : Base → Type u
  /-- The rank. -/
  rank : {X : Base} → Vect X → Nat
  /-- Direct sum. -/
  sum : {X : Base} → Vect X → Vect X → Vect X
  /-- Trivial bundles. -/
  triv : (X : Base) → Nat → Vect X
  /-- Pullback. -/
  pull : {X Y : Base} → Map X Y → Vect Y → Vect X
  /-- Ranks add. -/
  rank_sum : ∀ {X : Base} (E F : Vect X), rank (sum E F) = rank E + rank F
  /-- The rank of a trivial bundle. -/
  rank_triv : ∀ (X : Base) n, rank (triv X n) = n
  /-- Pullbacks keep the rank. -/
  rank_pull : ∀ {X Y : Base} (f : Map X Y) (E : Vect Y), rank (pull f E) = rank E
  /-- Pullbacks respect sums. -/
  pull_sum : ∀ {X Y : Base} (f : Map X Y) (E F : Vect Y),
    pull f (sum E F) = sum (pull f E) (pull f F)
  /-- Pullbacks of trivial bundles are trivial. -/
  pull_triv : ∀ {X Y : Base} (f : Map X Y) n, pull f (triv Y n) = triv X n
  /-- The cohomology ring of a base space. -/
  ring : Base → GradedRing.{u}
  /-- The induced map in cohomology. -/
  restrict : {X Y : Base} → Map X Y → (n : Nat) → (ring Y).carrier n → (ring X).carrier n
  /-- It is additive. -/
  restrict_add : ∀ {X Y : Base} (f : Map X Y) n x y,
    restrict f n ((ring Y).add n x y) = (ring X).add n (restrict f n x) (restrict f n y)
  /-- It respects products. -/
  restrict_mul : ∀ {X Y : Base} (f : Map X Y) p q x y,
    restrict f (p + q) ((ring Y).mul p q x y) =
      (ring X).mul p q (restrict f p x) (restrict f q y)
  /-- It respects the unit. -/
  restrict_one : ∀ {X Y : Base} (f : Map X Y), restrict f 0 (ring Y).one = (ring X).one

/-- A vector bundle over the base space `X`. -/
abbrev Bundle (T : BundleTheory.{u}) (X : T.Base) : Type u := T.Vect X

/-- The rank (fiber dimension). -/
abbrev Bundle.rank {T : BundleTheory.{u}} {X : T.Base} (E : Bundle T X) : Nat := T.rank E

/-- Direct sum of bundles. -/
abbrev Bundle.directSum {T : BundleTheory.{u}} {X : T.Base} (E F : Bundle T X) : Bundle T X :=
  T.sum E F

/-- The trivial bundle of rank n. -/
abbrev Bundle.trivial (T : BundleTheory.{u}) (X : T.Base) (n : Nat) : Bundle T X :=
  T.triv X n

/-- The rank of a direct sum. -/
theorem Bundle.rank_directSum {T : BundleTheory.{u}} {X : T.Base} (E F : Bundle T X) :
    (Bundle.directSum E F).rank = E.rank + F.rank := T.rank_sum E F

/-- The rank of the trivial bundle. -/
theorem Bundle.rank_trivial (T : BundleTheory.{u}) (X : T.Base) (n : Nat) :
    (Bundle.trivial T X n).rank = n := T.rank_triv X n

/-- A path with the bundle that it is about and a label. -/
structure BundlePathCertificate {T : BundleTheory.{u}} {X : T.Base} {A : Type u} (a b : A) where
  bundle : Bundle T X
  label : String
  witness : Path a b
  witnessCoherence : ComputationalPaths.Path.RwEq witness witness

/-! ## Chern Classes

Chern classes c_k(E) ∈ H^{2k}(X; ℤ) for complex bundles.
-/

theorem double_add (i j : Nat) : 2 * i + 2 * j = 2 * (i + j) := (Nat.mul_add 2 i j).symm

/-- An additive function on the integers is multiplication by its value at 1. -/
theorem additive_int (f : Int → Int) (hf : ∀ m n, f (m + n) = f m + f n) (n : Int) :
    f n = n * f 1 := by
  have h := map_zsmul (AddMonoidHom.mk' f hf) n 1
  rwa [smul_eq_mul, smul_eq_mul, _root_.mul_one] at h

/-- Chern classes for the bundles of a bundle theory, by the axioms of Hirzebruch. -/
structure ChernClassData (T : BundleTheory.{u}) where
  /-- The Chern class c_k(E) ∈ H^{2k}. -/
  chern : (k : Nat) → {X : T.Base} → Bundle T X → (T.ring X).carrier (2 * k)
  /-- c_0(E) = 1 for all bundles. -/
  chern_zero : ∀ {X} (E : Bundle T X), chern 0 E = (T.ring X).one
  /-- Vanishing: c_k(E) = 0 for k > rank(E). -/
  chern_vanishing : ∀ k {X} (E : Bundle T X), k > E.rank → chern k E = (T.ring X).zero (2 * k)
  /-- Naturality: c_k(f*E) = f*(c_k(E)). -/
  chern_natural : ∀ k {X Y} (f : T.Map X Y) (E : Bundle T Y),
    chern k (T.pull f E) = T.restrict f (2 * k) (chern k E)
  /-- Whitney sum formula: c_k(E ⊕ F) = Σ_{i+j=k} c_i(E) c_j(F). -/
  chern_sum : ∀ k {X} (E F : Bundle T X),
    chern k (T.sum E F) =
      (T.ring X).cauchy (2 * ·) double_add (fun i => chern i E) (fun j => chern j F) k
  /-- c_k(trivial) = 0 for k > 0.  For topological spaces this follows from naturality, since a
  trivial bundle is pulled back from a point. -/
  chern_trivial : ∀ k X (n : Nat), k > 0 → chern k (T.triv X n) = (T.ring X).zero (2 * k)
  /-- The base of the line bundle for the normalization, ℂP^∞. -/
  lineBase : T.Base
  /-- The hyperplane line bundle. -/
  line : Bundle T lineBase
  /-- It is a line bundle. -/
  line_rank : line.rank = 1
  /-- The generator of H². -/
  generator : (T.ring lineBase).carrier (2 * 1)
  /-- H² of this base is ℤ. -/
  degree : (T.ring lineBase).carrier (2 * 1) ≃ Int
  /-- The identification is additive. -/
  degree_add : ∀ x y, degree ((T.ring lineBase).add _ x y) = degree x + degree y
  /-- It sends the generator to 1. -/
  degree_generator : degree generator = 1
  /-- Normalization: c_1 of this line bundle is the generator. -/
  chern_line : chern 1 line = generator

namespace ChernClassData

variable {T : BundleTheory.{u}} (C : ChernClassData T) {X : T.Base}

/-- c_0 is the multiplicative identity. -/
theorem chern_zero_is_one (E : Bundle T X) : C.chern 0 E = (T.ring X).one :=
  C.chern_zero E

/-- `Path`-typed witness of `c_0(E) = 1`. -/
noncomputable def chern_zero_is_onePath (E : Bundle T X) :
    Path (C.chern 0 E) (T.ring X).one :=
  Path.stepChain (C.chern_zero E)

/-- Bundle-aware certificate for the `c₀(E)=1` witness. -/
noncomputable def chern_zero_certificate (E : Bundle T X) :
    BundlePathCertificate (T := T) (X := X) (C.chern 0 E) (T.ring X).one where
  bundle := E
  label := s!"chern-zero-rank-{E.rank}"
  witness := chern_zero_is_onePath (C := C) E
  witnessCoherence := ComputationalPaths.Path.RwEq.refl _

/-- c_k vanishes above the rank. -/
theorem chern_vanishing_above (k : Nat) (E : Bundle T X) (hk : k > E.rank) :
    C.chern k E = (T.ring X).zero (2 * k) :=
  C.chern_vanishing k E hk

/-- `Path`-typed vanishing above the rank. -/
noncomputable def chern_vanishing_abovePath (k : Nat) (E : Bundle T X) (hk : k > E.rank) :
    Path (C.chern k E) ((T.ring X).zero (2 * k)) :=
  Path.stepChain (C.chern_vanishing k E hk)

/-- For a rank-0 bundle, all positive Chern classes vanish. -/
theorem chern_rank_zero (k : Nat) (hk : k > 0) (E : Bundle T X) (hE : E.rank = 0) :
    C.chern k E = (T.ring X).zero (2 * k) :=
  C.chern_vanishing k E (hE ▸ hk)

/-- c_1 of the trivial bundle vanishes. -/
theorem chern_one_trivial (n : Nat) :
    C.chern 1 (Bundle.trivial T X n) = (T.ring X).zero (2 * 1) :=
  C.chern_trivial 1 X n (by omega)

/-- The identification of H² with ℤ sends zero to zero. -/
theorem degree_zero : C.degree ((T.ring C.lineBase).zero (2 * 1)) = 0 := by
  have h := C.degree_add ((T.ring C.lineBase).zero _) ((T.ring C.lineBase).zero _)
  rw [(T.ring C.lineBase).zero_add] at h
  omega

/-- The generator is not zero. -/
theorem generator_ne_zero : C.generator ≠ (T.ring C.lineBase).zero (2 * 1) := by
  intro h
  have h1 := C.degree_generator
  rw [h, C.degree_zero] at h1
  exact absurd h1 (by decide)

/-- The first Chern class of the line bundle generates H²: an additive function on H² that is zero
on it is zero. -/
theorem chern_line_generates (f : (T.ring C.lineBase).carrier (2 * 1) → Int)
    (hf : ∀ x y, f ((T.ring C.lineBase).add _ x y) = f x + f y) (h : f (C.chern 1 C.line) = 0)
    (x : (T.ring C.lineBase).carrier (2 * 1)) : f x = 0 := by
  have h1 := additive_int (fun n => f (C.degree.symm n)) (fun m n => by
    rw [← hf]
    refine _root_.congrArg f (C.degree.injective ?_)
    rw [C.degree_add]
    simp only [Equiv.apply_symm_apply]) (C.degree x)
  have h2 : C.degree.symm 1 = C.chern 1 C.line := by
    rw [C.degree.symm_apply_eq, C.chern_line, C.degree_generator]
  simp only [Equiv.symm_apply_apply, h2, h] at h1
  rwa [Int.mul_zero] at h1

/-- The first Chern class is not zero for all bundles. -/
theorem chern_one_ne_zero : C.chern 1 C.line ≠ (T.ring C.lineBase).zero (2 * 1) := by
  rw [C.chern_line]
  exact C.generator_ne_zero

/-- So that line bundle is not trivial. -/
theorem line_ne_trivial (n : Nat) : C.line ≠ T.triv C.lineBase n := by
  intro h
  apply C.chern_one_ne_zero
  rw [h]
  exact C.chern_trivial 1 _ n Nat.zero_lt_one

end ChernClassData

/-! ## Total Chern Class

The total Chern class c(E) = 1 + c_1(E) + c_2(E) + ⋯ + c_n(E).
We represent it as a finite tuple.
-/

/-- Components of the total Chern class for a rank-n bundle. -/
noncomputable def totalChernComponents {T : BundleTheory.{u}} (C : ChernClassData T) {X : T.Base}
    (E : Bundle T X) : (k : Fin (E.rank + 1)) → (T.ring X).carrier (2 * k.val) :=
  fun k => C.chern k.val E

/-- The zeroth component of the total Chern class is 1. -/
theorem totalChern_zero_component {T : BundleTheory.{u}} (C : ChernClassData T) {X : T.Base}
    (E : Bundle T X) :
    totalChernComponents C E ⟨0, Nat.zero_lt_succ E.rank⟩ = (T.ring X).one :=
  C.chern_zero E

/-! ## Stiefel-Whitney Classes

Stiefel-Whitney classes w_k(E) ∈ H^k(X; ℤ/2) for real bundles.
-/

/-- A graded commutative ℤ/2-algebra, for mod-2 cohomology. -/
structure GradedMod2 where
  /-- Carrier at each degree. -/
  carrier : Nat → Type u
  /-- Zero element. -/
  zero : ∀ n, carrier n
  /-- Unit element in degree 0. -/
  one : carrier 0
  /-- Addition. -/
  add : ∀ n, carrier n → carrier n → carrier n
  /-- Multiplication. -/
  mul : ∀ p q, carrier p → carrier q → carrier (p + q)
  /-- Char 2: x + x = 0. -/
  add_self : ∀ n (x : carrier n), add n x x = zero n
  /-- Zero is left identity. -/
  zero_add : ∀ n (x : carrier n), add n (zero n) x = x
  /-- Addition is commutative. -/
  add_comm : ∀ n (x y : carrier n), add n x y = add n y x
  /-- Addition is associative. -/
  add_assoc : ∀ n (x y z : carrier n), add n (add n x y) z = add n x (add n y z)
  /-- One is a unit. -/
  mul_one : ∀ n (x : carrier n), mul n 0 x one = x
  /-- Multiplication is associative. -/
  mul_assoc : ∀ p q r (x : carrier p) (y : carrier q) (z : carrier r),
    HEq (mul (p + q) r (mul p q x y) z) (mul p (q + r) x (mul q r y z))
  /-- Distributivity. -/
  mul_add : ∀ p q (x : carrier p) (y z : carrier q),
    mul p q x (add q y z) = add (p + q) (mul p q x y) (mul p q x z)
  /-- Multiplication is commutative. -/
  mul_comm : ∀ p q (x : carrier p) (y : carrier q), HEq (mul p q x y) (mul q p y x)

namespace GradedMod2

variable (M : GradedMod2)

/-- Zero is right identity (derived). -/
theorem add_zero (n : Nat) (x : M.carrier n) : M.add n x (M.zero n) = x := by
  rw [M.add_comm]
  exact M.zero_add n x

/-- Sums of classes in equal degrees agree. -/
theorem add_heq {m n : Nat} (h : m = n) {x y : M.carrier m} {x' y' : M.carrier n} (hx : HEq x x')
    (hy : HEq y y') : HEq (M.add m x y) (M.add n x' y') := by
  subst h
  cases hx
  cases hy
  exact HEq.rfl

/-- A ℤ/2-algebra as a graded ring in which each element is its own negative. -/
def toGradedRing : GradedRing.{u} where
  carrier := M.carrier
  zero := M.zero
  one := M.one
  add := M.add
  neg := fun _ x => x
  mul := M.mul
  add_comm := M.add_comm
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_left_neg := M.add_self
  one_mul := fun n x => (M.mul_comm 0 n M.one x).trans (heq_of_eq (M.mul_one n x))
  mul_one := M.mul_one
  mul_assoc := M.mul_assoc
  mul_add := M.mul_add
  add_mul := fun p q x y z => eq_of_heq
    ((M.mul_comm p q _ z).trans ((heq_of_eq (M.mul_add q p z x y)).trans
      (M.add_heq (Nat.add_comm q p) (M.mul_comm q p z x) (M.mul_comm q p z y))))
  mul_comm := fun p q x y => by
    split <;> exact M.mul_comm p q x y

end GradedMod2

/-- Stiefel-Whitney classes for the bundles of a bundle theory with mod 2 cohomology, by the
axioms of Milnor and Stasheff. -/
structure StiefelWhitneyData (T : BundleTheory.{u}) where
  /-- The cohomology has characteristic 2. -/
  char_two : ∀ X n (x : (T.ring X).carrier n), (T.ring X).add n x x = (T.ring X).zero n
  /-- The Stiefel-Whitney class w_k(E) ∈ H^k. -/
  sw : (k : Nat) → {X : T.Base} → Bundle T X → (T.ring X).carrier k
  /-- w_0(E) = 1 for all bundles. -/
  sw_zero : ∀ {X} (E : Bundle T X), sw 0 E = (T.ring X).one
  /-- Vanishing: w_k(E) = 0 for k > rank(E). -/
  sw_vanishing : ∀ k {X} (E : Bundle T X), k > E.rank → sw k E = (T.ring X).zero k
  /-- Naturality: w_k(f*E) = f*(w_k(E)). -/
  sw_natural : ∀ k {X Y} (f : T.Map X Y) (E : Bundle T Y),
    sw k (T.pull f E) = T.restrict f k (sw k E)
  /-- Whitney sum formula: w_k(E ⊕ F) = Σ_{i+j=k} w_i(E) w_j(F). -/
  sw_sum : ∀ k {X} (E F : Bundle T X),
    sw k (T.sum E F) =
      (T.ring X).cauchy (fun k => k) (fun _ _ => rfl) (fun i => sw i E) (fun j => sw j F) k
  /-- w_k(trivial) = 0 for k > 0. -/
  sw_trivial : ∀ k X (n : Nat), k > 0 → sw k (T.triv X n) = (T.ring X).zero k
  /-- The base of the line bundle for the normalization, ℝP^∞. -/
  lineBase : T.Base
  /-- The tautological line bundle. -/
  line : Bundle T lineBase
  /-- It is a line bundle. -/
  line_rank : line.rank = 1
  /-- The generator of H¹. -/
  generator : (T.ring lineBase).carrier 1
  /-- It is not zero. -/
  generator_ne_zero : generator ≠ (T.ring lineBase).zero 1
  /-- It generates: there is no class in H¹ but zero and the generator. -/
  eq_zero_or_generator : ∀ x, x = (T.ring lineBase).zero 1 ∨ x = generator
  /-- Normalization: w_1 of this line bundle is the generator. -/
  sw_line : sw 1 line = generator

namespace StiefelWhitneyData

variable {T : BundleTheory.{u}} (W : StiefelWhitneyData T) {X : T.Base}

/-- w_0 is the unit. -/
theorem sw_zero_is_one (E : Bundle T X) : W.sw 0 E = (T.ring X).one :=
  W.sw_zero E

/-- `Path`-typed witness of `w_0(E) = 1`. -/
noncomputable def sw_zero_is_onePath (E : Bundle T X) : Path (W.sw 0 E) (T.ring X).one :=
  Path.stepChain (W.sw_zero E)

/-- Bundle-aware certificate for the `w₀(E)=1` witness. -/
noncomputable def sw_zero_certificate (E : Bundle T X) :
    BundlePathCertificate (T := T) (X := X) (W.sw 0 E) (T.ring X).one where
  bundle := E
  label := s!"sw-zero-rank-{E.rank}"
  witness := sw_zero_is_onePath (W := W) E
  witnessCoherence := ComputationalPaths.Path.RwEq.refl _

/-- w_k vanishes above the rank. -/
theorem sw_vanishing_above (k : Nat) (E : Bundle T X) (hk : k > E.rank) :
    W.sw k E = (T.ring X).zero k :=
  W.sw_vanishing k E hk

/-- `Path`-typed vanishing above the rank. -/
noncomputable def sw_vanishing_abovePath (k : Nat) (E : Bundle T X) (hk : k > E.rank) :
    Path (W.sw k E) ((T.ring X).zero k) :=
  Path.stepChain (W.sw_vanishing k E hk)

/-- For a rank-0 bundle, all positive SW classes vanish. -/
theorem sw_rank_zero (k : Nat) (hk : k > 0) (E : Bundle T X) (hE : E.rank = 0) :
    W.sw k E = (T.ring X).zero k :=
  W.sw_vanishing k E (hE ▸ hk)

/-- w_1 of a trivial bundle vanishes. -/
theorem sw_one_trivial (n : Nat) :
    W.sw 1 (Bundle.trivial T X n) = (T.ring X).zero 1 :=
  W.sw_trivial 1 X n (by omega)

/-- The first Stiefel-Whitney class is not zero for all bundles. -/
theorem sw_one_ne_zero : W.sw 1 W.line ≠ (T.ring W.lineBase).zero 1 := by
  rw [W.sw_line]
  exact W.generator_ne_zero

end StiefelWhitneyData

/-! ## Total Stiefel-Whitney Class -/

/-- Components of the total Stiefel-Whitney class. -/
noncomputable def totalSWComponents {T : BundleTheory.{u}} (W : StiefelWhitneyData T) {X : T.Base}
    (E : Bundle T X) : (k : Fin (E.rank + 1)) → (T.ring X).carrier k.val :=
  fun k => W.sw k.val E

/-- The zeroth component is 1. -/
theorem totalSW_zero_component {T : BundleTheory.{u}} (W : StiefelWhitneyData T) {X : T.Base}
    (E : Bundle T X) :
    totalSWComponents W E ⟨0, Nat.zero_lt_succ E.rank⟩ = (T.ring X).one :=
  W.sw_zero E

/-! ## Whitney sum with a trivial bundle

The classes don't change when a trivial bundle is added.  They are invariants of the stable
class of a bundle.
-/

/-- Whitney sum formula for Chern classes when one bundle is trivial: c_k(E ⊕ trivial) =
c_k(E). -/
theorem whitney_sum_chern_trivial {T : BundleTheory.{u}} (C : ChernClassData T) {X : T.Base}
    (E : Bundle T X) (n k : Nat) :
    C.chern k (Bundle.directSum E (Bundle.trivial T X n)) = C.chern k E := by
  rw [Bundle.directSum, C.chern_sum]
  exact (T.ring X).cauchy_one (2 * ·) double_add (fun i => C.chern i E)
    (fun j => C.chern j (T.triv X n)) rfl (C.chern_zero (T.triv X n))
      (fun j hj => C.chern_trivial j X n hj) k

/-- Whitney sum for SW classes when one bundle is trivial. -/
theorem whitney_sum_sw_trivial {T : BundleTheory.{u}} (W : StiefelWhitneyData T) {X : T.Base}
    (E : Bundle T X) (n k : Nat) :
    W.sw k (Bundle.directSum E (Bundle.trivial T X n)) = W.sw k E := by
  rw [Bundle.directSum, W.sw_sum]
  exact (T.ring X).cauchy_one (fun k => k) (fun _ _ => rfl) (fun i => W.sw i E)
    (fun j => W.sw j (T.triv X n)) rfl (W.sw_zero (T.triv X n))
      (fun j hj => W.sw_trivial j X n hj) k

/-! ## Euler Class

The Euler class e(E) ∈ H^n(X; ℤ) for an oriented rank-n bundle.
-/

/-- Euler classes for the bundles of a bundle theory.  The bundles are meant to be oriented real
bundles. -/
structure EulerClassData (T : BundleTheory.{u}) where
  /-- The Euler class e(E) ∈ H^{rank(E)}. -/
  euler : {X : T.Base} → (E : Bundle T X) → (T.ring X).carrier E.rank
  /-- Naturality. -/
  euler_natural : ∀ {X Y} (f : T.Map X Y) (E : Bundle T Y),
    (T.ring X).move (T.rank_pull f E) (euler (T.pull f E)) = T.restrict f E.rank (euler E)
  /-- Multiplicativity: e(E ⊕ F) = e(E) e(F). -/
  euler_sum : ∀ {X} (E F : Bundle T X),
    (T.ring X).move (T.rank_sum E F) (euler (T.sum E F)) =
      (T.ring X).mul E.rank F.rank (euler E) (euler F)
  /-- Euler class of the trivial rank-0 bundle is the unit. -/
  euler_trivial_zero : ∀ X, (T.ring X).move (T.rank_triv X 0) (euler (T.triv X 0)) = (T.ring X).one
  /-- A trivial bundle of positive rank has a section without zeros, so its Euler class is
  zero. -/
  euler_trivial_pos : ∀ X n, 0 < n → euler (T.triv X n) = (T.ring X).zero _
  /-- For odd rank `2 e(E) = 0`, since `-1` reverses the orientation. -/
  euler_odd : ∀ {X} (E : Bundle T X), E.rank % 2 = 1 →
    (T.ring X).add _ (euler E) (euler E) = (T.ring X).zero _

namespace EulerClassData

variable {T : BundleTheory.{u}} (E_data : EulerClassData T) (X : T.Base)

/-- Euler class of the rank-0 trivial bundle. -/
theorem euler_rank_zero :
    (T.ring X).move (T.rank_triv X 0) (E_data.euler (Bundle.trivial T X 0)) = (T.ring X).one :=
  E_data.euler_trivial_zero X

/-- `Path`-typed Euler class for the rank-0 trivial bundle. -/
noncomputable def euler_rank_zeroPath :
    Path ((T.ring X).move (T.rank_triv X 0) (E_data.euler (Bundle.trivial T X 0)))
      (T.ring X).one :=
  Path.stepChain (E_data.euler_trivial_zero X)

/-- Bundle-aware certificate for the rank-0 Euler witness. -/
noncomputable def euler_rank_zero_certificate :
    BundlePathCertificate (T := T) (X := X)
      ((T.ring X).move (T.rank_triv X 0) (E_data.euler (Bundle.trivial T X 0)))
      (T.ring X).one where
  bundle := Bundle.trivial T X 0
  label := "euler-rank-zero-trivial"
  witness := euler_rank_zeroPath (E_data := E_data) X
  witnessCoherence := ComputationalPaths.Path.RwEq.refl _

/-- Euler class for rank-1 trivial bundle vanishes. -/
theorem euler_rank_one :
    (T.ring X).move (T.rank_triv X 1) (E_data.euler (Bundle.trivial T X 1)) =
      (T.ring X).zero 1 := by
  exact (congrArg _ (E_data.euler_trivial_pos X 1 Nat.zero_lt_one)).trans
    ((T.ring X).move_zero _)

/-- `Path`-typed Euler class for the rank-1 trivial bundle. -/
noncomputable def euler_rank_onePath :
    Path ((T.ring X).move (T.rank_triv X 1) (E_data.euler (Bundle.trivial T X 1)))
      ((T.ring X).zero 1) :=
  Path.stepChain (euler_rank_one (E_data := E_data) X)

/-- Bundle-aware certificate for the rank-1 Euler witness. -/
noncomputable def euler_rank_one_certificate :
    BundlePathCertificate (T := T) (X := X)
      ((T.ring X).move (T.rank_triv X 1) (E_data.euler (Bundle.trivial T X 1)))
      ((T.ring X).zero 1) where
  bundle := Bundle.trivial T X 1
  label := "euler-rank-one-trivial"
  witness := euler_rank_onePath (E_data := E_data) X
  witnessCoherence := ComputationalPaths.Path.RwEq.refl _

/-- A bundle with a trivial summand of positive rank has Euler class zero. -/
theorem euler_sum_trivial {X : T.Base} (E : Bundle T X) (n : Nat) (hn : 0 < n) :
    (T.ring X).move (T.rank_sum E (T.triv X n)) (E_data.euler (T.sum E (T.triv X n))) =
      (T.ring X).zero _ := by
  rw [E_data.euler_sum, E_data.euler_trivial_pos X n hn, GradedRing.mul_zero]

end EulerClassData

/-! ## Pontryagin Classes

Pontryagin classes p_k(E) ∈ H^{4k}(X; ℤ) for real bundles.
-/

theorem four_mul_add (i j : Nat) : 4 * i + 4 * j = 4 * (i + j) := (Nat.mul_add 4 i j).symm

/-- Pontryagin classes for the bundles of a bundle theory.  The sum formula holds up to elements of
order 2.  The definition `p_k(E) = (-1)^k c_{2k}(E ⊗ ℂ)` is not recorded, because a bundle theory
has no complexification. -/
structure PontryaginClassData (T : BundleTheory.{u}) where
  /-- The Pontryagin class p_k(E) ∈ H^{4k}. -/
  pont : (k : Nat) → {X : T.Base} → Bundle T X → (T.ring X).carrier (4 * k)
  /-- p_0(E) = 1. -/
  pont_zero : ∀ {X} (E : Bundle T X), pont 0 E = (T.ring X).one
  /-- Vanishing: p_k(E) = 0 for 2k > rank(E). -/
  pont_vanishing : ∀ k {X} (E : Bundle T X), 2 * k > E.rank →
    pont k E = (T.ring X).zero (4 * k)
  /-- Naturality. -/
  pont_natural : ∀ k {X Y} (f : T.Map X Y) (E : Bundle T Y),
    pont k (T.pull f E) = T.restrict f (4 * k) (pont k E)
  /-- p_k(trivial) = 0 for k > 0. -/
  pont_trivial : ∀ k X (n : Nat), k > 0 → pont k (T.triv X n) = (T.ring X).zero (4 * k)
  /-- Sum formula: 2 p(E ⊕ F) = 2 p(E) p(F). -/
  pont_sum : ∀ k {X} (E F : Bundle T X),
    (T.ring X).add _ (pont k (T.sum E F)) (pont k (T.sum E F)) =
      (T.ring X).add _
        ((T.ring X).cauchy (4 * ·) four_mul_add (fun i => pont i E) (fun j => pont j F) k)
        ((T.ring X).cauchy (4 * ·) four_mul_add (fun i => pont i E) (fun j => pont j F) k)

namespace PontryaginClassData

variable {T : BundleTheory.{u}} (P : PontryaginClassData T) {X : T.Base}

/-- p_0 is the unit. -/
theorem pont_zero_is_one (E : Bundle T X) : P.pont 0 E = (T.ring X).one :=
  P.pont_zero E

/-- `Path`-typed witness of `p_0(E) = 1`. -/
noncomputable def pont_zero_is_onePath (E : Bundle T X) : Path (P.pont 0 E) (T.ring X).one :=
  Path.stepChain (P.pont_zero E)

/-- Adding a trivial bundle changes a Pontryagin class at most by an element of order 2. -/
theorem pont_sum_trivial (E : Bundle T X) (n k : Nat) :
    (T.ring X).add _ (P.pont k (T.sum E (T.triv X n))) (P.pont k (T.sum E (T.triv X n))) =
      (T.ring X).add _ (P.pont k E) (P.pont k E) := by
  rw [P.pont_sum, (T.ring X).cauchy_one (4 * ·) four_mul_add (fun i => P.pont i E)
    (fun j => P.pont j (T.triv X n)) rfl (P.pont_zero _)
    (fun j hj => P.pont_trivial j X n hj) k]

/-- Pontryagin classes vanish above half the rank. -/
theorem pont_vanishing_above (k : Nat) (E : Bundle T X) (hk : 2 * k > E.rank) :
    P.pont k E = (T.ring X).zero (4 * k) :=
  P.pont_vanishing k E hk

/-- `Path`-typed vanishing above half the rank. -/
noncomputable def pont_vanishing_abovePath (k : Nat) (E : Bundle T X) (hk : 2 * k > E.rank) :
    Path (P.pont k E) ((T.ring X).zero (4 * k)) :=
  Path.stepChain (P.pont_vanishing k E hk)

end PontryaginClassData

/-- The relation between the two: `e(E)² = p_n(E)` for a bundle of rank `2n`. -/
def EulerSquare {T : BundleTheory.{u}} (e : EulerClassData T) (P : PontryaginClassData T) :
    Prop :=
  ∀ (n : Nat) {X : T.Base} (E : Bundle T X) (h : E.rank = 2 * n),
    (T.ring X).move (show E.rank + E.rank = 4 * n by omega)
      ((T.ring X).mul _ _ (e.euler E) (e.euler E)) = P.pont n E

/-! ## Example: sums of line bundles over a projective space

The base is one infinite projective space, with cohomology ring `A[x]` for `x` in degree `d`:
`A = ℤ` and `d = 2` for ℂP^∞, and `A = ℤ/2` and `d = 1` for ℝP^∞.  A line bundle is given by its
first class `a x` and stands for the element `a` of `A`.  A bundle is a list of line bundles and
a number of trivial summands.  A map of the projective space to itself is given by the image
`a x` of `x`. -/

section Split

variable {A : Type} [CommRing A]

/-- The elementary symmetric functions of a list: the coefficients of `∏ (1 + aᵢ t)`. -/
def esymm : List A → Nat → A
  | _, 0 => 1
  | [], _ + 1 => 0
  | a :: l, k + 1 => esymm l (k + 1) + a * esymm l k

@[simp] theorem esymm_zero (l : List A) : esymm l 0 = 1 := by
  cases l <;> rfl

theorem esymm_nil {k : Nat} (h : 0 < k) : esymm ([] : List A) k = 0 := by
  cases k with
  | zero => exact absurd h (Nat.lt_irrefl 0)
  | succ k => rfl

theorem esymm_of_length_lt (l : List A) (k : Nat) (h : l.length < k) : esymm l k = 0 := by
  induction l generalizing k with
  | nil => exact esymm_nil h
  | cons a l ih =>
      cases k with
      | zero => exact absurd h (Nat.not_lt_zero _)
      | succ k =>
          have h' : l.length < k := Nat.lt_of_succ_lt_succ h
          rw [esymm, ih _ (Nat.lt_succ_of_lt h'), ih _ h', MulZeroClass.mul_zero, _root_.add_zero]

theorem esymm_length (l : List A) : esymm l l.length = l.prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.length_cons, esymm, esymm_of_length_lt l _ (Nat.lt_succ_self _), ih,
        _root_.zero_add, List.prod_cons]

theorem esymm_map (c : A) (l : List A) (k : Nat) :
    esymm (l.map (c * ·)) k = c ^ k * esymm l k := by
  induction l generalizing k with
  | nil =>
      cases k with
      | zero => simp
      | succ k => simp [esymm]
  | cons a l ih =>
      cases k with
      | zero => simp
      | succ k =>
          simp only [List.map_cons, esymm, ih]
          ring

/-- The product formula for elementary symmetric functions. -/
theorem esymm_append (l m : List A) (k : Nat) :
    esymm (l ++ m) k = ∑ i ∈ Finset.range (k + 1), esymm l i * esymm m (k - i) := by
  induction l generalizing k with
  | nil =>
      rw [List.nil_append, Finset.sum_range_succ', Finset.sum_eq_zero]
      · simp
      · intro i _
        rw [esymm_nil (Nat.succ_pos i), MulZeroClass.zero_mul]
  | cons a l ih =>
      cases k with
      | zero => simp
      | succ k =>
          rw [List.cons_append, esymm, ih, ih, Finset.sum_range_succ' _ (k + 1),
            Finset.sum_range_succ' _ (k + 1), Finset.mul_sum]
          have h : ∀ i, esymm (a :: l) (i + 1) = esymm l (i + 1) + a * esymm l i := fun _ => rfl
          simp only [h, Nat.succ_sub_succ_eq_sub, _root_.add_mul, Finset.sum_add_distrib,
            esymm_zero, _root_.mul_assoc]
          ring

variable (A)

/-- The classes of degree `n` in `A[x]` with `x` of degree `d`. -/
abbrev PolyClass (d n : Nat) : Type := { a : A // ¬ d ∣ n → a = 0 }

variable {A}

theorem PolyClass.ext {d n : Nat} {x y : PolyClass A d n} (h : x.1 = y.1) : x = y :=
  Subtype.ext h

theorem PolyClass.heq {d m n : Nat} (h : m = n) {x : PolyClass A d m} {y : PolyClass A d n}
    (hxy : x.1 = y.1) : HEq x y := by
  subst h
  exact heq_of_eq (PolyClass.ext hxy)

theorem PolyClass.mul_mem {d p q : Nat} (x : PolyClass A d p) (y : PolyClass A d q)
    (h : ¬ d ∣ p + q) : x.1 * y.1 = 0 := by
  by_cases hp : d ∣ p
  · rw [y.2 fun hq => h (Nat.dvd_add hp hq), MulZeroClass.mul_zero]
  · rw [x.2 hp, MulZeroClass.zero_mul]

variable (A)

/-- The graded ring `A[x]` with `x` of degree `d`.  Graded commutativity needs `d` even or
`2 = 0`. -/
def polyRing (d : Nat) (h2 : d % 2 = 0 ∨ (2 : A) = 0) : GradedRing.{0} where
  carrier := PolyClass A d
  zero := fun _ => ⟨0, fun _ => rfl⟩
  one := ⟨1, fun h => absurd (Nat.dvd_zero d) h⟩
  add := fun _ x y => ⟨x.1 + y.1, fun h => by rw [x.2 h, y.2 h, _root_.add_zero]⟩
  neg := fun _ x => ⟨-x.1, fun h => by rw [x.2 h, _root_.neg_zero]⟩
  mul := fun _ _ x y => ⟨x.1 * y.1, x.mul_mem y⟩
  add_comm := fun _ _ _ => PolyClass.ext (_root_.add_comm _ _)
  add_assoc := fun _ _ _ _ => PolyClass.ext (_root_.add_assoc _ _ _)
  zero_add := fun _ _ => PolyClass.ext (_root_.zero_add _)
  add_left_neg := fun _ _ => PolyClass.ext (_root_.neg_add_cancel _)
  one_mul := fun n _ => PolyClass.heq (Nat.zero_add n) (_root_.one_mul _)
  mul_one := fun _ _ => PolyClass.ext (_root_.mul_one _)
  mul_assoc := fun p q r _ _ _ => PolyClass.heq (Nat.add_assoc p q r) (_root_.mul_assoc _ _ _)
  mul_add := fun _ _ _ _ _ => PolyClass.ext (_root_.mul_add _ _ _)
  add_mul := fun _ _ _ _ _ => PolyClass.ext (_root_.add_mul _ _ _)
  mul_comm := fun p q x y => by
    refine PolyClass.heq (Nat.add_comm p q) ?_
    by_cases h : p * q % 2 = 0
    · simp only [if_pos h]
      exact _root_.mul_comm _ _
    · simp only [if_neg h]
      show x.1 * y.1 = -(y.1 * x.1)
      rcases h2 with h2 | h2
      · have hp : ¬ d ∣ p := fun ⟨c, hc⟩ => h (by
          rw [hc, Nat.mul_assoc, Nat.mul_mod, h2, Nat.zero_mul])
        rw [x.2 hp, MulZeroClass.zero_mul, MulZeroClass.mul_zero, _root_.neg_zero]
      · rw [eq_neg_iff_add_eq_zero, _root_.mul_comm y.1, ← two_mul, h2, MulZeroClass.zero_mul]

variable {A}

theorem polyRing_move {d : Nat} {h2 : d % 2 = 0 ∨ (2 : A) = 0} {m n : Nat} (h : m = n)
    (x : PolyClass A d m) : ((polyRing A d h2).move h x : PolyClass A d n).1 = x.1 := by
  subst h
  rfl

theorem polyRing_sum {d : Nat} {h2 : d % 2 = 0 ∨ (2 : A) = 0} {n : Nat}
    (f : Nat → PolyClass A d n) (m : Nat) :
    ((polyRing A d h2).sum f m : PolyClass A d n).1 = ∑ i ∈ Finset.range m, (f i).1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      rfl

theorem polyRing_cauchy {d : Nat} {h2 : d % 2 = 0 ∨ (2 : A) = 0} (g : Nat → Nat)
    (hg : ∀ i j, g i + g j = g (i + j)) (a b : (k : Nat) → PolyClass A d (g k)) (k : Nat) :
    ((polyRing A d h2).cauchy g hg a b k : PolyClass A d (g k)).1 =
      ∑ i ∈ Finset.range (k + 1), (a i).1 * (b (k - i)).1 := by
  refine (polyRing_sum _ _).trans (Finset.sum_congr rfl fun i hi => ?_)
  have h : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
  rw [dif_pos h]
  exact polyRing_move _ _

/-- The product formula, as an equation in the graded ring. -/
theorem esymm_cauchy {d : Nat} (h2 : d % 2 = 0 ∨ (2 : A) = 0) (g : Nat → Nat)
    (hg : ∀ i j, g i + g j = g (i + j)) (hd : ∀ k, d ∣ g k) (l m : List A) (k : Nat) :
    (⟨esymm (l ++ m) k, fun h => absurd (hd k) h⟩ : PolyClass A d (g k)) =
      (polyRing A d h2).cauchy g hg (fun i => ⟨esymm l i, fun h => absurd (hd i) h⟩)
        (fun j => ⟨esymm m j, fun h => absurd (hd j) h⟩) k :=
  PolyClass.ext ((esymm_append l m k).trans (polyRing_cauchy (d := d) (h2 := h2) g hg
    (fun i => ⟨esymm l i, fun h => absurd (hd i) h⟩)
    (fun j => ⟨esymm m j, fun h => absurd (hd j) h⟩) k).symm)

variable (A)

/-- Sums of line bundles over a projective space with cohomology `A[x]`, `x` of degree `d`.  A line
bundle counts with rank `r`: 1 in the complex theory, and 2 for complex line bundles seen as
oriented real bundles. -/
def splitBundles (d r : Nat) (hd : 0 < d) (h2 : d % 2 = 0 ∨ (2 : A) = 0) : BundleTheory.{0} where
  Base := Unit
  Map := fun _ _ => A
  Vect := fun _ => List A × Nat
  rank := fun E => r * E.1.length + E.2
  sum := fun E F => (E.1 ++ F.1, E.2 + F.2)
  triv := fun _ n => ([], n)
  pull := fun a E => (E.1.map (a * ·), E.2)
  rank_sum := fun E F => by
    rw [List.length_append, Nat.mul_add]
    omega
  rank_triv := fun _ n => by simp
  rank_pull := fun _ _ => by rw [List.length_map]
  pull_sum := fun _ _ _ => by rw [List.map_append]
  pull_triv := fun _ _ => rfl
  ring := fun _ => polyRing A d h2
  restrict := fun a n x => ⟨a ^ (n / d) * x.1, fun h => by rw [x.2 h, MulZeroClass.mul_zero]⟩
  restrict_add := fun _ _ _ _ => PolyClass.ext (_root_.mul_add _ _ _)
  restrict_mul := fun a p q x y => PolyClass.ext (by
    show a ^ ((p + q) / d) * (x.1 * y.1) = a ^ (p / d) * x.1 * (a ^ (q / d) * y.1)
    by_cases hp : d ∣ p
    · obtain ⟨c, rfl⟩ := hp
      rw [Nat.mul_add_div hd, Nat.mul_div_cancel_left _ hd, pow_add]
      ring
    · rw [x.2 hp]
      ring)
  restrict_one := fun a => PolyClass.ext (by
    show a ^ (0 / d) * 1 = 1
    rw [Nat.zero_div, pow_zero, _root_.one_mul])

/-- Sums of complex line bundles over ℂP^∞, with integral cohomology. -/
abbrev complexSplit : BundleTheory.{0} := splitBundles Int 2 1 (by decide) (Or.inl rfl)

/-- Sums of real line bundles over ℝP^∞, with mod 2 cohomology. -/
abbrev realSplit : BundleTheory.{0} := splitBundles (ZMod 2) 1 1 (by decide) (Or.inr rfl)

/-- Sums of complex line bundles over ℂP^∞ and trivial real line bundles, as oriented real
bundles. -/
abbrev orientedSplit : BundleTheory.{0} := splitBundles Int 2 2 (by decide) (Or.inl rfl)

/-- The Chern classes of sums of line bundles: `c_k` is the `k`th elementary symmetric function of
the first classes, times `x^k`. -/
def splitChern : ChernClassData complexSplit where
  chern := fun k {_} E => ⟨esymm E.1 k, fun h => absurd (Nat.dvd_mul_right 2 k) h⟩
  chern_zero := fun _ => PolyClass.ext (esymm_zero _)
  chern_vanishing := fun k {_} E h => PolyClass.ext (esymm_of_length_lt _ _ (by
    have h' : k > 1 * E.1.length + E.2 := h
    omega))
  chern_natural := fun k {_ _} (f : Int) E => PolyClass.ext (by
    show esymm (E.1.map (f * ·)) k = f ^ (2 * k / 2) * esymm E.1 k
    rw [Nat.mul_div_cancel_left k (by decide), esymm_map])
  chern_sum := fun k {_} E F =>
    esymm_cauchy (Or.inl rfl) (2 * ·) double_add (fun k => Nat.dvd_mul_right 2 k) E.1 F.1 k
  chern_trivial := fun _ _ _ h => PolyClass.ext (esymm_nil h)
  lineBase := ()
  line := ([1], 0)
  line_rank := rfl
  generator := ⟨1, fun h => absurd (Nat.dvd_mul_right 2 1) h⟩
  degree := ⟨Subtype.val, fun n => ⟨n, fun h => absurd (Nat.dvd_mul_right 2 1) h⟩,
    fun _ => rfl, fun _ => rfl⟩
  degree_add := fun _ _ => rfl
  degree_generator := rfl
  chern_line := PolyClass.ext (by decide)

/-- For every choice of Chern classes on these bundles, `c_1` of the line bundle of the
normalization is `x` or `-x`.  So `c_1 = 2x` is excluded. -/
theorem complexSplit_chern_line (C : ChernClassData complexSplit) :
    (C.chern 1 C.line : PolyClass Int 2 (2 * 1)).1 = 1 ∨
      (C.chern 1 C.line : PolyClass Int 2 (2 * 1)).1 = -1 := by
  let c : Int → (complexSplit.ring C.lineBase).carrier (2 * 1) :=
    fun n => (⟨n, fun h => absurd (Nat.dvd_mul_right 2 1) h⟩ : PolyClass Int 2 (2 * 1))
  have h := additive_int (fun n => C.degree (c n)) (fun m n => C.degree_add (c m) (c n))
    (C.chern 1 C.line : PolyClass Int 2 (2 * 1)).1
  have h1 : C.degree (c (C.chern 1 C.line : PolyClass Int 2 (2 * 1)).1) = 1 :=
    (_root_.congrArg C.degree C.chern_line).trans C.degree_generator
  exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ (h.symm.trans h1))

/-- For the sum of two hyperplane bundles, `c = 1 + 2x + x²`. -/
theorem splitChern_example :
    [0, 1, 2, 3].map (fun k => (splitChern.chern k (X := ()) (([1, 1] : List Int), 0)).1) =
      [1, 2, 1, 0] := by
  show [0, 1, 2, 3].map (fun k => esymm ([1, 1] : List Int) k) = [1, 2, 1, 0]
  simp [esymm]

/-- The Stiefel-Whitney classes of sums of real line bundles. -/
def splitStiefelWhitney : StiefelWhitneyData realSplit where
  char_two := fun _ _ x => PolyClass.ext (by
    show x.1 + x.1 = 0
    rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, MulZeroClass.zero_mul])
  sw := fun k {_} E => ⟨esymm E.1 k, fun h => absurd (Nat.one_dvd k) h⟩
  sw_zero := fun _ => PolyClass.ext (esymm_zero _)
  sw_vanishing := fun k {_} E h => PolyClass.ext (esymm_of_length_lt _ _ (by
    have h' : k > 1 * E.1.length + E.2 := h
    omega))
  sw_natural := fun k {_ _} (f : ZMod 2) E => PolyClass.ext (by
    show esymm (E.1.map (f * ·)) k = f ^ (k / 1) * esymm E.1 k
    rw [Nat.div_one, esymm_map])
  sw_sum := fun k {_} E F =>
    esymm_cauchy (Or.inr rfl) (fun k => k) (fun _ _ => rfl) Nat.one_dvd E.1 F.1 k
  sw_trivial := fun _ _ _ h => PolyClass.ext (esymm_nil h)
  lineBase := ()
  line := ([1], 0)
  line_rank := rfl
  generator := ⟨1, fun h => absurd (Nat.one_dvd 1) h⟩
  generator_ne_zero := fun h => absurd (congrArg Subtype.val h) (by decide : ¬ (1 : ZMod 2) = 0)
  eq_zero_or_generator := fun x =>
    ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) x.1).imp PolyClass.ext PolyClass.ext
  sw_line := PolyClass.ext (by decide)

/-- With coefficients `ℤ/2 × ℤ/2` there are no Stiefel-Whitney classes: H¹ has more than two
elements, so no class generates it. -/
theorem no_stiefelWhitney_klein : IsEmpty (StiefelWhitneyData
    (splitBundles (ZMod 2 × ZMod 2) 1 1 (by decide) (Or.inr rfl))) := ⟨fun W => by
  let c : ZMod 2 × ZMod 2 → PolyClass (ZMod 2 × ZMod 2) 1 1 :=
    fun a => ⟨a, fun h => absurd (Nat.one_dvd 1) h⟩
  have h : ∀ a, a ≠ 0 → c a = W.generator := fun a ha =>
    (W.eq_zero_or_generator (c a)).resolve_left fun h => ha (congrArg Subtype.val h)
  have h1 : c (1, 0) = c (0, 1) := (h _ (by decide)).trans (h _ (by decide)).symm
  exact absurd (congrArg Subtype.val h1) (by decide : ¬ ((1, 0) : ZMod 2 × ZMod 2) = (0, 1))⟩

/-- The value of the Euler class: the product of the first classes, or zero if there is a trivial
summand. -/
def splitEulerValue (E : List Int × Nat) : Int := if E.2 = 0 then E.1.prod else 0

theorem prod_map_mul_left (f : Int) (l : List Int) :
    (l.map (f * ·)).prod = f ^ l.length * l.prod := by
  rw [← esymm_length, List.length_map, esymm_map, esymm_length]

/-- The Euler classes of sums of complex line bundles and trivial real line bundles. -/
def splitEuler : EulerClassData orientedSplit where
  euler := fun {_} E => ⟨splitEulerValue E, fun h => if_neg fun h0 => h (by
    show 2 ∣ 2 * E.1.length + E.2
    rw [h0]
    exact Nat.dvd_mul_right 2 _)⟩
  euler_natural := fun {_ _} (f : Int) E =>
    PolyClass.ext ((polyRing_move (h2 := Or.inl rfl) _ _).trans (by
    show (if E.2 = 0 then (E.1.map (f * ·)).prod else 0) =
      f ^ ((2 * E.1.length + E.2) / 2) * (if E.2 = 0 then E.1.prod else 0)
    by_cases h : E.2 = 0
    · rw [if_pos h, if_pos h, h, Nat.add_zero, Nat.mul_div_cancel_left _ (by decide),
        prod_map_mul_left]
    · rw [if_neg h, if_neg h, MulZeroClass.mul_zero]))
  euler_sum := fun {_} E F => PolyClass.ext ((polyRing_move (h2 := Or.inl rfl) _ _).trans (by
    show (if E.2 + F.2 = 0 then (E.1 ++ F.1).prod else 0) =
      (if E.2 = 0 then E.1.prod else 0) * (if F.2 = 0 then F.1.prod else 0)
    by_cases h : E.2 = 0
    · by_cases h' : F.2 = 0
      · rw [if_pos h, if_pos h', if_pos (by omega), List.prod_append]
      · rw [if_neg h', if_neg (by omega), MulZeroClass.mul_zero]
    · rw [if_neg h, if_neg (by omega), MulZeroClass.zero_mul]))
  euler_trivial_zero := fun _ => PolyClass.ext ((polyRing_move (h2 := Or.inl rfl) _ _).trans rfl)
  euler_trivial_pos := fun _ _ h => PolyClass.ext (if_neg (Nat.pos_iff_ne_zero.1 h))
  euler_odd := fun {_} E h => PolyClass.ext (by
    have h' : (2 * E.1.length + E.2) % 2 = 1 := h
    show (if E.2 = 0 then E.1.prod else 0) + (if E.2 = 0 then E.1.prod else 0) = 0
    rw [if_neg (by omega), _root_.add_zero])

/-- The Pontryagin classes of these bundles: elementary symmetric functions of the squares of the
first classes. -/
def splitPontryagin : PontryaginClassData orientedSplit where
  pont := fun k {_} E => ⟨esymm (E.1.map (· ^ 2)) k,
    fun h => absurd ⟨2 * k, by omega⟩ h⟩
  pont_zero := fun _ => PolyClass.ext (esymm_zero _)
  pont_vanishing := fun k {_} E h => PolyClass.ext (esymm_of_length_lt _ _ (by
    have h' : 2 * k > 2 * E.1.length + E.2 := h
    rw [List.length_map]
    omega))
  pont_natural := fun k {_ _} (f : Int) E => PolyClass.ext (by
    show esymm ((E.1.map (f * ·)).map (· ^ 2)) k = f ^ (4 * k / 2) * esymm (E.1.map (· ^ 2)) k
    have h : (E.1.map (f * ·)).map (· ^ 2) = (E.1.map (· ^ 2)).map (f ^ 2 * ·) := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun a _ => mul_pow f a 2
    rw [h, esymm_map, ← pow_mul, show 4 * k / 2 = 2 * k by omega])
  pont_trivial := fun _ _ _ h => PolyClass.ext (esymm_nil h)
  pont_sum := fun k {_} E F => by
    have h := esymm_cauchy (A := Int) (d := 2) (Or.inl rfl) (4 * ·) four_mul_add
      (fun k => ⟨2 * k, by omega⟩) (E.1.map (· ^ 2)) (F.1.map (· ^ 2)) k
    have h' : (E.1 ++ F.1).map (· ^ 2) = E.1.map (· ^ 2) ++ F.1.map (· ^ 2) := List.map_append
    refine Eq.trans ?_ (congrArg (fun x => (polyRing Int 2 (Or.inl rfl)).add (4 * k) x x) h)
    exact PolyClass.ext (congrArg (fun l => esymm l k + esymm l k) h')

/-- For these bundles `e(E)² = p_n(E)`. -/
theorem splitEulerSquare : EulerSquare splitEuler splitPontryagin := by
  intro n X E h
  refine PolyClass.ext ((polyRing_move (h2 := Or.inl rfl) _ _).trans ?_)
  have h' : 2 * E.1.length + E.2 = 2 * n := h
  show (if E.2 = 0 then E.1.prod else 0) * (if E.2 = 0 then E.1.prod else 0) =
    esymm (E.1.map (· ^ 2)) n
  by_cases h0 : E.2 = 0
  · rw [if_pos h0, show n = (E.1.map (· ^ 2)).length by rw [List.length_map]; omega, esymm_length]
    generalize E.1 = l
    induction l with
    | nil => rfl
    | cons a l ih =>
        rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]
        ring
  · rw [if_neg h0, esymm_of_length_lt _ n (by rw [List.length_map]; omega), MulZeroClass.mul_zero]

end Split

/-! ## Chern Character (Trivial Case)

The Chern character ch : K(X) → H*(X; ℚ) is a ring homomorphism.
For trivial bundles it maps to rank.
-/

/-- The Chern character of the trivial rank-n bundle. The ch(trivial_n) = n
    in degree 0 and 0 in all higher degrees.
    We record just the degree-0 value. -/
noncomputable def chernCharacterTrivialDegreeZero (n : Nat) : Nat := n

/-- ch(trivial_0) = 0 in degree 0. -/
theorem chernCharacterTrivial_zero :
    chernCharacterTrivialDegreeZero 0 = 0 := by
  simp [chernCharacterTrivialDegreeZero]

/-- ch(trivial_1) = 1 in degree 0. -/
theorem chernCharacterTrivial_one :
    chernCharacterTrivialDegreeZero 1 = 1 := rfl

/-- ch is additive on trivial bundles. -/
theorem chernCharacterTrivial_add (m n : Nat) :
    chernCharacterTrivialDegreeZero (m + n) =
      chernCharacterTrivialDegreeZero m + chernCharacterTrivialDegreeZero n := rfl

end CharacteristicClasses
end ComputationalPaths
