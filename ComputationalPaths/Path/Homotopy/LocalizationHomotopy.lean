/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.HomologicalAlgebra
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Localization of Spaces

Localization at a set of primes, rationalization, p-completion, and Sullivan's arithmetic square.
For abelian groups these have their usual meaning: a group is local, rational or p-complete by a
condition on multiplication by integers, and the localization is the universal map to such a
group.

A `HomotopyType` is a type with a sequence of abelian groups.  The groups are recorded, not
computed from the type.  So a localization of a `HomotopyType` localizes the recorded groups, and
nothing relates its map on carriers to its maps on groups.

## Main results

- `isRational_iff_isSLocal_empty`: rational means local for the empty set of primes
- `intRationalization`: ℚ is the rationalization of ℤ
- `not_isRational_int`: ℤ is not rational, so the identity isn't its rationalization
- `isPComplete_of_killed`: a group killed by a power of p is p-complete
- `PCompletedGroup.eq_zero_of_rational`: the p-completion of a rational group is zero
- `trivial_of_rational_of_complete`, `trivial_of_isSLocal_of_complete`: a p-complete group is zero
  if it is rational, or local for a set of primes without p
- `not_isPComplete_rat`: ℚ is not p-complete for p > 0
- `FractalSquare`: Sullivan's arithmetic square, with an example for a type whose groups are zero
- `FractalSquarePullback.ext`: in a pullback square a point is determined by its rational and
  p-complete images
- `LocalizationRel.killed_iff`, `localizationRel_not_total`: related types have the same maps to
  local groups, so not all types are related

## References

- Sullivan, *Geometric Topology: Localization, Periodicity and Galois Symmetry*
- Bousfield and Kan, *Homotopy Limits, Completions and Localizations*
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace LocalizationHomotopy

universe u

/-! ## Abstract Groups -/

/-- A minimal abelian group structure. -/
structure AbelianGroup where
  carrier : Type u
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_zero : ∀ a, add a zero = a
  zero_add : ∀ a, add zero a = a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a

/-- The group in the form that Mathlib uses. -/
@[reducible] def AbelianGroup.toAddCommGroup (G : AbelianGroup.{u}) : AddCommGroup G.carrier :=
  let _ : Zero G.carrier := ⟨G.zero⟩
  let _ : Add G.carrier := ⟨G.add⟩
  let _ : Neg G.carrier := ⟨G.neg⟩
  { AddGroup.ofLeftAxioms G.add_assoc G.zero_add
      (fun a => (G.add_comm _ _).trans (G.add_neg a)) with
    add_comm := G.add_comm }

/-- An abelian group of Mathlib as an `AbelianGroup`. -/
@[reducible] def AbelianGroup.of (A : Type u) [AddCommGroup A] : AbelianGroup.{u} where
  carrier := A
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_zero := _root_.add_zero
  zero_add := _root_.zero_add
  add_assoc := _root_.add_assoc
  add_neg := add_neg_cancel
  add_comm := _root_.add_comm

/-- Multiplication by a natural number. -/
def AbelianGroup.mulBy (G : AbelianGroup.{u}) : Nat → G.carrier → G.carrier
  | 0, _ => G.zero
  | n + 1, x => G.add (G.mulBy n x) x

theorem AbelianGroup.mulBy_of {A : Type u} [AddCommGroup A] (n : Nat) (x : A) :
    (AbelianGroup.of A).mulBy n x = n • x := by
  induction n with
  | zero => exact (zero_nsmul x).symm
  | succ n ih => rw [succ_nsmul, ← ih]; rfl

theorem AbelianGroup.mulBy_eq (G : AbelianGroup.{u}) (n : Nat) (x : G.carrier) :
    G.mulBy n x = (letI := G.toAddCommGroup; n • x) :=
  letI := G.toAddCommGroup
  AbelianGroup.mulBy_of n x

theorem AbelianGroup.mulBy_mul (G : AbelianGroup.{u}) (m n : Nat) (x : G.carrier) :
    G.mulBy (m * n) x = G.mulBy m (G.mulBy n x) := by
  let _ := G.toAddCommGroup
  simp only [G.mulBy_eq]
  exact mul_nsmul' x m n

theorem AbelianGroup.mulBy_one (G : AbelianGroup.{u}) (x : G.carrier) : G.mulBy 1 x = x :=
  G.zero_add x

/-- A group homomorphism. -/
structure GroupHom (G H : AbelianGroup.{u}) where
  toFun : G.carrier → H.carrier
  map_zero : toFun G.zero = H.zero
  map_add : ∀ a b, toFun (G.add a b) = H.add (toFun a) (toFun b)

theorem GroupHom.map_mulBy {G H : AbelianGroup.{u}} (f : GroupHom G H) (n : Nat)
    (x : G.carrier) : f.toFun (G.mulBy n x) = H.mulBy n (f.toFun x) := by
  induction n with
  | zero => exact f.map_zero
  | succ n ih =>
    show f.toFun (G.add (G.mulBy n x) x) = H.add (H.mulBy n (f.toFun x)) (f.toFun x)
    rw [f.map_add, ih]

/-- The zero homomorphism. -/
def GroupHom.zero (G H : AbelianGroup.{u}) : GroupHom G H where
  toFun := fun _ => H.zero
  map_zero := rfl
  map_add := fun _ _ => (H.add_zero _).symm

/-- Composition of homomorphisms. -/
def GroupHom.comp {G H K : AbelianGroup.{u}} (g : GroupHom H K) (f : GroupHom G H) :
    GroupHom G K where
  toFun := g.toFun ∘ f.toFun
  map_zero := (_root_.congrArg g.toFun f.map_zero).trans g.map_zero
  map_add := fun a b => (_root_.congrArg g.toFun (f.map_add a b)).trans (g.map_add _ _)

/-- Identity homomorphism. -/
noncomputable def GroupHom.id (G : AbelianGroup.{u}) : GroupHom G G where
  toFun := _root_.id
  map_zero := rfl
  map_add := fun _ _ => rfl

/-- A group isomorphism. -/
structure GroupIso (G H : AbelianGroup.{u}) where
  forward : GroupHom G H
  inverse : GroupHom H G
  right_inv : ∀ y, forward.toFun (inverse.toFun y) = y
  left_inv : ∀ x, inverse.toFun (forward.toFun x) = x

/-- The identity isomorphism. -/
noncomputable def GroupIso.refl (G : AbelianGroup.{u}) : GroupIso G G where
  forward := GroupHom.id G
  inverse := GroupHom.id G
  right_inv := fun _ => rfl
  left_inv := fun _ => rfl

/-! ## Prime Sets -/

/-- A set of primes. -/
structure PrimeSet where
  mem : Nat → Prop

/-- The empty set of primes. -/
noncomputable def PrimeSet.empty : PrimeSet where
  mem := fun _ => False

/-- A singleton prime set. -/
noncomputable def PrimeSet.singleton (p : Nat) : PrimeSet where
  mem := fun q => q = p

/-! ## S-Localization of Groups -/

/-- A group is `S`-local if multiplication by every prime outside `S` is bijective. -/
def IsSLocal (S : PrimeSet) (G : AbelianGroup.{u}) : Prop :=
  ∀ q, Nat.Prime q → ¬ S.mem q → Function.Bijective (G.mulBy q)

/-- An S-local abelian group. -/
structure SLocalGroup (S : PrimeSet) extends AbelianGroup.{u} where
  /-- Multiplication by a prime outside `S` is bijective. -/
  isLocal : IsSLocal S toAbelianGroup

/-- The S-localization of an abelian group: the universal homomorphism to an S-local group. -/
structure LocalizedGroup (G : AbelianGroup.{u}) (S : PrimeSet) where
  localized : SLocalGroup.{u} S
  locMap : GroupHom G localized.toAbelianGroup
  universal : (H : SLocalGroup.{u} S) → GroupHom G H.toAbelianGroup →
    GroupHom localized.toAbelianGroup H.toAbelianGroup
  universal_comm : ∀ (H : SLocalGroup.{u} S) (f : GroupHom G H.toAbelianGroup)
    (x : G.carrier),
    (universal H f).toFun (locMap.toFun x) = f.toFun x
  universal_unique : ∀ (H : SLocalGroup.{u} S) (f : GroupHom G H.toAbelianGroup)
    (g : GroupHom localized.toAbelianGroup H.toAbelianGroup),
    (∀ x, g.toFun (locMap.toFun x) = f.toFun x) → ∀ y, g.toFun y = (universal H f).toFun y

/-- An `S`-local group is its own localization. -/
noncomputable def LocalizedGroup.self (G : AbelianGroup.{u}) (S : PrimeSet) (h : IsSLocal S G) :
    LocalizedGroup G S where
  localized := ⟨G, h⟩
  locMap := GroupHom.id G
  universal := fun _ f => f
  universal_comm := fun _ _ _ => rfl
  universal_unique := fun _ _ _ hg => hg

/-- A localization factorization preserves addition in two explicit stages:
the universal triangle first, followed by homomorphism compatibility. -/
noncomputable def LocalizedGroup.factorAddPath
    {G : AbelianGroup.{u}} {S : PrimeSet}
    (L : LocalizedGroup G S) (H : SLocalGroup.{u} S)
    (f : GroupHom G H.toAbelianGroup) (x y : G.carrier) :
    Path
      ((L.universal H f).toFun (L.locMap.toFun (G.add x y)))
      (H.add (f.toFun x) (f.toFun y)) :=
  Path.trans
    (Path.stepChain (L.universal_comm H f (G.add x y)))
    (Path.stepChain (f.map_add x y))

/-- The additive localization factorization is coherently invertible. -/
noncomputable def LocalizedGroup.factorAddCoherence
    {G : AbelianGroup.{u}} {S : PrimeSet}
    (L : LocalizedGroup G S) (H : SLocalGroup.{u} S)
    (f : GroupHom G H.toAbelianGroup) (x y : G.carrier) :
    RwEq
      (Path.trans (L.factorAddPath H f x y)
        (Path.symm (L.factorAddPath H f x y)))
      (Path.refl
        ((L.universal H f).toFun (L.locMap.toFun (G.add x y)))) :=
  rweq_cmpA_inv_right (L.factorAddPath H f x y)

/-! ## Rationalization -/

/-- A group is rational if it is uniquely divisible: multiplication by every positive integer is
bijective. -/
structure IsRational (G : AbelianGroup.{u}) : Prop where
  /-- Unique divisibility. -/
  bijective : ∀ n, 0 < n → Function.Bijective (G.mulBy n)

/-- Rational groups are the groups that are local for the empty set of primes. -/
theorem isRational_iff_isSLocal_empty (G : AbelianGroup.{u}) :
    IsRational G ↔ IsSLocal PrimeSet.empty G := by
  constructor
  · intro h q hq _
    exact h.bijective q hq.pos
  · intro h
    refine ⟨fun n => ?_⟩
    induction n using Nat.recOnMul with
    | zero => intro h0; exact absurd h0 (lt_irrefl 0)
    | one =>
      intro _
      have e : G.mulBy 1 = _root_.id := funext G.mulBy_one
      rw [e]
      exact Function.bijective_id
    | prime p hp => intro _; exact h p hp (fun h => h)
    | mul a b ha hb =>
      intro hab
      have e : G.mulBy (a * b) = G.mulBy a ∘ G.mulBy b := funext (G.mulBy_mul a b)
      rw [e]
      exact (ha (Nat.pos_of_mul_pos_right hab)).comp (hb (Nat.pos_of_mul_pos_left hab))

/-- The rationalization of an abelian group: the universal homomorphism to a rational group. -/
structure RationalizedGroup (G : AbelianGroup.{u}) where
  rationalized : AbelianGroup.{u}
  ratMap : GroupHom G rationalized
  /-- The target is rational. -/
  rational : IsRational rationalized
  /-- Homomorphisms to rational groups extend. -/
  universal : (H : AbelianGroup.{u}) → IsRational H → GroupHom G H → GroupHom rationalized H
  universal_comm : ∀ (H : AbelianGroup.{u}) (hH : IsRational H) (f : GroupHom G H)
    (x : G.carrier), (universal H hH f).toFun (ratMap.toFun x) = f.toFun x
  universal_unique : ∀ (H : AbelianGroup.{u}) (hH : IsRational H) (f : GroupHom G H)
    (g : GroupHom rationalized H), (∀ x, g.toFun (ratMap.toFun x) = f.toFun x) →
      ∀ y, g.toFun y = (universal H hH f).toFun y

/-- A rational group is its own rationalization. -/
noncomputable def RationalizedGroup.self (G : AbelianGroup.{u}) (h : IsRational G) :
    RationalizedGroup G where
  rationalized := G
  ratMap := GroupHom.id G
  rational := h
  universal := fun _ _ f => f
  universal_comm := fun _ _ _ _ => rfl
  universal_unique := fun _ _ _ _ hg => hg

/-- A group is rational if the map to its rationalization is bijective. -/
theorem isRational_self {G : AbelianGroup.{u}} (R : RationalizedGroup G)
    (h : Function.Bijective R.ratMap.toFun) : IsRational G := by
  refine ⟨fun n hn => ?_⟩
  have e : R.ratMap.toFun ∘ G.mulBy n = R.rationalized.mulBy n ∘ R.ratMap.toFun :=
    funext (R.ratMap.map_mulBy n)
  have hc := (R.rational.bijective n hn).comp h
  rw [← e] at hc
  exact (Function.Bijective.of_comp_iff' h _).1 hc

/-- The integers. -/
abbrev intGroup : AbelianGroup.{0} := AbelianGroup.of Int

/-- The rational numbers. -/
abbrev ratGroup : AbelianGroup.{0} := AbelianGroup.of Rat

/-- The integers are not rational: 1 is not divisible by 2. -/
theorem not_isRational_int : ¬ IsRational intGroup := by
  intro h
  obtain ⟨x, hx⟩ := (h.bijective 2 (by decide)).2 (1 : Int)
  have hx' : (2 : Nat) • (x : Int) = 1 := (AbelianGroup.mulBy_of 2 (x : Int)).symm.trans hx
  rw [nsmul_eq_mul] at hx'
  push_cast at hx'
  omega

theorem isRational_rat : IsRational ratGroup := by
  refine ⟨fun n hn => ?_⟩
  have hn' : (n : Rat) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have e : ratGroup.mulBy n = fun x : Rat => (n : Rat) * x :=
    funext fun x => (AbelianGroup.mulBy_of n (x : Rat)).trans (nsmul_eq_mul _ _)
  rw [e]
  exact ⟨fun a b h => mul_left_cancel₀ hn' h, fun b => ⟨b / n, mul_div_cancel₀ b hn'⟩⟩

section IntRationalization

variable {H : AbelianGroup.{0}} (hH : IsRational H) (f : GroupHom intGroup H)

/-- The extension of a homomorphism on the integers to `q = a / b`: the element whose multiple by
`b` is `f a`. -/
noncomputable def ratExtend (q : Rat) : H.carrier :=
  ((hH.bijective q.den q.den_pos).2 (f.toFun q.num)).choose

theorem ratExtend_spec (q : Rat) : H.mulBy q.den (ratExtend hH f q) = f.toFun q.num :=
  ((hH.bijective q.den q.den_pos).2 (f.toFun q.num)).choose_spec

/-- The value at `a / b` may be computed from any fraction. -/
theorem ratExtend_eq {q : Rat} {n : Nat} {m : Int} (hq : q * n = m) :
    H.mulBy n (ratExtend hH f q) = f.toFun m := by
  apply (hH.bijective q.den q.den_pos).1
  have hf : ∀ (k : Nat) (x : Int), H.mulBy k (f.toFun x) = f.toFun ((k : Int) * x) := by
    intro k x
    rw [← f.map_mulBy]
    exact _root_.congrArg f.toFun ((AbelianGroup.mulBy_of k (x : Int)).trans (nsmul_eq_mul _ _))
  rw [← H.mulBy_mul, Nat.mul_comm, H.mulBy_mul, ratExtend_spec, hf, hf]
  refine _root_.congrArg f.toFun ?_
  have h : (q.num : Rat) = q * q.den := (Rat.mul_den_eq_num q).symm
  have : ((n : Int) * q.num : Rat) = (q.den : Int) * m := by
    push_cast
    rw [h, ← hq]; ring
  exact_mod_cast this

/-- The extension is a homomorphism. -/
noncomputable def ratExtendHom : GroupHom ratGroup H where
  toFun := ratExtend hH f
  map_zero := by
    have h := ratExtend_eq hH f (q := 0) (n := 1) (m := 0) (by simp)
    rw [H.mulBy_one] at h
    exact h.trans f.map_zero
  map_add := by
    intro (a : Rat) (b : Rat)
    show ratExtend hH f (a + b) = H.add (ratExtend hH f a) (ratExtend hH f b)
    apply (hH.bijective (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)).1
    have ha := ratExtend_eq hH f (q := a) (n := a.den * b.den) (m := a.num * b.den) (by
      push_cast
      rw [← mul_assoc, Rat.mul_den_eq_num])
    have hb := ratExtend_eq hH f (q := b) (n := a.den * b.den) (m := b.num * a.den) (by
      push_cast
      rw [mul_comm (a.den : Rat), ← mul_assoc, Rat.mul_den_eq_num])
    have hab := ratExtend_eq hH f (q := a + b) (n := a.den * b.den)
      (m := a.num * b.den + b.num * a.den) (by
        push_cast
        have h₁ : a * (a.den : Rat) = a.num := Rat.mul_den_eq_num a
        have h₂ : b * (b.den : Rat) = b.num := Rat.mul_den_eq_num b
        rw [← h₁, ← h₂]; ring)
    rw [hab]
    have hadd : ∀ (n : Nat) (x y : H.carrier),
        H.mulBy n (H.add x y) = H.add (H.mulBy n x) (H.mulBy n y) := by
      intro n x y
      let _ := H.toAddCommGroup
      simp only [H.mulBy_eq]
      exact nsmul_add x y n
    rw [hadd, ha, hb]
    exact f.map_add _ _

end IntRationalization

/-- **The rationalization of ℤ is ℚ.** -/
noncomputable def intRationalization : RationalizedGroup intGroup where
  rationalized := ratGroup
  ratMap :=
    { toFun := fun n : Int => (n : Rat)
      map_zero := Int.cast_zero (R := Rat)
      map_add := fun a b => Int.cast_add (R := Rat) a b }
  rational := isRational_rat
  universal := fun _ hH f => ratExtendHom hH f
  universal_comm := fun H hH f (x : Int) => by
    have h := ratExtend_eq hH f (q := (x : Rat)) (n := 1) (m := x) (by simp)
    rw [H.mulBy_one] at h
    exact h
  universal_unique := fun H hH f g hg (y : Rat) => by
    apply (hH.bijective y.den y.den_pos).1
    refine Eq.trans ?_ (ratExtend_spec hH f y).symm
    rw [← g.map_mulBy, ← hg]
    refine _root_.congrArg g.toFun ?_
    refine (AbelianGroup.mulBy_of y.den (y : Rat)).trans ?_
    rw [nsmul_eq_mul, mul_comm]
    exact Rat.mul_den_eq_num y

/-! ## Space Localization -/

/-- A type with a sequence of abelian groups that play the role of its homotopy groups.  The groups
are recorded; nothing computes them from the carrier. -/
structure HomotopyType where
  carrier : Type u
  homotopyGroup : Nat → AbelianGroup.{u}

/-- An S-localization: a map of carriers and, on every recorded group, a localization.  Since the
groups are only recorded, the two are not related by a condition. -/
structure SpaceLocalization (X : HomotopyType.{u}) (S : PrimeSet) where
  localized : HomotopyType.{u}
  locMap : X.carrier → localized.carrier
  groupLocalization : (n : Nat) → LocalizedGroup (X.homotopyGroup n) S
  groups_agree : (n : Nat) →
    GroupIso (groupLocalization n).localized.toAbelianGroup (localized.homotopyGroup n)

/-- A rationalization: a map of carriers and a rationalization of every recorded group. -/
structure Rationalization (X : HomotopyType.{u}) where
  rationalized : HomotopyType.{u}
  ratMap : X.carrier → rationalized.carrier
  groupRationalization : (n : Nat) → RationalizedGroup (X.homotopyGroup n)
  groups_agree : (n : Nat) →
    GroupIso (groupRationalization n).rationalized (rationalized.homotopyGroup n)

/-! ## p-Completion -/

/-- A group is `p`-complete if it is separated and complete for the topology given by the subgroups
`pⁿG`: only zero is divisible by all powers of `p`, and a sequence whose `n`-th step is a
multiple of `pⁿ` has a limit. -/
structure IsPComplete (p : Nat) (G : AbelianGroup.{u}) : Prop where
  /-- Only zero is divisible by all powers of `p`. -/
  separated : ∀ x, (∀ n, ∃ y, G.mulBy (p ^ n) y = x) → x = G.zero
  /-- Cauchy sequences converge. -/
  complete : ∀ s : Nat → G.carrier, (∀ n, ∃ y, s (n + 1) = G.add (s n) (G.mulBy (p ^ n) y)) →
    ∃ x, ∀ n, ∃ y, x = G.add (s n) (G.mulBy (p ^ n) y)

/-- A group with one element is `p`-complete. -/
theorem isPComplete_of_trivial (p : Nat) (G : AbelianGroup.{u}) (h : ∀ x : G.carrier, x = G.zero) :
    IsPComplete p G :=
  ⟨fun x _ => h x, fun _ _ => ⟨G.zero, fun _ => ⟨G.zero, (h _).symm⟩⟩⟩

/-- A group that is killed by a power of `p` is `p`-complete. -/
theorem isPComplete_of_killed (p k : Nat) (G : AbelianGroup.{u})
    (h : ∀ x : G.carrier, G.mulBy (p ^ k) x = G.zero) : IsPComplete p G := by
  let _ := G.toAddCommGroup
  have h' : ∀ x : G.carrier, p ^ k • x = 0 := fun x => (G.mulBy_eq _ x).symm.trans (h x)
  constructor
  · intro x hx
    obtain ⟨y, hy⟩ := hx k
    exact hy.symm.trans (h y)
  · intro s hs
    have step : ∀ n d, ∃ y : G.carrier, s (n + d) = s n + p ^ n • y := by
      intro n d
      induction d with
      | zero => exact ⟨0, by simp⟩
      | succ d ih =>
        obtain ⟨y, hy⟩ := ih
        obtain ⟨z, hz⟩ := hs (n + d)
        have hz' : s (n + d + 1) = s (n + d) + p ^ (n + d) • z :=
          hz.trans (_root_.congrArg (G.add _) (G.mulBy_eq _ z))
        refine ⟨y + p ^ d • z, ?_⟩
        show s (n + d + 1) = _
        rw [hz', hy, smul_add, smul_smul, ← pow_add, add_assoc]
    refine ⟨s k, fun n => ?_⟩
    have goal : ∃ y : G.carrier, s k = s n + p ^ n • y := by
      rcases Nat.le_total n k with hn | hn
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
        exact step n d
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
        obtain ⟨y, hy⟩ := step k d
        exact ⟨0, by rw [hy, h', smul_zero, add_zero, add_zero]⟩
    obtain ⟨y, hy⟩ := goal
    exact ⟨y, hy.trans (_root_.congrArg (G.add _) (G.mulBy_eq _ y).symm)⟩

/-- Every group is 0-complete, because `0ⁿG` is zero for `n > 0`. -/
theorem isPComplete_zero (G : AbelianGroup.{u}) : IsPComplete 0 G :=
  isPComplete_of_killed 0 1 G fun _ => rfl

/-- If multiplication by `p` is surjective, so is multiplication by every power of `p`. -/
theorem AbelianGroup.mulBy_pow_surjective {p : Nat} {G : AbelianGroup.{u}}
    (h : Function.Surjective (G.mulBy p)) : ∀ n, Function.Surjective (G.mulBy (p ^ n))
  | 0 => fun x => ⟨x, G.mulBy_one x⟩
  | n + 1 => fun x => by
    obtain ⟨y, hy⟩ := h x
    obtain ⟨z, hz⟩ := AbelianGroup.mulBy_pow_surjective h n y
    exact ⟨z, by rw [Nat.pow_succ', G.mulBy_mul, hz, hy]⟩

/-- A homomorphism from a group in which every element is divisible by `p` to a `p`-complete group
is zero. -/
theorem GroupHom.eq_zero_of_divisible {p : Nat} {G H : AbelianGroup.{u}} (f : GroupHom G H)
    (hG : Function.Surjective (G.mulBy p)) (hH : IsPComplete p H) (x : G.carrier) :
    f.toFun x = H.zero :=
  hH.separated _ fun n => by
    obtain ⟨y, hy⟩ := AbelianGroup.mulBy_pow_surjective hG n x
    exact ⟨f.toFun y, by rw [← f.map_mulBy, hy]⟩

/-- A rational group that is `p`-complete is zero.  For `p = 0` this fails, since every group is
0-complete (`isPComplete_zero`), also ℚ. -/
theorem trivial_of_rational_of_complete {p : Nat} (hp : 0 < p) {G : AbelianGroup.{u}}
    (h : IsRational G) (hc : IsPComplete p G) (x : G.carrier) : x = G.zero :=
  (GroupHom.id G).eq_zero_of_divisible (h.bijective p hp).2 hc x

/-- A `p`-complete group that is local for a set of primes without `p` is zero.  In particular a
group can't be both `q`-local and `p`-complete for two different primes unless it is zero. -/
theorem trivial_of_isSLocal_of_complete {p : Nat} (hp : Nat.Prime p) {S : PrimeSet}
    (hS : ¬ S.mem p) {G : AbelianGroup.{u}} (h : IsSLocal S G) (hc : IsPComplete p G)
    (x : G.carrier) : x = G.zero :=
  (GroupHom.id G).eq_zero_of_divisible (h p hp hS).2 hc x

/-- The rational numbers are not `p`-complete for any `p > 0`, prime or not. -/
theorem not_isPComplete_rat {p : Nat} (hp : 0 < p) : ¬ IsPComplete p ratGroup := fun h =>
  one_ne_zero (α := Rat) (trivial_of_rational_of_complete hp isRational_rat h (1 : Rat))

/-- The p-completion of an abelian group: the universal homomorphism to a `p`-complete group.  It
is the inverse limit of the quotients `G/pⁿG`. -/
structure PCompletedGroup (G : AbelianGroup.{u}) (p : Nat) where
  completed : AbelianGroup.{u}
  complMap : GroupHom G completed
  /-- The target is `p`-complete. -/
  complete : IsPComplete p completed
  /-- Homomorphisms to `p`-complete groups extend. -/
  universal : (H : AbelianGroup.{u}) → IsPComplete p H → GroupHom G H → GroupHom completed H
  universal_comm : ∀ (H : AbelianGroup.{u}) (hH : IsPComplete p H) (f : GroupHom G H)
    (x : G.carrier), (universal H hH f).toFun (complMap.toFun x) = f.toFun x
  universal_unique : ∀ (H : AbelianGroup.{u}) (hH : IsPComplete p H) (f : GroupHom G H)
    (g : GroupHom completed H), (∀ x, g.toFun (complMap.toFun x) = f.toFun x) →
      ∀ y, g.toFun y = (universal H hH f).toFun y

/-- The `p`-completion of a rational group is zero. -/
theorem PCompletedGroup.eq_zero_of_rational {p : Nat} (hp : 0 < p) {G : AbelianGroup.{u}}
    (C : PCompletedGroup G p) (h : IsRational G) (y : C.completed.carrier) :
    y = C.completed.zero := by
  have hz := C.universal_unique _ C.complete (GroupHom.zero _ _)
  have hf := C.complMap.eq_zero_of_divisible (h.bijective p hp).2 C.complete
  exact (hz (GroupHom.id _) hf y).trans (hz (GroupHom.zero _ _) (fun _ => rfl) y).symm

/-- A `p`-complete group is its own completion. -/
noncomputable def PCompletedGroup.self (G : AbelianGroup.{u}) (p : Nat) (h : IsPComplete p G) :
    PCompletedGroup G p where
  completed := G
  complMap := GroupHom.id G
  complete := h
  universal := fun _ _ f => f
  universal_comm := fun _ _ _ _ => rfl
  universal_unique := fun _ _ _ _ hg => hg

/-- A p-completion: a map of carriers and a completion of every recorded group.  For a simply
connected space with finitely generated homotopy groups these are the groups of the usual
completion. -/
structure PCompletion (X : HomotopyType.{u}) (p : Nat) where
  completed : HomotopyType.{u}
  complMap : X.carrier → completed.carrier
  groupCompletion : (n : Nat) → PCompletedGroup (X.homotopyGroup n) p
  groups_agree : (n : Nat) →
    GroupIso (groupCompletion n).completed (completed.homotopyGroup n)

/-! ## Sullivan's Arithmetic Square -/

/-- The product of a family of groups over all primes. -/
def primeProduct (G : (p : Nat) → Nat.Prime p → AbelianGroup.{u}) : AbelianGroup.{u} where
  carrier := (p : Nat) → (hp : Nat.Prime p) → (G p hp).carrier
  zero := fun p hp => (G p hp).zero
  add := fun x y p hp => (G p hp).add (x p hp) (y p hp)
  neg := fun x p hp => (G p hp).neg (x p hp)
  add_zero := fun x => funext fun p => funext fun hp => (G p hp).add_zero (x p hp)
  zero_add := fun x => funext fun p => funext fun hp => (G p hp).zero_add (x p hp)
  add_assoc := fun x y z => funext fun p => funext fun hp =>
    (G p hp).add_assoc (x p hp) (y p hp) (z p hp)
  add_neg := fun x => funext fun p => funext fun hp => (G p hp).add_neg (x p hp)
  add_comm := fun x y => funext fun p => funext fun hp => (G p hp).add_comm (x p hp) (y p hp)

/-- The arithmetic square: `X` maps to its rationalization and to its completions at all primes,
and both map to the rationalization of the product of the completions.  As for the other
constructions in this file, the maps are maps of carriers, and nothing relates them to the
groups. -/
structure FractalSquare (X : HomotopyType.{u}) where
  rational : Rationalization X
  pComplete : (p : Nat) → Nat.Prime p → PCompletion X p
  rationalOfProduct : HomotopyType.{u}
  /-- The rationalizations of the products of the completed groups. -/
  productRationalization : (n : Nat) →
    RationalizedGroup (primeProduct fun p hp => (pComplete p hp).completed.homotopyGroup n)
  /-- They are the groups of the common target. -/
  product_groups_agree : (n : Nat) →
    GroupIso (productRationalization n).rationalized (rationalOfProduct.homotopyGroup n)
  /-- The map from the rationalization. -/
  fromRational : rational.rationalized.carrier → rationalOfProduct.carrier
  /-- The map from the product of the completions. -/
  fromProduct : ((p : Nat) → (hp : Nat.Prime p) → (pComplete p hp).completed.carrier) →
    rationalOfProduct.carrier
  /-- The square commutes. -/
  commutes : ∀ x, fromRational (rational.ratMap x) =
    fromProduct fun p hp => (pComplete p hp).complMap x

/-- The pullback property for the carriers: a rational point and a family of `p`-complete points
with the same image come from exactly one point of `X`.  Sullivan's theorem says that the square
of a nilpotent space is a pullback up to homotopy; here the pullback is that of sets. -/
structure FractalSquarePullback (X : HomotopyType.{u}) (sq : FractalSquare X) where
  /-- The point of `X` given by a compatible pair. -/
  reconstruct : (r : sq.rational.rationalized.carrier) →
    (c : (p : Nat) → (hp : Nat.Prime p) → (sq.pComplete p hp).completed.carrier) →
    sq.fromRational r = sq.fromProduct c → X.carrier
  /-- Its rational image. -/
  rational_reconstruct : ∀ r c h, sq.rational.ratMap (reconstruct r c h) = r
  /-- Its `p`-complete images. -/
  complete_reconstruct : ∀ r c h p hp,
    (sq.pComplete p hp).complMap (reconstruct r c h) = c p hp
  /-- A point is reconstructed from its own images. -/
  reconstruct_id : ∀ x, reconstruct (sq.rational.ratMap x)
    (fun p hp => (sq.pComplete p hp).complMap x) (sq.commutes x) = x

/-- In a pullback square a point is determined by its rational and `p`-complete images. -/
theorem FractalSquarePullback.ext {X : HomotopyType.{u}} {sq : FractalSquare X}
    (P : FractalSquarePullback X sq) {x y : X.carrier}
    (h₀ : sq.rational.ratMap x = sq.rational.ratMap y)
    (h : ∀ p hp, (sq.pComplete p hp).complMap x = (sq.pComplete p hp).complMap y) : x = y := by
  rw [← P.reconstruct_id x, ← P.reconstruct_id y]
  have hc : (fun p hp => (sq.pComplete p hp).complMap x) =
      fun p hp => (sq.pComplete p hp).complMap y := funext fun p => funext fun hp => h p hp
  congr 1

/-- The arithmetic square of a type whose groups are zero.  The rational corner and the completions
are the type itself, and the common target is the set of families of points over the primes. -/
noncomputable def FractalSquare.ofTrivialGroups (X : HomotopyType.{u})
    (hX : ∀ n, ∀ x : (X.homotopyGroup n).carrier, x = (X.homotopyGroup n).zero) :
    FractalSquare X where
  rational :=
    { rationalized := X
      ratMap := fun x => x
      groupRationalization := fun n => RationalizedGroup.self _
        ⟨fun _ _ => ⟨fun a b _ => (hX n a).trans (hX n b).symm,
          fun b => ⟨b, (hX n _).trans (hX n b).symm⟩⟩⟩
      groups_agree := fun n => GroupIso.refl (X.homotopyGroup n) }
  pComplete := fun p _ =>
    { completed := X
      complMap := fun x => x
      groupCompletion := fun n => PCompletedGroup.self _ p (isPComplete_of_trivial p _ (hX n))
      groups_agree := fun n => GroupIso.refl (X.homotopyGroup n) }
  rationalOfProduct :=
    { carrier := (p : Nat) → Nat.Prime p → X.carrier
      homotopyGroup := fun n => primeProduct fun _ _ => X.homotopyGroup n }
  productRationalization := fun n => RationalizedGroup.self _
    ⟨fun _ _ => ⟨fun a b _ => funext fun p => funext fun hp =>
        (hX n (a p hp)).trans (hX n (b p hp)).symm,
      fun b => ⟨b, funext fun p => funext fun hp => (hX n _).trans (hX n (b p hp)).symm⟩⟩⟩
  product_groups_agree := fun _ => GroupIso.refl _
  fromRational := fun x _ _ => x
  fromProduct := fun c => c
  commutes := fun _ => rfl

/-- That square is a pullback. -/
noncomputable def FractalSquarePullback.ofTrivialGroups (X : HomotopyType.{u})
    (hX : ∀ n, ∀ x : (X.homotopyGroup n).carrier, x = (X.homotopyGroup n).zero) :
    FractalSquarePullback X (FractalSquare.ofTrivialGroups X hX) where
  reconstruct := fun r _ _ => r
  rational_reconstruct := fun _ _ _ => rfl
  complete_reconstruct := fun _ _ h p hp => congrFun (congrFun h p) hp
  reconstruct_id := fun _ => rfl

/-! ## Localization Relation -/

/-- The equivalence relation generated by passing to a localization. -/
inductive LocalizationRel (S : PrimeSet) :
    HomotopyType.{u} → HomotopyType.{u} → Prop where
  | refl : ∀ X, LocalizationRel S X X
  | localize : ∀ {X} (L : SpaceLocalization X S), LocalizationRel S X L.localized
  | symm : ∀ {X Y}, LocalizationRel S X Y → LocalizationRel S Y X
  | trans : ∀ {X Y Z},
      LocalizationRel S X Y → LocalizationRel S Y Z → LocalizationRel S X Z

/-- Localization is an equivalence relation. -/
theorem localizationRel_equiv (S : PrimeSet) :
    Equivalence (LocalizationRel.{u} S) where
  refl := LocalizationRel.refl
  symm := LocalizationRel.symm
  trans := LocalizationRel.trans

/-- For the set of all primes every group is local. -/
theorem isSLocal_all (G : AbelianGroup.{u}) : IsSLocal (PrimeSet.mk fun _ => True) G :=
  fun _ _ h => absurd trivial h

/-- The identity is a localization if all the recorded groups are local. -/
noncomputable def SpaceLocalization.self (X : HomotopyType.{u}) (S : PrimeSet)
    (h : ∀ n, IsSLocal S (X.homotopyGroup n)) : SpaceLocalization X S where
  localized := X
  locMap := fun x => x
  groupLocalization := fun n => LocalizedGroup.self _ S (h n)
  groups_agree := fun n => GroupIso.refl (X.homotopyGroup n)

/-- Localizing at all primes changes nothing: the identity is the localization. -/
theorem trivialLocalization (X : HomotopyType.{u}) :
    LocalizationRel (PrimeSet.mk (fun _ => True)) X X :=
  LocalizationRel.localize (SpaceLocalization.self X _ fun _ => isSLocal_all _)

/-- All homomorphisms from the `n`-th group to `S`-local groups are zero. -/
def Killed (S : PrimeSet) (X : HomotopyType.{u}) (n : Nat) : Prop :=
  ∀ (H : SLocalGroup.{u} S) (f : GroupHom (X.homotopyGroup n) H.toAbelianGroup) x,
    f.toFun x = H.zero

/-- Related types have the same groups up to localization; in particular the localization of the
`n`-th group is zero for both or for neither. -/
theorem LocalizationRel.killed_iff {S : PrimeSet} {X Y : HomotopyType.{u}}
    (h : LocalizationRel S X Y) (n : Nat) : Killed S X n ↔ Killed S Y n := by
  induction h with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | localize L =>
    constructor
    · intro hX H f y
      let g := f.comp (L.groups_agree n).forward
      have h₀ : ∀ z, g.toFun z = ((L.groupLocalization n).universal H
          (GroupHom.zero _ _)).toFun z :=
        (L.groupLocalization n).universal_unique H (GroupHom.zero _ _) g
          fun x => hX H (g.comp (L.groupLocalization n).locMap) x
      have h₁ := (L.groupLocalization n).universal_unique H (GroupHom.zero _ _)
        (GroupHom.zero _ _) (fun _ => rfl)
      have h₂ := (h₀ ((L.groups_agree n).inverse.toFun y)).trans (h₁ _).symm
      have e : g.toFun ((L.groups_agree n).inverse.toFun y) = f.toFun y :=
        _root_.congrArg f.toFun ((L.groups_agree n).right_inv y)
      exact e.symm.trans h₂
    · intro hY H f x
      rw [← (L.groupLocalization n).universal_comm H f x]
      have h₀ := hY H (((L.groupLocalization n).universal H f).comp (L.groups_agree n).inverse)
        ((L.groups_agree n).forward.toFun ((L.groupLocalization n).locMap.toFun x))
      refine Eq.trans (_root_.congrArg ((L.groupLocalization n).universal H f).toFun ?_) h₀
      exact ((L.groups_agree n).left_inv _).symm

/-- Not all types are related: one with a group ℚ and one with only trivial groups stay apart,
whatever the set of primes. -/
theorem localizationRel_not_total (S : PrimeSet) :
    ∃ X Y : HomotopyType.{0}, ¬ LocalizationRel S X Y := by
  refine ⟨⟨Unit, fun _ => ratGroup⟩, ⟨Unit, fun _ => AbelianGroup.of PUnit⟩, fun h => ?_⟩
  have hY : Killed S ⟨Unit, fun _ => AbelianGroup.of PUnit.{1}⟩ 1 := fun _ f _ => f.map_zero
  have hX := (h.killed_iff 1).2 hY
    ⟨ratGroup, fun q hq _ => isRational_rat.bijective q hq.pos⟩ (GroupHom.id _) (1 : Rat)
  exact one_ne_zero (α := Rat) hX

end LocalizationHomotopy
end Homotopy
end Path

end ComputationalPaths
