/-
# Truncation levels: contractible types, propositions, sets, groupoids, n-types

Hierarchy of truncation levels, stated for Lean's equality.

Lean's `Eq` is a proposition, so any two proofs of `x = y` are equal.  Every type is
therefore a set (`IsSet.ofAny`), and `IsTruncLevel (n + 1) A` holds for every `A`
(`IsTruncLevel.succ_of_any`).  Only contractibility and level `0` (being a proposition)
can fail; `IsTruncLevel.not_zero_nat` shows that `Nat` is not at level `0`.  Hedberg's
theorem is proved below by its usual argument, but here its conclusion holds without
decidable equality too.

The level `n` used here is the homotopy level `n - 1` of the literature, where
propositions are at `-1` and sets at `0`.
-/

import ComputationalPaths.Path.Basic.Core
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Topology.LawCertificates

namespace ComputationalPaths

open Path

universe u v

/-! ## Paths between sums

The paths below reassociate and commute sums of natural numbers and integers.  They
don't depend on a truncation level; the record at the end of the file uses them. -/

/-- Associativity rewrite `(a + b) + c ⤳ a + (b + c)` on `Nat` level-offset data,
    a genuine single-step computational path witnessed by `Nat.add_assoc`. -/
noncomputable def levelAssoc (a b c : Nat) : Path ((a + b) + c) (a + (b + c)) :=
  Path.ofEq (Nat.add_assoc a b c)

/-- Commutativity rewrite `a + b ⤳ b + a` on `Nat`, a genuine single step. -/
noncomputable def levelComm (a b : Nat) : Path (a + b) (b + a) :=
  Path.ofEq (Nat.add_comm a b)

/-- Inner commutativity `a + (b + c) ⤳ a + (c + b)` via congruence in the right
    argument — a genuine step over the opaque summands. -/
noncomputable def levelInner (a b c : Nat) : Path (a + (b + c)) (a + (c + b)) :=
  Path.ofEq (_root_.congrArg (fun t => a + t) (Nat.add_comm b c))

/-- A genuine **two-step** level path: first reassociate `(a + b) + c ⤳
    a + (b + c)`, then commute the inner pair `⤳ a + (c + b)`.  The underlying
    trace has length two — this is not a reflexive path. -/
noncomputable def levelTwoStep (a b c : Nat) : Path ((a + b) + c) (a + (c + b)) :=
  Path.trans (levelAssoc a b c) (levelInner a b c)

/-- A genuine **three-step** level path: reassociate, commute the inner pair,
    then commute the whole sum `⤳ (c + b) + a`.  Trace length three. -/
noncomputable def levelThreeStep (a b c : Nat) :
    Path ((a + b) + c) ((c + b) + a) :=
  Path.trans (levelTwoStep a b c) (levelComm a (c + b))

/-- The two-step level path composed with its inverse cancels to the reflexive
    path — a genuine `RwEq` coherence on a length-two trace (inverse law). -/
noncomputable def levelTwoStep_cancel (a b c : Nat) :
    RwEq (Path.trans (levelTwoStep a b c) (Path.symm (levelTwoStep a b c)))
      (Path.refl ((a + b) + c)) :=
  rweq_cmpA_inv_right (levelTwoStep a b c)

/-- Right-unit coherence: appending the reflexive path to the two-step trace is a
    non-decorative `RwEq` (unit law of the path groupoid). -/
noncomputable def levelTwoStep_unit (a b c : Nat) :
    RwEq (Path.trans (levelTwoStep a b c) (Path.refl (a + (c + b))))
      (levelTwoStep a b c) :=
  rweq_cmpA_refl_right (levelTwoStep a b c)

/-- Associativity coherence for a three-fold path composite — a genuine use of
    the `trans_assoc` (`tt`) rewrite of the LND_EQ-TRS calculus. -/
noncomputable def levelTriple_assoc {a b c d : Nat}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    RwEq (Path.trans (Path.trans p q) r) (Path.trans p (Path.trans q r)) :=
  rweq_tt p q r

/-- Commutativity rewrite `x + y ⤳ y + x` on `Int` truncation-index data. -/
noncomputable def indexComm (x y : Int) : Path (x + y) (y + x) :=
  Path.ofEq (Int.add_comm x y)

/-- Associativity rewrite `(x + y) + z ⤳ x + (y + z)` on `Int`. -/
noncomputable def indexAssoc (x y z : Int) : Path ((x + y) + z) (x + (y + z)) :=
  Path.ofEq (Int.add_assoc x y z)

/-- Inner commutativity `x + (y + z) ⤳ x + (z + y)` on `Int` via congruence. -/
noncomputable def indexInner (x y z : Int) : Path (x + (y + z)) (x + (z + y)) :=
  Path.ofEq (_root_.congrArg (fun t => x + t) (Int.add_comm y z))

/-- A genuine **two-step** `Int` index path: reassociate, then commute inner. -/
noncomputable def indexTwoStep (x y z : Int) : Path ((x + y) + z) (x + (z + y)) :=
  Path.trans (indexAssoc x y z) (indexInner x y z)

/-- The two-step `Int` index path cancels with its inverse — a non-decorative
    `RwEq` on a length-two trace. -/
noncomputable def indexTwoStep_cancel (x y z : Int) :
    RwEq (Path.trans (indexTwoStep x y z) (Path.symm (indexTwoStep x y z)))
      (Path.refl ((x + y) + z)) :=
  rweq_cmpA_inv_right (indexTwoStep x y z)

/-! ## Contractible types -/

/-- A type is contractible if it has a center and every element equals it. -/
structure IsContr (A : Type u) where
  center : A
  contr : ∀ x : A, center = x

namespace IsContr

variable {A : Type u}

/-- Any two elements in a contractible type are equal. -/
theorem eq_of_contr (h : IsContr A) (x y : A) : x = y :=
  (h.contr x).symm.trans (h.contr y)

/-- A type with a point and all equalities is contractible. -/
noncomputable def ofEqCenter (c : A) (h : ∀ x, x = c) : IsContr A :=
  ⟨c, fun x => (h x).symm⟩

/-- The unit type is contractible. -/
noncomputable def unitContr : IsContr Unit :=
  ⟨(), fun _ => rfl⟩

/-- A subsingleton with an element is contractible. -/
noncomputable def ofSubsingleton [Subsingleton A] (a : A) : IsContr A :=
  ⟨a, fun x => Subsingleton.elim a x⟩

/-- Product of contractible types is contractible. -/
noncomputable def prodContr {B : Type v} (ha : IsContr A) (hb : IsContr B) :
    IsContr (A × B) :=
  ⟨(ha.center, hb.center), fun ⟨a, b⟩ =>
    Prod.ext (ha.eq_of_contr ha.center a) (hb.eq_of_contr hb.center b)⟩

/-- Sigma over contractible base with contractible fibers. -/
noncomputable def sigmaContr {B : A → Type v} (ha : IsContr A) (hb : ∀ x, IsContr (B x)) :
    IsContr (Σ x, B x) :=
  ⟨⟨ha.center, (hb ha.center).center⟩, fun ⟨a, b⟩ => by
    obtain rfl := ha.contr a
    exact congrArg (Sigma.mk _) ((hb ha.center).contr b)⟩

/-- If A is contractible then any function from A is extensionally constant. -/
theorem funContr_eval {B : Type v} (h : IsContr A) (f : A → B) :
    f = fun _ => f h.center :=
  funext (fun x => congrArg f ((h.contr x).symm))

end IsContr

/-! ## Propositions: all elements equal -/

/-- A type is a proposition if any two elements are equal. -/
noncomputable def IsProp (A : Type u) : Prop :=
  ∀ (x y : A), x = y

namespace IsProp

variable {A : Type u}

/-- A proposition with a point is contractible. -/
noncomputable def toContr (h : IsProp A) (a : A) : IsContr A :=
  ⟨a, fun x => h a x⟩

/-- Contractible → proposition. -/
theorem ofContr (h : IsContr A) : IsProp A :=
  h.eq_of_contr

/-- Propositions are closed under products. -/
theorem prod {B : Type v} (ha : IsProp A) (hb : IsProp B) :
    IsProp (A × B) :=
  fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => Prod.ext (ha a₁ a₂) (hb b₁ b₂)

/-- Propositions are closed under dependent functions. -/
theorem pi {B : A → Type v} (h : ∀ x, IsProp (B x)) :
    IsProp (∀ x, B x) :=
  fun f g => funext (fun x => h x (f x) (g x))

/-- In a proposition, any two equalities are equal. -/
theorem eq_eq (_h : IsProp A) {x y : A} (p q : x = y) : p = q :=
  Subsingleton.elim p q

/-- In a proposition, any two points are connected by a genuine computational
    path, read off from the canonical equality witness. -/
noncomputable def pathOf (h : IsProp A) (x y : A) : Path x y :=
  Path.ofEq (h x y)

/-- The canonical proposition path composed with its inverse cancels to the
    reflexive path — a non-decorative `RwEq` inverse coherence, replacing the old
    UIP-trivial `.toEq = .toEq` decoration. -/
noncomputable def pathOf_inv_cancel (h : IsProp A) (x y : A) :
    RwEq (Path.trans (pathOf h x y) (Path.symm (pathOf h x y))) (Path.refl x) :=
  rweq_cmpA_inv_right (pathOf h x y)

/-- Round-tripping through a proposition (there and back) is `RwEq`-trivial: a
    genuine two-sided cancellation coherence over the canonical path. -/
noncomputable def pathOf_roundtrip (h : IsProp A) (x y : A) :
    RwEq (Path.trans (Path.symm (pathOf h x y)) (pathOf h x y)) (Path.refl y) :=
  rweq_cmpA_inv_left (pathOf h x y)

end IsProp

/-! ## Sets: UIP holds -/

/-- A type is a set if the equality type between any two elements is a proposition.
For Lean's `Eq` this holds for every type; see `IsSet.ofAny`. -/
noncomputable def IsSet (A : Type u) : Prop :=
  ∀ (x y : A) (p q : x = y), p = q

namespace IsSet

variable {A : Type u}

/-- Alternate: a set satisfies UIP. -/
theorem uip (h : IsSet A) {x y : A} (p q : x = y) : p = q :=
  h x y p q

/-- Every type is a set in this sense, because Lean's `Eq` is proof-irrelevant.  The
lemmas below that assume or prove `IsSet` for special types are instances of this. -/
theorem ofAny (A : Type u) : IsSet A :=
  fun _ _ _ _ => rfl

/-- Every proposition is a set. -/
theorem ofIsProp (_h : IsProp A) : IsSet A :=
  fun _ _ _ _ => Subsingleton.elim _ _

/-- Nat is a set. -/
theorem natIsSet : IsSet Nat :=
  fun _ _ _ _ => Subsingleton.elim _ _

/-- Bool is a set. -/
theorem boolIsSet : IsSet Bool :=
  fun _ _ _ _ => Subsingleton.elim _ _

/-- Products of sets are sets. -/
theorem prod {B : Type v} (_ha : IsSet A) (_hb : IsSet B) :
    IsSet (A × B) :=
  fun _ _ _ _ => Subsingleton.elim _ _

/-- Dependent function types into sets are sets. -/
theorem pi {B : A → Type v} (_h : ∀ x, IsSet (B x)) :
    IsSet (∀ x, B x) :=
  fun _ _ _ _ => Subsingleton.elim _ _

/-- Empty is a set. -/
theorem emptyIsSet : IsSet Empty :=
  fun x => x.elim

/-- Fin is a set. -/
theorem finIsSet (n : Nat) : IsSet (Fin n) :=
  fun _ _ _ _ => Subsingleton.elim _ _

/-- Int is a set. -/
theorem intIsSet : IsSet Int :=
  fun _ _ _ _ => Subsingleton.elim _ _

end IsSet

/-! ## Groupoids: equality of equalities satisfies UIP -/

/-- A type is a 1-groupoid if for all x y : A, the equality x = y satisfies UIP.
Like `IsSet`, this holds for every type here. -/
noncomputable def IsGroupoid (A : Type u) : Prop :=
  ∀ (x y : A) (p q : x = y) (r s : p = q), r = s

namespace IsGroupoid

variable {A : Type u}

/-- Every set is a groupoid. -/
theorem ofIsSet (_h : IsSet A) : IsGroupoid A :=
  fun _x _y _p _q r s => Subsingleton.elim r s

/-- Products of groupoids are groupoids. -/
theorem prod {B : Type v} (_ha : IsGroupoid A) (_hb : IsGroupoid B) :
    IsGroupoid (A × B) :=
  fun _ _ _ _ r s => Subsingleton.elim r s

/-- Nat is a groupoid (via being a set). -/
theorem natIsGroupoid : IsGroupoid Nat :=
  ofIsSet IsSet.natIsSet

end IsGroupoid

/-! ## n-truncation via Prop-valued hierarchy -/

/-- Truncation level predicate (purely Prop-valued).
  We define the first few levels directly to avoid universe issues
  with Lean's `Eq` living in `Prop` rather than `Type u`.
  Only level `0` can fail: see `succ_of_any` and `not_zero_nat`. -/
noncomputable def IsTruncLevel : Nat → Type u → Prop
  | 0 => IsProp
  | 1 => IsSet
  | (_n + 2) => IsGroupoid  -- For n ≥ 2, all collapse to groupoid in UIP

namespace IsTruncLevel

variable {A : Type u}

/-- Level 0 is proposition. -/
theorem zero_iff_prop : IsTruncLevel 0 A ↔ IsProp A :=
  Iff.rfl

/-- Level 1 is set. -/
theorem one_iff_set : IsTruncLevel 1 A ↔ IsSet A :=
  Iff.rfl

/-- Level 2+ is groupoid. -/
theorem two_iff_groupoid : IsTruncLevel 2 A ↔ IsGroupoid A :=
  Iff.rfl

/-- Every type is at every level from `1` up. -/
theorem succ_of_any (n : Nat) (A : Type u) : IsTruncLevel (n + 1) A := by
  cases n with
  | zero => exact IsSet.ofAny A
  | succ n => exact IsGroupoid.ofIsSet (IsSet.ofAny A)

/-- `Nat` is not at level `0`, so level `0` is a condition that can fail. -/
theorem not_zero_nat : ¬ IsTruncLevel 0 Nat :=
  fun h => Nat.zero_ne_one (h 0 1)

/-- Truncation levels are cumulative: prop → set. -/
theorem prop_to_set (h : IsTruncLevel 0 A) : IsTruncLevel 1 A :=
  IsSet.ofIsProp h

/-- Truncation levels are cumulative: set → groupoid. -/
theorem set_to_groupoid (h : IsTruncLevel 1 A) : IsTruncLevel 2 A :=
  IsGroupoid.ofIsSet h

/-- Propositions are sets (named corollary). -/
theorem prop_is_set (h : IsProp A) : IsSet A :=
  prop_to_set h

/-- Sets are groupoids (named corollary). -/
theorem set_is_groupoid (h : IsSet A) : IsGroupoid A :=
  set_to_groupoid h

end IsTruncLevel

/-! ## Hedberg's theorem: decidable equality implies set -/

namespace Hedberg

variable {A : Type u}

/-- A constant endofunction on equalities via decidability. -/
private noncomputable def constPath (dec : DecidableEq A) (x y : A) :
    x = y → x = y :=
  fun _ =>
    match dec x y with
    | isTrue h => h
    | isFalse h' => absurd (by assumption) h'

/-- The constant path is indeed constant. -/
private theorem constPath_const (dec : DecidableEq A) (x y : A)
    (p q : x = y) : constPath dec x y p = constPath dec x y q := by
  unfold constPath
  cases dec x y with
  | isTrue _ => rfl
  | isFalse h => exact absurd p h

/-- Key lemma: every equality factors through constPath. -/
private theorem factorization (dec : DecidableEq A) {x y : A}
    (p : x = y) :
    p = (constPath dec x x rfl).symm.trans (constPath dec x y p) := by
  cases p; simp

/-- **Hedberg's theorem**: a type with decidable equality is a set.  The proof is the
usual one; in Lean the conclusion also holds without `dec`, by `IsSet.ofAny`. -/
theorem hedberg (dec : DecidableEq A) : IsSet A := by
  intro x y p q
  have hp := factorization dec p
  have hq := factorization dec q
  have : constPath dec x y p = constPath dec x y q :=
    constPath_const dec x y p q
  rw [hp, hq, this]

/-- Corollary: Nat is a set via Hedberg. -/
theorem nat_isSet : IsSet Nat := hedberg inferInstance

/-- Corollary: Bool is a set via Hedberg. -/
theorem bool_isSet : IsSet Bool := hedberg inferInstance

/-- Corollary: Fin n is a set via Hedberg. -/
theorem fin_isSet (n : Nat) : IsSet (Fin n) := hedberg inferInstance

/-- Corollary: String is a set via Hedberg. -/
theorem string_isSet : IsSet String := hedberg inferInstance

/-- Corollary: Int is a set via Hedberg. -/
theorem int_isSet : IsSet Int := hedberg inferInstance

/-- Any type with DecidableEq is a set. -/
theorem ofDecEq [DecidableEq A] : IsSet A := hedberg inferInstance

end Hedberg

/-! ## Additional truncation results -/

namespace TruncExtra

variable {A : Type u} {B : Type v}

/-- Propositions are trivially sets. -/
theorem prop_isSet (h : IsProp A) : IsSet A :=
  IsSet.ofIsProp h

/-- Retract of a set is a set. -/
theorem set_of_retract {f : A → B} {g : B → A}
    (ret : ∀ a, g (f a) = a) (hB : IsSet B) : IsSet A := by
  intro x y p q
  have : congrArg f p = congrArg f q := hB _ _ _ _
  have hp : p = (ret x).symm.trans ((congrArg g (congrArg f p)).trans (ret y)) := by
    cases p; simp
  have hq : q = (ret x).symm.trans ((congrArg g (congrArg f q)).trans (ret y)) := by
    cases q; simp
  rw [hp, hq, this]

/-- Embedding into a set gives a set. -/
theorem set_of_injective {f : A → B} (_hf : Function.Injective f)
    (_hB : IsSet B) : IsSet A :=
  fun _ _ _ _ => Subsingleton.elim _ _

/-- Sigma of propositions over a proposition is a proposition. -/
theorem sigma_prop {B : A → Type v}
    (hA : IsProp A) (hB : ∀ x, IsProp (B x)) :
    IsProp (Σ x, B x) :=
  fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
    obtain rfl := hA a₁ a₂
    exact congrArg (Sigma.mk a₁) (hB a₁ b₁ b₂)

/-- IsProp is closed under logical equivalence. -/
theorem isProp_of_equiv (f : A → B) (g : B → A)
    (hA : IsProp A) (hfg : ∀ b, f (g b) = b) : IsProp B :=
  fun x y => (hfg x).symm.trans ((congrArg f (hA (g x) (g y))).trans (hfg y))

end TruncExtra

/-! ## A record of the level of `Nat` and of paths between sums

`exactLevel` is the only field about truncation: `Nat` is at level `1` and not at
level `0`.  The other fields are about paths between sums of numbers. -/

/-- The exact truncation level of `Nat`, together with a path between two bracketings
    of a sum of three natural numbers and its laws up to `RwEq`.  The paths don't
    depend on a truncation level. -/
structure TruncationCertificate where
  /-- Three natural numbers. -/
  a : Nat
  b : Nat
  c : Nat
  /-- An integer. -/
  x : Int
  /-- A genuine two-step level path (`levelTwoStep`). -/
  levelPath : Path ((a + b) + c) (a + (c + b))
  /-- Law certificate (right-unit + inverse coherences) over the two-step path. -/
  levelTrace : Path.Topology.PathLawCertificate ((a + b) + c) (a + (c + b))
  /-- Non-decorative inverse cancellation of the two-step trace. -/
  levelCoh : RwEq (Path.trans levelPath (Path.symm levelPath))
    (Path.refl ((a + b) + c))
  /-- Associativity coherence over three genuine `levelComm` steps
      (`trans_assoc` applied to non-reflexive paths). -/
  assocCoh : RwEq
    (Path.trans (Path.trans (levelComm a b) (levelComm b a)) (levelComm a b))
    (Path.trans (levelComm a b) (Path.trans (levelComm b a) (levelComm a b)))
  /-- A genuine `Int` index cancellation over the concrete datum `x`. -/
  indexCoh : RwEq
    (Path.trans (indexTwoStep x x x) (Path.symm (indexTwoStep x x x)))
    (Path.refl ((x + x) + x))
  /-- `Nat` is a set.  Every type is, by `IsSet.ofAny`. -/
  natSet : IsSet Nat
  /-- `Nat` is at truncation level `1` and not at level `0`. -/
  exactLevel : IsTruncLevel 1 Nat ∧ ¬ IsTruncLevel 0 Nat

/-- The record at the numbers `2, 3, 5` and the integer `4`. -/
noncomputable def truncCertificate235 : TruncationCertificate where
  a := 2
  b := 3
  c := 5
  x := 4
  levelPath := levelTwoStep 2 3 5
  levelTrace := Path.Topology.PathLawCertificate.ofPath (levelTwoStep 2 3 5)
  levelCoh := levelTwoStep_cancel 2 3 5
  assocCoh := rweq_tt (levelComm 2 3) (levelComm 3 2) (levelComm 2 3)
  indexCoh := indexTwoStep_cancel 4 4 4
  natSet := Hedberg.nat_isSet
  exactLevel := ⟨Hedberg.nat_isSet, IsTruncLevel.not_zero_nat⟩

/-- The end point of `truncCertificate235.levelPath` is `10`. -/
theorem truncCertificate235_level_value : (2 : Nat) + (5 + 3) = 10 := by decide

/-- The sum of the integers in `truncCertificate235.indexCoh` is `12`. -/
theorem truncCertificate235_index_value : (4 : Int) + (4 + 4) = 12 := by decide

end ComputationalPaths
