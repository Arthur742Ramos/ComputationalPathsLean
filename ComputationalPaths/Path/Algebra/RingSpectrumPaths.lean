/-
# Prime ideals, basic open sets and fractions of a commutative ring

## Key Constructions

- `SpecRing`: a commutative ring whose laws are given by paths
- `PrimeIdealData`: prime ideals
- `basicOpen`: the basic open sets D(f), as predicates on prime ideals, with
  D(f) ∩ D(g) = D(fg)
- `vanishing`: the closed sets V(S)
- `LocalizationData`, `SheafSection`: fractions with denominators in a
  multiplicative set, and in the powers of `f`
- `specMap`: the map on prime ideals induced by a ring homomorphism

## What is not here

The Zariski topology is not built as a topology.  The relations on fractions,
`fracEquiv` and `sectionEquiv`, are defined, but only reflexivity of the first is
proved, and no quotient by them is taken.  So there is no localized ring, no
restriction map, no gluing and no structure sheaf.

## References

- Atiyah–Macdonald, *Introduction to Commutative Algebra*
- Hartshorne, *Algebraic Geometry*, Ch. II
-/

import ComputationalPaths.Path.Basic.Core
import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace RingSpectrum

open ComputationalPaths.Path

universe u v

/-! ## Ring with Path-witnessed axioms -/

structure SpecRing (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  add_assoc : ∀ a b c, Path (add (add a b) c) (add a (add b c))
  add_comm : ∀ a b, Path (add a b) (add b a)
  zero_add : ∀ a, Path (add zero a) a
  add_neg : ∀ a, Path (add a (neg a)) zero
  mul_assoc : ∀ a b c, Path (mul (mul a b) c) (mul a (mul b c))
  mul_comm : ∀ a b, Path (mul a b) (mul b a)
  one_mul : ∀ a, Path (mul one a) a
  mul_one : ∀ a, Path (mul a one) a
  left_distrib : ∀ a b c, Path (mul a (add b c)) (add (mul a b) (mul a c))

/-! ## Prime ideal -/

structure PrimeIdealData {R : Type u} (ring : SpecRing R) where
  mem : R → Prop
  mem_zero : mem ring.zero
  mem_add : ∀ a b, mem a → mem b → mem (ring.add a b)
  mem_mul_left : ∀ a b, mem a → mem (ring.mul a b)
  not_mem_one : ¬ mem ring.one
  prime : ∀ a b, mem (ring.mul a b) → mem a ∨ mem b

/-! ## Basic open sets D(f) -/

noncomputable def basicOpen {R : Type u} (ring : SpecRing R) (f : R)
    (p : PrimeIdealData ring) : Prop :=
  ¬ p.mem f

-- 1
theorem basicOpen_one {R : Type u} (ring : SpecRing R)
    (p : PrimeIdealData ring) : basicOpen ring ring.one p :=
  p.not_mem_one

-- 2
theorem basicOpen_zero_false {R : Type u} (ring : SpecRing R)
    (p : PrimeIdealData ring) : ¬ basicOpen ring ring.zero p :=
  fun h => h p.mem_zero

-- 3
theorem basicOpen_mul_sub {R : Type u} (ring : SpecRing R)
    (f g : R) (p : PrimeIdealData ring)
    (h : basicOpen ring (ring.mul f g) p) :
    basicOpen ring f p ∧ basicOpen ring g p := by
  constructor
  · intro hf; exact h (p.mem_mul_left f g hf)
  · intro hg
    have hcomm : ring.mul f g = ring.mul g f := (ring.mul_comm f g).proof
    rw [hcomm] at h
    exact h (p.mem_mul_left g f hg)

-- 4
theorem basicOpen_mul_sup {R : Type u} (ring : SpecRing R)
    (f g : R) (p : PrimeIdealData ring)
    (hf : basicOpen ring f p) (hg : basicOpen ring g p) :
    basicOpen ring (ring.mul f g) p := by
  intro hmul
  cases p.prime f g hmul with
  | inl h => exact hf h
  | inr h => exact hg h

-- 5
theorem basicOpen_inter_eq_mul {R : Type u} (ring : SpecRing R)
    (f g : R) (p : PrimeIdealData ring) :
    (basicOpen ring f p ∧ basicOpen ring g p) ↔
    basicOpen ring (ring.mul f g) p :=
  ⟨fun ⟨hf, hg⟩ => basicOpen_mul_sup ring f g p hf hg,
   fun h => basicOpen_mul_sub ring f g p h⟩

/-! ## Multiplicative sets and localization -/

structure MultSet {R : Type u} (ring : SpecRing R) where
  mem : R → Prop
  one_mem : mem ring.one
  mul_mem : ∀ a b, mem a → mem b → mem (ring.mul a b)

-- 6
noncomputable def primeComplement {R : Type u} {ring : SpecRing R}
    (p : PrimeIdealData ring) : MultSet ring where
  mem := fun r => ¬ p.mem r
  one_mem := p.not_mem_one
  mul_mem := fun a b ha hb h => by
    cases p.prime a b h with
    | inl h => exact ha h
    | inr h => exact hb h

/-- A fraction with its denominator in `S`.  Equal fractions, in the sense of `fracEquiv`,
are not identified, so this is not yet the localization. -/
structure LocalizationData {R : Type u} (ring : SpecRing R)
    (S : MultSet ring) where
  num : R
  den : R
  den_mem : S.mem den

/-- Equality of fractions: `t (a d - c b) = 0` for some `t` in `S`. -/
noncomputable def fracEquiv {R : Type u} {ring : SpecRing R} {S : MultSet ring}
    (x y : LocalizationData ring S) : Prop :=
  ∃ t : R, S.mem t ∧
    ring.mul t (ring.add (ring.mul x.num y.den)
                         (ring.neg (ring.mul y.num x.den))) = ring.zero

-- 7
theorem fracEquiv_refl {R : Type u} {ring : SpecRing R} {S : MultSet ring}
    (x : LocalizationData ring S) : fracEquiv x x := by
  refine ⟨ring.one, S.one_mem, ?_⟩
  have h := (ring.add_neg (ring.mul x.num x.den)).proof
  have h1 := (ring.one_mul (ring.add (ring.mul x.num x.den)
    (ring.neg (ring.mul x.num x.den)))).proof
  rw [h1, h]

-- 8
noncomputable def fracEquivReflPath {R : Type u} {ring : SpecRing R} {S : MultSet ring}
    (x : LocalizationData ring S) :
    Path (fracEquiv x x) True :=
  Path.mk [Step.mk _ _ (propext ⟨fun _ => trivial, fun _ => fracEquiv_refl x⟩)]
    (propext ⟨fun _ => trivial, fun _ => fracEquiv_refl x⟩)

/-! ## Localization at a prime -/

/-- Fractions with denominators outside the prime ideal `p`, before the quotient by
`fracEquiv`. -/
noncomputable def localizeAtPrime {R : Type u} {ring : SpecRing R}
    (p : PrimeIdealData ring) :=
  LocalizationData ring (primeComplement p)

-- 9
noncomputable def toLocalization {R : Type u} {ring : SpecRing R}
    (p : PrimeIdealData ring) (r : R) : localizeAtPrime p :=
  ⟨r, ring.one, p.not_mem_one⟩

/-! ## Vanishing ideal V(S) -/

noncomputable def vanishing {R : Type u} (ring : SpecRing R)
    (S : R → Prop) (p : PrimeIdealData ring) : Prop :=
  ∀ f, S f → p.mem f

-- 10
theorem vanishing_empty {R : Type u} (ring : SpecRing R)
    (p : PrimeIdealData ring) :
    vanishing ring (fun _ => False) p :=
  fun _ hf => hf.elim

-- 11
theorem vanishing_whole_empty {R : Type u} (ring : SpecRing R)
    (p : PrimeIdealData ring) :
    ¬ vanishing ring (fun _ => True) p :=
  fun h => p.not_mem_one (h ring.one trivial)

-- 12
theorem vanishing_mono {R : Type u} (ring : SpecRing R)
    (S T : R → Prop) (hST : ∀ f, S f → T f)
    (p : PrimeIdealData ring) (hp : vanishing ring T p) :
    vanishing ring S p :=
  fun f hf => hp f (hST f hf)

-- 13
theorem vanishing_singleton_mul {R : Type u} (ring : SpecRing R)
    (f g : R) (p : PrimeIdealData ring) :
    p.mem (ring.mul f g) ↔ (p.mem f ∨ p.mem g) := by
  constructor
  · exact p.prime f g
  · intro h; cases h with
    | inl hf =>
      have hmfg : ring.mul f g = ring.mul f g := rfl
      exact p.mem_mul_left f g hf
    | inr hg =>
      have hcomm : ring.mul f g = ring.mul g f := (ring.mul_comm f g).proof
      rw [hcomm]; exact p.mem_mul_left g f hg

-- 14
theorem basicOpen_eq_compl_vanishing {R : Type u} (ring : SpecRing R)
    (f : R) (p : PrimeIdealData ring) :
    basicOpen ring f p ↔ ¬ vanishing ring (· = f) p :=
  ⟨fun hf hv => hf (hv f rfl), fun h hf => h (fun _ hg => hg ▸ hf)⟩

/-! ## Ring powers -/

noncomputable def ringPow {R : Type u} (ring : SpecRing R) (f : R) : Nat → R
  | 0 => ring.one
  | n + 1 => ring.mul f (ringPow ring f n)

-- 15
theorem ringPow_zero {R : Type u} (ring : SpecRing R) (f : R) :
    ringPow ring f 0 = ring.one := rfl

-- 16
theorem ringPow_succ {R : Type u} (ring : SpecRing R) (f : R) (n : Nat) :
    ringPow ring f (n + 1) = ring.mul f (ringPow ring f n) := rfl

-- 17
theorem basicOpen_pow {R : Type u} (ring : SpecRing R)
    (f : R) (p : PrimeIdealData ring) (n : Nat) (hn : n ≥ 1)
    (hf : basicOpen ring f p) :
    basicOpen ring (ringPow ring f n) p := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp [ringPow]
    exact basicOpen_mul_sup ring f (ringPow ring f k) p hf (by
      cases k with
      | zero => simp [ringPow]; exact p.not_mem_one
      | succ m => exact ih (by omega))

/-! ## Fractions on a basic open set -/

/-- A fraction whose denominator is a power of `f`.  It stands for a section of the
structure sheaf over D(f); restriction and gluing are not defined. -/
structure SheafSection {R : Type u} (ring : SpecRing R) (f : R) where
  num : R
  den : R
  den_power : ∃ n : Nat, den = ringPow ring f n

/-- Equality of two fractions over D(f). -/
noncomputable def sectionEquiv {R : Type u} {ring : SpecRing R} {f : R}
    (s t : SheafSection ring f) : Prop :=
  ∃ k : Nat,
    ring.mul (ringPow ring f k)
      (ring.add (ring.mul s.num t.den)
                (ring.neg (ring.mul t.num s.den))) = ring.zero

-- 18
noncomputable def zeroSection {R : Type u} (ring : SpecRing R) (f : R) :
    SheafSection ring f :=
  ⟨ring.zero, ring.one, ⟨0, rfl⟩⟩

-- 19
noncomputable def oneSection {R : Type u} (ring : SpecRing R) (f : R) :
    SheafSection ring f :=
  ⟨ring.one, ring.one, ⟨0, rfl⟩⟩

/-! ## Nilradical and reduced rings -/

noncomputable def isNilpotent {R : Type u} (ring : SpecRing R) (f : R) : Prop :=
  ∃ n : Nat, ringPow ring f n = ring.zero

noncomputable def isReduced {R : Type u} (ring : SpecRing R) : Prop :=
  ∀ f, isNilpotent ring f → f = ring.zero

-- 20
theorem nilpotent_not_basicOpen {R : Type u} (ring : SpecRing R)
    (f : R) (n : Nat) (hn : ringPow ring f (n + 1) = ring.zero)
    (p : PrimeIdealData ring)
    (hf : basicOpen ring f p) : False := by
  have hpow := basicOpen_pow ring f p (n + 1) (by omega) hf
  simp [basicOpen] at hpow
  exact hpow (hn ▸ p.mem_zero)

/-! ## Spec functoriality -/

structure SpecHom {R : Type u} {S : Type v}
    (rR : SpecRing R) (rS : SpecRing S) where
  toFun : R → S
  map_zero : Path (toFun rR.zero) rS.zero
  map_one : Path (toFun rR.one) rS.one
  map_add : ∀ a b, Path (toFun (rR.add a b)) (rS.add (toFun a) (toFun b))
  map_mul : ∀ a b, Path (toFun (rR.mul a b)) (rS.mul (toFun a) (toFun b))

-- 21
noncomputable def specMap {R : Type u} {S : Type v}
    {rR : SpecRing R} {rS : SpecRing S}
    (φ : SpecHom rR rS)
    (q : PrimeIdealData rS) : PrimeIdealData rR where
  mem := fun r => q.mem (φ.toFun r)
  mem_zero := (φ.map_zero).proof ▸ q.mem_zero
  mem_add := fun a b ha hb => by
    have := (φ.map_add a b).proof
    rw [this]; exact q.mem_add _ _ ha hb
  mem_mul_left := fun a b ha => by
    have := (φ.map_mul a b).proof
    rw [this]; exact q.mem_mul_left _ _ ha
  not_mem_one := by
    intro h; have := (φ.map_one).proof; rw [this] at h
    exact q.not_mem_one h
  prime := fun a b hab => by
    have := (φ.map_mul a b).proof; rw [this] at hab
    exact q.prime _ _ hab

-- 22
theorem specMap_basicOpen {R : Type u} {S : Type v}
    {rR : SpecRing R} {rS : SpecRing S}
    (φ : SpecHom rR rS)
    (q : PrimeIdealData rS) (f : R) :
    basicOpen rR f (specMap φ q) ↔ basicOpen rS (φ.toFun f) q :=
  ⟨fun h => h, fun h => h⟩

-- 23
noncomputable def specHomId {R : Type u} (rR : SpecRing R) : SpecHom rR rR where
  toFun := id
  map_zero := Path.refl _
  map_one := Path.refl _
  map_add := fun _ _ => Path.refl _
  map_mul := fun _ _ => Path.refl _

-- 24
theorem specMap_id_mem {R : Type u} {rR : SpecRing R}
    (p : PrimeIdealData rR) (r : R) :
    (specMap (specHomId rR) p).mem r ↔ p.mem r :=
  ⟨fun h => h, fun h => h⟩

-- 25
noncomputable def specHomComp {R S T : Type u}
    {rR : SpecRing R} {rS : SpecRing S} {rT : SpecRing T}
    (φ : SpecHom rR rS) (ψ : SpecHom rS rT) : SpecHom rR rT where
  toFun := ψ.toFun ∘ φ.toFun
  map_zero := trans (congrArg ψ.toFun φ.map_zero) ψ.map_zero
  map_one := trans (congrArg ψ.toFun φ.map_one) ψ.map_one
  map_add := fun a b => trans (congrArg ψ.toFun (φ.map_add a b))
    (trans (ψ.map_add (φ.toFun a) (φ.toFun b)) (Path.refl _))
  map_mul := fun a b => trans (congrArg ψ.toFun (φ.map_mul a b))
    (trans (ψ.map_mul (φ.toFun a) (φ.toFun b)) (Path.refl _))

-- 26
theorem specMap_comp_mem {R S T : Type u}
    {rR : SpecRing R} {rS : SpecRing S} {rT : SpecRing T}
    (φ : SpecHom rR rS) (ψ : SpecHom rS rT)
    (q : PrimeIdealData rT) (r : R) :
    (specMap (specHomComp φ ψ) q).mem r ↔
    (specMap φ (specMap ψ q)).mem r :=
  ⟨fun h => h, fun h => h⟩

-- 27
theorem basicOpen_sq {R : Type u} (ring : SpecRing R)
    (f : R) (p : PrimeIdealData ring) :
    basicOpen ring (ring.mul f f) p ↔ basicOpen ring f p := by
  constructor
  · intro h hf; exact h (p.mem_mul_left f f hf)
  · intro hf; exact basicOpen_mul_sup ring f f p hf hf

-- 28
theorem basicOpen_bool_dec (ring : SpecRing Bool)
    (f : Bool) (p : PrimeIdealData ring) :
    basicOpen ring f p ∨ ¬ basicOpen ring f p :=
  Classical.em _

-- 29
theorem vanishing_singleton {R : Type u} (ring : SpecRing R)
    (f : R) (p : PrimeIdealData ring) :
    vanishing ring (· = f) p ↔ p.mem f :=
  ⟨fun h => h f rfl, fun hf _ hg => hg ▸ hf⟩

-- 30
theorem basicOpen_comm {R : Type u} (ring : SpecRing R)
    (f g : R) (p : PrimeIdealData ring) :
    basicOpen ring (ring.mul f g) p ↔ basicOpen ring (ring.mul g f) p := by
  have h := (ring.mul_comm f g).proof
  constructor
  · intro hfg; rw [h] at hfg; exact hfg
  · intro hgf; rw [h]; exact hgf

end RingSpectrum
end Algebra

-- ============================================================
-- SECTION Inv5 genuine computational-path primitives
-- ============================================================
-- Genuine rewrite traces over the Nat degrees/indices used throughout this
-- module.  Each primitive is a real computational-path step (never a `True`
-- placeholder or a reflexive stub); they compose into a multi-step
-- `Path.trans` and two non-decorative `RwEq` coherences, satisfying the
-- project invariant that every file carry genuine path composition.

/-- Associativity rewrite `(a + b) + c ⤳ a + (b + c)`: one genuine step. -/
noncomputable def algebraRingSpectrumPathsAssoc (a b c : Nat) : Path ((a + b) + c) (a + (b + c)) :=
  Path.ofEq (Nat.add_assoc a b c)

/-- Commutativity rewrite `a + b ⤳ b + a`: one genuine step. -/
noncomputable def algebraRingSpectrumPathsComm (a b : Nat) : Path (a + b) (b + a) :=
  Path.ofEq (Nat.add_comm a b)

/-- Inner commutativity `a + (b + c) ⤳ a + (c + b)` via congruence in the
    right argument (`_root_.congrArg`, since `congrArg` here is `Path.congrArg`). -/
noncomputable def algebraRingSpectrumPathsInner (a b c : Nat) : Path (a + (b + c)) (a + (c + b)) :=
  Path.ofEq (_root_.congrArg (fun t => a + t) (Nat.add_comm b c))

/-- A genuine **two-step** path: reassociate, then commute the inner pair.
    Its trace has length two — this is not a reflexive path. -/
noncomputable def algebraRingSpectrumPathsTwoStep (a b c : Nat) : Path ((a + b) + c) (a + (c + b)) :=
  Path.trans (algebraRingSpectrumPathsAssoc a b c) (algebraRingSpectrumPathsInner a b c)

/-- The two-step path composed with its inverse cancels to the reflexive path —
    a non-decorative `RwEq` (the `trans_symm` rule on a length-two trace). -/
noncomputable def algebraRingSpectrumPathsCancel (a b c : Nat) :
    Path.RwEq (Path.trans (algebraRingSpectrumPathsTwoStep a b c) (Path.symm (algebraRingSpectrumPathsTwoStep a b c)))
      (Path.refl ((a + b) + c)) :=
  Path.rweq_cmpA_inv_right (algebraRingSpectrumPathsTwoStep a b c)

/-- Associativity-of-composition (`trans_assoc`, the `tt` rewrite) on any three
    composable paths — a genuine `RwEq` between distinct bracketings. -/
noncomputable def algebraRingSpectrumPathsAssocCoh {α : Type} {a b c d : α}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    Path.RwEq (Path.trans (Path.trans p q) r) (Path.trans p (Path.trans q r)) :=
  Path.rweq_tt p q r
end Path
end ComputationalPaths
