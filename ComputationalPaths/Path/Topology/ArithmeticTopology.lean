/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime

/-!
# Arithmetic Topology

This module records the arithmetic-topology analogies in a lightweight form
suited to computational paths: primes as knots, Spec Z as a 3-manifold,
Legendre symbols as linking numbers, arithmetic linking pairings, class field
theory as abelian covers, Iwasawa towers, and arithmetic Dehn surgery.

## Key Constructions
- `PrimeKnotAnalogy`: primes interpreted as knots with meridian/longitude data.
- `SpecZAs3Manifold`: Spec Z viewed as a 3-manifold with boundary data.
- `LegendreLinking`: Legendre symbols matched to linking numbers.
- `ArithmeticLinkingPairing`: arithmetic linking reciprocity.
- `ClassFieldCoverAnalogy`: class field theory as abelian covering theory.
- `IwasawaTheoryData`: tower data with growth invariants.
- `ArithmeticDehnSurgery`: arithmetic surgery along a prime knot.
- `legendreLinkingPairing`: the Legendre symbol on the primes that are 1 mod 4.
- `legendre_three_seven_not_symm`: it isn't symmetric on all odd primes.
- `iwasawa_mu_eq_zero_iff`: three layers beyond the threshold of a tower show whether its
  μ-invariant is zero.

## References
- Barry Mazur, "Notes on etale cohomology of number fields"
- Masanori Morishita, "Knots and Primes"
- Alexander Reznikov, "Three-Manifolds and Number Theory"
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace ArithmeticTopology

universe u v w

/-! ## Primes as Knots -/

/-- Data encoding the primes-as-knots analogy. -/
structure PrimeKnotAnalogy where
  /-- The prime number. -/
  prime : Nat
  /-- The knot complement associated to the prime. -/
  knotComplement : Type u
  /-- A chosen basepoint in the complement. -/
  basepoint : knotComplement
  /-- Meridian loop around the knot. -/
  meridian : Path basepoint basepoint
  /-- Longitude loop of the knot. -/
  longitude : Path basepoint basepoint
  /-- The prime is prime. -/
  prime_prime : prime.Prime

/-! ## Spec Z as a 3-Manifold -/

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- Spec Z viewed as a 3-manifold with boundary data. -/
structure SpecZAs3Manifold where
  /-- The arithmetic space Spec Z. -/
  specZ : Type u
  /-- The 3-manifold model. -/
  manifold : Type v
  /-- The (arithmetic) dimension. -/
  dimension : Nat
  /-- Dimension equals 3 in the analogy. -/
  dimension_eq : Path dimension 3
  /-- Boundary components corresponding to infinite places. -/
  boundaryCount : Nat
  /-- Spec Z has a single archimedean place. -/
  boundary_eq : Path boundaryCount 1

/-! ## Legendre Symbol as Linking Number -/

/-- Legendre symbol interpreted as a linking number. -/
structure LegendreLinking where
  /-- The primes p and q. -/
  p : Nat
  q : Nat
  /-- The modulus is prime. -/
  p_prime : Fact p.Prime
  /-- The linking number of the associated knots. -/
  linking : Int
  /-- The analogy: the linking number is the Legendre symbol `(q/p)`. -/
  legendre_eq_linking : Path (legendreSym p q) linking

/-! ## Arithmetic Linking Pairing -/

/-- Arithmetic linking pairing with reciprocity. -/
structure ArithmeticLinkingPairing where
  /-- The prime spectrum (indexed abstractly). -/
  primes : Type u
  /-- The arithmetic linking pairing. -/
  pairing : primes → primes → Int
  /-- Self-linking is trivial. -/
  self_linking_zero : ∀ p, Path (pairing p p) 0
  /-- Reciprocity symmetry of the pairing. -/
  reciprocity : ∀ p q, Path (pairing p q) (pairing q p)

/-! ## Class Field Theory as Abelian Covers -/

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- Class field theory viewed as abelian covering theory. -/
structure ClassFieldCoverAnalogy where
  /-- The base arithmetic space. -/
  baseSpace : Type u
  /-- The abelian cover. -/
  coverSpace : Type v
  /-- The deck (Galois) group. -/
  deckGroup : Type w
  /-- The covering map. -/
  coveringMap : coverSpace → baseSpace
  /-- Deck action on the cover. -/
  action : deckGroup → coverSpace → coverSpace
  /-- A basepoint. -/
  basepoint : coverSpace
  /-- Deck transformations preserve the fibres. -/
  action_over : ∀ g x, Path (coveringMap (action g x)) (coveringMap x)
  /-- The cover is abelian: deck transformations commute, as `Gal(L/K)` does in
      class field theory. -/
  abelian : ∀ (g h : deckGroup) (x : coverSpace),
    Path (action g (action h x)) (action h (action g x))

/-! ## Iwasawa Theory -/

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- Iwasawa tower data with growth invariants. -/
structure IwasawaTheoryData where
  /-- The prime of the ℤ_p-extension. -/
  p : Nat
  /-- It is prime. -/
  p_prime : p.Prime
  /-- The base number field. -/
  baseField : Type u
  /-- The Z_p-extension tower layers. -/
  layer : Nat → Type v
  /-- Norm maps between layers. -/
  norm : ∀ n, layer (n + 1) → layer n
  /-- The mu-invariant. -/
  muInvariant : Int
  /-- The lambda-invariant. -/
  lambdaInvariant : Int
  /-- The nu-invariant. -/
  nuInvariant : Int
  /-- Class number growth in the tower: the exponent `e_n` of `p` in the class number of
  the layer `n`. -/
  classNumberGrowth : Nat → Int
  /-- The layer from which the growth formula holds.  The layers before it can be
  exceptional. -/
  threshold : Nat
  /-- Iwasawa's growth formula `e_n = μ pⁿ + λ n + ν`, for large `n`. -/
  growth_formula : ∀ n, threshold ≤ n →
    Path (classNumberGrowth n)
      (muInvariant * (p : Int) ^ n + lambdaInvariant * Int.ofNat n + nuInvariant)

/-! ## Arithmetic Dehn Surgery -/

/-- A slope for arithmetic Dehn surgery. -/
structure SurgerySlope where
  /-- The p coefficient. -/
  p : Int
  /-- The q coefficient. -/
  q : Int
  /-- The slope is primitive: its coefficients are coprime. -/
  primitive : Path (Int.gcd p q) 1

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- Arithmetic Dehn surgery along a prime knot. -/
structure ArithmeticDehnSurgery.{u_1, u_2, u_3} where
  /-- The ambient arithmetic 3-manifold. -/
  ambient : SpecZAs3Manifold.{u_1, u_2}
  /-- Prime knot data. -/
  knotData : PrimeKnotAnalogy.{u_3}
  /-- Inclusion of the knot complement in the ambient space. -/
  inclusion : knotData.knotComplement → ambient.specZ
  /-- The surgery slope. -/
  slope : SurgerySlope
  /-- Basepoint in the knot complement. -/
  knotBase : knotData.knotComplement
  /-- The surgery trace as a loop in the ambient space. -/
  trace : Path (inclusion knotBase) (inclusion knotBase)
  /-- Order of the first homology of the result, with 0 for an infinite group. -/
  homologyOrder : Nat
  /-- It is the numerator of the slope. -/
  homologyOrder_eq : Path homologyOrder slope.p.natAbs

/-! ## The Legendre symbol as a linking pairing

On the primes that are 1 mod 4 the Legendre symbol is symmetric, by quadratic
reciprocity, and it vanishes on the diagonal.  So it is a linking pairing. -/

/-- The primes that are 1 mod 4. -/
abbrev PrimeOneModFour : Type :=
  {p : Nat // p.Prime ∧ p % 4 = 1}

/-- The Legendre symbol `(q/p)`. -/
def legendrePairing (p q : PrimeOneModFour) : Int :=
  haveI : Fact p.1.Prime := ⟨p.2.1⟩
  legendreSym p.1 q.1

/-- A prime has linking number 0 with itself. -/
theorem legendrePairing_self (p : PrimeOneModFour) : legendrePairing p p = 0 := by
  have : Fact p.1.Prime := ⟨p.2.1⟩
  unfold legendrePairing
  rw [legendreSym.eq_zero_iff]
  simp

/-- Quadratic reciprocity makes the linking number symmetric. -/
theorem legendrePairing_symm (p q : PrimeOneModFour) :
    legendrePairing p q = legendrePairing q p := by
  have : Fact p.1.Prime := ⟨p.2.1⟩
  have : Fact q.1.Prime := ⟨q.2.1⟩
  have hp2 : p.1 ≠ 2 := fun h => by
    have h4 := p.2.2
    rw [h] at h4
    exact absurd h4 (by decide)
  exact legendreSym.quadratic_reciprocity_one_mod_four q.2.2 hp2

/-- The arithmetic linking pairing of the primes that are 1 mod 4. -/
noncomputable def legendreLinkingPairing : ArithmeticLinkingPairing.{0} where
  primes := PrimeOneModFour
  pairing := legendrePairing
  self_linking_zero := fun p => Path.stepChain (legendrePairing_self p)
  reciprocity := fun p q => Path.stepChain (legendrePairing_symm p q)

/-- The primes 5 and 13 are linked: 13 is not a square mod 5. -/
theorem linking_five_thirteen :
    legendrePairing ⟨5, by norm_num⟩ ⟨13, by norm_num⟩ = -1 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  show legendreSym 5 13 = -1
  norm_num

/-- The primes 5 and 29 are not linked: 29 is a square mod 5. -/
theorem linking_five_twentynine :
    legendrePairing ⟨5, by norm_num⟩ ⟨29, by norm_num⟩ = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  show legendreSym 5 29 = 1
  norm_num

/-- For 3 and 7, which are 3 mod 4, the symbol is not symmetric.  So it is not a
linking pairing on all odd primes. -/
theorem legendre_three_seven_not_symm :
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    legendreSym 3 7 ≠ legendreSym 7 3 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h1 : legendreSym 3 7 = 1 := by norm_num
  have h2 : legendreSym 7 3 = -1 := by norm_num
  show legendreSym 3 7 ≠ legendreSym 7 3
  rw [h1, h2]
  decide

/-! ## The invariants of an Iwasawa tower -/

/-- From the threshold on, the second difference of the class number growth is
`μ pⁿ (p - 1)²`: the terms with λ and ν drop out. -/
theorem iwasawa_second_difference (iw : IwasawaTheoryData) (n : Nat)
    (hn : iw.threshold ≤ n) :
    iw.classNumberGrowth (n + 2) - 2 * iw.classNumberGrowth (n + 1)
        + iw.classNumberGrowth n =
      iw.muInvariant * (iw.p : Int) ^ n * ((iw.p : Int) - 1) ^ 2 := by
  rw [(iw.growth_formula n hn).toEq, (iw.growth_formula (n + 1) (by omega)).toEq,
    (iw.growth_formula (n + 2) (by omega)).toEq]
  simp only [Int.ofNat_eq_natCast]
  push_cast
  ring

/-- So the μ-invariant of a tower vanishes exactly when the second difference vanishes at
a layer beyond the threshold. -/
theorem iwasawa_mu_eq_zero_iff (iw : IwasawaTheoryData) (n : Nat) (hn : iw.threshold ≤ n) :
    iw.muInvariant = 0 ↔
      iw.classNumberGrowth (n + 2) - 2 * iw.classNumberGrowth (n + 1)
        + iw.classNumberGrowth n = 0 := by
  have h := iwasawa_second_difference iw n hn
  have hp := iw.p_prime.two_le
  have hp0 : (iw.p : Int) ^ n ≠ 0 := pow_ne_zero _ (by omega)
  have hp1 : ((iw.p : Int) - 1) ^ 2 ≠ 0 := pow_ne_zero _ (by omega)
  rw [h]
  constructor
  · intro hm
    rw [hm, zero_mul, zero_mul]
  · intro h0
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact (mul_eq_zero.1 h1).resolve_right hp0
    · exact absurd h1 hp1

/-- Data with `μ = λ = ν = 0` whose first layer is exceptional. -/
noncomputable def exceptionalTower : IwasawaTheoryData.{0, 0} where
  p := 2
  p_prime := Nat.prime_two
  baseField := Unit
  layer := fun _ => Unit
  norm := fun _ x => x
  muInvariant := 0
  lambdaInvariant := 0
  nuInvariant := 0
  classNumberGrowth := fun n => if n = 0 then 1 else 0
  threshold := 1
  growth_formula := fun n hn => Path.stepChain (by
    rw [if_neg (by omega)]
    simp)

/-- Its second difference at the layer 0 is not zero, although `μ = 0`.  So the threshold
can't be left out. -/
theorem exceptionalTower_second_difference :
    exceptionalTower.muInvariant = 0 ∧
      exceptionalTower.classNumberGrowth 2 - 2 * exceptionalTower.classNumberGrowth 1
        + exceptionalTower.classNumberGrowth 0 ≠ 0 := by
  constructor
  · rfl
  · show ((0 : Int) - 2 * 0 + 1) ≠ 0
    decide

end ArithmeticTopology
end Topology
end Path
end ComputationalPaths
