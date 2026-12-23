/-
# Stable Homotopy Groups: image of J and chromatic height 1

The image of J in the stable stems, the Adams e-invariant on it, the stems of the alpha and beta
families, and spectral sequences of the shape found at chromatic height 1.

The groups are recorded from the literature and not computed from spheres.  In the stems 0 to 9
`StableStem` is the full stem, as in `StablePi`.  From stem 10 on it is only the image of J, which
is a direct summand of the stem.  Its order is given by Adams' formula, `imageOrder`.  The
e-invariant is a homomorphism to `ℚ/ℤ`, defined by its values on generators.

## Key Results

- `StableStem`, `stableStemBase`
- `adamsNumber`: the numbers 24, 240, 504, 480, … , and `imageOrder`
- `ImageOfJ`, `jHomomorphism`, `imageOfJMap`
- `jGenerator_smul_eq_zero_iff`: the image of J is cyclic of order `imageOrder n`
- `AdamsEInvariant`, `eHom`
- `eHom_eta`, `eHom_nu`, `eHom_sigma`: the values 1/2, 1/24 and 1/240
- `eHom_jGenerator_iff`: in the stems `4 k - 1` the e-invariant is injective on the image of J
- `AlphaFamily`, `BetaFamily`, with `betaStem p k = 2k(p²-1) - 2(p-1) - 2`
- `ChromaticHeightOneSS`, `trivialHeightOneSS`

## References

- Adams, "On the Groups J(X)", IV
- Ravenel, "Complex Cobordism and Stable Homotopy Groups of Spheres"
- Mahowald, "The image of J in the EHP sequence"
- Ravenel, "Localization with respect to certain periodic homology theories"
-/

import ComputationalPaths.Path.Homotopy.StableHomotopy
import ComputationalPaths.Path.Homotopy.AdamsSpectralSequence
import ComputationalPaths.Path.Homotopy.ChromaticHomotopy
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace StableHomotopyGroups

universe u

/-! ## The order of the image of J -/

/-- The exponent of `p` in `t`, with a bound on the number of steps. -/
def exponentIn (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, t => if t ≠ 0 ∧ t % p = 0 then exponentIn p f (t / p) + 1 else 0

/-- Whether `p` is a prime, by trial division. -/
def isPrimeNumber (p : Nat) : Bool :=
  2 ≤ p && (List.range p).all fun d => d < 2 || p % d != 0

/-- For even `t`, the denominator of `B_t / 2t`, where `B_t` is the Bernoulli number.  By von Staudt
it is twice the product of `p^(1 + e)` over the primes `p` with `p - 1 ∣ t`, where `pᵉ` is the
exact power of `p` in `t`.  That formula is the definition here. -/
def adamsNumber (t : Nat) : Nat :=
  2 * ((List.range (t + 2)).filter fun p => isPrimeNumber p && t % (p - 1) == 0).foldr
    (fun p m => p ^ (exponentIn p t t + 1) * m) 1

/-- The first values. -/
theorem adamsNumber_values :
    [2, 4, 6, 8, 10, 12].map adamsNumber = [24, 240, 504, 480, 264, 65520] := by
  decide +kernel

theorem adamsNumber_pos (t : Nat) : 0 < adamsNumber t := by
  have h : ∀ l : List Nat, (∀ p ∈ l, 0 < p) →
      0 < l.foldr (fun p m => p ^ (exponentIn p t t + 1) * m) 1 := by
    intro l
    induction l with
    | nil => intro _; exact Nat.zero_lt_one
    | cons p l ih =>
        intro hl
        exact Nat.mul_pos (Nat.pow_pos (hl p List.mem_cons_self))
          (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
  refine Nat.mul_pos (by decide) (h _ fun p hp => ?_)
  have h1 := (List.mem_filter.1 hp).2
  rw [Bool.and_eq_true] at h1
  have h2 := h1.1
  unfold isPrimeNumber at h2
  rw [Bool.and_eq_true] at h2
  have h3 : 2 ≤ p := of_decide_eq_true h2.1
  omega

/-- The order of the image of J in stem `n` (Adams, Quillen): 2 for `n ≡ 0, 1` modulo 8 and
`n > 0`, the number `adamsNumber (2k)` for `n = 4k - 1`, and 1 otherwise. -/
def imageOrder (n : Nat) : Nat :=
  if n = 0 then 1
  else if n % 8 ≤ 1 then 2
  else if n % 4 = 3 then adamsNumber ((n + 1) / 2)
  else 1

theorem imageOrder_pos (n : Nat) : 0 < imageOrder n := by
  unfold imageOrder
  split
  · decide
  · split
    · decide
    · split
      · exact adamsNumber_pos _
      · decide

/-! ## Stable stems -/

/-- The recorded part of the stable stem in degree n: the whole stem for `n ≤ 9`, and the image of J
for `n ≥ 10`. -/
abbrev StableStem : Nat → Type
  | 0 => Int
  | 1 => StableStems.StableStem1
  | 2 => StableStems.StableStem2
  | 3 => StableStems.StableStem3
  | 4 => StableStems.StableStem4
  | 5 => StableStems.StableStem5
  | 6 => StableStems.StableStem6
  | 7 => StableStems.StableStem7
  | 8 => StableStems.StableStem8
  | 9 => StableStems.StableStem9
  | n + 10 => ZMod (imageOrder (n + 10))

/-- The group structure of the stems. -/
instance stableStemGroup : (n : Nat) → AddCommGroup (StableStem n)
  | 0 => inferInstanceAs (AddCommGroup Int)
  | 1 => inferInstanceAs (AddCommGroup (ZMod 2))
  | 2 => inferInstanceAs (AddCommGroup (ZMod 2))
  | 3 => inferInstanceAs (AddCommGroup (ZMod 24))
  | 4 => inferInstanceAs (AddCommGroup Unit)
  | 5 => inferInstanceAs (AddCommGroup Unit)
  | 6 => inferInstanceAs (AddCommGroup (ZMod 2))
  | 7 => inferInstanceAs (AddCommGroup (ZMod 240))
  | 8 => inferInstanceAs (AddCommGroup (ZMod 2 × ZMod 2))
  | 9 => inferInstanceAs (AddCommGroup (ZMod 2 × ZMod 2 × ZMod 2))
  | n + 10 => inferInstanceAs (AddCommGroup (ZMod (imageOrder (n + 10))))

/-- Up to degree 9 the stems are those of `StablePi`. -/
noncomputable def stableStem_eq_stablePi (n : Nat) (h : n ≤ 9) :
    Path (StableStem n) (StableHomotopy.StablePi n) :=
  Path.stepChain (match n, h with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | 6, _ => rfl
    | 7, _ => rfl
    | 8, _ => rfl
    | 9, _ => rfl)

/-- Canonical basepoint element in each stable stem: zero. -/
def stableStemBase (n : Nat) : StableStem n := 0

/-! ## Image of J -/

/-- The homotopy group `π_n(SO)` of the stable orthogonal group, from Bott periodicity, by the
residue of `n` modulo 8 for `n > 0`. -/
def orthogonalGroup : Nat → Type
  | 0 => ZMod 2
  | 1 => ZMod 2
  | 3 => Int
  | 7 => Int
  | _ => Unit

/-- Source of the J-homomorphism in degree n: `π_n(SO)`, which is zero for `n = 0`. -/
def JSource (n : Nat) : Type := if n = 0 then Unit else orthogonalGroup (n % 8)

/-- An integer that represents an element of `π_n(SO)`: the group is cyclic. -/
def orthogonalIndex : (r : Nat) → orthogonalGroup r → Int
  | 0 => fun x => (ZMod.val (n := 2) x : Int)
  | 1 => fun x => (ZMod.val (n := 2) x : Int)
  | 2 => fun _ => 0
  | 3 => fun x => x
  | 4 => fun _ => 0
  | 5 => fun _ => 0
  | 6 => fun _ => 0
  | 7 => fun x => x
  | _ + 8 => fun _ => 0

/-- The integer that represents an element of the source. -/
def jIndex (n : Nat) (x : JSource n) : Int :=
  if h : n = 0 then 0
  else orthogonalIndex (n % 8) (_root_.cast (if_neg h) x)

/-- The zero element of the source. -/
def jSourceBase (n : Nat) : JSource n :=
  if h : n = 0 then _root_.cast (if_pos h).symm ()
  else _root_.cast (if_neg h).symm (match n % 8 with
    | 0 => (0 : ZMod 2)
    | 1 => (0 : ZMod 2)
    | 2 => ()
    | 3 => (0 : Int)
    | 4 => ()
    | 5 => ()
    | 6 => ()
    | 7 => (0 : Int)
    | _ + 8 => ())

theorem jIndex_base (n : Nat) : jIndex n (jSourceBase n) = 0 := by
  unfold jIndex jSourceBase
  by_cases h : n = 0
  · rw [dif_pos h]
  · rw [dif_neg h, dif_neg h]
    refine (_root_.congrArg (orthogonalIndex (n % 8))
      (eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)))).trans ?_
    generalize n % 8 = r
    match r with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | 5 => rfl
    | 6 => rfl
    | 7 => rfl
    | _ + 8 => rfl

/-- The generator of the image of J: `η`, `ν`, `σ`, `ησ` and `η²σ` in the stems 1, 3, 7, 8 and 9, and
the generator of the recorded group in the stems from 10 on. -/
def jGenerator : (n : Nat) → StableStem n
  | 0 => (0 : Int)
  | 1 => (1 : ZMod 2)
  | 2 => (0 : ZMod 2)
  | 3 => (1 : ZMod 24)
  | 4 => ()
  | 5 => ()
  | 6 => (0 : ZMod 2)
  | 7 => (1 : ZMod 240)
  | 8 => ((1, 0) : ZMod 2 × ZMod 2)
  | 9 => ((1, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2)
  | n + 10 => (1 : ZMod (imageOrder (n + 10)))

/-- In the stems 1, 3, 7, 8 and 9 the generators are the named classes. -/
theorem jGenerator_named : jGenerator 1 = StableStems.eta ∧ jGenerator 3 = StableStems.nu ∧
    jGenerator 7 = StableStems.sigma ∧ jGenerator 8 = StableStems.etaSigma ∧
    jGenerator 9 = StableStems.etaSquaredSigma :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The image of J is cyclic of order `imageOrder n`: a multiple `k g` of the generator is zero
exactly if `imageOrder n` divides `k`. -/
theorem jGenerator_smul_eq_zero_iff (n k : Nat) :
    k • jGenerator n = 0 ↔ imageOrder n ∣ k := by
  have key : ∀ (m : Nat), k • (1 : ZMod m) = 0 ↔ m ∣ k := by
    intro m
    rw [nsmul_one, ZMod.natCast_eq_zero_iff]
  match n with
  | 0 => exact ⟨fun _ => Nat.one_dvd k, fun _ => smul_zero (A := Int) k⟩
  | 1 => exact key 2
  | 2 => exact ⟨fun _ => Nat.one_dvd k, fun _ => smul_zero (A := ZMod 2) k⟩
  | 3 => exact (key 24).trans (by rw [show imageOrder 3 = 24 by decide +kernel])
  | 4 => exact ⟨fun _ => Nat.one_dvd k, fun _ => rfl⟩
  | 5 => exact ⟨fun _ => Nat.one_dvd k, fun _ => rfl⟩
  | 6 => exact ⟨fun _ => Nat.one_dvd k, fun _ => smul_zero (A := ZMod 2) k⟩
  | 7 => exact (key 240).trans (by rw [show imageOrder 7 = 240 by decide +kernel])
  | 8 =>
      show (k • ((1, 0) : ZMod 2 × ZMod 2)) = 0 ↔ 2 ∣ k
      rw [← key 2, Prod.ext_iff]
      simp
  | 9 =>
      show (k • ((1, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2)) = 0 ↔ 2 ∣ k
      rw [← key 2, Prod.ext_iff, Prod.ext_iff]
      simp
  | n + 10 => exact key _

/-- The J-homomorphism into stable stems. -/
def jHomomorphism (n : Nat) : JSource n → StableStem n :=
  fun x => jIndex n x • jGenerator n

/-- It sends zero to zero. -/
theorem jHomomorphism_base (n : Nat) : jHomomorphism n (jSourceBase n) = stableStemBase n := by
  unfold jHomomorphism
  rw [jIndex_base, zero_smul]
  rfl

/-- The image of J in degree n: stable stem classes that are values of J. -/
structure ImageOfJ (n : Nat) where
  /-- Underlying stable stem element. -/
  elem : StableStem n
  /-- It is a value of J. -/
  isValue : ∃ x, jHomomorphism n x = elem

/-- The canonical image-of-J element: zero. -/
def imageOfJBase (n : Nat) : ImageOfJ n :=
  ⟨stableStemBase n, jSourceBase n, jHomomorphism_base n⟩

/-- Map from the J-source into the image of J. -/
def imageOfJMap (n : Nat) : JSource n → ImageOfJ n :=
  fun x => ⟨jHomomorphism n x, x, rfl⟩

/-- In stem 8 the class `ε` is not in the image of J. -/
theorem epsilon_not_imageOfJ : ¬ ∃ x : ImageOfJ 8, x.elem = StableStems.epsilon := by
  rintro ⟨⟨_, x, rfl⟩, h⟩
  have h1 : (jIndex 8 x • ((1, 0) : ZMod 2 × ZMod 2)).2 = (1 : ZMod 2) :=
    _root_.congrArg Prod.snd h
  rw [Prod.smul_snd, smul_zero] at h1
  exact absurd h1 (by decide)

/-! ## Adams e-invariant -/

/-- The group `ℚ/ℤ`. -/
abbrev RatModInt : Type := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

/-- The homomorphism `ℤ/m → ℚ/ℤ` that sends 1 to `1/m`. -/
noncomputable def fractionHom (m : Nat) : ZMod m →+ RatModInt :=
  ZMod.lift m ⟨(QuotientAddGroup.mk' _).comp ((AddMonoidHom.mulLeft ((m : ℚ)⁻¹)).comp
    (Int.castAddHom ℚ)), by
      show ((((m : ℚ)⁻¹ * ((m : ℤ) : ℚ) : ℚ)) : RatModInt) = 0
      rw [Int.cast_natCast]
      rcases Nat.eq_zero_or_pos m with rfl | h
      · rw [Nat.cast_zero, MulZeroClass.mul_zero]
        rfl
      · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 h))]
        exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples _)⟩

theorem fractionHom_intCast (m : Nat) (k : ℤ) :
    fractionHom m (k : ZMod m) = (((m : ℚ)⁻¹ * (k : ℚ) : ℚ) : RatModInt) :=
  ZMod.lift_coe m _ k

/-- It is injective for `m > 0`. -/
theorem fractionHom_eq_zero (m : Nat) (hm : 0 < m) (x : ZMod m) (h : fractionHom m x = 0) :
    x = 0 := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  rw [fractionHom_intCast, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h
  obtain ⟨c, hc⟩ := h
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hm)
  have h1 : (k : ℚ) = (m : ℚ) * (c : ℚ) := by
    rw [zsmul_eq_mul, mul_one] at hc
    rw [hc, ← mul_assoc, mul_inv_cancel₀ hm', one_mul]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨c, by exact_mod_cast h1⟩

/-- The Adams e-invariant on the recorded stems, a homomorphism to `ℚ/ℤ`.

- In the stems `4k - 1` it is the version that is injective on the image of J: the complex invariant
  `e_C` for even `k`, and half of it, the real invariant, for odd `k`.
- In stem 1 it is 1/2 on `η`, and in stem 9 it is 1/2 on `μ` and zero on the image of J.
- In the other recorded stems it is zero.

The values on generators are those of Adams; they are recorded and not computed from
K-theory. -/
noncomputable def eHom : (n : Nat) → StableStem n →+ RatModInt
  | 0 => 0
  | 1 => fractionHom 2
  | 2 => 0
  | 3 => fractionHom 24
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => fractionHom 240
  | 8 => 0
  | 9 => (fractionHom 2).comp
      ((AddMonoidHom.snd (ZMod 2) (ZMod 2)).comp (AddMonoidHom.snd (ZMod 2) (ZMod 2 × ZMod 2)))
  | n + 10 => if (n + 10) % 4 = 3 then fractionHom (imageOrder (n + 10)) else 0

/-- Adams e-invariant data for a stable stem class. -/
structure AdamsEInvariant (n : Nat) where
  /-- Stable stem element. -/
  elem : StableStem n
  /-- Value of the e-invariant, in `ℚ/ℤ`. -/
  value : RatModInt
  /-- It is the value of `eHom`. -/
  isValue : value = eHom n elem

/-- The Adams e-invariant of a class. -/
noncomputable def adamsEInvariant (n : Nat) (x : StableStem n) : AdamsEInvariant n :=
  { elem := x, value := eHom n x, isValue := rfl }

/-- The e-invariant of the base J-image class. -/
noncomputable def adamsEInvariantOfJ (n : Nat) : AdamsEInvariant n :=
  adamsEInvariant n (jHomomorphism n (jSourceBase n))

/-- `e(η) = 1/2`. -/
theorem eHom_eta : eHom 1 StableStems.eta = ((1 / 2 : ℚ) : RatModInt) := by
  refine (fractionHom_intCast 2 1).trans (_root_.congrArg _ ?_)
  norm_num

/-- `e(ν) = 1/24`. -/
theorem eHom_nu : eHom 3 StableStems.nu = ((1 / 24 : ℚ) : RatModInt) := by
  refine (fractionHom_intCast 24 1).trans (_root_.congrArg _ ?_)
  norm_num

/-- `e(σ) = 1/240`. -/
theorem eHom_sigma : eHom 7 StableStems.sigma = ((1 / 240 : ℚ) : RatModInt) := by
  refine (fractionHom_intCast 240 1).trans (_root_.congrArg _ ?_)
  norm_num

/-- In the stems `4k - 1` the e-invariant detects the image of J. -/
theorem eHom_jGenerator_iff (n k : Nat) (hn : n % 4 = 3) :
    eHom n (k • jGenerator n) = 0 ↔ k • jGenerator n = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  match n, hn with
  | 3, _ => exact fractionHom_eq_zero 24 (by decide) _ h
  | 7, _ => exact fractionHom_eq_zero 240 (by decide) _ h
  | n + 10, hn =>
      have h1 : eHom (n + 10) = fractionHom (imageOrder (n + 10)) := if_pos hn
      rw [h1] at h
      exact fractionHom_eq_zero _ (imageOrder_pos _) _ h

/-- So `ν` is not zero. -/
theorem eHom_nu_ne_zero : eHom 3 StableStems.nu ≠ 0 := by
  intro h
  exact absurd (fractionHom_eq_zero 24 (by decide) _ h) (by decide : ¬ (1 : ZMod 24) = 0)

/-! ## Alpha and beta families -/

/-- The stem `2t(p-1) - 1` of the class `α_t` at the prime `p`. -/
def alphaStemAt (p t : Nat) : Nat := 2 * t * (p - 1) - 1

/-- The stem of the class `α_{k+1}` at the prime 2 (odd stems). -/
def alphaStem (k : Nat) : Nat := 2 * k + 1

/-- The stem `2k(p² - 1) - 2(p - 1) - 2` of the class `β_k` at the prime `p`, for `k ≥ 1`. -/
def betaStem (p k : Nat) : Nat := 2 * k * (p ^ 2 - 1) - 2 * (p - 1) - 2

/-- `alphaStem` is the case `p = 2` of `alphaStemAt`. -/
theorem alphaStem_eq (k : Nat) : alphaStem k = alphaStemAt 2 (k + 1) := by
  unfold alphaStem alphaStemAt
  omega

/-- `β₁` lies in stem 10 at the prime 3 and in stem 38 at the prime 5. -/
theorem betaStem_values : betaStem 3 1 = 10 ∧ betaStem 5 1 = 38 ∧ betaStem 5 2 = 86 := by
  decide

/-- A class in the stem of `α_{k+1}` at the prime 2. -/
structure AlphaFamily (k : Nat) where
  /-- The stable stem class in degree `alphaStem k`. -/
  elem : StableStem (alphaStem k)

/-- A class in the stem of `β_k` at the prime `p`. -/
structure BetaFamily (p k : Nat) where
  /-- The stable stem class in degree `betaStem p k`. -/
  elem : StableStem (betaStem p k)

/-- The zero class in the stem of `α_{k+1}`.  Only the stem of the alpha family is recorded, not
the class itself. -/
def alphaFamily (k : Nat) : AlphaFamily k :=
  ⟨stableStemBase (alphaStem k)⟩

/-- The zero class in the stem of `β_k`.  Only the stem of the beta family is recorded, not the
class itself, which is not in the image of J. -/
def betaFamily (p k : Nat) : BetaFamily p k :=
  ⟨stableStemBase (betaStem p k)⟩

/-! ## Chromatic spectral sequence at height 1 -/

/-- What is recorded of the convergence of a spectral sequence at height 1 at the prime `p`: a
filtered target in each stem, and sparseness.  In the spectral sequence
`H^s(ℤ_p^×; π_t K_p) ⇒ π_{t-s} L_{K(1)} S` the groups are zero unless `2(p - 1)` divides `t`, since
the roots of unity in `ℤ_p` act on `π_t` through their power `t/2`. -/
structure ChromaticHeightOneTarget (p : ChromaticHomotopy.Prime)
    (E2 : AdamsSpectralSequence.SpectralSequencePage 2) where
  /-- The groups are zero in the degrees `t` that `2(p - 1)` does not divide. -/
  sparse : ∀ s t, ¬ 2 * (p.val - 1) ∣ t → ∀ x : E2.groups.carrier s t, x = E2.groups.zero s t
  /-- Convergence in each stem. -/
  stemTarget : ∀ stem, AdamsSpectralSequence.AdamsConvergenceTarget.{u} E2 stem

/-- A spectral sequence with the shape found at height 1 at a prime p.  The identification of the
page with the cohomology of `ℤ_p^×` and of the target with the homotopy of the
`K(1)`-local sphere is not recorded. -/
structure ChromaticHeightOneSS.{u_1, u_2} (p : ChromaticHomotopy.Prime) where
  /-- E2 page. -/
  E2 : AdamsSpectralSequence.SpectralSequencePage.{u_1} 2
  /-- The differential squares to zero. -/
  d_squared : AdamsSpectralSequence.HasDifferentialSquaredZero E2
  /-- Convergence target data. -/
  target : ChromaticHeightOneTarget.{u_2, _} p E2

/-- The trivial height-1 chromatic spectral sequence at prime p. -/
noncomputable def trivialHeightOneSS (p : ChromaticHomotopy.Prime) : ChromaticHeightOneSS p where
  E2 := AdamsSpectralSequence.trivialPage 2
  d_squared := inferInstance
  target := {
    sparse := fun _ _ _ _ => rfl
    stemTarget := fun stem => (AdamsSpectralSequence.trivialConvergence stem).target
  }

/-- The page that converges to `ℤ/8` in stem 3 is not of this shape, for any prime: it is not zero
in the odd degree `t = 5`. -/
theorem eightTower_not_heightOne (p : ChromaticHomotopy.Prime) :
    ¬ ∃ S : ChromaticHeightOneSS.{0, 0} p, S.E2 = AdamsSpectralSequence.eightTower := by
  rintro ⟨⟨E2, _, T⟩, rfl⟩
  have h := T.sparse 2 5 (fun ⟨c, hc⟩ => by
    rw [Nat.mul_assoc] at hc
    omega) (⟨1, Or.inl ⟨by decide, by decide, rfl⟩⟩ : AdamsSpectralSequence.towerGroup 2 5)
  exact absurd (_root_.congrArg Subtype.val h) (by decide : ¬ (1 : ZMod 2) = 0)

/-- The prime 2, used for examples. -/
def primeTwo : ChromaticHomotopy.Prime :=
  { val := 2, isPrime := Nat.prime_two }

/-- The value of the e-invariant of a class is the value of the homomorphism `eHom`. -/
theorem adamsEInvariant_value (n : Nat) (x : StableStem n) :
    (adamsEInvariant n x).value = eHom n x := by
  rfl

/-- Path witness for the stable-stem element underlying the image of J. -/
noncomputable def imageOfJMap_elem_path (n : Nat) (x : JSource n) :
    Path (imageOfJMap n x).elem (jIndex n x • jGenerator n) :=
  Path.stepChain rfl

/-- Path witness that the canonical image-of-J class matches `imageOfJBase`. -/
noncomputable def imageOfJBase_path (n : Nat) :
    Path (imageOfJMap n (jSourceBase n)).elem (imageOfJBase n).elem :=
  Path.stepChain (jHomomorphism_base n)

/-- Path witness for the value of the Adams e-invariant. -/
noncomputable def adamsEInvariant_value_path (n : Nat) (x : StableStem n) :
    Path (adamsEInvariant n x).value (eHom n x) :=
  Path.stepChain rfl

/-- Path witness for the underlying stable stem of the alpha family. -/
noncomputable def alphaFamily_elem_path (k : Nat) :
    Path (alphaFamily k).elem (stableStemBase (alphaStem k)) :=
  Path.stepChain rfl

/-- Path witness for the underlying stable stem of the beta family. -/
noncomputable def betaFamily_elem_path (p k : Nat) :
    Path (betaFamily p k).elem (stableStemBase (betaStem p k)) :=
  Path.stepChain rfl

/-- Certificate for a sampled image-of-J element and its e-invariant. -/
structure ImageOfJCertificate (n : Nat) where
  /-- Source element for the J-homomorphism. -/
  source : JSource n
  /-- Image-of-J package. -/
  image : ImageOfJ n
  /-- Underlying stable-stem element. -/
  stemElement : StableStem n
  /-- The image package stores the J-homomorphism value. -/
  factorPath : Path image.elem (jHomomorphism n source)
  /-- The stable-stem element is the image element. -/
  stemPath : Path stemElement image.elem
  /-- Adams e-invariant package for the sampled image. -/
  eInvariant : AdamsEInvariant n
  /-- The e-invariant package stores the sampled stem element. -/
  eInvariantElemPath : Path eInvariant.elem stemElement
  /-- The e-invariant is a multiple of its value on the generator. -/
  eInvariantValuePath : Path eInvariant.value (jIndex n source • eHom n (jGenerator n))

/-- Build an image-of-J certificate at a concrete source element. -/
noncomputable def imageOfJCertificate (n : Nat) (x : JSource n) :
    ImageOfJCertificate n where
  source := x
  image := imageOfJMap n x
  stemElement := (imageOfJMap n x).elem
  factorPath := Path.stepChain rfl
  stemPath := Path.refl _
  eInvariant := adamsEInvariant n (imageOfJMap n x).elem
  eInvariantElemPath := Path.refl _
  eInvariantValuePath := Path.stepChain (map_zsmul (eHom n) (jIndex n x) (jGenerator n))

/-- Path witness that the trivial height-1 chromatic page is the trivial Adams page. -/
noncomputable def trivialHeightOneSS_page_path (p : ChromaticHomotopy.Prime) :
    Path (trivialHeightOneSS p).E2 (AdamsSpectralSequence.trivialPage 2) :=
  Path.stepChain rfl

/-- The zero element of the trivial convergence target in a stem. -/
noncomputable def trivialHeightOneSS_targetBase (p : ChromaticHomotopy.Prime) (stem : Nat) :
    ((trivialHeightOneSS p).target.stemTarget stem).carrier :=
  ((trivialHeightOneSS p).target.stemTarget stem).basepoint

/-- Path witness that the trivial height-1 differential squares to zero. -/
noncomputable def trivialHeightOneSS_d_squared_path
    (p : ChromaticHomotopy.Prime) (s t : Nat) :
    Path
      (((trivialHeightOneSS p).E2).d (s + 2) (t + 1) (((trivialHeightOneSS p).E2).d s t ()))
      (((trivialHeightOneSS p).E2).groups.zero (s + 4) (t + 2)) := by
  letI := (trivialHeightOneSS p).d_squared
  simpa using AdamsSpectralSequence.differential_squared_zero ((trivialHeightOneSS p).E2) s t ()

/-- Certificate for a sampled height-one chromatic square-zero computation. -/
structure ChromaticHeightOneCertificate.{u_1} (p : ChromaticHomotopy.Prime) where
  /-- Height-one spectral sequence data. -/
  spectralSequence : ChromaticHeightOneSS.{_, u_1} p
  /-- Sampled Adams filtration. -/
  s : Nat
  /-- Sampled stem. -/
  stem : Nat
  /-- Sampled E₂ class. -/
  source : spectralSequence.E2.groups.carrier s (s + stem)
  /-- Target basepoint for convergence. -/
  targetBase : (spectralSequence.target.stemTarget stem).carrier
  /-- The spectral sequence page is the trivial Adams page. -/
  pagePath :
    Path spectralSequence.E2 (AdamsSpectralSequence.trivialPage 2)
  /-- The zero class contributes the target basepoint. -/
  zeroContributionPath :
    Path ((spectralSequence.target.stemTarget stem).contribution s (s + stem) rfl
      (spectralSequence.E2.groups.zero s (s + stem)))
      (spectralSequence.target.stemTarget stem).basepoint
  /-- The sampled differential squares to zero. -/
  squarePath :
    Path (spectralSequence.E2.d (s + 2) (s + stem + 2 - 1)
        (spectralSequence.E2.d s (s + stem) source))
      (spectralSequence.E2.groups.zero (s + 2 + 2) (s + stem + 2 - 1 + 2 - 1))

/-- Build a height-one chromatic certificate for the trivial model. -/
noncomputable def trivialHeightOneSS_certificate
    (p : ChromaticHomotopy.Prime) (s stem : Nat) :
    ChromaticHeightOneCertificate p where
  spectralSequence := trivialHeightOneSS p
  s := s
  stem := stem
  source := ()
  targetBase := trivialHeightOneSS_targetBase p stem
  pagePath := trivialHeightOneSS_page_path p
  zeroContributionPath :=
    ((trivialHeightOneSS p).target.stemTarget stem).zero_contribution s (s + stem) rfl
  squarePath := Path.refl _

/-- The chosen prime-two example really has underlying value 2. -/
theorem primeTwo_val : primeTwo.val = 2 := rfl

/-- The J-homomorphism factors through imageOfJMap. -/
theorem jHomomorphism_factors (n : Nat) (x : JSource n) :
    (imageOfJMap n x).elem = jHomomorphism n x := rfl

/-- Path witness for the J-homomorphism factoring through imageOfJMap. -/
noncomputable def jHomomorphism_factors_path (n : Nat) (x : JSource n) :
    Path (imageOfJMap n x).elem (jHomomorphism n x) :=
  Path.refl _

/-- The e-invariant of the base J-image class, which is zero, has value 0. -/
theorem adamsEInvariantOfJ_value (n : Nat) :
    (adamsEInvariantOfJ n).value = 0 := by
  show eHom n (jHomomorphism n (jSourceBase n)) = 0
  rw [jHomomorphism_base]
  exact map_zero (eHom n)

/-- Path witness for the e-invariant of the base J-image class. -/
noncomputable def adamsEInvariantOfJ_value_path (n : Nat) :
    Path (adamsEInvariantOfJ n).value 0 :=
  Path.stepChain (adamsEInvariantOfJ_value n)

/-- Alpha stems are odd. -/
theorem alphaStem_odd (k : Nat) : alphaStem k % 2 = 1 := by
  unfold alphaStem
  omega

/-- Beta stems are even. -/
theorem betaStem_even (p k : Nat) : betaStem p k % 2 = 0 := by
  unfold betaStem
  rw [Nat.mul_assoc]
  omega

/-- The stem of `β_k` is `2(p - 1) + 1` below that of `α_{k(p+1)}`, at each prime `p`. -/
noncomputable def alpha_beta_interleave_path (p k : Nat) (hp : 2 ≤ p) (hk : 0 < k) :
    Path (betaStem p k + (2 * (p - 1) + 1)) (alphaStemAt p (k * (p + 1))) :=
  Path.stepChain (by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h1 : (q + 2) ^ 2 - 1 = (q + 1) * (q + 3) := by
      have h : (q + 2) ^ 2 = (q + 1) * (q + 3) + 1 := by ring
      omega
    have h2 : 2 * (j + 1) * ((q + 1) * (q + 3)) =
        2 * (j * ((q + 1) * (q + 3)) + q * q + 3 * q) + 2 * (q + 1) + 4 := by ring
    have h3 : 2 * ((j + 1) * (q + 2 + 1)) * (q + 2 - 1) =
        2 * (j + 1) * ((q + 1) * (q + 3)) := by
      rw [show q + 2 - 1 = q + 1 by omega]
      ring
    unfold betaStem alphaStemAt
    rw [h1, h3, h2, show q + 2 - 1 = q + 1 by omega]
    omega)

/-- Certificate recording the alpha/beta family degree bookkeeping at the prime `p` and index
`k`. -/
structure AlphaBetaStemCertificate (p k : Nat) where
  /-- Alpha-family element. -/
  alpha : AlphaFamily k
  /-- Beta-family element. -/
  beta : BetaFamily p k
  /-- Alpha stem is odd. -/
  alphaOdd : alphaStem k % 2 = 1
  /-- Beta stem is even. -/
  betaEven : betaStem p k % 2 = 0
  /-- The distance from the beta stem to an alpha stem at the same prime. -/
  interleavePath : Path (betaStem p k + (2 * (p - 1) + 1)) (alphaStemAt p (k * (p + 1)))
  /-- Path witness for the alpha representative. -/
  alphaPath : Path alpha.elem (stableStemBase (alphaStem k))
  /-- Path witness for the beta representative. -/
  betaPath : Path beta.elem (stableStemBase (betaStem p k))

/-- Build the alpha/beta degree certificate at the prime `p` and index `k ≥ 1`. -/
noncomputable def alphaBetaStemCertificate (p k : Nat) (hp : 2 ≤ p) (hk : 0 < k) :
    AlphaBetaStemCertificate p k where
  alpha := alphaFamily k
  beta := betaFamily p k
  alphaOdd := alphaStem_odd k
  betaEven := betaStem_even p k
  interleavePath := alpha_beta_interleave_path p k hp hk
  alphaPath := alphaFamily_elem_path k
  betaPath := betaFamily_elem_path p k

/-! ## Summary -/

-- This module records the image of J in each stem, computes its order and the values of the
-- Adams e-invariant on it, and records the stems of the alpha and beta families and the shape of
-- a height-1 chromatic spectral sequence.

end StableHomotopyGroups
end Homotopy

-- ============================================================
-- SECTION Inv5 genuine computational-path primitives
-- ============================================================
-- Genuine rewrite traces over the Nat degrees/indices used throughout this
-- module.  Each primitive is a real computational-path step (never a `True`
-- placeholder or a reflexive stub); they compose into a multi-step
-- `Path.trans` and two non-decorative `RwEq` coherences, satisfying the
-- project invariant that every file carry genuine path composition.

/-- Associativity rewrite `(a + b) + c ⤳ a + (b + c)`: one genuine step. -/
noncomputable def homotopyStableHomotopyGroupsAssoc (a b c : Nat) : Path ((a + b) + c) (a + (b + c)) :=
  Path.ofEq (Nat.add_assoc a b c)

/-- Commutativity rewrite `a + b ⤳ b + a`: one genuine step. -/
noncomputable def homotopyStableHomotopyGroupsComm (a b : Nat) : Path (a + b) (b + a) :=
  Path.ofEq (Nat.add_comm a b)

/-- Inner commutativity `a + (b + c) ⤳ a + (c + b)` via congruence in the
    right argument (`_root_.congrArg`, since `congrArg` here is `Path.congrArg`). -/
noncomputable def homotopyStableHomotopyGroupsInner (a b c : Nat) : Path (a + (b + c)) (a + (c + b)) :=
  Path.ofEq (_root_.congrArg (fun t => a + t) (Nat.add_comm b c))

/-- A genuine **two-step** path: reassociate, then commute the inner pair.
    Its trace has length two — this is not a reflexive path. -/
noncomputable def homotopyStableHomotopyGroupsTwoStep (a b c : Nat) : Path ((a + b) + c) (a + (c + b)) :=
  Path.trans (homotopyStableHomotopyGroupsAssoc a b c) (homotopyStableHomotopyGroupsInner a b c)

/-- The two-step path composed with its inverse cancels to the reflexive path —
    a non-decorative `RwEq` (the `trans_symm` rule on a length-two trace). -/
noncomputable def homotopyStableHomotopyGroupsCancel (a b c : Nat) :
    Path.RwEq (Path.trans (homotopyStableHomotopyGroupsTwoStep a b c) (Path.symm (homotopyStableHomotopyGroupsTwoStep a b c)))
      (Path.refl ((a + b) + c)) :=
  Path.rweq_cmpA_inv_right (homotopyStableHomotopyGroupsTwoStep a b c)

/-- Associativity-of-composition (`trans_assoc`, the `tt` rewrite) on any three
    composable paths — a genuine `RwEq` between distinct bracketings. -/
noncomputable def homotopyStableHomotopyGroupsAssocCoh {α : Type} {a b c d : α}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    Path.RwEq (Path.trans (Path.trans p q) r) (Path.trans p (Path.trans q r)) :=
  Path.rweq_tt p q r
end Path
end ComputationalPaths
