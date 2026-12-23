/-
# Adams Spectral Sequence Foundations

This module provides the foundational structures for the Adams spectral sequence,
which computes stable homotopy groups from Ext groups.

## Mathematical Background

The Adams spectral sequence has:
- E₂^{s,t} = Ext^{s,t}_A(H^*(X), ℤ/p)
- Differential d_r : E_r^{s,t} → E_r^{s+r,t+r-1}
- Convergence: E_∞^{s,t} ⟹ πₜ₋ₛ(X)_p^∧

## Key Results

| Definition | Statement |
|------------|-----------|
| `BiGradedGroup` | Structure for bigraded abelian groups |
| `SpectralSequencePage` | E_r page with differential d_r |
| `differential_squared_zero` | d_r ∘ d_r = 0 |

## References

- Adams, "On the Structure and Applications of the Steenrod Algebra"
- Ravenel, "Complex Cobordism and Stable Homotopy Groups of Spheres"
- HoTT Book, Section 8.9
-/

import ComputationalPaths.Path.Homotopy.StableStems
import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths
namespace Path
namespace AdamsSpectralSequence

universe u

/-! ## Bigraded Groups

The Adams spectral sequence lives in a bigraded context.
-/

/-- A bigraded group is a family of types indexed by (s, t) ∈ ℤ × ℤ.
    We use ℕ × ℕ for simplicity in first-quadrant spectral sequences. -/
structure BiGradedGroup where
  /-- The carrier type at bidegree (s, t) -/
  carrier : Nat → Nat → Type u
  /-- Zero element at each bidegree -/
  zero : ∀ s t, carrier s t
  /-- Addition at each bidegree -/
  add : ∀ s t, carrier s t → carrier s t → carrier s t
  /-- Negation at each bidegree -/
  neg : ∀ s t, carrier s t → carrier s t
  /-- Addition is associative -/
  add_assoc : ∀ s t (a b c : carrier s t),
    Path (add s t (add s t a b) c) (add s t a (add s t b c))
  /-- Zero is left identity -/
  zero_add : ∀ s t (a : carrier s t),
    Path (add s t (zero s t) a) a
  /-- Zero is right identity -/
  add_zero : ∀ s t (a : carrier s t),
    Path (add s t a (zero s t)) a
  /-- Left inverse -/
  add_left_neg : ∀ s t (a : carrier s t),
    Path (add s t (neg s t a) a) (zero s t)
  /-- Right inverse -/
  add_right_neg : ∀ s t (a : carrier s t),
    Path (add s t a (neg s t a)) (zero s t)

namespace BiGradedGroup

variable (G : BiGradedGroup)

/-- Notation for the carrier at bidegree (s, t) -/
abbrev at_bidegree (s t : Nat) : Type u := G.carrier s t

end BiGradedGroup

/-! ## Spectral Sequence Page

A page E_r of a spectral sequence consists of a bigraded group
together with a differential d_r of bidegree (r, r-1).
-/

/-- A differential on a bigraded group with bidegree (r, r-1) -/
structure Differential (G : BiGradedGroup) (r : Nat) where
  /-- The differential map d_r : E_r^{s,t} → E_r^{s+r,t+r-1} -/
  map : ∀ s t, G.carrier s t → G.carrier (s + r) (t + r - 1)
  /-- d_r is a group homomorphism: preserves zero -/
  map_zero : ∀ s t,
    Path (map s t (G.zero s t)) (G.zero (s + r) (t + r - 1))
  /-- d_r is a group homomorphism: preserves addition -/
  map_add : ∀ s t (a b : G.carrier s t),
    Path (map s t (G.add s t a b))
      (G.add (s + r) (t + r - 1) (map s t a) (map s t b))

/-- A spectral sequence page E_r -/
structure SpectralSequencePage.{u_1} (r : Nat) where
  /-- The bigraded group -/
  groups : BiGradedGroup.{u_1}
  /-- The differential -/
  differential : Differential groups r

namespace SpectralSequencePage

variable {r : Nat} (E : SpectralSequencePage r)

/-- Shorthand for the differential map -/
abbrev d (s t : Nat) : E.groups.carrier s t → E.groups.carrier (s + r) (t + r - 1) :=
  E.differential.map s t

end SpectralSequencePage

/-! ## The Key Property: d ∘ d = 0

For spectral sequences, composing the differential twice gives zero.
This is what allows us to take homology.
-/

/-- Typeclass for spectral sequences where d ∘ d = 0 -/
class HasDifferentialSquaredZero {r : Nat} (E : SpectralSequencePage r) where
  /-- d_{s+r,t+r-1} ∘ d_{s,t} = 0 for all s, t -/
  d_squared_zero : ∀ s t (x : E.groups.carrier s t),
    Path (E.d (s + r) (t + r - 1) (E.d s t x))
      (E.groups.zero (s + r + r) (t + r - 1 + r - 1))

/-- The main theorem: d ∘ d = 0 -/
noncomputable def differential_squared_zero {r : Nat} (E : SpectralSequencePage r) 
    [h : HasDifferentialSquaredZero E] (s t : Nat) (x : E.groups.carrier s t) :
    Path (E.d (s + r) (t + r - 1) (E.d s t x))
      (E.groups.zero (s + r + r) (t + r - 1 + r - 1)) :=
  h.d_squared_zero s t x

/-- Concrete certificate for one sampled `d_r ∘ d_r = 0` computation. -/
structure DifferentialSquareCertificate {r : Nat} (E : SpectralSequencePage r) where
  /-- Source bidegree. -/
  s : Nat
  /-- Source internal degree. -/
  t : Nat
  /-- The sampled class in `E_r^{s,t}`. -/
  source : E.groups.carrier s t
  /-- The first differential value. -/
  firstDifferential : E.groups.carrier (s + r) (t + r - 1)
  /-- The second differential value. -/
  secondDifferential : E.groups.carrier (s + r + r) (t + r - 1 + r - 1)
  /-- The target zero class in the same bidegree as the second differential. -/
  targetZero : E.groups.carrier (s + r + r) (t + r - 1 + r - 1)
  /-- The recorded first value is the actual first differential. -/
  firstPath : Path firstDifferential (E.d s t source)
  /-- The recorded second value is the actual second differential. -/
  secondPath :
    Path secondDifferential (E.d (s + r) (t + r - 1) firstDifferential)
  /-- The recorded zero is the page zero. -/
  zeroPath : Path targetZero (E.groups.zero (s + r + r) (t + r - 1 + r - 1))
  /-- Computational certificate that the sampled double differential vanishes. -/
  squarePath :
    Path (E.d (s + r) (t + r - 1) (E.d s t source))
      (E.groups.zero (s + r + r) (t + r - 1 + r - 1))

/-- Build a square-zero certificate from the page typeclass witness. -/
noncomputable def differentialSquareCertificate {r : Nat} (E : SpectralSequencePage r)
    [HasDifferentialSquaredZero E] (s t : Nat) (x : E.groups.carrier s t) :
    DifferentialSquareCertificate E where
  s := s
  t := t
  source := x
  firstDifferential := E.d s t x
  secondDifferential := E.d (s + r) (t + r - 1) (E.d s t x)
  targetZero := E.groups.zero (s + r + r) (t + r - 1 + r - 1)
  firstPath := Path.refl _
  secondPath := Path.refl _
  zeroPath := Path.refl _
  squarePath := differential_squared_zero E s t x

/-! ## Connection to Stable Homotopy

The Adams spectral sequence connects Ext groups to stable homotopy.
The target is part of the data.  Its fields don't say that the `E_∞` page is the
associated graded of a filtration of the target, so they don't state convergence in
the usual sense.
-/

/-- Convergence target data for an Adams E₂ page and a fixed stem.
    Each bidegree with `t - s = stem` contributes to a chosen target carrier. -/
structure AdamsConvergenceTarget (E2 : SpectralSequencePage 2) (stem : Nat) where
  /-- The target stable stem carrier. -/
  carrier : Type u
  /-- Basepoint in the target carrier. -/
  basepoint : carrier
  /-- Contribution map from an E₂ term on the selected stem. -/
  contribution : ∀ s t, t - s = stem → E2.groups.carrier s t → carrier
  /-- The zero class contributes the target basepoint. -/
  zero_contribution : ∀ s t (h : t - s = stem),
    Path (contribution s t h (E2.groups.zero s t)) basepoint

/-- The Adams E₂ page converges to stable homotopy groups.
    This packages the chosen target and contribution maps rather than a bare
    placeholder type. -/
structure AdamsConvergence.{u_1, u_2} where
  /-- The E_2 page of the Adams spectral sequence -/
  E2 : SpectralSequencePage.{u_1} 2
  /-- E_2 satisfies d ∘ d = 0 -/
  d_squared : HasDifferentialSquaredZero E2
  /-- The stem we're computing -/
  stem : Nat
  /-- Statement that E_∞^{s,t} with t-s = stem contributes to πₛ_{stem} -/
  target : AdamsConvergenceTarget.{u_2, _} E2 stem

/-- Certificate tying an Adams convergence package to a sampled bidegree. -/
structure AdamsConvergenceCertificate.{u_1, u_2} where
  /-- The convergence package being certified. -/
  convergence : AdamsConvergence.{u_1, u_2}
  /-- Sampled Adams filtration. -/
  s : Nat
  /-- Sampled internal degree. -/
  t : Nat
  /-- Evidence that the sampled bidegree lies on the stored convergence stem. -/
  stemPath : t - s = convergence.stem
  /-- Sampled E₂ class. -/
  term : convergence.E2.groups.carrier s t
  /-- Its recorded contribution to the target. -/
  contributionValue : convergence.target.carrier
  /-- Path evidence for the recorded contribution. -/
  contributionPath :
    Path (convergence.target.contribution s t stemPath term) contributionValue
  /-- Zero contribution at the same bidegree. -/
  zeroContributionPath :
    Path (convergence.target.contribution s t stemPath
      (convergence.E2.groups.zero s t)) convergence.target.basepoint
  /-- The sampled square-zero differential certificate. -/
  squareCertificate : DifferentialSquareCertificate convergence.E2

/-! ## Example: Trivial Spectral Sequence

As a sanity check, we construct the trivial spectral sequence
where all groups are trivial.
-/

/-- The trivial bigraded group (all groups are Unit) -/
noncomputable def trivialBiGradedGroup : BiGradedGroup where
  carrier := fun _ _ => Unit
  zero := fun _ _ => ()
  add := fun _ _ _ _ => ()
  neg := fun _ _ _ => ()
  add_assoc := fun _ _ _ _ _ => Path.stepChain rfl
  zero_add := fun _ _ _ => Path.stepChain rfl
  add_zero := fun _ _ _ => Path.stepChain rfl
  add_left_neg := fun _ _ _ => Path.stepChain rfl
  add_right_neg := fun _ _ _ => Path.stepChain rfl

/-- The zero differential on the trivial group -/
noncomputable def trivialDifferential (r : Nat) : Differential trivialBiGradedGroup r where
  map := fun _ _ _ => ()
  map_zero := fun _ _ => Path.stepChain rfl
  map_add := fun _ _ _ _ => Path.stepChain rfl

/-- The trivial spectral sequence page -/
noncomputable def trivialPage (r : Nat) : SpectralSequencePage r where
  groups := trivialBiGradedGroup
  differential := trivialDifferential r

/-- The trivial page satisfies d ∘ d = 0 -/
noncomputable instance (r : Nat) : HasDifferentialSquaredZero (trivialPage r) where
  d_squared_zero := fun _ _ _ => Path.stepChain rfl

/-! ## Trivial convergence package -/

/-- A canonical convergence package built from the trivial Adams page. -/
noncomputable def trivialConvergence (stem : Nat) : AdamsConvergence where
  E2 := trivialPage 2
  d_squared := inferInstance
  stem := stem
  target := {
    carrier := Unit
    basepoint := ()
    contribution := fun _ _ _ _ => ()
    zero_contribution := fun _ _ _ => Path.stepChain rfl
  }

/-- The trivial convergence package remembers its stem parameter. -/
theorem trivialConvergence_stem (stem : Nat) :
    (trivialConvergence stem).stem = stem := rfl

/-- The trivial convergence package uses the trivial `E₂` page. -/
theorem trivialConvergence_page (stem : Nat) :
    (trivialConvergence stem).E2 = trivialPage 2 := rfl

/-- A chosen basepoint in the trivial convergence target. -/
noncomputable def trivialConvergence_targetBase (stem : Nat) :
    (trivialConvergence stem).target.carrier :=
  (trivialConvergence stem).target.basepoint

/-- The basepoint of the trivial convergence target is definitionally the unit point. -/
theorem trivialConvergence_targetBase_eq (stem : Nat) :
    trivialConvergence_targetBase stem = () := rfl

/-- Path witness that the trivial convergence differential squares to zero. -/
noncomputable def trivialConvergence_d_squared_path (stem s t : Nat) :
    Path
      (((trivialConvergence stem).E2).d (s + 2) (t + 1)
        (((trivialConvergence stem).E2).d s t ()))
      (((trivialConvergence stem).E2).groups.zero (s + 4) (t + 2)) := by
  letI := (trivialConvergence stem).d_squared
  simpa using differential_squared_zero ((trivialConvergence stem).E2) s t ()

/-- Square-zero certificate for the trivial Adams convergence page. -/
noncomputable def trivialConvergence_d_squared_certificate (stem s t : Nat) :
    DifferentialSquareCertificate ((trivialConvergence stem).E2) := by
  letI := (trivialConvergence stem).d_squared
  exact differentialSquareCertificate ((trivialConvergence stem).E2) s t ()

/-- Concrete convergence certificate for the trivial Adams page on the chosen stem. -/
noncomputable def trivialConvergence_certificate (stem : Nat) :
    AdamsConvergenceCertificate where
  convergence := trivialConvergence stem
  s := 0
  t := stem
  stemPath := Nat.sub_zero stem
  term := ()
  contributionValue := ()
  contributionPath := Path.stepChain rfl
  zeroContributionPath := Path.stepChain rfl
  squareCertificate := trivialConvergence_d_squared_certificate stem 0 stem

/-! ## Example: a page with a nonzero differential

All groups are the integers.  The differential `d₂` is the identity for `s ≡ 0, 1`
modulo `4` and zero for the other `s`. -/

/-- The integers in every bidegree. -/
noncomputable def intBiGradedGroup : BiGradedGroup where
  carrier := fun _ _ => Int
  zero := fun _ _ => 0
  add := fun _ _ a b => a + b
  neg := fun _ _ a => -a
  add_assoc := fun _ _ a b c => Path.stepChain (Int.add_assoc a b c)
  zero_add := fun _ _ a => Path.stepChain (Int.zero_add a)
  add_zero := fun _ _ a => Path.stepChain (Int.add_zero a)
  add_left_neg := fun _ _ a => Path.stepChain (Int.add_left_neg a)
  add_right_neg := fun _ _ a => Path.stepChain (Int.add_right_neg a)

/-- The differential that is the identity on every second pair of columns. -/
noncomputable def alternatingDifferential : Differential intBiGradedGroup 2 where
  map := fun s _ (x : Int) => if s % 4 < 2 then x else (0 : Int)
  map_zero := fun s _ => Path.stepChain (ite_self (0 : Int))
  map_add := fun s _ (a b : Int) => Path.stepChain (by
    show (if s % 4 < 2 then a + b else (0 : Int)) =
      (if s % 4 < 2 then a else 0) + (if s % 4 < 2 then b else 0)
    split <;> simp)

/-- The page with this differential. -/
noncomputable def alternatingPage : SpectralSequencePage 2 where
  groups := intBiGradedGroup
  differential := alternatingDifferential

/-- The value of its differential. -/
theorem alternatingPage_d (s t : Nat) (x : Int) :
    alternatingPage.d s t x = if s % 4 < 2 then x else (0 : Int) := rfl

/-- It squares to zero, as the columns `s` and `s + 2` are never both of the first
kind. -/
noncomputable instance : HasDifferentialSquaredZero alternatingPage where
  d_squared_zero := fun s _ (x : Int) => Path.stepChain (by
    show (if (s + 2) % 4 < 2 then (if s % 4 < 2 then x else (0 : Int)) else 0) = 0
    split
    · split
      · omega
      · rfl
    · rfl)

/-- The differential is not zero. -/
noncomputable def alternatingPage_d_one : Path (alternatingPage.d 0 1 (1 : Int)) (1 : Int) :=
  Path.stepChain rfl

/-- In the columns from `2` on, a class with differential zero is itself a
differential.  So these columns vanish on the next page. -/
theorem alternatingPage_exact (s t : Nat) (y : Int) :
    alternatingPage.d (s + 2) (t + 1) y = (0 : Int) ↔
      ∃ x : Int, alternatingPage.d s t x = y := by
  simp only [alternatingPage_d]
  by_cases h : s % 4 < 2
  · have h' : ¬ (s + 2) % 4 < 2 := by omega
    rw [if_neg h']
    exact ⟨fun _ => ⟨y, if_pos h⟩, fun _ => rfl⟩
  · have h' : (s + 2) % 4 < 2 := by omega
    rw [if_pos h']
    exact ⟨fun hy => ⟨0, (if_neg h).trans hy.symm⟩, fun ⟨_, hx⟩ => hx.symm.trans (if_neg h)⟩

/-- Multiplication by one in all columns respects the groups. -/
noncomputable def identityPage : SpectralSequencePage 2 where
  groups := intBiGradedGroup
  differential :=
    { map := fun _ _ x => x
      map_zero := fun _ _ => Path.refl _
      map_add := fun _ _ _ _ => Path.refl _ }

/-- It is not a page of a spectral sequence: its square is not zero. -/
theorem identityPage_not_squared_zero : ¬ Nonempty (HasDifferentialSquaredZero identityPage) := by
  rintro ⟨h⟩
  have h' : (1 : Int) = 0 := (h.d_squared_zero 0 0 (1 : Int)).toEq
  exact absurd h' (by decide)

end AdamsSpectralSequence
end Path
end ComputationalPaths
