/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.StableStems
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.PUnit

/-!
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
| `AdamsConvergenceTarget` | A filtered group whose graded pieces are cycles modulo boundaries |
| `eightTower` | Three copies of ℤ/2 that converge to ℤ/8, as in stem 3 at the prime 2 |
| `no_convergence_to_unit` | They do not converge to the zero group |

The E₂ page is given: Ext groups are not constructed, and neither are the later differentials.

## References

- Adams, "On the Structure and Applications of the Steenrod Algebra"
- Ravenel, "Complex Cobordism and Stable Homotopy Groups of Spheres"
- HoTT Book, Section 8.9
-/

namespace ComputationalPaths
namespace Path
namespace AdamsSpectralSequence

universe u

/-! ## Bigraded Groups

The Adams spectral sequence lives in a bigraded context.
-/

/-- A bigraded abelian group is a family of abelian groups indexed by (s, t) ∈ ℤ × ℤ.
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
  /-- Addition is commutative -/
  add_comm : ∀ s t (a b : carrier s t), Path (add s t a b) (add s t b a)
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

/-- A family of abelian groups of Mathlib as a bigraded group. -/
@[reducible] noncomputable def of (A : Nat → Nat → Type u) [∀ s t, AddCommGroup (A s t)] :
    BiGradedGroup where
  carrier := A
  zero := fun _ _ => 0
  add := fun _ _ a b => a + b
  neg := fun _ _ a => -a
  add_assoc := fun _ _ a b c => Path.stepChain (_root_.add_assoc a b c)
  add_comm := fun _ _ a b => Path.stepChain (_root_.add_comm a b)
  zero_add := fun _ _ a => Path.stepChain (_root_.zero_add a)
  add_zero := fun _ _ a => Path.stepChain (_root_.add_zero a)
  add_left_neg := fun _ _ a => Path.stepChain (_root_.neg_add_cancel a)
  add_right_neg := fun _ _ a => Path.stepChain (_root_.add_neg_cancel a)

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

The Adams spectral sequence connects Ext groups to stable homotopy.  It converges if the target
has a filtration whose graded pieces are the groups `E_∞^{s,t}` with `t - s` equal to the stem.
Only the E₂ page is given, so the permanent cycles and the classes that become boundaries on
some page are part of the data, and `E_∞` is their quotient.
-/

/-- Convergence of an Adams E₂ page, or a page `E_r`, to a group in a fixed stem.

The target has a decreasing filtration `F⁰ ⊇ F¹ ⊇ …` with intersection zero.  A permanent cycle
`x` in filtration `s` contributes an element of `Fˢ`, well defined modulo `Fˢ⁺¹`; this
is an isomorphism from cycles modulo boundaries to `Fˢ/Fˢ⁺¹`.  In the Adams spectral
sequence the target is the `p`-completion of the stem.  That the target is complete for the
filtration is not asked, so the target need not be determined by the page: an infinite tower
of copies of `ℤ/p` fits the integers as well as the `p`-adic integers. -/
structure AdamsConvergenceTarget {r : Nat} (E2 : SpectralSequencePage r) (stem : Nat) where
  /-- The target stable stem carrier. -/
  carrier : Type u
  /-- It is an abelian group. -/
  [group : AddCommGroup carrier]
  /-- The Adams filtration. -/
  filtration : Nat → AddSubgroup carrier
  /-- It begins with the whole group. -/
  filtration_zero : filtration 0 = ⊤
  /-- It decreases. -/
  filtration_le : ∀ s, filtration (s + 1) ≤ filtration s
  /-- The intersection is zero. -/
  filtration_inf : ∀ a, (∀ s, a ∈ filtration s) → a = 0
  /-- The classes that survive to `E_∞`. -/
  IsPermanentCycle : ∀ s t, E2.groups.carrier s t → Prop
  /-- Negatives of permanent cycles are permanent cycles. -/
  cycle_neg : ∀ s t x, IsPermanentCycle s t x → IsPermanentCycle s t (E2.groups.neg s t x)
  /-- Sums of permanent cycles are permanent cycles.  Zero is one by `boundary_cycle`, so they form
  a subgroup. -/
  cycle_add : ∀ s t x y, IsPermanentCycle s t x → IsPermanentCycle s t y →
    IsPermanentCycle s t (E2.groups.add s t x y)
  /-- The differential of the page is zero on them. -/
  cycle_d2 : ∀ s t x, IsPermanentCycle s t x → E2.d s t x = E2.groups.zero (s + r) (t + r - 1)
  /-- The classes that are boundaries on some page.  In the stem they form a subgroup, see
  `boundary_add` and `boundary_neg`. -/
  IsBoundary : ∀ s t, E2.groups.carrier s t → Prop
  /-- Zero is a boundary. -/
  boundary_zero : ∀ s t, IsBoundary s t (E2.groups.zero s t)
  /-- Boundaries are permanent cycles. -/
  boundary_cycle : ∀ s t x, IsBoundary s t x → IsPermanentCycle s t x
  /-- The values of the differential of the page are among them. -/
  boundary_d2 : ∀ s t x, IsBoundary (s + r) (t + r - 1) (E2.d s t x)
  /-- An element of the target for each E₂ class in the stem.  It is meaningful on permanent
  cycles, modulo higher filtration. -/
  contribution : ∀ s t, t = s + stem → E2.groups.carrier s t → carrier
  /-- The zero class contributes zero. -/
  zero_contribution : ∀ s t (h : t = s + stem),
    Path (contribution s t h (E2.groups.zero s t)) 0
  /-- A permanent cycle in filtration `s` contributes an element of `Fˢ`. -/
  contribution_mem : ∀ s t h x, IsPermanentCycle s t x → contribution s t h x ∈ filtration s
  /-- Contributions are additive modulo higher filtration. -/
  contribution_add : ∀ s t h x y, IsPermanentCycle s t x → IsPermanentCycle s t y →
    contribution s t h (E2.groups.add s t x y) - (contribution s t h x + contribution s t h y) ∈
      filtration (s + 1)
  /-- A permanent cycle has higher filtration exactly if it is a boundary. -/
  contribution_kernel : ∀ s t h x, IsPermanentCycle s t x →
    (contribution s t h x ∈ filtration (s + 1) ↔ IsBoundary s t x)
  /-- Every element of `Fˢ` comes from a permanent cycle, modulo higher filtration. -/
  contribution_surjective : ∀ s a, a ∈ filtration s →
    ∃ x, IsPermanentCycle s (s + stem) x ∧
      a - contribution s (s + stem) rfl x ∈ filtration (s + 1)

attribute [instance] AdamsConvergenceTarget.group

/-- The zero element of the target. -/
def AdamsConvergenceTarget.basepoint {r : Nat} {E2 : SpectralSequencePage r} {stem : Nat}
    (T : AdamsConvergenceTarget E2 stem) : T.carrier := 0

/-- If the target is zero, all permanent cycles in the stem are boundaries. -/
theorem AdamsConvergenceTarget.boundary_of_trivial {r : Nat} {E2 : SpectralSequencePage r}
    {stem : Nat}
    (T : AdamsConvergenceTarget E2 stem) (h : ∀ a : T.carrier, a = 0) (s : Nat)
    (x : E2.groups.carrier s (s + stem)) (hx : T.IsPermanentCycle s (s + stem) x) :
    T.IsBoundary s (s + stem) x :=
  (T.contribution_kernel s _ rfl x hx).1 (by
    rw [h (T.contribution s (s + stem) rfl x)]
    exact zero_mem _)

/-- In the stem the sum of two boundaries is a boundary. -/
theorem AdamsConvergenceTarget.boundary_add {r : Nat} {E2 : SpectralSequencePage r} {stem : Nat}
    (T : AdamsConvergenceTarget E2 stem) (s : Nat) (x y : E2.groups.carrier s (s + stem))
    (hx : T.IsBoundary s _ x) (hy : T.IsBoundary s _ y) :
    T.IsBoundary s _ (E2.groups.add s _ x y) := by
  have cx := T.boundary_cycle _ _ _ hx
  have cy := T.boundary_cycle _ _ _ hy
  refine (T.contribution_kernel s _ rfl _ (T.cycle_add _ _ _ _ cx cy)).1 ?_
  have h := T.contribution_add s _ rfl x y cx cy
  have h' := (T.filtration (s + 1)).add_mem ((T.contribution_kernel s _ rfl x cx).2 hx)
    ((T.contribution_kernel s _ rfl y cy).2 hy)
  have h2 := (T.filtration (s + 1)).add_mem h h'
  rwa [sub_add_cancel] at h2

/-- The negative of a boundary is a boundary.  So in the stem `E_∞`, the permanent cycles modulo
the boundaries, is a quotient group. -/
theorem AdamsConvergenceTarget.boundary_neg {r : Nat} {E2 : SpectralSequencePage r} {stem : Nat}
    (T : AdamsConvergenceTarget E2 stem) (s : Nat) (x : E2.groups.carrier s (s + stem))
    (hx : T.IsBoundary s _ x) : T.IsBoundary s _ (E2.groups.neg s _ x) := by
  have cx := T.boundary_cycle _ _ _ hx
  have cn := T.cycle_neg _ _ _ cx
  refine (T.contribution_kernel s _ rfl _ cn).1 ?_
  have h := T.contribution_add s _ rfl _ x cn cx
  rw [(E2.groups.add_left_neg s _ x).toEq, (T.zero_contribution s _ rfl).toEq] at h
  have h1 := (T.filtration (s + 1)).neg_mem
    ((T.filtration (s + 1)).add_mem h ((T.contribution_kernel s _ rfl x cx).2 hx))
  have e : ∀ a b : T.carrier, -(0 - (a + b) + b) = a := fun a b => by
    rw [zero_sub, neg_add, neg_neg, add_neg_cancel_right]
  rwa [e] at h1

/-- If no permanent cycle in the stem survives, the target is zero, provided that the filtration
is finite. -/
theorem AdamsConvergenceTarget.trivial_of_boundary {r : Nat} {E2 : SpectralSequencePage r}
    {stem : Nat}
    (T : AdamsConvergenceTarget E2 stem) (N : Nat) (hN : T.filtration N = ⊥)
    (h : ∀ s x, T.IsPermanentCycle s (s + stem) x → T.IsBoundary s (s + stem) x) (a : T.carrier) :
    a = 0 := by
  have key : ∀ s, a ∈ T.filtration s := by
    intro s
    induction s with
    | zero => rw [T.filtration_zero]; trivial
    | succ s ih =>
        obtain ⟨x, hx, hax⟩ := T.contribution_surjective s a ih
        have h1 := (T.contribution_kernel s _ rfl x hx).2 (h s x hx)
        have h2 := (T.filtration (s + 1)).add_mem hax h1
        rwa [sub_add_cancel] at h2
  have h1 := key N
  rwa [hN, AddSubgroup.mem_bot] at h1

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- An Adams E₂ page with a group to which it converges in one stem.  That the page is an Ext
    group over the Steenrod algebra and that the target is a stable homotopy group is not
    recorded. -/
structure AdamsConvergence.{u_1, u_2} where
  /-- The E_2 page of the Adams spectral sequence -/
  E2 : SpectralSequencePage.{u_1} 2
  /-- E_2 satisfies d ∘ d = 0 -/
  d_squared : HasDifferentialSquaredZero E2
  /-- The stem we're computing -/
  stem : Nat
  /-- The filtered target with E_∞^{s,t}, t-s = stem, as graded pieces -/
  target : AdamsConvergenceTarget.{u_2, _} E2 stem

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- Certificate tying an Adams convergence package to a sampled bidegree. -/
structure AdamsConvergenceCertificate.{u_1, u_2} where
  /-- The convergence package being certified. -/
  convergence : AdamsConvergence.{u_1, u_2}
  /-- Sampled Adams filtration. -/
  s : Nat
  /-- Sampled internal degree. -/
  t : Nat
  /-- Evidence that the sampled bidegree lies on the stored convergence stem. -/
  stemPath : t = s + convergence.stem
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
  add_comm := fun _ _ _ _ => Path.stepChain rfl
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
    group := inferInstance
    filtration := fun _ => ⊤
    filtration_zero := rfl
    filtration_le := fun _ => le_refl _
    filtration_inf := fun _ _ => rfl
    IsPermanentCycle := fun _ _ _ => True
    cycle_neg := fun _ _ _ _ => trivial
    cycle_add := fun _ _ _ _ _ _ => trivial
    cycle_d2 := fun _ _ _ _ => rfl
    IsBoundary := fun _ _ _ => True
    boundary_zero := fun _ _ => trivial
    boundary_cycle := fun _ _ _ _ => trivial
    boundary_d2 := fun _ _ _ => trivial
    contribution := fun _ _ _ _ => ()
    zero_contribution := fun _ _ _ => Path.stepChain rfl
    contribution_mem := fun _ _ _ _ _ => trivial
    contribution_add := fun _ _ _ _ _ _ _ => trivial
    contribution_kernel := fun _ _ _ _ _ => Iff.rfl
    contribution_surjective := fun _ _ _ => ⟨(), trivial, trivial⟩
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
  stemPath := (Nat.zero_add stem).symm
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
  add_comm := fun _ _ a b => Path.stepChain (Int.add_comm a b)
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

/-! ## Example: a tower of height three

At the prime 2 the third stem of the sphere is `ℤ/8`.  On the E₂ page it is seen as three copies
of `ℤ/2` in filtrations 1, 2 and 3, joined by multiplication by `h₀`.  Here are such a page
and its convergence.  That this is the part in stem 3 of the Adams spectral sequence is not
proved. -/

/-- `ℤ/2` for `1 ≤ s ≤ 3` and `t = s + 3`, and zero elsewhere. -/
def towerGroup (s t : Nat) : AddSubgroup (ZMod 2) where
  carrier := { x | (1 ≤ s ∧ s ≤ 3 ∧ t = s + 3) ∨ x = 0 }
  zero_mem' := Or.inr rfl
  add_mem' := by
    rintro a b (h | rfl) hb
    · exact Or.inl h
    · rcases hb with h | rfl
      · exact Or.inl h
      · exact Or.inr (add_zero 0)
  neg_mem' := by
    rintro a (h | rfl)
    · exact Or.inl h
    · exact Or.inr neg_zero

/-- The page with these groups and zero differential. -/
@[reducible] noncomputable def eightTower : SpectralSequencePage 2 where
  groups := BiGradedGroup.of fun s t => towerGroup s t
  differential :=
    { map := fun s t _ => (0 : towerGroup (s + 2) (t + 2 - 1))
      map_zero := fun _ _ => Path.refl _
      map_add := fun _ _ _ _ => Path.stepChain (add_zero (0 : towerGroup _ _)).symm }

noncomputable instance : HasDifferentialSquaredZero eightTower where
  d_squared_zero := fun _ _ _ => Path.refl _

/-- The filtration of `ℤ/8` by the multiples of `1, 1, 2, 4, 0, 0, …`. -/
def eightFiltration (s : Nat) : AddSubgroup (ZMod 8) where
  carrier := { a | ∃ c : ZMod 8, a = 2 ^ (s - 1) * c }
  zero_mem' := ⟨0, (mul_zero _).symm⟩
  add_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨c', rfl⟩
    exact ⟨c + c', (mul_add _ _ _).symm⟩
  neg_mem' := by
    rintro _ ⟨c, rfl⟩
    exact ⟨-c, (mul_neg _ _).symm⟩

theorem mem_eightFiltration_four (a : ZMod 8) (s : Nat) (hs : 4 ≤ s) :
    a ∈ eightFiltration s ↔ a = 0 := by
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 4 := ⟨s - 4, by omega⟩
    rw [show k + 4 - 1 = 3 + k by omega, pow_add, show (2 : ZMod 8) ^ 3 = 0 by decide, zero_mul,
      zero_mul]
  · rintro rfl
    exact zero_mem _

/-- The page converges to `ℤ/8` in stem 3.  The generator of filtration `s` contributes
`2ˢ⁻¹`. -/
noncomputable def eightTowerConvergence : AdamsConvergenceTarget eightTower 3 where
  carrier := ZMod 8
  filtration := eightFiltration
  filtration_zero := by
    ext a
    exact ⟨fun _ => trivial, fun _ => ⟨a, (one_mul a).symm⟩⟩
  filtration_le := by
    rintro s _ ⟨c, rfl⟩
    cases s with
    | zero => exact ⟨c, rfl⟩
    | succ s => exact ⟨2 * c, by
        show 2 ^ (s + 1) * c = 2 ^ s * (2 * c)
        rw [pow_succ, mul_assoc]⟩
  filtration_inf := fun a h => (mem_eightFiltration_four a 4 (le_refl 4)).1 (h 4)
  IsPermanentCycle := fun _ _ _ => True
  cycle_neg := fun _ _ _ _ => trivial
  cycle_add := fun _ _ _ _ _ _ => trivial
  cycle_d2 := fun _ _ _ _ => rfl
  IsBoundary := fun s t x => x = (0 : towerGroup s t)
  boundary_zero := fun _ _ => rfl
  boundary_cycle := fun _ _ _ _ => trivial
  boundary_d2 := fun _ _ _ => rfl
  contribution := fun s _ _ x =>
    2 ^ (s - 1) * (ZMod.val (n := 2) (show towerGroup _ _ from x).1 : ZMod 8)
  zero_contribution := fun s _ _ => Path.stepChain (by
    show (2 : ZMod 8) ^ (s - 1) * ((ZMod.val (0 : ZMod 2) : Nat) : ZMod 8) = 0
    rw [ZMod.val_zero, Nat.cast_zero, mul_zero])
  contribution_mem := fun _ _ _ _ _ => ⟨_, rfl⟩
  contribution_add := by
    rintro s t rfl ⟨x, hx⟩ ⟨y, hy⟩ _ _
    show (2 : ZMod 8) ^ (s - 1) * (ZMod.val (x + y) : ZMod 8) -
      (2 ^ (s - 1) * (ZMod.val x : ZMod 8) + 2 ^ (s - 1) * (ZMod.val y : ZMod 8)) ∈ _
    rcases hx with hx | rfl
    · obtain ⟨h1, _, _⟩ := hx
      obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
      have key : ∀ x y : ZMod 2, ∃ c : ZMod 8,
          (ZMod.val (x + y) : ZMod 8) - ((ZMod.val x : ZMod 8) + (ZMod.val y : ZMod 8)) =
            2 * c := by
        decide
      obtain ⟨c, hc⟩ := key x y
      refine ⟨c, ?_⟩
      show 2 ^ k * (ZMod.val (x + y) : ZMod 8) -
        (2 ^ k * (ZMod.val x : ZMod 8) + 2 ^ k * (ZMod.val y : ZMod 8)) = 2 ^ (k + 1) * c
      rw [← mul_add, ← mul_sub, hc, pow_succ, mul_assoc]
    · rw [zero_add, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_add, sub_self]
      exact zero_mem _
  contribution_kernel := by
    rintro s t rfl ⟨x, hx⟩ _
    constructor
    · intro h
      refine Subtype.ext ?_
      rcases hx with ⟨h1, h2, _⟩ | hx
      · obtain ⟨c, hc⟩ := h
        have key : ∀ s : Fin 4, 1 ≤ s.1 → ∀ (x : ZMod 2) (c : ZMod 8),
            2 ^ (s.1 - 1) * (ZMod.val x : ZMod 8) = 2 ^ (s.1 + 1 - 1) * c → x = 0 := by
          decide
        exact key ⟨s, by omega⟩ h1 x c hc
      · exact hx
    · intro h
      obtain rfl : x = 0 := _root_.congrArg Subtype.val h
      show (2 : ZMod 8) ^ (s - 1) * ((ZMod.val (0 : ZMod 2) : Nat) : ZMod 8) ∈ _
      rw [ZMod.val_zero, Nat.cast_zero, mul_zero]
      exact zero_mem _
  contribution_surjective := by
    rintro s _ ⟨c, rfl⟩
    by_cases hs : 1 ≤ s ∧ s ≤ 3
    · have key : ∀ c : ZMod 8, ∃ (x : ZMod 2) (d : ZMod 8), c = (ZMod.val x : ZMod 8) + 2 * d := by
        decide
      obtain ⟨x, d, hd⟩ := key c
      refine ⟨(⟨x, Or.inl ⟨hs.1, hs.2, rfl⟩⟩ : towerGroup s (s + 3)), trivial, d, ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
      show 2 ^ k * c - 2 ^ k * (ZMod.val x : ZMod 8) = 2 ^ (k + 1) * d
      rw [hd, mul_add, add_sub_cancel_left, pow_succ, mul_assoc]
    · refine ⟨(0 : towerGroup s (s + 3)), trivial, ?_⟩
      show 2 ^ (s - 1) * c - 2 ^ (s - 1) * ((ZMod.val (0 : ZMod 2) : Nat) : ZMod 8) ∈ _
      rw [ZMod.val_zero, Nat.cast_zero, mul_zero, sub_zero]
      rcases Nat.eq_zero_or_pos s with rfl | h0
      · exact ⟨c, rfl⟩
      · refine (mem_eightFiltration_four _ _ (by omega)).2 ?_
        exact (mem_eightFiltration_four _ s (by omega)).1 ⟨c, rfl⟩

/-- The page does not converge to the zero group, if all its classes are permanent cycles and
none of the nonzero ones is a boundary. -/
theorem no_convergence_to_unit :
    ¬ ∃ T : AdamsConvergenceTarget eightTower 3, (∀ a : T.carrier, a = 0) ∧
      (∀ s t x, T.IsPermanentCycle s t x) ∧ ∀ s t x, T.IsBoundary s t x → x =
      (0 : towerGroup s t) := by
  rintro ⟨T, h0, h1, h2⟩
  let x : towerGroup 1 (1 + 3) := ⟨1, Or.inl ⟨by decide, by decide, rfl⟩⟩
  have h := h2 1 (1 + 3) x (T.boundary_of_trivial h0 1 x (h1 _ _ _))
  exact absurd (_root_.congrArg Subtype.val h) (by decide : ¬ (1 : ZMod 2) = 0)

end AdamsSpectralSequence
end Path
end ComputationalPaths
