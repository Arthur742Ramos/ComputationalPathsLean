/-
# Chromatic Homotopy Theory via Computational Paths

This module formalizes chromatic homotopy theory with Path-valued chromatic
filtration, Morava K-theories, Morava E-theories, chromatic convergence,
and monochromatic layers.

## Mathematical Background

Chromatic homotopy theory organizes stable homotopy theory by height:
- **Morava K-theories** K(n): detect chromatic height n phenomena
- **Morava E-theories** E(n): Lubin-Tate spectra, Landweber exact
- **Chromatic filtration**: L_n S → … → L_1 S → L_0 S = S_ℚ
- **Monochromatic layers**: M_n S = fib(L_n S → L_{n-1} S)
- **Chromatic convergence**: X ≃ holim_n L_n X for finite spectra

## Main results

- `moravaK`: the coefficients of K(n), in which `v_n` is invertible
- `acyclicSubcategory`: the K(n)-acyclic finite spectra form a thick subcategory
- `dimensionModel_classified`: the thick subcategories of a model with one height

## References

- Ravenel, "Nilpotence and Periodicity in Stable Homotopy Theory"
- Hopkins–Smith, "Nilpotence and Stable Homotopy Theory II"
- Lurie, "Chromatic Homotopy Theory" (lecture notes)
-/

import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.ZMod.Basic

namespace ComputationalPaths
namespace Path
namespace Topology
namespace ChromaticHomotopyPaths

universe u

/-! ## Morava K-theories -/

/-- Morava K-theory K(n) at a prime p. -/
structure MoravaKTheory where
  /-- The prime. -/
  prime : Nat
  /-- Primality. -/
  isPrime : prime.Prime
  /-- The height n ≥ 0 (K(0) = Hℚ, K(∞) = H𝔽_p). -/
  height : Nat
  /-- Coefficient ring K(n)_* = 𝔽_p[v_n, v_n⁻¹] with |v_n| = 2(p^n - 1). -/
  coeffRing : Type u
  /-- The periodicity generator v_n. -/
  vn : coeffRing
  /-- Ring multiplication. -/
  mul : coeffRing → coeffRing → coeffRing
  /-- Ring unit. -/
  one : coeffRing
  /-- The inverse of v_n. -/
  vn_inv : coeffRing
  /-- v_n · v_n⁻¹ = 1. -/
  vn_invertible : Path (mul vn vn_inv) one

/-- The degree `2(pⁿ - 1)` of `v_n`. -/
def vnDegree (p n : Nat) : Nat :=
  2 * (p ^ n - 1)

/-- The coefficients of K(n) at the prime `p`: Laurent polynomials in an element of
degree 1, with `v_n` in degree `2(pⁿ - 1)`. -/
noncomputable def moravaK (p n : Nat) (hp : p.Prime) : MoravaKTheory.{0} where
  prime := p
  isPrime := hp
  height := n
  coeffRing := LaurentPolynomial (ZMod p)
  vn := LaurentPolynomial.T (vnDegree p n)
  mul := fun a b => a * b
  one := 1
  vn_inv := LaurentPolynomial.T (-(vnDegree p n : ℤ))
  vn_invertible := Path.stepChain (by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero])

/-- At the prime 2 the degrees of `v₁`, `v₂` and `v₃` are 2, 6 and 14. -/
theorem vnDegree_two : (vnDegree 2 1, vnDegree 2 2, vnDegree 2 3) = (2, 6, 14) := by
  decide

/-- `v_n` has positive degree above height 0, so it is not the unit. -/
theorem moravaK_vn_ne_one (p n : Nat) (hp : p.Prime) (hn : 0 < n) :
    (moravaK p n hp).vn ≠ (moravaK p n hp).one := by
  intro h
  have : Fact p.Prime := ⟨hp⟩
  have h1 : (LaurentPolynomial.T (vnDegree p n) : LaurentPolynomial (ZMod p)) =
      LaurentPolynomial.T 0 := h
  have h2 : (vnDegree p n : ℤ) = 0 := by
    have h3 := _root_.congrArg LaurentPolynomial.degree h1
    rw [LaurentPolynomial.degree_T, LaurentPolynomial.degree_T] at h3
    exact_mod_cast h3
  have h4 : 1 < p ^ n := Nat.one_lt_pow (by omega) hp.one_lt
  have h5 : vnDegree p n = 0 := by exact_mod_cast h2
  unfold vnDegree at h5
  omega

/-- The integers can't be the coefficients of a Morava K-theory with `v_n = 2`. -/
theorem two_not_vn (K : MoravaKTheory.{0}) (e : K.coeffRing → Int)
    (h1 : e K.one = 1) (h2 : e K.vn = 2) (hm : ∀ a b, e (K.mul a b) = e a * e b) :
    False := by
  have h := _root_.congrArg e K.vn_invertible.toEq
  rw [hm, h1, h2] at h
  omega

/-- Morava E-theory (Lubin-Tate theory) E_n at height n. -/
structure MoravaETheory where
  /-- The prime. -/
  prime : Nat
  /-- The height. -/
  height : Nat
  /-- Coefficient ring E(n)_* = W(𝔽_{p^n})⟦u₁,…,u_{n-1}⟧[u,u⁻¹]. -/
  coeffRing : Type u
  /-- Ring multiplication. -/
  mul : coeffRing → coeffRing → coeffRing
  /-- Ring zero. -/
  zero : coeffRing
  /-- Deformation parameters u_1, …, u_{n-1}. -/
  deformParam : Fin height → coeffRing
  /-- Periodicity element u. -/
  periodicity : coeffRing

/-! ## Chromatic Filtration -/

/-- A spectrum in the chromatic filtration. -/
structure ChromSpec where
  /-- Carrier type at each level. -/
  level : Nat → Type u
  /-- Basepoint. -/
  base : (n : Nat) → level n
  /-- Structure maps. -/
  structureMap : (n : Nat) → level n → level (n + 1)

/-- The n-th chromatic localization L_n X. -/
structure ChromLoc (n : Nat) (source : ChromSpec.{u}) where
  /-- The localized spectrum L_n X. -/
  target : ChromSpec.{u}
  /-- The localization map X → L_n X. -/
  locMap : (k : Nat) → source.level k → target.level k

/-- The chromatic tower: L_n X → L_{n-1} X. -/
structure ChromTower where
  /-- The spectrum X. -/
  spectrum : ChromSpec.{u}
  /-- Localization at each height. -/
  localization : (n : Nat) → ChromLoc.{u} n spectrum
  /-- Tower maps L_{n+1} X → L_n X. -/
  towerMap : (n : Nat) → (k : Nat) →
    (localization (n + 1)).target.level k → (localization n).target.level k

/-! ## Monochromatic Layers -/

/-- The n-th monochromatic layer M_n X = fib(L_n X → L_{n-1} X). -/
structure MonochromaticLayer (n : Nat) where
  /-- The chromatic tower data. -/
  tower : ChromTower.{u}
  /-- The fiber type at each level. -/
  fiberLevel : Nat → Type u
  /-- Inclusion of the fiber into L_{n+1} X. -/
  inclusion : (k : Nat) → fiberLevel k → (tower.localization (n + 1)).target.level k
  /-- Projection to L_n X composed with inclusion is trivial. -/
  fiber_property : (k : Nat) → (x : fiberLevel k) →
    Path (tower.towerMap n k (inclusion k x))
         ((tower.localization n).target.base k)

/-- Monochromatic layer is K(n)-local. -/
structure MonochromaticKnLocal (n : Nat) extends MonochromaticLayer.{u} n where
  /-- The relevant Morava K-theory. -/
  ktheory : MoravaKTheory.{u}
  /-- Height matches. -/
  height_match : ktheory.height = n + 1

/-! ## Chromatic Convergence -/

/-- Chromatic convergence: X ≃ holim_n L_n X for finite p-local spectra. -/
structure ChromConv where
  /-- The finite spectrum X. -/
  spectrum : ChromSpec.{u}
  /-- The chromatic tower. -/
  tower : ChromTower.{u}
  /-- The homotopy limit holim_n L_n X. -/
  holim : ChromSpec.{u}
  /-- X maps to the homotopy limit. -/
  toHolim : (k : Nat) → spectrum.level k → holim.level k
  /-- The map is an equivalence (backward). -/
  fromHolim : (k : Nat) → holim.level k → spectrum.level k
  /-- Left inverse. -/
  left_inv : ∀ k x, Path (fromHolim k (toHolim k x)) x
  /-- Right inverse. -/
  right_inv : ∀ k x, Path (toHolim k (fromHolim k x)) x

/-- Chromatic convergence equivalence at each level. -/
noncomputable def chromatic_conv_equiv (C : ChromConv.{u}) :
    ∀ k x, Path (C.fromHolim k (C.toHolim k x)) x :=
  C.left_inv

/-! ## ChromStep Inductive -/

/-- Rewrite steps for chromatic convergence. -/
inductive ChromStep {T : ChromConv.{u}} :
    {k : Nat} → T.spectrum.level k → T.spectrum.level k → Type (u + 1)
  | convergence_retract (k : Nat) (x : T.spectrum.level k) :
      ChromStep (T.fromHolim k (T.toHolim k x)) x

/-- Interpret a ChromStep as a Path. -/
noncomputable def chromStepPath {T : ChromConv.{u}} {k : Nat}
    {a b : T.spectrum.level k} : ChromStep a b → Path a b
  | ChromStep.convergence_retract k x => T.left_inv k x

/-- Compose two chromatic steps. -/
noncomputable def chrom_steps_compose {T : ChromConv.{u}} {k : Nat}
    {a b c : T.spectrum.level k}
    (s1 : ChromStep a b) (s2 : ChromStep b c) : Path a c :=
  Path.trans (chromStepPath s1) (chromStepPath s2)

/-! ## Thick subcategories -/

/-- Finite spectra with the dimensions of their Morava K-theories.  The two relations
are cofibre sequences and retracts. -/
structure FiniteSpectra where
  /-- The finite `p`-local spectra. -/
  Obj : Type u
  /-- `cofib X Y Z` says that `X → Y → Z` is a cofibre sequence. -/
  cofib : Obj → Obj → Obj → Prop
  /-- `retract X Y` says that `X` is a retract of `Y`. -/
  retract : Obj → Obj → Prop
  /-- The dimension of `K(n)_* X`. -/
  dim : Nat → Obj → Nat
  /-- The long exact sequence bounds the dimension of each term by the other two. -/
  dim_cofib : ∀ n {X Y Z}, cofib X Y Z → dim n Y ≤ dim n X + dim n Z ∧
    dim n X ≤ dim n Y + dim n Z ∧ dim n Z ≤ dim n X + dim n Y
  /-- The K-theory of a retract is a summand. -/
  dim_retract : ∀ n {X Y}, retract X Y → dim n X ≤ dim n Y

/-- A thick subcategory of finite spectra. -/
structure ThickSubcategory (S : FiniteSpectra.{u}) where
  /-- Membership predicate. -/
  mem : S.Obj → Prop
  /-- If two terms of a cofibre sequence are members, so is the third. -/
  closed_cofib : ∀ {X Y Z}, S.cofib X Y Z → (mem X → mem Z → mem Y) ∧
    (mem Y → mem Z → mem X) ∧ (mem X → mem Y → mem Z)
  /-- Closed under retracts. -/
  closed_retract : ∀ {X Y}, S.retract X Y → mem Y → mem X

/-- The spectra whose `K(n)`-homology vanishes form a thick subcategory. -/
def acyclicSubcategory (S : FiniteSpectra.{u}) (n : Nat) : ThickSubcategory S where
  mem := fun X => S.dim n X = 0
  closed_cofib := fun h => by
    have hd := S.dim_cofib n h
    refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩ <;> omega
  closed_retract := fun h hY => by
    have hd := S.dim_retract n h
    omega

/-- The Hopkins-Smith classification: every thick subcategory that is not everything
consists of the acyclics of some K(n). -/
structure ThickClassification (S : FiniteSpectra.{u}) where
  /-- The height for each proper thick subcategory. -/
  height : (C : ThickSubcategory S) → (∃ X, ¬ C.mem X) → Nat
  /-- The members are the acyclics. -/
  classified : ∀ C h X, C.mem X ↔ S.dim (height C h) X = 0

/-- A model with a single height, in which a spectrum is given by its dimension. -/
def dimensionModel : FiniteSpectra.{0} where
  Obj := Nat
  cofib := fun x y z => y ≤ x + z ∧ x ≤ y + z ∧ z ≤ x + y
  retract := fun x y => x ≤ y
  dim := fun _ x => x
  dim_cofib := fun _ {_ _ _} h => h
  dim_retract := fun _ {_ _} h => h

/-- There the spectra with dimension at most 1 don't form a thick subcategory: two of
them have an extension of dimension 2. -/
theorem dim_le_one_not_thick :
    ¬ ∃ C : ThickSubcategory dimensionModel, ∀ x : Nat, C.mem x ↔ x ≤ 1 := by
  rintro ⟨C, h⟩
  have hc : dimensionModel.cofib (1 : Nat) (2 : Nat) (1 : Nat) := by
    show 2 ≤ 1 + 1 ∧ 1 ≤ 2 + 1 ∧ 1 ≤ 1 + 2
    omega
  have h2 := (C.closed_cofib hc).1 ((h 1).2 (le_refl 1)) ((h 1).2 (le_refl 1))
  have h3 : (2 : Nat) ≤ 1 := (h 2).1 h2
  omega

/-- In the model the classification holds: a thick subcategory with a member of positive
dimension contains everything. -/
theorem dimensionModel_classified (C : ThickSubcategory dimensionModel)
    (hz : C.mem (0 : Nat)) (h : ∃ X, ¬ C.mem X) (x : Nat) : C.mem x ↔ x = 0 := by
  obtain ⟨y, hy⟩ := h
  constructor
  · intro hx
    by_contra h0
    have h1 : C.mem (1 : Nat) := C.closed_retract (show (1 : Nat) ≤ x by omega) hx
    have hall : ∀ n : Nat, C.mem n := by
      intro n
      induction n with
      | zero => exact hz
      | succ n ih =>
          have hc : dimensionModel.cofib n (n + 1 : Nat) (1 : Nat) := by
            show n + 1 ≤ n + 1 ∧ n ≤ n + 1 + 1 ∧ 1 ≤ n + (n + 1)
            omega
          exact (C.closed_cofib hc).1 ih h1
    exact hy (hall y)
  · rintro rfl
    exact hz

end ChromaticHomotopyPaths
end Topology
end Path
end ComputationalPaths
