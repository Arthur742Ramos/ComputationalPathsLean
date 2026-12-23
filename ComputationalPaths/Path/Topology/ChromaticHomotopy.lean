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

- `moravaK`: the coefficients `𝔽_p[v_n, v_n⁻¹]` of K(n) for `n > 0`, with their grading
- `rationalK`: the coefficients of K(0), the rational numbers in degree 0
- `moravaK_vn_not_square`: `v_n` has no square root in the coefficients
- `acyclicSubcategory`: the K(n)-acyclic finite spectra form a thick subcategory
- `contractible_no_finite_height`: the spectra acyclic at all heights need not be the
  acyclics of a single K(n), so the classification needs an infinite height
- `dimensionModelClassification`, `typeModelClassification`: the classification of thick
  subcategories in two models

## References

- Ravenel, "Nilpotence and Periodicity in Stable Homotopy Theory"
- Hopkins–Smith, "Nilpotence and Stable Homotopy Theory II"
- Lurie, "Chromatic Homotopy Theory" (lecture notes)
-/

import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Laurent

namespace ComputationalPaths
namespace Path
namespace Topology
namespace ChromaticHomotopyPaths

universe u

/-! ## Morava K-theories -/

/-- The degree `2(pⁿ - 1)` of `v_n`. -/
def vnDegree (p n : Nat) : Nat :=
  2 * (p ^ n - 1)

/-- The coefficients of the Morava K-theory K(n) at a prime p, with their grading. -/
structure MoravaKTheory where
  /-- The prime. -/
  prime : Nat
  /-- Primality. -/
  isPrime : prime.Prime
  /-- The height n ≥ 0, where K(0) is rational homology. -/
  height : Nat
  /-- The coefficients K(n)_*: `𝔽_p[v_n, v_n⁻¹]` for `n > 0`, and ℚ for `n = 0`. -/
  coeffRing : Type u
  /-- The element v_n, with v_0 = p. -/
  vn : coeffRing
  /-- Ring multiplication. -/
  mul : coeffRing → coeffRing → coeffRing
  /-- Ring unit. -/
  one : coeffRing
  /-- The inverse of v_n. -/
  vn_inv : coeffRing
  /-- v_n · v_n⁻¹ = 1. -/
  vn_invertible : Path (mul vn vn_inv) one
  /-- The homogeneous elements of each degree. -/
  homogeneous : ℤ → coeffRing → Prop
  /-- The unit has degree 0. -/
  one_homogeneous : homogeneous 0 one
  /-- `v_n` has degree `2(pⁿ - 1)`. -/
  vn_homogeneous : homogeneous (vnDegree prime height) vn
  /-- Degrees add under multiplication. -/
  mul_homogeneous : ∀ {d e x y}, homogeneous d x → homogeneous e y →
    homogeneous (d + e) (mul x y)

/-- The coefficients of K(n) at the prime `p`, for `n > 0`: Laurent polynomials in `v_n`
over `𝔽_p`.  The monomial `c v_nᵏ` has degree `2k(pⁿ - 1)`. -/
noncomputable def moravaK (p n : Nat) (hp : p.Prime) (_hn : 0 < n) : MoravaKTheory.{0} where
  prime := p
  isPrime := hp
  height := n
  coeffRing := LaurentPolynomial (ZMod p)
  vn := LaurentPolynomial.T 1
  mul := fun a b => a * b
  one := 1
  vn_inv := LaurentPolynomial.T (-1)
  vn_invertible := Path.stepChain (by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero])
  homogeneous := fun d x => ∃ (c : ZMod p) (k : ℤ),
    x = LaurentPolynomial.C c * LaurentPolynomial.T k ∧ (c = 0 ∨ d = k * vnDegree p n)
  one_homogeneous := ⟨1, 0, by rw [LaurentPolynomial.T_zero, map_one, one_mul],
    Or.inr (by rw [zero_mul])⟩
  vn_homogeneous := ⟨1, 1, by rw [map_one, one_mul], Or.inr (by rw [one_mul])⟩
  mul_homogeneous := by
    rintro d e x y ⟨c, k, rfl, h⟩ ⟨c', k', rfl, h'⟩
    refine ⟨c * c', k + k', ?_, ?_⟩
    · rw [map_mul, LaurentPolynomial.T_add]
      ring
    · rcases h with h | h
      · exact Or.inl (by rw [h, zero_mul])
      · rcases h' with h' | h'
        · exact Or.inl (by rw [h', mul_zero])
        · exact Or.inr (by rw [h, h', add_mul])

/-- The coefficients of K(0), which is rational homology: the rational numbers in
degree 0, with `v_0 = p`. -/
noncomputable def rationalK (p : Nat) (hp : p.Prime) : MoravaKTheory.{0} where
  prime := p
  isPrime := hp
  height := 0
  coeffRing := ℚ
  vn := p
  mul := fun a b => a * b
  one := 1
  vn_inv := (p : ℚ)⁻¹
  vn_invertible := Path.stepChain (mul_inv_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero))
  homogeneous := fun d x => x = 0 ∨ d = 0
  one_homogeneous := Or.inr rfl
  vn_homogeneous := Or.inr (by simp [vnDegree])
  mul_homogeneous := by
    rintro d e x y (h | h) (h' | h')
    · exact Or.inl (by rw [h, zero_mul])
    · exact Or.inl (by rw [h, zero_mul])
    · exact Or.inl (by rw [h', mul_zero])
    · exact Or.inr (by rw [h, h', add_zero])

/-- At the prime 2 the degrees of `v₁`, `v₂` and `v₃` are 2, 6 and 14. -/
theorem vnDegree_two : (vnDegree 2 1, vnDegree 2 2, vnDegree 2 3) = (2, 6, 14) := by
  decide

/-- `v_n` is not the unit. -/
theorem moravaK_vn_ne_one (p n : Nat) (hp : p.Prime) (hn : 0 < n) :
    (moravaK p n hp hn).vn ≠ (moravaK p n hp hn).one := by
  intro h
  have : Fact p.Prime := ⟨hp⟩
  have h1 : (LaurentPolynomial.T 1 : LaurentPolynomial (ZMod p)) =
      LaurentPolynomial.T 0 := h
  have h3 := _root_.congrArg LaurentPolynomial.degree h1
  rw [LaurentPolynomial.degree_T, LaurentPolynomial.degree_T] at h3
  exact absurd (show (1 : ℤ) = 0 by exact_mod_cast h3) (by decide)

/-- `v_n` has no square root in the coefficients, although its degree is even. -/
theorem moravaK_vn_not_square (p n : Nat) (hp : p.Prime) (hn : 0 < n) :
    ¬ ∃ x, (moravaK p n hp hn).mul x x = (moravaK p n hp hn).vn := by
  rintro ⟨x, hx⟩
  have : Fact p.Prime := ⟨hp⟩
  change LaurentPolynomial (ZMod p) at x
  have h1 : x * x = LaurentPolynomial.T 1 := hx
  obtain ⟨m, f, hf⟩ := x.exists_T_pow
  have h2 : Polynomial.toLaurent (f * f) =
      Polynomial.toLaurent ((Polynomial.X : Polynomial (ZMod p)) ^ (1 + (m + m))) := by
    rw [map_mul, hf, Polynomial.toLaurent_X_pow, mul_mul_mul_comm, h1,
      ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
    push_cast
    rfl
  have h3 := _root_.congrArg Polynomial.natDegree (Polynomial.toLaurent_injective h2)
  rw [← pow_two, Polynomial.natDegree_pow, Polynomial.natDegree_X_pow] at h3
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
  /-- The contractible spectrum. -/
  zero : Obj
  /-- The dimension of `K(n)_* X`. -/
  dim : Nat → Obj → Nat
  /-- The contractible spectrum has no homology. -/
  dim_zero : ∀ n, dim n zero = 0
  /-- The long exact sequence bounds the dimension of each term by the other two. -/
  dim_cofib : ∀ n {X Y Z}, cofib X Y Z → dim n Y ≤ dim n X + dim n Z ∧
    dim n X ≤ dim n Y + dim n Z ∧ dim n Z ≤ dim n X + dim n Y
  /-- The K-theory of a retract is a summand. -/
  dim_retract : ∀ n {X Y}, retract X Y → dim n X ≤ dim n Y

/-- A thick subcategory of finite spectra. -/
structure ThickSubcategory (S : FiniteSpectra.{u}) where
  /-- Membership predicate. -/
  mem : S.Obj → Prop
  /-- The contractible spectrum is a member. -/
  mem_zero : mem S.zero
  /-- If two terms of a cofibre sequence are members, so is the third. -/
  closed_cofib : ∀ {X Y Z}, S.cofib X Y Z → (mem X → mem Z → mem Y) ∧
    (mem Y → mem Z → mem X) ∧ (mem X → mem Y → mem Z)
  /-- Closed under retracts. -/
  closed_retract : ∀ {X Y}, S.retract X Y → mem Y → mem X

/-- The spectra whose `K(n)`-homology vanishes form a thick subcategory. -/
def acyclicSubcategory (S : FiniteSpectra.{u}) (n : Nat) : ThickSubcategory S where
  mem := fun X => S.dim n X = 0
  mem_zero := S.dim_zero n
  closed_cofib := fun h => by
    have hd := S.dim_cofib n h
    refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩ <;> omega
  closed_retract := fun h hY => by
    have hd := S.dim_retract n h
    omega

/-- The spectra whose homology vanishes at all heights form a thick subcategory.  By the
nilpotence theorem these are the contractible finite spectra. -/
def contractibleSubcategory (S : FiniteSpectra.{u}) : ThickSubcategory S where
  mem := fun X => ∀ n, S.dim n X = 0
  mem_zero := S.dim_zero
  closed_cofib := fun h =>
    ⟨fun h1 h2 n => ((acyclicSubcategory S n).closed_cofib h).1 (h1 n) (h2 n),
      fun h1 h2 n => ((acyclicSubcategory S n).closed_cofib h).2.1 (h1 n) (h2 n),
      fun h1 h2 n => ((acyclicSubcategory S n).closed_cofib h).2.2 (h1 n) (h2 n)⟩
  closed_retract := fun h hY n => (acyclicSubcategory S n).closed_retract h (hY n)

/-- Acyclicity at a height.  The value `none` stands for infinite height, where the
homology vanishes at all finite heights. -/
def FiniteSpectra.Acyclic (S : FiniteSpectra.{u}) : Option Nat → S.Obj → Prop
  | some n, X => S.dim n X = 0
  | none, X => ∀ n, S.dim n X = 0

/-- The Hopkins-Smith classification: every thick subcategory that is not everything
consists of the acyclics of some K(n), or of the contractible spectra. -/
structure ThickClassification (S : FiniteSpectra.{u}) where
  /-- The height for each proper thick subcategory; `none` is infinite height. -/
  height : (C : ThickSubcategory S) → (∃ X, ¬ C.mem X) → Option Nat
  /-- The members are the acyclics. -/
  classified : ∀ C h X, C.mem X ↔ S.Acyclic (height C h) X

/-- A model with a single height, in which a spectrum is given by its dimension. -/
def dimensionModel : FiniteSpectra.{0} where
  Obj := Nat
  cofib := fun x y z => y ≤ x + z ∧ x ≤ y + z ∧ z ≤ x + y
  retract := fun x y => x ≤ y
  zero := (0 : Nat)
  dim := fun _ x => x
  dim_zero := fun _ => rfl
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
    (h : ∃ X, ¬ C.mem X) (x : Nat) : C.mem x ↔ x = 0 := by
  have hz : C.mem (0 : Nat) := C.mem_zero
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

/-- The classification for this model. -/
def dimensionModelClassification : ThickClassification dimensionModel where
  height := fun _ _ => some 0
  classified := dimensionModel_classified

/-- The dimensions in a model with all heights.  A spectrum of type `t` has homology at
the heights from `t` on, and `none` is the contractible spectrum. -/
def typeDim (n : Nat) : Option Nat → Nat
  | none => 0
  | some t => if t ≤ n then 1 else 0

/-- A model with all heights, in which a spectrum is given by its type. -/
def typeModel : FiniteSpectra.{0} where
  Obj := Option Nat
  cofib := fun x y z => ∀ n, typeDim n y ≤ typeDim n x + typeDim n z ∧
    typeDim n x ≤ typeDim n y + typeDim n z ∧ typeDim n z ≤ typeDim n x + typeDim n y
  retract := fun x y => ∀ n, typeDim n x ≤ typeDim n y
  zero := none
  dim := typeDim
  dim_zero := fun _ => rfl
  dim_cofib := fun n {_ _ _} h => h n
  dim_retract := fun n {_ _} h => h n

/-- There the contractible spectra are not the acyclics of any K(n): a spectrum of type
`n + 1` is acyclic at height `n` and not contractible. -/
theorem contractible_no_finite_height :
    ¬ ∃ n : Nat, ∀ X, (contractibleSubcategory typeModel).mem X ↔ typeModel.dim n X = 0 := by
  rintro ⟨n, h⟩
  have h1 : typeDim n (some (n + 1)) = 0 := if_neg (by omega)
  have h2 : typeDim (n + 1) (some (n + 1)) = 0 := (h (some (n + 1))).2 h1 (n + 1)
  have h3 : typeDim (n + 1) (some (n + 1)) = 1 := if_pos (le_refl _)
  omega

/-- Every thick subcategory of this model that is not everything has a height. -/
theorem typeModel_classified (C : ThickSubcategory typeModel) (h : ∃ X, ¬ C.mem X) :
    ∃ o, ∀ X, C.mem X ↔ typeModel.Acyclic o X := by
  classical
  have hz : C.mem (none : Option Nat) := C.mem_zero
  have hr : ∀ {s t : Nat}, t ≤ s → C.mem (some t) → C.mem (some s) := by
    intro s t hst ht
    refine C.closed_retract (Y := some t) (fun n => ?_) ht
    show (if s ≤ n then 1 else 0) ≤ (if t ≤ n then 1 else 0)
    split <;> split <;> omega
  by_cases hf : ∃ t : Nat, C.mem (some t)
  · have hm := Nat.find_spec hf
    have h0 : 0 < Nat.find hf := by
      rcases Nat.eq_zero_or_pos (Nat.find hf) with h0 | h0
      · exfalso
        rw [h0] at hm
        obtain ⟨X, hX⟩ := h
        rcases X with _ | s
        · exact hX hz
        · exact hX (hr (Nat.zero_le s) hm)
      · exact h0
    refine ⟨some (Nat.find hf - 1), fun X => ?_⟩
    rcases X with _ | s
    · exact ⟨fun _ => rfl, fun _ => hz⟩
    · show C.mem (some s) ↔ (if s ≤ Nat.find hf - 1 then 1 else 0) = 0
      constructor
      · intro hs
        have h1 := Nat.find_min' hf hs
        exact if_neg (by omega)
      · intro hs
        refine hr ?_ hm
        by_contra h1
        rw [if_pos (by omega)] at hs
        exact absurd hs (by decide)
  · refine ⟨none, fun X => ?_⟩
    rcases X with _ | s
    · exact ⟨fun _ _ => rfl, fun _ => hz⟩
    · constructor
      · intro hs
        exact absurd ⟨s, hs⟩ hf
      · intro hs
        have h1 : (if s ≤ s then 1 else 0) = 0 := hs s
        rw [if_pos (le_refl s)] at h1
        exact absurd h1 (by decide)

/-- The classification for this model. -/
noncomputable def typeModelClassification : ThickClassification typeModel where
  height := fun C h => Classical.choose (typeModel_classified C h)
  classified := fun C h => Classical.choose_spec (typeModel_classified C h)

end ChromaticHomotopyPaths
end Topology
end Path
end ComputationalPaths
