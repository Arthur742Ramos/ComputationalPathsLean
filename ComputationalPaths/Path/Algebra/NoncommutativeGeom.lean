/-
# Noncommutative Geometry and Spectral Triples via Computational Paths

C*-algebras, spectral triples, Connes' distance, Hochschild and cyclic cochains, equivalence
bimodules, Fredholm modules and Kasparov modules, with the laws as computational paths.

## Key Results

- `twoPointTriple` and `twoPoint_distance`: the spectral triple of two points, whose distance
  is `1 / m`
- `connes_refl`, `connes_symm`, `connes_triangle`: Connes' distance is a pseudometric with values
  in `[0, ∞]`
- `hochschild_b2_eval`: the square of the Hochschild coboundary is zero
- `chernPairing_odd`: cyclic cochains of odd degree have the value zero on a projection
- `fredholm_F_rep_prod`, `kk_F_lAct_triple`: commutators with products are compact
- `twoPointFredholm`: a Fredholm module in which `F` doesn't commute with the algebra
- `nctorus_param_eq_one`: in a commutative algebra the parameter of a noncommutative torus is 1

The main development is in the namespace `ComputationalPaths.Path.Algebra.NoncommutativeGeomDeep`.
The end of the file restates some of its declarations in the namespace
`ComputationalPaths.Path.Algebra.NoncommutativeGeom`,
with the number of steps of each path.

## Not treated

The spectral action `Tr f(D/Λ)`, the universal property of the noncommutative torus, the index
of a Fredholm module, and the Kasparov product.

## References
- Connes, "Noncommutative Geometry"
- Connes & Marcolli, "Noncommutative Geometry, Quantum Fields and Motives"
- Gracia-Bondía, Várilly & Figueroa, "Elements of Noncommutative Geometry"
-/

import ComputationalPaths.Path.Basic
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Definitions from noncommutative geometry, with elementary results

Structures for C*-algebras (`CStarAlg`), `SpectralTriple`, `State`,
`HochschildCochain`, `CyclicCochain`, `MoritaBimod`, `NCTorus`,
`FredholmModule` and `KasparovMod`.  Laws that are fields of these structures are
assumed; many declarations only compose them into computational paths.

Among the results proved: `connesMetric` is symmetric and satisfies the triangle
inequality, the Hochschild coboundary squares to zero (`hochschild_b2_eval`),
`chernPairing_odd`, `nctorus_param_eq_one`, compactness of certain commutators,
and the two-point examples `twoPoint_distance` and `twoPointFredholm`.  No index
theorem, Kasparov product or spectral action is defined or proved.
-/

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace NoncommutativeGeomDeep

open ComputationalPaths.Path
open scoped ENNReal

universe u v

-- ============================================================================
-- Section 1: C*-Algebra Infrastructure
-- ============================================================================

/-- A unital C*-algebra: a complete normed algebra over the complex numbers with an involution that
satisfies `‖a* a‖ = ‖a‖²`. -/
structure CStarAlg where
  Carrier : Type u
  [normedRing : NormedRing Carrier]
  [normedAlgebra : NormedAlgebra ℂ Carrier]
  [starRing : StarRing Carrier]
  [starModule : StarModule ℂ Carrier]
  [cstarRing : CStarRing Carrier]
  [complete : CompleteSpace Carrier]

attribute [instance] CStarAlg.normedRing CStarAlg.normedAlgebra CStarAlg.starRing
  CStarAlg.starModule CStarAlg.cstarRing CStarAlg.complete

namespace CStarAlg

variable (A : CStarAlg.{u})

def zero : A.Carrier := 0
def one : A.Carrier := 1
def add (a b : A.Carrier) : A.Carrier := a + b
def mul (a b : A.Carrier) : A.Carrier := a * b
def star (a : A.Carrier) : A.Carrier := Star.star a
/-- The norm, a real number. -/
noncomputable def norm (a : A.Carrier) : ℝ := ‖a‖

noncomputable def add_comm (a b : A.Carrier) : Path (A.add a b) (A.add b a) :=
  Path.stepChain (_root_.add_comm a b)
noncomputable def add_assoc (a b c : A.Carrier) :
    Path (A.add (A.add a b) c) (A.add a (A.add b c)) :=
  Path.stepChain (_root_.add_assoc a b c)
noncomputable def add_zero (a : A.Carrier) : Path (A.add a A.zero) a :=
  Path.stepChain (_root_.add_zero a)
noncomputable def mul_one (a : A.Carrier) : Path (A.mul a A.one) a :=
  Path.stepChain (_root_.mul_one a)
noncomputable def one_mul (a : A.Carrier) : Path (A.mul A.one a) a :=
  Path.stepChain (_root_.one_mul a)
noncomputable def mul_assoc (a b c : A.Carrier) :
    Path (A.mul (A.mul a b) c) (A.mul a (A.mul b c)) :=
  Path.stepChain (_root_.mul_assoc a b c)
noncomputable def mul_add (a b c : A.Carrier) :
    Path (A.mul a (A.add b c)) (A.add (A.mul a b) (A.mul a c)) :=
  Path.stepChain (_root_.mul_add a b c)
noncomputable def star_star (a : A.Carrier) : Path (A.star (A.star a)) a :=
  Path.stepChain (_root_.star_star a)
noncomputable def star_add (a b : A.Carrier) :
    Path (A.star (A.add a b)) (A.add (A.star a) (A.star b)) :=
  Path.stepChain (StarAddMonoid.star_add a b)
noncomputable def star_mul (a b : A.Carrier) :
    Path (A.star (A.mul a b)) (A.mul (A.star b) (A.star a)) :=
  Path.stepChain (StarMul.star_mul a b)
noncomputable def star_zero_eq : Path (A.star A.zero) A.zero :=
  Path.stepChain (_root_.star_zero _)
noncomputable def star_one_eq : Path (A.star A.one) A.one :=
  Path.stepChain (_root_.star_one _)
noncomputable def norm_star (a : A.Carrier) : Path (A.norm (A.star a)) (A.norm a) :=
  Path.stepChain (_root_.norm_star a)
noncomputable def cstar_id (a : A.Carrier) :
    Path (A.norm (A.mul (A.star a) a)) (A.norm a * A.norm a) :=
  Path.stepChain CStarRing.norm_star_mul_self

end CStarAlg

/-- The complex numbers. -/
noncomputable def complexAlg : CStarAlg.{0} where
  Carrier := ℂ

/-- Pairs of complex numbers, the continuous functions on two points. -/
noncomputable def pairAlg : CStarAlg.{0} where
  Carrier := ℂ × ℂ

variable (A : CStarAlg.{u})

-- ============================================================================
-- Theorem 1: Quadruple star involution
-- ============================================================================
noncomputable def star_quad (a : A.Carrier) :
    Path (A.star (A.star (A.star (A.star a)))) a :=
  Path.trans
    (congrArg (fun x => A.star (A.star x)) (A.star_star a))
    (A.star_star a)

-- ============================================================================
-- Theorem 2: Star of triple product reversal
-- ============================================================================
noncomputable def star_triple_product (a b c : A.Carrier) :
    Path (A.star (A.mul (A.mul a b) c))
         (A.mul (A.star c) (A.mul (A.star b) (A.star a))) :=
  Path.trans
    (A.star_mul (A.mul a b) c)
    (congrArg (A.mul (A.star c)) (A.star_mul a b))

-- ============================================================================
-- Theorem 3: Star of sum commutes with addition commutativity
-- ============================================================================
noncomputable def star_add_comm (a b : A.Carrier) :
    Path (A.star (A.add a b)) (A.add (A.star b) (A.star a)) :=
  Path.trans
    (A.star_add a b)
    (A.add_comm (A.star a) (A.star b))

-- ============================================================================
-- Theorem 4: Norm of double star equals norm
-- ============================================================================
noncomputable def norm_star_star (a : A.Carrier) :
    Path (A.norm (A.star (A.star a))) (A.norm a) :=
  Path.trans
    (A.norm_star (A.star a))
    (A.norm_star a)

-- ============================================================================
-- Theorem 5: C*-identity for star element
-- ============================================================================
noncomputable def cstar_id_star (a : A.Carrier) :
    Path (A.norm (A.mul (A.star (A.star a)) (A.star a)))
         (A.norm (A.star a) * A.norm (A.star a)) :=
  A.cstar_id (A.star a)

-- ============================================================================
-- Theorem 6: mul one right via symm
-- ============================================================================
noncomputable def one_mul_symm (a : A.Carrier) :
    Path a (A.mul A.one a) :=
  Path.symm (A.one_mul a)

-- ============================================================================
-- Theorem 7: Associativity chain for four elements
-- ============================================================================
noncomputable def mul_assoc4 (a b c d : A.Carrier) :
    Path (A.mul (A.mul (A.mul a b) c) d)
         (A.mul a (A.mul b (A.mul c d))) :=
  Path.trans
    (A.mul_assoc (A.mul a b) c d)
    (A.mul_assoc a b (A.mul c d))

-- ============================================================================
-- Section 2: Spectral Triple Structure
-- ============================================================================

/-- Spectral triple `(A, H, D)`: a representation of a C*-algebra on a Hilbert space `H`, and a
self-adjoint operator `D` with compact resolvent, whose commutators with the elements of a dense
*-subalgebra are bounded. `D` is defined on a dense subspace.

`D` is self-adjoint because it is symmetric and `D ± i` are surjective. Its resolvent is compact
because the vectors with `‖h‖ ≤ 1` and `‖D h‖ ≤ 1` form a totally bounded set. -/
structure SpectralTriple where
  alg : CStarAlg.{u}
  HSpace : Type u
  [normedGroup : NormedAddCommGroup HSpace]
  [innerProduct : InnerProductSpace ℂ HSpace]
  [completeH : CompleteSpace HSpace]
  /-- The representation, by bounded operators. -/
  rep : alg.Carrier -> HSpace →L[ℂ] HSpace
  rep_mul : (a b : alg.Carrier) -> (h : HSpace) ->
    Path (rep (alg.mul a b) h) (rep a (rep b h))
  rep_add : (a b : alg.Carrier) -> (h : HSpace) ->
    Path (rep (alg.add a b) h) (rep a h + rep b h)
  rep_smul : (c : ℂ) -> (a : alg.Carrier) -> (h : HSpace) ->
    Path (rep (c • a) h) (c • rep a h)
  rep_one : (h : HSpace) -> Path (rep alg.one h) h
  /-- The involution goes to the adjoint. -/
  rep_star : (a : alg.Carrier) -> (h k : HSpace) ->
    Path (inner ℂ (rep (alg.star a) h) k) (inner ℂ h (rep a k))
  /-- The domain of `D`. -/
  domain : Submodule ℂ HSpace
  domain_dense : Dense (domain : Set HSpace)
  dirac : domain →ₗ[ℂ] HSpace
  dirac_selfadj : (h1 h2 : domain) ->
    Path (inner ℂ (dirac h1) (h2 : HSpace)) (inner ℂ (h1 : HSpace) (dirac h2))
  range_add_i : ∀ k, ∃ h : domain, dirac h + Complex.I • (h : HSpace) = k
  range_sub_i : ∀ k, ∃ h : domain, dirac h - Complex.I • (h : HSpace) = k
  compact_resolvent : TotallyBounded {k : HSpace | ∃ h : domain, h = k ∧ ‖k‖ ≤ 1 ∧ ‖dirac h‖ ≤ 1}
  /-- The dense *-subalgebra. -/
  smooth : StarSubalgebra ℂ alg.Carrier
  smooth_dense : Dense (smooth : Set alg.Carrier)
  rep_domain : ∀ a ∈ smooth, ∀ h : domain, rep a h ∈ domain
  bounded_commutator : ∀ (a) (ha : a ∈ smooth), ∃ C : ℝ, ∀ h : domain,
    ‖dirac ⟨rep a h, rep_domain a ha h⟩ - rep a (dirac h)‖ ≤ C * ‖(h : HSpace)‖

attribute [instance] SpectralTriple.normedGroup SpectralTriple.innerProduct
  SpectralTriple.completeH

namespace SpectralTriple

variable (S : SpectralTriple.{u})

def hZero : S.HSpace := 0
def hAdd (h k : S.HSpace) : S.HSpace := h + k
noncomputable def innerProd (h k : S.HSpace) : ℂ := inner ℂ h k

noncomputable def rep_zero (h : S.HSpace) : Path (S.rep S.alg.zero h) S.hZero :=
  Path.stepChain (by
    have h1 := (S.rep_add S.alg.zero S.alg.zero h).toEq
    rw [(S.alg.add_zero _).toEq] at h1
    exact left_eq_add.1 h1)

/-- The norm of the commutator `[D, a]` is at most `C`. -/
def CommutatorBound (a : S.smooth) (C : ℝ) : Prop :=
  ∀ h : S.domain, ‖S.dirac ⟨S.rep a h, S.rep_domain a a.2 h⟩ - S.rep a (S.dirac h)‖ ≤
    C * ‖(h : S.HSpace)‖

end SpectralTriple

variable (S : SpectralTriple.{u})

-- ============================================================================
-- Theorem 8: Representation of triple product
-- ============================================================================
noncomputable def rep_triple_mul (a b c : S.alg.Carrier) (h : S.HSpace) :
    Path (S.rep (S.alg.mul (S.alg.mul a b) c) h)
         (S.rep a (S.rep b (S.rep c h))) :=
  Path.trans
    (S.rep_mul (S.alg.mul a b) c h)
    (S.rep_mul a b (S.rep c h))

-- ============================================================================
-- Theorem 9: Rep of identity is trivial via trans chain
-- ============================================================================
noncomputable def rep_one_one (h : S.HSpace) :
    Path (S.rep (S.alg.mul S.alg.one S.alg.one) h) h :=
  Path.trans
    (S.rep_mul S.alg.one S.alg.one h)
    (Path.trans
      (congrArg (S.rep S.alg.one) (S.rep_one h))
      (S.rep_one h))

-- ============================================================================
-- Theorem 10: Self-adjointness is symmetric
-- ============================================================================
noncomputable def dirac_selfadj_symm (h1 h2 : S.domain) :
    Path (S.innerProd h1 (S.dirac h2)) (S.innerProd (S.dirac h1) h2) :=
  Path.symm (S.dirac_selfadj h1 h2)

-- ============================================================================
-- Theorem 11: Rep of zero composed with dirac
-- ============================================================================
noncomputable def rep_zero_dirac (h : S.domain) :
    Path (S.rep S.alg.zero (S.dirac h)) S.hZero :=
  S.rep_zero (S.dirac h)

-- ============================================================================
-- Theorem 12: Dirac self-adjointness chain
-- ============================================================================
noncomputable def dirac_selfadj_chain (h1 h2 _h3 : S.domain) :
    Path (S.innerProd (S.dirac h1) h2)
         (S.innerProd h1 (S.dirac h2)) :=
  S.dirac_selfadj h1 h2

-- ============================================================================
-- Section 3: Connes Distance Formula
-- ============================================================================

/-- State on a C*-algebra: a linear functional that is positive and has the value 1 at 1. -/
structure State (A : CStarAlg.{u}) where
  eval : A.Carrier -> ℂ
  eval_add : (a b : A.Carrier) -> Path (eval (A.add a b)) (eval a + eval b)
  eval_smul : (c : ℂ) -> (a : A.Carrier) -> Path (eval (c • a)) (c * eval a)
  /-- The values at `a* a` are real and not negative. -/
  eval_nonneg : (a : A.Carrier) -> ∃ r : ℝ, 0 ≤ r ∧ eval (A.mul (A.star a) a) = r
  eval_one : Path (eval A.one) 1

/-- Pure state on a C*-algebra: a state that isn't a convex combination of other states. -/
structure PureState (A : CStarAlg.{u}) extends State A where
  extreme : (phi psi : State A) -> (t : ℝ) -> 0 < t -> t < 1 ->
    (∀ a, eval a = t * phi.eval a + (1 - t) * psi.eval a) -> phi.eval = eval

/-- Connes distance: d(phi, psi) = sup { |phi(a) - psi(a)| : ||[D, pi(a)]|| <= 1 }, over the
elements of the dense *-subalgebra. The value can be infinite. -/
noncomputable def connesMetric (S : SpectralTriple.{u}) (phi psi : State S.alg) : ℝ≥0∞ :=
  ⨆ (a : S.smooth) (_ : S.CommutatorBound a 1), ENNReal.ofReal ‖phi.eval a - psi.eval a‖

/-- Theorem 13: the distance of a state to itself is zero. -/
noncomputable def connes_refl (phi : State S.alg) : Path (connesMetric S phi phi) 0 :=
  Path.stepChain (by simp [connesMetric])

/-- The distance is symmetric. -/
noncomputable def connes_symm (phi psi : State S.alg) :
    Path (connesMetric S phi psi) (connesMetric S psi phi) :=
  Path.stepChain (by simp only [connesMetric, norm_sub_rev])

/-- The triangle inequality. -/
theorem connes_triangle (phi psi chi : State S.alg) :
    connesMetric S phi chi ≤ connesMetric S phi psi + connesMetric S psi chi := by
  refine iSup₂_le fun a ha => ?_
  refine le_trans ?_ (add_le_add
    (le_iSup₂ (f := fun (a : S.smooth) (_ : S.CommutatorBound a 1) =>
      ENNReal.ofReal ‖phi.eval a - psi.eval a‖) a ha)
    (le_iSup₂ (f := fun (a : S.smooth) (_ : S.CommutatorBound a 1) =>
      ENNReal.ofReal ‖psi.eval a - chi.eval a‖) a ha))
  rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_sub_le_norm_sub_add_norm_sub _ _ _)

/-- Theorem 14: by normalization two states agree at 1, so multiples of 1 don't contribute to the
distance. -/
noncomputable def connes_normalized (phi psi : State A) (c : ℂ) :
    Path (phi.eval (c • A.one) - psi.eval (c • A.one)) 0 :=
  Path.stepChain (by
    rw [(phi.eval_smul c _).toEq, (psi.eval_smul c _).toEq, phi.eval_one.toEq, psi.eval_one.toEq,
      sub_self])

/-- Theorem 15: `1 + 1* = 1 + 1`, with norms. -/
noncomputable def connes_star_one (_phi _psi : State A) :
    Path (A.norm (A.add A.one (A.star A.one)))
         (A.norm (A.add A.one A.one)) :=
  congrArg (fun x => A.norm (A.add A.one x)) A.star_one_eq

-- ============================================================================
-- Section 4: Hochschild Cohomology
-- ============================================================================

/-- An alternating double sum in which the terms agree in pairs is zero. -/
theorem alternating_sum_eq_zero (N : Nat) (f : Nat → Nat → ℂ)
    (h : ∀ i j, i < j → j ≤ N → f i j = f (j - 1) i) :
    ∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range N, (-1 : ℂ) ^ (i + j) * f i j = 0 := by
  rw [← Finset.sum_product']
  refine Finset.sum_involution
    (fun p _ => if p.2 < p.1 then (p.2, p.1 - 1) else (p.2 + 1, p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨j, i⟩ hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    by_cases hij : i < j
    · simp only [hij, if_true]
      rw [h i j hij (by omega), show j - 1 + i = i + j - 1 by omega]
      obtain ⟨k, hk⟩ : ∃ k, i + j = k + 1 := ⟨i + j - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel, pow_succ]
      ring
    · simp only [hij, if_false]
      rw [h j (i + 1) (by omega) (by omega), Nat.add_sub_cancel,
        show j + (i + 1) = i + j + 1 by omega, pow_succ]
      ring
  · rintro ⟨j, i⟩ hp _
    by_cases hij : i < j
    · simp only [hij, if_true, ne_eq, Prod.mk.injEq]
      omega
    · simp only [hij, if_false, ne_eq, Prod.mk.injEq]
      omega
  · rintro ⟨j, i⟩ hp
    simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
    by_cases hij : i < j
    · simp only [hij, if_true]
      omega
    · simp only [hij, if_false]
      omega
  · rintro ⟨j, i⟩ hp
    by_cases hij : i < j
    · simp only [hij, if_true, show ¬ (j - 1 < i) by omega, if_false, Prod.mk.injEq, and_true]
      omega
    · simp only [hij, if_false, show j < i + 1 by omega, if_true, Nat.add_sub_cancel]

section Faces

variable {R : Type u} [Ring R]

/-- Face `i` of a tuple `(a₀, …, a_{n+1})`: for `i ≤ n` the entries `i` and `i + 1` are multiplied,
and the last face is `(a_{n+1} a₀, a₁, …, aₙ)`. -/
def face {n : Nat} (i : Nat) (a : Fin (n + 2) → R) : Fin (n + 1) → R := fun k =>
  if i ≤ n then
    if k.1 < i then a ⟨k.1, by omega⟩
    else if k.1 = i then a ⟨k.1, by omega⟩ * a ⟨k.1 + 1, by omega⟩
    else a ⟨k.1 + 1, by omega⟩
  else if k.1 = 0 then a ⟨n + 1, by omega⟩ * a ⟨0, by omega⟩ else a ⟨k.1, by omega⟩

theorem face_last_zero {n : Nat} (i : Nat) {a : Fin (n + 2) → R} (h : n < i) {h0 : 0 < n + 1} :
    face i a ⟨0, h0⟩ = a ⟨n + 1, by omega⟩ * a ⟨0, by omega⟩ := by
  simp only [face, show ¬ i ≤ n by omega, if_true, if_false]

section
variable {n : Nat} (i k : Nat) {a : Fin (n + 2) → R} {hk : k < n + 1}

theorem face_lt (h : i ≤ n) (h' : k < i) : face i a ⟨k, hk⟩ = a ⟨k, by omega⟩ := by
  simp only [face, h, h', if_true]

theorem face_eq (h : i ≤ n) (h' : k = i) :
    face i a ⟨k, hk⟩ = a ⟨k, by omega⟩ * a ⟨k + 1, by omega⟩ := by
  subst h'
  simp only [face, h, Nat.lt_irrefl, if_true, if_false]

theorem face_gt (h : i ≤ n) (h' : i < k) : face i a ⟨k, hk⟩ = a ⟨k + 1, by omega⟩ := by
  simp only [face, h, show ¬ k < i by omega, show ¬ k = i by omega, if_true, if_false]

theorem face_last_pos (h : n < i) (h' : k ≠ 0) : face i a ⟨k, hk⟩ = a ⟨k, by omega⟩ := by
  simp only [face, show ¬ i ≤ n by omega, h', if_false]

end

/-- The faces satisfy the simplicial identity. -/
theorem face_face {n : Nat} (i j : Nat) (hij : i < j) (hj : j ≤ n + 2) (a : Fin (n + 3) → R) :
    face i (face j a) = face (j - 1) (face i a) := by
  obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  funext ⟨k, hk⟩
  by_cases hj' : j ≤ n
  · rcases Nat.lt_trichotomy k i with h | h | h
    · rw [face_lt i k (by omega) h, face_lt (j + 1) k (by omega) (by omega),
        face_lt j k hj' (by omega), face_lt i k (by omega) h]
    · rw [face_eq i k (by omega) h, face_lt (j + 1) k (by omega) (by omega)]
      by_cases h' : i = j
      · rw [face_eq (j + 1) (k + 1) (by omega) (by omega), face_eq j k hj' (by omega),
          face_eq i k (by omega) h, face_gt i (k + 1) (by omega) (by omega), mul_assoc]
      · rw [face_lt (j + 1) (k + 1) (by omega) (by omega), face_lt j k hj' (by omega),
          face_eq i k (by omega) h]
    · rw [face_gt i k (by omega) h]
      rcases Nat.lt_trichotomy k j with h' | h' | h'
      · rw [face_lt (j + 1) (k + 1) (by omega) (by omega), face_lt j k hj' h',
          face_gt i k (by omega) h]
      · rw [face_eq (j + 1) (k + 1) (by omega) (by omega), face_eq j k hj' h',
          face_gt i k (by omega) h, face_gt i (k + 1) (by omega) (by omega)]
      · rw [face_gt (j + 1) (k + 1) (by omega) (by omega), face_gt j k hj' h',
          face_gt i (k + 1) (by omega) (by omega)]
  · obtain rfl : j = n + 1 := by omega
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · by_cases hi : i = n + 1
      · subst hi
        rw [face_last_zero (n + 1) (by omega), face_last_zero (n + 1) (by omega),
          face_last_pos (n + 1 + 1) (n + 1) (by omega) (by omega),
          face_last_zero (n + 1 + 1) (by omega), face_eq (n + 1) (n + 1) (by omega) rfl,
          face_lt (n + 1) 0 (by omega) (by omega), mul_assoc]
      · have hn : n < n + 1 := by omega
        rw [face_last_zero (n + 1) hn, face_gt i (n + 1) (by omega) (by omega)]
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · rw [face_eq 0 0 (by omega) rfl, face_last_zero (n + 1 + 1) (by omega),
            face_last_pos (n + 1 + 1) (0 + 1) (by omega) (by omega),
            face_eq 0 0 (by omega) rfl, mul_assoc]
        · rw [face_lt i 0 (by omega) hi0, face_last_zero (n + 1 + 1) (by omega),
            face_lt i 0 (by omega) hi0]
    · have h1 : k ≠ 0 := by omega
      rw [face_last_pos (n + 1) k (by omega) h1]
      by_cases hi : i = n + 1
      · subst hi
        rw [face_last_pos (n + 1) k (by omega) h1, face_last_pos (n + 1 + 1) k (by omega) h1,
          face_lt (n + 1) k (by omega) (by omega)]
      · rcases Nat.lt_trichotomy k i with h | h | h
        · rw [face_lt i k (by omega) h, face_last_pos (n + 1 + 1) k (by omega) h1,
            face_lt i k (by omega) h]
        · rw [face_eq i k (by omega) h, face_last_pos (n + 1 + 1) k (by omega) h1,
            face_last_pos (n + 1 + 1) (k + 1) (by omega) (by omega), face_eq i k (by omega) h]
        · rw [face_gt i k (by omega) h, face_last_pos (n + 1 + 1) (k + 1) (by omega) (by omega),
            face_gt i k (by omega) h]

/-- A change of one entry changes one entry of a face, by a map that is multiplication by entries
or the identity. -/
theorem face_update {n : Nat} (i : Nat) (j : Fin (n + 2)) (a : Fin (n + 2) → R) :
    ∃ (k : Fin (n + 1)) (u v : R), ∀ x,
      face i (Function.update a j x) = Function.update (face i a) k (u * x * v) := by
  obtain ⟨j, hj⟩ := j
  by_cases hi : i ≤ n
  · rcases Nat.lt_trichotomy j i with h | h | h
    · refine ⟨⟨j, by omega⟩, 1, 1, fun x => funext fun ⟨m, hm⟩ => ?_⟩
      simp only [face, Function.update_apply, Fin.mk.injEq, hi, if_true]
      split_ifs <;> first | contradiction | omega | simp
    · refine ⟨⟨j, by omega⟩, 1, a ⟨j + 1, by omega⟩, fun x => funext fun ⟨m, hm⟩ => ?_⟩
      subst h
      simp only [face, Function.update_apply, Fin.mk.injEq, hi, if_true]
      split_ifs <;> first | contradiction | omega | (subst_vars; simp)
    · by_cases h' : j = i + 1
      · refine ⟨⟨i, by omega⟩, a ⟨i, by omega⟩, 1, fun x => funext fun ⟨m, hm⟩ => ?_⟩
        subst h'
        simp only [face, Function.update_apply, Fin.mk.injEq, hi, if_true]
        split_ifs <;> first | contradiction | omega | (subst_vars; simp)
      · refine ⟨⟨j - 1, by omega⟩, 1, 1, fun x => funext fun ⟨m, hm⟩ => ?_⟩
        simp only [face, Function.update_apply, Fin.mk.injEq, hi, if_true]
        split_ifs <;> first | contradiction | omega | simp
  · by_cases h : j = n + 1
    · refine ⟨⟨0, by omega⟩, 1, a ⟨0, by omega⟩, fun x => funext fun ⟨m, hm⟩ => ?_⟩
      subst h
      simp only [face, Function.update_apply, Fin.mk.injEq, hi, if_false]
      split_ifs <;> first | contradiction | omega | simp
    · by_cases h0 : j = 0
      · refine ⟨⟨0, by omega⟩, a ⟨n + 1, by omega⟩, 1, fun x => funext fun ⟨m, hm⟩ => ?_⟩
        subst h0
        simp only [face, Function.update_apply, Fin.mk.injEq, hi, if_false]
        split_ifs <;> first | contradiction | omega | simp
      · refine ⟨⟨j, by omega⟩, 1, 1, fun x => funext fun ⟨m, hm⟩ => ?_⟩
        simp only [face, Function.update_apply, Fin.mk.injEq, hi, if_false]
        split_ifs <;> first | contradiction | omega | simp

end Faces

/-- Hochschild n-cochain: a multilinear functional on `n + 1` arguments. It corresponds to a cochain
with values in the dual of the algebra. -/
structure HochschildCochain (A : CStarAlg.{u}) (n : Nat) where
  eval : (Fin (n + 1) -> A.Carrier) -> ℂ
  eval_add : ∀ a i x y, eval (Function.update a i (x + y)) =
    eval (Function.update a i x) + eval (Function.update a i y)
  eval_smul : ∀ a i (c : ℂ) x, eval (Function.update a i (c • x)) =
    c * eval (Function.update a i x)

namespace HochschildCochain

variable {A} {n : Nat}

/-- A cochain is zero if one argument is zero. -/
noncomputable def eval_zero (phi : HochschildCochain A n) (a : Fin (n + 1) -> A.Carrier)
    (i : Fin (n + 1)) (h : a i = 0) : Path (phi.eval a) 0 :=
  Path.stepChain (by
    have h1 := phi.eval_smul a i 0 0
    rw [zero_smul, zero_mul] at h1
    rwa [← h, Function.update_eq_self] at h1)

end HochschildCochain

/-- Hochschild coboundary operator b: the alternating sum
`φ(a₀a₁, a₂, …) - φ(a₀, a₁a₂, …) + … ± φ(a_{n+1}a₀, a₁, …)`. -/
noncomputable def hochschild_b (A : CStarAlg.{u}) {n : Nat} (phi : HochschildCochain A n) :
    HochschildCochain A (n + 1) where
  eval := fun a => ∑ i ∈ Finset.range (n + 2), (-1 : ℂ) ^ i * phi.eval (face i a)
  eval_add := fun a j x y => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨k, u, v, h⟩ := face_update i j a
    rw [h, h, h, _root_.mul_add, _root_.add_mul, phi.eval_add, _root_.mul_add]
  eval_smul := fun a j c x => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨k, u, v, h⟩ := face_update i j a
    rw [h, h, mul_smul_comm, smul_mul_assoc, phi.eval_smul]
    ring

/-- Theorem 16: the coboundary is zero if an argument is zero. -/
noncomputable def hochschild_b_zero {n : Nat} (phi : HochschildCochain A n)
    (a : Fin (n + 2) -> A.Carrier) (i : Fin (n + 2)) (h : a i = 0) :
    Path ((hochschild_b A phi).eval a) 0 :=
  (hochschild_b A phi).eval_zero a i h

/-- Theorem 17: complex conjugation goes through the alternating sum. -/
noncomputable def hochschild_b_star_comm {n : Nat} (phi : HochschildCochain A n)
    (a : Fin (n + 2) -> A.Carrier) :
    Path (Star.star ((hochschild_b A phi).eval a))
      (∑ i ∈ Finset.range (n + 2), (-1 : ℂ) ^ i * Star.star (phi.eval (face i a))) :=
  Path.stepChain (by
    show Star.star (∑ i ∈ Finset.range (n + 2), (-1 : ℂ) ^ i * phi.eval (face i a)) = _
    simp only [star_sum, StarMul.star_mul, star_pow, star_neg, _root_.star_one, mul_comm])

/-- Theorem 18: the square of the coboundary is zero. -/
noncomputable def hochschild_b2_eval {n : Nat} (phi : HochschildCochain A n)
    (a : Fin (n + 3) -> A.Carrier) :
    Path ((hochschild_b A (hochschild_b A phi)).eval a) 0 :=
  Path.stepChain (by
    show ∑ j ∈ Finset.range (n + 2 + 1), (-1 : ℂ) ^ j *
      ∑ i ∈ Finset.range (n + 2), (-1 : ℂ) ^ i * phi.eval (face i (face j a)) = 0
    rw [← alternating_sum_eq_zero (n + 2) (fun i j => phi.eval (face i (face j a)))
      (fun i j hij hj => _root_.congrArg phi.eval (face_face i j hij hj a))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_add]
    ring)

/-- Theorem 19: the conjugate of the double coboundary is zero. -/
noncomputable def hochschild_b2_star_part {n : Nat} (phi : HochschildCochain A n)
    (a : Fin (n + 3) -> A.Carrier) :
    Path (Star.star ((hochschild_b A (hochschild_b A phi)).eval a)) 0 :=
  Path.trans (congrArg Star.star (hochschild_b2_eval A phi a)) (Path.stepChain (_root_.star_zero _))

/-- Theorem 20: conjugation of values is an involution. -/
noncomputable def hochschild_b2_involution {n : Nat} (phi : HochschildCochain A n)
    (a : Fin (n + 1) -> A.Carrier) :
    Path (Star.star (Star.star (phi.eval a))) (phi.eval a) :=
  Path.stepChain (_root_.star_star _)

/-- In degree 0 the coboundary is the value on the commutator, so the cocycles are the traces. -/
theorem hochschild_b_trace (phi : HochschildCochain A 0) (a : Fin 2 -> A.Carrier) :
    (hochschild_b A phi).eval a = phi.eval (fun _ => a 0 * a 1) - phi.eval (fun _ => a 1 * a 0) := by
  show ∑ i ∈ Finset.range 2, (-1 : ℂ) ^ i * phi.eval (face i a) = _
  rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, _root_.one_mul, neg_one_mul,
    ← sub_eq_add_neg]
  have h : ∀ k : Fin 1, k = 0 := by decide
  congr 2 <;> funext k <;> rw [h k] <;> rfl

-- ============================================================================
-- Section 5: Cyclic Cohomology
-- ============================================================================

/-- The arguments `(aₙ, a₀, …, a_{n-1})`. -/
def rotateArgs {R : Type u} {n : Nat} (a : Fin (n + 1) -> R) : Fin (n + 1) -> R := fun k =>
  if h : k.1 = 0 then a ⟨n, Nat.lt_succ_self n⟩ else a ⟨k.1 - 1, by omega⟩

/-- Cyclic cochain: Hochschild cochain with cyclic symmetry,
`φ(aₙ, a₀, …, a_{n-1}) = (-1)ⁿ φ(a₀, …, aₙ)`. -/
structure CyclicCochain (A : CStarAlg.{u}) (n : Nat) extends HochschildCochain A n where
  cyclic : ∀ a, Path (eval (rotateArgs a)) ((-1) ^ n * eval a)

/-- Theorem 21: a rotated tuple with an entry zero has the value zero. -/
noncomputable def cyclic_B_zero {n : Nat} (phi : CyclicCochain A n) (a : Fin (n + 1) -> A.Carrier)
    (i : Fin (n + 1)) (h : a i = 0) : Path (phi.eval (rotateArgs a)) 0 :=
  Path.trans (phi.cyclic a)
    (Path.stepChain (by rw [(phi.eval_zero a i h).toEq, mul_zero]))

/-- Theorem 22: the cyclic symmetry for a constant tuple: `φ(a, …, a) = (-1)ⁿ φ(a, …, a)`. -/
noncomputable def cyclic_one_mul {n : Nat} (phi : CyclicCochain A n) (a : A.Carrier) :
    Path (phi.eval (fun _ => a)) ((-1) ^ n * phi.eval (fun _ => a)) :=
  Path.trans (Path.stepChain (_root_.congrArg phi.eval (funext fun k => by
    unfold rotateArgs
    split_ifs <;> rfl))) (phi.cyclic (fun _ => a))

/-- Theorem 23: the cyclic symmetry with conjugates. -/
noncomputable def cyclic_star_chain {n : Nat} (phi : CyclicCochain A n)
    (a : Fin (n + 1) -> A.Carrier) :
    Path (Star.star (phi.eval (rotateArgs a))) (Star.star ((-1) ^ n * phi.eval a)) :=
  congrArg Star.star (phi.cyclic a)

-- ============================================================================
-- Section 6: K-Theory and Chern Character
-- ============================================================================

/-- Projection (self-adjoint idempotent). -/
structure Projection (A : CStarAlg.{u}) where
  elem : A.Carrier
  idem : Path (A.mul elem elem) elem
  selfadj : Path (A.star elem) elem

-- ============================================================================
-- Theorem 24: Star of projection squared via trans
-- ============================================================================
noncomputable def proj_star_squared (e : Projection A) :
    Path (A.mul (A.star e.elem) (A.star e.elem)) (A.star e.elem) :=
  Path.trans
    (Path.symm (A.star_mul e.elem e.elem))
    (congrArg A.star e.idem)

-- ============================================================================
-- Theorem 25: Projection star squared equals projection (full chain)
-- ============================================================================
noncomputable def proj_star_sq_is_proj (e : Projection A) :
    Path (A.mul (A.star e.elem) (A.star e.elem)) e.elem :=
  Path.trans
    (proj_star_squared A e)
    e.selfadj

/-- The value of a cyclic cochain at `(e, …, e)`. For a cyclic cocycle of even degree this is, up to
a constant, the pairing of its class with the class of `e` in K-theory, so it is the Chern character
of `e`. That it depends only on these classes isn't proved here. -/
noncomputable def chernPairing {n : Nat} (phi : CyclicCochain A n) (e : Projection A) : ℂ :=
  phi.eval (fun _ => e.elem)

/-- Cyclic cochains of odd degree have the value zero. -/
noncomputable def chernPairing_odd {n : Nat} (hn : Odd n) (phi : CyclicCochain A n)
    (e : Projection A) : Path (chernPairing A phi e) 0 :=
  Path.stepChain (by
    have h := (cyclic_one_mul A phi e.elem).toEq
    rw [hn.neg_one_pow, neg_one_mul] at h
    exact self_eq_neg.1 h)

/-- Equivalent projections `v* v` and `v v*` have the same pairing with a trace. -/
theorem chernPairing_trace (phi : CyclicCochain A 0)
    (h : ∀ a, (hochschild_b A phi.toHochschildCochain).eval a = 0) (e f : Projection A)
    (v : A.Carrier) (he : A.mul (A.star v) v = e.elem) (hf : A.mul v (A.star v) = f.elem) :
    chernPairing A phi e = chernPairing A phi f := by
  have h1 := h ![A.star v, v]
  rw [hochschild_b_trace] at h1
  unfold chernPairing
  rw [← he, ← hf]
  exact sub_eq_zero.1 h1

-- ============================================================================
-- Section 7: Morita Equivalence
-- ============================================================================

/-- An element of the form `x* x`. -/
def IsPositive (a : A.Carrier) : Prop := ∃ x, a = A.mul (A.star x) x

/-- Morita equivalence bimodule: a complete module with inner products with values in both algebras,
which define the norm, are compatible (`⟨m, n⟩_A p = m ⟨n, p⟩_B`), and are full: the sums of their
values are dense. -/
structure MoritaBimod (A B : CStarAlg.{u}) where
  Mod : Type u
  [normedGroup : NormedAddCommGroup Mod]
  [completeM : CompleteSpace Mod]
  lAct : A.Carrier -> Mod -> Mod
  rAct : Mod -> B.Carrier -> Mod
  ipA : Mod -> Mod -> A.Carrier
  ipB : Mod -> Mod -> B.Carrier
  -- Axioms
  lAct_mul : (a1 a2 : A.Carrier) -> (m : Mod) ->
    Path (lAct (A.mul a1 a2) m) (lAct a1 (lAct a2 m))
  rAct_mul : (b1 b2 : B.Carrier) -> (m : Mod) ->
    Path (rAct (rAct m b1) b2) (rAct m (B.mul b1 b2))
  lAct_add : (a : A.Carrier) -> (m n : Mod) -> Path (lAct a (m + n)) (lAct a m + lAct a n)
  rAct_add : (m n : Mod) -> (b : B.Carrier) -> Path (rAct (m + n) b) (rAct m b + rAct n b)
  add_lAct : (a1 a2 : A.Carrier) -> (m : Mod) ->
    Path (lAct (A.add a1 a2) m) (lAct a1 m + lAct a2 m)
  add_rAct : (m : Mod) -> (b1 b2 : B.Carrier) ->
    Path (rAct m (B.add b1 b2)) (rAct m b1 + rAct m b2)
  compat : (a : A.Carrier) -> (b : B.Carrier) -> (m : Mod) ->
    Path (lAct a (rAct m b)) (rAct (lAct a m) b)
  /-- Complex numbers act in the same way on both sides. -/
  scalar : (c : ℂ) -> (m : Mod) -> Path (lAct (c • A.one) m) (rAct m (c • B.one))
  lAct_one : (m : Mod) -> Path (lAct A.one m) m
  rAct_one : (m : Mod) -> Path (rAct m B.one) m
  ip_conj : (m n : Mod) -> Path (A.star (ipA m n)) (ipA n m)
  ipB_conj : (m n : Mod) -> Path (B.star (ipB m n)) (ipB n m)
  ipA_add : (m n p : Mod) -> Path (ipA (m + n) p) (A.add (ipA m p) (ipA n p))
  ipB_add : (m n p : Mod) -> Path (ipB m (n + p)) (B.add (ipB m n) (ipB m p))
  ipA_lAct : (a : A.Carrier) -> (m n : Mod) -> Path (ipA (lAct a m) n) (A.mul a (ipA m n))
  ipB_rAct : (m n : Mod) -> (b : B.Carrier) -> Path (ipB m (rAct n b)) (B.mul (ipB m n) b)
  ip_assoc : (m n p : Mod) -> Path (lAct (ipA m n) p) (rAct m (ipB n p))
  ipA_pos : (m : Mod) -> IsPositive A (ipA m m)
  ipB_pos : (m : Mod) -> IsPositive B (ipB m m)
  norm_ipA : (m : Mod) -> Path (A.norm (ipA m m)) (‖m‖ * ‖m‖)
  norm_ipB : (m : Mod) -> Path (B.norm (ipB m m)) (‖m‖ * ‖m‖)
  /-- The inner product with values in `A` is full. -/
  fullA : Dense (AddSubgroup.closure (Set.range fun p : Mod × Mod => ipA p.1 p.2) : Set A.Carrier)
  /-- The inner product with values in `B` is full. -/
  fullB : Dense (AddSubgroup.closure (Set.range fun p : Mod × Mod => ipB p.1 p.2) : Set B.Carrier)

attribute [instance] MoritaBimod.normedGroup MoritaBimod.completeM

/-- Every C*-algebra is an equivalence bimodule over itself, with `⟨m, n⟩ = m n*` and
`⟨m, n⟩ = m* n`. -/
noncomputable def MoritaBimod.self (A : CStarAlg.{u}) : MoritaBimod A A where
  Mod := A.Carrier
  lAct := fun a m => a * m
  rAct := fun m b => m * b
  ipA := fun m n => m * Star.star n
  ipB := fun m n => Star.star m * n
  lAct_mul := fun a b m => Path.stepChain (_root_.mul_assoc a b m)
  rAct_mul := fun a b m => Path.stepChain (_root_.mul_assoc m a b)
  lAct_add := fun a m n => Path.stepChain (_root_.mul_add a m n)
  rAct_add := fun m n b => Path.stepChain (_root_.add_mul m n b)
  add_lAct := fun a b m => Path.stepChain (_root_.add_mul a b m)
  add_rAct := fun m a b => Path.stepChain (_root_.mul_add m a b)
  compat := fun a b m => Path.stepChain (_root_.mul_assoc a m b).symm
  scalar := fun c m => Path.stepChain (by
    show c • (1 : A.Carrier) * m = m * c • (1 : A.Carrier)
    rw [smul_mul_assoc, mul_smul_comm, _root_.one_mul, _root_.mul_one])
  lAct_one := fun m => Path.stepChain (_root_.one_mul m)
  rAct_one := fun m => Path.stepChain (_root_.mul_one m)
  ip_conj := fun m n => Path.stepChain (by
    show Star.star (m * Star.star n) = n * Star.star m
    rw [StarMul.star_mul, _root_.star_star])
  ipB_conj := fun m n => Path.stepChain (by
    show Star.star (Star.star m * n) = Star.star n * m
    rw [StarMul.star_mul, _root_.star_star])
  ipA_add := fun m n p => Path.stepChain (_root_.add_mul m n _)
  ipB_add := fun m n p => Path.stepChain (_root_.mul_add _ n p)
  ipA_lAct := fun a m n => Path.stepChain (_root_.mul_assoc a m _)
  ipB_rAct := fun m n b => Path.stepChain (_root_.mul_assoc _ n b).symm
  ip_assoc := fun m n p => Path.stepChain (_root_.mul_assoc m _ p)
  ipA_pos := fun m => ⟨Star.star m, by
    show m * Star.star m = Star.star (Star.star m) * Star.star m
    rw [_root_.star_star]⟩
  ipB_pos := fun m => ⟨m, rfl⟩
  norm_ipA := fun m => Path.stepChain CStarRing.norm_self_mul_star
  norm_ipB := fun m => Path.stepChain CStarRing.norm_star_mul_self
  fullA := by
    refine (dense_univ).mono fun a _ => AddSubgroup.subset_closure ⟨(a, 1), ?_⟩
    show a * Star.star (1 : A.Carrier) = a
    rw [_root_.star_one, _root_.mul_one]
  fullB := by
    refine (dense_univ).mono fun a _ => AddSubgroup.subset_closure ⟨(1, a), ?_⟩
    show Star.star (1 : A.Carrier) * a = a
    rw [_root_.star_one, _root_.one_mul]

variable {B : CStarAlg.{u}} (M : MoritaBimod A B)

-- ============================================================================
-- Theorem 32: Triple left action via trans
-- ============================================================================
noncomputable def morita_lAct_triple (a1 a2 a3 : A.Carrier) (m : M.Mod) :
    Path (M.lAct (A.mul (A.mul a1 a2) a3) m)
         (M.lAct a1 (M.lAct a2 (M.lAct a3 m))) :=
  Path.trans
    (M.lAct_mul (A.mul a1 a2) a3 m)
    (M.lAct_mul a1 a2 (M.lAct a3 m))

-- ============================================================================
-- Theorem 33: Left action of one is identity (reversed)
-- ============================================================================
noncomputable def morita_lAct_one_symm (m : M.Mod) :
    Path m (M.lAct A.one m) :=
  Path.symm (M.lAct_one m)

-- ============================================================================
-- Theorem 34: Inner product double conjugation
-- ============================================================================
noncomputable def morita_ip_double_conj (m n : M.Mod) :
    Path (A.star (A.star (M.ipA m n))) (M.ipA m n) :=
  A.star_star (M.ipA m n)

-- ============================================================================
-- Theorem 35: Inner product conjugation chain
-- ============================================================================
noncomputable def morita_ip_conj_chain (m n : M.Mod) :
    Path (A.star (A.star (M.ipA m n))) (M.ipA m n) :=
  Path.trans
    (congrArg A.star (M.ip_conj m n))
    (M.ip_conj n m)

-- ============================================================================
-- Theorem 36: Compatibility with identity
-- ============================================================================
noncomputable def morita_compat_one (m : M.Mod) :
    Path (M.lAct A.one (M.rAct m B.one)) (M.rAct (M.lAct A.one m) B.one) :=
  M.compat A.one B.one m

-- ============================================================================
-- Theorem 37: Compatibility simplification chain
-- ============================================================================
noncomputable def morita_compat_simplify (m : M.Mod) :
    Path (M.lAct A.one (M.rAct m B.one)) m :=
  Path.trans
    (M.compat A.one B.one m)
    (Path.trans
      (congrArg (fun x => M.rAct x B.one) (M.lAct_one m))
      (M.rAct_one m))

-- ============================================================================
-- Section 8: Noncommutative Torus
-- ============================================================================

/-- Two unitaries in a C*-algebra with `V U = θ U V` for a complex number `θ` of absolute value 1. The
noncommutative torus is the universal algebra with such a pair; that `alg` is universal isn't
recorded. -/
structure NCTorus where
  alg : CStarAlg.{u}
  U : alg.Carrier
  V : alg.Carrier
  /-- The number `θ`. -/
  param : ℂ
  param_norm : ‖param‖ = 1
  -- VU = theta * UV
  comm_rel : Path (alg.mul V U) (alg.mul (param • alg.one) (alg.mul U V))
  -- Unitarity
  U_unitary : Path (alg.mul (alg.star U) U) alg.one
  V_unitary : Path (alg.mul (alg.star V) V) alg.one
  U_unitary' : Path (alg.mul U (alg.star U)) alg.one
  V_unitary' : Path (alg.mul V (alg.star V)) alg.one

variable (T : NCTorus.{u})

/-- The number `θ` as an element of the algebra. -/
noncomputable def NCTorus.theta : T.alg.Carrier := T.param • T.alg.one

/-- `θ` commutes with every element. -/
noncomputable def NCTorus.theta_central (a : T.alg.Carrier) :
    Path (T.alg.mul T.theta a) (T.alg.mul a T.theta) :=
  Path.stepChain (by
    show T.param • (1 : T.alg.Carrier) * a = a * T.param • (1 : T.alg.Carrier)
    rw [smul_mul_assoc, mul_smul_comm, _root_.one_mul, _root_.mul_one])

/-- `θ` is unitary. -/
noncomputable def NCTorus.theta_unitary :
    Path (T.alg.mul (T.alg.star T.theta) T.theta) T.alg.one :=
  Path.stepChain (by
    show Star.star (T.param • (1 : T.alg.Carrier)) * T.param • (1 : T.alg.Carrier) = 1
    rw [star_smul, _root_.star_one, smul_mul_smul_comm, _root_.one_mul, RCLike.star_def,
      Complex.conj_mul', T.param_norm]
    simp)

/-- If `U` and `V` commute, and the algebra isn't zero, then `θ = 1`. -/
theorem nctorus_param_eq_one (h : T.alg.mul T.U T.V = T.alg.mul T.V T.U)
    (h0 : (1 : T.alg.Carrier) ≠ 0) : T.param = 1 := by
  have h1 : T.V * T.U = T.param • (T.V * T.U) := by
    refine T.comm_rel.toEq.trans ?_
    rw [h]
    show T.param • (1 : T.alg.Carrier) * (T.V * T.U) = _
    rw [smul_mul_assoc, _root_.one_mul]
  have h2 : (T.V * T.U) * (Star.star T.U * Star.star T.V) = 1 := by
    rw [_root_.mul_assoc, ← _root_.mul_assoc T.U,
      show T.U * Star.star T.U = 1 from T.U_unitary'.toEq, _root_.one_mul]
    exact T.V_unitary'.toEq
  have h3 : (1 : T.alg.Carrier) = T.param • 1 := by
    rw [← h2, ← smul_mul_assoc, ← h1]
  by_contra hne
  have h4 : (T.param - 1) • (1 : T.alg.Carrier) = 0 := by
    rw [sub_smul, ← h3, one_smul, sub_self]
  exact (smul_ne_zero (sub_ne_zero.2 hne) h0) h4

-- ============================================================================
-- Theorem 38: Reverse commutation relation
-- ============================================================================
noncomputable def nctorus_comm_rev :
    Path (T.alg.mul T.theta (T.alg.mul T.U T.V)) (T.alg.mul T.V T.U) :=
  Path.symm T.comm_rel

-- ============================================================================
-- Theorem 39: Star of UV via anti-morphism
-- ============================================================================
noncomputable def nctorus_star_UV :
    Path (T.alg.star (T.alg.mul T.U T.V))
         (T.alg.mul (T.alg.star T.V) (T.alg.star T.U)) :=
  T.alg.star_mul T.U T.V

-- ============================================================================
-- Theorem 40: Star of VU equals star of theta*UV
-- ============================================================================
noncomputable def nctorus_star_VU :
    Path (T.alg.star (T.alg.mul T.V T.U))
         (T.alg.star (T.alg.mul T.theta (T.alg.mul T.U T.V))) :=
  congrArg T.alg.star T.comm_rel

-- ============================================================================
-- Theorem 41: Star of VU expanded
-- ============================================================================
noncomputable def nctorus_star_VU_expanded :
    Path (T.alg.star (T.alg.mul T.V T.U))
         (T.alg.mul (T.alg.star T.U) (T.alg.star T.V)) :=
  T.alg.star_mul T.V T.U

-- ============================================================================
-- Theorem 42: U*U = 1 implies norm property
-- ============================================================================
noncomputable def nctorus_U_norm :
    Path (T.alg.norm (T.alg.mul (T.alg.star T.U) T.U))
         (T.alg.norm T.U * T.alg.norm T.U) :=
  T.alg.cstar_id T.U

-- ============================================================================
-- Section 9: Traces on the algebra of a spectral triple
-- ============================================================================

/-- A spectral triple with a trace on its algebra, which is any linear functional with the
trace property, and a real number `cutoff`, for which no law is asked. The spectral action
`Tr f(D/Λ)` uses the trace of operators and a function `f`; it isn't defined here. -/
structure TraceData where
  triple : SpectralTriple.{u}
  cutoff : ℝ
  trFunc : triple.alg.Carrier -> ℂ
  -- Trace property
  trace_mul_comm : (a b : triple.alg.Carrier) ->
    Path (trFunc (triple.alg.mul a b)) (trFunc (triple.alg.mul b a))
  -- Trace linearity
  trace_add : (a b : triple.alg.Carrier) ->
    Path (trFunc (triple.alg.add a b)) (trFunc a + trFunc b)
  trace_smul : (c : ℂ) -> (a : triple.alg.Carrier) ->
    Path (trFunc (c • a)) (c * trFunc a)

variable (SA : TraceData.{u})

-- ============================================================================
-- Theorem 43: the trace property for a product of three elements
-- ============================================================================
noncomputable def spectral_trace_cyclic (a b c : SA.triple.alg.Carrier) :
    Path (SA.trFunc (SA.triple.alg.mul (SA.triple.alg.mul a b) c))
         (SA.trFunc (SA.triple.alg.mul c (SA.triple.alg.mul a b))) :=
  SA.trace_mul_comm (SA.triple.alg.mul a b) c

-- ============================================================================
-- Theorem 44: Trace of star product
-- ============================================================================
noncomputable def spectral_trace_star (a : SA.triple.alg.Carrier) :
    Path (SA.trFunc (SA.triple.alg.mul (SA.triple.alg.star a) a))
         (SA.trFunc (SA.triple.alg.mul a (SA.triple.alg.star a))) :=
  SA.trace_mul_comm (SA.triple.alg.star a) a

-- ============================================================================
-- Theorem 45: Trace linearity chain
-- ============================================================================
noncomputable def spectral_trace_linear_chain (a b c : SA.triple.alg.Carrier) :
    Path (SA.trFunc (SA.triple.alg.add a (SA.triple.alg.add b c)))
         (SA.trFunc a + (SA.trFunc b + SA.trFunc c)) :=
  Path.trans
    (SA.trace_add a (SA.triple.alg.add b c))
    (congrArg (fun x => SA.trFunc a + x) (SA.trace_add b c))

-- ============================================================================
-- Section 10: Fredholm Modules
-- ============================================================================

/-- A compact operator: the image of the unit ball is totally bounded. -/
def IsCompactOp {H : Type u} [NormedAddCommGroup H] [NormedSpace ℂ H] (T : H →L[ℂ] H) : Prop :=
  TotallyBounded (T '' Metric.closedBall 0 1)

section Compact

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Compact operators composed with bounded ones on the left. -/
theorem IsCompactOp.comp_left {T : H →L[ℂ] H} (hT : IsCompactOp T) (S : H →L[ℂ] H) :
    IsCompactOp (S.comp T) := by
  have h : (S.comp T) '' Metric.closedBall 0 1 = S '' (T '' Metric.closedBall 0 1) := by
    rw [Set.image_image]
    rfl
  unfold IsCompactOp
  rw [h]
  exact hT.image S.uniformContinuous

/-- Compact operators composed with bounded ones on the right. -/
theorem IsCompactOp.comp_right {T : H →L[ℂ] H} (hT : IsCompactOp T) (S : H →L[ℂ] H) :
    IsCompactOp (T.comp S) := by
  have hc : 0 < ‖S‖ + 1 := by positivity
  let c : ℂ := ((‖S‖ + 1 : ℝ) : ℂ)
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have hcn : ‖c‖ = ‖S‖ + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hc.le]
  refine TotallyBounded.subset ?_
    (hT.image (c • ContinuousLinearMap.id ℂ H).uniformContinuous)
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨T (c⁻¹ • S x), ⟨c⁻¹ • S x, ?_, rfl⟩, ?_⟩
  · rw [mem_closedBall_zero_iff] at hx ⊢
    rw [norm_smul, norm_inv, hcn, inv_mul_le_iff₀ hc, _root_.mul_one]
    calc ‖S x‖ ≤ ‖S‖ * ‖x‖ := S.le_opNorm x
      _ ≤ ‖S‖ * 1 := by gcongr
      _ ≤ ‖S‖ + 1 := by linarith
  · show c • T (c⁻¹ • S x) = T (S x)
    rw [map_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul]

/-- Sums of compact operators are compact. -/
theorem IsCompactOp.add {S T : H →L[ℂ] H} (hS : IsCompactOp S) (hT : IsCompactOp T) :
    IsCompactOp (S + T) := by
  refine Metric.totallyBounded_iff.2 fun ε hε => ?_
  obtain ⟨s, hs, hs'⟩ := Metric.totallyBounded_iff.1 hS (ε / 2) (half_pos hε)
  obtain ⟨t, ht, ht'⟩ := Metric.totallyBounded_iff.1 hT (ε / 2) (half_pos hε)
  refine ⟨Set.image2 (· + ·) s t, hs.image2 _ ht, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨u, hu, hu'⟩ := Set.mem_iUnion₂.1 (hs' ⟨x, hx, rfl⟩)
  obtain ⟨v, hv, hv'⟩ := Set.mem_iUnion₂.1 (ht' ⟨x, hx, rfl⟩)
  refine Set.mem_iUnion₂.2 ⟨u + v, ⟨u, hu, v, hv, rfl⟩, ?_⟩
  rw [Metric.mem_ball] at hu' hv' ⊢
  calc dist (S x + T x) (u + v) ≤ dist (S x) u + dist (T x) v := dist_add_add_le _ _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hu' hv'
    _ = ε := add_halves ε

/-- On a space of finite dimension all operators are compact. -/
theorem isCompactOp_of_proper [ProperSpace H] (T : H →L[ℂ] H) : IsCompactOp T :=
  ((isCompact_closedBall (0 : H) 1).image T.continuous).totallyBounded

end Compact

/-- Fredholm module (A, H, F): a representation on a Hilbert space and a self-adjoint operator with
`F² = 1`, whose commutators with the algebra are compact. No grading of the space is recorded, so
this is an odd Fredholm module; an even one has in addition a grading for which `F` is odd. -/
structure FredholmModule where
  alg : CStarAlg.{u}
  HSpace : Type u
  [normedGroup : NormedAddCommGroup HSpace]
  [innerProduct : InnerProductSpace ℂ HSpace]
  [completeH : CompleteSpace HSpace]
  rep : alg.Carrier -> HSpace →L[ℂ] HSpace
  F : HSpace →L[ℂ] HSpace
  -- F^2 = 1
  F_sq : (h : HSpace) -> Path (F (F h)) h
  F_selfadj : (h k : HSpace) -> Path (inner ℂ (F h) k) (inner ℂ h (F k))
  -- [F, pi(a)] compact
  F_commutes : (a : alg.Carrier) -> IsCompactOp (F.comp (rep a) - (rep a).comp F)
  -- Rep hom
  rep_mul : (a b : alg.Carrier) -> (h : HSpace) ->
    Path (rep (alg.mul a b) h) (rep a (rep b h))
  rep_add : (a b : alg.Carrier) -> (h : HSpace) -> Path (rep (alg.add a b) h) (rep a h + rep b h)
  rep_smul : (c : ℂ) -> (a : alg.Carrier) -> (h : HSpace) -> Path (rep (c • a) h) (c • rep a h)
  rep_one : (h : HSpace) -> Path (rep alg.one h) h
  rep_star : (a : alg.Carrier) -> (h k : HSpace) ->
    Path (inner ℂ (rep (alg.star a) h) k) (inner ℂ h (rep a k))

attribute [instance] FredholmModule.normedGroup FredholmModule.innerProduct
  FredholmModule.completeH

variable (FM : FredholmModule.{u})

-- ============================================================================
-- Theorem 46: Triple F application
-- ============================================================================
noncomputable def fredholm_F_triple (h : FM.HSpace) :
    Path (FM.F (FM.F (FM.F h))) (FM.F h) :=
  congrArg FM.F (FM.F_sq h)

-- ============================================================================
-- Theorem 47: Quadruple F application
-- ============================================================================
noncomputable def fredholm_F_quad (h : FM.HSpace) :
    Path (FM.F (FM.F (FM.F (FM.F h)))) h :=
  Path.trans
    (congrArg FM.F (fredholm_F_triple FM h))
    (FM.F_sq h)

/-- Theorem 48: the commutator of `F` with a product is compact:
`[F, ab] = [F, a] b + a [F, b]`. -/
theorem fredholm_F_rep_prod (a b : FM.alg.Carrier) :
    IsCompactOp (FM.F.comp ((FM.rep a).comp (FM.rep b)) - ((FM.rep a).comp (FM.rep b)).comp FM.F) := by
  have h := ((FM.F_commutes a).comp_right (FM.rep b)).add
    ((FM.F_commutes b).comp_left (FM.rep a))
  refine Eq.mp (_root_.congrArg IsCompactOp (ContinuousLinearMap.ext fun x => ?_)) h
  show FM.F (FM.rep a (FM.rep b x)) - FM.rep a (FM.F (FM.rep b x)) +
    FM.rep a (FM.F (FM.rep b x) - FM.rep b (FM.F x)) =
    FM.F (FM.rep a (FM.rep b x)) - FM.rep a (FM.rep b (FM.F x))
  rw [map_sub, sub_add_sub_cancel]

/-- Theorem 49: for a projection `e` the operator `F e F e - e` is compact. So `e F e` is invertible
modulo compact operators on the range of `e`. It is self-adjoint there, so its index is zero. The
index that pairs `F` with `e` is that of `e F e` from the even to the odd part of the range, for a
grading that `FredholmModule` doesn't record. -/
theorem index_pairing (e : Projection FM.alg) :
    IsCompactOp (FM.F.comp ((FM.rep e.elem).comp (FM.F.comp (FM.rep e.elem))) - FM.rep e.elem) := by
  have h := (FM.F_commutes e.elem).comp_right (FM.F.comp (FM.rep e.elem))
  refine Eq.mp (_root_.congrArg IsCompactOp (ContinuousLinearMap.ext fun x => ?_)) h
  show FM.F (FM.rep e.elem (FM.F (FM.rep e.elem x))) -
      FM.rep e.elem (FM.F (FM.F (FM.rep e.elem x))) =
    FM.F (FM.rep e.elem (FM.F (FM.rep e.elem x))) - FM.rep e.elem x
  rw [(FM.F_sq _).toEq, ← (FM.rep_mul e.elem e.elem x).toEq, e.idem.toEq]

-- ============================================================================
-- Theorem 50: Index pairing simplification via idempotent
-- ============================================================================
noncomputable def index_pairing_idem (e : Projection FM.alg) (h : FM.HSpace) :
    Path (FM.rep (FM.alg.mul e.elem e.elem) h) (FM.rep e.elem h) :=
  congrArg (fun x => FM.rep x h) e.idem

-- ============================================================================
-- Section 11: KK-Theory Structure
-- ============================================================================

/-- Kasparov module, in the normalized form with `F² = 1`: a Hilbert module over `B` with a
representation of `A` by adjointable operators and a self-adjoint operator `F`, whose commutators
with `A` are compact. No grading is recorded, so these are the modules for the odd group KK¹(A, B);
those for KK(A, B) have in addition a grading for which `F` is odd. The compact operators of a Hilbert module are the limits in norm of sums of the
operators `p ↦ m ⟨n, p⟩`. -/
structure KasparovMod (A B : CStarAlg.{u}) where
  Mod : Type u
  [normedGroup : NormedAddCommGroup Mod]
  [completeM : CompleteSpace Mod]
  lAct : A.Carrier -> Mod -> Mod
  rAct : Mod -> B.Carrier -> Mod
  ipB : Mod -> Mod -> B.Carrier
  F : Mod -> Mod
  -- Hilbert module
  rAct_mul : (b1 b2 : B.Carrier) -> (m : Mod) ->
    Path (rAct (rAct m b1) b2) (rAct m (B.mul b1 b2))
  rAct_add : (m n : Mod) -> (b : B.Carrier) -> Path (rAct (m + n) b) (rAct m b + rAct n b)
  add_rAct : (m : Mod) -> (b1 b2 : B.Carrier) ->
    Path (rAct m (B.add b1 b2)) (rAct m b1 + rAct m b2)
  rAct_one : (m : Mod) -> Path (rAct m B.one) m
  ipB_conj : (m n : Mod) -> Path (B.star (ipB m n)) (ipB n m)
  ipB_add : (m n p : Mod) -> Path (ipB m (n + p)) (B.add (ipB m n) (ipB m p))
  ipB_rAct : (m n : Mod) -> (b : B.Carrier) -> Path (ipB m (rAct n b)) (B.mul (ipB m n) b)
  ipB_pos : (m : Mod) -> IsPositive B (ipB m m)
  norm_ipB : (m : Mod) -> Path (B.norm (ipB m m)) (‖m‖ * ‖m‖)
  -- Representation
  lAct_mul : (a1 a2 : A.Carrier) -> (m : Mod) ->
    Path (lAct (A.mul a1 a2) m) (lAct a1 (lAct a2 m))
  lAct_one : (m : Mod) -> Path (lAct A.one m) m
  lAct_add : (a : A.Carrier) -> (m n : Mod) -> Path (lAct a (m + n)) (lAct a m + lAct a n)
  add_lAct : (a1 a2 : A.Carrier) -> (m : Mod) ->
    Path (lAct (A.add a1 a2) m) (lAct a1 m + lAct a2 m)
  scalar : (c : ℂ) -> (m : Mod) -> Path (lAct (c • A.one) m) (rAct m (c • B.one))
  compat : (a : A.Carrier) -> (b : B.Carrier) -> (m : Mod) ->
    Path (lAct a (rAct m b)) (rAct (lAct a m) b)
  lAct_adjoint : (a : A.Carrier) -> (m n : Mod) ->
    Path (ipB (lAct (A.star a) m) n) (ipB m (lAct a n))
  lAct_norm : (a : A.Carrier) -> (m : Mod) -> ‖lAct a m‖ ≤ ‖a‖ * ‖m‖
  -- The operator
  F_add : (m n : Mod) -> Path (F (m + n)) (F m + F n)
  F_rAct : (m : Mod) -> (b : B.Carrier) -> Path (F (rAct m b)) (rAct (F m) b)
  F_sq : (m : Mod) -> Path (F (F m)) m
  F_selfadj : (m n : Mod) -> Path (ipB (F m) n) (ipB m (F n))
  /-- The commutator `[F, a]` is compact. -/
  F_compat : (a : A.Carrier) -> (ε : ℝ) -> 0 < ε -> ∃ s : List (Mod × Mod), ∀ m : Mod,
    ‖F (lAct a m) - lAct a (F m) - (s.map fun p => rAct p.1 (ipB p.2 m)).sum‖ ≤ ε * ‖m‖

attribute [instance] KasparovMod.normedGroup KasparovMod.completeM

namespace KasparovMod

variable {A} {B : CStarAlg.{u}} (K : KasparovMod A B)

/-- The operator `m ↦ Σ x ⟨y, m⟩` for a list of pairs `(x, y)`. -/
def finiteRank (s : List (K.Mod × K.Mod)) (m : K.Mod) : K.Mod :=
  (s.map fun p => K.rAct p.1 (K.ipB p.2 m)).sum

/-- Compact operators of a Hilbert module: limits of finite sums of `m ↦ x ⟨y, m⟩`. -/
def IsCompact (T : K.Mod -> K.Mod) : Prop :=
  ∀ ε : ℝ, 0 < ε -> ∃ s, ∀ m, ‖T m - K.finiteRank s m‖ ≤ ε * ‖m‖

theorem lAct_sub (a : A.Carrier) (m n : K.Mod) :
    K.lAct a (m - n) = K.lAct a m - K.lAct a n := by
  have h := (K.lAct_add a (m - n) n).toEq
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem IsCompact.add {S T : K.Mod -> K.Mod} (hS : K.IsCompact S) (hT : K.IsCompact T) :
    K.IsCompact (fun m => S m + T m) := by
  intro ε hε
  obtain ⟨s, hs⟩ := hS (ε / 2) (by linarith)
  obtain ⟨t, ht⟩ := hT (ε / 2) (by linarith)
  refine ⟨s ++ t, fun m => ?_⟩
  have h : S m + T m - K.finiteRank (s ++ t) m =
      (S m - K.finiteRank s m) + (T m - K.finiteRank t m) := by
    rw [finiteRank, List.map_append, List.sum_append]
    show _ - (K.finiteRank s m + K.finiteRank t m) = _
    abel
  rw [h]
  calc _ ≤ ‖S m - K.finiteRank s m‖ + ‖T m - K.finiteRank t m‖ := norm_add_le _ _
    _ ≤ ε / 2 * ‖m‖ + ε / 2 * ‖m‖ := add_le_add (hs m) (ht m)
    _ = ε * ‖m‖ := by ring

/-- `a T` is compact if `T` is: `a (x ⟨y, m⟩) = (a x) ⟨y, m⟩`. -/
theorem IsCompact.lAct_comp {T : K.Mod -> K.Mod} (hT : K.IsCompact T) (a : A.Carrier) :
    K.IsCompact (fun m => K.lAct a (T m)) := by
  intro ε hε
  have hc : 0 < ‖a‖ + 1 := by positivity
  obtain ⟨s, hs⟩ := hT (ε / (‖a‖ + 1)) (by positivity)
  refine ⟨s.map fun p => (K.lAct a p.1, p.2), fun m => ?_⟩
  have h : K.finiteRank (s.map fun p => (K.lAct a p.1, p.2)) m = K.lAct a (K.finiteRank s m) := by
    clear hs
    induction s with
    | nil =>
      show (0 : K.Mod) = K.lAct a 0
      have h0 := K.lAct_sub a 0 0
      rw [sub_self, sub_self] at h0
      exact h0.symm
    | cons p s ih =>
      show K.rAct (K.lAct a p.1) (K.ipB p.2 m) + K.finiteRank _ m =
        K.lAct a (K.rAct p.1 (K.ipB p.2 m) + K.finiteRank s m)
      rw [ih, (K.lAct_add _ _ _).toEq, (K.compat _ _ _).toEq]
  show ‖K.lAct a (T m) - _‖ ≤ _
  rw [h, ← K.lAct_sub]
  calc _ ≤ ‖a‖ * ‖T m - K.finiteRank s m‖ := K.lAct_norm a _
    _ ≤ (‖a‖ + 1) * (ε / (‖a‖ + 1) * ‖m‖) :=
      mul_le_mul (by linarith) (hs m) (norm_nonneg _) hc.le
    _ = ε * ‖m‖ := by field_simp

/-- `T a` is compact if `T` is: `x ⟨y, a m⟩ = x ⟨a* y, m⟩`. -/
theorem IsCompact.comp_lAct {T : K.Mod -> K.Mod} (hT : K.IsCompact T) (a : A.Carrier) :
    K.IsCompact (fun m => T (K.lAct a m)) := by
  intro ε hε
  have hc : 0 < ‖a‖ + 1 := by positivity
  obtain ⟨s, hs⟩ := hT (ε / (‖a‖ + 1)) (by positivity)
  refine ⟨s.map fun p => (p.1, K.lAct (A.star a) p.2), fun m => ?_⟩
  have h : K.finiteRank (s.map fun p => (p.1, K.lAct (A.star a) p.2)) m =
      K.finiteRank s (K.lAct a m) := by
    unfold finiteRank
    rw [List.map_map]
    refine _root_.congrArg List.sum (List.map_congr_left fun p _ => ?_)
    exact _root_.congrArg (K.rAct p.1) (K.lAct_adjoint a p.2 m).toEq
  rw [h]
  calc _ ≤ ε / (‖a‖ + 1) * ‖K.lAct a m‖ := hs _
    _ ≤ ε / (‖a‖ + 1) * ((‖a‖ + 1) * ‖m‖) := by
      refine mul_le_mul_of_nonneg_left ((K.lAct_norm a m).trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ = ε * ‖m‖ := by field_simp

/-- The commutator of `F` with a product is compact. -/
theorem commutator_mul {a b : A.Carrier}
    (ha : K.IsCompact fun m => K.F (K.lAct a m) - K.lAct a (K.F m))
    (hb : K.IsCompact fun m => K.F (K.lAct b m) - K.lAct b (K.F m)) :
    K.IsCompact fun m => K.F (K.lAct (A.mul a b) m) - K.lAct (A.mul a b) (K.F m) := by
  have h := (ha.comp_lAct K b).add K (hb.lAct_comp K a)
  refine Eq.mp (_root_.congrArg K.IsCompact (funext fun m => ?_)) h
  show K.F (K.lAct a (K.lAct b m)) - K.lAct a (K.F (K.lAct b m)) +
    K.lAct a (K.F (K.lAct b m) - K.lAct b (K.F m)) = _
  rw [K.lAct_sub, sub_add_sub_cancel, (K.lAct_mul a b m).toEq, (K.lAct_mul a b (K.F m)).toEq]

end KasparovMod

variable {C : CStarAlg.{u}}
variable (KAB : KasparovMod A B)

-- ============================================================================
-- Theorem 51: KK triple left action
-- ============================================================================
noncomputable def kk_lAct_triple (a1 a2 a3 : A.Carrier) (m : KAB.Mod) :
    Path (KAB.lAct (A.mul (A.mul a1 a2) a3) m)
         (KAB.lAct a1 (KAB.lAct a2 (KAB.lAct a3 m))) :=
  Path.trans
    (KAB.lAct_mul (A.mul a1 a2) a3 m)
    (KAB.lAct_mul a1 a2 (KAB.lAct a3 m))

-- ============================================================================
-- Theorem 52: KK F triple
-- ============================================================================
noncomputable def kk_F_triple (m : KAB.Mod) :
    Path (KAB.F (KAB.F (KAB.F m))) (KAB.F m) :=
  congrArg KAB.F (KAB.F_sq m)

-- ============================================================================
-- Theorem 53: KK F quad
-- ============================================================================
noncomputable def kk_F_quad (m : KAB.Mod) :
    Path (KAB.F (KAB.F (KAB.F (KAB.F m)))) m :=
  Path.trans
    (congrArg KAB.F (kk_F_triple A KAB m))
    (KAB.F_sq m)

/-- Theorem 54: the commutator of `F` with a product of three elements is compact. -/
theorem kk_F_lAct_triple (a1 a2 a3 : A.Carrier) :
    KAB.IsCompact fun m => KAB.F (KAB.lAct (A.mul (A.mul a1 a2) a3) m) -
      KAB.lAct (A.mul (A.mul a1 a2) a3) (KAB.F m) :=
  KAB.commutator_mul (KAB.commutator_mul (KAB.F_compat a1) (KAB.F_compat a2)) (KAB.F_compat a3)

-- ============================================================================
-- Theorem 55: KK one action via F
-- ============================================================================
noncomputable def kk_F_one (m : KAB.Mod) :
    Path (KAB.F (KAB.lAct A.one m)) (KAB.F m) :=
  congrArg KAB.F (KAB.lAct_one m)

-- ============================================================================
-- Theorem 56: KK one action identity chain
-- ============================================================================
noncomputable def kk_one_F_chain (m : KAB.Mod) :
    Path (KAB.F (KAB.lAct A.one m)) (KAB.lAct A.one (KAB.F m)) :=
  Path.trans (kk_F_one A KAB m) (Path.symm (KAB.lAct_one (KAB.F m)))

-- ============================================================================
-- Theorem 57: KK right action triple
-- ============================================================================
noncomputable def kk_rAct_triple (b1 b2 b3 : B.Carrier) (m : KAB.Mod) :
    Path (KAB.rAct (KAB.rAct (KAB.rAct m b1) b2) b3)
         (KAB.rAct m (B.mul (B.mul b1 b2) b3)) :=
  Path.trans
    (congrArg (fun x => KAB.rAct x b3) (KAB.rAct_mul b1 b2 m))
    (KAB.rAct_mul (B.mul b1 b2) b3 m)

-- ============================================================================
-- Section 12: Additional Deep Path Compositions
-- ============================================================================

-- ============================================================================
-- Theorem 58: Star distributes over add (reversed direction)
-- ============================================================================
noncomputable def star_add_rev (a b : A.Carrier) :
    Path (A.add (A.star a) (A.star b)) (A.star (A.add a b)) :=
  Path.symm (A.star_add a b)

-- ============================================================================
-- Theorem 59: C*-identity combined with norm_star
-- ============================================================================
noncomputable def cstar_norm_chain (a : A.Carrier) :
    Path (A.norm (A.mul (A.star a) a))
         (A.norm a * A.norm a) :=
  A.cstar_id a

-- ============================================================================
-- Theorem 60: Norm of star product via chain
-- ============================================================================
noncomputable def norm_star_product_chain (a : A.Carrier) :
    Path (A.norm (A.mul (A.star (A.star a)) (A.star a)))
         (A.norm (A.star a) * A.norm (A.star a)) :=
  A.cstar_id (A.star a)

-- ============================================================================
-- Theorem 61: Full norm chain: ||a*a|| = ||a||^2 with star simplification
-- ============================================================================
noncomputable def full_norm_chain (a : A.Carrier) :
    Path (A.norm (A.star a) * A.norm (A.star a))
         (A.norm a * A.norm a) :=
  Path.trans
    (congrArg (fun x => x * A.norm (A.star a)) (A.norm_star a))
    (congrArg (fun x => A.norm a * x) (A.norm_star a))

-- ============================================================================
-- Theorem 62: Morita inner product chain: star(star(<m,n>)) = <m,n>
-- ============================================================================
noncomputable def morita_ip_involution (m n : M.Mod) :
    Path (A.star (A.star (M.ipA m n))) (M.ipA m n) :=
  A.star_star (M.ipA m n)

-- ============================================================================
-- Theorem 63: Morita full conjugation chain
-- ============================================================================
noncomputable def morita_full_conj_chain (m n : M.Mod) :
    Path (A.star (A.star (M.ipA m n))) (M.ipA m n) :=
  Path.trans
    (congrArg A.star (M.ip_conj m n))
    (M.ip_conj n m)

-- ============================================================================
-- Theorem 64: NC torus star relation chain
-- ============================================================================
noncomputable def nctorus_star_rel_chain :
    Path (T.alg.star (T.alg.mul T.V T.U))
         (T.alg.mul (T.alg.star (T.alg.mul T.U T.V)) (T.alg.star T.theta)) :=
  Path.trans
    (congrArg T.alg.star T.comm_rel)
    (T.alg.star_mul T.theta (T.alg.mul T.U T.V))

-- ============================================================================
-- Theorem 65: Spectral rep one chain
-- ============================================================================
noncomputable def spectral_rep_one_chain (h : S.HSpace) :
    Path (S.rep (S.alg.mul S.alg.one (S.alg.mul S.alg.one S.alg.one)) h)
         h :=
  Path.trans
    (S.rep_mul S.alg.one (S.alg.mul S.alg.one S.alg.one) h)
    (Path.trans
      (congrArg (S.rep S.alg.one) (rep_one_one S h))
      (S.rep_one h))

-- ============================================================================
-- Section 13: Two points
-- ============================================================================

/-- The Hilbert space of two points. -/
abbrev TwoPointSpace : Type := EuclideanSpace ℂ (Fin 2)

/-- Functions on two points act by multiplication. -/
noncomputable def twoPointRep (a : ℂ × ℂ) : TwoPointSpace →L[ℂ] TwoPointSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h => WithLp.toLp 2 ![a.1 * h 0, a.2 * h 1]
      map_add' := fun h k => by
        ext i
        fin_cases i <;> simp [_root_.mul_add]
      map_smul' := fun c h => by
        ext i
        fin_cases i <;> simp [mul_left_comm] }

/-- The operator that exchanges the two points and multiplies by the real number `m`. -/
noncomputable def twoPointDirac (m : ℝ) : TwoPointSpace →L[ℂ] TwoPointSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h => WithLp.toLp 2 ![m * h 1, m * h 0]
      map_add' := fun h k => by
        ext i
        fin_cases i <;> simp [_root_.mul_add]
      map_smul' := fun c h => by
        ext i
        fin_cases i <;> simp [mul_left_comm] }

@[simp] theorem twoPointRep_zero (a : ℂ × ℂ) (h : TwoPointSpace) :
    twoPointRep a h 0 = a.1 * h 0 := rfl
@[simp] theorem twoPointRep_one (a : ℂ × ℂ) (h : TwoPointSpace) :
    twoPointRep a h 1 = a.2 * h 1 := rfl
@[simp] theorem twoPointDirac_zero (m : ℝ) (h : TwoPointSpace) :
    twoPointDirac m h 0 = m * h 1 := rfl
@[simp] theorem twoPointDirac_one (m : ℝ) (h : TwoPointSpace) :
    twoPointDirac m h 1 = m * h 0 := rfl

theorem twoPoint_ext {h k : TwoPointSpace} (h0 : h 0 = k 0) (h1 : h 1 = k 1) : h = k := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- `[D, a] h = m (a₁ - a₂) (-h₁, h₀)`. -/
theorem twoPoint_commutator_norm (m : ℝ) (a : ℂ × ℂ) (h : TwoPointSpace) :
    ‖twoPointDirac m (twoPointRep a h) - twoPointRep a (twoPointDirac m h)‖ =
      |m| * ‖a.1 - a.2‖ * ‖h‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, mul_pow,
    EuclideanSpace.norm_sq_eq h, Fin.sum_univ_two, Fin.sum_univ_two]
  have h0 : (twoPointDirac m (twoPointRep a h) - twoPointRep a (twoPointDirac m h)) 0 =
      -(m * (a.1 - a.2) * h 1) := by
    simp only [PiLp.sub_apply, twoPointDirac_zero, twoPointRep_zero, twoPointRep_one]
    ring
  have h1 : (twoPointDirac m (twoPointRep a h) - twoPointRep a (twoPointDirac m h)) 1 =
      m * (a.1 - a.2) * h 0 := by
    simp only [PiLp.sub_apply, twoPointDirac_one, twoPointRep_zero, twoPointRep_one]
    ring
  rw [h0, h1, norm_neg, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  ring

theorem twoPointRep_star (a : ℂ × ℂ) (h k : TwoPointSpace) :
    inner ℂ (twoPointRep (Star.star a) h) k = inner ℂ h (twoPointRep a k) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, twoPointRep_zero, twoPointRep_one,
    RCLike.inner_apply, Prod.fst_star, Prod.snd_star, RCLike.star_def, map_mul, Complex.conj_conj]
  ring

theorem twoPointDirac_selfadj (m : ℝ) (h k : TwoPointSpace) :
    inner ℂ (twoPointDirac m h) k = inner ℂ h (twoPointDirac m k) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, twoPointDirac_zero, twoPointDirac_one,
    RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem twoPoint_denominator (m : ℝ) : (m : ℂ) * m + 1 ≠ 0 := by
  have h : ((m * m + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (by nlinarith [mul_self_nonneg m] : (0 : ℝ) < m * m + 1).ne'
  simpa using h

/-- The spectral triple of two points with the operator `D = m σ`, where `σ` exchanges them. -/
noncomputable def twoPointTriple (m : ℝ) : SpectralTriple.{0} where
  alg := pairAlg
  HSpace := TwoPointSpace
  rep := twoPointRep
  rep_mul := fun a b h => Path.stepChain (twoPoint_ext
    (_root_.mul_assoc a.1 b.1 (h 0)) (_root_.mul_assoc a.2 b.2 (h 1)))
  rep_add := fun a b h => Path.stepChain (twoPoint_ext
    (_root_.add_mul a.1 b.1 (h 0)) (_root_.add_mul a.2 b.2 (h 1)))
  rep_smul := fun c a h => Path.stepChain (twoPoint_ext
    (_root_.mul_assoc c a.1 (h 0)) (_root_.mul_assoc c a.2 (h 1)))
  rep_one := fun h => Path.stepChain (twoPoint_ext (_root_.one_mul (h 0)) (_root_.one_mul (h 1)))
  rep_star := fun a h k => Path.stepChain (twoPointRep_star a h k)
  domain := ⊤
  domain_dense := by simp
  dirac := (twoPointDirac m).toLinearMap.comp (Submodule.subtype ⊤)
  dirac_selfadj := fun h k => Path.stepChain (twoPointDirac_selfadj m h k)
  range_add_i := fun k => by
    have hm := twoPoint_denominator m
    refine ⟨⟨((m : ℂ) * m + 1)⁻¹ • (twoPointDirac m k - Complex.I • k), trivial⟩,
      twoPoint_ext ?_ ?_⟩
    · show (m : ℂ) * (((m : ℂ) * m + 1)⁻¹ * (m * k 0 - Complex.I * k 1)) +
        Complex.I * (((m : ℂ) * m + 1)⁻¹ * (m * k 1 - Complex.I * k 0)) = k 0
      linear_combination (-((m : ℂ) * m + 1)⁻¹ * k 0) * Complex.I_sq +
        k 0 * inv_mul_cancel₀ hm
    · show (m : ℂ) * (((m : ℂ) * m + 1)⁻¹ * (m * k 1 - Complex.I * k 0)) +
        Complex.I * (((m : ℂ) * m + 1)⁻¹ * (m * k 0 - Complex.I * k 1)) = k 1
      linear_combination (-((m : ℂ) * m + 1)⁻¹ * k 1) * Complex.I_sq +
        k 1 * inv_mul_cancel₀ hm
  range_sub_i := fun k => by
    have hm := twoPoint_denominator m
    refine ⟨⟨((m : ℂ) * m + 1)⁻¹ • (twoPointDirac m k + Complex.I • k), trivial⟩,
      twoPoint_ext ?_ ?_⟩
    · show (m : ℂ) * (((m : ℂ) * m + 1)⁻¹ * (m * k 0 + Complex.I * k 1)) -
        Complex.I * (((m : ℂ) * m + 1)⁻¹ * (m * k 1 + Complex.I * k 0)) = k 0
      linear_combination (-((m : ℂ) * m + 1)⁻¹ * k 0) * Complex.I_sq +
        k 0 * inv_mul_cancel₀ hm
    · show (m : ℂ) * (((m : ℂ) * m + 1)⁻¹ * (m * k 1 + Complex.I * k 0)) -
        Complex.I * (((m : ℂ) * m + 1)⁻¹ * (m * k 0 + Complex.I * k 1)) = k 1
      linear_combination (-((m : ℂ) * m + 1)⁻¹ * k 1) * Complex.I_sq +
        k 1 * inv_mul_cancel₀ hm
  compact_resolvent := (isCompact_closedBall (0 : TwoPointSpace) 1).totallyBounded.subset
    (by
      rintro k ⟨h, -, hk, -⟩
      exact mem_closedBall_zero_iff.2 hk)
  smooth := ⊤
  smooth_dense := by simp
  rep_domain := fun _ _ _ => trivial
  bounded_commutator := fun a _ => ⟨_, fun h => (twoPoint_commutator_norm m a h).le⟩

/-- The evaluation at one of the two points, a pure state. -/
noncomputable def twoPointState (p : Bool) : PureState pairAlg where
  eval := fun a => if p then a.1 else a.2
  eval_add := fun a b => Path.stepChain (by cases p <;> rfl)
  eval_smul := fun c a => Path.stepChain (by cases p <;> rfl)
  eval_nonneg := fun a => by
    cases p
    · exact ⟨‖a.2‖ ^ 2, by positivity, by
        show Star.star a.2 * a.2 = _
        rw [RCLike.star_def, Complex.conj_mul']
        simp⟩
    · exact ⟨‖a.1‖ ^ 2, by positivity, by
        show Star.star a.1 * a.1 = _
        rw [RCLike.star_def, Complex.conj_mul']
        simp⟩
  eval_one := Path.stepChain (by cases p <;> rfl)
  extreme := fun phi psi t ht ht' h => by
    -- the function that is 1 at the other point
    let e : ℂ × ℂ := if p then (0, 1) else (1, 0)
    have hee : Star.star e * e = e := by
      cases p <;> simp [e, Prod.ext_iff]
    have hx : ∀ x : ℂ × ℂ, x = (if p then x.1 else x.2) • (1 : ℂ × ℂ) +
        (if p then x.2 - x.1 else x.1 - x.2) • e := by
      intro x
      cases p <;> simp [e, Prod.ext_iff]
    obtain ⟨r, hr, h1⟩ := phi.eval_nonneg e
    obtain ⟨s, hs, h2⟩ := psi.eval_nonneg e
    have h1' : phi.eval e = r := by rw [← h1]; exact _root_.congrArg phi.eval hee.symm
    have h2' : psi.eval e = s := by rw [← h2]; exact _root_.congrArg psi.eval hee.symm
    have h3 := h e
    have h0 : (if p then e.1 else e.2) = (0 : ℂ) := by cases p <;> rfl
    rw [h0, h1', h2'] at h3
    have h4 : (0 : ℝ) = t * r + (1 - t) * s := by exact_mod_cast h3
    have hr0 : r = 0 := by nlinarith [mul_nonneg ht.le hr, mul_nonneg (by linarith : 0 ≤ 1 - t) hs]
    funext x
    have h6 : phi.eval (1 : ℂ × ℂ) = 1 := phi.eval_one.toEq
    have h7 := (phi.eval_smul (if p then x.1 else x.2) (1 : ℂ × ℂ)).toEq
    have h8 := (phi.eval_smul (if p then x.2 - x.1 else x.1 - x.2) e).toEq
    rw [h6, _root_.mul_one] at h7
    rw [h1', hr0, Complex.ofReal_zero, mul_zero] at h8
    refine (_root_.congrArg phi.eval (hx x)).trans ((phi.eval_add _ _).toEq.trans ?_)
    exact (_root_.congrArg₂ (· + ·) h7 h8).trans (_root_.add_zero _)

/-- Connes' distance of the two points is `1 / m`. -/
theorem twoPoint_distance (m : ℝ) (hm : 0 < m) :
    connesMetric (twoPointTriple m) (twoPointState true).toState (twoPointState false).toState =
      ENNReal.ofReal (1 / m) := by
  let f : (twoPointTriple m).smooth → ℂ × ℂ := fun a => a.1
  have hbound : ∀ a : (twoPointTriple m).smooth, (twoPointTriple m).CommutatorBound a 1 ↔
      m * ‖(f a).1 - (f a).2‖ ≤ 1 := by
    intro a
    constructor
    · intro h
      have h1 := h ⟨WithLp.toLp 2 ![1, 0], trivial⟩
      have h2 := twoPoint_commutator_norm m (f a) (WithLp.toLp 2 ![1, 0])
      have h3 : ‖(WithLp.toLp 2 ![1, 0] : TwoPointSpace)‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        simp
      have h4 := h2.symm.le.trans h1
      rw [abs_of_pos hm] at h4
      change _ * ‖(WithLp.toLp 2 ![1, 0] : TwoPointSpace)‖ ≤
        1 * ‖(WithLp.toLp 2 ![1, 0] : TwoPointSpace)‖ at h4
      rwa [h3, _root_.mul_one, _root_.mul_one] at h4
    · intro h k
      refine (twoPoint_commutator_norm m (f a) k.1).le.trans ?_
      rw [abs_of_pos hm]
      exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  refine le_antisymm (iSup₂_le fun a ha => ENNReal.ofReal_le_ofReal ?_) ?_
  · show ‖(f a).1 - (f a).2‖ ≤ 1 / m
    rw [le_div_iff₀ hm, mul_comm]
    exact (hbound a).1 ha
  · let a : (twoPointTriple m).smooth := ⟨((1 / m : ℝ), 0), trivial⟩
    have ha : m * ‖(f a).1 - (f a).2‖ ≤ 1 := by
      show m * ‖((1 / m : ℝ) : ℂ) - 0‖ ≤ 1
      rw [sub_zero, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_one_div_cancel hm.ne']
    refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (a : (twoPointTriple m).smooth)
      (_ : (twoPointTriple m).CommutatorBound a 1) =>
        ENNReal.ofReal ‖(twoPointState true).eval (f a) - (twoPointState false).eval (f a)‖)
      a ((hbound a).2 ha))
    show _ = ENNReal.ofReal ‖((1 / m : ℝ) : ℂ) - 0‖
    rw [sub_zero, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- The Fredholm module of two points: `F` exchanges them. -/
noncomputable def twoPointFredholm : FredholmModule.{0} where
  alg := pairAlg
  HSpace := TwoPointSpace
  rep := twoPointRep
  F := twoPointDirac 1
  F_sq := fun h => Path.stepChain (twoPoint_ext (by simp) (by simp))
  F_selfadj := fun h k => Path.stepChain (twoPointDirac_selfadj 1 h k)
  F_commutes := fun _ => isCompactOp_of_proper _
  rep_mul := (twoPointTriple 1).rep_mul
  rep_add := (twoPointTriple 1).rep_add
  rep_smul := (twoPointTriple 1).rep_smul
  rep_one := (twoPointTriple 1).rep_one
  rep_star := (twoPointTriple 1).rep_star

/-- In this module `F` doesn't commute with the algebra. -/
theorem twoPointFredholm_not_commute : ∃ a h, twoPointFredholm.F (twoPointFredholm.rep a h) ≠
    twoPointFredholm.rep a (twoPointFredholm.F h) := by
  refine ⟨((1, 0) : ℂ × ℂ), WithLp.toLp 2 ![1, 0], fun h => ?_⟩
  have h1 := twoPoint_commutator_norm 1 (1, 0) (WithLp.toLp 2 ![1, 0])
  rw [show twoPointDirac 1 (twoPointRep (1, 0) (WithLp.toLp 2 ![1, 0])) =
    twoPointRep (1, 0) (twoPointDirac 1 (WithLp.toLp 2 ![1, 0])) from h, sub_self, norm_zero,
    EuclideanSpace.norm_eq] at h1
  simp at h1

end NoncommutativeGeomDeep
end Algebra
end Path
end ComputationalPaths

namespace ComputationalPaths.Path.Algebra.NoncommutativeGeom

/-! ## Representative noncommutative-geometry paths -/

@[inline] noncomputable def star_quad
    (A : ComputationalPaths.Path.Algebra.NoncommutativeGeomDeep.CStarAlg)
    (a : A.Carrier) :=
  ComputationalPaths.Path.Algebra.NoncommutativeGeomDeep.star_quad A a

theorem star_quad_length
    (A : ComputationalPaths.Path.Algebra.NoncommutativeGeomDeep.CStarAlg)
    (a : A.Carrier) :
    _root_.ComputationalPaths.Path.length (star_quad A a) =
      _root_.ComputationalPaths.Path.length (A.star_star a) +
      _root_.ComputationalPaths.Path.length (A.star_star a) := by
  simp [star_quad, ComputationalPaths.Path.Algebra.NoncommutativeGeomDeep.star_quad]

@[inline] noncomputable def star_add_rev
    (A : ComputationalPaths.Path.Algebra.NoncommutativeGeomDeep.CStarAlg)
    (a b : A.Carrier) :=
  ComputationalPaths.Path.Algebra.NoncommutativeGeomDeep.star_add_rev A a b

theorem star_add_rev_length
    (A : ComputationalPaths.Path.Algebra.NoncommutativeGeomDeep.CStarAlg)
    (a b : A.Carrier) :
    _root_.ComputationalPaths.Path.length (star_add_rev A a b) =
      _root_.ComputationalPaths.Path.length (A.star_add a b) := by
  simp [star_add_rev, ComputationalPaths.Path.Algebra.NoncommutativeGeomDeep.star_add_rev]

@[inline] noncomputable def full_norm_chain
    (A : ComputationalPaths.Path.Algebra.NoncommutativeGeomDeep.CStarAlg)
    (a : A.Carrier) :=
  ComputationalPaths.Path.Algebra.NoncommutativeGeomDeep.full_norm_chain A a

theorem full_norm_chain_length
    (A : ComputationalPaths.Path.Algebra.NoncommutativeGeomDeep.CStarAlg)
    (a : A.Carrier) :
    _root_.ComputationalPaths.Path.length (full_norm_chain A a) =
      _root_.ComputationalPaths.Path.length (A.norm_star a) +
      _root_.ComputationalPaths.Path.length (A.norm_star a) := by
  simp [full_norm_chain,
    ComputationalPaths.Path.Algebra.NoncommutativeGeomDeep.full_norm_chain]

@[inline] noncomputable def nctorus_star_rel_chain
    (T : ComputationalPaths.Path.Algebra.NoncommutativeGeomDeep.NCTorus) :=
  ComputationalPaths.Path.Algebra.NoncommutativeGeomDeep.nctorus_star_rel_chain T

theorem nctorus_star_rel_chain_length
    (T : ComputationalPaths.Path.Algebra.NoncommutativeGeomDeep.NCTorus) :
    _root_.ComputationalPaths.Path.length (nctorus_star_rel_chain T) =
      _root_.ComputationalPaths.Path.length T.comm_rel +
      _root_.ComputationalPaths.Path.length
        (T.alg.star_mul T.theta (T.alg.mul T.U T.V)) := by
  simp [nctorus_star_rel_chain,
    ComputationalPaths.Path.Algebra.NoncommutativeGeomDeep.nctorus_star_rel_chain]

@[inline] noncomputable def spectral_rep_one_chain
    (S : ComputationalPaths.Path.Algebra.NoncommutativeGeomDeep.SpectralTriple)
    (h : S.HSpace) :=
  ComputationalPaths.Path.Algebra.NoncommutativeGeomDeep.spectral_rep_one_chain S h

theorem spectral_rep_one_chain_length
    (S : ComputationalPaths.Path.Algebra.NoncommutativeGeomDeep.SpectralTriple)
    (h : S.HSpace) :
    _root_.ComputationalPaths.Path.length (spectral_rep_one_chain S h) =
      _root_.ComputationalPaths.Path.length
        (S.rep_mul S.alg.one (S.alg.mul S.alg.one S.alg.one) h) +
      (_root_.ComputationalPaths.Path.length
        (ComputationalPaths.Path.Algebra.NoncommutativeGeomDeep.rep_one_one S h) +
       _root_.ComputationalPaths.Path.length (S.rep_one h)) := by
  simp [spectral_rep_one_chain,
    ComputationalPaths.Path.Algebra.NoncommutativeGeomDeep.spectral_rep_one_chain]

end ComputationalPaths.Path.Algebra.NoncommutativeGeom
