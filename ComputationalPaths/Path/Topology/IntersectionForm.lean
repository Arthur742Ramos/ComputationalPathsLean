/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric bilinear forms over the integers

The intersection form of a closed oriented manifold of dimension `4k` is a symmetric bilinear form
on its middle homology, and it is unimodular by Poincaré duality. This module treats the forms.

## Main results

- `evenForm_iff`: all values of a form are even exactly if the diagonal is
- `Signature`: an orthogonal basis with the signs of its values.
  `Signature.bPlus_add_bMinus` and `Signature.positiveDefinite_iff`
- `hyperbolicForm_even`, `hyperbolicForm_indefinite`, `hyperbolicForm_not_diagonal`
- `e8Form`: even (`e8Form_even`), unimodular (`e8Unimodular`) and positive definite
  (`e8Form_positiveDefinite`), with signature 8 (`e8Signature_eq`)
- `e8Form_not_diagonal`: it is not isometric to a diagonal form with entries `1` and `-1`
- `e8_not_smooth`: so Donaldson's theorem excludes it as the form of a smooth manifold

## Not formalized

Manifolds, their homology, and the theorems of Donaldson and Freedman. `DonaldsonTheorem` and
`FreedmanClassification` are statements about a predicate or a family of forms, which appear as
hypotheses. That the numbers in `Signature` don't depend on the basis (Sylvester) is shown here for
definite forms only.

## References

- Donaldson-Kronheimer, "The Geometry of 4-Manifolds"
- Milnor-Husemoller, "Symmetric Bilinear Forms"
- Scorpan, "The Wild World of 4-Manifolds"
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace IntersectionForm

open Matrix

universe u

/-! ## Bilinear forms -/

/-- A symmetric bilinear form over ℤ on a free abelian group of rank r. -/
structure SymBilinearForm where
  /-- Rank of the free abelian group. -/
  rank : Nat
  /-- The matrix of the form. -/
  coeff : Fin rank → Fin rank → Int
  /-- Symmetry. -/
  symm : ∀ i j, coeff i j = coeff j i

namespace SymBilinearForm

/-- The matrix of the form. -/
def matrix (Q : SymBilinearForm) : Matrix (Fin Q.rank) (Fin Q.rank) Int := Matrix.of Q.coeff

/-- The value `Q(v, v)`. -/
def value (Q : SymBilinearForm) (v : Fin Q.rank → Int) : Int := v ⬝ᵥ Q.matrix *ᵥ v

/-- The determinant. -/
def det (Q : SymBilinearForm) : Int := Q.matrix.det

theorem value_eq_sum (Q : SymBilinearForm) (v : Fin Q.rank → Int) :
    Q.value v = ∑ p : Fin Q.rank × Fin Q.rank, v p.1 * (Q.coeff p.1 p.2 * v p.2) := by
  rw [Fintype.sum_prod_type]
  simp only [value, dotProduct, mulVec, matrix, Matrix.of_apply, Finset.mul_sum]

theorem value_single (Q : SymBilinearForm) (i : Fin Q.rank) :
    Q.value (Pi.single i 1) = Q.coeff i i := by
  simp [value, matrix]

theorem value_smul (Q : SymBilinearForm) (c : Int) (v : Fin Q.rank → Int) :
    Q.value (c • v) = c ^ 2 * Q.value v := by
  simp only [value, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- The value at the image of a vector under a matrix. -/
theorem value_mulVec (Q : SymBilinearForm) {n : Nat} (P : Matrix (Fin Q.rank) (Fin n) Int)
    (w : Fin n → Int) : Q.value (P *ᵥ w) = w ⬝ᵥ (Pᵀ * Q.matrix * P) *ᵥ w := by
  rw [value, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec w Pᵀ, vecMul_transpose]

end SymBilinearForm

open SymBilinearForm

/-- A form whose determinant is a unit. -/
structure UnimodularForm extends SymBilinearForm where
  /-- The determinant is `1` or `-1`. -/
  unimod : toSymBilinearForm.det = 1 ∨ toSymBilinearForm.det = -1

/-- A form with an integral inverse is unimodular. -/
theorem unimodular_of_inverse (Q : SymBilinearForm) (B : Matrix (Fin Q.rank) (Fin Q.rank) Int)
    (h : Q.matrix * B = 1) : Q.det = 1 ∨ Q.det = -1 := by
  have h' : Q.matrix.det * B.det = 1 := by rw [← det_mul, h, det_one]
  exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h')

/-! ## The form of a manifold -/

/-- The data of a manifold that matter here: a type of points, the rank of the homology in the
middle dimension, and a unimodular form of that rank. -/
structure IntersectionFormData (k : Nat) where
  /-- The points. -/
  manifold : Type u
  /-- The rank of the homology in degree `2k`. -/
  middleRank : Nat
  /-- The form. -/
  form : UnimodularForm
  /-- The ranks agree. -/
  rank_eq : Path form.rank middleRank

/-! ## Definite and indefinite forms -/

/-- All values at nonzero vectors are positive. -/
def PositiveDefinite (Q : SymBilinearForm) : Prop := ∀ v, v ≠ 0 → 0 < Q.value v

/-- All values at nonzero vectors are negative. -/
def NegativeDefinite (Q : SymBilinearForm) : Prop := ∀ v, v ≠ 0 → Q.value v < 0

/-- Positive or negative definite. -/
def DefiniteForm (Q : SymBilinearForm) : Prop := PositiveDefinite Q ∨ NegativeDefinite Q

/-- The form has positive and negative values. -/
def IndefiniteForm (Q : SymBilinearForm) : Prop := (∃ v, 0 < Q.value v) ∧ ∃ w, Q.value w < 0

/-- An indefinite form is not definite. -/
theorem IndefiniteForm.not_definite {Q : SymBilinearForm} (h : IndefiniteForm Q) :
    ¬ DefiniteForm Q := by
  have h₀ : Q.value 0 = 0 := by simp [value]
  obtain ⟨⟨v, hv⟩, ⟨w, hw⟩⟩ := h
  rintro (hp | hn)
  · have := hp w (by rintro rfl; omega)
    omega
  · have := hn v (by rintro rfl; omega)
    omega

/-- An orthogonal basis up to a scalar, with nonzero values. The number of positive and negative
values gives the signature. -/
structure Signature (Q : SymBilinearForm) where
  /-- The basis, as columns. -/
  basis : Matrix (Fin Q.rank) (Fin Q.rank) Int
  /-- The inverse up to `scale`. -/
  cobasis : Matrix (Fin Q.rank) (Fin Q.rank) Int
  /-- The scalar. -/
  scale : Int
  /-- The scalar is not zero. -/
  scale_ne : scale ≠ 0
  /-- The inverse law on one side. -/
  left : cobasis * basis = scale • (1 : Matrix (Fin Q.rank) (Fin Q.rank) Int)
  /-- The inverse law on the other side. -/
  right : basis * cobasis = scale • (1 : Matrix (Fin Q.rank) (Fin Q.rank) Int)
  /-- The values at the basis. -/
  diag : Fin Q.rank → Int
  /-- They are not zero. -/
  diag_ne : ∀ i, diag i ≠ 0
  /-- The basis is orthogonal and has these values. -/
  orthogonal : basisᵀ * Q.matrix * basis = Matrix.diagonal diag

namespace Signature

variable {Q : SymBilinearForm}

/-- The number of positive values. -/
def bPlus (S : Signature Q) : Nat := (Finset.univ.filter fun i => 0 < S.diag i).card

/-- The number of negative values. -/
def bMinus (S : Signature Q) : Nat := (Finset.univ.filter fun i => ¬ 0 < S.diag i).card

/-- The signature. -/
def signature (S : Signature Q) : Int := (S.bPlus : Int) - S.bMinus

/-- The two numbers add up to the rank. -/
noncomputable def bPlus_add_bMinus (S : Signature Q) : Path (S.bPlus + S.bMinus) Q.rank :=
  Path.stepChain (by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i => 0 < S.diag i
    rwa [Finset.card_univ, Fintype.card_fin] at h)

/-- The value at a combination of basis vectors. -/
theorem value_basis (S : Signature Q) (w : Fin Q.rank → Int) :
    Q.value (S.basis *ᵥ w) = ∑ i, S.diag i * w i ^ 2 := by
  rw [value_mulVec, S.orthogonal]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The form is positive definite exactly if no value at the basis is negative. -/
theorem positiveDefinite_iff (S : Signature Q) : PositiveDefinite Q ↔ S.bMinus = 0 := by
  rw [bMinus, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h i _
    rw [not_not]
    have hv := S.value_basis (Pi.single i 1)
    have hs : ∑ j, S.diag j * (Pi.single i 1 : Fin Q.rank → Int) j ^ 2 = S.diag i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    rw [hs] at hv
    rw [← hv]
    refine h _ fun h₀ => S.scale_ne ?_
    have h₁ : S.cobasis *ᵥ (S.basis *ᵥ (Pi.single i 1 : Fin Q.rank → Int)) = 0 := by
      rw [h₀, mulVec_zero]
    rw [mulVec_mulVec, S.left, smul_mulVec, one_mulVec] at h₁
    simpa using congrFun h₁ i
  · intro h v hv
    have hd : ∀ i, 0 < S.diag i := fun i => not_not.1 (h (Finset.mem_univ i))
    have hw : S.basis *ᵥ (S.cobasis *ᵥ v) = S.scale • v := by
      rw [mulVec_mulVec, S.right, smul_mulVec, one_mulVec]
    have hne : S.cobasis *ᵥ v ≠ 0 := by
      intro h₀
      rw [h₀, mulVec_zero] at hw
      exact hv ((smul_eq_zero.1 hw.symm).resolve_left S.scale_ne)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have hpos : 0 < Q.value (S.scale • v) := by
      rw [← hw, S.value_basis]
      refine Finset.sum_pos' (fun j _ => mul_nonneg (hd j).le (sq_nonneg _))
        ⟨i, Finset.mem_univ i, mul_pos (hd i) (pow_pos_of_ne hi)⟩
    rw [value_smul] at hpos
    exact pos_of_mul_pos_of_nonneg_left hpos (sq_nonneg _)
where
  pow_pos_of_ne {a : Int} (h : a ≠ (0 : Int)) : 0 < a ^ 2 :=
    lt_of_le_of_ne (sq_nonneg a) (Ne.symm (pow_ne_zero 2 h))
  pos_of_mul_pos_of_nonneg_left {a b : Int} (h : 0 < a * b) (ha : 0 ≤ a) : 0 < b := by
    rcases lt_or_ge 0 b with hb | hb
    · exact hb
    · exact absurd (mul_nonpos_of_nonneg_of_nonpos ha hb) (not_le.2 h)

/-- For a positive definite form the signature is the rank, whatever the basis. -/
noncomputable def signature_of_positiveDefinite (S : Signature Q) (h : PositiveDefinite Q) :
    Path S.signature Q.rank :=
  Path.stepChain (by
    have h₀ := S.positiveDefinite_iff.1 h
    have h₁ := S.bPlus_add_bMinus.toEq
    rw [signature]
    omega)

end Signature

/-! ## Even and odd forms -/

/-- All values of the form are even. -/
def EvenForm (Q : SymBilinearForm) : Prop := ∀ v, Even (Q.value v)

/-- Some value of the form is odd. -/
def OddForm (Q : SymBilinearForm) : Prop := ∃ v, ¬ Even (Q.value v)

/-- A form is even exactly if its diagonal entries are, because the other terms come in equal
pairs. -/
theorem evenForm_iff (Q : SymBilinearForm) : EvenForm Q ↔ ∀ i, Even (Q.coeff i i) := by
  constructor
  · intro h i
    rw [← Q.value_single]
    exact h _
  · intro h v
    rw [← ZMod.intCast_eq_zero_iff_even, value_eq_sum, Int.cast_sum]
    refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ (fun _ _ => Finset.mem_univ _)
      (fun _ _ => rfl)
    · rintro ⟨i, j⟩ _
      have hs : v j * (Q.coeff j i * v i) = v i * (Q.coeff i j * v j) := by
        rw [Q.symm j i]
        ring
      show ((v i * (Q.coeff i j * v j) : Int) : ZMod 2) + (v j * (Q.coeff j i * v i) : Int) = 0
      rw [hs]
      exact CharTwo.add_self_eq_zero _
    · rintro ⟨i, j⟩ _ hne heq
      obtain rfl : j = i := _root_.congrArg Prod.fst heq
      refine hne ((ZMod.intCast_eq_zero_iff_even).2 ?_)
      exact ((h j).mul_right (v j)).mul_left (v j)

/-! ## Isometries -/

/-- Two forms that differ by a change of basis. -/
def Isometric (Q Q' : SymBilinearForm) : Prop :=
  ∃ (P : Matrix (Fin Q.rank) (Fin Q'.rank) Int) (P' : Matrix (Fin Q'.rank) (Fin Q.rank) Int),
    P * P' = 1 ∧ P' * P = 1 ∧ Pᵀ * Q.matrix * P = Q'.matrix

theorem Isometric.refl (Q : SymBilinearForm) : Isometric Q Q :=
  ⟨1, 1, by simp, by simp, by simp⟩

/-- Every value of the second form is a value of the first. -/
theorem Isometric.value {Q Q' : SymBilinearForm} (h : Isometric Q Q') (w : Fin Q'.rank → Int) :
    ∃ v, Q.value v = Q'.value w := by
  obtain ⟨P, _, _, _, hP⟩ := h
  exact ⟨P *ᵥ w, by rw [value_mulVec, hP]; rfl⟩

/-- Evenness doesn't depend on the basis. -/
theorem Isometric.even {Q Q' : SymBilinearForm} (h : Isometric Q Q') (hQ : EvenForm Q) :
    EvenForm Q' := by
  intro w
  obtain ⟨v, hv⟩ := h.value w
  rw [← hv]
  exact hQ v

/-- A form of positive rank is not isometric to the form of rank zero. -/
theorem Isometric.rank_ne_zero {Q Q' : SymBilinearForm} (h : Isometric Q Q') (hQ : Q.rank ≠ 0) :
    Q'.rank ≠ 0 := by
  obtain ⟨P, P', hP, _, _⟩ := h
  intro h₀
  have : IsEmpty (Fin Q'.rank) := by
    rw [h₀]
    infer_instance
  let i : Fin Q.rank := ⟨0, Nat.pos_of_ne_zero hQ⟩
  have h₁ := congrFun (congrFun hP i) i
  rw [Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty, Matrix.one_apply_eq] at h₁
  exact absurd h₁ (by decide)

/-! ## Diagonal forms -/

/-- The form with `m` entries `1` and `n` entries `-1` on the diagonal. -/
def diagonalForm (m n : Nat) : SymBilinearForm where
  rank := m + n
  coeff := fun i j =>
    if i = j then
      if i.val < m then 1 else -1
    else 0
  symm := by
    intro i j
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h]

/-- The standard basis is orthogonal for a diagonal form. -/
def diagonalSignature (m n : Nat) : Signature (diagonalForm m n) where
  basis := 1
  cobasis := 1
  scale := 1
  scale_ne := by decide
  left := by simp
  right := by simp
  diag := fun i => if i.val < m then 1 else -1
  diag_ne := fun i => by split <;> decide
  orthogonal := by
    rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    rfl

/-- The numbers of positive and negative values are `m` and `n`. -/
theorem diagonalSignature_numbers (m n : Nat) :
    (diagonalSignature m n).bPlus = m ∧ (diagonalSignature m n).bMinus = n := by
  have h : (diagonalSignature m n).bPlus = m := by
    have hf : ∀ i : Fin (m + n), (0 < (if i.val < m then (1 : Int) else -1)) ↔ i.val < m := by
      intro i
      split <;> simp_all
    have hc : (Finset.univ.filter fun i : Fin (m + n) => i.val < m).card = m := by
      rw [Finset.card_filter, Fin.sum_univ_add]
      simp
    refine Eq.trans ?_ hc
    show (Finset.univ.filter fun i : Fin (m + n) =>
      0 < (if i.val < m then (1 : Int) else -1)).card = _
    rw [Finset.filter_congr fun i _ => hf i]
  refine ⟨h, ?_⟩
  have h' : (diagonalSignature m n).bPlus + (diagonalSignature m n).bMinus = m + n :=
    (diagonalSignature m n).bPlus_add_bMinus.toEq
  omega

/-- The signature of a diagonal form is `m - n`. -/
noncomputable def diagonalSignature_eq (m n : Nat) :
    Path (diagonalSignature m n).signature ((m : Int) - n) :=
  Path.stepChain (by
    rw [Signature.signature, (diagonalSignature_numbers m n).1, (diagonalSignature_numbers m n).2])

/-- A diagonal form of positive rank is odd. -/
theorem diagonalForm_not_even {m n : Nat} (h : (diagonalForm m n).rank ≠ 0) :
    ¬ EvenForm (diagonalForm m n) := by
  intro he
  have h₀ := (evenForm_iff _).1 he ⟨0, Nat.pos_of_ne_zero h⟩
  have h₁ : (diagonalForm m n).coeff ⟨0, Nat.pos_of_ne_zero h⟩ ⟨0, Nat.pos_of_ne_zero h⟩ =
      if 0 < m then 1 else -1 := by simp [diagonalForm]
  rw [h₁] at h₀
  split at h₀ <;> exact absurd h₀ (by decide)

/-- An even form of positive rank is not isometric to a diagonal form. -/
theorem not_diagonal_of_even {Q : SymBilinearForm} (hQ : Q.rank ≠ 0) (he : EvenForm Q)
    (m n : Nat) : ¬ Isometric Q (diagonalForm m n) := fun h =>
  diagonalForm_not_even (h.rank_ne_zero hQ) (h.even he)

/-! ## The hyperbolic form -/

/-- The form of the product of two spheres. -/
def hyperbolicForm : SymBilinearForm where
  rank := 2
  coeff := ![![0, 1], ![1, 0]]
  symm := by decide

/-- It is unimodular, as its own inverse. -/
theorem hyperbolicForm_unimodular : hyperbolicForm.det = 1 ∨ hyperbolicForm.det = -1 :=
  unimodular_of_inverse hyperbolicForm hyperbolicForm.matrix (by decide)

theorem hyperbolicForm_even : EvenForm hyperbolicForm := by
  rw [evenForm_iff]
  decide

/-- It has the values `2` and `-2`. -/
theorem hyperbolicForm_indefinite : IndefiniteForm hyperbolicForm :=
  ⟨⟨(![1, 1] : Fin 2 → Int), by decide⟩, ⟨(![1, -1] : Fin 2 → Int), by decide⟩⟩

/-- It is not isometric to a diagonal form, so in particular not to `diagonalForm 1 1`, which has
the same rank and signature. -/
theorem hyperbolicForm_not_diagonal (m n : Nat) : ¬ Isometric hyperbolicForm (diagonalForm m n) :=
  not_diagonal_of_even (by decide) hyperbolicForm_even m n

/-! ## The form E₈ -/

/-- The edges of the E₈ diagram: a chain from `0` to `6`, and `7` joined to `4`. -/
def e8Edge (i j : Fin 8) : Bool :=
  (i.val + 1 == j.val && j.val != 7) || (i.val == 4 && j.val == 7)

/-- The E₈ form. -/
def e8Form : SymBilinearForm where
  rank := 8
  coeff := fun i j => if i = j then 2 else if e8Edge i j || e8Edge j i then -1 else 0
  symm := by decide

/-- The inverse of its matrix. -/
def e8Inverse : Matrix (Fin 8) (Fin 8) Int :=
  ![![2, 3, 4, 5, 6, 4, 2, 3],
    ![3, 6, 8, 10, 12, 8, 4, 6],
    ![4, 8, 12, 15, 18, 12, 6, 9],
    ![5, 10, 15, 20, 24, 16, 8, 12],
    ![6, 12, 18, 24, 30, 20, 10, 15],
    ![4, 8, 12, 16, 20, 14, 7, 10],
    ![2, 4, 6, 8, 10, 7, 4, 5],
    ![3, 6, 9, 12, 15, 10, 5, 8]]

/-- The E₈ form is unimodular. -/
def e8Unimodular : UnimodularForm where
  toSymBilinearForm := e8Form
  unimod := unimodular_of_inverse e8Form e8Inverse (by decide +kernel)

theorem e8Form_even : EvenForm e8Form := by
  rw [evenForm_iff]
  decide

/-- An orthogonal basis for the E₈ form. -/
def e8Signature : Signature e8Form where
  basis := ![![1, 1, 1, 1, 6, 0, 0, 0],
    ![0, 2, 2, 2, 12, 0, 0, 0],
    ![0, 0, 3, 3, 18, 0, 0, 0],
    ![0, 0, 0, 4, 24, 0, 0, 0],
    ![0, 0, 0, 0, 30, 0, 0, 0],
    ![0, 0, 0, 0, 20, 2, 0, 0],
    ![0, 0, 0, 0, 10, 1, 1, 0],
    ![0, 0, 0, 0, 15, 0, 0, 1]]
  cobasis := ![![60, -30, 0, 0, 0, 0, 0, 0],
    ![0, 30, -20, 0, 0, 0, 0, 0],
    ![0, 0, 20, -15, 0, 0, 0, 0],
    ![0, 0, 0, 15, -12, 0, 0, 0],
    ![0, 0, 0, 0, 2, 0, 0, 0],
    ![0, 0, 0, 0, -20, 30, 0, 0],
    ![0, 0, 0, 0, 0, -30, 60, 0],
    ![0, 0, 0, 0, -30, 0, 0, 60]]
  scale := 60
  scale_ne := by decide
  left := by decide +kernel
  right := by decide +kernel
  diag := ![2, 6, 12, 20, 30, 6, 2, 2]
  diag_ne := by
    show ∀ i : Fin 8, (![2, 6, 12, 20, 30, 6, 2, 2] : Fin 8 → Int) i ≠ 0
    decide
  orthogonal := by decide +kernel

/-- The E₈ form is positive definite. -/
theorem e8Form_positiveDefinite : PositiveDefinite e8Form :=
  e8Signature.positiveDefinite_iff.2 (by decide)

/-- Its signature is 8, computed in this basis. -/
noncomputable def e8Signature_eq : Path e8Signature.signature 8 :=
  Path.stepChain (by decide)

/-- The E₈ form is not isometric to a diagonal form. -/
theorem e8Form_not_diagonal (m n : Nat) : ¬ Isometric e8Form (diagonalForm m n) :=
  not_diagonal_of_even (by decide) e8Form_even m n

/-- Rank, signature and unimodularity don't determine a form: `e8Form` and `diagonalForm 8 0`
agree in all three. -/
theorem rank_and_signature_not_enough :
    e8Form.rank = (diagonalForm 8 0).rank ∧
      e8Signature.signature = (diagonalSignature 8 0).signature ∧
      ¬ Isometric e8Form (diagonalForm 8 0) :=
  ⟨rfl, e8Signature_eq.toEq.trans (diagonalSignature_eq 8 0).toEq.symm, e8Form_not_diagonal 8 0⟩

/-! ## Donaldson's theorem -/

/-- The statement of Donaldson's theorem for the forms that satisfy `Smooth`: a definite one is
diagonal in some basis. In the theorem, `Smooth Q` says that `Q` is the form of a closed simply
connected smooth 4-manifold. -/
def DonaldsonTheorem (Smooth : SymBilinearForm → Prop) : Prop :=
  ∀ Q, Smooth Q → DefiniteForm Q → ∃ m n, Isometric Q (diagonalForm m n)

/-- Donaldson's theorem excludes E₈. -/
theorem e8_not_smooth {Smooth : SymBilinearForm → Prop} (h : DonaldsonTheorem Smooth) :
    ¬ Smooth e8Form := by
  intro hs
  obtain ⟨m, n, hi⟩ := h e8Form hs (Or.inl e8Form_positiveDefinite)
  exact e8Form_not_diagonal m n hi

/-- The statement fails without a condition on the forms. -/
theorem donaldson_needs_smooth : ¬ DonaldsonTheorem fun _ => True := fun h =>
  e8_not_smooth h trivial

/-! ## Freedman's classification -/

/-- The statement of Freedman's classification for a family of manifolds with a form, a
Kirby-Siebenmann invariant and a relation of homeomorphism. -/
def FreedmanClassification {M : Type u} (form : M → UnimodularForm) (ks : M → Fin 2)
    (Homeo : M → M → Prop) : Prop :=
  ∀ a b, Homeo a b ↔
    Isometric (form a).toSymBilinearForm (form b).toSymBilinearForm ∧ ks a = ks b

/-- Under the classification, a manifold with form E₈ is not homeomorphic to one with a diagonal
form. -/
theorem freedman_e8 {M : Type u} {form : M → UnimodularForm} {ks : M → Fin 2}
    {Homeo : M → M → Prop} (h : FreedmanClassification form ks Homeo) {a b : M}
    (ha : form a = e8Unimodular) {m n : Nat}
    (hb : (form b).toSymBilinearForm = diagonalForm m n) : ¬ Homeo a b := by
  intro hab
  have hi := ((h a b).1 hab).1
  rw [ha, hb] at hi
  exact e8Form_not_diagonal m n hi

end IntersectionForm
end Topology
end Path
end ComputationalPaths
