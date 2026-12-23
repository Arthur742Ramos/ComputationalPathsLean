/-
# Polynomials in one variable over ℤ and their zeros

Polynomials are lists of coefficients. Evaluation at an integer turns the sum, the product
and the composition of lists into those of functions, and the set of integer zeros of a
polynomial is its variety. The equations are given by computational paths.

## Main results

- `eval_addPoly`, `eval_mulPoly`, `eval_compose_path`: evaluation is compatible with sums,
  products and composition
- `variety_inter_subset`: common zeros of two polynomials are zeros of the sum
- `variety_mulPoly`: the zeros of a product are the zeros of the factors

ℤ isn't an algebraically closed field, and the Nullstellensatz is not stated here:
`nullstellensatz_zero` only says that the zero polynomial vanishes everywhere. Ideals and
coordinate rings don't occur.
-/

import ComputationalPaths.Path.Basic

namespace ComputationalPaths.Path.Algebra.AffinePaths

open ComputationalPaths.Path

universe u

/-! ## Polynomials as coefficient lists (ℤ[x]) -/

/-- A univariate polynomial over ℤ, represented by a coefficient list. -/
abbrev Poly := List Int

/-- Evaluate a polynomial at a point. -/
@[simp] noncomputable def evalPoly (p : Poly) (x : Int) : Int :=
  p.foldr (fun coeff acc => coeff + x * acc) 0

/-- The zero polynomial. -/
@[simp] noncomputable def zeroPoly : Poly := []

/-- A constant polynomial. -/
@[simp] noncomputable def constPoly (c : Int) : Poly := [c]

/-- The identity polynomial x. -/
@[simp] noncomputable def varPoly : Poly := [0, 1]

/-- Addition of polynomials (pointwise). -/
@[simp] noncomputable def addPoly : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p', b :: q' => (a + b) :: addPoly p' q'

/-- Negation of a polynomial. -/
@[simp] noncomputable def negPoly : Poly → Poly
  | [] => []
  | a :: p' => (-a) :: negPoly p'

/-- Scalar multiplication. -/
@[simp] noncomputable def scalePoly (c : Int) : Poly → Poly
  | [] => []
  | a :: p' => (c * a) :: scalePoly c p'

/-- Multiplication of polynomials. -/
noncomputable def mulPoly : Poly → Poly → Poly
  | [], _ => []
  | a :: p', q => addPoly (scalePoly a q) (0 :: mulPoly p' q)

/-- The composition `p ∘ q`: the polynomial `q` is put in for the variable of `p`. -/
noncomputable def compPoly : Poly → Poly → Poly
  | [], _ => []
  | a :: p', q => addPoly [a] (mulPoly q (compPoly p' q))

/-! ## Affine variety points (zero sets) -/

/-- An affine point is a value in ℤ. -/
abbrev AffPoint := Int

/-- Test if a point is a zero of a polynomial. -/
@[simp] noncomputable def isZero (p : Poly) (x : AffPoint) : Prop := evalPoly p x = 0

/-- The variety (zero set) predicate for a polynomial. -/
@[simp] noncomputable def variety (p : Poly) : AffPoint → Prop := fun x => isZero p x

/-! ## Core properties -/

-- 1. Zero polynomial evaluates to zero everywhere
theorem eval_zero (x : AffPoint) : evalPoly zeroPoly x = 0 := by
  simp

noncomputable def eval_zero_path (x : AffPoint) : Path (evalPoly zeroPoly x) 0 :=
  by
    simpa [eval_zero x] using
      (Path.trans (Path.refl (0 : Int)) (Path.refl (0 : Int)))

-- 2. Constant polynomial evaluation
theorem eval_const (c : Int) (x : AffPoint) : evalPoly (constPoly c) x = c := by
  simp

noncomputable def eval_const_path (c : Int) (x : AffPoint) : Path (evalPoly (constPoly c) x) c :=
  by
    simpa [eval_const c x] using
      (Path.trans (Path.refl c) (Path.refl c))

-- 3. Variable polynomial evaluation
theorem eval_var (x : AffPoint) : evalPoly varPoly x = x := by
  simp [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]

noncomputable def eval_var_path (x : AffPoint) : Path (evalPoly varPoly x) x :=
  by
    simpa [eval_var x] using
      (Path.trans (Path.refl x) (Path.refl x))

-- 4. Negation of evaluation
theorem eval_neg_single (a : Int) (x : AffPoint) :
    evalPoly (negPoly (constPoly a)) x = -(evalPoly (constPoly a) x) := by
  simp

-- 5. Scalar multiplication of constant
theorem eval_scale_const (c a : Int) (x : AffPoint) :
    evalPoly (scalePoly c (constPoly a)) x = c * a := by
  simp [Int.mul_zero, Int.add_zero]

noncomputable def eval_scale_const_path (c a : Int) (x : AffPoint) :
    Path (evalPoly (scalePoly c (constPoly a)) x) (c * a) :=
  by
    simpa [eval_scale_const c a x] using
      (Path.trans (Path.refl (c * a)) (Path.refl (c * a)))

-- 6. Addition of constants evaluates correctly
theorem eval_add_const (a b : Int) (x : AffPoint) :
    evalPoly (addPoly (constPoly a) (constPoly b)) x = a + b := by
  simp

noncomputable def eval_add_const_path (a b : Int) (x : AffPoint) :
    Path (evalPoly (addPoly (constPoly a) (constPoly b)) x) (a + b) :=
  by
    simpa [eval_add_const a b x] using
      (Path.trans (Path.refl (a + b)) (Path.refl (a + b)))

/-- The value of a sum is the sum of the values. -/
theorem eval_addPoly (p q : Poly) (x : AffPoint) :
    evalPoly (addPoly p q) x = evalPoly p x + evalPoly q x := by
  induction p generalizing q with
  | nil => simp
  | cons a p ih =>
    cases q with
    | nil => simp
    | cons b q =>
      have h := ih q
      simp only [evalPoly] at h
      simp only [evalPoly, addPoly, List.foldr_cons, h, Int.mul_add]
      omega

/-- The value of a multiple is the multiple of the value. -/
theorem eval_scalePoly (c : Int) (p : Poly) (x : AffPoint) :
    evalPoly (scalePoly c p) x = c * evalPoly p x := by
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [evalPoly] at ih
    simp only [evalPoly, scalePoly, List.foldr_cons, ih, Int.mul_add, Int.mul_left_comm]

/-- The value of a product is the product of the values. -/
theorem eval_mulPoly (p q : Poly) (x : AffPoint) :
    evalPoly (mulPoly p q) x = evalPoly p x * evalPoly q x := by
  induction p with
  | nil => simp [mulPoly]
  | cons a p ih =>
    rw [mulPoly, eval_addPoly, eval_scalePoly]
    simp only [evalPoly] at ih
    simp only [evalPoly, List.foldr_cons, ih, Int.add_mul, Int.zero_add, Int.mul_assoc]

/-- The value of `p ∘ q` at `x` is the value of `p` at the value of `q`. -/
theorem eval_compPoly (p q : Poly) (x : AffPoint) :
    evalPoly (compPoly p q) x = evalPoly p (evalPoly q x) := by
  induction p with
  | nil => simp [compPoly]
  | cons a p ih =>
    rw [compPoly, eval_addPoly, eval_mulPoly, ih]
    simp [evalPoly]

-- 7. Empty polynomial addition identity
theorem addPoly_nil_left (p : Poly) : addPoly [] p = p := by
  simp

-- 8. Empty polynomial addition identity (right)
theorem addPoly_nil_right (p : Poly) : addPoly p [] = p := by
  cases p <;> simp

-- 9. Negation of empty poly
theorem negPoly_nil : negPoly [] = [] := by simp

-- 10. Scale by zero gives list of zeros
theorem scalePoly_zero_nil : scalePoly 0 ([] : Poly) = [] := by simp

-- 11. Scale by one preserves polynomial
theorem scalePoly_one (p : Poly) : scalePoly 1 p = p := by
  induction p with
  | nil => simp
  | cons a p' ih => simp [ih]

noncomputable def scalePoly_one_path (p : Poly) : Path (scalePoly 1 p) p :=
  by
    simpa [scalePoly_one p] using
      (Path.trans (Path.refl p) (Path.refl p))

-- 12. Double negation of polynomial
theorem negPoly_negPoly (p : Poly) : negPoly (negPoly p) = p := by
  induction p with
  | nil => simp
  | cons a p' ih => simp [ih]

noncomputable def negPoly_negPoly_path (p : Poly) : Path (negPoly (negPoly p)) p :=
  by
    simpa [negPoly_negPoly p] using
      (Path.trans (Path.refl p) (Path.refl p))

-- 13. Congruence: equal polynomials give equal evaluations
noncomputable def eval_congrArg {p q : Poly} (h : Path p q) (x : AffPoint) :
    Path (evalPoly p x) (evalPoly q x) :=
  Path.congrArg (fun p => evalPoly p x) h

-- 14. Congruence: equal points give equal evaluations
noncomputable def eval_congrArg_point (p : Poly) {x y : AffPoint} (h : Path x y) :
    Path (evalPoly p x) (evalPoly p y) :=
  Path.congrArg (evalPoly p) h

-- 15. Variety membership is preserved by polynomial equality
noncomputable def variety_transport {p q : Poly} (h : Path p q) (x : AffPoint) :
    Path (variety p x) (variety q x) :=
  Path.congrArg (fun p => variety p x) h

-- 16. Symmetry of double negation path
theorem negPoly_negPoly_symm (p : Poly) :
    Path.symm (negPoly_negPoly_path p) = (negPoly_negPoly_path p).symm := by
  simp [negPoly_negPoly_path]

-- 17. Transitivity chain: scale 1 then negate twice
noncomputable def scale_neg_chain (p : Poly) :
    Path (scalePoly 1 p) (negPoly (negPoly p)) :=
  Path.trans
    (scalePoly_one_path p)
    (Path.symm (negPoly_negPoly_path p))

-- 18. Morphism: evaluation commutes with negation (constants)
theorem eval_neg_const (a : Int) (x : AffPoint) :
    evalPoly (negPoly (constPoly a)) x = -(evalPoly (constPoly a) x) := by
  simp

noncomputable def eval_neg_const_path (a : Int) (x : AffPoint) :
    Path (evalPoly (negPoly (constPoly a)) x) (-(evalPoly (constPoly a) x)) :=
  by
    simpa [eval_neg_const a x] using
      (Path.trans
        (Path.refl (-(evalPoly (constPoly a) x)))
        (Path.refl (-(evalPoly (constPoly a) x))))

/-- The zero polynomial vanishes everywhere. This isn't the Nullstellensatz, which is about the
polynomials that vanish on the variety of an ideal. -/
theorem nullstellensatz_zero (x : AffPoint) : isZero zeroPoly x := by
  simp

-- 20. Constant nonzero poly has empty variety
theorem const_nonzero_empty_variety (c : Int) (hc : c ≠ 0) (x : AffPoint) :
    ¬ isZero (constPoly c) x := by
  simp [hc]

/-- The polynomial maps `x ↦ p x` and `x ↦ q x` compose to the one of `compPoly p q`. -/
noncomputable def eval_compose_path (p q : Poly) (x : AffPoint) :
    Path (evalPoly (compPoly p q) x) (evalPoly p (evalPoly q x)) :=
  Path.stepChain (eval_compPoly p q x)

/-- The common zeros of `p` and `q` are zeros of `p + q`. -/
theorem variety_inter_subset (p q : Poly) (x : AffPoint)
    (hp : variety p x) (hq : variety q x) : variety (addPoly p q) x := by
  show evalPoly (addPoly p q) x = 0
  rw [eval_addPoly, show evalPoly p x = 0 from hp, show evalPoly q x = 0 from hq, Int.add_zero]

/-- The variety of a product is the union of the varieties of the factors. -/
theorem variety_mulPoly (p q : Poly) (x : AffPoint) :
    variety (mulPoly p q) x ↔ variety p x ∨ variety q x := by
  show evalPoly (mulPoly p q) x = 0 ↔ evalPoly p x = 0 ∨ evalPoly q x = 0
  rw [eval_mulPoly, Int.mul_eq_zero]

/-- The case of two constants of `variety_inter_subset`. The variety of a constant is empty or
everything, so this says only that `0 + 0 = 0`. -/
theorem zariski_const_inter (a b : Int) (x : AffPoint)
    (ha : isZero (constPoly a) x) (hb : isZero (constPoly b) x) :
    isZero (addPoly (constPoly a) (constPoly b)) x :=
  variety_inter_subset (constPoly a) (constPoly b) x ha hb

-- 23. Transport evaluation along point path
noncomputable def transport_eval (p : Poly) {x y : AffPoint} (h : Path x y) :
    Path (evalPoly p x) (evalPoly p y) :=
  Path.congrArg (evalPoly p) h

-- 24. CongrArg for addPoly
noncomputable def addPoly_congrArg_left {p q : Poly} (h : Path p q) (r : Poly) :
    Path (addPoly p r) (addPoly q r) :=
  Path.congrArg (fun p => addPoly p r) h

-- 25. CongrArg for scalePoly
noncomputable def scalePoly_congrArg {p q : Poly} (c : Int) (h : Path p q) :
    Path (scalePoly c p) (scalePoly c q) :=
  Path.congrArg (scalePoly c) h

-- 26. Chain: add constants then evaluate vs evaluate then add
noncomputable def add_eval_chain (a b : Int) (x : AffPoint) :
    Path (evalPoly (addPoly (constPoly a) (constPoly b)) x)
         (evalPoly (constPoly a) x + evalPoly (constPoly b) x) :=
  Path.trans
    (eval_add_const_path a b x)
    (by
      simp
      exact Path.trans (Path.refl (a + b)) (Path.symm (Path.refl (a + b))))

end ComputationalPaths.Path.Algebra.AffinePaths
