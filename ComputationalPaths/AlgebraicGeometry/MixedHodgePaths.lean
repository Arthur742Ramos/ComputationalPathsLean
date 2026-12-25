/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Order.Ring.Int

/-!
# Mixed Hodge structures

The weight filtration `W` increases and the Hodge filtration `F` decreases.  Here both are
given by additive projections to their steps, with a conjugation that is also additive.
Projections to the steps of a filtration compose to the projection to the smaller of the two:
`W i ∘ W j = W (min i j)` and `F p ∘ F q = F (max p q)`.

The projections `W i` commute with conjugation and with `F p`, and `W n = W (n - 1) + Gr n`,
so each step of the weight filtration splits off its top graded piece over the real numbers.
What is recorded models a mixed Hodge structure that splits over the reals.  Not every mixed
Hodge structure does.  It is weaker than one: the filtrations need not be exhaustive (in the
example the constant function `1` lies in no `W n`), and the Hodge decomposition is asked only
in weights `n ≥ -1`, since `F` is indexed by the natural numbers.

The example are functions on pairs `(p, q)`, which stand for the components of the types
`(p, q)`.  Conjugation exchanges `p` and `q`.

## Key Results

- `additive_law_constant`: projections that satisfy `W i ∘ W j = W (i + j)` are all equal
- `types`: the example, and `weight_ne`: its weight filtration isn't constant
- `hodge_decomposition` and `opposed_eq_zero`: in weight `n` with `p + q = n + 1` the space is the
  direct sum of `F p` and the conjugate of `F q`
- `hodge_not_real`: conjugation doesn't preserve the Hodge filtration

## References

- Deligne, "Théorie de Hodge II"
-/

namespace ComputationalPaths
namespace Hodge

open Path

universe u v

/-- Data of a mixed Hodge structure split over the real numbers: the projections to the
steps of its filtrations and to its graded pieces, and a conjugation.  The filtrations need not
be exhaustive.  `hodgeSumPath` and `opposed` take `p q : Nat` with `p + q = n + 1`, so they say
nothing about weights below `-1`. -/
structure MixedHodgeFiltrationData (H : Type u) [AddCommGroup H] where
  /-- The projection to the step `W i`. -/
  weightFiltration : Int → H →+ H
  /-- The projection to the step `F p`. -/
  hodgeFiltration : Nat → H →+ H
  /-- The projection to the graded piece of weight `n`. -/
  gradedPiece : Int → H →+ H
  /-- Conjugation. -/
  conj : H →+ H
  /-- The weight projections compose to the smaller one. -/
  weightComposePath :
    ∀ i j : Int, ∀ x : H,
      Path (weightFiltration i (weightFiltration j x)) (weightFiltration (min i j) x)
  /-- The Hodge projections compose to the smaller one. -/
  hodgeComposePath :
    ∀ p q : Nat, ∀ x : H,
      Path (hodgeFiltration p (hodgeFiltration q x)) (hodgeFiltration (max p q) x)
  /-- The graded piece of weight `n` only sees `W m` for `n ≤ m`. -/
  gradedWeightPath :
    ∀ n m : Int, n ≤ m → ∀ x : H,
      Path (gradedPiece n (weightFiltration m x)) (gradedPiece n x)
  /-- Conjugation is an involution. -/
  conjConjPath : ∀ x : H, Path (conj (conj x)) x
  /-- The weight filtration is defined over the real numbers. -/
  conjWeightPath : ∀ (i : Int) (x : H),
    Path (conj (weightFiltration i x)) (weightFiltration i (conj x))
  /-- `W n` is the sum of `W (n - 1)` and the graded piece of weight `n`. -/
  weightStepPath : ∀ (n : Int) (x : H),
    Path (weightFiltration n x) (weightFiltration (n - 1) x + gradedPiece n x)
  /-- The Hodge and weight projections commute. -/
  hodgeWeightPath : ∀ (p : Nat) (i : Int) (x : H),
    Path (hodgeFiltration p (weightFiltration i x)) (weightFiltration i (hodgeFiltration p x))
  /-- In weight `n` with `p + q = n + 1`, each element is the sum of its part in `F p` and its
  part in the conjugate of `F q`. -/
  hodgeSumPath : ∀ (n : Int) (p q : Nat), (p : Int) + q = n + 1 → ∀ x : H,
    Path (hodgeFiltration p (gradedPiece n x) + conj (hodgeFiltration q (conj (gradedPiece n x))))
      (gradedPiece n x)
  /-- In that weight only 0 is in both. -/
  opposed : ∀ (n : Int) (p q : Nat), (p : Int) + q = n + 1 → ∀ x : H,
    gradedPiece n x = x → hodgeFiltration p x = x → conj (hodgeFiltration q (conj x)) = x →
      x = 0

namespace MixedHodgeFiltrationData

variable {H : Type u} [AddCommGroup H] (M : MixedHodgeFiltrationData H)

/-- Weight filtration transport induced by a path in the base. -/
noncomputable def transportWeight
    {X : Type v} (fiber : X → H) {x y : X} (p : Path x y) (i : Int) :
    Path (M.weightFiltration i (fiber x)) (M.weightFiltration i (fiber y)) :=
  Path.congrArg (M.weightFiltration i) (Path.congrArg fiber p)

end MixedHodgeFiltrationData

/-- If the projections satisfied `W i ∘ W j = W (i + j)`, the filtration would be constant. -/
theorem additive_law_constant {H : Type u} (W : Int → H → H) (idem : ∀ i x, W i (W i x) = W i x)
    (add : ∀ i j x, W i (W j x) = W (i + j) x) (i : Int) (x : H) : W i x = W 0 x := by
  have h : W 0 x = W i (W (-i) x) := by rw [add, add_neg_cancel]
  calc W i x = W i (W 0 x) := by rw [add, add_zero]
    _ = W i (W i (W (-i) x)) := by rw [h]
    _ = W 0 x := by rw [idem, h]

/-! ## The components of a type -/

/-- The components of an element: one integer for each type `(p, q)`. -/
abbrev Components : Type := Int × Int → Int

namespace Components

/-- The projection to the types that satisfy a condition. -/
def restrict (P : Int × Int → Prop) [DecidablePred P] (f : Components) : Components :=
  fun x => if P x then f x else 0

/-- Two projections compose to the projection for both conditions. -/
theorem restrict_restrict (P Q R : Int × Int → Prop) [DecidablePred P] [DecidablePred Q]
    [DecidablePred R] (h : ∀ x, R x ↔ P x ∧ Q x) (f : Components) :
    restrict P (restrict Q f) = restrict R f := by
  funext x
  show (if P x then if Q x then f x else 0 else 0) = if R x then f x else 0
  by_cases h1 : P x <;> by_cases h2 : Q x <;> simp [h, h1, h2]

/-- The step `W i`: the types with `p + q ≤ i`. -/
def weight (i : Int) : Components → Components := restrict fun x => x.1 + x.2 ≤ i

/-- The step `F p`: the types with first number at least `p`. -/
def hodge (p : Nat) : Components → Components := restrict fun x => (p : Int) ≤ x.1

/-- The graded piece of weight `n`. -/
def graded (n : Int) : Components → Components := restrict fun x => x.1 + x.2 = n

/-- Conjugation exchanges the two numbers of a type. -/
def conj (f : Components) : Components := fun x => f x.swap

/-- A projection is additive. -/
def restrictHom (P : Int × Int → Prop) [DecidablePred P] : Components →+ Components :=
  AddMonoidHom.mk' (restrict P) (fun f g => by
    funext x
    show (if P x then f x + g x else 0) = (if P x then f x else 0) + (if P x then g x else 0)
    split
    · rfl
    · rw [add_zero])

/-- Conjugation is additive. -/
def conjHom : Components →+ Components :=
  AddMonoidHom.mk' conj (fun _ _ => rfl)

/-- The element whose only component has the type `x`. -/
def single (x : Int × Int) : Components := fun y => if y = x then 1 else 0

/-- The weight filtration isn't constant: the component of type `(1, 0)` is in `W 1` and not
in `W 0`. -/
theorem weight_ne : weight 1 (single (1, 0)) = single (1, 0) ∧ weight 0 (single (1, 0)) = 0 := by
  constructor <;> funext x
  · show (if x.1 + x.2 ≤ 1 then single (1, 0) x else 0) = single (1, 0) x
    by_cases h : x = (1, 0)
    · subst h
      rfl
    · simp [single, h]
  · show (if x.1 + x.2 ≤ 0 then single (1, 0) x else 0) = 0
    by_cases h : x = (1, 0)
    · subst h
      rfl
    · simp [single, h]

/-- Conjugation preserves the weight filtration, which is defined over the real numbers. -/
noncomputable def weightConjPath (i : Int) (f : Components) :
    Path (conj (weight i f)) (weight i (conj f)) :=
  Path.stepChain (by
    funext x
    show (if x.2 + x.1 ≤ i then f x.swap else 0) = if x.1 + x.2 ≤ i then f x.swap else 0
    rw [add_comm])

/-- Conjugation doesn't preserve the Hodge filtration. -/
theorem hodge_not_real : conj (hodge 1 (single (1, 0))) ≠ hodge 1 (conj (single (1, 0))) := by
  intro h
  exact absurd (congrFun h (0, 1)) (by decide)

/-- An element of weight `n` is the sum of its part in `F p` and its part in the conjugate of
`F q` if `p + q = n + 1`. -/
theorem hodge_decomposition {n : Int} {p q : Nat} (h : (p : Int) + q = n + 1) (f : Components) :
    hodge p (graded n f) + conj (hodge q (conj (graded n f))) = graded n f := by
  funext x
  show (if (p : Int) ≤ x.1 then if x.1 + x.2 = n then f x else 0 else 0) +
    (if (q : Int) ≤ x.2 then if x.1 + x.2 = n then f x else 0 else 0) =
      if x.1 + x.2 = n then f x else 0
  by_cases h1 : x.1 + x.2 = n
  · by_cases h2 : (p : Int) ≤ x.1
    · rw [if_pos h2, if_neg (show ¬ (q : Int) ≤ x.2 by omega), add_zero]
    · rw [if_neg h2, if_pos (show (q : Int) ≤ x.2 by omega), zero_add]
  · simp [h1]

/-- An element of weight `n` that is in `F p` and in the conjugate of `F q` is zero if
`p + q = n + 1`. -/
theorem opposed_eq_zero {n : Int} {p q : Nat} (h : (p : Int) + q = n + 1) {f : Components}
    (hn : graded n f = f) (hp : hodge p f = f) (hq : conj (hodge q (conj f)) = f) : f = 0 := by
  funext x
  show f x = 0
  by_contra h0
  have h1 : x.1 + x.2 = n := by
    by_contra h1
    exact h0 ((congrFun hn x).symm.trans (if_neg h1))
  have h2 : (p : Int) ≤ x.1 := by
    by_contra h2
    exact h0 ((congrFun hp x).symm.trans (if_neg h2))
  have h3 : (q : Int) ≤ x.2 := by
    by_contra h3
    exact h0 ((congrFun hq x).symm.trans (if_neg h3))
  omega

/-- The two filtrations of the components, with their conjugation. -/
noncomputable def types : MixedHodgeFiltrationData Components where
  weightFiltration i := restrictHom fun x => x.1 + x.2 ≤ i
  hodgeFiltration p := restrictHom fun x => (p : Int) ≤ x.1
  gradedPiece n := restrictHom fun x => x.1 + x.2 = n
  conj := conjHom
  weightComposePath := fun _ _ f =>
    Path.stepChain (restrict_restrict _ _ _ (fun _ => le_min_iff) f)
  hodgeComposePath := fun p q f => Path.stepChain (restrict_restrict _ _ _ (fun x => by
    show ((max p q : Nat) : Int) ≤ x.1 ↔ _
    omega) f)
  gradedWeightPath := fun _ _ h f => Path.stepChain (restrict_restrict _ _ _ (fun _ =>
    ⟨fun e => ⟨e, e.trans_le h⟩, And.left⟩) f)
  conjConjPath := fun f => Path.stepChain (funext fun x => _root_.congrArg f x.swap_swap)
  conjWeightPath := weightConjPath
  weightStepPath := fun n f => Path.stepChain (by
    funext x
    show (if x.1 + x.2 ≤ n then f x else 0) =
      (if x.1 + x.2 ≤ n - 1 then f x else 0) + (if x.1 + x.2 = n then f x else 0)
    by_cases h : x.1 + x.2 = n
    · rw [if_pos (show x.1 + x.2 ≤ n by omega), if_neg (show ¬ x.1 + x.2 ≤ n - 1 by omega),
        if_pos h, zero_add]
    · by_cases h' : x.1 + x.2 ≤ n - 1
      · rw [if_pos (show x.1 + x.2 ≤ n by omega), if_pos h', if_neg h, add_zero]
      · rw [if_neg (show ¬ x.1 + x.2 ≤ n by omega), if_neg h', if_neg h, add_zero])
  hodgeWeightPath := fun p i f => Path.stepChain (by
    funext x
    show (if (p : Int) ≤ x.1 then if x.1 + x.2 ≤ i then f x else 0 else 0) =
      if x.1 + x.2 ≤ i then if (p : Int) ≤ x.1 then f x else 0 else 0
    by_cases h1 : (p : Int) ≤ x.1 <;> by_cases h2 : x.1 + x.2 ≤ i <;> simp [h1, h2])
  hodgeSumPath := fun _ _ _ h f => Path.stepChain (hodge_decomposition h f)
  opposed := fun _ _ _ h _ hn hp hq => opposed_eq_zero h hn hp hq

end Components

end Hodge
end ComputationalPaths
