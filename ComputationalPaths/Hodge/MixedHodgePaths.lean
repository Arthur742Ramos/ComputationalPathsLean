import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Order.Ring.Int

/-!
# Mixed Hodge structures as computational paths

The weight filtration `W` increases and the Hodge filtration `F` decreases. A splitting of
the underlying space gives for each step the projection to it. Projections to the steps of
a filtration compose to the projection to the smaller of the two: `W i ∘ W j = W (min i j)`
and `F p ∘ F q = F (max p q)`.

The example are functions on pairs `(p, q)`, which stand for the components of the types
`(p, q)`. Conjugation exchanges `p` and `q`.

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

/-- Domain-specific rewrite steps for mixed-Hodge filtration computations. -/
inductive MixedHodgeStep {H : Type u} :
    {a b : H} → Path a b → Path a b → Type u where
  | weight_right_unit {a b : H} (p : Path a b) :
      MixedHodgeStep (Path.trans p (Path.refl b)) p
  | hodge_left_unit {a b : H} (p : Path a b) :
      MixedHodgeStep (Path.trans (Path.refl a) p) p
  | inverse_cancel {a b : H} (p : Path a b) :
      MixedHodgeStep (Path.trans p (Path.symm p)) (Path.refl a)

/-- Interpret a mixed-Hodge domain step as a primitive `Path.Step`. -/
noncomputable def MixedHodgeStep.toStep {H : Type u} {a b : H} {p q : Path a b}
    (s : MixedHodgeStep p q) : Path.Step p q :=
  match s with
  | .weight_right_unit p => Path.Step.trans_refl_right p
  | .hodge_left_unit p => Path.Step.trans_refl_left p
  | .inverse_cancel p => Path.Step.trans_symm p

/-- Lift a mixed-Hodge step to rewrite equivalence. -/
noncomputable def rweq_of_mixed_hodge_step {H : Type u} {a b : H}
    {p q : Path a b} (s : MixedHodgeStep p q) : RwEq p q :=
  rweq_of_step (MixedHodgeStep.toStep s)

/-- Mixed-Hodge filtration package with explicit path-level coherence witnesses. -/
structure MixedHodgeFiltrationData (H : Type u) where
  weightFiltration : Int → H → H
  hodgeFiltration : Nat → H → H
  gradedPiece : Int → H → H
  weightComposePath :
    ∀ i j : Int, ∀ x : H,
      Path (weightFiltration i (weightFiltration j x)) (weightFiltration (min i j) x)
  hodgeComposePath :
    ∀ p q : Nat, ∀ x : H,
      Path (hodgeFiltration p (hodgeFiltration q x)) (hodgeFiltration (max p q) x)
  gradedWeightPath :
    ∀ n m : Int, n ≤ m → ∀ x : H,
      Path (gradedPiece n (weightFiltration m x)) (gradedPiece n x)
  weightComposeStep :
    ∀ i j : Int, ∀ x : H,
      MixedHodgeStep
        (Path.trans (weightComposePath i j x)
          (Path.refl (weightFiltration (min i j) x)))
        (weightComposePath i j x)
  hodgeComposeStep :
    ∀ p q : Nat, ∀ x : H,
      MixedHodgeStep
        (Path.trans
          (Path.refl (hodgeFiltration p (hodgeFiltration q x)))
          (hodgeComposePath p q x))
        (hodgeComposePath p q x)
  gradedWeightStep :
    ∀ (n m : Int) (h : n ≤ m) (x : H),
      MixedHodgeStep
        (Path.trans (gradedWeightPath n m h x) (Path.refl (gradedPiece n x)))
        (gradedWeightPath n m h x)

namespace MixedHodgeFiltrationData

variable {H : Type u} (M : MixedHodgeFiltrationData H)

noncomputable def weight_compose_rweq (i j : Int) (x : H) :
    RwEq
      (Path.trans (M.weightComposePath i j x)
        (Path.refl (M.weightFiltration (min i j) x)))
      (M.weightComposePath i j x) :=
  rweq_of_mixed_hodge_step (M.weightComposeStep i j x)

noncomputable def hodge_compose_rweq (p q : Nat) (x : H) :
    RwEq
      (Path.trans
        (Path.refl (M.hodgeFiltration p (M.hodgeFiltration q x)))
        (M.hodgeComposePath p q x))
      (M.hodgeComposePath p q x) :=
  rweq_of_mixed_hodge_step (M.hodgeComposeStep p q x)

noncomputable def graded_weight_rweq (n m : Int) (h : n ≤ m) (x : H) :
    RwEq
      (Path.trans (M.gradedWeightPath n m h x) (Path.refl (M.gradedPiece n x)))
      (M.gradedWeightPath n m h x) :=
  rweq_of_mixed_hodge_step (M.gradedWeightStep n m h x)

/-- The composition law of the weight filtration followed by its inverse. -/
noncomputable def weightRoundTrip (i j : Int) (x : H) :
    Path
      (M.weightFiltration i (M.weightFiltration j x))
      (M.weightFiltration i (M.weightFiltration j x)) :=
  Path.trans (M.weightComposePath i j x) (Path.symm (M.weightComposePath i j x))

noncomputable def weight_roundtrip_rweq (i j : Int) (x : H) :
    RwEq (M.weightRoundTrip i j x)
      (Path.refl (M.weightFiltration i (M.weightFiltration j x))) := by
  unfold weightRoundTrip
  exact rweq_of_mixed_hodge_step
    (MixedHodgeStep.inverse_cancel (M.weightComposePath i j x))

/-- Hodge-filtration round-trip path and its cancellation witness. -/
noncomputable def hodgeRoundTrip (p q : Nat) (x : H) :
    Path
      (M.hodgeFiltration p (M.hodgeFiltration q x))
      (M.hodgeFiltration p (M.hodgeFiltration q x)) :=
  Path.trans (M.hodgeComposePath p q x) (Path.symm (M.hodgeComposePath p q x))

noncomputable def hodge_roundtrip_rweq (p q : Nat) (x : H) :
    RwEq (M.hodgeRoundTrip p q x)
      (Path.refl (M.hodgeFiltration p (M.hodgeFiltration q x))) := by
  unfold hodgeRoundTrip
  exact rweq_of_mixed_hodge_step
    (MixedHodgeStep.inverse_cancel (M.hodgeComposePath p q x))

/-- Weight filtration transport induced by a path in the base. -/
noncomputable def transportWeight
    {X : Type v} (fiber : X → H) {x y : X} (p : Path x y) (i : Int) :
    Path (M.weightFiltration i (fiber x)) (M.weightFiltration i (fiber y)) :=
  Path.congrArg (M.weightFiltration i) (Path.congrArg fiber p)

end MixedHodgeFiltrationData

/-- Build mixed-Hodge filtration data from path-level coherence witnesses. -/
noncomputable def mkMixedHodgeFiltrationData
    {H : Type u}
    (weightFiltration : Int → H → H)
    (hodgeFiltration : Nat → H → H)
    (gradedPiece : Int → H → H)
    (weightComposePath :
      ∀ i j : Int, ∀ x : H,
        Path (weightFiltration i (weightFiltration j x)) (weightFiltration (min i j) x))
    (hodgeComposePath :
      ∀ p q : Nat, ∀ x : H,
        Path (hodgeFiltration p (hodgeFiltration q x)) (hodgeFiltration (max p q) x))
    (gradedWeightPath :
      ∀ n m : Int, n ≤ m → ∀ x : H,
        Path (gradedPiece n (weightFiltration m x)) (gradedPiece n x)) :
    MixedHodgeFiltrationData H where
  weightFiltration := weightFiltration
  hodgeFiltration := hodgeFiltration
  gradedPiece := gradedPiece
  weightComposePath := weightComposePath
  hodgeComposePath := hodgeComposePath
  gradedWeightPath := gradedWeightPath
  weightComposeStep := fun i j x =>
    MixedHodgeStep.weight_right_unit (weightComposePath i j x)
  hodgeComposeStep := fun p q x =>
    MixedHodgeStep.hodge_left_unit (hodgeComposePath p q x)
  gradedWeightStep := fun n m h x =>
    MixedHodgeStep.weight_right_unit (gradedWeightPath n m h x)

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

/-- The two filtrations of the components. -/
noncomputable def types : MixedHodgeFiltrationData Components :=
  mkMixedHodgeFiltrationData weight hodge graded
    (fun i j f => Path.stepChain (restrict_restrict _ _ _ (fun _ => le_min_iff) f))
    (fun p q f => Path.stepChain (restrict_restrict _ _ _ (fun x => by
      show ((max p q : Nat) : Int) ≤ x.1 ↔ _
      omega) f))
    (fun n m h f => Path.stepChain (restrict_restrict _ _ _ (fun x =>
      ⟨fun e => ⟨e, e.trans_le h⟩, And.left⟩) f))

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

end Components

end Hodge
end ComputationalPaths
