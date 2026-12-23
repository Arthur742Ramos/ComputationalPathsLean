/-
# Localization at a Prime

Data-level formalization of p-localization, p-completion, the arithmetic square,
and the fracture theorem in the computational paths setting.

The identity is a p-localization, a p-completion or a rationalization only if the recorded groups
already are p-local, p-complete or rational.  All three hold for groups with one element
(`TrivialGroups`), and for no others: a uniquely divisible group that is p-complete is zero
(`trivial_of_rational_of_complete`).  So the trivial arithmetic square and the trivial fracture
theorem below are about types whose recorded groups are zero.  Sullivan's fracture theorem is not
proved.  `LocalizationHomotopy` has a notion of pullback square with content.

## Key Results

- `primeSetAt`
- `PLocalization`, `trivialPLocalization`
- `PCompletionAt`, `trivialPCompletion`
- `ArithmeticSquare`, `FractureTheorem`

## References

- Bousfield-Kan, "Homotopy Limits, Completions and Localizations"
- Sullivan, "Localization, Completion, and the Arithmetic Square"
- Neisendorfer, "Localization and Completion in Homotopy Theory"
-/

import ComputationalPaths.Basic
import ComputationalPaths.Path.Homotopy.LocalizationHomotopy
import ComputationalPaths.Path.Homotopy.ChromaticHomotopy

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace LocalizationAtPrime

open LocalizationHomotopy
open ChromaticHomotopy

universe u

/-! ## Prime sets and p-localization -/

/-- The singleton prime set determined by a prime. -/
noncomputable def primeSetAt (p : Prime) : PrimeSet :=
  PrimeSet.singleton p.val

/-- All recorded groups have one element. -/
def TrivialGroups (X : HomotopyType.{u}) : Prop :=
  ∀ n, ∀ x : (X.homotopyGroup n).carrier, x = (X.homotopyGroup n).zero

theorem TrivialGroups.bijective {X : HomotopyType.{u}} (h : TrivialGroups X) (n m : Nat) :
    Function.Bijective ((X.homotopyGroup n).mulBy m) :=
  ⟨fun a b _ => (h n a).trans (h n b).symm,
    fun b => ⟨(X.homotopyGroup n).zero, (h n _).trans (h n b).symm⟩⟩

/-- A rational group that is `p`-complete is zero: every element is divisible by all powers of
`p`. -/
theorem trivial_of_rational_of_complete (p : Prime) {G : AbelianGroup.{u}} (h : IsRational G)
    (hc : IsPComplete p.val G) (x : G.carrier) : x = G.zero :=
  hc.separated x fun n =>
    (h.bijective _ (Nat.pow_pos (Nat.lt_trans Nat.zero_lt_one p.gt_one))).2 x

/-- p-localization of a homotopy type. -/
abbrev PLocalization (X : HomotopyType.{u}) (p : Prime) :=
  SpaceLocalization X (primeSetAt p)

/-- The identity is a p-localization if the groups are p-local. -/
noncomputable def trivialPLocalization (X : HomotopyType.{u}) (p : Prime)
    (h : ∀ n, IsSLocal (primeSetAt p) (X.homotopyGroup n)) : PLocalization X p :=
  SpaceLocalization.self X (primeSetAt p) h

/-! ## p-completion -/

/-- p-completion of a homotopy type. -/
abbrev PCompletionAt (X : HomotopyType.{u}) (p : Prime) :=
  PCompletion X p.val

/-- The identity is a p-completion if the groups are p-complete. -/
noncomputable def trivialPCompletion (X : HomotopyType.{u}) (p : Prime)
    (h : ∀ n, IsPComplete p.val (X.homotopyGroup n)) : PCompletionAt X p where
  completed := X
  complMap := fun x => x
  groupCompletion := fun n => PCompletedGroup.self _ p.val (h n)
  groups_agree := fun n => GroupIso.refl (X.homotopyGroup n)

/-! ## Rationalization helper -/

/-- The identity is a rationalization if the groups are rational. -/
noncomputable def trivialRationalization (X : HomotopyType.{u})
    (h : ∀ n, IsRational (X.homotopyGroup n)) : Rationalization X where
  rationalized := X
  ratMap := fun x => x
  groupRationalization := fun n => RationalizedGroup.self _ (h n)
  groups_agree := fun n => GroupIso.refl (X.homotopyGroup n)

/-! ## Arithmetic square -/

/-- The corners of an arithmetic square at a prime p, with one map from X.  The other maps of the
square and its commutativity are not recorded. -/
structure ArithmeticSquare (X : HomotopyType.{u}) (p : Prime) where
  /-- p-localization. -/
  pLocalization : PLocalization X p
  /-- p-completion. -/
  pCompletion : PCompletionAt X p
  /-- Rationalization. -/
  rationalization : Rationalization X
  /-- The comparison object in the square. -/
  comparison : HomotopyType.{u}
  /-- The comparison map from X. -/
  compareMap : X.carrier -> comparison.carrier
  /-- Pullback-side self-comparison path witness for the arithmetic-square map. -/
  comparisonSelfPath : ∀ x, Path (compareMap x) (compareMap x)
  /-- Rewrite coherence for the self-comparison path witness. -/
  comparisonSelfRwEq :
    ∀ x, RwEq (Path.trans (comparisonSelfPath x) (Path.refl (compareMap x)))
      (comparisonSelfPath x)

/-- The square with X at all corners, for a type whose groups are zero. -/
noncomputable def trivialArithmeticSquare (X : HomotopyType.{u}) (p : Prime)
    (hX : TrivialGroups X) : ArithmeticSquare X p where
  pLocalization := trivialPLocalization X p fun n q _ _ => hX.bijective n q
  pCompletion := trivialPCompletion X p fun n => isPComplete_of_trivial _ _ (hX n)
  rationalization := trivialRationalization X fun n => ⟨fun m _ => hX.bijective n m⟩
  comparison := X
  compareMap := fun x => x
  comparisonSelfPath := fun x => Path.ofEq (rfl : x = x)
  comparisonSelfRwEq := fun x => rweq_cmpA_refl_right (Path.ofEq (rfl : x = x))

namespace ArithmeticSquare

variable {X : HomotopyType.{u}} {p : Prime}

/-- Compatibility accessor recovering the legacy propositional pullback witness. -/
theorem pullback (sq : ArithmeticSquare X p) (x : X.carrier) :
    sq.compareMap x = sq.compareMap x :=
  (sq.comparisonSelfPath x).toEq

/-- Path witness for arithmetic-square pullback self-comparison. -/
noncomputable def pullback_path (sq : ArithmeticSquare X p) (x : X.carrier) :
    Path (sq.compareMap x) (sq.compareMap x) :=
  sq.comparisonSelfPath x

/-- Rewrite coherence accessor for the pullback path witness. -/
noncomputable def pullback_rweq (sq : ArithmeticSquare X p) (x : X.carrier) :
    RwEq (Path.trans (pullback_path sq x) (Path.refl (sq.compareMap x)))
      (pullback_path sq x) :=
  sq.comparisonSelfRwEq x

end ArithmeticSquare

/-- A map X → X that is pointwise the identity.  Despite the name this puts no condition on the
square; `FractalSquarePullback` in `LocalizationHomotopy` is the pullback property. -/
structure ArithmeticSquarePullback (X : HomotopyType.{u}) (p : Prime)
    (sq : ArithmeticSquare X p) where
  /-- Reconstruction map from the pullback. -/
  reconstruct : X.carrier -> X.carrier
  /-- Reconstruction path witness. -/
  reconstructPath : ∀ x, Path (reconstruct x) x
  /-- Rewrite coherence for reconstruction composed with reflexivity. -/
  reconstructRwEq :
    ∀ x, RwEq (Path.trans (reconstructPath x) (Path.refl x)) (reconstructPath x)

/-- Trivial pullback witness. -/
noncomputable def trivialArithmeticPullback (X : HomotopyType.{u}) (p : Prime)
    (hX : TrivialGroups X) :
    ArithmeticSquarePullback X p (trivialArithmeticSquare X p hX) where
  reconstruct := fun x => x
  reconstructPath := fun x => Path.ofEq (rfl : x = x)
  reconstructRwEq := fun x => rweq_cmpA_refl_right (Path.ofEq (rfl : x = x))

namespace ArithmeticSquarePullback

variable {X : HomotopyType.{u}} {p : Prime}
variable {sq : ArithmeticSquare X p}

/-- Compatibility accessor recovering the legacy propositional reconstruction identity. -/
theorem reconstruct_id (pb : ArithmeticSquarePullback X p sq) (x : X.carrier) :
    pb.reconstruct x = x :=
  (pb.reconstructPath x).toEq

/-- Path accessor for reconstruction identity. -/
noncomputable def reconstruct_id_path (pb : ArithmeticSquarePullback X p sq) (x : X.carrier) :
    Path (pb.reconstruct x) x :=
  pb.reconstructPath x

/-- Rewrite coherence accessor for reconstruction identity. -/
noncomputable def reconstruct_id_rweq (pb : ArithmeticSquarePullback X p sq) (x : X.carrier) :
    RwEq (Path.trans (reconstruct_id_path pb x) (Path.refl x)) (reconstruct_id_path pb x) :=
  pb.reconstructRwEq x

end ArithmeticSquarePullback

/-! ## Fracture theorem -/

/-- An arithmetic square with the record above.  This is not Sullivan's fracture theorem. -/
structure FractureTheorem (X : HomotopyType.{u}) (p : Prime) where
  /-- The arithmetic square. -/
  square : ArithmeticSquare X p
  /-- The pullback witness. -/
  pullback : ArithmeticSquarePullback X p square

/-- The data for a type whose groups are zero. -/
noncomputable def fractureTheorem (X : HomotopyType.{u}) (p : Prime)
    (hX : TrivialGroups X) : FractureTheorem X p where
  square := trivialArithmeticSquare X p hX
  pullback := trivialArithmeticPullback X p hX

/-- Path witness that the trivial arithmetic square's comparison is the identity. -/
noncomputable def trivialArithmeticSquare_compareMap_path (X : HomotopyType.{u}) (p : Prime)
    (hX : TrivialGroups X) (x : X.carrier) :
    Path ((trivialArithmeticSquare X p hX).compareMap x) x :=
  Path.ofEq (rfl : x = x)

/-- Path witness for the pullback reconstruction being the identity. -/
noncomputable def trivialArithmeticPullback_path (X : HomotopyType.{u}) (p : Prime)
    (hX : TrivialGroups X) (x : X.carrier) :
    Path ((trivialArithmeticPullback X p hX).reconstruct x) x :=
  (trivialArithmeticPullback X p hX).reconstructPath x

/-- The fracture theorem gives a pullback witness. -/
theorem fractureTheorem_reconstruct_id (X : HomotopyType.{u}) (p : Prime)
    (hX : TrivialGroups X) (x : X.carrier) :
    (fractureTheorem X p hX).pullback.reconstruct x = x :=
  ((fractureTheorem X p hX).pullback.reconstructPath x).toEq

/-- Path witness for fracture theorem reconstruction. -/
noncomputable def fractureTheorem_path (X : HomotopyType.{u}) (p : Prime)
    (hX : TrivialGroups X) (x : X.carrier) :
    Path ((fractureTheorem X p hX).pullback.reconstruct x) x :=
  (fractureTheorem X p hX).pullback.reconstructPath x

/-! ## Summary -/

/-!
We introduced p-localization and p-completion data, defined the arithmetic square,
and gave the trivial example, for types whose recorded groups are zero.
-/


/-! ## Computational-path coherence layer -/

theorem trivialArithmeticSquare_compareMap_path_nonempty
    (X : HomotopyType.{u}) (p : Prime)
    (hX : TrivialGroups X) (x : X.carrier) :
    (trivialArithmeticSquare_compareMap_path X p hX x).steps ≠ [] := by
  simp [trivialArithmeticSquare_compareMap_path]

theorem trivialArithmeticPullback_path_nonempty
    (X : HomotopyType.{u}) (p : Prime)
    (hX : TrivialGroups X) (x : X.carrier) :
    (trivialArithmeticPullback_path X p hX x).steps ≠ [] := by
  simp [trivialArithmeticPullback_path, trivialArithmeticPullback]

/-- Rewrite coherence for the fracture-theorem reconstruction path. -/
noncomputable def fractureTheorem_reconstruct_rweq
    (X : HomotopyType.{u}) (p : Prime)
    (hX : TrivialGroups X) (x : X.carrier) :
    RwEq (Path.trans (fractureTheorem_path X p hX x) (Path.refl x))
      (fractureTheorem_path X p hX x) :=
  rweq_cmpA_refl_right (fractureTheorem_path X p hX x)

end LocalizationAtPrime
end Homotopy
end Path
end ComputationalPaths
