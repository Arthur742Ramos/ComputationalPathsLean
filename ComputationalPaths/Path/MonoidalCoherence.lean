/-
# Monoidal Coherence for Path Algebra

This module packages path concatenation as a monoidal structure on composable
paths.  The associator and the unitors are rewrites, and Mac Lane's pentagon and triangle
compare two composite rewrites, so they are 3-cells: derivations between derivations, in the
tower of `OmegaGroupoid`.  That tower has the pentagon and the triangle as generators, and any
two parallel rewrites are joined by a 3-cell in it, so the laws here can't fail for paths.

## Key Results

- `pathMonoidal`: monoidal structure on paths via concatenation
- `mac_lane_pentagon`: the 3-cell between the two composites of associators
- `mac_lane_triangle`: the 3-cell between the two ways to remove an inner unit
- `mac_lane_coherence`: a 3-cell between any two rewrites with the same ends
- `reassociate_four`, `remove_inner_unit`, `reassociate_five`: single rewrites between
  bracketings
- `unit_left_coherence` / `unit_right_coherence` / `unit_inner_coherence`
- `pathMonoidal_strict`: the laws of `pathMonoidal` as equalities of raw paths
- `traceForgettingMonoidal_unit_iff`: the `RwEq` fields also accept a tensor that
  forgets traces, and that tensor fails the strict unit law

## References

- Mac Lane, "Categories for the Working Mathematician"
- de Queiroz et al., "Propositional equality, identity types, and direct computational paths"
-/

import ComputationalPaths.Path.CoherenceDerived
import ComputationalPaths.Path.PathAlgebraDerived
import ComputationalPaths.Path.Rewrite.TraceCollapse
import ComputationalPaths.Path.OmegaGroupoid.GroupoidProofs

namespace ComputationalPaths
namespace Path
namespace MonoidalCoherence

open _root_.ComputationalPaths.Path.Step

universe u

variable {A : Type u}
variable {a b c d e f' : A}

/-! ## Monoidal Structure on Paths -/

/-- Tensor product of composable paths (path concatenation). -/
@[simp] noncomputable abbrev tensorPath {a b c : A} (p : Path a b) (q : Path b c) : Path a c :=
  Path.trans p q

/-- Unit for the path tensor (reflexive path). -/
@[simp] noncomputable abbrev unitPath (a : A) : Path a a :=
  Path.refl a

/-- Associator for the path tensor. -/
noncomputable def tensor_assoc (p : Path a b) (q : Path b c) (r : Path c d) :
    RwEq (tensorPath (tensorPath p q) r) (tensorPath p (tensorPath q r)) :=
  rweq_of_step (Step.trans_assoc p q r)

/-- Left unitor for the path tensor. -/
noncomputable def tensor_left_unitor (p : Path a b) :
    RwEq (tensorPath (unitPath a) p) p :=
  rweq_of_step (Step.trans_refl_left p)

/-- Right unitor for the path tensor. -/
noncomputable def tensor_right_unitor (p : Path a b) :
    RwEq (tensorPath p (unitPath b)) p :=
  rweq_of_step (Step.trans_refl_right p)

/-- Monoidal structure on paths, with the associator and unitors as rewrites and the pentagon
and the triangle as 3-cells between composite rewrites.  Functoriality of the tensor on rewrites and
naturality of the associator and unitors are not fields.  As 3-cells they would hold for any choice
of these operations, by `OmegaGroupoid.contractibility₃`; the same is true of the pentagon and the
triangle. -/
structure MonoidalPathAlgebra (A : Type u) where
  /-- Tensor product for composable paths. -/
  tensor : {a b c : A} → Path a b → Path b c → Path a c
  /-- Unit path. -/
  unit : {a : A} → Path a a
  /-- The tensor of a path with a rewrite. -/
  whiskerLeft :
    {a b c : A} → (p : Path a b) → {q q' : Path b c} →
      RwEq q q' → RwEq (tensor p q) (tensor p q')
  /-- The tensor of a rewrite with a path. -/
  whiskerRight :
    {a b c : A} → {p p' : Path a b} → (q : Path b c) →
      RwEq p p' → RwEq (tensor p q) (tensor p' q)
  /-- Associator. -/
  associator :
    {a b c d : A} →
      (p : Path a b) → (q : Path b c) → (r : Path c d) →
        RwEq (tensor (tensor p q) r) (tensor p (tensor q r))
  /-- Left unitor. -/
  leftUnitor :
    {a b : A} → (p : Path a b) → RwEq (tensor (unit) p) p
  /-- Right unitor. -/
  rightUnitor :
    {a b : A} → (p : Path a b) → RwEq (tensor p (unit)) p
  /-- Mac Lane's pentagon: the composite of two associators and the composite of three
  associators are joined by a 3-cell. -/
  pentagon :
    {a b c d e : A} →
      (p : Path a b) → (q : Path b c) → (r : Path c d) → (s : Path d e) →
        OmegaGroupoid.RwEq₃
          (RwEq.trans (associator (tensor p q) r s) (associator p q (tensor r s)))
          (RwEq.trans
            (RwEq.trans (whiskerRight s (associator p q r)) (associator p (tensor q r) s))
            (whiskerLeft p (associator q r s)))
  /-- Mac Lane's triangle: the associator followed by the left unitor, and the right unitor,
  are joined by a 3-cell. -/
  triangle :
    {a b c : A} → (p : Path a b) → (q : Path b c) →
      OmegaGroupoid.RwEq₃
        (RwEq.trans (associator p unit q) (whiskerLeft p (leftUnitor q)))
        (whiskerRight q (rightUnitor p))

/-- The canonical monoidal structure on computational paths. -/
noncomputable def pathMonoidal (A : Type u) : MonoidalPathAlgebra A where
  tensor := fun p q => Path.trans p q
  unit := fun {a} => Path.refl a
  whiskerLeft := fun p _ _ h => rweq_trans_congr_right p h
  whiskerRight := fun q h => rweq_trans_congr_left q h
  associator := fun p q r =>
    rweq_of_step (Step.trans_assoc p q r)
  leftUnitor := fun p =>
    rweq_of_step (Step.trans_refl_left p)
  rightUnitor := fun p =>
    rweq_of_step (Step.trans_refl_right p)
  pentagon := fun p q r s => OmegaGroupoidCompPaths.pentagon_coherence p q r s
  triangle := fun p q => OmegaGroupoidCompPaths.triangle_coherence p q

/-! ## Mac Lane Coherence -/

/-- Mac Lane's pentagon for the path tensor: a 3-cell between the two composites of
associators from `((p q) r) s` to `p (q (r s))`. -/
noncomputable def mac_lane_pentagon (p : Path a b) (q : Path b c)
    (r : Path c d) (s : Path d e) :
    OmegaGroupoid.RwEq₃
      (RwEq.trans (tensor_assoc (tensorPath p q) r s) (tensor_assoc p q (tensorPath r s)))
      (RwEq.trans
        (RwEq.trans (rweq_trans_congr_left s (tensor_assoc p q r))
          (tensor_assoc p (tensorPath q r) s))
        (rweq_trans_congr_right p (tensor_assoc q r s))) :=
  OmegaGroupoidCompPaths.pentagon_coherence p q r s

/-- Mac Lane's triangle for the path tensor: a 3-cell between the two ways to remove the unit
from `(p 1) q`. -/
noncomputable def mac_lane_triangle (p : Path a b) (q : Path b c) :
    OmegaGroupoid.RwEq₃
      (RwEq.trans (tensor_assoc p (unitPath b) q)
        (rweq_trans_congr_right p (tensor_left_unitor q)))
      (rweq_trans_congr_left q (tensor_right_unitor p)) :=
  OmegaGroupoidCompPaths.triangle_coherence p q

/-- Any two rewrites with the same ends are joined by a 3-cell, so every diagram of
associators and unitors commutes up to a 3-cell.  This holds for all rewrites, canonical or
not, by `OmegaGroupoid.contractibility₃`. -/
noncomputable def mac_lane_coherence {p q : Path a b} (h k : RwEq p q) :
    OmegaGroupoid.RwEq₃ h k :=
  OmegaGroupoid.contractibility₃ _ _

/-- A rewrite between the outer bracketings of four paths. -/
noncomputable def reassociate_four (p : Path a b) (q : Path b c)
    (r : Path c d) (s : Path d e) :
    RwEq (tensorPath (tensorPath (tensorPath p q) r) s)
         (tensorPath p (tensorPath q (tensorPath r s))) :=
  CoherenceDerived.rweq_pentagon_full p q r s

/-- A rewrite that removes a unit between two factors. -/
noncomputable def remove_inner_unit (p : Path a b) (q : Path b c) :
    RwEq (tensorPath (tensorPath p (unitPath b)) q)
         (tensorPath p q) :=
  CoherenceDerived.rweq_triangle_full p q

/-- A rewrite between two bracketings of five paths. -/
noncomputable def reassociate_five (p : Path a b) (q : Path b c)
    (r : Path c d) (s : Path d e) (t : Path e f') :
    RwEq (tensorPath (tensorPath (tensorPath p q) r) (tensorPath s t))
         (tensorPath p (tensorPath q (tensorPath r (tensorPath s t)))) :=
  PathAlgebraDerived.rweq_trans_four_assoc p q r (trans s t)

/-! ## Unit Coherence -/

/-- Left unit coherence for a two-step tensor. -/
noncomputable def unit_left_coherence (p : Path a b) (q : Path b c) :
    RwEq (tensorPath (tensorPath (unitPath a) p) q)
         (tensorPath p q) :=
  CoherenceDerived.rweq_left_unit_coherence p q

/-- Right unit coherence for a two-step tensor. -/
noncomputable def unit_right_coherence (p : Path a b) (q : Path b c) :
    RwEq (tensorPath (tensorPath p (unitPath b)) q)
         (tensorPath p q) :=
  CoherenceDerived.rweq_right_unit_coherence p q

/-- Inner unit coherence: p tensor (unit tensor q) reduces to p tensor q. -/
noncomputable def unit_inner_coherence (p : Path a b) (q : Path b c) :
    RwEq (tensorPath p (tensorPath (unitPath b) q))
         (tensorPath p q) :=
  CoherenceDerived.rweq_inner_unit_coherence p q

/-! ## Reversal

The names below say "braiding", but `symm` is not a braiding: it reverses each
factor and swaps their order, so it relates `p ⊗ q` to `q⁻¹ ⊗ p⁻¹` and not to
`q ⊗ p`, which need not be composable.  The laws state that reversal is an
anti-homomorphism and an involution. -/

/-- Reversal is an anti-homomorphism for the path tensor. -/
noncomputable def tensor_braiding (p : Path a b) (q : Path b c) :
    RwEq (symm (tensorPath p q))
         (tensorPath (symm q) (symm p)) :=
  by
    change
      RwEq (symm (Path.trans p q))
        (Path.trans (symm q) (symm p))
    exact rweq_symm_trans_congr (p := p) (q := q)

/-- Reversing each factor twice returns the original tensor. -/
noncomputable def tensor_braiding_symm (p : Path a b) (q : Path b c) :
    RwEq (symm (tensorPath (symm q) (symm p)))
         (tensorPath p q) := by
  have h1 :
      RwEq (symm (tensorPath (symm q) (symm p)))
           (tensorPath (symm (symm p)) (symm (symm q))) := by
    change
      RwEq (symm (Path.trans (symm q) (symm p)))
        (Path.trans (symm (symm p)) (symm (symm q)))
    exact rweq_symm_trans_congr (p := symm q) (q := symm p)
  have h2 :
      RwEq (tensorPath (symm (symm p)) (symm (symm q)))
           (tensorPath p q) := by
    change
      RwEq (Path.trans (symm (symm p)) (symm (symm q)))
        (Path.trans p q)
    exact rweq_trans_congr (rweq_ss p) (rweq_ss q)
  exact RwEq.trans h1 h2

/-- Reversal of a triple tensor.  Despite the name this is not a hexagon law. -/
noncomputable def tensor_hexagon_braiding (p : Path a b) (q : Path b c) (r : Path c d) :
    RwEq (symm (tensorPath (tensorPath p q) r))
         (tensorPath (symm r) (tensorPath (symm q) (symm p))) := by
  change
    RwEq (symm (Path.trans (Path.trans p q) r))
      (Path.trans (symm r) (Path.trans (symm q) (symm p)))
  exact CoherenceDerived.rweq_symm_trans_assoc p q r

/-! ## Strict laws, and what the record does not detect

`pathMonoidal` satisfies its laws as equalities of raw paths.  The fields of
`MonoidalPathAlgebra` only ask for `RwEq`, which relates any two parallel paths, and for
3-cells, which join any two parallel rewrites, so they also accept a tensor that throws the traces of its arguments away. -/

/-- The associator and the unitors of `pathMonoidal` hold as equalities of raw paths. -/
theorem pathMonoidal_strict :
    (∀ {a b c d : A} (p : Path a b) (q : Path b c) (r : Path c d),
      (pathMonoidal A).tensor ((pathMonoidal A).tensor p q) r =
        (pathMonoidal A).tensor p ((pathMonoidal A).tensor q r)) ∧
    (∀ {a b : A} (p : Path a b),
      (pathMonoidal A).tensor (pathMonoidal A).unit p = p) ∧
    (∀ {a b : A} (p : Path a b),
      (pathMonoidal A).tensor p (pathMonoidal A).unit = p) :=
  ⟨fun p q r => Path.trans_assoc p q r, fun p => Path.trans_refl_left p,
    fun p => Path.trans_refl_right p⟩

/-- A tensor that keeps the endpoints and forgets both traces.  It satisfies
every field of `MonoidalPathAlgebra`. -/
noncomputable def traceForgettingMonoidal (A : Type u) : MonoidalPathAlgebra A where
  tensor := fun p q => Path.mk [] (p.proof.trans q.proof)
  unit := fun {a} => Path.refl a
  whiskerLeft := fun _ _ _ _ => QuotientPathInduction.rweqAny _ _
  whiskerRight := fun _ _ => QuotientPathInduction.rweqAny _ _
  associator := fun _ _ _ => QuotientPathInduction.rweqAny _ _
  leftUnitor := fun _ => QuotientPathInduction.rweqAny _ _
  rightUnitor := fun _ => QuotientPathInduction.rweqAny _ _
  pentagon := fun _ _ _ _ => OmegaGroupoid.contractibility₃ _ _
  triangle := fun _ _ => OmegaGroupoid.contractibility₃ _ _

/-- The trace-forgetting tensor satisfies the left unit law on the nose only
for paths with an empty trace, so it is not `pathMonoidal`. -/
theorem traceForgettingMonoidal_unit_iff (p : Path a b) :
    (traceForgettingMonoidal A).tensor (traceForgettingMonoidal A).unit p = p ↔
      p.steps = [] := by
  rw [ext_steps]
  exact eq_comm

/-! ## Summary -/

/-!
We package path concatenation as a monoidal structure with Mac Lane's pentagon and
triangle as 3-cells, together with rewrites between bracketings, explicit unit coherence
statements, and the compatibility of the tensor with reversal.  The associator and the
unitors also hold as equalities of raw paths.
-/

end MonoidalCoherence
end Path
end ComputationalPaths
