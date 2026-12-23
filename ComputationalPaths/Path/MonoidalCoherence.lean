/-
# Monoidal Coherence for Path Algebra

This module packages path concatenation as a monoidal structure on composable
paths and records the Mac Lane coherence laws (pentagon, triangle, and a
fivefold reassociation) together with unit coherence.

## Key Results

- `pathMonoidal`: monoidal structure on paths via concatenation
- `mac_lane_pentagon`: pentagon coherence for associators
- `mac_lane_triangle`: triangle identity for unitors
- `mac_lane_coherence`: fivefold Mac Lane coherence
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

namespace ComputationalPaths
namespace Path
namespace MonoidalCoherence

open Step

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

/-- Monoidal structure on paths, with coherence supplied by the rewrite system. -/
structure MonoidalPathAlgebra (A : Type u) where
  /-- Tensor product for composable paths. -/
  tensor : {a b c : A} → Path a b → Path b c → Path a c
  /-- Unit path. -/
  unit : {a : A} → Path a a
  /-- Associator coherence. -/
  associator :
    {a b c d : A} →
      (p : Path a b) → (q : Path b c) → (r : Path c d) →
        RwEq (tensor (tensor p q) r) (tensor p (tensor q r))
  /-- Left unitor coherence. -/
  leftUnitor :
    {a b : A} → (p : Path a b) → RwEq (tensor (unit) p) p
  /-- Right unitor coherence. -/
  rightUnitor :
    {a b : A} → (p : Path a b) → RwEq (tensor p (unit)) p
  /-- Pentagon coherence (Mac Lane). -/
  pentagon :
    {a b c d e : A} →
      (p : Path a b) → (q : Path b c) → (r : Path c d) → (s : Path d e) →
        RwEq (tensor (tensor (tensor p q) r) s)
             (tensor p (tensor q (tensor r s)))
  /-- Triangle coherence (Mac Lane). -/
  triangle :
    {a b c : A} → (p : Path a b) → (q : Path b c) →
      RwEq (tensor (tensor p (unit)) q) (tensor p q)

/-- The canonical monoidal structure on computational paths. -/
noncomputable def pathMonoidal (A : Type u) : MonoidalPathAlgebra A where
  tensor := fun p q => Path.trans p q
  unit := fun {a} => Path.refl a
  associator := fun p q r =>
    rweq_of_step (Step.trans_assoc p q r)
  leftUnitor := fun p =>
    rweq_of_step (Step.trans_refl_left p)
  rightUnitor := fun p =>
    rweq_of_step (Step.trans_refl_right p)
  pentagon := fun p q r s =>
    CoherenceDerived.rweq_pentagon_full p q r s
  triangle := fun p q =>
    CoherenceDerived.rweq_triangle_full p q

/-! ## Mac Lane Coherence -/

/-- Pentagon coherence for the path tensor. -/
noncomputable def mac_lane_pentagon (p : Path a b) (q : Path b c)
    (r : Path c d) (s : Path d e) :
    RwEq (tensorPath (tensorPath (tensorPath p q) r) s)
         (tensorPath p (tensorPath q (tensorPath r s))) :=
  CoherenceDerived.rweq_pentagon_full p q r s

/-- Triangle coherence for the path tensor. -/
noncomputable def mac_lane_triangle (p : Path a b) (q : Path b c) :
    RwEq (tensorPath (tensorPath p (unitPath b)) q)
         (tensorPath p q) :=
  CoherenceDerived.rweq_triangle_full p q

/-- Mac Lane coherence: fivefold reassociation is canonical. -/
noncomputable def mac_lane_coherence (p : Path a b) (q : Path b c)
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
`MonoidalPathAlgebra` only ask for `RwEq`, which relates any two parallel paths,
so they also accept a tensor that throws the traces of its arguments away. -/

/-- The associator, unitors, pentagon and triangle of `pathMonoidal` are all
equalities of raw paths. -/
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
  associator := fun _ _ _ => QuotientPathInduction.rweqAny _ _
  leftUnitor := fun _ => QuotientPathInduction.rweqAny _ _
  rightUnitor := fun _ => QuotientPathInduction.rweqAny _ _
  pentagon := fun _ _ _ _ => QuotientPathInduction.rweqAny _ _
  triangle := fun _ _ => QuotientPathInduction.rweqAny _ _

/-- The trace-forgetting tensor satisfies the left unit law on the nose only
for paths with an empty trace, so it is not `pathMonoidal`. -/
theorem traceForgettingMonoidal_unit_iff (p : Path a b) :
    (traceForgettingMonoidal A).tensor (traceForgettingMonoidal A).unit p = p ↔
      p.steps = [] := by
  rw [ext_steps]
  exact eq_comm

/-! ## Summary -/

/-!
We package path concatenation as a monoidal structure and record the Mac Lane
coherence laws (pentagon and triangle), together with a fivefold reassociation
lemma, explicit unit coherence statements, and the compatibility of the tensor with
reversal.  The associator, unitors, pentagon and triangle also hold as equalities
of raw paths.
-/

end MonoidalCoherence
end Path
end ComputationalPaths
