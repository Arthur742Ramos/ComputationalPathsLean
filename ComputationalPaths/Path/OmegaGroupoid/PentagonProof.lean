/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.OmegaGroupoid
import ComputationalPaths.Path.OmegaGroupoid.GroupoidProofs

/-!
# The two routes of the pentagon and the 3-cell between them

For four composable paths p, q, r, s, there are two ways to fully reassociate
from ((p∘q)∘r)∘s to p∘(q∘(r∘s)).  This module names the two routes as explicit chains
of rewrite steps, and joins them by a 3-cell.

The routes are different terms of the same type: one has two steps and the other three
(`pentagon_routes_ne`), so they are not equal as rewrite certificates.  The 3-cell
between them, `pentagon_coherence`, is the constructor `MetaStep₃.pentagon`.  It is a
generator of the tower and is not derived here from other cells.  Nor is it the only
3-cell between the routes: `contractibility₃` gives one between any two parallel
2-cells, through the constructor `MetaStep₃.rweq_transport`, whose premise is an
equality of proofs.

## The Pentagon Diagram

Given paths p : a→b, q : b→c, r : c→d, s : d→e:

Path 1 (right): 2 steps
  ((p∘q)∘r)∘s → (p∘q)∘(r∘s) → p∘(q∘(r∘s))

Path 2 (left): 3 steps
  ((p∘q)∘r)∘s → (p∘(q∘r))∘s → p∘((q∘r)∘s) → p∘(q∘(r∘s))
-/

namespace ComputationalPaths
namespace Path

universe u

noncomputable section

/-- Path 1 (right route): two associativity steps.
    ((p∘q)∘r)∘s → (p∘q)∘(r∘s) → p∘(q∘(r∘s)) -/
noncomputable def pentagon_right
    {A : Type u} {a b c d e : A}
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    RwEq (Path.trans (Path.trans (Path.trans p q) r) s)
         (Path.trans p (Path.trans q (Path.trans r s))) :=
  ComputationalPaths.Path.OmegaGroupoidCompPaths.pentagon_right_route p q r s

/-- Path 2 (left route): three associativity steps.
    ((p∘q)∘r)∘s → (p∘(q∘r))∘s → p∘((q∘r)∘s) → p∘(q∘(r∘s)) -/
noncomputable def pentagon_left
    {A : Type u} {a b c d e : A}
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    RwEq (Path.trans (Path.trans (Path.trans p q) r) s)
         (Path.trans p (Path.trans q (Path.trans r s))) :=
  ComputationalPaths.Path.OmegaGroupoidCompPaths.pentagon_left_route p q r s

/-- The two explicit pentagon routes, packaged as a pair. -/
noncomputable def pentagon_routes
    {A : Type u} {a b c d e : A}
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    (RwEq (Path.trans (Path.trans (Path.trans p q) r) s)
          (Path.trans p (Path.trans q (Path.trans r s)))) ×
    (RwEq (Path.trans (Path.trans (Path.trans p q) r) s)
          (Path.trans p (Path.trans q (Path.trans r s)))) :=
  (pentagon_right p q r s, pentagon_left p q r s)

/-- The two routes are different rewrite certificates. -/
theorem pentagon_routes_ne
    {A : Type u} {a b c d e : A}
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    pentagon_right p q r s ≠ pentagon_left p q r s := by
  intro h
  have h' := _root_.congrArg (fun α => (OmegaGroupoid.derivation₂_of_rweq α).depth) h
  exact absurd h' (by
    change ¬ ((1 + 1 + 1 : Nat) = (1 + 1 + 1) + 1 + 1)
    decide)

/-- The 3-cell between the two routes: the constructor `MetaStep₃.pentagon`. -/
noncomputable def pentagon_coherence
    {A : Type u} {a b c d e : A}
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    OmegaGroupoid.RwEq₃ (pentagon_right p q r s) (pentagon_left p q r s) := by
  simpa [pentagon_right, pentagon_left] using
    (ComputationalPaths.Path.OmegaGroupoidCompPaths.pentagon_coherence p q r s)

end

end Path
end ComputationalPaths
