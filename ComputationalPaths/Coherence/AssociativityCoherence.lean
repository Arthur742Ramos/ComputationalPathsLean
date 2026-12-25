/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.OmegaGroupoid
import ComputationalPaths.Coherence.InterchangeLaw

/-!
# Associativity and pentagon cells for computational paths

Names the cells of `OmegaGroupoid` that concern reassociating `Path.trans`.

- `TwoCell` and `ThreeCell` abbreviate `Derivation₂` and `Derivation₃`.
- `associator` is the 2-cell given by `Step.trans_assoc`.
- `pentagon_left_route` and `pentagon_right_route` are the two composites of
  associators around four paths.
- `mac_lane_pentagon` is the primitive 3-cell `MetaStep₃.pentagon` between them;
  it is a generator, not derived here.
- `pentagon_routes_ne` shows that the two routes are different derivations.
-/

namespace ComputationalPaths.Coherence

open ComputationalPaths
open ComputationalPaths.Path

open OmegaGroupoid

namespace Associativity

universe u

variable {A : Type u}
variable {a b c d e : A}

/-- Type-valued 2-cells between computational paths (rewrite derivations). -/
abbrev TwoCell {a b : A} (p q : Path a b) : Type (u + 2) :=
  OmegaGroupoid.Derivation₂ p q

/-- Type-valued 3-cells between 2-cells (meta-derivations). -/
abbrev ThreeCell {a b : A} {p q : Path a b}
    (α β : TwoCell (A := A) (a := a) (b := b) p q) : Type (u + 2) :=
  OmegaGroupoid.Derivation₃ α β

/-- Associator 2-cell witnessing associativity of `Path.trans`. -/
noncomputable def associator (p : Path a b) (q : Path b c) (r : Path c d) :
    TwoCell (A := A) (a := a) (b := d)
      (Path.trans (Path.trans p q) r)
      (Path.trans p (Path.trans q r)) :=
  .step (Step.trans_assoc p q r)

/-- Left route in Mac Lane's pentagon (three-step route). -/
noncomputable def pentagon_left_route
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    TwoCell (A := A) (a := a) (b := e)
      (Path.trans (Path.trans (Path.trans p q) r) s)
      (Path.trans p (Path.trans q (Path.trans r s))) :=
  OmegaGroupoid.Derivation₂.vcomp
    (OmegaGroupoid.Derivation₂.vcomp
      (.step (Step.trans_congr_left s (Step.trans_assoc p q r)))
      (.step (Step.trans_assoc p (Path.trans q r) s)))
    (.step (Step.trans_congr_right p (Step.trans_assoc q r s)))

/-- Right route in Mac Lane's pentagon (two-step route). -/
noncomputable def pentagon_right_route
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    TwoCell (A := A) (a := a) (b := e)
      (Path.trans (Path.trans (Path.trans p q) r) s)
      (Path.trans p (Path.trans q (Path.trans r s))) :=
  OmegaGroupoid.Derivation₂.vcomp
    (.step (Step.trans_assoc (Path.trans p q) r s))
    (.step (Step.trans_assoc p q (Path.trans r s)))

/-- **Mac Lane pentagon coherence** as a 3-cell connecting the two routes.

This is exactly the primitive coherence cell `MetaStep₃.pentagon` from
`OmegaGroupoid`.

Note the direction: it connects the right (two-step) route to the left
(three-step) route.
-/
noncomputable def mac_lane_pentagon
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    ThreeCell (A := A) (a := a) (b := e)
      (pentagon_right_route (A := A) (a := a) (b := b) (c := c) (d := d) (e := e) p q r s)
      (pentagon_left_route (A := A) (a := a) (b := b) (c := c) (d := d) (e := e) p q r s) :=
  .step (.pentagon p q r s)

/-- The two routes are different 2-cells: the left route whiskers an associator
on each side, and the right route whiskers nothing.  So the pentagon 3-cell joins
two distinct derivations and is not an identity cell. -/
theorem pentagon_routes_ne
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    pentagon_right_route p q r s ≠ pentagon_left_route p q r s := by
  intro h
  have h' : ([] : List Interchange.WhiskerSide) = [.leftFactor, .rightFactor] :=
    _root_.congrArg Interchange.whiskerSides h
  exact absurd h' (by decide)

end Associativity

end ComputationalPaths.Coherence
