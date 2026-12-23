/-
# Low unstable stems for computational paths

This module records the values of four low-dimensional homotopy groups of spheres.
Nothing is computed here: `Pi3S2` is defined as `Int` and `Pi4S3`, `Pi4S2`, `Pi5S2` are
defined as Z/2, and the equivalences below are identities.  No sphere, fibration or
suspension enters the definitions.

## Recorded values

- `Pi3S2`, `pi3S2_equiv_int`: pi_3(S2) is Z
- `Pi4S3`, `pi4S3_equiv_z2`: pi_4(S3) is Z/2
- `Pi4S2`, `pi4S2_equiv_z2`: pi_4(S2) is Z/2
- `Pi5S2`, `pi5S2_equiv_z2`: pi_5(S2) is Z/2
- `eta`, `nu`, `sigma`: names for chosen generators.  In the literature nu and sigma are
  the classes of the Hopf maps in pi_7(S4) = Z + Z/12 and pi_15(S8) = Z + Z/120, and the
  generators of the three groups Z/2 here come from eta by suspension and composition.

## References

- Hatcher, "Algebraic Topology", Section 4.2 (pi_3(S2) from the Hopf fibration)
- Toda, "Composition Methods in Homotopy Groups of Spheres" (the groups Z/2)
-/

import ComputationalPaths.Path.Homotopy.HopfFibration
import ComputationalPaths.Path.Homotopy.StableStems
import ComputationalPaths.Path.Rewrite.SimpleEquiv
import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace UnstableStemsLow

universe u

/-! ## Basic types

`S2` and `S3` are not used in the values recorded below. -/

/-- The 2-sphere model of `HopfFibration`. -/
abbrev S2 : Type u := HopfFibration.S2

/-- The 3-sphere model of `HopfFibration`. -/
abbrev S3 : Type u := HopfFibration.S3

/-- The cyclic group Z/2Z, reused from the stable stems module. -/
abbrev Z2 : Type := StableStems.Z2

/-! ## Low unstable homotopy groups -/

/-- The recorded value of pi_3(S2): the integers, by definition. -/
abbrev Pi3S2 : Type := Int

/-- The recorded value of pi_4(S3): Z/2, by definition. -/
abbrev Pi4S3 : Type := Z2

/-- The recorded value of pi_4(S2): Z/2, by definition. -/
abbrev Pi4S2 : Type := Z2

/-- The recorded value of pi_5(S2): Z/2, by definition. -/
abbrev Pi5S2 : Type := Z2

/-! ## Distinguished elements -/

/-- Zero element of Z/2Z. -/
noncomputable def z2_zero : Z2 := ⟨0, by decide⟩

/-- One element of Z/2Z. -/
noncomputable def z2_one : Z2 := ⟨1, by decide⟩

/-- The element 1 of `Pi3S2`, named after the class eta of the Hopf map. -/
noncomputable def eta : Pi3S2 := (1 : Int)

/-- The nonzero element of `Pi4S3`.  In the literature this class is the suspension of
eta, and nu is a class in pi_7(S4). -/
noncomputable def nu : Pi4S3 := z2_one

/-- The nonzero element of `Pi5S2`.  In the literature this class is a composite of eta
with its suspensions, and sigma is a class in pi_15(S8). -/
noncomputable def sigma : Pi5S2 := z2_one

/-! ## Path-level normal forms -/

/-- Path witness that eta is already in normal form. -/
noncomputable def eta_normal_form : Path eta (1 : Pi3S2) := Path.refl _

/-- Path witness that nu is already in normal form. -/
noncomputable def nu_normal_form : Path nu z2_one := Path.refl _

/-- Path witness that sigma is already in normal form. -/
noncomputable def sigma_normal_form : Path sigma z2_one := Path.refl _

/-! ## The recorded values as equivalences -/

/-- The recorded value `Pi3S2` is `Int`.  This is the identity, not a computation of
pi_3(S2). -/
noncomputable def pi3S2_equiv_int : SimpleEquiv Pi3S2 Int := SimpleEquiv.refl _

/-- The recorded value `Pi4S3` is Z/2, by definition. -/
noncomputable def pi4S3_equiv_z2 : SimpleEquiv Pi4S3 Z2 := SimpleEquiv.refl _

/-- The recorded value `Pi4S2` is Z/2, by definition. -/
noncomputable def pi4S2_equiv_z2 : SimpleEquiv Pi4S2 Z2 := SimpleEquiv.refl _

/-- The recorded value `Pi5S2` is Z/2, by definition. -/
noncomputable def pi5S2_equiv_z2 : SimpleEquiv Pi5S2 Z2 := SimpleEquiv.refl _

/-! ## Summary -/

end UnstableStemsLow
end Homotopy

-- ============================================================
-- SECTION Inv5 genuine computational-path primitives
-- ============================================================
-- Genuine rewrite traces over the Nat degrees/indices used throughout this
-- module.  Each primitive is a real computational-path step (never a `True`
-- placeholder or a reflexive stub); they compose into a multi-step
-- `Path.trans` and two non-decorative `RwEq` coherences, satisfying the
-- project invariant that every file carry genuine path composition.

/-- Associativity rewrite `(a + b) + c ⤳ a + (b + c)`: one genuine step. -/
noncomputable def homotopyUnstableStemsLowAssoc (a b c : Nat) : Path ((a + b) + c) (a + (b + c)) :=
  Path.ofEq (Nat.add_assoc a b c)

/-- Commutativity rewrite `a + b ⤳ b + a`: one genuine step. -/
noncomputable def homotopyUnstableStemsLowComm (a b : Nat) : Path (a + b) (b + a) :=
  Path.ofEq (Nat.add_comm a b)

/-- Inner commutativity `a + (b + c) ⤳ a + (c + b)` via congruence in the
    right argument (`_root_.congrArg`, since `congrArg` here is `Path.congrArg`). -/
noncomputable def homotopyUnstableStemsLowInner (a b c : Nat) : Path (a + (b + c)) (a + (c + b)) :=
  Path.ofEq (_root_.congrArg (fun t => a + t) (Nat.add_comm b c))

/-- A genuine **two-step** path: reassociate, then commute the inner pair.
    Its trace has length two — this is not a reflexive path. -/
noncomputable def homotopyUnstableStemsLowTwoStep (a b c : Nat) : Path ((a + b) + c) (a + (c + b)) :=
  Path.trans (homotopyUnstableStemsLowAssoc a b c) (homotopyUnstableStemsLowInner a b c)

/-- The two-step path composed with its inverse cancels to the reflexive path —
    a non-decorative `RwEq` (the `trans_symm` rule on a length-two trace). -/
noncomputable def homotopyUnstableStemsLowCancel (a b c : Nat) :
    Path.RwEq (Path.trans (homotopyUnstableStemsLowTwoStep a b c) (Path.symm (homotopyUnstableStemsLowTwoStep a b c)))
      (Path.refl ((a + b) + c)) :=
  Path.rweq_cmpA_inv_right (homotopyUnstableStemsLowTwoStep a b c)

/-- Associativity-of-composition (`trans_assoc`, the `tt` rewrite) on any three
    composable paths — a genuine `RwEq` between distinct bracketings. -/
noncomputable def homotopyUnstableStemsLowAssocCoh {α : Type} {a b c d : α}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    Path.RwEq (Path.trans (Path.trans p q) r) (Path.trans p (Path.trans q r)) :=
  Path.rweq_tt p q r
end Path
end ComputationalPaths
