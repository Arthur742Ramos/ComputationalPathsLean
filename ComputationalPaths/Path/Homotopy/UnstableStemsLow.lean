/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.HopfFibration
import ComputationalPaths.Path.Homotopy.StableStems
import ComputationalPaths.Path.Rewrite.SimpleEquiv
import ComputationalPaths.Path.Rewrite.RwEq

/-!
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

end UnstableStemsLow
end Homotopy
end Path
end ComputationalPaths
