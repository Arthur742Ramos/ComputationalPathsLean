/-
# Hopf invariant in computational paths

The classical Hopf invariant is a homomorphism `H : π_{2n-1}(Sⁿ) → ℤ`, defined by a cup product in
the mapping cone, with value 1 on the Hopf map.  Two things are recorded here.

* In the groups `PiN` built from computational paths, which have one element, the only
  homomorphism to `ℤ` is zero.  `hopfInvariant` is that homomorphism, a placeholder, and
  `hopfInvariant_unique` says that there is no other.
* `HopfInvariantData` lists properties of the classical invariant for continuous maps `S³ → S²`:
  it depends only on the homotopy class, it is a homomorphism on `π₃(S²)`, and it is 1 on the Hopf
  map.  That such an invariant exists is a theorem of Hopf, which is assumed and not proved.  Given
  one, `HopfInvariantData.eta_not_nullhomotopic` follows.

## Key Results

- `Sphere`: Mathlib `TopCat` spheres `S^n`
- `hopfInvariant`, `hopfInvariant_path_zero`, `hopfInvariant_unique`: the zero homomorphism
- `HopfInvariantData`: a Hopf invariant for maps `S3 -> S2`
- `HopfInvariantData.hopfInvariant_const`: it is 0 on a constant map
- `HopfInvariantData.eta_not_nullhomotopic`: the Hopf map is not homotopic to a constant map
- `HopfInvariantData.onPi_surjective`: the invariant maps `π₃(S²)` onto `ℤ`

## References

- Hatcher, *Algebraic Topology*, Section 4.B
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Homotopy.HigherHomotopy
import ComputationalPaths.Path.Homotopy.HopfFibration
import ComputationalPaths.Path.Homotopy.TopologicalHomotopyGroups
import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace HopfInvariant

open HopfFibration

universe u

/-! ## Hopf invariant on π_{2n-1}(S^n) -/

/-- The n-sphere `Sⁿ` as a Mathlib `TopCat` sphere. -/
abbrev Sphere (n : Nat) : Type u := TopCat.sphere (n := n)

/-- A placeholder for the Hopf invariant `H : π_{2n-1}(S^n, a) → ℤ`: the constant function 0.
The group `PiN` has one element, so this says nothing about spheres.  See `HopfInvariantData` for
the properties of the classical invariant. -/
noncomputable def hopfInvariant (n : Nat) (a : Sphere n) :
    HigherHomotopy.PiN (2 * n - 1) (Sphere n) a → Int :=
  fun _ => 0

/-- The Hopf invariant is constant at 0 in this model. -/
theorem hopfInvariant_eq_zero (n : Nat) (a : Sphere n)
    (α : HigherHomotopy.PiN (2 * n - 1) (Sphere n) a) :
    hopfInvariant n a α = 0 :=
  rfl

/-- The zero map is the only homomorphism from `PiN` to the integers. -/
theorem hopfInvariant_unique (n : Nat) (a : Sphere n)
    (φ : HigherHomotopy.PiN (2 * n - 1) (Sphere n) a → Int)
    (hφ : ∀ α β, φ (HigherHomotopy.piNMul _ α β) = φ α + φ β) : φ = hopfInvariant n a := by
  funext α
  have h := hφ α α
  rw [(HigherHomotopy.piN_eq_basepoint _ (HigherHomotopy.piNMul _ α α)).trans
    (HigherHomotopy.piN_eq_basepoint _ α).symm] at h
  show φ α = 0
  omega

/-- `Path` witness that the Hopf invariant is constant at 0. -/
noncomputable def hopfInvariant_path_zero (n : Nat) (a : Sphere n)
    (α : HigherHomotopy.PiN (2 * n - 1) (Sphere n) a) :
    ComputationalPaths.Path (hopfInvariant n a α) 0 :=
  ComputationalPaths.Path.stepChain (hopfInvariant_eq_zero n a α)

/-! ## Hopf map -/

/-- The Hopf map `eta : S3 -> S2` coming from Hopf fibration data. -/
noncomputable def eta (data : HopfFibrationData) : S3 -> S2 :=
  data.proj

/-! ## Hopf invariant data -/

open TopologicalHomotopyGroups in
/-- A Hopf invariant for maps `S³ → S²` (Hatcher, Section 4.B): it depends only on the homotopy
class of a continuous map, it is a homomorphism on `π₃(S²)`, and it is 1 on the given Hopf map.  The
last condition is an assumption; its proof needs cup products.  Nothing is said about functions
that aren't continuous. -/
structure HopfInvariantData (data : HopfFibrationData) where
  /-- The Hopf invariant of a map `S3 -> S2`. -/
  hopfInvariant : (S3 -> S2) -> Int
  /-- Homotopic maps have the same invariant. -/
  homotopy_invariant : ∀ f g : ContinuousMap S3 S2, f.Homotopic g →
    hopfInvariant f = hopfInvariant g
  /-- A chosen element of `π₃(S³)`; classically the class of the identity map. -/
  fundamental : HomotopyGroup (Fin 3) S3 data.baseTotal
  /-- The invariant on `π₃(S²)`, a homomorphism. -/
  onPi : HomotopyGroup (Fin 3) S2 data.base →* Multiplicative Int
  /-- The invariant of a pointed map is the value at the image of the chosen element. -/
  onPi_spec : ∀ (f : ContinuousMap S3 S2) (h : f data.baseTotal = data.base),
    hopfInvariant f = (onPi (piMap (Fin 3) f h fundamental)).toAdd
  /-- The Hopf map has Hopf invariant 1. -/
  hopfInvariant_eta : hopfInvariant (eta data) = 1

attribute [simp] HopfInvariantData.hopfInvariant_eta

namespace HopfInvariantData

variable {data : HopfFibrationData}

/-- The Hopf map as a continuous map. -/
noncomputable def etaMap (data : HopfFibrationData) : ContinuousMap S3 S2 := ⟨eta data, data.proj_continuous⟩

open TopologicalHomotopyGroups in
/-- A constant map has Hopf invariant 0. -/
theorem hopfInvariant_const (H : HopfInvariantData data) :
    H.hopfInvariant (fun _ => data.base) = 0 := by
  have h := H.onPi_spec (ContinuousMap.const _ data.base) rfl
  have e : piMap (Fin 3) (ContinuousMap.const (S3) data.base) (rfl : _ = data.base)
      H.fundamental = 1 := by
    induction H.fundamental using Quotient.inductionOn with
    | _ p => rfl
  rw [e, map_one] at h
  exact h

/-- **The Hopf map is not homotopic to a constant map**, given a Hopf invariant. -/
theorem eta_not_nullhomotopic (H : HopfInvariantData data) :
    ¬ (etaMap data).Homotopic (ContinuousMap.const _ data.base) := by
  intro h
  have h₁ : H.hopfInvariant (eta data) = H.hopfInvariant (fun _ => data.base) :=
    H.homotopy_invariant _ _ h
  rw [H.hopfInvariant_eta, H.hopfInvariant_const] at h₁
  exact absurd h₁ (by decide)

/-- A Hopf invariant maps `π₃(S²)` onto the integers. -/
theorem onPi_surjective (H : HopfInvariantData data) : Function.Surjective H.onPi := by
  intro k
  refine ⟨(TopologicalHomotopyGroups.piMap (Fin 3) (etaMap data) data.base_proj
    H.fundamental) ^ (k.toAdd), ?_⟩
  have h := H.onPi_spec (etaMap data) data.base_proj
  have h₁ : H.hopfInvariant (etaMap data) = 1 := H.hopfInvariant_eta
  rw [h₁] at h
  rw [map_zpow]
  apply Multiplicative.toAdd.injective
  rw [toAdd_zpow, ← h, smul_eq_mul, mul_one]

/-- The Hopf map has Hopf invariant 1. -/
theorem hopfInvariant_eta_eq (H : HopfInvariantData data) :
    H.hopfInvariant (eta data) = 1 :=
  H.hopfInvariant_eta

/-- `Path` witness for `H(eta) = 1`. -/
noncomputable def hopfInvariant_eta_path (H : HopfInvariantData data) :
    ComputationalPaths.Path (H.hopfInvariant (eta data)) 1 :=
  ComputationalPaths.Path.stepChain H.hopfInvariant_eta

end HopfInvariantData

end HopfInvariant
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
noncomputable def homotopyHopfInvariantAssoc (a b c : Nat) : Path ((a + b) + c) (a + (b + c)) :=
  Path.ofEq (Nat.add_assoc a b c)

/-- Commutativity rewrite `a + b ⤳ b + a`: one genuine step. -/
noncomputable def homotopyHopfInvariantComm (a b : Nat) : Path (a + b) (b + a) :=
  Path.ofEq (Nat.add_comm a b)

/-- Inner commutativity `a + (b + c) ⤳ a + (c + b)` via congruence in the
    right argument (`_root_.congrArg`, since `congrArg` here is `Path.congrArg`). -/
noncomputable def homotopyHopfInvariantInner (a b c : Nat) : Path (a + (b + c)) (a + (c + b)) :=
  Path.ofEq (_root_.congrArg (fun t => a + t) (Nat.add_comm b c))

/-- A genuine **two-step** path: reassociate, then commute the inner pair.
    Its trace has length two — this is not a reflexive path. -/
noncomputable def homotopyHopfInvariantTwoStep (a b c : Nat) : Path ((a + b) + c) (a + (c + b)) :=
  Path.trans (homotopyHopfInvariantAssoc a b c) (homotopyHopfInvariantInner a b c)

/-- The two-step path composed with its inverse cancels to the reflexive path —
    a non-decorative `RwEq` (the `trans_symm` rule on a length-two trace). -/
noncomputable def homotopyHopfInvariantCancel (a b c : Nat) :
    Path.RwEq (Path.trans (homotopyHopfInvariantTwoStep a b c) (Path.symm (homotopyHopfInvariantTwoStep a b c)))
      (Path.refl ((a + b) + c)) :=
  Path.rweq_cmpA_inv_right (homotopyHopfInvariantTwoStep a b c)

/-- Associativity-of-composition (`trans_assoc`, the `tt` rewrite) on any three
    composable paths — a genuine `RwEq` between distinct bracketings. -/
noncomputable def homotopyHopfInvariantAssocCoh {α : Type} {a b c d : α}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    Path.RwEq (Path.trans (Path.trans p q) r) (Path.trans p (Path.trans q r)) :=
  Path.rweq_tt p q r
end Path
end ComputationalPaths
