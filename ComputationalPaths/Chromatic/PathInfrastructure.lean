/-
# Chromatic path infrastructure

Towers of localizations and the periodicity of Morava K-theory, as structures
with computational paths. The example of a tower is the algebraic one that the
chromatic tower is modelled on: the integers and their reductions modulo the
powers of a prime.

## Key Results

- `ChromaticFiltrationPaths`: a tower with its two-step maps
- `powerTower`: the integers modulo the powers of `p`
- `powerTower_detects`: a nonzero integer is nonzero at some stage
- `wrong_twoStep`: a two-step map that isn't the composite
- `MoravaKPathData`: a coefficient ring with an invertible element `vₙ`
- `vn_cancel`: multiplication by `vₙ` is injective
- `two_not_periodic`: the number 2 is not invertible in the integers
-/

import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Data.ZMod.Basic

namespace ComputationalPaths
namespace Chromatic

open Path

universe u

/-- Chromatic filtration data with explicit path-level coherence for two-step
transition maps in the chromatic tower. -/
structure ChromaticFiltrationPaths (X : Type u) where
  /-- Stage `n` of the chromatic filtration. -/
  stage : Nat → Type u
  /-- Localization map `X → L_n X`. -/
  localization : (n : Nat) → X → stage n
  /-- Tower map `L_{n+1} X → L_n X`. -/
  transition : (n : Nat) → stage (n + 1) → stage n
  /-- Chosen two-step transition map `L_{n+2} X → L_n X`. -/
  twoStep : (n : Nat) → stage (n + 2) → stage n
  /-- Coherence witness between the chosen two-step map and iterated transition. -/
  twoStepPath :
    ∀ (n : Nat) (x : stage (n + 2)),
      Path (twoStep n x) (transition n (transition (n + 1) x))
  /-- The localization maps are compatible with the tower. -/
  localizationPath :
    ∀ (n : Nat) (x : X), Path (transition n (localization (n + 1) x)) (localization n x)
  /-- Primitive rewrite witness: appending reflexivity to the coherence path
  contracts by a single computational step. -/
  twoStepStep :
    ∀ (n : Nat) (x : stage (n + 2)),
      Path.Step
        (Path.trans (twoStepPath n x)
          (Path.refl (transition n (transition (n + 1) x))))
        (twoStepPath n x)

namespace ChromaticFiltrationPaths

variable {X : Type u} (F : ChromaticFiltrationPaths X)

noncomputable def twoStep_rweq (n : Nat) (x : F.stage (n + 2)) :
    RwEq
      (Path.trans (F.twoStepPath n x)
        (Path.refl (F.transition n (F.transition (n + 1) x))))
      (F.twoStepPath n x) :=
  rweq_of_step (F.twoStepStep n x)

noncomputable def twoStep_cancel_rweq (n : Nat) (x : F.stage (n + 2)) :
    RwEq
      (Path.trans (Path.symm (F.twoStepPath n x)) (F.twoStepPath n x))
      (Path.refl (F.transition n (F.transition (n + 1) x))) :=
  rweq_cmpA_inv_left (F.twoStepPath n x)

/-- The two-step map is compatible with the localization maps. -/
noncomputable def twoStep_localization (n : Nat) (x : X) :
    Path (F.twoStep n (F.localization (n + 2) x)) (F.localization n x) :=
  Path.trans (F.twoStepPath n _)
    (Path.trans (Path.congrArg (F.transition n) (F.localizationPath (n + 1) x))
      (F.localizationPath n x))

end ChromaticFiltrationPaths

/-- Constant chromatic filtration with identity transitions. -/
noncomputable def constantFiltration (X : Type u) : ChromaticFiltrationPaths X where
  stage := fun _ => X
  localization := fun _ x => x
  transition := fun _ x => x
  twoStep := fun _ x => x
  twoStepPath := fun _ x => Path.refl x
  localizationPath := fun _ x => Path.refl x
  twoStepStep := fun _ x => Path.Step.trans_refl_right (Path.refl x)

/-- The reduction from the integers modulo `pᵐ` to those modulo `pⁿ`. -/
def reduce (p : Nat) {m n : Nat} (h : n ≤ m) : ZMod (p ^ m) →+* ZMod (p ^ n) :=
  ZMod.castHom (pow_dvd_pow p h) _

/-- The tower of the integers modulo the powers of `p`. -/
noncomputable def powerTower (p : Nat) : ChromaticFiltrationPaths Int where
  stage := fun n => ZMod (p ^ n)
  localization := fun n x => (x : ZMod (p ^ n))
  transition := fun n => reduce p (Nat.le_succ n)
  twoStep := fun n => reduce p (Nat.le_add_right n 2)
  twoStepPath := fun n x => Path.stepChain (by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    rw [map_intCast]
    exact (map_intCast ((reduce p (Nat.le_succ n)).comp (reduce p (Nat.le_succ (n + 1)))) k).symm)
  localizationPath := fun n x => Path.stepChain (map_intCast (reduce p (Nat.le_succ n)) x)
  twoStepStep := fun _ _ => Path.Step.trans_refl_right _

/-- An integer that isn't zero isn't zero at some stage, for `p ≥ 2`. -/
theorem powerTower_detects {p : Nat} (hp : 2 ≤ p) (x : Int) (hx : x ≠ 0) :
    ∃ n, (x : ZMod (p ^ n)) ≠ 0 := by
  refine ⟨x.natAbs, fun h => ?_⟩
  have h1 : p ^ x.natAbs ∣ x.natAbs :=
    Int.natCast_dvd.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
  have h2 : x.natAbs < p ^ x.natAbs := Nat.lt_pow_self hp
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hx) h1) (by omega)

/-- Three times the reduction is not the two-step map of this tower: it differs from the
composite at 1, from the stage 2 on. -/
theorem wrong_twoStep :
    3 * reduce 2 (show 2 ≤ 4 by decide) 1 ≠
      reduce 2 (show 2 ≤ 3 by decide) (reduce 2 (show 3 ≤ 4 by decide) 1) := by
  rw [map_one, map_one, map_one]
  decide

/-- The coefficients of Morava K-theory: a commutative ring with an invertible element. -/
structure MoravaKPathData where
  /-- Prime `p` for `K(n)`. -/
  prime : Nat
  /-- It is a prime. -/
  isPrime : prime.Prime
  /-- Height `n` of Morava K-theory. -/
  height : Nat
  /-- The coefficients. -/
  coeff : Type u
  /-- They are a commutative ring. -/
  [ring : CommRing coeff]
  /-- The prime is zero in them. -/
  primePath : Path (prime : coeff) 0
  /-- Periodicity generator `vₙ`. -/
  vn : coeff
  /-- Its inverse. -/
  vnInv : coeff
  /-- Periodicity: `vₙ` is invertible. -/
  periodicityPath : Path (vn * vnInv) 1

namespace MoravaKPathData

attribute [instance] MoravaKPathData.ring

variable (K : MoravaKPathData.{u})

/-- Division by `vₙ` after multiplication gives the element back. -/
noncomputable def periodicity_inverse (x : K.coeff) : Path (K.vnInv * (K.vn * x)) x :=
  Path.stepChain (by rw [← mul_assoc, mul_comm K.vnInv, K.periodicityPath.toEq, one_mul])

/-- Multiplication by `vₙ` is injective. -/
theorem vn_cancel {x y : K.coeff} (h : K.vn * x = K.vn * y) : x = y :=
  (K.periodicity_inverse x).toEq.symm.trans
    ((_root_.congrArg (K.vnInv * ·) h).trans (K.periodicity_inverse y).toEq)

/-- An example at the prime 5 in which `vₙ` acts by 2: the integers modulo 5. -/
noncomputable def five (n : Nat) : MoravaKPathData.{0} where
  prime := 5
  isPrime := by decide
  height := n
  coeff := ZMod 5
  primePath := Path.stepChain (by decide)
  vn := 2
  vnInv := 3
  periodicityPath := Path.stepChain (by decide)

end MoravaKPathData

/-- In the integers 2 isn't a periodicity generator, though it commutes with every element. -/
theorem two_not_periodic : ¬ ∃ y : Int, 2 * y = 1 := by
  rintro ⟨y, h⟩
  omega

end Chromatic
end ComputationalPaths
