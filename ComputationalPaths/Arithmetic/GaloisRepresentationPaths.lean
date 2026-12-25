/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Galois representations

Representations of a group on a set, with Frobenius elements for the primes. The
examples are cyclotomic: the Galois group of the field of `N`-th roots of unity
consists of the units modulo `N`, and the Frobenius element of a prime `p` is the
class of `p`.

## Key Results

- `GaloisRepresentationPathData`: an action with Frobenius elements
- `cyclotomic`: the action on the roots of unity
- `cyclotomic_frobenius`: the Frobenius element of `p` multiplies exponents by `p`
- `split_iff_frobenius_trivial`: -1 is a square modulo `p` exactly if the Frobenius
  element modulo 4 is trivial
- `unipotent_not_semisimple`: an invariant line without an invariant complement

## References

- Serre, "Abelian l-Adic Representations and Elliptic Curves"
-/

namespace ComputationalPaths
namespace Arithmetic

open ComputationalPaths.Path

universe u v

/-- An action of a group with a Frobenius element for every prime outside a finite set. -/
structure GaloisRepresentationPathData (Γ : Type u) [Group Γ] (V : Type v) where
  /-- The action. -/
  rho : Γ → V → V
  /-- The number whose prime divisors are excluded. -/
  conductor : Nat
  /-- The Frobenius elements. -/
  frobenius : ∀ p : Nat, Nat.Coprime p conductor → Γ
  /-- The identity acts trivially. -/
  onePath : ∀ x, Path (rho 1 x) x
  /-- The product acts by the composite. -/
  mulPath : ∀ g h x, Path (rho (g * h) x) (rho g (rho h x))

namespace GaloisRepresentationPathData

variable {Γ : Type u} [Group Γ] {V : Type v} (G : GaloisRepresentationPathData Γ V)

/-- The inverse acts by the inverse function. -/
noncomputable def invPath (g : Γ) (x : V) : Path (G.rho g⁻¹ (G.rho g x)) x :=
  Path.trans (Path.symm (G.mulPath g⁻¹ g x))
    (Path.trans (Path.stepChain (_root_.congrArg (fun h => G.rho h x) (inv_mul_cancel g)))
      (G.onePath x))

end GaloisRepresentationPathData

/-- The action of the units modulo `N` on the `N`-th roots of unity, written by their
exponents. -/
noncomputable def cyclotomic (N : Nat) : GaloisRepresentationPathData (ZMod N)ˣ (ZMod N) where
  rho := fun u x => (u : ZMod N) * x
  conductor := N
  frobenius := fun p hp => ZMod.unitOfCoprime p hp
  onePath := fun x => Path.stepChain (one_mul x)
  mulPath := fun g h x => Path.stepChain (by rw [Units.val_mul, mul_assoc])

/-- The Frobenius element of `p` is the map `ζ ↦ ζᵖ`. -/
noncomputable def cyclotomic_frobenius (N p : Nat) (hp : p.Coprime N) (x : ZMod N) :
    Path ((cyclotomic N).rho ((cyclotomic N).frobenius p hp) x) (p * x) :=
  Path.stepChain (by
    show ((ZMod.unitOfCoprime p hp : (ZMod N)ˣ) : ZMod N) * x = p * x
    rw [ZMod.coe_unitOfCoprime])

/-- Modulo 5 the Frobenius element of 2 has the order 4, and that of 11 is trivial. -/
theorem cyclotomic_five :
    (∀ x : ZMod 5, 2 ^ 4 * x = x) ∧ (∃ x : ZMod 5, 2 ^ 2 * x ≠ x) ∧
      ∀ x : ZMod 5, ((11 : Nat) : ZMod 5) * x = x := by
  decide

/-- The polynomial `t² + 1` has a root modulo an odd prime `p` exactly if the Frobenius element
of `p` acts trivially on the fourth roots of unity. -/
theorem split_iff_frobenius_trivial (p : Nat) [Fact p.Prime] (hp : p.Coprime 4) :
    IsSquare (-1 : ZMod p) ↔
      ∀ x, (cyclotomic 4).rho ((cyclotomic 4).frobenius p hp) x = x := by
  rw [ZMod.exists_sq_eq_neg_one_iff]
  have key : (∀ x : ZMod 4, (p : ZMod 4) * x = x) ↔ p % 4 = 1 := by
    rw [← ZMod.natCast_mod p 4]
    have h : p % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases p % 4 <;> decide
  have h2 : p % 4 ≠ 0 ∧ p % 4 ≠ 2 := by
    have h3 : p % 2 = 1 := Nat.odd_iff.1
      ((Nat.coprime_two_right).1 (Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 4) hp))
    omega
  have h4 : (∀ x, (cyclotomic 4).rho ((cyclotomic 4).frobenius p hp) x = x) ↔
      ∀ x : ZMod 4, (p : ZMod 4) * x = x :=
    forall_congr' (fun x => by rw [(cyclotomic_frobenius 4 p hp x).toEq])
  rw [h4, key]
  omega

/-! ## Semisimplicity -/

/-- The action of the integers modulo `p` on the plane by `(x, y) ↦ (x + g y, y)`. -/
noncomputable def unipotent (p : Nat) :
    GaloisRepresentationPathData (Multiplicative (ZMod p)) (ZMod p × ZMod p) where
  rho := fun g v => (v.1 + g.toAdd * v.2, v.2)
  conductor := 1
  frobenius := fun q _ => Multiplicative.ofAdd (q : ZMod p)
  onePath := fun v => Path.stepChain (Prod.ext (by
    show v.1 + 0 * v.2 = v.1
    ring) rfl)
  mulPath := fun g h v => Path.stepChain (Prod.ext (by
    show v.1 + (g.toAdd + h.toAdd) * v.2 = v.1 + h.toAdd * v.2 + g.toAdd * v.2
    ring) rfl)

/-- The line `y = 0` is invariant, and it is the only one: every vector whose multiples are
mapped to its multiples is on it.  So it has no invariant complement and the representation isn't
semisimple. -/
theorem unipotent_not_semisimple (p : Nat) [Fact p.Prime] (v : ZMod p × ZMod p)
    (h : ∀ g, ∃ c : ZMod p, (unipotent p).rho g v = (c * v.1, c * v.2)) : v.2 = 0 := by
  obtain ⟨c, hc⟩ := h (Multiplicative.ofAdd 1)
  have h1 : v.1 + 1 * v.2 = c * v.1 := _root_.congrArg Prod.fst hc
  have h2 : v.2 = c * v.2 := _root_.congrArg Prod.snd hc
  by_contra hv
  have h3 : c = 1 := mul_right_cancel₀ hv (by rw [← h2, one_mul])
  rw [h3] at h1
  exact hv (by linear_combination h1)

end Arithmetic
end ComputationalPaths
