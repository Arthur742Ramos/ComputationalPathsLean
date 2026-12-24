/-
# Tilting

The tilt of a ring `M` for a prime `p` is the set of sequences `x₀, x₁, …` with
`xₙ₊₁ᵖ = xₙ`. Such sequences can be multiplied. The map that sends a sequence to `x₀` is
called sharp.

## Key Results

- `Tilt.rootPowPath` and `Tilt.powRootPath`: every element of the tilt has exactly one `p`-th root
- `Tilt.sharpMulPath`: sharp is multiplicative
- `sharp_bijective`: if `p`-th roots exist and are unique in `M`, the tilt is `M`
- `sharp_mod4`: for `p = 2` the values of sharp in the integers modulo 4 are 0 and 1, so
  sharp isn't additive (`sharp_not_additive`) and not every element is a value

The addition of the tilt, which needs a limit of `p`-th powers, isn't defined here.

## References

- Scholze, "Perfectoid spaces", Section 3
-/

import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Sequences of p-th roots

`Tilt p M` is the type of sequences in a monoid `M` with `x (n+1) ^ p = x n`, and `sharp`
takes the first entry. No perfectoid rings, topology or addition on the tilt occur.

* `rootPowPath`, `powRootPath`: the `p`-th power on the tilt has an inverse.
* `sharp_bijective`: if the `p`-th power on `M` is bijective, so is `sharp`.
* `sharp_mod4`, `sharp_not_additive`: in `ZMod 4` with `p = 2`, no operation on the tilt is
  carried by `sharp` to addition.
-/

namespace ComputationalPaths
namespace Perfectoid

open Path

universe u

/-- The sequences of successive `p`-th roots in a monoid. -/
def Tilt (p : Nat) (M : Type u) [Monoid M] : Type u :=
  { x : Nat → M // ∀ n, x (n + 1) ^ p = x n }

namespace Tilt

variable {p : Nat} {M : Type u}

section Monoid

variable [Monoid M]

@[ext] theorem ext {x y : Tilt p M} (h : ∀ n, x.1 n = y.1 n) : x = y := Subtype.ext (funext h)

/-- The first entry of a sequence. -/
def sharp (x : Tilt p M) : M := x.1 0

/-- The sequence of the roots, which starts one entry later. -/
def root (x : Tilt p M) : Tilt p M := ⟨fun n => x.1 (n + 1), fun n => x.2 (n + 1)⟩

/-- The `p`-th power of a sequence. -/
def frobenius (x : Tilt p M) : Tilt p M :=
  ⟨fun n => x.1 n ^ p, fun n => _root_.congrArg (· ^ p) (x.2 n)⟩

/-- The sequence of the roots is a `p`-th root. -/
noncomputable def rootPowPath (x : Tilt p M) : Path (frobenius (root x)) x :=
  Path.stepChain (ext fun n => x.2 n)

/-- It is the only one. -/
noncomputable def powRootPath (x : Tilt p M) : Path (root (frobenius x)) x :=
  Path.stepChain (ext fun n => x.2 n)

/-- The entries of a sequence are the values of sharp at its roots. -/
theorem sharp_iterate_root (x : Tilt p M) (n : Nat) : sharp (root^[n] x) = x.1 n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih]; rfl

end Monoid

variable [CommMonoid M]

/-- Sequences are multiplied entry by entry. -/
def mul (x y : Tilt p M) : Tilt p M :=
  ⟨fun n => x.1 n * y.1 n, fun n => by rw [mul_pow, x.2, y.2]⟩

/-- Sharp is multiplicative. -/
noncomputable def sharpMulPath (x y : Tilt p M) :
    Path (sharp (mul x y)) (sharp x * sharp y) := Path.refl _

/-- The `p`-th power is multiplicative. -/
noncomputable def frobeniusMulPath (x y : Tilt p M) :
    Path (frobenius (mul x y)) (mul (frobenius x) (frobenius y)) :=
  Path.stepChain (ext fun n => mul_pow (x.1 n) (y.1 n) p)

end Tilt

/-- If every element of `M` has exactly one `p`-th root, sharp is a bijection. -/
theorem sharp_bijective {p : Nat} {M : Type u} [Monoid M]
    (h : Function.Bijective fun x : M => x ^ p) :
    Function.Bijective (Tilt.sharp : Tilt p M → M) := by
  constructor
  · intro x y hxy
    refine Tilt.ext fun n => ?_
    induction n with
    | zero => exact hxy
    | succ n ih => exact h.1 ((x.2 n).trans (ih.trans (y.2 n).symm))
  · intro a
    obtain ⟨g, hg⟩ := h.2.hasRightInverse
    refine ⟨⟨fun n => g^[n] a, fun n => ?_⟩, rfl⟩
    show g^[n + 1] a ^ p = g^[n] a
    rw [Function.iterate_succ_apply']
    exact hg _

/-- The values of sharp for `p = 2` in the integers modulo 4 are 0 and 1. -/
theorem sharp_mod4 (a : ZMod 4) : (∃ x : Tilt 2 (ZMod 4), x.sharp = a) ↔ a = 0 ∨ a = 1 := by
  constructor
  · rintro ⟨x, rfl⟩
    have h : ∀ c : ZMod 4, c ^ 2 = 0 ∨ c ^ 2 = 1 := by decide
    have h1 := h (x.1 1)
    rwa [x.2 0] at h1
  · rintro (rfl | rfl)
    · exact ⟨⟨fun _ => 0, fun _ => zero_pow two_ne_zero⟩, rfl⟩
    · exact ⟨⟨fun _ => 1, fun _ => one_pow 2⟩, rfl⟩

/-- No addition of sequences is compatible with sharp: `1 + 1` isn't a value. -/
theorem sharp_not_additive :
    ¬ ∃ add : Tilt 2 (ZMod 4) → Tilt 2 (ZMod 4) → Tilt 2 (ZMod 4),
      ∀ x y, (add x y).sharp = x.sharp + y.sharp := by
  rintro ⟨add, h⟩
  obtain ⟨x, hx⟩ := (sharp_mod4 1).2 (Or.inr rfl)
  have h1 := (sharp_mod4 _).1 ⟨_, h x x⟩
  rw [hx] at h1
  exact absurd h1 (by decide)

end Perfectoid
end ComputationalPaths
