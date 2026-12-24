/-
# Coproduct (Sum) Paths

This file relates paths in a coproduct (sum) to paths in the summands.

## Key Results

1. `sumEncode` and `sumDecode`: maps between paths `inl a₀ → inl a` and paths `a₀ → a`
2. `sumEncodeR` and `sumDecodeR`: the same for `inr`
3. `sum_inl_inr_path_empty`, `sum_inr_inl_path_empty`: no paths between different injections

No round-trip laws are proved for the maps in 1 and 2, so no equivalence is stated.

## Implementation

These follow from the structure of `Path`:
- `Path (Sum.inl a₀) (Sum.inl a)` requires a proof `Sum.inl a₀ = Sum.inl a`
- This is equivalent to `a₀ = a` by `Sum.inl.injEq`
- `Path (Sum.inl a) (Sum.inr b)` would require `Sum.inl a = Sum.inr b`, which is impossible
-/

import ComputationalPaths.Path.Homotopy.Sets

/-!
# Paths in a sum type

`sumCode` and `sumCodeR` describe the paths starting at `Sum.inl a₀` and at
`Sum.inr b₀`, with `sumEncode`, `sumDecode`, `sumEncodeR` and `sumDecodeR` between
them and the paths.  No round-trip laws are proved, so no equivalence is stated.
`sum_inl_inr_path_empty` and `sum_inr_inl_path_empty` say there is no path between
the two summands.
-/

namespace ComputationalPaths.Path

universe u

variable {A : Type u} {B : Type u}

/-- Helper: Sum.inl a ≠ Sum.inr b -/
private theorem sum_inl_ne_inr (a : A) (b : B) : Sum.inl a ≠ Sum.inr b := fun h => nomatch h

/-- Helper: Sum.inr b ≠ Sum.inl a -/
private theorem sum_inr_ne_inl (b : B) (a : A) : Sum.inr b ≠ Sum.inl a := fun h => nomatch h

/-- The code family for characterizing paths in Sum A B from Sum.inl a₀.
    code(inl a) = (a₀ = a)
    code(inr b) = PEmpty (universe-polymorphic empty type) -/
noncomputable def sumCode (a₀ : A) : Sum A B → Type u
  | Sum.inl a => Path a₀ a
  | Sum.inr _ => PEmpty.{u+1}

/-- encode: (Sum.inl a₀ = x) → code(x)
    For x = inl a, we extract the underlying path
    For x = inr b, this case is impossible -/
noncomputable def sumEncode {a₀ : A} {x : Sum A B} (p : Path (Sum.inl a₀) x) : sumCode a₀ x := by
  cases x with
  | inl a =>
      -- p : Path (Sum.inl a₀) (Sum.inl a)
      -- We need Path a₀ a
      -- p.toEq : Sum.inl a₀ = Sum.inl a
      exact Path.stepChain (Sum.inl.injEq a₀ a ▸ p.toEq)
  | inr b =>
      -- p : Path (Sum.inl a₀) (Sum.inr b)
      -- p.toEq : Sum.inl a₀ = Sum.inr b, which is impossible
      exact absurd p.toEq (sum_inl_ne_inr a₀ b)

/-- decode: code(x) → (Sum.inl a₀ = x)
    For x = inl a, we lift the path via congrArg
    For x = inr b, code is PEmpty so this is vacuously true -/
noncomputable def sumDecode {a₀ : A} {x : Sum A B} (c : sumCode a₀ x) : Path (Sum.inl a₀ : Sum A B) x := by
  cases x with
  | inl a => exact inlCongr c
  | inr _ => exact c.elim

/-- Similarly for inr values -/
noncomputable def sumCodeR (b₀ : B) : Sum A B → Type u
  | Sum.inl _ => PEmpty.{u+1}
  | Sum.inr b => Path b₀ b

noncomputable def sumEncodeR {b₀ : B} {x : Sum A B} (p : Path (Sum.inr b₀ : Sum A B) x) : sumCodeR b₀ x := by
  cases x with
  | inl a => exact absurd p.toEq (sum_inr_ne_inl b₀ a)
  | inr b => exact Path.stepChain (Sum.inr.injEq b₀ b ▸ p.toEq)

noncomputable def sumDecodeR {b₀ : B} {x : Sum A B} (c : sumCodeR b₀ x) : Path (Sum.inr b₀ : Sum A B) x := by
  cases x with
  | inl _ => exact c.elim
  | inr b => exact inrCongr c

/-- `sumDecode` preserves `RwEq` (by functoriality of `congrArg`). -/
noncomputable def sumDecode_respects_rweq (a₀ a : A) {c₁ c₂ : Path a₀ a} (h : RwEq c₁ c₂) :
    RwEq (sumDecode (a₀ := a₀) (x := (Sum.inl a : Sum A B)) c₁)
      (sumDecode (a₀ := a₀) (x := (Sum.inl a : Sum A B)) c₂) := by
  simpa [sumDecode] using
    (rweq_congrArg_of_rweq (A := A) (B := Sum A B) Sum.inl h)

/-- `sumDecodeR` preserves `RwEq` (by functoriality of `congrArg`). -/
noncomputable def sumDecodeR_respects_rweq (b₀ b : B) {c₁ c₂ : Path b₀ b} (h : RwEq c₁ c₂) :
    RwEq (sumDecodeR (b₀ := b₀) (x := (Sum.inr b : Sum A B)) c₁)
      (sumDecodeR (b₀ := b₀) (x := (Sum.inr b : Sum A B)) c₂) := by
  simpa [sumDecodeR] using
    (rweq_congrArg_of_rweq (A := B) (B := Sum A B) Sum.inr h)

/-- No paths between inl and inr (the path type is uninhabited) -/
theorem sum_inl_inr_path_empty (a : A) (b : B) (p : Path (Sum.inl a : Sum A B) (Sum.inr b)) :
    False :=
  absurd p.toEq (sum_inl_ne_inr a b)

/-- No paths between inr and inl (the path type is uninhabited) -/
theorem sum_inr_inl_path_empty (a : A) (b : B) (p : Path (Sum.inr b : Sum A B) (Sum.inl a)) :
    False :=
  absurd p.toEq (sum_inr_ne_inl b a)

end ComputationalPaths.Path
