# Wave 3: Termination Report

> **Corrected, December 2026.** The first version called the weight tight and said that
> normalizing a left chain needs Θ(n²) steps. Both claims are false, and several declarations it
> cited no longer exist. This version states what the code proves now.

## Summary

Files: `ComputationalPaths/Path/Rewrite/GroupoidTRS.lean` (termination) and
`ComputationalPaths/Path/Rewrite/TerminationTight.lean` (how far the measure is forced, and how long
associativity reductions can be).

Termination of `Step` is proved by the lexicographic pair `(weight, leftWeight)`
(`step_lex_decrease` in `GroupoidTRS.lean`).

## Results

### 1. The weight is not minimal

- **`smallWeight_lex_decrease`**: with `symm e ↦ 2w`, `trans ↦ w₁ + w₂ + 1` and atoms and `refl`
  of weight 1, the pair still decreases at every step.
- **`candWeight_symm_trans_congr_iff`**: with `symm e ↦ 2w + s` and `trans ↦ w₁ + w₂ + t`, the rule
  `(p·q)⁻¹ → q⁻¹·p⁻¹` decreases the weight exactly if `s < t`.
- **`weight_coeff_minimal_symm_mul`**: with `symm e ↦ w + s` and a positive coefficient of `trans`,
  that rule never decreases the weight.

### 2. Associativity reductions of left chains

For the left chain `((atom 0 · atom 1) · ... ) · atom n`:

- **`assoc_reduction_leftChain`**: it reduces to the right chain in `assocSteps n` associativity
  steps, taken innermost first, where `2 * assocSteps n + n = n * n` (`assocSteps_formula`).
- **`short_reduction_leftChain`**: for `n + 2` atoms, `n` steps at the root are enough. So
  `assocSteps` is not the number of steps needed.
- **`leftChain_three_lengths`**: the chain with four atoms has reductions of lengths 2 and 3.

### 3. Bounds

- **`leftWeight_le_size_sq`**: `leftWeight e ≤ size e²`.
- **`weightKeeping_le_size_sq`**: a reduction by steps that keep `weight` has at most `size²` steps.
  So the longest associativity reductions are quadratic in the size.

No polynomial bound on the length of an arbitrary reduction is proved. `weight` doubles under each
`symm`, so it can be exponential in the size.
