# Wave 3: Verification Report

> **Corrected, December 2026.** This campaign report first counted five critical-pair families.
> The completed groupoid rules have 48 (`CPFamily`, with `peak_cover` proving that the list is
> complete), and even the nine of the later notes do not generate all 3-cells
> (`nine_families_not_enough`); the 48 do (`critical_cells_connect`). The build, size and git figures
> are those of the campaign. The theorem lists have been brought up to date with the code.

## Build Status

✅ **`lake build` completed successfully** — 6186 jobs, 0 errors

## Quality Checks

| Check | Result |
|---|---|
| `grep -rn sorry` (wave 3 files) | **0 matches** ✅ |
| `grep -rn admit` (wave 3 files) | **0 matches** ✅ |
| `lake build` | **Success** (6186 jobs) ✅ |
| Warnings | Only linter warnings (unused simp args) in pre-existing files |

## Wave 3 Files Added

| File | Lines | Defs/Theorems |
|---|---|---|
| `Path/Rewrite/TerminationTight.lean` | 258 | 19 |
| `Path/Polygraph/ThreeCells.lean` | 166 | 14 |
| `Path/Rewrite/WordProblem.lean` | 118 | 11 |
| `Path/Rewrite/Squier.lean` | 157 | 13 |
| **Total Wave 3** | **699** | **57** |

## Project Totals

| Metric | Count |
|---|---|
| Total `.lean` files | 1238 |
| Total lines of Lean | 414,160 |
| Wave 3 new theorems | 57 |

## Git Status

All wave 3 changes committed:
```
29fedf5 Wave 3: termination tightness, 3-cells, word problem, Squier's theorem
```

## Key Theorems Added (Wave 3)

### Termination
- `weight_coeff_minimal_symm_mul` — with a `symm` coefficient of 1, `(p·q)⁻¹ → q⁻¹·p⁻¹` never decreases the weight
- `smallWeight_lex_decrease` — the weight is not minimal
- `assocSteps_formula` — steps of the innermost-first reduction of a left chain; `short_reduction_leftChain` gives a shorter one
- `leftWeight_le_size_sq`, `weightKeeping_le_size_sq` — quadratic upper bounds
- `step_weight_le` — monotonicity

### 3-Cells (ω-Groupoid)
- `DerivEquiv` — the structural laws on derivations, including interchange
- `derivEquivSetoid` — Setoid instance
- `nontrivial_three_cell_exists` — genuine 3-dimensionality
- `vcomp_respects_equiv`, `hcomp_respects_equiv`

### Word Problem
- `groupoidRwEq_iff_normalForm` — equivalence is equality of normal forms
- `groupoidRwEq_decidable`, `decideGroupoidRwEq_spec` — decision procedure

### Squier's Theorem
- five critical pairs resolved by hand; the 48 families are in `CriticalPairEnum.lean`
- `cp_assoc_assoc_resolves` — Mac Lane pentagon
- `squier_hypotheses` — all three hypotheses verified
- `convergent` — confluence + termination packaged

## FSCD/ITP Readiness

The wave 3 additions provide exactly the kind of content TRS/FSCD reviewers expect:
1. **Termination** by a lexicographic measure, with quadratic bounds for associativity reductions
2. **Higher-dimensional structure** (3-cells with interchange law)
3. **Decidable word problem** with formal correctness proof
4. **Connection to Squier–Lafont–Guiraud** program via FDT
5. **Mac Lane pentagon** appearing as a critical pair resolution
