# Campaign Inventory: Waves 2–5 Complete Listing

> **Corrected, December 2026.** This campaign note first counted nine critical-pair families. The
> completed groupoid rules have 48 (`CPFamily`, with `peak_cover` proving that the list is complete).
> Nine do not generate all 3-cells (`nine_families_not_enough`); the 48 do (`critical_cells_connect`).
> The tables below have been brought up to date with the code. The build and new-file totals are those
> of the campaign.

## Overview

This document provides a complete inventory of all new files, theorems,
and their mathematical significance from the Waves 2–5 campaign.

## New Lean Files

### Wave 2 (Subsingleton audit, deepening)
Files modified (no new files in this wave — fixes to existing files).

### Wave 3 (Termination, 3-cells, word problem, Squier)
| File | Lines | Key Theorems |
|------|-------|-------------|
| `Path/Rewrite/TerminationTight.lean` | ~380 | `smallWeight_lex_decrease` (the weight is not minimal), `weightKeeping_le_size_sq` |
| `Path/Polygraph/ThreeCells.lean` | ~630 | `DerivEquiv`, `nontrivial_three_cell_exists` |
| `Path/Rewrite/WordProblem.lean` | ~360 | `groupoidRwEq_iff_normalForm`, `decideGroupoidRwEq_spec` |
| `Path/Rewrite/Squier.lean` | ~170 | `squier_hypotheses`, `convergent`, `decidable_wp` |
| `Path/Rewrite/CriticalPairEnum.lean` | ~1020 | the 48 critical-pair families, `peak_cover` |

### Wave 4 (Coherent presentation, NbE, typed paths, benchmarks)
| File | Lines | Key Theorems |
|------|-------|-------------|
| `Path/Polygraph/CoherentPresentation.lean` | ~440 | `coherentPresentation_groupoid`, `fdt_of_coherent` |
| `Path/Polygraph/RwEqDerivation.lean` | ~200 | `RwEqDeriv`, `hcomp`, `interchange` |
| `Path/Rewrite/NormByEval.lean` | ~310 | `nbe_sound`, `nbe_complete`, `nbe_idempotent` |
| `Path/Rewrite/TypedExpr.lean` | ~560 | `typed_word_problem`, `typed_confluence` |
| `Path/Rewrite/Benchmark.lean` | ~350 | Performance benchmarks |

### Wave 5 (Homotopy basis, transport analysis, Garside, related work)

`Path/Rewrite/TransportConfluence.lean`, added in this wave, has since been removed; see
`wave5_transport.md`.
| File | Lines | Key Theorems |
|------|-------|-------------|
| `Path/Polygraph/HomotopyBasis.lean` | ~500 | `groupoidHomotopyBasis`, `completed_groupoid_trs_convergent`, `coherentPresentation3d` |
| `Path/Polygraph/GarsideTheory.lean` | ~280 | `posRwEq_iff_toWord`, `no_common_multiple_atoms` |

## New Documentation Files

### Wave 2
- `paper/wave2_core_fixes.md` — Core subsingleton audit results

### Wave 3
- `paper/wave3_termination.md` — Termination tightness analysis
- `paper/wave3_3cells.md` — 3-cells and derivation equivalence
- `paper/wave3_wordproblem.md` — Word problem decision procedure
- `paper/wave3_squier.md` — Squier's theorem connection
- `paper/wave3_verify.md` — Verification report

### Wave 5
- `paper/wave5_transport.md` — Transport confluence analysis
- `paper/wave5_related.md` — Related work comparison
- `paper/campaign_inventory.md` — This file

## Key Theorems by Mathematical Significance

### Tier 1: Core Mathematical Results
| Theorem | File | Significance |
|---------|------|-------------|
| `confluence` | GroupoidConfluence.lean | Confluence of 10-rule completed TRS |
| `cstep_termination` | GroupoidConfluence.lean | Well-foundedness of CStep |
| `toRW_invariant` | GroupoidConfluence.lean | Free group interpretation |
| `reach_canon` | GroupoidConfluence.lean | Every expr reduces to canonical form |
| `hasFiniteDerivationType` | CriticalPairBasis.lean | Finite derivation type |
| `critical_cells_connect` | CriticalPairBasis.lean | The 48 families relate all parallel derivations |

### Tier 2: Structural Results
| Theorem | File | Significance |
|---------|------|-------------|
| `nontrivial_three_cell_exists` | ThreeCells.lean | Distinct derivations of same fact |
| `derivEquivSetoid` | ThreeCells.lean | DerivEquiv is equivalence relation |
| `vcomp_respects_equiv` | ThreeCells.lean | 3-cells compose correctly |
| `hcomp_respects_equiv` | ThreeCells.lean | Horizontal composition well-defined |
| `squier_hypotheses` | Squier.lean | All Squier hypotheses verified |
| `coherentPresentation3d` | HomotopyBasis.lean | 3D coherent presentation |

### Tier 3: Decision Procedures
| Theorem | File | Significance |
|---------|------|-------------|
| `homotopy_basis_decides_rwEq` | HomotopyBasis.lean | ExprRwEq ↔ toRW equality |
| `posRwEq_iff_toRW` | GarsideTheory.lean | Faithful embedding in free group |

### Tier 4: Negative / Structural Results
| Theorem | File | Significance |
|---------|------|-------------|
| `no_common_multiple_atoms` | GarsideTheory.lean | No Garside element, already for two generators |
| `atomProduct_contains` | GarsideTheory.lean | The product of the first n atoms contains each of them |
| `nine_families_not_enough` | ThreeCells.lean | Nine families of critical pairs are too few |

## Statistics

### Code Metrics
- **New Lean files (Waves 3–5)**: 13
- **New documentation files**: 9
- **Total new Lean lines**: ~2,400+
- **Total sorry count**: 0
- **Total admit count**: 0
- **Full build status**: ✅ (6186 jobs)

### Mathematical Content
- **Rewrite rules**: 10 CStep families (8 base + 2 completion)
- **Critical pair families**: 48 (all joinable)
- **3-cell generators**: the 48 families (a homotopy basis; which can be omitted is open)
- **Polygraph dimensions**: 0=one object, 1=Expr, 2=CStep, 3=critical-pair cells; dimension 4 is not treated
- **Termination measure**: lexicographic (weight, leftWeight)
- **Decidable word problem**: via toRW into free group

### Proof Techniques
1. **Free group interpretation** — novel confluence proof strategy
2. **Knuth-Bendix completion** — discovery of cancellation rules
3. **Lexicographic termination** — polynomial interpretation + leftWeight
4. **Guiraud-Malbos construction** — coherent presentation from convergent TRS
