/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.OmegaGroupoid

/-!
# Analysis: `to_canonical` and `step_to_canonical`

This module documents the analysis of the `to_canonical` assumption and its relationship
to a hypothetical `step_to_canonical` assumption.

## Historical Context

The original formalization attempted to define:
```
canonical p q := .vcomp (deriv₂_to_normal p) (.inv (deriv₂_to_normal q))
```

where `deriv₂_to_normal p := .step (Step.canon p)` used a canonicalization step
`Step.canon : ∀ p, Step p (Path.stepChain p.toEq)`.

**This approach was abandoned** because `Step.canon` relates all paths with the same
`toEq` by a rule of its own.  Leaving the rule out doesn't keep such paths apart: the
remaining rules relate any two parallel paths as well
(`QuotientPathInduction.rweqAny` in `Path/Rewrite/TraceCollapse.lean`).  So the loop
quotient `PathRwQuot A a a` has one element for every carrier, and the nontrivial `ℤ`
winding quotient is a separate synthetic object.

## Current Status

Without `Step.canon`, the `canonical` function requires a different construction.
The current formalization no longer needs `to_canonical`: contractibility at level 3
routes through the inverse loop `d₁ · d₂⁻¹`, normalizes it, and closes what may be left with
the constructor `MetaStep₃.rweq_transport`.

## The quotient boundary

`RwEq` itself is Type-valued and retains a rewrite certificate.
`RwEqProp := Nonempty (RwEq p q)` is the Prop-valued relation used by
`PathRwQuot`. Passing to `RwEqProp` forgets which certificate was supplied; it
does not prove equality of arbitrary `RwEq` or `Derivation₂` witnesses.

## The Structural Gap

The relevant gap is between explicit Type-valued certificates and their
propositional truncation:
- `RwEq p q` and `Derivation₂ p q` are Type-valued certificates;
- `RwEqProp p q` is Prop-valued and records only inhabitance.

The exported `contractibility₃` witness first isolates an inverse loop and then
contracts it.  This contraction uses `MetaStep₃.rweq_transport` (through
`strict_transport₃`), which connects two derivations when their ambient equalities agree.
By proof irrelevance these always agree, so level 3 does use a proof-irrelevance filler.

## Analysis Summary

| Level | Built into the definition | Notes |
|-------|---------------------------|-------|
| 1 | `Step` constructors (77) | Term rewriting rules; `RwEq` is total |
| 3 | `MetaStep₃.rweq_transport` | Used by `contractibility₃` after normalization |
| 4 | `MetaStep₄.diamond_filler` | Used by `contractibility₄` |
| 5 | `MetaStepHigh.diamond_filler` | Used by `contractibilityHigh` |

These are constructors of inductive types and not axioms of Lean.

The previous analysis showing that `to_canonical` could be reduced to
`step_to_canonical` (one assumption per Step constructor) is no longer applicable
without `Step.canon`.
-/

namespace ComputationalPaths
namespace Path
namespace OmegaGroupoid
namespace StepToCanonical

universe u

variable {A : Type u}

/-! ## Part 1: Equality after projecting certificates

The theorem below compares only the ambient equality proofs obtained by
`rweq_toEq`.  It does not equate Type-valued `RwEq` certificates or
`Derivation₂` values.
-/

section SemanticArgument

variable {a b : A} {p q : Path a b}

/-- All derivations between the same paths project to the same ambient equality
proof via `rweq_toEq`, by proof irrelevance of Lean's `Eq`. -/
theorem derivations_toRwEq_prop_eq (d₁ d₂ : Derivation₂ p q) :
    rweq_toEq d₁.toRwEq = rweq_toEq d₂.toRwEq :=
  rfl

end SemanticArgument

/-! ## Part 2: Instances of contractibility

The coherences at level 3 are instances of `contractibility₃`.  See `Derived.lean`.
-/

section FromContractibility

variable {a b : A}

/-- Any two derivations with the same source and target are connected.
    This is `contractibility₃`. -/
noncomputable def connect {p q : Path a b} (d₁ d₂ : Derivation₂ p q) : Derivation₃ d₁ d₂ :=
  contractibility₃ d₁ d₂

/-- The groupoid law `vcomp_refl_left` is a special case of contractibility. -/
noncomputable def derive_vcomp_refl_left {p q : Path a b} (d : Derivation₂ p q) :
    Derivation₃ (.vcomp (.refl p) d) d :=
  connect (.vcomp (.refl p) d) d

/-- The groupoid law `vcomp_refl_right` is a special case of contractibility. -/
noncomputable def derive_vcomp_refl_right {p q : Path a b} (d : Derivation₂ p q) :
    Derivation₃ (.vcomp d (.refl q)) d :=
  connect (.vcomp d (.refl q)) d

/-- Associativity `vcomp_assoc` is a special case of contractibility. -/
noncomputable def derive_vcomp_assoc {p q r s : Path a b}
    (d₁ : Derivation₂ p q) (d₂ : Derivation₂ q r) (d₃ : Derivation₂ r s) :
    Derivation₃ (.vcomp (.vcomp d₁ d₂) d₃) (.vcomp d₁ (.vcomp d₂ d₃)) :=
  connect (.vcomp (.vcomp d₁ d₂) d₃) (.vcomp d₁ (.vcomp d₂ d₃))

end FromContractibility

/-! ## Part 3: What each level is built from

### Level 1: Path Rewrite Rules (Step)

The `Step` inductive has 77 constructors. These form the term rewriting system.

**Rules that give the groupoid laws (6):**
1. `symm_refl` : σ(ρ) → ρ
2. `trans_refl_left` : ρ · p → p
3. `trans_assoc` : (p · q) · r → p · (q · r)
4. `trans_symm` : p · σ(p) → ρ
5. `symm_trans_congr` : σ(p · q) → σ(q) · σ(p)
6. `symm_symm` : σ(σ(p)) → p

`Derived.lean` gets the right unit law and the left inverse law from these.  That no
smaller set of rules works is not proved.

### Level 2: Derivations (Derivation₂)

`Derivation₂` is generated by steps under identity, inverse and composition.

### Level 3: Meta-derivations (Derivation₃)

`contractibility₃` isolates an inverse loop, normalizes it, and can end in the constructor
`MetaStep₃.rweq_transport`.  The groupoid laws, coherences and step equality are
constructors of `MetaStep₃` too, and also instances of `contractibility₃`.

### Levels 4 and 5

`contractibility₄` and `contractibilityHigh` are single uses of the constructors
`MetaStep₄.diamond_filler` and `MetaStepHigh.diamond_filler`, which connect any two
parallel cells.  The tower ends at level 5.
-/

end StepToCanonical
end OmegaGroupoid
end Path
end ComputationalPaths
