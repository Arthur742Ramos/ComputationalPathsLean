/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.OmegaGroupoid

/-!
# Level-3 coherences as instances of contractibility

This module writes the laws that `MetaStep₃` has as constructors as instances of
`contractibility₃`.

This does not reduce the assumptions.  `contractibility₃` is itself built from these
constructors and, where normalizing isn't enough, from `MetaStep₃.rweq_transport`, which
connects any two parallel derivations.  That constructor alone would give every law below, in one
step (`contractibility₃_native_irrel` in `ContractibilityIrrelevance.lean`).

## Main Results

The following are instances of `contractibility₃`:

1. **Groupoid laws at level 3**: `vcomp_refl_left`, `vcomp_refl_right`,
   `vcomp_assoc`, `inv_inv`, `vcomp_inv_left`, `vcomp_inv_right`, `inv_vcomp`

2. **Coherences**: `pentagon`, `triangle`, `interchange`

3. **Step equality**: `step_eq`

Each law says that two particular parallel derivations are connected by a 3-cell, and
`contractibility₃` connects any two.

At level 1 the module derives the right unit law and the left inverse law of paths from
the other laws.

## On `to_canonical`

`to_canonical` was a historical justification and is no longer part of the
core development.
-/

namespace ComputationalPaths
namespace Path
namespace OmegaGroupoid
namespace Derived

universe u

variable {A : Type u}

/-! ## Part 1: Groupoid laws as instances of contractibility -/

section FromContractibility

variable {a b : A}

/-- Any two derivations with the same source and target are connected.
    This is `contractibility₃` from the main module, reproduced here. -/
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

/-- Involution `inv_inv` is a special case of contractibility. -/
noncomputable def derive_inv_inv {p q : Path a b} (d : Derivation₂ p q) :
    Derivation₃ (.inv (.inv d)) d :=
  connect (.inv (.inv d)) d

/-- Left inverse `vcomp_inv_left` is a special case of contractibility. -/
noncomputable def derive_vcomp_inv_left {p q : Path a b} (d : Derivation₂ p q) :
    Derivation₃ (.vcomp (.inv d) d) (.refl q) :=
  connect (.vcomp (.inv d) d) (.refl q)

/-- Right inverse `vcomp_inv_right` is a special case of contractibility. -/
noncomputable def derive_vcomp_inv_right {p q : Path a b} (d : Derivation₂ p q) :
    Derivation₃ (.vcomp d (.inv d)) (.refl p) :=
  connect (.vcomp d (.inv d)) (.refl p)

/-- Anti-homomorphism `inv_vcomp` is a special case of contractibility. -/
noncomputable def derive_inv_vcomp {p q r : Path a b}
    (d₁ : Derivation₂ p q) (d₂ : Derivation₂ q r) :
    Derivation₃ (.inv (.vcomp d₁ d₂)) (.vcomp (.inv d₂) (.inv d₁)) :=
  connect (.inv (.vcomp d₁ d₂)) (.vcomp (.inv d₂) (.inv d₁))

/-- Step equality `step_eq` is a special case of contractibility. -/
noncomputable def derive_step_eq {p q : Path a b} (s₁ s₂ : Step p q) :
    Derivation₃ (.step s₁) (.step s₂) :=
  connect (.step s₁) (.step s₂)

end FromContractibility

/-! ## Part 2: Pentagon, triangle and interchange as instances of contractibility -/

section HigherCoherences

variable {a b c d e : A}

/-- Pentagon coherence is an instance of contractibility: both composite derivations have the
    same source and target, so they're connected by contractibility. -/
noncomputable def derive_pentagon (f : Path a b) (g : Path b c) (h : Path c d) (k : Path d e) :
    Derivation₃
      (.vcomp (.step (Step.trans_assoc (Path.trans f g) h k))
              (.step (Step.trans_assoc f g (Path.trans h k))))
      (.vcomp (.vcomp (.step (Step.trans_congr_left k (Step.trans_assoc f g h)))
                      (.step (Step.trans_assoc f (Path.trans g h) k)))
              (.step (Step.trans_congr_right f (Step.trans_assoc g h k)))) :=
  connect _ _

/-- Triangle coherence is an instance of contractibility: both sides are derivations with
    the same endpoints. -/
noncomputable def derive_triangle (f : Path a b) (g : Path b c) :
    Derivation₃
      (.vcomp (.step (Step.trans_assoc f (Path.refl b) g))
              (.step (Step.trans_congr_right f (Step.trans_refl_left g))))
      (.step (Step.trans_congr_left g (Step.trans_refl_right f))) :=
  connect _ _

/-- Interchange is an instance of contractibility: the two ways of composing 2-cells horizontally
    then vertically vs vertically then horizontally are connected. -/
noncomputable def derive_interchange {f f' : Path a b} {g g' : Path b c}
    (α : Derivation₂ f f') (β : Derivation₂ g g') :
    Derivation₃
      (.vcomp (whiskerRight α g) (whiskerLeft f' β))
      (.vcomp (whiskerLeft f β) (whiskerRight α g')) :=
  connect _ _

end HigherCoherences

/-! ## Part 3: Notes on `to_canonical`

`to_canonical` was historically used to justify contractibility. It is not part
of the core development here.
-/

/-! ## Part 4: Where contractibility comes from

Each level above 2 has a constructor that connects any two parallel cells:
- Level 3: `MetaStep₃.rweq_transport`
- Level 4: `MetaStep₄.diamond_filler`, used by `contractibility₄`
- Level 5: `MetaStepHigh.diamond_filler`, used by `contractibilityHigh`
-/

/-! ## Part 5: One unit law and one inverse law from the others

At level 1 (paths), one law of each pair follows from the other one and the rules for
symmetry:
- `trans_refl_right` from `trans_refl_left`
- `symm_trans` from `trans_symm`

The point is the rules that the two derivations use.  That the two sides are related is no
information, because any two parallel paths are (`Path/Rewrite/TraceCollapse.lean`).
-/

section EliminateRedundantPathLaws

/-- Derive the right unit law from the left unit law and the rules for symmetry.

    p · ρ = σ(σ(p · ρ))              (by σσ)
          = σ(σ(ρ) · σ(p))            (by symm_trans_congr)
          = σ(ρ · σ(p))               (by σρ)
          = σ(σ(p))                   (by left unit)
          = p                         (by σσ)
-/
noncomputable def derive_trans_refl_right_via_left {a b : A} (p : Path a b) :
    RwEq (Path.trans p (Path.refl b)) p :=
  rweq_trans (rweq_symm (rweq_of_step (Step.symm_symm (Path.trans p (Path.refl b))))) <|
  rweq_trans (rweq_symm_congr (rweq_of_step (Step.symm_trans_congr p (Path.refl b)))) <|
  rweq_trans (rweq_symm_congr (rweq_trans_congr_left (Path.symm p)
    (rweq_of_step (Step.symm_refl b)))) <|
  rweq_trans (rweq_symm_congr (rweq_of_step (Step.trans_refl_left (Path.symm p)))) <|
  rweq_of_step (Step.symm_symm p)

/-- Derive the left inverse law from the right inverse law and σσ.

    σ(p) · p = σ(p) · σ(σ(p))         (by σσ)
             = ρ                       (by trans_symm at σ(p))
-/
noncomputable def derive_symm_trans_via_trans_symm {a b : A} (p : Path a b) :
    RwEq (Path.trans (Path.symm p) p) (Path.refl b) :=
  rweq_trans
    (rweq_trans_congr_right (Path.symm p) (rweq_symm (rweq_of_step (Step.symm_symm p)))) <|
  rweq_of_step (Step.trans_symm (Path.symm p))

end EliminateRedundantPathLaws

/-! ## Summary

**At level 3:** `vcomp_refl_left`, `vcomp_refl_right`, `vcomp_assoc`, `inv_inv`,
`vcomp_inv_left`, `vcomp_inv_right`, `inv_vcomp`, `step_eq`, `pentagon`, `triangle` and
`interchange` are instances of `contractibility₃`.  The definition of `MetaStep₃` still has
all of them as constructors, and `contractibility₃` uses some of them together with
`rweq_transport`, so no assumption is removed.

**At level 1 (paths):**
- `trans_refl_right` follows from `trans_refl_left` and the rules for symmetry
- `symm_trans` follows from `trans_symm` and `symm_symm`
-/

end Derived
end OmegaGroupoid
end Path
end ComputationalPaths
