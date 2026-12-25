/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.Loops
import ComputationalPaths.Path.LoopDerived

/-!
# Samelson Product on Loop Spaces

This module defines the Samelson product on based loop spaces in the
computational paths setting. The product is the loop commutator
`p * q * p^{-1} * q^{-1}`, expressed using `Path` concatenation and symmetry,
with basic RwEq properties.

Every two parallel loops are `RwEq`, so the `RwEq` laws below hold for any
binary operation on loops.  What separates the commutator from other operations
is its trace: reversing it swaps the two arguments on the nose, and it is the
identity loop only when both arguments are.

## Key Results

- `samelson`: Samelson product on `LoopSpace`
- `samelson_congr`: respects `RwEq` in each variable
- `samelson_refl_left` / `samelson_refl_right`: unit laws up to `RwEq`
- `samelson_self`: self-commutator is `RwEq` to `refl`
- `samelson_symm`: the reverse of `samelson p q` is `samelson q p`, as raw paths
- `samelson_eq_id_iff`: `samelson p q` is the identity loop only if `p` and `q` are
- `samelson_id_boolStepLoop_ne`: `samelson_refl_left` fails for raw paths

## References

- Samelson, "A connection between the Whitehead and Pontrjagin products" (1953)
- HoTT Book, Chapter 2
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace SamelsonProduct

universe u

variable {A : Type u} {a : A}

/-- The Samelson product on loops: the loop commutator. -/
@[simp] noncomputable def samelson (p q : LoopSpace A a) : LoopSpace A a :=
  Path.trans (Path.trans (Path.trans p q) (Path.symm p)) (Path.symm q)

/-- Samelson product respects rewrite equivalence in both variables. -/
noncomputable def samelson_congr {p p' q q' : LoopSpace A a}
    (hp : RwEq p p') (hq : RwEq q q') :
    RwEq (samelson p q) (samelson p' q') := by
  have hq_symm : RwEq (Path.symm q) (Path.symm q') :=
    rweq_symm_congr hq
  have hp_symm : RwEq (Path.symm p) (Path.symm p') :=
    rweq_symm_congr hp
  have h1 : RwEq (Path.trans p q) (Path.trans p' q') :=
    rweq_trans_congr hp hq
  have h2 :
      RwEq (Path.trans (Path.trans p q) (Path.symm p))
        (Path.trans (Path.trans p' q') (Path.symm p')) :=
    rweq_trans_congr h1 hp_symm
  have h3 :
      RwEq (Path.trans (Path.trans (Path.trans p q) (Path.symm p)) (Path.symm q))
        (Path.trans (Path.trans (Path.trans p' q') (Path.symm p')) (Path.symm q')) :=
    rweq_trans_congr h2 hq_symm
  simpa [samelson] using h3

/-- Samelson product with the identity loop on the left is trivial. -/
noncomputable def samelson_refl_left (p : LoopSpace A a) :
    RwEq (samelson (LoopSpace.id (A := A) (a := a)) p)
      (LoopSpace.id (A := A) (a := a)) := by
  have h1 :
      RwEq (Path.trans
        (Path.trans (Path.trans (Path.refl a) p) (Path.symm (Path.refl a)))
        (Path.symm p))
        (Path.trans p (Path.symm p)) := by
    exact
      rweq_trans_congr_left (Path.symm p)
        (LoopDerived.rweq_loop_conj_refl (a := a) (q := p))
  have h2 : RwEq (Path.trans p (Path.symm p)) (Path.refl a) :=
    LoopDerived.rweq_loop_inv_right (a := a) (p := p)
  simpa [samelson, LoopSpace.id] using (RwEq.trans h1 h2)

/-- Samelson product with the identity loop on the right is trivial. -/
noncomputable def samelson_refl_right (p : LoopSpace A a) :
    RwEq (samelson p (LoopSpace.id (A := A) (a := a)))
      (LoopSpace.id (A := A) (a := a)) := by
  have h1 :
      RwEq (Path.trans (Path.trans p (Path.refl a)) (Path.symm p))
        (Path.trans p (Path.symm p)) := by
    exact
      rweq_trans_congr_left (Path.symm p)
        (LoopDerived.rweq_loop_unit_right (a := a) (p := p))
  have h2 :
      RwEq
        (Path.trans (Path.trans (Path.trans p (Path.refl a)) (Path.symm p))
          (Path.symm (Path.refl a)))
        (Path.trans (Path.trans p (Path.symm p)) (Path.symm (Path.refl a))) := by
    exact rweq_trans_congr_left (Path.symm (Path.refl a)) h1
  have h3 : RwEq (Path.symm (Path.refl a)) (Path.refl a) :=
    rweq_of_step (Step.symm_refl a)
  have h4 :
      RwEq (Path.trans (Path.trans p (Path.symm p)) (Path.symm (Path.refl a)))
        (Path.trans (Path.trans p (Path.symm p)) (Path.refl a)) := by
    exact rweq_trans_congr_right (Path.trans p (Path.symm p)) h3
  have h5 :
      RwEq (Path.trans (Path.trans p (Path.symm p)) (Path.refl a))
        (Path.trans p (Path.symm p)) :=
    LoopDerived.rweq_loop_unit_right (a := a) (p := Path.trans p (Path.symm p))
  have h6 : RwEq (Path.trans p (Path.symm p)) (Path.refl a) :=
    LoopDerived.rweq_loop_inv_right (a := a) (p := p)
  simpa [samelson, LoopSpace.id] using
    (RwEq.trans h2 (RwEq.trans h4 (RwEq.trans h5 h6)))

/-- Self-commutator is trivial in the loop space. -/
noncomputable def samelson_self (p : LoopSpace A a) :
    RwEq (samelson p p) (LoopSpace.id (A := A) (a := a)) := by
  simpa [samelson, LoopSpace.id] using
    (LoopDerived.rweq_loop_self_commutator (a := a) (p := p))

/-! ## Laws that hold for raw paths -/

/-- Reversing a Samelson product swaps its arguments.  This is an equality of raw
paths, so it determines the order of the four factors. -/
theorem samelson_symm (p q : LoopSpace A a) :
    Path.symm (samelson p q) = samelson q p := by
  show Path.symm (Path.trans (Path.trans (Path.trans p q) (Path.symm p)) (Path.symm q)) =
    Path.trans (Path.trans (Path.trans q p) (Path.symm q)) (Path.symm p)
  rw [Path.symm_trans, Path.symm_trans, Path.symm_trans, Path.symm_symm, Path.symm_symm,
    Path.trans_assoc, Path.trans_assoc]

/-- `samelson_symm` as a computational path between raw loops. -/
noncomputable def samelson_symm_path (p q : LoopSpace A a) :
    Path (Path.symm (samelson p q)) (samelson q p) :=
  Path.stepChain (samelson_symm p q)

/-- The trace of a Samelson product, factor by factor. -/
theorem samelson_steps (p q : LoopSpace A a) :
    (samelson p q).steps =
      ((p.steps ++ q.steps) ++ (Path.symm p).steps) ++ (Path.symm q).steps := by
  simp [samelson]

/-- A Samelson product is the identity loop exactly when both arguments are. -/
theorem samelson_eq_id_iff (p q : LoopSpace A a) :
    samelson p q = LoopSpace.id ↔ p = LoopSpace.id ∧ q = LoopSpace.id := by
  constructor
  · intro h
    have hs : (samelson p q).steps = [] := by rw [h]; rfl
    rw [samelson_steps] at hs
    simp only [List.append_eq_nil_iff] at hs
    obtain ⟨⟨⟨hp, hq⟩, _⟩, _⟩ := hs
    constructor
    · cases p; cases hp; rfl
    · cases q; cases hq; rfl
  · rintro ⟨rfl, rfl⟩
    simp [samelson, LoopSpace.id]

/-- The loop at `true` that goes to `true` in one recorded step. -/
noncomputable def boolStepLoop : LoopSpace Bool true :=
  Path.stepChain rfl

/-- `samelson_refl_left` holds up to `RwEq` only: with the identity loop on the
left, the product can still be a nontrivial raw loop. -/
theorem samelson_id_boolStepLoop_ne :
    samelson (LoopSpace.id (A := Bool) (a := true)) boolStepLoop ≠ LoopSpace.id := by
  intro h
  have h' := ((samelson_eq_id_iff _ _).1 h).2
  have hs : boolStepLoop.steps = [] := by rw [h']; rfl
  simp [boolStepLoop, Path.stepChain] at hs

end SamelsonProduct
end Homotopy
end Path
end ComputationalPaths
