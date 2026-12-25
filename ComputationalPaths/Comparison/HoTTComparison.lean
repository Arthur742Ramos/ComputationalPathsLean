/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.OmegaGroupoid
import ComputationalPaths.Path.Rewrite.PathNormalizationDecision
import ComputationalPaths.Path.Rewrite.Quot
import ComputationalPaths.Path.Rewrite.TraceCollapse

/-!
# Identity types and computational paths

The interface of an identity type (`HoTTId`, `hottJ`, `hottTransport`) next to that of
computational paths, and the map from one to the other.  Lean's equality plays the role of the
identity type, so it is proof irrelevant here, unlike the identity type of homotopy type theory.

## Main results

- `compPathOfHoTTId`: each equality gives a path, with an empty trace
- `tracedLoop_has_explicit_step`: there is also a loop with one step
- `pathRwQuot_eq`, `pathRwQuot_nonempty_iff`: the quotient of paths by `RwEq` has at most one
  element, and it has one exactly if the points are equal
- `pathRwQuot_isRwEqQuotient`, `const_not_isRwEqQuotient`: the property that characterizes this
  quotient, and a map that does not have it
-/

namespace ComputationalPaths
namespace Comparison

open ComputationalPaths
open ComputationalPaths.Path
open ComputationalPaths.Path.OmegaGroupoid

universe u v

/-! ## (1) HoTT identity type interface (axiomatic style) -/

/-- The identity type of the comparison: Lean's equality. -/
abbrev HoTTId {A : Type u} (a b : A) : Prop := a = b

/-- The J-eliminator for equality. -/
noncomputable def hottJ {A : Type u} {a : A}
    (C : (b : A) → HoTTId a b → Sort v)
    (crefl : C a rfl) {b : A} (p : HoTTId a b) : C b p := by
  cases p
  exact crefl

@[simp] theorem hottJ_refl {A : Type u} {a : A}
    (C : (b : A) → HoTTId a b → Sort v) (crefl : C a rfl) :
    hottJ C crefl rfl = crefl := rfl

/-- Transport along an equality. -/
noncomputable def hottTransport {A : Type u} (B : A → Sort v) {a b : A}
    (p : HoTTId a b) (x : B a) : B b :=
  Eq.recOn p x

@[simp] theorem hottTransport_refl {A : Type u} (B : A → Sort v)
    {a : A} (x : B a) :
    hottTransport B (p := (rfl : HoTTId a a)) x = x := rfl

theorem hottApd {A : Type u} {B : A → Sort v}
    (f : (x : A) → B x) {a b : A} (p : HoTTId a b) :
    hottTransport B p (f a) = f b := by
  cases p
  rfl

/-! ## (2) ComputationalPaths interface: Path.trans / Path.symm / Step / RwEq -/

/-- The identity type of computational paths. -/
abbrev CompPathId {A : Type u} (a b : A) : Type u := Path a b
/-- One rewrite step between two paths. -/
abbrev CompPathStep {A : Type u} {a b : A} (p q : Path a b) : Type (u + 1) :=
  ComputationalPaths.Path.Step p q

/-- Rewrite equivalence of two paths. -/
abbrev CompPathRwEq {A : Type u} {a b : A} (p q : Path a b) : Type (u + 1) := RwEq p q

/-- Composition of paths. -/
@[simp] noncomputable def compPathTrans {A : Type u} {a b c : A}
    (p : Path a b) (q : Path b c) : Path a c :=
  Path.trans p q

/-- The inverse of a path. -/
@[simp] noncomputable def compPathSymm {A : Type u} {a b : A}
    (p : Path a b) : Path b a :=
  Path.symm p

/-- The list of steps of a path. -/
@[simp] noncomputable def compPathTrace {A : Type u} {a b : A}
    (p : Path a b) : List (ComputationalPaths.Step A) :=
  p.steps

/-- Composition of paths is associative up to `RwEq`. -/
noncomputable def compPathAssocRwEq {A : Type u} {a b c d : A}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    CompPathRwEq (compPathTrans (compPathTrans p q) r)
      (compPathTrans p (compPathTrans q r)) :=
  RwEq.step (Step.trans_assoc p q r)

/-! ## (3) Every HoTT identity gives a CompPath -/

/-- The path of an equality, with an empty trace. -/
@[simp] noncomputable def compPathOfHoTTId {A : Type u} {a b : A}
    (p : HoTTId a b) : Path a b :=
  Path.mk [] p

@[simp] theorem compPathOfHoTTId_steps {A : Type u} {a b : A}
    (p : HoTTId a b) :
    (compPathOfHoTTId p).steps = [] := rfl

@[simp] theorem compPathOfHoTTId_toEq {A : Type u} {a b : A}
    (p : HoTTId a b) :
    (compPathOfHoTTId p).toEq = p := rfl

/-- The path of an equality, composed with the reflexive path, reduces to itself. -/
noncomputable def compPathOfHoTTId_right_unit_rw
    {A : Type u} {a b : A} (p : HoTTId a b) :
    RwEq (Path.trans (compPathOfHoTTId p) (Path.refl b))
      (compPathOfHoTTId p) :=
  RwEq.step (Step.trans_refl_right (compPathOfHoTTId p))

/-! ## (4) What ComputationalPaths has beyond HoTT's primitive identity interface -/

/-- The loop at `a` with one step in its trace. -/
noncomputable def tracedLoop {A : Type u} (a : A) : Path a a :=
  Path.stepChain (rfl : a = a)

theorem tracedLoop_has_explicit_step {A : Type u} (a : A) :
    (compPathTrace (tracedLoop a)).length = 1 := by
  simp [compPathTrace, tracedLoop, Path.stepChain]

/-- Equality of normal forms can be decided. The normal form of a path depends only on its ends. -/
noncomputable def decidablePathEqViaNormalForms {A : Type u} {a b : A}
    (p q : Path a b) :
    Decidable
      (Path.normalize (A := A) (a := a) (b := b) p =
        Path.normalize (A := A) (a := a) (b := b) q) :=
  ComputationalPaths.Path.Rewrite.normalize_decidable (A := A) (a := a) (b := b) p q

/-- `RwEq` can be decided: any two paths with the same ends are related. -/
noncomputable def decidableRwEqViaNormalization {A : Type u} {a b : A}
    (p q : Path a b) : Decidable (RwEqProp p q) :=
  ComputationalPaths.Path.Rewrite.rweq_decidable (A := A) (a := a) (b := b) p q

/-- Associativity of composition, as a rewrite. -/
noncomputable def rewritingTheoryAssocWitness {A : Type u} {a b c d : A}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    RwEq (Path.trans (Path.trans p q) r)
      (Path.trans p (Path.trans q r)) :=
  RwEq.step (Step.trans_assoc p q r)

/-! ## (5) What the rewrite infrastructure provides -/

/-- The three features that this file compares: explicit traces, decidable equality of normal forms,
and associativity as a rewrite. -/
structure CompPathsStrengths (A : Type u) where
  explicitTrace : {a b : A} → Path a b → List (ComputationalPaths.Step A)
  decidableNormalFormEq : {a b : A} → (p q : Path a b) →
    Decidable
      (Path.normalize (A := A) (a := a) (b := b) p =
        Path.normalize (A := A) (a := a) (b := b) q)
  rewritingTheory : {a b c d : A} →
    (p : Path a b) → (q : Path b c) → (r : Path c d) →
      RwEq (Path.trans (Path.trans p q) r)
        (Path.trans p (Path.trans q r))

/-- The three features for a type `A`. -/
noncomputable def compPathsStrengths (A : Type u) : CompPathsStrengths A where
  explicitTrace := fun p => p.steps
  decidableNormalFormEq := fun p q => decidablePathEqViaNormalForms (A := A) p q
  rewritingTheory := fun p q r => rewritingTheoryAssocWitness p q r

theorem compPathsStrengths_trace_is_explicit {A : Type u} {a b : A}
    (p : Path a b) :
    (compPathsStrengths A).explicitTrace p = p.steps := rfl

/-! ## (6) `PathRwQuot` as a quotient of the paths between two points

`IsRwEqQuotient` states the universal property of a quotient by `RwEq`, and
`pathRwQuot_isRwEqQuotient` proves it for `PathRwQuot`.

The quotient has at most one element (`pathRwQuot_eq`), because `RwEq` relates all paths
with the same endpoints.  So it is a proposition, equivalent to `a = b`, and does not
carry the information that the 1-truncation of a type carries in HoTT.
-/

/-- Derivations between two paths. -/
abbrev Derivation2 {A : Type u} {a b : A} (p q : Path a b) : Type (u+2) :=
  OmegaGroupoid.Derivation₂ p q

/-- Derivations between two derivations. -/
abbrev Derivation3 {A : Type u} {a b : A} {p q : Path a b}
    (d₁ d₂ : OmegaGroupoid.Derivation₂ p q) : Type (u+2) :=
  OmegaGroupoid.Derivation₃ d₁ d₂

/-- The class of a path. -/
@[simp] noncomputable def toPathRwQuot {A : Type u} {a b : A}
    (p : Path a b) : PathRwQuot A a b :=
  Quot.mk _ p

theorem toPathRwQuot_respects_rweq {A : Type u} {a b : A}
    {p q : Path a b} (h : RwEq p q) :
    toPathRwQuot p = toPathRwQuot q := by
  exact Quot.sound (rweqProp_of_rweq h)

/-- `PathRwQuot A a b` has at most one element. -/
theorem pathRwQuot_eq {A : Type u} {a b : A} (x y : PathRwQuot A a b) : x = y := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q => exact toPathRwQuot_respects_rweq (QuotientPathInduction.rweqAny p q)

/-- `PathRwQuot A a b` has an element exactly when `a = b`. -/
theorem pathRwQuot_nonempty_iff {A : Type u} (a b : A) :
    Nonempty (PathRwQuot A a b) ↔ a = b :=
  ⟨fun ⟨x⟩ => x.toEq, fun h => ⟨PathRwQuot.ofEq h⟩⟩

/-- A map `π` out of the paths between two points is a quotient by `RwEq` if it respects
`RwEq` and every other map that respects `RwEq` factors through it in exactly one way. -/
structure IsRwEqQuotient {A : Type u} {a b : A} {X : Type u} (π : Path a b → X) :
    Prop where
  respects : ∀ {p q : Path a b}, RwEq p q → π p = π q
  factors : ∀ {Y : Type u} (f : Path a b → Y), (∀ {p q : Path a b}, RwEq p q → f p = f q) →
    ∃ g : X → Y, (∀ p, g (π p) = f p) ∧ ∀ g' : X → Y, (∀ p, g' (π p) = f p) → g' = g

/-- **`PathRwQuot` is the quotient of the paths by `RwEq`.** -/
theorem pathRwQuot_isRwEqQuotient {A : Type u} (a b : A) :
    IsRwEqQuotient (toPathRwQuot (A := A) (a := a) (b := b)) where
  respects := toPathRwQuot_respects_rweq
  factors := by
    intro Y f hf
    refine ⟨Quot.lift f fun _ _ h => hf (rweq_of_rweqProp h), fun _ => rfl, ?_⟩
    intro g' hg'
    funext x
    induction x using Quot.ind with
    | _ p => exact hg' p

/-- The universal property can fail for a map that respects `RwEq`: a constant map to a
type with two different elements is not a quotient by `RwEq`. -/
theorem const_not_isRwEqQuotient {A : Type u} {a b : A} {X : Type u} {x y : X}
    (hxy : x ≠ y) : ¬ IsRwEqQuotient (fun _ : Path a b => x) := by
  intro h
  classical
  obtain ⟨g, _, hg⟩ := h.factors (fun _ : Path a b => x) (fun _ => rfl)
  have h₁ := hg (fun _ => x) (fun _ => rfl)
  have h₂ := hg id (fun _ => rfl)
  exact hxy (congrFun (h₁.trans h₂.symm) y)

end Comparison
end ComputationalPaths
