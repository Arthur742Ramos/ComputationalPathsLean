/-
# Computational Paths Enriched in the Relation `RwEq`

`RwEq` is an equivalence relation on the paths between two points, and
composition respects it. It is a relation with explicit derivations, and the
derivations don't form a groupoid: the composite of a reflexive derivation with
itself isn't the reflexive derivation (`pathHomGroupoid_not_strict`). The
theorems whose names end in `toEq` compare only the equations below the
derivations. Two proofs of an equation are always equal, so these theorems say
nothing about the derivations themselves.

For the Yoneda lemma the relation is too weak: any two paths with the same ends
are `RwEq`, so every family of maps satisfies the conditions of `EnrichedNat`.
The lemma that can fail is about equality of paths with their traces: the
families that commute with composition exactly are the compositions with a path.

## Key Results

- `pathHomGroupoid`, `compMap`: the equivalence relation and the composition
- `pathHomGroupoid_not_strict`: the unit law fails for the derivations
- `StrictNat`: families that commute with composition as paths
- `strictYoneda`: they correspond to paths
- `forget_not_strict`: the family that forgets traces isn't one of them, though it
  satisfies `EnrichedNat`
- `strict_center`: a family of loops that commutes with every path, traces included, is
  trivial if the type has two elements

## References

- Kelly, "Basic Concepts of Enriched Category Theory"
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Rewrite.TraceCollapse
import Mathlib.Logic.Equiv.Defs

/-!
# Hom-sets of paths with the relation `RwEq`

`PathHomGroupoid` records reflexivity, transitivity and symmetry of `RwEq` without laws;
`pathHomGroupoid_not_strict` shows that the unit law fails for derivations. The `toEq`
theorems compare only underlying equations, which are always equal.

- `EnrichedNat` asks for naturality up to `RwEq`, which every family satisfies.
- `strictYoneda`: families commuting with composition on the nose correspond to paths.
- `forget_not_strict` separates the two notions.
- `strict_center`: only the trivial loops commute with every path on the nose.
-/

namespace ComputationalPaths
namespace Category

open ComputationalPaths
open ComputationalPaths.Path

universe u

section PathGroupoidEnrichment

variable {A : Type u}

/-- The operations of an equivalence relation on `Path a b`, for the derivations of `RwEq`:
reflexivity, transitivity and symmetry.  No laws are required, and the unit law fails, see
`pathHomGroupoid_not_strict`. -/
structure PathHomGroupoid (a b : A) where
  id₂ : ∀ p : Path a b, RwEq p p
  vcomp₂ : ∀ {p q r : Path a b}, RwEq p q → RwEq q r → RwEq p r
  inv₂ : ∀ {p q : Path a b}, RwEq p q → RwEq q p

/-- The constructors of `RwEq` as these operations. -/
@[simp] noncomputable def pathHomGroupoid (a b : A) : PathHomGroupoid (A := A) a b where
  id₂ := fun p => RwEq.refl p
  vcomp₂ := fun α β => RwEq.trans α β
  inv₂ := fun α => RwEq.symm α

/-- The derivations aren't a groupoid with these operations: the composite of the reflexive
derivation with itself is a different derivation. -/
theorem pathHomGroupoid_not_strict {a b : A} (p : Path a b) :
    (pathHomGroupoid (A := A) a b).vcomp₂ ((pathHomGroupoid (A := A) a b).id₂ p)
      ((pathHomGroupoid (A := A) a b).id₂ p) ≠ (pathHomGroupoid (A := A) a b).id₂ p := by
  intro h
  have h' : RwEq.trans (RwEq.refl p) (RwEq.refl p) = RwEq.refl p := h
  cases h'

theorem pathHomGroupoid_vcomp_assoc_toEq
    {a b : A} {p q r s : Path a b}
    (α : RwEq p q) (β : RwEq q r) (γ : RwEq r s) :
    rweq_toEq ((pathHomGroupoid (A := A) a b).vcomp₂
      ((pathHomGroupoid (A := A) a b).vcomp₂ α β) γ) =
    rweq_toEq ((pathHomGroupoid (A := A) a b).vcomp₂
      α ((pathHomGroupoid (A := A) a b).vcomp₂ β γ)) := by
  rfl

theorem pathHomGroupoid_vcomp_left_id_toEq
    {a b : A} {p q : Path a b} (α : RwEq p q) :
    rweq_toEq ((pathHomGroupoid (A := A) a b).vcomp₂
      ((pathHomGroupoid (A := A) a b).id₂ p) α) =
    rweq_toEq α := by
  rfl

theorem pathHomGroupoid_vcomp_right_id_toEq
    {a b : A} {p q : Path a b} (α : RwEq p q) :
    rweq_toEq ((pathHomGroupoid (A := A) a b).vcomp₂
      α ((pathHomGroupoid (A := A) a b).id₂ q)) =
    rweq_toEq α := by
  rfl

end PathGroupoidEnrichment

section CompositionFunctor

variable {A : Type u}

/-- Composition preserves `RwEq` in the left variable via explicit `Step.trans_congr_left`. -/
noncomputable def compMapLeft {a b c : A}
    (r : Path b c) {p p' : Path a b}
    (α : RwEq p p') :
    RwEq (Path.trans p r) (Path.trans p' r) := by
  induction α with
  | refl p =>
      exact RwEq.refl (Path.trans p r)
  | step s =>
      exact RwEq.step (Step.trans_congr_left r s)
  | symm _ ih =>
      exact RwEq.symm ih
  | trans _ _ ih₁ ih₂ =>
      exact RwEq.trans ih₁ ih₂

/-- Composition preserves `RwEq` in the right variable via explicit `Step.trans_congr_right`. -/
noncomputable def compMapRight {a b c : A}
    (l : Path a b) {q q' : Path b c}
    (β : RwEq q q') :
    RwEq (Path.trans l q) (Path.trans l q') := by
  induction β with
  | refl q =>
      exact RwEq.refl (Path.trans l q)
  | step s =>
      exact RwEq.step (Step.trans_congr_right l s)
  | symm _ ih =>
      exact RwEq.symm ih
  | trans _ _ ih₁ ih₂ =>
      exact RwEq.trans ih₁ ih₂

/-- Composition respects `RwEq` in both variables. -/
noncomputable def compMap {a b c : A}
    {p p' : Path a b} {q q' : Path b c}
    (α : RwEq p p') (β : RwEq q q') :
    RwEq (Path.trans p q) (Path.trans p' q') :=
  RwEq.trans (compMapLeft (A := A) q α) (compMapRight (A := A) p' β)

/-- The same for two single steps, using explicit `Step` constructors. -/
noncomputable def compMap_steps {a b c : A}
    {p p' : Path a b} {q q' : Path b c}
    (sp : ComputationalPaths.Path.Step p p') (sq : ComputationalPaths.Path.Step q q') :
    RwEq (Path.trans p q) (Path.trans p' q') :=
  RwEq.trans
    (RwEq.step (ComputationalPaths.Path.Step.trans_congr_left q sp))
    (RwEq.step (ComputationalPaths.Path.Step.trans_congr_right p' sq))

theorem compMap_preserves_id_toEq
    {a b c : A} (p : Path a b) (q : Path b c) :
    rweq_toEq (compMap (A := A) (RwEq.refl p) (RwEq.refl q)) =
      rweq_toEq (RwEq.refl (Path.trans p q)) := by
  rfl

theorem compMap_preserves_vcomp_toEq
    {a b c : A}
    {p₁ p₂ p₃ : Path a b} {q₁ q₂ q₃ : Path b c}
    (α₁ : RwEq p₁ p₂) (α₂ : RwEq p₂ p₃)
    (β₁ : RwEq q₁ q₂) (β₂ : RwEq q₂ q₃) :
    rweq_toEq (compMap (A := A) (RwEq.trans α₁ α₂) (RwEq.trans β₁ β₂)) =
      rweq_toEq (RwEq.trans (compMap (A := A) α₁ β₁) (compMap (A := A) α₂ β₂)) := by
  rfl

theorem compMap_steps_agrees
    {a b c : A}
    {p p' : Path a b} {q q' : Path b c}
    (sp : ComputationalPaths.Path.Step p p') (sq : ComputationalPaths.Path.Step q q') :
    rweq_toEq (compMap (A := A) (RwEq.step sp) (RwEq.step sq)) =
      rweq_toEq (compMap_steps (A := A) sp sq) := by
  rfl

end CompositionFunctor

section EnrichedYoneda

variable {A : Type u}

/-- Families of maps `Hom(x,-) ⟹ Hom(a,-)` that are natural up to `RwEq`.  Every
family of maps satisfies the two conditions, because any two paths with the same ends are
`RwEq`.  See `StrictNat` for a condition that can fail. -/
structure EnrichedNat (a x : A) where
  app : {y : A} → Path x y → Path a y
  natural :
    ∀ {y z : A} (g : Path x y) (f : Path y z),
      RwEq (app (Path.trans g f)) (Path.trans (app g) f)
  determined_by_base :
    ∀ {y : A} (g : Path x y),
      RwEq (app g) (Path.trans (app (Path.refl x)) g)

/-- Yoneda map: a path `p : a ⟶ x` gives precomposition by `p`. -/
noncomputable def yonedaToNat {a x : A} (p : Path a x) : EnrichedNat (A := A) a x where
  app := fun {_} g => Path.trans p g
  natural := by
    intro y z g f
    exact RwEq.symm (RwEq.step (Step.trans_assoc p g f))
  determined_by_base := by
    intro y g
    exact RwEq.symm
      (RwEq.trans
        (RwEq.step (Step.trans_assoc p (Path.refl x) g))
        (RwEq.step (Step.trans_congr_right p (Step.trans_refl_left g))))

/-- Yoneda evaluation at identity. -/
@[simp] noncomputable def yonedaFromNat {a x : A} (η : EnrichedNat (A := A) a x) : Path a x :=
  η.app (Path.refl x)

/-- Enriched Yoneda left inverse (up to `RwEq`). -/
noncomputable def enrichedYoneda_left_inv {a x : A} (p : Path a x) :
    RwEq (yonedaFromNat (A := A) (yonedaToNat (A := A) p)) p := by
  simpa [yonedaFromNat, yonedaToNat] using
    (RwEq.step (Step.trans_refl_right p) :
      RwEq (Path.trans p (Path.refl x)) p)

/-- Enriched Yoneda right inverse, pointwise up to `RwEq`. -/
noncomputable def enrichedYoneda_right_inv
    {a x : A} (η : EnrichedNat (A := A) a x)
    {y : A} (g : Path x y) :
    RwEq ((yonedaToNat (A := A) (yonedaFromNat (A := A) η)).app g) (η.app g) := by
  change RwEq (Path.trans (η.app (Path.refl x)) g) (η.app g)
  exact RwEq.symm (η.determined_by_base g)

/-- Enriched Yoneda left inverse: given path `p`, the roundtrip produces `RwEq`. -/
noncomputable def enrichedYoneda_left {a x : A} (p : Path a x) :
    RwEq (yonedaFromNat (A := A) (yonedaToNat (A := A) p)) p :=
  enrichedYoneda_left_inv (A := A) p

/-- Enriched Yoneda right inverse: given `η` and `g`, the roundtrip produces `RwEq`. -/
noncomputable def enrichedYoneda_right {a x : A}
    (η : EnrichedNat (A := A) a x) {y : A} (g : Path x y) :
    RwEq ((yonedaToNat (A := A) (yonedaFromNat (A := A) η)).app g) (η.app g) :=
  enrichedYoneda_right_inv (A := A) η g

/-- Enriched Yoneda equivalence packaged as the two `RwEq` roundtrip witnesses. -/
noncomputable def enriched_yoneda
    {a x : A} :
    (∀ p : Path a x, RwEq (yonedaFromNat (A := A) (yonedaToNat (A := A) p)) p) ×
    (∀ η : EnrichedNat (A := A) a x, ∀ (y : A) (g : Path x y),
      RwEq ((yonedaToNat (A := A) (yonedaFromNat (A := A) η)).app g) (η.app g)) := by
  refine ⟨?_, ?_⟩
  · intro p
    exact enrichedYoneda_left (A := A) p
  · intro η y g
    exact enrichedYoneda_right (A := A) η (y := y) g

end EnrichedYoneda

section StrictYoneda

variable {A : Type u}

/-- A family of maps `Hom(x,-) → Hom(a,-)` that commutes with composition, as paths with
traces. -/
@[ext] structure StrictNat (a x : A) where
  /-- The maps. -/
  app : ∀ y, Path x y → Path a y
  /-- They commute with composition. -/
  natural : ∀ {y z : A} (g : Path x y) (f : Path y z),
    app z (Path.trans g f) = Path.trans (app y g) f

/-- The Yoneda lemma for paths with traces: a family that commutes with composition is the
composition with a path, and this path is its value at the reflexive path. -/
noncomputable def strictYoneda (a x : A) : Path a x ≃ StrictNat a x where
  toFun := fun p => ⟨fun _ g => Path.trans p g, fun g f => (Path.trans_assoc p g f).symm⟩
  invFun := fun η => η.app x (Path.refl x)
  left_inv := fun p => Path.trans_refl_right p
  right_inv := fun η => StrictNat.ext (funext (fun y => funext (fun g => by
    show Path.trans (η.app x (Path.refl x)) g = η.app y g
    rw [← η.natural, Path.trans_refl_left])))

/-- The family that replaces the trace of a path by the empty one satisfies the conditions of
`EnrichedNat`, and it doesn't commute with composition. -/
theorem forget_not_strict (a : A) :
    (∃ η : EnrichedNat a a, ∀ {y : A} (g : Path a y), η.app g = Path.mk [] g.toEq) ∧
      ¬ ∃ η : StrictNat a a, ∀ {y : A} (g : Path a y), η.app y g = Path.mk [] g.toEq := by
  refine ⟨⟨⟨fun g => Path.mk [] g.toEq, fun _ _ => QuotientPathInduction.rweqAny _ _,
    fun _ => QuotientPathInduction.rweqAny _ _⟩, fun _ => rfl⟩, ?_⟩
  rintro ⟨η, h⟩
  have h1 := η.natural (Path.refl a) (Path.ofEq (rfl : a = a))
  rw [h, h] at h1
  exact absurd (_root_.congrArg (fun p => p.steps.length) h1) (by simp [Path.ofEq, Path.trans])

end StrictYoneda

section StrictCenter

variable {A : Type u}

/-- A family of loops that commutes with every path, as paths with traces, is trivial if the type
has two elements: a trace that commutes with two different steps is empty. -/
noncomputable def strict_center {a b : A} (hab : a ≠ b) (α : ∀ x : A, Path x x)
    (hα : ∀ {x y : A} (p : Path x y), Path.trans p (α y) = Path.trans (α x) p) (x : A) :
    Path (α x) (Path.refl x) :=
  Path.stepChain (by
    have key : ∀ s : ComputationalPaths.Step A, s :: (α x).steps = (α x).steps ++ [s] := fun s =>
      _root_.congrArg Path.steps (hα (Path.mk [s] rfl : Path x x))
    have h : (α x).steps = [] := by
      cases h1 : (α x).steps with
      | nil => rfl
      | cons t l =>
          exfalso
          have h2 := key ⟨a, a, rfl⟩
          have h3 := key ⟨b, b, rfl⟩
          rw [h1, List.cons_append] at h2 h3
          have h4 := (List.cons.inj h2).1.trans (List.cons.inj h3).1.symm
          exact hab (_root_.congrArg ComputationalPaths.Step.src h4)
    cases h1 : α x with
    | mk steps proof =>
        rw [h1] at h
        cases h
        rfl)

end StrictCenter

section LocallyGroupoidal

variable {A : Type u}

/-- The reversed derivation, by symmetry of `RwEq`. -/
@[simp] noncomputable def twoCellInverse
    {a b : A} {p q : Path a b} (α : RwEq p q) : RwEq q p :=
  (pathHomGroupoid (A := A) a b).inv₂ α

theorem twoCellInverse_left_toEq
    {a b : A} {p q : Path a b} (α : RwEq p q) :
    rweq_toEq ((pathHomGroupoid (A := A) a b).vcomp₂ α (twoCellInverse (A := A) α)) =
      rweq_toEq ((pathHomGroupoid (A := A) a b).id₂ p) := by
  change
    rweq_toEq (RwEq.trans α (RwEq.symm α)) =
      rweq_toEq (RwEq.refl p)
  induction α with
  | refl _ =>
      rfl
  | step s =>
      cases step_toEq s
      rfl
  | symm h ih =>
      cases e : rweq_toEq h
      rfl
  | trans h₁ h₂ ih₁ ih₂ =>
      cases e₁ : rweq_toEq h₁
      cases e₂ : rweq_toEq h₂
      rfl

theorem twoCellInverse_right_toEq
    {a b : A} {p q : Path a b} (α : RwEq p q) :
    rweq_toEq ((pathHomGroupoid (A := A) a b).vcomp₂ (twoCellInverse (A := A) α) α) =
      rweq_toEq ((pathHomGroupoid (A := A) a b).id₂ q) := by
  change
    rweq_toEq (RwEq.trans (RwEq.symm α) α) =
      rweq_toEq (RwEq.refl q)
  induction α with
  | refl _ =>
      rfl
  | step s =>
      cases step_toEq s
      rfl
  | symm h ih =>
      cases e : rweq_toEq h
      rfl
  | trans h₁ h₂ ih₁ ih₂ =>
      cases e₁ : rweq_toEq h₁
      cases e₂ : rweq_toEq h₂
      rfl

/-- Each derivation has a reversed one, and the two composites have the same equations below them
as the reflexive derivations.  The derivations themselves aren't compared. -/
theorem locally_groupoidal
    {a b : A} {p q : Path a b} (α : RwEq p q) :
    ∃ β : RwEq q p,
      rweq_toEq ((pathHomGroupoid (A := A) a b).vcomp₂ α β) =
        rweq_toEq ((pathHomGroupoid (A := A) a b).id₂ p) ∧
      rweq_toEq ((pathHomGroupoid (A := A) a b).vcomp₂ β α) =
        rweq_toEq ((pathHomGroupoid (A := A) a b).id₂ q) := by
  refine ⟨twoCellInverse (A := A) α, ?_, ?_⟩
  · exact twoCellInverse_left_toEq (A := A) α
  · exact twoCellInverse_right_toEq (A := A) α

end LocallyGroupoidal

end Category
end ComputationalPaths
