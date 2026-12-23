import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.OmegaGroupoid
import ComputationalPaths.Path.Rewrite.PathNormalizationDecision
import ComputationalPaths.Path.Rewrite.Quot
import ComputationalPaths.Path.Rewrite.TraceCollapse
namespace ComputationalPaths
namespace Comparison

open ComputationalPaths
open ComputationalPaths.Path
open ComputationalPaths.Path.OmegaGroupoid

universe u v

/-! ## (1) HoTT identity type interface (axiomatic style) -/

abbrev HoTTId {A : Type u} (a b : A) : Prop := a = b

noncomputable def hottJ {A : Type u} {a : A}
    (C : (b : A) → HoTTId a b → Sort v)
    (crefl : C a rfl) {b : A} (p : HoTTId a b) : C b p := by
  cases p
  exact crefl

@[simp] theorem hottJ_refl {A : Type u} {a : A}
    (C : (b : A) → HoTTId a b → Sort v) (crefl : C a rfl) :
    hottJ C crefl rfl = crefl := rfl

noncomputable def hottTransport {A : Type u} (B : A → Sort v) {a b : A}
    (p : HoTTId a b) (x : B a) : B b :=
  Eq.recOn p x

@[simp] theorem hottTransport_refl {A : Type u} (B : A → Sort v)
    {a : A} (x : B a) :
    hottTransport B (p := (rfl : HoTTId a a)) x = x := rfl

noncomputable def hottApd {A : Type u} {B : A → Sort v}
    (f : (x : A) → B x) {a b : A} (p : HoTTId a b) :
    hottTransport B p (f a) = f b := by
  cases p
  rfl

/-! ## (2) ComputationalPaths interface: Path.trans / Path.symm / Step / RwEq -/

abbrev CompPathId {A : Type u} (a b : A) : Type u := Path a b
abbrev CompPathStep {A : Type u} {a b : A} (p q : Path a b) : Type (u + 1) :=
  ComputationalPaths.Path.Step p q

abbrev CompPathRwEq {A : Type u} {a b : A} (p q : Path a b) : Type (u + 1) := RwEq p q

@[simp] noncomputable def compPathTrans {A : Type u} {a b c : A}
    (p : Path a b) (q : Path b c) : Path a c :=
  Path.trans p q

@[simp] noncomputable def compPathSymm {A : Type u} {a b : A}
    (p : Path a b) : Path b a :=
  Path.symm p

@[simp] noncomputable def compPathTrace {A : Type u} {a b : A}
    (p : Path a b) : List (ComputationalPaths.Step A) :=
  p.steps

noncomputable def compPathAssocRwEq {A : Type u} {a b c d : A}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    CompPathRwEq (compPathTrans (compPathTrans p q) r)
      (compPathTrans p (compPathTrans q r)) :=
  RwEq.step (Step.trans_assoc p q r)

/-! ## (3) Every HoTT identity gives a CompPath -/

@[simp] noncomputable def compPathOfHoTTId {A : Type u} {a b : A}
    (p : HoTTId a b) : Path a b :=
  Path.mk [] p

@[simp] theorem compPathOfHoTTId_steps {A : Type u} {a b : A}
    (p : HoTTId a b) :
    (compPathOfHoTTId p).steps = [] := rfl

@[simp] theorem compPathOfHoTTId_toEq {A : Type u} {a b : A}
    (p : HoTTId a b) :
    (compPathOfHoTTId p).toEq = p := rfl

noncomputable def compPathOfHoTTId_right_unit_rw
    {A : Type u} {a b : A} (p : HoTTId a b) :
    RwEq (Path.trans (compPathOfHoTTId p) (Path.refl b))
      (compPathOfHoTTId p) :=
  RwEq.step (Step.trans_refl_right (compPathOfHoTTId p))

/-! ## (4) What ComputationalPaths has beyond HoTT's primitive identity interface -/

noncomputable def tracedLoop {A : Type u} (a : A) : Path a a :=
  Path.stepChain (rfl : a = a)

theorem tracedLoop_has_explicit_step {A : Type u} (a : A) :
    (compPathTrace (tracedLoop a)).length = 1 := by
  simp [compPathTrace, tracedLoop, Path.stepChain]

noncomputable def decidablePathEqViaNormalForms {A : Type u} {a b : A}
    (p q : Path a b) :
    Decidable
      (Path.normalize (A := A) (a := a) (b := b) p =
        Path.normalize (A := A) (a := a) (b := b) q) :=
  ComputationalPaths.Path.Rewrite.normalize_decidable (A := A) (a := a) (b := b) p q

noncomputable def decidableRwEqViaNormalization {A : Type u} {a b : A}
    (p q : Path a b) : Decidable (RwEqProp p q) :=
  ComputationalPaths.Path.Rewrite.rweq_decidable (A := A) (a := a) (b := b) p q

noncomputable def rewritingTheoryAssocWitness {A : Type u} {a b c d : A}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    RwEq (Path.trans (Path.trans p q) r)
      (Path.trans p (Path.trans q r)) :=
  RwEq.step (Step.trans_assoc p q r)

/-! ## (5) HoTT-only primitives vs ComputationalPaths rewrite infrastructure -/

/-- Three types, with the names of features that HoTT has and this library does not.

The fields are arbitrary types without conditions, so this record states nothing about
univalence, higher inductive types or identity types, and every `A` has one
(`hottOnlyPrimitives_nonempty`).  For a statement about univalence see
`UnivalenceAnalog.lean`: `full_univalence_fails` proves that its analogue for
computational paths is false. -/
structure HoTTOnlyPrimitives (A : Type u) where
  univalence : Type (u + 1)
  higherInductiveTypes : Type (u + 1)
  nonTruncatedIdentity : {a b : A} → HoTTId a b → Type (u + 1)

/-- The record `HoTTOnlyPrimitives` can always be filled, with one-element types. -/
theorem hottOnlyPrimitives_nonempty (A : Type u) : Nonempty (HoTTOnlyPrimitives A) :=
  ⟨⟨PUnit, PUnit, fun _ => PUnit⟩⟩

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

noncomputable def compPathsStrengths (A : Type u) : CompPathsStrengths A where
  explicitTrace := fun p => p.steps
  decidableNormalFormEq := fun p q => decidablePathEqViaNormalForms (A := A) p q
  rewritingTheory := fun p q r => rewritingTheoryAssocWitness p q r

theorem compPathsStrengths_trace_is_explicit {A : Type u} {a b : A}
    (p : Path a b) :
    (compPathsStrengths A).explicitTrace p = p.steps := rfl

/-! ## (6) `PathRwQuot` as a quotient of the paths between two points

`IsOneTruncation` records a map out of the paths that respects `RwEq`.  This is weaker
than being a truncation, since it has no universal property.  `IsRwEqQuotient` states the
universal property, and `pathRwQuot_isRwEqQuotient` proves it for `PathRwQuot`.

The quotient has at most one element (`pathRwQuot_eq`), because `RwEq` relates all paths
with the same endpoints.  So it is a proposition, equivalent to `a = b`, and does not
carry the information that the 1-truncation of a type carries in HoTT.
-/

abbrev Derivation2 {A : Type u} {a b : A} (p q : Path a b) : Type (u+2) :=
  OmegaGroupoid.Derivation₂ p q

abbrev Derivation3 {A : Type u} {a b : A} {p q : Path a b}
    (d₁ d₂ : OmegaGroupoid.Derivation₂ p q) : Type (u+2) :=
  OmegaGroupoid.Derivation₃ d₁ d₂

/-- A map from the paths between `a` and `b` to `PathRwQuot A a b` that respects `RwEq`,
together with the contractibility of the derivations between derivations.

Despite its name, this does not say that `PathRwQuot` is a 1-truncation.  It has no
universal property, and every pair of points has exactly one such structure
(`isOneTruncation_subsingleton`), since `PathRwQuot A a b` has at most one element.  The
universal property is `IsRwEqQuotient`. -/
structure IsOneTruncation (A : Type u) (a b : A) where
  proj : Path a b → PathRwQuot A a b
  proj_respects_rweq : ∀ {p q : Path a b}, RwEq p q → proj p = proj q
  level3_contractible :
    ∀ {p q : Path a b} (d₁ d₂ : Derivation2 p q), Nonempty (Derivation3 d₁ d₂)

@[simp] noncomputable def toPathRwQuot {A : Type u} {a b : A}
    (p : Path a b) : PathRwQuot A a b :=
  Quot.mk _ p

theorem toPathRwQuot_respects_rweq {A : Type u} {a b : A}
    {p q : Path a b} (h : RwEq p q) :
    toPathRwQuot p = toPathRwQuot q := by
  exact Quot.sound (rweqProp_of_rweq h)

/-- The quotient map as an `IsOneTruncation`; see there for what this does and does not
say. -/
noncomputable def pathRwQuotOneTruncationData {A : Type u} (a b : A) :
    IsOneTruncation A a b where
  proj := toPathRwQuot
  proj_respects_rweq := by
    intro p q h
    exact toPathRwQuot_respects_rweq h
  level3_contractible := by
    intro p q d₁ d₂
    exact ⟨OmegaGroupoid.contractibility₃ d₁ d₂⟩

/-- Another name for `pathRwQuotOneTruncationData`. -/
noncomputable def pathRwQuot_is_one_truncation {A : Type u} (a b : A) :
    IsOneTruncation A a b :=
  pathRwQuotOneTruncationData (A := A) a b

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

/-- There is only one `IsOneTruncation A a b`, so it carries no information. -/
theorem isOneTruncation_subsingleton {A : Type u} (a b : A) :
    Subsingleton (IsOneTruncation A a b) := by
  refine ⟨?_⟩
  rintro ⟨f, _, _⟩ ⟨g, _, _⟩
  obtain rfl : f = g := funext fun p => pathRwQuot_eq (f p) (g p)
  rfl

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
