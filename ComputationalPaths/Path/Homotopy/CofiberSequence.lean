/- 
# Cofiber Sequences for Computational Paths

This module defines mapping cones (cofibers) using computational pushouts and
packages the Puppe sequence `A → B → Cofiber f → ΣA`. We prove that it is exact as
a sequence of pointed sets at `B` and at `Cofiber f`: the image of each map is the
preimage of the basepoint under the next one.  Exactness at `Cofiber f` has content only
for empty `A`: if `A` has a point, `ΣA` has one element and `B → Cofiber f` is surjective.

## Key Results

- `MappingCone` / `Cofiber`: the cofiber of `f : A → B`
- `cofiberToSuspension`: canonical map `Cofiber f → ΣA`
- `puppeSequence`: the Puppe sequence data
- `cofiberSequence_exact`: composite maps are null
- `cofiberInclusion_eq_basepoint_iff`: exactness at `B`
- `cofiberToSuspension_eq_north_iff`: exactness at `Cofiber f`

## References

- HoTT Book, Chapter 8 (cofiber sequences and Puppe constructions)
- Computational paths pushout constructions
-/

import ComputationalPaths.Path.CompPath.PushoutCompPath
import ComputationalPaths.Path.Homotopy.SuspensionLoop

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace CofiberSequence

open CompPath
open SuspensionLoop

universe u

variable {A B : Type u}

/-! ## Mapping Cone (Cofiber) -/

/-- The mapping cone (cofiber) of `f : A → B` as a pushout of `B` and `1` along `A`. -/
noncomputable def MappingCone (f : A → B) : Type u :=
  Pushout B PUnit' A f (fun _ => PUnit'.unit)

/-- Alias for the mapping cone. -/
abbrev Cofiber (f : A → B) : Type u := MappingCone f

namespace Cofiber

variable (f : A → B)

/-- Inclusion of `B` into the cofiber. -/
noncomputable def inl (b : B) : Cofiber f :=
  Pushout.inl (A := B) (B := PUnit') (C := A) (f := f) (g := fun _ => PUnit'.unit) b

/-- The basepoint of the cofiber (the cone point). -/
noncomputable def basepoint : Cofiber f :=
  Pushout.inr (A := B) (B := PUnit') (C := A) (f := f) (g := fun _ => PUnit'.unit) PUnit'.unit

/-- The gluing path identifying `f a` with the cone point. -/
noncomputable def glue (a : A) :
    Path (inl (f := f) (f a)) (basepoint (f := f)) :=
  Pushout.glue (A := B) (B := PUnit') (C := A) (f := f) (g := fun _ => PUnit'.unit) a

end Cofiber

/-! ## Puppe sequence maps -/

/-- Canonical map `B → Cofiber f`. -/
noncomputable def cofiberInclusion (f : A → B) : B → Cofiber f :=
  Cofiber.inl (f := f)

/-- Canonical map `Cofiber f → ΣA`, sending `B` to north and the cone point to south. -/
noncomputable def cofiberToSuspension (f : A → B) : Cofiber f → Suspension A :=
  Quot.lift
    (fun s =>
      match s with
      | Sum.inl _ => Suspension.north (X := A)
      | Sum.inr _ => Suspension.south (X := A))
    (by
      intro x y h
      cases h with
      | glue a =>
          exact
            Quot.sound
              (PushoutCompPathRel.glue
                (A := PUnit') (B := PUnit') (C := A)
                (f := fun _ => PUnit'.unit) (g := fun _ => PUnit'.unit) a))

/-- The Puppe sequence data for a map `f : A → B`. -/
structure PuppeSequence (A B : Type u) (f : A → B) where
  /-- The inclusion `B → Cofiber f`. -/
  toCofiber : B → Cofiber f
  /-- The connecting map `Cofiber f → ΣA`. -/
  toSuspension : Cofiber f → Suspension A

/-- The Puppe sequence `A → B → Cofiber f → ΣA`. -/
noncomputable def puppeSequence (f : A → B) : PuppeSequence A B f where
  toCofiber := cofiberInclusion (A := A) (B := B) f
  toSuspension := cofiberToSuspension (A := A) (B := B) f

/-! ## Exactness (composite is trivial) -/

/-- The composites in the cofiber sequence are null.  This is only the inclusion of
images in kernels; the other inclusions are `cofiberInclusion_eq_basepoint_iff` and
`cofiberToSuspension_eq_north_iff`. -/
structure CofiberSequenceExact (A B : Type u) (f : A → B) where
  /-- The composite `A → B → Cofiber f` is null via the glue paths. -/
  exact_left :
    ∀ a,
      Path
        (cofiberInclusion (A := A) (B := B) f (f a))
        (Cofiber.basepoint (A := A) (B := B) (f := f))
  /-- The composite `B → Cofiber f → ΣA` is the constant map to north. -/
  exact_right :
    ∀ b,
      Path
        (cofiberToSuspension (A := A) (B := B) f
          (cofiberInclusion (A := A) (B := B) f b))
        (Suspension.north (X := A))

/-- The composites in the cofiber sequence attached to `f` are null. -/
noncomputable def cofiberSequence_exact (f : A → B) : CofiberSequenceExact A B f := by
  refine { exact_left := ?_, exact_right := ?_ }
  · intro a
    exact Cofiber.glue (A := A) (B := B) (f := f) a
  · intro b
    change Path (Suspension.north (X := A)) (Suspension.north (X := A))
    exact Path.refl _

/-- Predicate on the cofiber that marks the image of `f` in `B` and the cone point. -/
private def coneCode (f : A → B) : Cofiber f → Prop :=
  Quot.lift
    (fun s =>
      match s with
      | Sum.inl b => ∃ a, f a = b
      | Sum.inr _ => True)
    (by
      intro x y h
      cases h with
      | glue a => exact propext ⟨fun _ => True.intro, fun _ => ⟨a, rfl⟩⟩)

/-- **Exactness at `B`**: a point of `B` goes to the cone point exactly when it lies
in the image of `f`. -/
theorem cofiberInclusion_eq_basepoint_iff (f : A → B) (b : B) :
    cofiberInclusion f b = Cofiber.basepoint (f := f) ↔ ∃ a, f a = b := by
  constructor
  · intro h
    have h' : coneCode f (cofiberInclusion f b) = coneCode f (Cofiber.basepoint (f := f)) :=
      _root_.congrArg (coneCode f) h
    exact _root_.cast h'.symm True.intro
  · rintro ⟨a, rfl⟩
    exact (Cofiber.glue (f := f) a).toEq

/-- Predicate on the suspension: the south pole lies over north only if `A` has a point. -/
private def poleCode (A : Type u) : Suspension A → Prop :=
  Quot.lift
    (fun s =>
      match s with
      | Sum.inl _ => True
      | Sum.inr _ => Nonempty A)
    (by
      intro x y h
      cases h with
      | glue a => exact propext ⟨fun _ => ⟨a⟩, fun _ => True.intro⟩)

/-- **Exactness at `Cofiber f`**: a point of the cofiber goes to the north pole exactly
when it comes from `B`.  If `A` has a point, both sides hold for every `x`: the cone point is
`f a`, and the poles of `ΣA` are equal.  If `A` is empty, the cone point does not come from
`B`, and the poles differ. -/
theorem cofiberToSuspension_eq_north_iff (f : A → B) (x : Cofiber f) :
    cofiberToSuspension f x = Suspension.north (X := A) ↔
      ∃ b, cofiberInclusion f b = x := by
  constructor
  · intro h
    induction x using Quot.ind with
    | _ s =>
      cases s with
      | inl b => exact ⟨b, rfl⟩
      | inr s =>
          have h' : poleCode A (Suspension.south (X := A)) = poleCode A (Suspension.north (X := A)) :=
            _root_.congrArg (poleCode A) h
          obtain ⟨a⟩ : Nonempty A := _root_.cast h'.symm True.intro
          cases s
          exact ⟨f a, (Cofiber.glue (f := f) a).toEq⟩
  · rintro ⟨b, rfl⟩
    rfl

/-! ## Basic path theorem layer

The groupoid laws on raw paths.  The unit laws, associativity and the laws for `symm`
hold as equations.  The inverse law does not: `path_trans_symm_shape` says when it does.
-/

/-- Left unit law. -/
theorem path_refl_1 {A : Type _} {a b : A} (p : Path a b) :
    Path.trans (Path.refl a) p = p :=
  Path.trans_refl_left p

/-- Right unit law. -/
theorem path_refl_2 {A : Type _} {a b : A} (p : Path a b) :
    Path.trans p (Path.refl b) = p :=
  Path.trans_refl_right p

/-- The reflexive path is its own reverse. -/
theorem path_symm_refl {A : Type _} (a : A) :
    Path.symm (Path.refl a) = Path.refl a :=
  Path.symm_refl a

/-- The inverse law for the reflexive path. -/
theorem path_trans_refl {A : Type _} (a : A) :
    Path.trans (Path.refl a) (Path.symm (Path.refl a)) = Path.refl a := by
  simp

/-- Associativity. -/
theorem path_trans_assoc_shape {A : Type _} {a b c d : A}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    Path.trans (Path.trans p q) r = Path.trans p (Path.trans q r) :=
  Path.trans_assoc p q r

/-- Reversal is contravariant. -/
theorem path_symm_trans_shape {A : Type _} {a b c : A} (p : Path a b) (q : Path b c) :
    Path.symm (Path.trans p q) = Path.trans (Path.symm q) (Path.symm p) :=
  Path.symm_trans p q

/-- The inverse law holds as an equation only for a path with an empty trace.  For
other paths it holds up to `RwEq` (`rweq_cmpA_inv_left`). -/
theorem path_trans_symm_shape {A : Type _} {a b : A} (p : Path a b) :
    Path.trans (Path.symm p) p = Path.refl b ↔ p.steps = [] := by
  cases p with
  | mk s h =>
      cases h
      constructor
      · intro e
        have e' := _root_.congrArg Path.steps e
        simp only [Path.trans, Path.symm, Path.refl, List.append_eq_nil_iff] at e'
        exact e'.2
      · intro e
        have e' : s = [] := e
        subst e'
        rfl

/-- Reversing twice gives the path back. -/
theorem path_double_symm_refl {A : Type _} {a b : A} (p : Path a b) :
    Path.symm (Path.symm p) = p :=
  Path.symm_symm p

end CofiberSequence
end Homotopy
end Path
end ComputationalPaths
