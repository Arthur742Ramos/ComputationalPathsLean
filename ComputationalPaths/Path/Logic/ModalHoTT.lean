/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Choose

/-!
# Modalities on Types

A modality replaces a type by its reflection in a class of types, the modal ones.
This module has two modalities on Lean's types, which are sets, and compares
them: the truncation to at most one element and the open modality of a
proposition. It also has the cohesion of reflexive graphs over types, in which the
shape, flat and sharp modalities are different.

## Key Results

| Definition/Theorem              | Description                                    |
|--------------------------------|------------------------------------------------|
| `Modality`                     | Modality with its universal property           |
| `Modality.idempotent`          | The unit of a type `op A` is bijective         |
| `truncation`, `openModality`   | The two examples                               |
| `openModality_lex`, `truncation_not_lex` | Only the open one respects equality  |
| `ConnTruncFactorization`       | A surjection followed by an injection          |
| `factorization_unique`         | It is unique                                   |
| `shapeFlat`, `flatPoints`, `pointsSharp` | The adjunctions of cohesion          |
| `interval_shape`               | A space with two points and one piece          |

## References

- Shulman, "Brouwer's fixed-point theorem in real-cohesive HoTT"
- Rijke–Shulman–Spitters, "Modalities in homotopy type theory"
- Schreiber, "Differential cohomology in a cohesive ∞-topos"
-/

namespace ComputationalPaths
namespace Path
namespace Logic
namespace ModalHoTT

universe u

/-! ## Modalities -/

/-- A modality: every map to a modal type `op B` extends in exactly one way along the unit. -/
structure Modality where
  /-- The operation on types. -/
  op : Type u → Type u
  /-- The unit. -/
  eta : ∀ {A : Type u}, A → op A
  /-- The extension of a map. -/
  ext : ∀ {A B : Type u}, (A → op B) → op A → op B
  /-- It extends the map. -/
  ext_eta : ∀ {A B : Type u} (f : A → op B) (a : A), Path (ext f (eta a)) (f a)
  /-- It is the only extension. -/
  ext_unique : ∀ {A B : Type u} (f : A → op B) (g : op A → op B),
    (∀ a, g (eta a) = f a) → ∀ x, g x = ext f x

namespace Modality

variable (M : Modality.{u})

/-- A type is modal if its unit is bijective. -/
def IsModal (A : Type u) : Prop := Function.Bijective (M.eta : A → M.op A)

/-- The operation is idempotent: the types `op A` are modal. -/
theorem idempotent (A : Type u) : M.IsModal (M.op A) := by
  let r : M.op (M.op A) → M.op A := M.ext (fun x => x)
  have h1 : ∀ x, r (M.eta x) = x := fun x => (M.ext_eta _ x).toEq
  refine ⟨fun x y h => ?_, fun x => ⟨r x, ?_⟩⟩
  · rw [← h1 x, h, h1]
  · have h2 := M.ext_unique (A := M.op A) (B := M.op A) M.eta
      (fun x => M.eta (r x)) (fun a => by rw [h1])
    have h3 := M.ext_unique (A := M.op A) (B := M.op A) M.eta (fun x => x) (fun _ => rfl)
    exact (h2 x).trans (h3 x).symm

/-- The modality respects equality if points with equal images under the unit are equal up to
the modality.  The lex modalities do. -/
def RespectsEquality : Prop :=
  ∀ (A : Type u) (a b : A), M.eta a = M.eta b → Nonempty (M.op (ULift (PLift (a = b))))

end Modality

/-- The truncation: all elements are identified. -/
noncomputable def truncation : Modality.{u} where
  op := fun A => Quot (fun _ _ : A => True)
  eta := fun a => Quot.mk _ a
  ext := fun f => Quot.lift f (fun a b _ => by
    induction f a using Quot.ind
    induction f b using Quot.ind
    exact Quot.sound trivial)
  ext_eta := fun _ _ => Path.refl _
  ext_unique := fun f g h x => by
    induction x using Quot.ind
    exact h _

/-- The open modality of a proposition `U`: the functions from `U`. -/
noncomputable def openModality (U : Prop) : Modality.{u} where
  op := fun A => U → A
  eta := fun a _ => a
  ext := fun f x hU => f (x hU) hU
  ext_eta := fun _ _ => Path.refl _
  ext_unique := fun f g h x => funext (fun hU => by
    have h1 : x = fun _ => x hU := rfl
    rw [h1, h])

/-- The open modality respects equality. -/
theorem openModality_lex (U : Prop) : (openModality.{u} U).RespectsEquality :=
  fun _ _ _ h => ⟨fun hU => ⟨⟨congrFun h hU⟩⟩⟩

/-- The truncation doesn't: it identifies `true` and `false`, and the type of their equalities
has no elements. -/
theorem truncation_not_lex : ¬ truncation.{0}.RespectsEquality := by
  intro h
  obtain ⟨x⟩ := h Bool true false (Quot.sound trivial)
  have h1 : ∀ x : Quot (fun _ _ : ULift.{0} (PLift (true = false)) => True), False := by
    intro x
    induction x using Quot.ind with
    | mk a => exact Bool.noConfusion a.down.down
  exact h1 x

/-- The modal types of the truncation are those with exactly one element or none. -/
theorem truncation_modal_iff (A : Type u) : truncation.IsModal A ↔ ∀ a b : A, a = b := by
  constructor
  · exact fun h a b => h.1 (Quot.sound trivial)
  · exact fun h => ⟨fun a b _ => h a b, fun x => by
      induction x using Quot.ind with
      | mk a => exact ⟨a, rfl⟩⟩

/-! ## The factorization of the truncation -/

/-- A factorization of a function into a map with connected fibres and one with truncated fibres:
for the truncation, a surjection and an injection. -/
structure ConnTruncFactorization {A B : Type u} (f : A → B) where
  /-- The type in the middle. -/
  mid : Type u
  /-- The connected map. -/
  connMap : A → mid
  /-- The truncated map. -/
  truncMap : mid → B
  /-- Their composite. -/
  comm : ∀ a, Path (truncMap (connMap a)) (f a)
  /-- The fibres of the first map have elements. -/
  conn_part : ∀ m, ∃ a, connMap a = m
  /-- The fibres of the second map have at most one element. -/
  trunc_part : ∀ m m', truncMap m = truncMap m' → m = m'

/-- The factorization through the image. -/
noncomputable def imageFactorization {A B : Type u} (f : A → B) : ConnTruncFactorization f where
  mid := { b // ∃ a, f a = b }
  connMap := fun a => ⟨f a, a, rfl⟩
  truncMap := Subtype.val
  comm := fun _ => Path.refl _
  conn_part := fun ⟨_, a, h⟩ => ⟨a, Subtype.ext h⟩
  trunc_part := fun _ _ => Subtype.ext

/-- Two factorizations are equivalent, by exactly one map that respects the maps to the
codomain. -/
theorem factorization_unique {A B : Type u} {f : A → B} (X Y : ConnTruncFactorization f) :
    ∃! e : X.mid → Y.mid, (∀ m, Y.truncMap (e m) = X.truncMap m) ∧ Function.Bijective e ∧
      ∀ a, e (X.connMap a) = Y.connMap a := by
  have h : ∀ m, ∃ m', Y.truncMap m' = X.truncMap m := by
    intro m
    obtain ⟨a, rfl⟩ := X.conn_part m
    exact ⟨Y.connMap a, (Y.comm a).toEq.trans (X.comm a).toEq.symm⟩
  choose e he using h
  refine ⟨e, ⟨he, ⟨fun m m' h => ?_, fun y => ?_⟩, fun a => ?_⟩, ?_⟩
  · exact X.trunc_part _ _ (by rw [← he, ← he, h])
  · obtain ⟨a, rfl⟩ := Y.conn_part y
    exact ⟨X.connMap a, Y.trunc_part _ _ (by rw [he, (X.comm a).toEq, (Y.comm a).toEq])⟩
  · exact Y.trunc_part _ _ (by rw [he, (X.comm a).toEq, (Y.comm a).toEq])
  · rintro e' ⟨he', _⟩
    exact funext (fun m => Y.trunc_part _ _ ((he' m).trans (he m).symm))

/-! ## Cohesion -/

/-- A space: points with a reflexive relation of being close. -/
structure Space where
  /-- The points. -/
  pts : Type u
  /-- The relation. -/
  close : pts → pts → Prop
  /-- Every point is close to itself. -/
  close_refl : ∀ x, close x x

/-- A continuous map. -/
@[ext] structure ContMap (X Y : Space.{u}) where
  /-- The function of the points. -/
  toFun : X.pts → Y.pts
  /-- It respects the relation. -/
  map_close : ∀ {x x'}, X.close x x' → Y.close (toFun x) (toFun x')

/-- The discrete space: different points aren't close. -/
def discrete (S : Type u) : Space.{u} := ⟨S, fun x y => x = y, fun _ => rfl⟩

/-- The codiscrete space: all points are close. -/
def codiscrete (S : Type u) : Space.{u} := ⟨S, fun _ _ => True, fun _ => trivial⟩

/-- The pieces of a space. -/
def shape (X : Space.{u}) : Type u := Quot X.close

/-- The pieces are left adjoint to discrete spaces. -/
def shapeFlat (X : Space.{u}) (S : Type u) : (shape X → S) ≃ ContMap X (discrete S) where
  toFun := fun f => ⟨fun x => f (Quot.mk _ x), fun h => _root_.congrArg f (Quot.sound h)⟩
  invFun := fun g => Quot.lift g.toFun (fun _ _ h => g.map_close h)
  left_inv := fun f => funext (fun x => by
    induction x using Quot.ind
    rfl)
  right_inv := fun _ => rfl

/-- Discrete spaces are left adjoint to the points. -/
def flatPoints (S : Type u) (X : Space.{u}) : ContMap (discrete S) X ≃ (S → X.pts) where
  toFun := fun f => f.toFun
  invFun := fun g => ⟨g, fun {x x'} h => by
    have h' : x = x' := h
    subst h'
    exact X.close_refl _⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- The points are left adjoint to codiscrete spaces. -/
def pointsSharp (X : Space.{u}) (S : Type u) : ContMap X (codiscrete S) ≃ (X.pts → S) where
  toFun := fun f => f.toFun
  invFun := fun g => ⟨g, fun _ => trivial⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- The flat modality is left adjoint to the sharp one. -/
def flatSharp (X Y : Space.{u}) :
    ContMap (discrete X.pts) Y ≃ ContMap X (codiscrete Y.pts) :=
  (flatPoints X.pts Y).trans (pointsSharp X Y.pts).symm

/-- The interval: two points that are close. -/
def interval : Space.{0} := codiscrete Bool

/-- It has one piece and two points, and the discrete space of two points has two pieces.  So
the function of the points that is the identity isn't continuous from the interval to it. -/
theorem interval_shape :
    (∀ x y : shape interval, x = y) ∧ (∃ x y : interval.pts, x ≠ y) ∧
      (∃ x y : shape (discrete Bool), x ≠ y) ∧
      ¬ ∃ f : ContMap interval (discrete Bool), ∀ x, f.toFun x = x := by
  refine ⟨fun x y => ?_, ⟨true, false, fun h => Bool.noConfusion h⟩,
    ⟨Quot.mk _ true, Quot.mk _ false, fun h => ?_⟩,
    ?_⟩
  · induction x using Quot.ind
    induction y using Quot.ind
    exact Quot.sound trivial
  · exact Bool.noConfusion (_root_.congrArg
      ((shapeFlat (discrete Bool) Bool).symm ⟨fun x => x, fun h => h⟩) h : true = false)
  · rintro ⟨f, h⟩
    have h1 : f.toFun true = f.toFun false := f.map_close trivial
    exact Bool.noConfusion ((h true).symm.trans (h1.trans (h false)) : true = false)

end ModalHoTT
end Logic
end Path
end ComputationalPaths
