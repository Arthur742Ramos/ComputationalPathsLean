import ComputationalPaths.Path.Homotopy.ThomSpectra
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Logic.IsEmpty.Defs

/-!
# Thom spectra path infrastructure

This module records levelwise maps between Thom spectra together with basepoint
coherence in computational paths, and exposes explicit rewrite witnesses for
unit, associativity, and cancellation.

The maps form a category, and an equivalence has an inverse on every element of every
level (`ThomSpectrumEquivalence`). The condition for the base points alone says nothing,
because there are maps in both directions between any two spectra
(`exists_basepoint_inverse`). Two spectra with different numbers of elements are not
equivalent (`not_equivalent`).

The structure maps aren't part of the definition of a map, because they carry no
information here: a suspension in this library is a quotient with a single element, so
every structure map is constant (`structureMap_eq_base`).
-/

namespace ComputationalPaths
namespace Cobordism

open ComputationalPaths.Path
open ComputationalPaths.Path.Homotopy
open Homotopy.ThomSpectra

universe u

/-- The carrier at level `n` of a Thom spectrum. -/
abbrev ThomLevel (E : ThomSpectrumMO) (n : Nat) : Type u :=
  (E.spectrum.level n).carrier

/-- The canonical basepoint at level `n` of a Thom spectrum. -/
abbrev thomBase (E : ThomSpectrumMO) (n : Nat) : ThomLevel E n :=
  (E.spectrum.level n).pt

/-- Levelwise map between Thom spectra with basepoint coherence in `Path`. -/
structure ThomSpectrumMap (E F : ThomSpectrumMO) where
  mapLevel : (n : Nat) → ThomLevel E n → ThomLevel F n
  map_base : (n : Nat) → Path (mapLevel n (thomBase E n)) (thomBase F n)

namespace ThomSpectrumMap

variable {E F G H : ThomSpectrumMO}

/-- Identity Thom spectrum map. -/
noncomputable def id (E : ThomSpectrumMO) : ThomSpectrumMap E E where
  mapLevel := fun _ x => x
  map_base := fun n => Path.refl (thomBase E n)

/-- Composition of Thom spectrum maps. -/
noncomputable def comp (g : ThomSpectrumMap F G) (f : ThomSpectrumMap E F) : ThomSpectrumMap E G where
  mapLevel := fun n x => g.mapLevel n (f.mapLevel n x)
  map_base := fun n =>
    Path.trans (Path.congrArg (g.mapLevel n) (f.map_base n)) (g.map_base n)

/-- Left unit insertion on a basepoint coherence path is a primitive rewrite. -/
noncomputable def map_base_refl_left_step (f : ThomSpectrumMap E F) (n : Nat) :
    Path.Step
      (Path.trans (Path.refl (f.mapLevel n (thomBase E n))) (f.map_base n))
      (f.map_base n) :=
  Path.Step.trans_refl_left (f.map_base n)

/-- Right unit insertion on a basepoint coherence path is a primitive rewrite. -/
noncomputable def map_base_refl_right_step (f : ThomSpectrumMap E F) (n : Nat) :
    Path.Step
      (Path.trans (f.map_base n) (Path.refl (thomBase F n)))
      (f.map_base n) :=
  Path.Step.trans_refl_right (f.map_base n)

/-- Left-associated threefold basepoint coherence composite. -/
noncomputable def compBaseLeft (h : ThomSpectrumMap G H) (g : ThomSpectrumMap F G)
    (f : ThomSpectrumMap E F) (n : Nat) :
    Path (h.mapLevel n (g.mapLevel n (f.mapLevel n (thomBase E n)))) (thomBase H n) :=
  Path.trans
    (Path.trans
      (Path.congrArg (h.mapLevel n) (Path.congrArg (g.mapLevel n) (f.map_base n)))
      (Path.congrArg (h.mapLevel n) (g.map_base n)))
    (h.map_base n)

/-- Right-associated threefold basepoint coherence composite. -/
noncomputable def compBaseRight (h : ThomSpectrumMap G H) (g : ThomSpectrumMap F G)
    (f : ThomSpectrumMap E F) (n : Nat) :
    Path (h.mapLevel n (g.mapLevel n (f.mapLevel n (thomBase E n)))) (thomBase H n) :=
  Path.trans
    (Path.congrArg (h.mapLevel n) (Path.congrArg (g.mapLevel n) (f.map_base n)))
    (Path.trans
      (Path.congrArg (h.mapLevel n) (g.map_base n))
      (h.map_base n))

/-- Associativity on threefold basepoint coherence composites is a primitive rewrite. -/
noncomputable def comp_base_assoc_step (h : ThomSpectrumMap G H) (g : ThomSpectrumMap F G)
    (f : ThomSpectrumMap E F) (n : Nat) :
    Path.Step
      (compBaseLeft h g f n)
      (compBaseRight h g f n) := by
  simpa [compBaseLeft, compBaseRight] using
    (Path.Step.trans_assoc
      (Path.congrArg (h.mapLevel n) (Path.congrArg (g.mapLevel n) (f.map_base n)))
      (Path.congrArg (h.mapLevel n) (g.map_base n))
      (h.map_base n))

/-- Associativity coherence for basepoint composites as rewrite equivalence. -/
noncomputable def comp_base_assoc_rweq (h : ThomSpectrumMap G H) (g : ThomSpectrumMap F G)
    (f : ThomSpectrumMap E F) (n : Nat) :
    RwEq (compBaseLeft h g f n) (compBaseRight h g f n) :=
  rweq_of_step (comp_base_assoc_step h g f n)

/-- Two maps with the same functions and the same base point paths are equal. -/
theorem ext {f g : ThomSpectrumMap E F} (h : f.mapLevel = g.mapLevel)
    (h' : ∀ n, (f.map_base n).steps = (g.map_base n).steps) : f = g := by
  obtain ⟨f, p⟩ := f
  obtain ⟨g, q⟩ := g
  cases h
  have h1 : p = q := funext fun n => by
    have h2 := h' n
    cases h3 : p n
    cases h4 : q n
    simp only [h3, h4] at h2
    cases h2
    rfl
  rw [h1]

/-- The identity is a left unit. -/
noncomputable def id_comp (f : ThomSpectrumMap E F) : Path (comp (id F) f) f :=
  Path.stepChain (ext rfl fun n => by
    show (Path.trans (Path.congrArg (fun x => x) (f.map_base n)) (Path.refl _)).steps = _
    rw [Path.trans_refl_right, Path.congrArg_id])

/-- The identity is a right unit. -/
noncomputable def comp_id (f : ThomSpectrumMap E F) : Path (comp f (id E)) f :=
  Path.stepChain (ext rfl fun n => by
    show (Path.trans (Path.congrArg (f.mapLevel n) (Path.refl _)) (f.map_base n)).steps = _
    rfl)

/-- Composition is associative. -/
noncomputable def comp_assoc (h : ThomSpectrumMap G H) (g : ThomSpectrumMap F G)
    (f : ThomSpectrumMap E F) : Path (comp (comp h g) f) (comp h (comp g f)) :=
  Path.stepChain (ext rfl fun n => by
    show (Path.trans (Path.congrArg (fun x => h.mapLevel n (g.mapLevel n x)) (f.map_base n))
        (Path.trans (Path.congrArg (h.mapLevel n) (g.map_base n)) (h.map_base n))).steps =
      (Path.trans (Path.congrArg (h.mapLevel n)
        (Path.trans (Path.congrArg (g.mapLevel n) (f.map_base n)) (g.map_base n)))
          (h.map_base n)).steps
    rw [Path.congrArg_trans, Path.trans_assoc, Path.congrArg_comp])

/-- The map that sends everything to the base points. -/
noncomputable def zero (E F : ThomSpectrumMO) : ThomSpectrumMap E F where
  mapLevel := fun n _ => thomBase F n
  map_base := fun n => Path.refl (thomBase F n)

end ThomSpectrumMap

/-- Every structure map is constant: the suspension of a pointed type has one element, because
its two poles are equal and every element is one of them. -/
theorem structureMap_eq_base (E : ThomSpectrumMO.{u}) (n : Nat)
    (x : (SuspensionLoop.suspPointed (ThomLevel E n)).carrier) :
    (E.spectrum.structureMap n).toFun x = thomBase E (n + 1) := by
  have h : ∀ y : (SuspensionLoop.suspPointed (ThomLevel E n)).carrier,
      y = (SuspensionLoop.suspPointed (ThomLevel E n)).pt := by
    intro y
    induction y using Quot.ind with
    | mk y =>
        rcases y with ⟨⟩ | ⟨⟩
        · rfl
        · exact (CompPath.SuspensionCompPath.merid (thomBase E n)).toEq.symm
  rw [h x]
  exact (E.spectrum.structureMap n).map_pt

/-- Maps in both directions that are inverse at the base points exist for any two spectra. -/
theorem exists_basepoint_inverse (E F : ThomSpectrumMO) :
    ∃ (f : ThomSpectrumMap E F) (g : ThomSpectrumMap F E), ∀ n,
      g.mapLevel n (f.mapLevel n (thomBase E n)) = thomBase E n ∧
        f.mapLevel n (g.mapLevel n (thomBase F n)) = thomBase F n :=
  ⟨ThomSpectrumMap.zero E F, ThomSpectrumMap.zero F E, fun _ => ⟨rfl, rfl⟩⟩

/-- An equivalence of Thom spectra: two maps that are inverse on every element of every level. -/
structure ThomSpectrumEquivalence (E F : ThomSpectrumMO) where
  /-- The map. -/
  toMap : ThomSpectrumMap E F
  /-- The inverse. -/
  invMap : ThomSpectrumMap F E
  /-- The inverse is a left inverse. -/
  leftInv : ∀ n x, Path (invMap.mapLevel n (toMap.mapLevel n x)) x
  /-- The inverse is a right inverse. -/
  rightInv : ∀ n y, Path (toMap.mapLevel n (invMap.mapLevel n y)) y

namespace ThomSpectrumEquivalence

variable {E F G : ThomSpectrumMO}

/-- The composite in one direction fixes the base points. -/
noncomputable def leftBase (e : ThomSpectrumEquivalence E F) (n : Nat) :
    Path (e.invMap.mapLevel n (e.toMap.mapLevel n (thomBase E n))) (thomBase E n) :=
  e.leftInv n (thomBase E n)

/-- The composite in the other direction fixes the base points. -/
noncomputable def rightBase (e : ThomSpectrumEquivalence E F) (n : Nat) :
    Path (e.toMap.mapLevel n (e.invMap.mapLevel n (thomBase F n))) (thomBase F n) :=
  e.rightInv n (thomBase F n)

/-- Left inverse cancellation in rewrite-equivalence form. -/
noncomputable def left_cancel_rweq (e : ThomSpectrumEquivalence E F) (n : Nat) :
    RwEq (Path.trans (Path.symm (e.leftBase n)) (e.leftBase n))
      (Path.refl (thomBase E n)) :=
  rweq_of_step (Path.Step.symm_trans (e.leftBase n))

/-- Right inverse cancellation in rewrite-equivalence form. -/
noncomputable def right_cancel_rweq (e : ThomSpectrumEquivalence E F) (n : Nat) :
    RwEq (Path.trans (Path.symm (e.rightBase n)) (e.rightBase n))
      (Path.refl (thomBase F n)) :=
  rweq_of_step (Path.Step.symm_trans (e.rightBase n))

/-- Reflexive Thom spectrum equivalence. -/
noncomputable def refl (E : ThomSpectrumMO) : ThomSpectrumEquivalence E E where
  toMap := ThomSpectrumMap.id E
  invMap := ThomSpectrumMap.id E
  leftInv := fun _ x => Path.refl x
  rightInv := fun _ x => Path.refl x

/-- The inverse equivalence. -/
noncomputable def symm (e : ThomSpectrumEquivalence E F) : ThomSpectrumEquivalence F E where
  toMap := e.invMap
  invMap := e.toMap
  leftInv := e.rightInv
  rightInv := e.leftInv

/-- The composite of two equivalences. -/
noncomputable def trans (e : ThomSpectrumEquivalence E F) (e' : ThomSpectrumEquivalence F G) :
    ThomSpectrumEquivalence E G where
  toMap := ThomSpectrumMap.comp e'.toMap e.toMap
  invMap := ThomSpectrumMap.comp e.invMap e'.invMap
  leftInv := fun n x =>
    Path.trans (Path.congrArg (e.invMap.mapLevel n) (e'.leftInv n _)) (e.leftInv n x)
  rightInv := fun n y =>
    Path.trans (Path.congrArg (e'.toMap.mapLevel n) (e.rightInv n _)) (e'.rightInv n y)

/-- An equivalence is injective on every level. -/
theorem toMap_injective (e : ThomSpectrumEquivalence E F) (n : Nat) {x y : ThomLevel E n}
    (h : e.toMap.mapLevel n x = e.toMap.mapLevel n y) : x = y :=
  (e.leftInv n x).toEq.symm.trans
    ((_root_.congrArg (e.invMap.mapLevel n) h).trans (e.leftInv n y).toEq)

end ThomSpectrumEquivalence

/-- The Thom spectrum of the trivial bundles over the elements of `X` other than the base
point, with the discrete topology.  Its level zero has the elements of `X`
(`constantThomZero`).  At level `n` the points other than the base point also have `n` real
coordinates, those of the fibre, because the levels are Thom spaces of bundles of rank `n`. -/
noncomputable def constantThom (X : SuspensionLoop.Pointed.{u}) : ThomSpectrumMO.{u} :=
  letI : TopologicalSpace { x : X.carrier // x ≠ X.pt } := ⊥
  (CobordismTheory.trivialThomSpectrum { x : X.carrier // x ≠ X.pt }).toThomSpectrumMO

/-- The element of `X` at each element of level zero. -/
noncomputable def constantThomZero (X : SuspensionLoop.Pointed.{u}) :
    ThomLevel (constantThom X) 0 → X.carrier
  | none => X.pt
  | some e => e.base.1

/-- Level zero of `constantThom X` is `X`. -/
theorem constantThomZero_bijective (X : SuspensionLoop.Pointed.{u}) :
    Function.Bijective (constantThomZero X) ∧
      constantThomZero X (thomBase (constantThom X) 0) = X.pt := by
  refine ⟨⟨?_, fun x => ?_⟩, rfl⟩
  · rintro (_ | ⟨⟨x, hx⟩, ⟨v⟩⟩) (_ | ⟨⟨y, hy⟩, ⟨w⟩⟩) h
    · rfl
    · exact absurd (show X.pt = y from h).symm hy
    · exact absurd (show x = X.pt from h) hx
    · obtain rfl : x = y := h
      obtain rfl : v = w := funext fun i => i.elim0
      rfl
  · by_cases hx : x = X.pt
    · exact ⟨none, hx.symm⟩
    · exact ⟨some ⟨⟨x, hx⟩, ⟨fun i => i.elim0⟩⟩, rfl⟩

/-- The spectra of a type with two elements and of a type with one element aren't
equivalent. -/
theorem not_equivalent :
    IsEmpty (ThomSpectrumEquivalence (constantThom ⟨Bool, true⟩) (constantThom ⟨Unit, ()⟩)) :=
  ⟨fun e => by
    obtain ⟨x, hx⟩ := (constantThomZero_bijective ⟨Bool, true⟩).1.2 true
    obtain ⟨y, hy⟩ := (constantThomZero_bijective ⟨Bool, true⟩).1.2 false
    have h : x = y := e.toMap_injective 0 ((constantThomZero_bijective ⟨Unit, ()⟩).1.1 rfl)
    rw [h, hy] at hx
    exact absurd hx (by decide)⟩

end Cobordism
end ComputationalPaths
