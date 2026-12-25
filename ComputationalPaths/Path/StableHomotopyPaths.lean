/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Data.Quot
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.IsEmpty.Defs

/-!
# Stable homotopy theory

Spectra are sequences of pointed types with structure maps from each level to the next. Two points
of level 0 are stably joined if some iterate of the structure maps takes them to the ends of a
path.

## Main results

- `stablePath_nonempty_iff`: a stable path exists exactly if the two points agree at some stage
- `collapse_stable_path`, `collapse_no_path`: points of level 0 that only become equal later
- `StablePath.trans'`, `StableHomotopyGroup.mul`: composition at a common stage, which adds the
  numbers of steps
- `StableHomotopyGroup.mul_not_comm`: composition of raw loops is not commutative
- `suspensionIso_nonempty_iff`: the data exist exactly if the structure map is bijective
- `smashBool_bijective`, `smashUnit_subsingleton`: smash products with two points and with one
- `quotientCofiber`: the quotient of a spectrum by the image of a map, with
  `quotientCofiber_id` and `quotientCofiber_point`

## What is not here

The structure maps go from a level to the next one and not from its suspension. The loops are raw
paths, so `StableHomotopyGroup` is a type of raw loops at some stage. It is not a group, and it is
not the stable homotopy group of a space: the levels are Lean types, whose loops up to rewriting
are trivial.
-/

namespace ComputationalPaths
namespace Path
namespace StableHomotopyPaths

universe u

/-! ## Pointed types (self-contained) -/

/-- A pointed type. -/
structure Pt where
  carrier : Type u
  pt : carrier

/-- A pointed map with a path for the base point. -/
structure PtMap (X Y : Pt) where
  toFun : X.carrier → Y.carrier
  map_pt : Path (toFun X.pt) Y.pt

namespace PtMap

/-- Composition of pointed maps. -/
noncomputable def comp {X Y Z : Pt} (g : PtMap Y Z) (f : PtMap X Y) : PtMap X Z where
  toFun := g.toFun ∘ f.toFun
  map_pt := Path.trans (Path.congrArg g.toFun f.map_pt) g.map_pt

/-- The identity. -/
noncomputable def id (X : Pt) : PtMap X X where
  toFun := _root_.id
  map_pt := Path.refl X.pt

/-- The constant map. -/
noncomputable def const (X Y : Pt) : PtMap X Y where
  toFun _ := Y.pt
  map_pt := Path.refl Y.pt

end PtMap

/-! ## Spectra -/

/-- A sequence of pointed types with maps from each to the next. -/
structure CPathSpectrum.{u_1} where
  level : Nat → Pt.{u_1}
  structureMap : (n : Nat) → PtMap (level n) (level (n + 1))

/-- The spectrum with one level throughout. -/
noncomputable def constSpectrum (X : Pt) : CPathSpectrum where
  level := fun _ => X
  structureMap := fun _ => PtMap.id X

/-- The shift of a spectrum. -/
noncomputable def shiftSpectrum (E : CPathSpectrum) : CPathSpectrum where
  level := fun n => E.level (n + 1)
  structureMap := fun n => E.structureMap (n + 1)

/-- The spectrum with two points at level 0 and one point at every later level. -/
noncomputable def collapseSpectrum : CPathSpectrum where
  level n := match n with
    | 0 => ⟨Bool, true⟩
    | _ + 1 => ⟨Unit, ()⟩
  structureMap n := match n with
    | 0 => ⟨fun _ => (), Path.refl ()⟩
    | _ + 1 => PtMap.id _

/-! ## Spectrum maps -/

/-- A map of spectra: a pointed map at each level that commutes with the structure maps. -/
structure SpectrumMap (E F : CPathSpectrum) where
  mapLevel : (n : Nat) → PtMap (E.level n) (F.level n)
  comm : (n : Nat) → (x : (E.level n).carrier) →
    Path ((mapLevel (n + 1)).toFun ((E.structureMap n).toFun x))
      ((F.structureMap n).toFun ((mapLevel n).toFun x))

/-- The identity. -/
noncomputable def SpectrumMap.id (E : CPathSpectrum) : SpectrumMap E E where
  mapLevel := fun n => PtMap.id (E.level n)
  comm := fun _ _ => Path.refl _

/-- Composition. -/
noncomputable def SpectrumMap.comp {E F G : CPathSpectrum}
    (g : SpectrumMap F G) (f : SpectrumMap E F) : SpectrumMap E G where
  mapLevel := fun n => PtMap.comp (g.mapLevel n) (f.mapLevel n)
  comm := fun n x =>
    Path.trans (Path.congrArg (g.mapLevel (n + 1)).toFun (f.comm n x))
      (g.comm n ((f.mapLevel n).toFun x))

/-- The constant map to the base points. -/
noncomputable def SpectrumMap.const (E F : CPathSpectrum) : SpectrumMap E F where
  mapLevel := fun n => PtMap.const (E.level n) (F.level n)
  comm := fun n _ => Path.symm (F.structureMap n).map_pt

/-- Not every family of pointed maps is a map of spectra: the identity at level 0 and constant maps
later don't commute with the structure maps of the constant spectrum of two points. -/
theorem no_map_id_then_const :
    ¬ ∃ f : SpectrumMap (constSpectrum ⟨Bool, true⟩) (constSpectrum ⟨Bool, true⟩),
      (∀ b : Bool, (f.mapLevel 0).toFun b = b) ∧ ∀ b : Bool, (f.mapLevel 1).toFun b = true := by
  rintro ⟨f, h₀, h₁⟩
  have h : (f.mapLevel 1).toFun false = (f.mapLevel 0).toFun false := (f.comm 0 false).toEq
  rw [h₁ false, h₀ false] at h
  exact Bool.noConfusion h

/-! ## Stable path spaces -/

/-- The composite of the first `k` structure maps. -/
noncomputable def iterStruct (E : CPathSpectrum) : (k : Nat) → (E.level 0).carrier →
    (E.level k).carrier
  | 0 => _root_.id
  | k + 1 => (E.structureMap k).toFun ∘ iterStruct E k

/-- A map of spectra commutes with the composites of structure maps. -/
theorem iterStruct_map {E F : CPathSpectrum} (f : SpectrumMap E F) (k : Nat)
    (x : (E.level 0).carrier) :
    (f.mapLevel k).toFun (iterStruct E k x) = iterStruct F k ((f.mapLevel 0).toFun x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      show (f.mapLevel (k + 1)).toFun ((E.structureMap k).toFun (iterStruct E k x)) =
        (F.structureMap k).toFun (iterStruct F k ((f.mapLevel 0).toFun x))
      rw [(f.comm k _).toEq, ih]

/-- A path between the images of two points at some stage. -/
structure StablePath (E : CPathSpectrum) (x y : (E.level 0).carrier) where
  stage : Nat
  witness : Path (iterStruct E stage x) (iterStruct E stage y)

/-- A stable path exists exactly if the two points have the same image at some stage. -/
theorem stablePath_nonempty_iff (E : CPathSpectrum) (x y : (E.level 0).carrier) :
    Nonempty (StablePath E x y) ↔ ∃ k, iterStruct E k x = iterStruct E k y :=
  ⟨fun ⟨p⟩ => ⟨p.stage, p.witness.toEq⟩, fun ⟨k, h⟩ => ⟨⟨k, Path.stepChain h⟩⟩⟩

theorem iterStruct_const (X : Pt) (k : Nat) (x : X.carrier) :
    iterStruct (constSpectrum X) k x = x := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

/-- In a constant spectrum stable paths join equal points only. -/
theorem stablePath_const_iff (X : Pt) (x y : X.carrier) :
    Nonempty (StablePath (constSpectrum X) x y) ↔ x = y := by
  refine (stablePath_nonempty_iff (constSpectrum X) x y).trans ⟨?_, fun h => ⟨0, h⟩⟩
  rintro ⟨k, h⟩
  exact (iterStruct_const X k x).symm.trans (h.trans (iterStruct_const X k y))

/-- The two points of the collapsing spectrum are stably joined at stage 1. -/
noncomputable def collapse_stable_path : StablePath collapseSpectrum true false where
  stage := 1
  witness := Path.refl ()

/-- They are not joined at stage 0. -/
theorem collapse_no_path : IsEmpty (Path (iterStruct collapseSpectrum 0 true)
    (iterStruct collapseSpectrum 0 false)) :=
  ⟨fun p => Bool.noConfusion (p.toEq : true = false)⟩

/-- The reflexive stable path. -/
noncomputable def StablePath.refl (E : CPathSpectrum) (x : (E.level 0).carrier) :
    StablePath E x x where
  stage := 0
  witness := Path.refl x

/-- The inverse of a stable path. -/
noncomputable def StablePath.symm' {E : CPathSpectrum} {x y : (E.level 0).carrier}
    (p : StablePath E x y) : StablePath E y x where
  stage := p.stage
  witness := Path.symm p.witness

/-- A stable path moves to the next stage along the structure map. -/
noncomputable def StablePath.raise {E : CPathSpectrum} {x y : (E.level 0).carrier}
    (p : StablePath E x y) : StablePath E x y where
  stage := p.stage + 1
  witness := Path.congrArg (E.structureMap p.stage).toFun p.witness

/-- Composition of stable paths at the same stage. `StablePath.raise` brings two stable paths to a
common stage. -/
noncomputable def StablePath.trans' {E : CPathSpectrum} {x y z : (E.level 0).carrier}
    (p : StablePath E x y) (q : StablePath E y z) (h : p.stage = q.stage) :
    StablePath E x z where
  stage := p.stage
  witness := Path.trans p.witness
    (_root_.cast (by rw [h]) q.witness)

/-- Composition adds the numbers of steps. -/
theorem StablePath.trans'_length {E : CPathSpectrum} {x y z : (E.level 0).carrier}
    (p : StablePath E x y) (q : StablePath E y z) (h : p.stage = q.stage) :
    (p.trans' q h).witness.steps.length = p.witness.steps.length + q.witness.steps.length := by
  cases p with
  | mk s p =>
    cases q with
    | mk t q =>
      cases h
      exact List.length_append

/-- Moving to the next stage keeps the number of steps. -/
theorem StablePath.raise_length {E : CPathSpectrum} {x y : (E.level 0).carrier}
    (p : StablePath E x y) : p.raise.witness.steps.length = p.witness.steps.length :=
  List.length_map _

/-- Moving to the next stage respects composition. -/
theorem StablePath.raise_trans' {E : CPathSpectrum} {x y z : (E.level 0).carrier}
    (p : StablePath E x y) (q : StablePath E y z) (h : p.stage = q.stage) :
    (p.trans' q h).raise = p.raise.trans' q.raise (_root_.congrArg (· + 1) h) := by
  cases p with
  | mk s p =>
    cases q with
    | mk t q =>
      cases h
      exact _root_.congrArg (StablePath.mk (E := E) (s + 1))
        (Path.congrArg_trans (E.structureMap s).toFun p q)

/-! ## Suspension isomorphism via path shift -/

/-- An inverse of the structure map at level `n`. -/
structure SuspensionIsoData (E : CPathSpectrum) (n : Nat) where
  backward : PtMap (E.level (n + 1)) (E.level n)
  retract : (x : (E.level n).carrier) →
    Path (backward.toFun ((E.structureMap n).toFun x)) x
  section_ : (y : (E.level (n + 1)).carrier) →
    Path ((E.structureMap n).toFun (backward.toFun y)) y

/-- The data exist exactly if the structure map is bijective. -/
theorem suspensionIso_nonempty_iff (E : CPathSpectrum) (n : Nat) :
    Nonempty (SuspensionIsoData E n) ↔ Function.Bijective (E.structureMap n).toFun := by
  constructor
  · rintro ⟨i⟩
    exact ⟨Function.LeftInverse.injective fun x => (i.retract x).toEq,
      Function.RightInverse.surjective fun y => (i.section_ y).toEq⟩
  · intro h
    have hs := fun y => Classical.choose_spec (h.2 y)
    exact ⟨{ backward := ⟨fun y => Classical.choose (h.2 y),
               Path.stepChain (h.1 ((hs _).trans (E.structureMap n).map_pt.toEq.symm))⟩
             retract := fun x => Path.stepChain (h.1 (hs _))
             section_ := fun y => Path.stepChain (hs y) }⟩

/-- The collapsing spectrum has no inverse at level 0. -/
theorem collapse_no_suspensionIso : ¬ Nonempty (SuspensionIsoData collapseSpectrum 0) := by
  rw [suspensionIso_nonempty_iff]
  intro h
  exact Bool.noConfusion (h.1 (a₁ := true) (a₂ := false) rfl)

/-! ## Loops at a stage -/

/-- A raw loop at the image of the base point at some stage. -/
structure StableHomotopyGroup (E : CPathSpectrum) where
  stage : Nat
  loopWitness : Path (iterStruct E stage (E.level 0).pt) (iterStruct E stage (E.level 0).pt)

/-- The reflexive loop at stage `k`. -/
noncomputable def StableHomotopyGroup.unitAt (E : CPathSpectrum) (k : Nat) :
    StableHomotopyGroup E where
  stage := k
  loopWitness := Path.refl _

/-- The reflexive loop at stage 0. -/
noncomputable def StableHomotopyGroup.unit (E : CPathSpectrum) : StableHomotopyGroup E :=
  StableHomotopyGroup.unitAt E 0

/-- The inverse loop. -/
noncomputable def StableHomotopyGroup.inv {E : CPathSpectrum}
    (g : StableHomotopyGroup E) : StableHomotopyGroup E where
  stage := g.stage
  loopWitness := Path.symm g.loopWitness

/-- Composition of loops at the same stage. -/
noncomputable def StableHomotopyGroup.mul {E : CPathSpectrum}
    (g h : StableHomotopyGroup E) (heq : g.stage = h.stage) : StableHomotopyGroup E where
  stage := g.stage
  loopWitness := Path.trans g.loopWitness (_root_.cast (by rw [heq]) h.loopWitness)

namespace StableHomotopyGroup

variable {E : CPathSpectrum}

theorem mul_unitAt (g : StableHomotopyGroup E) : g.mul (unitAt E g.stage) rfl = g := by
  cases g with
  | mk s p =>
      show StableHomotopyGroup.mk s (Path.trans p (Path.refl _)) = _
      rw [Path.trans_refl_right]

theorem unitAt_mul (g : StableHomotopyGroup E) : (unitAt E g.stage).mul g rfl = g := by
  cases g with
  | mk s p =>
      show StableHomotopyGroup.mk s (Path.trans (Path.refl _) p) = _
      rw [Path.trans_refl_left]

/-- Composition adds the numbers of steps. -/
theorem mul_length (g h : StableHomotopyGroup E) (heq : g.stage = h.stage) :
    (g.mul h heq).loopWitness.steps.length =
      g.loopWitness.steps.length + h.loopWitness.steps.length := by
  cases g with
  | mk s p =>
    cases h with
    | mk t q =>
      cases heq
      exact List.length_append

/-- A loop cancels with its inverse exactly if it has no steps. -/
theorem mul_inv_iff (g : StableHomotopyGroup E) :
    g.mul g.inv rfl = unitAt E g.stage ↔ g.loopWitness.steps = [] := by
  constructor
  · intro h
    have h' : (g.mul g.inv rfl).loopWitness.steps.length = 0 :=
      _root_.congrArg (fun k => k.loopWitness.steps.length) h
    have hs : g.inv.loopWitness.steps.length = g.loopWitness.steps.length := by
      show (g.loopWitness.steps.reverse.map Step.symm).length = _
      rw [List.length_map, List.length_reverse]
    have hm := mul_length g g.inv rfl
    exact List.eq_nil_of_length_eq_zero (by omega)
  · intro h
    cases g with
    | mk s p =>
        cases p with
        | mk steps proof =>
            have h₀ : steps = [] := h
            subst h₀
            rfl

/-- The loop at `true` with one step, at the point `b`. -/
noncomputable def stepAt (b : Bool) : StableHomotopyGroup (constSpectrum ⟨Bool, true⟩) where
  stage := 0
  loopWitness := Path.mk [Step.mk b b rfl] rfl

/-- Composition of raw loops is not commutative. -/
theorem mul_not_comm :
    (stepAt true).mul (stepAt false) rfl ≠ (stepAt false).mul (stepAt true) rfl := by
  intro h
  let sources (g : StableHomotopyGroup (constSpectrum ⟨Bool, true⟩)) : List Bool :=
    g.loopWitness.steps.map Step.src
  have h' : [true, false] = [false, true] := _root_.congrArg sources h
  exact absurd h' (by decide)

end StableHomotopyGroup

/-! ## Smash products -/

/-- The pairs with a base point are glued together. -/
def SmashRel (X Y : Pt) (a b : X.carrier × Y.carrier) : Prop :=
  (a.1 = X.pt ∨ a.2 = Y.pt) ∧ (b.1 = X.pt ∨ b.2 = Y.pt)

/-- The smash product of two pointed types. -/
noncomputable def smashPt (X Y : Pt.{u}) : Pt.{u} where
  carrier := Quot (SmashRel X Y)
  pt := Quot.mk _ (X.pt, Y.pt)

/-- A pair with a base point is the base point of the smash product. -/
theorem smash_base {X Y : Pt} {x : X.carrier} {y : Y.carrier} (h : x = X.pt ∨ y = Y.pt) :
    (Quot.mk _ (x, y) : (smashPt X Y).carrier) = (smashPt X Y).pt :=
  Quot.sound ⟨h, Or.inl rfl⟩

/-- A pointed map acts on the first factor. -/
noncomputable def smashMap {X X' : Pt} (f : PtMap X X') (Y : Pt) :
    PtMap (smashPt X Y) (smashPt X' Y) where
  toFun := Quot.map (fun a => (f.toFun a.1, a.2)) (by
    have key : ∀ a : X.carrier × Y.carrier, a.1 = X.pt ∨ a.2 = Y.pt →
        f.toFun a.1 = X'.pt ∨ a.2 = Y.pt := fun a h =>
      h.imp (fun h => (_root_.congrArg f.toFun h).trans f.map_pt.toEq) _root_.id
    rintro a b ⟨ha, hb⟩
    exact ⟨key a ha, key b hb⟩)
  map_pt := Path.stepChain (smash_base (Or.inl f.map_pt.toEq))

/-- The smash product of a spectrum with a pointed type, level by level. -/
noncomputable def smashSpectrum (E : CPathSpectrum.{u}) (Y : Pt.{u}) : CPathSpectrum.{u} where
  level n := smashPt (E.level n) Y
  structureMap n := smashMap (E.structureMap n) Y

/-- The map to the smash product with two points. -/
noncomputable def smashBool (X : Pt.{0}) : PtMap X (smashPt X ⟨Bool, true⟩) where
  toFun x := Quot.mk _ (x, false)
  map_pt := Path.stepChain (smash_base (Or.inl rfl))

/-- The smash product with two points changes nothing. -/
theorem smashBool_bijective (X : Pt.{0}) : Function.Bijective (smashBool X).toFun := by
  let back : (smashPt X ⟨Bool, true⟩).carrier → X.carrier :=
    Quot.lift (fun a => match a.2 with
      | true => X.pt
      | false => a.1) (by
        have key : ∀ a : X.carrier × Bool, a.1 = X.pt ∨ a.2 = true →
            (match a.2 with
              | true => X.pt
              | false => a.1) = X.pt := by
          rintro ⟨x, _ | _⟩ h
          · exact h.resolve_right Bool.noConfusion
          · rfl
        rintro a b ⟨ha, hb⟩
        exact (key a ha).trans (key b hb).symm)
  constructor
  · intro x y h
    exact _root_.congrArg back h
  · intro z
    refine Quot.inductionOn z ?_
    rintro ⟨x, _ | _⟩
    · exact ⟨x, rfl⟩
    · exact ⟨X.pt, (smash_base (Or.inl rfl)).trans (smash_base (Or.inr rfl)).symm⟩

/-- The smash product with one point is a point. -/
theorem smashUnit_subsingleton (X : Pt.{0}) : Subsingleton (smashPt X ⟨Unit, ()⟩).carrier := by
  refine ⟨fun a b => ?_⟩
  refine Quot.inductionOn a fun a => ?_
  refine Quot.inductionOn b fun b => ?_
  exact Quot.sound ⟨Or.inr rfl, Or.inr rfl⟩

/-! ## Cofibers -/

/-- A spectrum under `F` and over the shift of `E` in which the image of `f` is trivial. -/
structure CofiberData.{u_1, u_2, u_3} {E : CPathSpectrum.{u_1}} {F : CPathSpectrum.{u_2}}
    (f : SpectrumMap E F) where
  cofiber : CPathSpectrum.{u_3}
  inclusion : SpectrumMap F cofiber
  connecting : SpectrumMap cofiber (shiftSpectrum E)
  exactness : (n : Nat) → (x : (E.level n).carrier) →
    Path ((inclusion.mapLevel n).toFun ((f.mapLevel n).toFun x)) (cofiber.level n).pt

/-- Two points of the image of `f` at level `n`. -/
def ImageRel {E F : CPathSpectrum} (f : SpectrumMap E F) (n : Nat)
    (a b : (F.level n).carrier) : Prop :=
  (∃ x, (f.mapLevel n).toFun x = a) ∧ ∃ y, (f.mapLevel n).toFun y = b

/-- The quotient of `F` by the image of `f`, level by level. -/
noncomputable def quotientSpectrum {E F : CPathSpectrum.{u}} (f : SpectrumMap E F) :
    CPathSpectrum.{u} where
  level n := ⟨Quot (ImageRel f n), Quot.mk _ (F.level n).pt⟩
  structureMap n :=
    { toFun := Quot.map (F.structureMap n).toFun (by
        rintro _ _ ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
        exact ⟨⟨_, (f.comm n x).toEq⟩, ⟨_, (f.comm n y).toEq⟩⟩)
      map_pt := Path.congrArg (Quot.mk _) (F.structureMap n).map_pt }

/-- The class of a point in the quotient. -/
noncomputable def quotientMap {E F : CPathSpectrum.{u}} (f : SpectrumMap E F) :
    SpectrumMap F (quotientSpectrum f) where
  mapLevel n :=
    { toFun := fun y => Quot.mk (ImageRel f n) y
      map_pt := Path.refl _ }
  comm _ _ := Path.refl _

/-- The quotient as a cofiber. The connecting map is constant: a quotient of types has no cone that
could remember where a point was collapsed. -/
noncomputable def quotientCofiber {E F : CPathSpectrum.{u}} (f : SpectrumMap E F) :
    CofiberData f where
  cofiber := quotientSpectrum f
  inclusion := quotientMap f
  connecting := SpectrumMap.const _ _
  exactness n x := Path.stepChain (Quot.sound ⟨⟨x, rfl⟩, ⟨_, (f.mapLevel n).map_pt.toEq⟩⟩)

/-- The quotient by the identity is a point. -/
theorem quotientCofiber_id (E : CPathSpectrum) (n : Nat) :
    Subsingleton ((quotientSpectrum (SpectrumMap.id E)).level n).carrier := by
  refine ⟨fun a b => ?_⟩
  refine Quot.inductionOn a fun a => ?_
  refine Quot.inductionOn b fun b => ?_
  exact Quot.sound ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩

/-- The quotient by a constant map changes nothing. -/
theorem quotientCofiber_point (E F : CPathSpectrum) (n : Nat) :
    Function.Bijective ((quotientMap (SpectrumMap.const E F)).mapLevel n).toFun := by
  have hr : ∀ a b, ImageRel (SpectrumMap.const E F) n a b → a = b := by
    rintro _ _ ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    rfl
  constructor
  · intro a b h
    exact _root_.congrArg (Quot.lift _root_.id hr) h
  · exact fun z => Quot.exists_rep z

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- Maps `E → F → G → ΣE` with trivial composites. -/
structure ExactTriangle.{u_1, u_2, u_3} where
  E : CPathSpectrum.{u_1}
  F : CPathSpectrum.{u_2}
  G : CPathSpectrum.{u_3}
  f : SpectrumMap E F
  g : SpectrumMap F G
  h : SpectrumMap G (shiftSpectrum E)
  exactFG : (n : Nat) → (x : (E.level n).carrier) →
    Path ((g.mapLevel n).toFun ((f.mapLevel n).toFun x)) (G.level n).pt
  exactGH : (n : Nat) → (y : (F.level n).carrier) →
    Path ((h.mapLevel n).toFun ((g.mapLevel n).toFun y)) ((shiftSpectrum E).level n).pt

/-- The triangle of a quotient. -/
noncomputable def ExactTriangle.ofQuotient {E F : CPathSpectrum.{u}} (f : SpectrumMap E F) :
    ExactTriangle where
  E := E
  F := F
  G := quotientSpectrum f
  f := f
  g := quotientMap f
  h := SpectrumMap.const _ _
  exactFG := (quotientCofiber f).exactness
  exactGH _ _ := Path.refl _

/-- The second map of a triangle can't be injective on a level where the image of the first map
has a point other than the base point. -/
theorem ExactTriangle.not_injective (T : ExactTriangle) (n : Nat) (x : (T.E.level n).carrier)
    (hx : (T.f.mapLevel n).toFun x ≠ (T.F.level n).pt) :
    ¬ Function.Injective (T.g.mapLevel n).toFun := fun h =>
  hx (h ((T.exactFG n x).toEq.trans (T.g.mapLevel n).map_pt.toEq.symm))

/-! ## Adams filtration -/

/-- A tower of spectra over `E`. -/
structure AdamsFiltration.{u_1, u_2} (E : CPathSpectrum.{u_1}) where
  filLevel : Nat → CPathSpectrum.{u_2}
  inclusion : (s : Nat) → SpectrumMap (filLevel (s + 1)) (filLevel s)
  base : SpectrumMap (filLevel 0) E

/-- The map from filtration level `s` to `E`. -/
noncomputable def AdamsFiltration.toBase {E : CPathSpectrum} (A : AdamsFiltration E) :
    (s : Nat) → SpectrumMap (A.filLevel s) E
  | 0 => A.base
  | s + 1 => (A.toBase s).comp (A.inclusion s)

/-- The points that come from filtration level `s + 1` come from level `s`. -/
theorem AdamsFiltration.range_antitone {E : CPathSpectrum} (A : AdamsFiltration E) (s n : Nat)
    (y : (E.level n).carrier) (h : ∃ x, ((A.toBase (s + 1)).mapLevel n).toFun x = y) :
    ∃ x, ((A.toBase s).mapLevel n).toFun x = y := by
  obtain ⟨x, hx⟩ := h
  exact ⟨((A.inclusion s).mapLevel n).toFun x, hx⟩

/-- A page: pointed sets with a differential whose square is trivial. -/
structure AdamsPage where
  carrier : Nat → Nat → Type u
  zero : (s t : Nat) → carrier s t
  differential : (s t : Nat) → carrier s t → carrier (s + 1) t
  diff_zero : (s t : Nat) → Path (differential s t (zero s t)) (zero (s + 1) t)
  diff_sq : (s t : Nat) → (x : carrier s t) →
    Path (differential (s + 1) t (differential s t x)) (zero (s + 2) t)

/-- Integers in every place, with doubling as the differential out of even columns. -/
noncomputable def doublingPage : AdamsPage where
  carrier _ _ := Int
  zero _ _ := 0
  differential s _ x := if s % 2 = 0 then 2 * x else 0
  diff_zero s _ := Path.stepChain (by split <;> rfl)
  diff_sq s _ x := Path.stepChain (by
    show (if (s + 1) % 2 = 0 then 2 * (if s % 2 = 0 then 2 * x else (0 : Int)) else 0) = 0
    split
    · rw [if_neg (by omega)]
      rfl
    · rfl)

/-- Doubling out of every column is not a differential. -/
theorem no_doubling_everywhere :
    ¬ ∃ P : AdamsPage.{0}, ∃ h : P.carrier = fun _ _ => Int,
      (∀ s t, _root_.cast (congrFun (congrFun h s) t) (P.zero s t) = 0) ∧
      ∀ s t x, _root_.cast (congrFun (congrFun h (s + 1)) t) (P.differential s t x) =
        2 * _root_.cast (congrFun (congrFun h s) t) x := by
  rintro ⟨P, h, h₀, h₁⟩
  cases P with
  | mk carrier zero differential diff_zero diff_sq =>
      cases h
      have e := (diff_sq 0 0 (1 : Int)).toEq
      have e₁ : differential 1 0 (differential 0 0 (1 : Int)) = 2 * (2 * 1 : Int) :=
        (h₁ 1 0 _).trans (_root_.congrArg (fun z : Int => 2 * z) (h₁ 0 0 (1 : Int)))
      have e₂ : zero 2 0 = (0 : Int) := h₀ 2 0
      exact absurd (e₁.symm.trans (e.trans e₂)) (by decide)

end StableHomotopyPaths
end Path
end ComputationalPaths
