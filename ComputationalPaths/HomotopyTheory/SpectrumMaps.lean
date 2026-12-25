/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.LoopSpaceAdjunction
import ComputationalPaths.Path.Homotopy.SpectrumTheory
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Logic.Function.Basic

/-!
# Maps and equivalences of spectra

Maps and equivalences of spectra, with the inverse laws as paths.

- `StableEquivalence`: maps that are inverse to each other at every point of every level
- `StableEquivalence.nonempty_iff`: equivalences exist exactly if there are pointed bijections at
  every level. The structure maps give no condition, because they are defined on suspensions, which
  have one element (`structureMap_eq`)
- `StableEquivalence.bool_unit_not_equivalent`: two constant spectra that are not equivalent
- `SpanierWhitehead.dual_reflects_equivalence`, `SpanierWhitehead.no_constant_dual`

An equivalence of spectra in topology induces isomorphisms of stable homotopy groups. The notion
here is stricter, and it doesn't use homotopy groups.
-/

namespace ComputationalPaths
namespace Stable

open Path
open Path.Homotopy
open Homotopy.SpectrumTheory

universe u

/-- Shorthand for spectra from `SpectrumTheory`. -/
abbrev Spectrum := SpectrumTheory.Spectrum

/-- Shorthand for pointed maps with path-based basepoint preservation. -/
abbrev PathPointedMap := SpectrumTheory.PathPointedMap

noncomputable section

/-- Levelwise maps between spectra with a basepoint-level compatibility witness
for each structure map. -/
structure SpectrumMap (E F : Spectrum) where
  mapLevel : (n : Nat) → PathPointedMap (E.level n) (F.level n)
  commBase : (n : Nat) →
    Path
      ((mapLevel (n + 1)).toFun
        ((E.structureMap n).toFun (sigmaPointed (E.level n)).pt))
      ((F.structureMap n).toFun (sigmaPointed (F.level n)).pt)

namespace SpectrumMap

variable {E F G : Spectrum}

/-- Identity spectrum map. -/
noncomputable def id (E : Spectrum) : SpectrumMap E E where
  mapLevel := fun n => PathPointedMap.id (E.level n)
  commBase := fun n =>
    Path.refl ((E.structureMap n).toFun (sigmaPointed (E.level n)).pt)

/-- Composition of spectrum maps. -/
noncomputable def comp (g : SpectrumMap F G) (f : SpectrumMap E F) : SpectrumMap E G where
  mapLevel := fun n => PathPointedMap.comp (g.mapLevel n) (f.mapLevel n)
  commBase := fun n =>
    Path.trans
      (Path.congrArg (g.mapLevel (n + 1)).toFun (f.commBase n))
      (g.commBase n)

/-- Right unit rewrite witness for levelwise basepoint paths. -/
noncomputable def map_pt_refl_right_step (f : SpectrumMap E F) (n : Nat) :
    Path.Step (Path.trans (f.mapLevel n).map_pt (Path.refl (F.level n).pt))
      (f.mapLevel n).map_pt :=
  Path.Step.trans_refl_right ((f.mapLevel n).map_pt)

/-- Left unit rewrite witness for levelwise basepoint paths. -/
noncomputable def map_pt_refl_left_step (f : SpectrumMap E F) (n : Nat) :
    Path.Step (Path.trans (Path.refl ((f.mapLevel n).toFun (E.level n).pt)) (f.mapLevel n).map_pt)
      (f.mapLevel n).map_pt :=
  Path.Step.trans_refl_left ((f.mapLevel n).map_pt)

/-- Associativity witness used when composing pointed basepoint paths. -/
noncomputable def comp_map_pt_assoc_step (g : SpectrumMap F G) (f : SpectrumMap E F) (n : Nat) :
    Path.Step
      (Path.trans
        (Path.trans
          (Path.congrArg (g.mapLevel n).toFun ((f.mapLevel n).map_pt))
          ((g.mapLevel n).map_pt))
        (Path.refl (G.level n).pt))
      (Path.trans
        (Path.congrArg (g.mapLevel n).toFun ((f.mapLevel n).map_pt))
        (Path.trans ((g.mapLevel n).map_pt) (Path.refl (G.level n).pt))) :=
  Path.Step.trans_assoc
    (Path.congrArg (g.mapLevel n).toFun ((f.mapLevel n).map_pt))
    ((g.mapLevel n).map_pt)
    (Path.refl (G.level n).pt)

/-- Associativity witness for the structure-map compatibility path. -/
noncomputable def commBase_assoc_step (f : SpectrumMap E F) (n : Nat) :
    Path.Step
      (Path.trans
        (Path.trans (f.commBase n) ((F.structureMap n).map_pt))
        (Path.symm ((F.structureMap n).map_pt)))
      (Path.trans
        (f.commBase n)
        (Path.trans ((F.structureMap n).map_pt) (Path.symm ((F.structureMap n).map_pt)))) :=
  Path.Step.trans_assoc (f.commBase n) ((F.structureMap n).map_pt)
    (Path.symm ((F.structureMap n).map_pt))

/-- Cancellation witness for `p · p⁻¹` on structure-map basepoint paths. -/
noncomputable def structure_cancel_step (F : Spectrum) (n : Nat) :
    Path.Step
      (Path.trans ((F.structureMap n).map_pt) (Path.symm ((F.structureMap n).map_pt)))
      (Path.refl ((F.structureMap n).toFun (sigmaPointed (F.level n)).pt)) :=
  Path.Step.trans_symm ((F.structureMap n).map_pt)

end SpectrumMap

/-! ## The structure maps carry no condition

The suspension of a pointed type is a quotient with one element, so a structure map takes its only
argument to the base point. -/

/-- A structure map is constant. -/
theorem structureMap_eq (E : Spectrum) (n : Nat) (x : (sigmaPointed (E.level n)).carrier) :
    (E.structureMap n).toFun x = (E.level (n + 1)).pt := by
  have h := (LoopSpaceAdjunction.suspension_subsingleton (E.level n)).elim x
    (sigmaPointed (E.level n)).pt
  rw [h]
  exact (E.structureMap n).map_pt.toEq

/-- Any family of pointed maps is a map of spectra. -/
noncomputable def SpectrumMap.ofLevels {E F : Spectrum}
    (f : (n : Nat) → PathPointedMap (E.level n) (F.level n)) : SpectrumMap E F where
  mapLevel := f
  commBase := fun n => Path.stepChain (by
    rw [structureMap_eq, structureMap_eq]
    exact (f (n + 1)).map_pt.toEq)

/-! ## Equivalences -/

/-- An equivalence of spectra: maps in both directions that are inverse to each other at every
point of every level. -/
structure StableEquivalence (E F : Spectrum) where
  toMap : SpectrumMap E F
  invMap : SpectrumMap F E
  leftInv : (n : Nat) → (x : (E.level n).carrier) →
    Path ((invMap.mapLevel n).toFun ((toMap.mapLevel n).toFun x)) x
  rightInv : (n : Nat) → (y : (F.level n).carrier) →
    Path ((toMap.mapLevel n).toFun ((invMap.mapLevel n).toFun y)) y

namespace StableEquivalence

variable {E F G : Spectrum}

/-- The identity. -/
noncomputable def refl (E : Spectrum) : StableEquivalence E E where
  toMap := SpectrumMap.id E
  invMap := SpectrumMap.id E
  leftInv := fun _ x => Path.refl x
  rightInv := fun _ x => Path.refl x

/-- The inverse. -/
noncomputable def symm (e : StableEquivalence E F) : StableEquivalence F E where
  toMap := e.invMap
  invMap := e.toMap
  leftInv := e.rightInv
  rightInv := e.leftInv

/-- The composite. -/
noncomputable def trans (e : StableEquivalence E F) (d : StableEquivalence F G) :
    StableEquivalence E G where
  toMap := SpectrumMap.comp d.toMap e.toMap
  invMap := SpectrumMap.comp e.invMap d.invMap
  leftInv := fun n x =>
    Path.trans (Path.congrArg (e.invMap.mapLevel n).toFun
      (d.leftInv n ((e.toMap.mapLevel n).toFun x))) (e.leftInv n x)
  rightInv := fun n y =>
    Path.trans (Path.congrArg (d.toMap.mapLevel n).toFun
      (e.rightInv n ((d.invMap.mapLevel n).toFun y))) (d.rightInv n y)

theorem refl_nonempty (E : Spectrum) :
    Nonempty (StableEquivalence E E) :=
  ⟨StableEquivalence.refl E⟩

theorem symm_nonempty (e : StableEquivalence E F) :
    Nonempty (StableEquivalence F E) :=
  ⟨e.symm⟩

/-- Two spectra are equivalent exactly if there is a pointed bijection at every level. -/
theorem nonempty_iff (E F : Spectrum) :
    Nonempty (StableEquivalence E F) ↔
      ∀ n, ∃ f : PathPointedMap (E.level n) (F.level n), Function.Bijective f.toFun := by
  constructor
  · rintro ⟨e⟩ n
    exact ⟨e.toMap.mapLevel n, Function.LeftInverse.injective fun x => (e.leftInv n x).toEq,
      Function.RightInverse.surjective fun y => (e.rightInv n y).toEq⟩
  · intro h
    have hf := fun n => Classical.choose_spec (h n)
    have hs := fun n y => Classical.choose_spec ((hf n).2 y)
    exact ⟨{ toMap := SpectrumMap.ofLevels fun n => Classical.choose (h n)
             invMap := SpectrumMap.ofLevels fun n =>
               { toFun := fun y => Classical.choose ((hf n).2 y)
                 map_pt := Path.stepChain
                   ((hf n).1 ((hs n _).trans (Classical.choose (h n)).map_pt.toEq.symm)) }
             leftInv := fun n _ => Path.stepChain ((hf n).1 (hs n _))
             rightInv := fun n y => Path.stepChain (hs n y) }⟩

/-- The constant spectra of two points and of one point are not equivalent. The constant maps
between them are inverse to each other at the base points, so the condition at the base points
alone would not tell them apart. -/
theorem bool_unit_not_equivalent :
    ¬ Nonempty (StableEquivalence (SpectrumTheory.constantSpectrum ⟨Bool, true⟩)
      (SpectrumTheory.constantSpectrum ⟨Unit, ()⟩)) := by
  rw [nonempty_iff]
  intro h
  obtain ⟨f, hf⟩ := h 0
  exact Bool.noConfusion (hf.1 (a₁ := true) (a₂ := false) rfl)

end StableEquivalence

/-! ## Suspension units and duals

The operations on spectra are arbitrary functions here, and the equivalences that Freudenthal's and
Spanier and Whitehead's theorems give are hypotheses. What follows are consequences of these
hypotheses, and operations that don't satisfy them. -/

namespace Freudenthal

variable (Susp Loop : Spectrum → Spectrum)

theorem suspension_unit_stable_equivalence_symm
    (unitStable : (E : Spectrum) → Nonempty (StableEquivalence E (Loop (Susp E))))
    (E : Spectrum) :
    Nonempty (StableEquivalence (Loop (Susp E)) E) :=
  match unitStable E with
  | ⟨e⟩ => ⟨e.symm⟩

/-- With a unit equivalence, spectra with equivalent suspensions are equivalent, if `Loop` takes
equivalences to equivalences. -/
theorem suspension_reflects_equivalence
    (unitStable : (E : Spectrum) → Nonempty (StableEquivalence E (Loop (Susp E))))
    (loopFunctorial : {E F : Spectrum} → StableEquivalence E F →
      Nonempty (StableEquivalence (Loop E) (Loop F)))
    {E F : Spectrum} (h : Nonempty (StableEquivalence (Susp E) (Susp F))) :
    Nonempty (StableEquivalence E F) := by
  obtain ⟨s⟩ := h
  obtain ⟨l⟩ := loopFunctorial s
  obtain ⟨e⟩ := unitStable E
  obtain ⟨f⟩ := unitStable F
  exact ⟨(e.trans l).trans f.symm⟩

end Freudenthal

namespace SpanierWhitehead

variable (Dual : Spectrum → Spectrum)

theorem double_dual_stable_equivalence_symm
    (doubleDualStable : (E : Spectrum) → Nonempty (StableEquivalence E (Dual (Dual E))))
    (E : Spectrum) :
    Nonempty (StableEquivalence (Dual (Dual E)) E) :=
  match doubleDualStable E with
  | ⟨e⟩ => ⟨e.symm⟩

theorem triple_dual_to_dual_stable_equivalence
    (doubleDualStable : (E : Spectrum) → Nonempty (StableEquivalence E (Dual (Dual E))))
    (E : Spectrum) :
    Nonempty (StableEquivalence (Dual (Dual (Dual E))) (Dual E)) :=
  double_dual_stable_equivalence_symm Dual doubleDualStable (Dual E)

/-- With double duality, spectra with equivalent duals are equivalent. -/
theorem dual_reflects_equivalence
    (doubleDualStable : (E : Spectrum) → Nonempty (StableEquivalence E (Dual (Dual E))))
    (dualFunctorial :
      {E F : Spectrum} →
        StableEquivalence E F →
          Nonempty (StableEquivalence (Dual F) (Dual E)))
    {E F : Spectrum} (h : Nonempty (StableEquivalence (Dual E) (Dual F))) :
    Nonempty (StableEquivalence E F) := by
  obtain ⟨d⟩ := h
  obtain ⟨d'⟩ := dualFunctorial d
  obtain ⟨e⟩ := doubleDualStable E
  obtain ⟨f⟩ := doubleDualStable F
  exact ⟨(e.trans d'.symm).trans f.symm⟩

/-- A constant operation doesn't satisfy double duality. -/
theorem no_constant_dual (D : Spectrum.{0}) :
    ¬ ∀ E : Spectrum.{0}, Nonempty (StableEquivalence E ((fun _ => D) ((fun _ => D) E))) := by
  intro h
  obtain ⟨b⟩ := h (SpectrumTheory.constantSpectrum ⟨Bool, true⟩)
  obtain ⟨u⟩ := h (SpectrumTheory.constantSpectrum ⟨Unit, ()⟩)
  exact StableEquivalence.bool_unit_not_equivalent ⟨b.trans u.symm⟩

end SpanierWhitehead

end

end Stable
end ComputationalPaths
