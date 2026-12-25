/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.Group.PUnit
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel

/-!
# Floer homology

This module records the algebra behind Floer homology: a complex of abelian groups with a
continuation map, the complex of the manifold, and a PSS map from the second to the first.
The laws are given by `Path`s, normalized via `Path.Step`, and compared by `RwEq`. The groups
are arbitrary: no Hamiltonian, no orbit and no moduli space occurs, and that such data come from
a symplectic manifold is not proved here.

The homology of a map `d` is the group of cycles modulo boundaries. The gradings are left out
here; see `GradedPaths`.

## Key Results

- `Homology`, `homologyMap`: homology and the map induced by a chain map
- `homologyMap_eq_of_homotopy`: homotopic chain maps induce the same map
- `FloerHomologyPathData.pssHomologyEquiv`: the PSS map is an isomorphism on homology, because it
  has an inverse up to homotopy
- `FloerHomologyPathData.continuation_pss_homology`: on homology, the PSS map followed by the
  continuation map is the PSS map
- `FloerHomologyPathData.continuationHomology_eq_id`: so the continuation map is the identity on
  homology
- `FloerHomologyPathData.homology_eq_zero_of_pss_eq_zero`: the PSS map can be zero only if the
  homology is
- `not_homotopic`: on a complex with zero differentials the continuation map can't move a class
  in the image of the PSS map

## References

- Audin and Damian, "Morse Theory and Floer Homology"
- Piunikhin, Salamon and Schwarz, "Symplectic Floer-Donaldson theory and quantum cohomology"
-/

namespace ComputationalPaths
namespace Floer
namespace FloerHomologyPaths

open Path

universe u

/-- Domain-specific rewrite tags for Floer-homology coherence moves. -/
inductive FloerHomologyStep : Type
  | differentialSquare
  | continuation
  | pss
  | filtration
  | cancellation

/-! ## Homology of a complex -/

section Homology

variable {G H : Type u} [AddCommGroup G] [AddCommGroup H]

/-- The homology of `d`: the cycles modulo those cycles that are boundaries. -/
abbrev Homology (d : G →+ G) : Type u := d.ker ⧸ d.range.addSubgroupOf d.ker

/-- The class of a cycle. -/
def homologyClass (d : G →+ G) (x : G) (hx : d x = 0) : Homology d :=
  QuotientAddGroup.mk (⟨x, hx⟩ : d.ker)

/-- Two cycles have the same class exactly if they differ by a boundary. -/
theorem homologyClass_eq_iff (d : G →+ G) {x y : G} (hx : d x = 0) (hy : d y = 0) :
    homologyClass d x hx = homologyClass d y hy ↔ ∃ z, d z = y - x := by
  rw [homologyClass, homologyClass, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  show -x + y ∈ d.range ↔ _
  rw [AddMonoidHom.mem_range, neg_add_eq_sub]

variable {dG : G →+ G} {dH : H →+ H}

/-- A chain map induces a map on homology. -/
def homologyMap (f : G →+ H) (hf : ∀ x, f (dG x) = dH (f x)) : Homology dG →+ Homology dH :=
  QuotientAddGroup.map _ _
    ((f.comp dG.ker.subtype).codRestrict dH.ker fun x => by
      show dH (f x) = 0
      rw [← hf, show dG x = 0 from x.2, map_zero])
    (by
      rintro x hx
      obtain ⟨z, hz⟩ := AddSubgroup.mem_addSubgroupOf.1 hx
      exact AddSubgroup.mem_addSubgroupOf.2 (AddMonoidHom.mem_range.2 ⟨f z, by rw [← hf, hz]; rfl⟩))

theorem homologyMap_class (f : G →+ H) (hf : ∀ x, f (dG x) = dH (f x)) (x : G) (hx : dG x = 0) :
    homologyMap f hf (homologyClass dG x hx) =
      homologyClass dH (f x) (by rw [← hf, hx, map_zero]) := rfl

/-- Homotopic chain maps induce the same map on homology. -/
theorem homologyMap_eq_of_homotopy (f g : G →+ H) (hf : ∀ x, f (dG x) = dH (f x))
    (hg : ∀ x, g (dG x) = dH (g x)) (h : G →+ H) (hh : ∀ x, f x = g x + dH (h x) + h (dG x)) :
    homologyMap f hf = homologyMap g hg := by
  refine AddMonoidHom.ext fun c => ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientAddGroup.mk_surjective c
  have hx' : dG x = 0 := hx
  refine (homologyClass_eq_iff dH _ _).2 ⟨-h x, ?_⟩
  show dH (-h x) = g x - f x
  rw [hh x, hx', map_zero, map_neg]
  abel

end Homology

/-- The data for Floer homology on the chain level. `Gen` is the group of Floer chains and
`Morse` is the group of chains of the manifold, each with its own differential. The PSS map goes
from the second to the first, and it has an inverse up to homotopy (Piunikhin, Salamon and
Schwarz). Followed by the continuation map it is homotopic to the PSS map.
The continuation map doesn't raise the action, which is written as `max (A (Φ x)) (A x) = A x`. -/
structure FloerHomologyPathData (Gen : Type u) [AddCommGroup Gen] where
  /-- The chains of the manifold. -/
  Morse : Type u
  [morseGroup : AddCommGroup Morse]
  morseDifferential : Morse →+ Morse
  differential : Gen →+ Gen
  continuation : Gen →+ Gen
  pss : Morse →+ Gen
  /-- The homotopy between `continuation ∘ pss` and `pss`. -/
  pssHomotopy : Morse →+ Gen
  /-- The PSS map in the other direction. -/
  pssInverse : Gen →+ Morse
  /-- The homotopy between `pssInverse ∘ pss` and the identity. -/
  pssLeftHomotopy : Morse →+ Morse
  /-- The homotopy between `pss ∘ pssInverse` and the identity. -/
  pssRightHomotopy : Gen →+ Gen
  actionLevel : Gen → Nat
  morseSquarePath :
    ∀ x : Morse, Path (morseDifferential (morseDifferential x)) 0
  differentialSquarePath :
    ∀ x : Gen, Path (differential (differential x)) 0
  continuationChainPath :
    ∀ x : Gen, Path (continuation (differential x)) (differential (continuation x))
  pssChainPath :
    ∀ x : Morse, Path (pss (morseDifferential x)) (differential (pss x))
  continuationPSSPath :
    ∀ x : Morse, Path (continuation (pss x))
      (pss x + differential (pssHomotopy x) + pssHomotopy (morseDifferential x))
  pssInverseChainPath :
    ∀ x : Gen, Path (pssInverse (differential x)) (morseDifferential (pssInverse x))
  pssLeftPath :
    ∀ x : Morse, Path (pssInverse (pss x))
      (x + morseDifferential (pssLeftHomotopy x) + pssLeftHomotopy (morseDifferential x))
  pssRightPath :
    ∀ x : Gen, Path (pss (pssInverse x))
      (x + differential (pssRightHomotopy x) + pssRightHomotopy (differential x))
  filtrationPath :
    ∀ x : Gen, Path (max (actionLevel (continuation x)) (actionLevel x)) (actionLevel x)

attribute [instance] FloerHomologyPathData.morseGroup

namespace FloerHomologyPathData

variable {Gen : Type u} [AddCommGroup Gen] (F : FloerHomologyPathData Gen)

/-- The zero chain. -/
def zero (_F : FloerHomologyPathData Gen) : Gen := 0

/-- The Floer homology of the data. -/
abbrev homology : Type u := Homology F.differential

/-- The homology of the manifold. -/
abbrev morseHomology : Type u := Homology F.morseDifferential

/-- The continuation map on homology. -/
def continuationHomology : F.homology →+ F.homology :=
  homologyMap F.continuation fun x => (F.continuationChainPath x).toEq

/-- The PSS map on homology. -/
def pssHomology : F.morseHomology →+ F.homology :=
  homologyMap F.pss fun x => (F.pssChainPath x).toEq

/-- The PSS map in the other direction, on homology. -/
def pssInverseHomology : F.homology →+ F.morseHomology :=
  homologyMap F.pssInverse fun x => (F.pssInverseChainPath x).toEq

theorem pssInverse_pss_homology (c : F.morseHomology) :
    F.pssInverseHomology (F.pssHomology c) = c := by
  have h := homologyMap_eq_of_homotopy (dG := F.morseDifferential)
    (dH := F.morseDifferential) (F.pssInverse.comp F.pss) (AddMonoidHom.id F.Morse)
    (fun x => by
      show F.pssInverse (F.pss _) = F.morseDifferential (F.pssInverse (F.pss x))
      rw [(F.pssChainPath x).toEq, (F.pssInverseChainPath _).toEq])
    (fun _ => rfl) F.pssLeftHomotopy fun x => (F.pssLeftPath x).toEq
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
  exact DFunLike.congr_fun h (QuotientAddGroup.mk x)

theorem pss_pssInverse_homology (c : F.homology) :
    F.pssHomology (F.pssInverseHomology c) = c := by
  have h := homologyMap_eq_of_homotopy (dG := F.differential) (dH := F.differential)
    (F.pss.comp F.pssInverse) (AddMonoidHom.id Gen)
    (fun x => by
      show F.pss (F.pssInverse _) = F.differential (F.pss (F.pssInverse x))
      rw [(F.pssInverseChainPath x).toEq, (F.pssChainPath _).toEq])
    (fun _ => rfl) F.pssRightHomotopy fun x => (F.pssRightPath x).toEq
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
  exact DFunLike.congr_fun h (QuotientAddGroup.mk x)

/-- **The PSS isomorphism**: the PSS map identifies the homology of the manifold with Floer
homology. -/
def pssHomologyEquiv : F.morseHomology ≃+ F.homology where
  toFun := F.pssHomology
  invFun := F.pssInverseHomology
  left_inv := F.pssInverse_pss_homology
  right_inv := F.pss_pssInverse_homology
  map_add' := map_add F.pssHomology

/-- The PSS map can be zero only if Floer homology is zero. -/
theorem homology_eq_zero_of_pss_eq_zero (h : F.pss = 0) (c : F.homology) : c = 0 := by
  rw [← F.pss_pssInverse_homology c]
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (F.pssInverseHomology c)
  rw [← hx]
  refine (homologyClass_eq_iff F.differential (x := F.pss x) _ (map_zero _)).2 ⟨0, ?_⟩
  rw [h, map_zero]
  exact (sub_self _).symm

/-- On homology the PSS map followed by the continuation map is the PSS map. -/
theorem continuation_pss_homology (c : F.morseHomology) :
    F.continuationHomology (F.pssHomology c) = F.pssHomology c := by
  have h := homologyMap_eq_of_homotopy (F.continuation.comp F.pss) F.pss
    (fun x => by
      show F.continuation (F.pss _) = F.differential (F.continuation (F.pss x))
      rw [(F.pssChainPath x).toEq, (F.continuationChainPath _).toEq])
    (fun x => (F.pssChainPath x).toEq) F.pssHomotopy fun x => (F.continuationPSSPath x).toEq
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
  exact DFunLike.congr_fun h (QuotientAddGroup.mk x)

/-- The continuation map is the identity on homology, because every class is in the image of the
PSS map. -/
theorem continuationHomology_eq_id (c : F.homology) : F.continuationHomology c = c := by
  rw [← F.pss_pssInverse_homology c, F.continuation_pss_homology]

/-- The continuation map doesn't raise the action. -/
theorem actionLevel_continuation_le (x : Gen) :
    F.actionLevel (F.continuation x) ≤ F.actionLevel x :=
  max_eq_right_iff.1 (F.filtrationPath x).toEq

/-- The boundary of the image of the PSS map, computed on the side of the manifold: first the
continuation map is a chain map, then the PSS map is one. -/
noncomputable def continuationToPSSPath (x : F.Morse) :
    Path (F.continuation (F.pss (F.morseDifferential x)))
      (F.differential (F.continuation (F.pss x))) :=
  Path.trans
    (Path.congrArg F.continuation (F.pssChainPath x))
    (F.continuationChainPath (F.pss x))

/-- Step witness: right-unit normalization for differential-square coherence. -/
noncomputable def differentialSquare_step (x : Gen) :
    Path.Step
      (Path.trans (F.differentialSquarePath x) (Path.refl F.zero))
      (F.differentialSquarePath x) :=
  Path.Step.trans_refl_right (F.differentialSquarePath x)

/-- The path `differentialSquarePath`, composed with the reflexive path, reduces to itself. -/
noncomputable def differentialSquare_rweq (x : Gen) :
    RwEq
      (Path.trans (F.differentialSquarePath x) (Path.refl F.zero))
      (F.differentialSquarePath x) :=
  rweq_of_step (F.differentialSquare_step x)

/-- Step witness: right-unit normalization for continuation chain compatibility. -/
noncomputable def continuationChain_step (x : Gen) :
    Path.Step
      (Path.trans (F.continuationChainPath x) (Path.refl (F.differential (F.continuation x))))
      (F.continuationChainPath x) :=
  Path.Step.trans_refl_right (F.continuationChainPath x)

/-- The path `continuationChainPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def continuationChain_rweq (x : Gen) :
    RwEq
      (Path.trans (F.continuationChainPath x) (Path.refl (F.differential (F.continuation x))))
      (F.continuationChainPath x) :=
  rweq_of_step (F.continuationChain_step x)

/-- Step witness: right-unit normalization for PSS chain compatibility. -/
noncomputable def pssChain_step (x : F.Morse) :
    Path.Step
      (Path.trans (F.pssChainPath x) (Path.refl (F.differential (F.pss x))))
      (F.pssChainPath x) :=
  Path.Step.trans_refl_right (F.pssChainPath x)

/-- The path `pssChainPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def pssChain_rweq (x : F.Morse) :
    RwEq
      (Path.trans (F.pssChainPath x) (Path.refl (F.differential (F.pss x))))
      (F.pssChainPath x) :=
  rweq_of_step (F.pssChain_step x)

/-- Step witness: right-unit normalization for the boundary of the image of the PSS map. -/
noncomputable def continuationToPSS_step (x : F.Morse) :
    Path.Step
      (Path.trans (F.continuationToPSSPath x)
      (Path.refl (F.differential (F.continuation (F.pss x)))))
      (F.continuationToPSSPath x) :=
  Path.Step.trans_refl_right (F.continuationToPSSPath x)

/-- The path `continuationToPSSPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def continuationToPSS_rweq (x : F.Morse) :
    RwEq
      (Path.trans (F.continuationToPSSPath x)
      (Path.refl (F.differential (F.continuation (F.pss x)))))
      (F.continuationToPSSPath x) :=
  rweq_of_step (F.continuationToPSS_step x)

/-- Step witness: right-unit normalization for continuation/PSS comparison. -/
noncomputable def continuationPSS_step (x : F.Morse) :
    Path.Step
      (Path.trans (F.continuationPSSPath x) (Path.refl
        (F.pss x + F.differential (F.pssHomotopy x) + F.pssHomotopy (F.morseDifferential x))))
      (F.continuationPSSPath x) :=
  Path.Step.trans_refl_right (F.continuationPSSPath x)

/-- The path `continuationPSSPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def continuationPSS_rweq (x : F.Morse) :
    RwEq
      (Path.trans (F.continuationPSSPath x) (Path.refl
        (F.pss x + F.differential (F.pssHomotopy x) + F.pssHomotopy (F.morseDifferential x))))
      (F.continuationPSSPath x) :=
  rweq_of_step (F.continuationPSS_step x)

/-- Step witness: left-unit normalization for filtration compatibility. -/
noncomputable def filtration_step (x : Gen) :
    Path.Step
      (Path.trans (Path.refl (max (F.actionLevel (F.continuation x)) (F.actionLevel x)))
      (F.filtrationPath x))
      (F.filtrationPath x) :=
  Path.Step.trans_refl_left (F.filtrationPath x)

/-- The reflexive path, composed with `filtrationPath`, reduces to `filtrationPath`. -/
noncomputable def filtration_rweq (x : Gen) :
    RwEq
      (Path.trans (Path.refl (max (F.actionLevel (F.continuation x)) (F.actionLevel x)))
      (F.filtrationPath x))
      (F.filtrationPath x) :=
  rweq_of_step (F.filtration_step x)

/-- The inverse of `continuationPSSPath`, composed with it, is trivial. -/
noncomputable def continuationPSS_cancel_rweq (x : F.Morse) :
    RwEq
      (Path.trans (Path.symm (F.continuationPSSPath x)) (F.continuationPSSPath x))
      (Path.refl
        (F.pss x + F.differential (F.pssHomotopy x) + F.pssHomotopy (F.morseDifferential x))) :=
  rweq_cmpA_inv_left (F.continuationPSSPath x)

/-- The inverse of `continuationToPSSPath`, composed with it, is trivial. -/
noncomputable def continuationToPSS_cancel_rweq (x : F.Morse) :
    RwEq
      (Path.trans (Path.symm (F.continuationToPSSPath x)) (F.continuationToPSSPath x))
      (Path.refl (F.differential (F.continuation (F.pss x)))) :=
  rweq_cmpA_inv_left (F.continuationToPSSPath x)

end FloerHomologyPathData

/-- The trivial model: all groups are zero. -/
noncomputable def trivialFloerHomologyPathData : FloerHomologyPathData PUnit.{u + 1} where
  Morse := PUnit
  morseDifferential := 0
  differential := 0
  continuation := 0
  pss := 0
  pssHomotopy := 0
  pssInverse := 0
  pssLeftHomotopy := 0
  pssRightHomotopy := 0
  actionLevel := fun _ => 0
  morseSquarePath := fun _ => Path.refl _
  differentialSquarePath := fun _ => Path.refl _
  continuationChainPath := fun _ => Path.refl _
  pssChainPath := fun _ => Path.refl _
  continuationPSSPath := fun _ => Path.refl _
  pssInverseChainPath := fun _ => Path.refl _
  pssLeftPath := fun _ => Path.refl _
  pssRightPath := fun _ => Path.refl _
  filtrationPath := fun _ => Path.refl 0

/-- With zero differentials there is no room for a homotopy: if the continuation map moves an
element of the image of the PSS map, the data don't exist. -/
theorem not_homotopic {Gen : Type u} [AddCommGroup Gen] (F : FloerHomologyPathData Gen)
    (h1 : F.differential = 0) (h2 : F.morseDifferential = 0) (x : F.Morse) :
    F.continuation (F.pss x) = F.pss x := by
  rw [(F.continuationPSSPath x).toEq, h1, h2]
  simp

end FloerHomologyPaths
end Floer
end ComputationalPaths
