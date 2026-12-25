/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Finsupp.Basic

/-!
# FI-modules

The category FI has the finite sets `{0, …, n - 1}` as objects and the injections as morphisms.
An FI-module is a functor from FI to abelian groups: a group `V n` for each `n` and a homomorphism
`V n → V m` for each injection. The functor laws are given by `Path`s, normalized by `Path.Step`
and compared by `RwEq`.

The record `FIModulePathData` also has a stable range. From there on the stabilization maps
`V n → V (n + 1)` are injective, and the images of `V n` under all injections generate `V (n + 1)`.
These are the first two conditions of representation stability of Church and Farb. The third one,
on the multiplicities of irreducible representations, isn't recorded.

## Key Results

- `FIHom.card_le`: a morphism from `n` to `m` exists only if `n ≤ m`
- `FIModulePathData.stabilizationNaturalityPath`: the stabilization is natural. This follows from
  the functor laws
- `FIModulePathData.transposition_stabilize`: exchanging the two new elements does nothing to an
  element that was stabilized twice
- `permutationModule`: the FI-module `n ↦ ℤⁿ`, which is stable from `n = 1` on
- `permutationModule_not_stable_zero`: it isn't stable from `n = 0` on

## References

- Church and Farb, "Representation theory and homological stability", Definition 1.1
- Church, Ellenberg and Farb, "FI-modules and stability for representations of symmetric groups"
-/

namespace ComputationalPaths
namespace RepStability
namespace FIModulePaths

open Path

universe u

/-- Domain-specific rewrite tags for FI-module coherence moves. -/
inductive FIModuleStep : Type
  | identity
  | composition
  | stabilization
  | central

/-- A morphism in FI from `{0, …, n - 1}` to `{0, …, m - 1}`: an injection. -/
@[ext] structure FIHom (n m : Nat) where
  map : Fin n → Fin m
  injective : Function.Injective map

namespace FIHom

/-- Identity FI morphism. -/
noncomputable def id (n : Nat) : FIHom n n where
  map := fun i => i
  injective := fun _ _ h => h

/-- Composition of FI morphisms. -/
noncomputable def comp {n m k : Nat} (f : FIHom n m) (g : FIHom m k) : FIHom n k where
  map := fun i => g.map (f.map i)
  injective := fun _ _ h => f.injective (g.injective h)

/-- The standard inclusion of `{0, …, n - 1}` in `{0, …, n}`. -/
def inclusion (n : Nat) : FIHom n (n + 1) where
  map := Fin.castSucc
  injective := Fin.castSucc_injective n

/-- An injection extended by sending the new element to the new element. -/
def extend {n m : Nat} (f : FIHom n m) : FIHom (n + 1) (m + 1) where
  map := Fin.lastCases (Fin.last m) fun i => (f.map i).castSucc
  injective := by
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · exact fun _ => rfl
    · intro h
      beta_reduce at h
      rw [Fin.lastCases_last, Fin.lastCases_castSucc] at h
      exact absurd h.symm (Fin.castSucc_lt_last _).ne
    · intro h
      beta_reduce at h
      rw [Fin.lastCases_last, Fin.lastCases_castSucc] at h
      exact absurd h (Fin.castSucc_lt_last _).ne
    · intro h
      beta_reduce at h
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc] at h
      rw [f.injective (Fin.castSucc_injective _ h)]

/-- Extending an injection commutes with the standard inclusions. -/
theorem comp_inclusion {n m : Nat} (f : FIHom n m) :
    comp f (inclusion m) = comp (inclusion n) (extend f) := by
  refine FIHom.ext (funext fun i => ?_)
  show (f.map i).castSucc = Fin.lastCases (Fin.last m) (fun i => (f.map i).castSucc) i.castSucc
  rw [Fin.lastCases_castSucc]

/-- The transposition of `i` and `j`. -/
def transposition {n : Nat} (i j : Fin n) : FIHom n n where
  map := Equiv.swap i j
  injective := (Equiv.swap i j).injective

/-- There is a morphism from `n` to `m` only if `n ≤ m`. -/
theorem card_le {n m : Nat} (f : FIHom n m) : n ≤ m := by
  simpa using Fintype.card_le_of_injective f.map f.injective

@[simp] theorem comp_id_left {n m : Nat} (f : FIHom n m) :
    comp (id n) f = f := by
  cases f
  rfl

@[simp] theorem comp_id_right {n m : Nat} (f : FIHom n m) :
    comp f (id m) = f := by
  cases f
  rfl

@[simp] theorem comp_assoc {n m k l : Nat}
    (f : FIHom n m) (g : FIHom m k) (h : FIHom k l) :
    comp (comp f g) h = comp f (comp g h) := by
  cases f
  cases g
  cases h
  rfl

/-- Path witness for left identity in FI composition. -/
noncomputable def comp_id_left_path {n m : Nat} (f : FIHom n m) :
    Path (comp (id n) f) f :=
  Path.stepChain (comp_id_left f)

/-- Path witness for right identity in FI composition. -/
noncomputable def comp_id_right_path {n m : Nat} (f : FIHom n m) :
    Path (comp f (id m)) f :=
  Path.stepChain (comp_id_right f)

/-- Path witness for associativity in FI composition. -/
noncomputable def comp_assoc_path {n m k l : Nat}
    (f : FIHom n m) (g : FIHom m k) (h : FIHom k l) :
    Path (comp (comp f g) h) (comp f (comp g h)) :=
  Path.stepChain (comp_assoc f g h)

/-- The path `comp_assoc_path`, composed with the reflexive path, reduces to itself. -/
noncomputable def comp_assoc_path_rweq {n m k l : Nat}
    (f : FIHom n m) (g : FIHom m k) (h : FIHom k l) :
    RwEq
      (Path.trans (comp_assoc_path f g h) (Path.refl (comp f (comp g h))))
      (comp_assoc_path f g h) :=
  rweq_cmpA_refl_right (comp_assoc_path f g h)

end FIHom

/-- An FI-module `V` over the integers with a stable range. -/
structure FIModulePathData (V : Nat → Type u) [∀ n, AddCommGroup (V n)] where
  action : {n m : Nat} → FIHom n m → V n →+ V m
  stableRange : Nat
  actionIdPath : ∀ (n : Nat) (x : V n), Path (action (FIHom.id n) x) x
  actionCompPath :
    ∀ {n m k : Nat} (f : FIHom n m) (g : FIHom m k) (x : V n),
      Path (action (FIHom.comp f g) x) (action g (action f x))
  /-- In the stable range the stabilization maps are injective. -/
  eventualStabilityPath :
    ∀ (n : Nat), stableRange ≤ n → ∀ x y : V n,
      Path (action (FIHom.inclusion n) x) (action (FIHom.inclusion n) y) → Path x y
  /-- In the stable range the images of `V n` under all injections generate `V (n + 1)`. -/
  eventualGeneration :
    ∀ (n : Nat), stableRange ≤ n →
      AddSubgroup.closure {y | ∃ (f : FIHom n (n + 1)) (x : V n), action f x = y} = ⊤

namespace FIModulePathData

variable {V : Nat → Type u} [∀ n, AddCommGroup (V n)]
variable (F : FIModulePathData V)

/-- The stabilization map `V n → V (n + 1)`, which is the action of the standard inclusion. -/
def stabilize (n : Nat) : V n →+ V (n + 1) := F.action (FIHom.inclusion n)

/-- The stabilization is natural. -/
noncomputable def stabilizationNaturalityPath {n m : Nat} (f : FIHom n m) (x : V n) :
    Path (F.stabilize m (F.action f x)) (F.action (FIHom.extend f) (F.stabilize n x)) :=
  Path.trans (Path.symm (F.actionCompPath f (FIHom.inclusion m) x))
    (Path.trans
      (Path.congrArg (fun g => F.action g x) (Path.stepChain (FIHom.comp_inclusion f)))
      (F.actionCompPath (FIHom.inclusion n) (FIHom.extend f) x))

/-- The exchange of the two new elements fixes the image of the twofold stabilization. -/
theorem transposition_stabilize (n : Nat) (x : V n) :
    F.action (FIHom.transposition (Fin.last n).castSucc (Fin.last (n + 1)))
      (F.stabilize (n + 1) (F.stabilize n x)) = F.stabilize (n + 1) (F.stabilize n x) := by
  have h : FIHom.comp (FIHom.comp (FIHom.inclusion n) (FIHom.inclusion (n + 1)))
      (FIHom.transposition (Fin.last n).castSucc (Fin.last (n + 1))) =
      FIHom.comp (FIHom.inclusion n) (FIHom.inclusion (n + 1)) := by
    refine FIHom.ext (funext fun i => ?_)
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
    · exact fun e => (Fin.castSucc_lt_last i).ne (Fin.castSucc_injective _ e)
    · exact (Fin.castSucc_lt_last _).ne
  have h1 : F.stabilize (n + 1) (F.stabilize n x) =
      F.action (FIHom.comp (FIHom.inclusion n) (FIHom.inclusion (n + 1))) x :=
    (F.actionCompPath _ _ x).toEq.symm
  rw [h1, ← (F.actionCompPath _ _ x).toEq, h]

/-- Composite FI-action comparison path. -/
noncomputable def actionCompositePath {n m k : Nat} (f : FIHom n m) (g : FIHom m k) (x : V n) :
    Path (F.action (FIHom.comp f g) x) (F.action g (F.action f x)) :=
  F.actionCompPath f g x

/-- Step witness: right-unit normalization for identity action coherence. -/
noncomputable def actionId_step (n : Nat) (x : V n) :
    Path.Step
      (Path.trans (F.actionIdPath n x) (Path.refl x))
      (F.actionIdPath n x) :=
  Path.Step.trans_refl_right (F.actionIdPath n x)

/-- The path `actionIdPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def actionId_rweq (n : Nat) (x : V n) :
    RwEq
      (Path.trans (F.actionIdPath n x) (Path.refl x))
      (F.actionIdPath n x) :=
  rweq_of_step (F.actionId_step n x)

/-- Step witness: left-unit normalization for stabilization naturality. -/
noncomputable def stabilizationNaturality_step {n m : Nat} (f : FIHom n m) (x : V n) :
    Path.Step
      (Path.trans (Path.refl (F.stabilize m (F.action f x))) (F.stabilizationNaturalityPath f x))
      (F.stabilizationNaturalityPath f x) :=
  Path.Step.trans_refl_left (F.stabilizationNaturalityPath f x)

/-- The reflexive path, composed with `stabilizationNaturalityPath`, reduces to
`stabilizationNaturalityPath`. -/
noncomputable def stabilizationNaturality_rweq {n m : Nat} (f : FIHom n m) (x : V n) :
    RwEq
      (Path.trans (Path.refl (F.stabilize m (F.action f x))) (F.stabilizationNaturalityPath f x))
      (F.stabilizationNaturalityPath f x) :=
  rweq_of_step (F.stabilizationNaturality_step f x)

/-- Step witness: right-unit normalization for eventual stability paths. -/
noncomputable def eventualStability_step (n : Nat) (hn : F.stableRange ≤ n) (x y : V n)
    (h : Path (F.stabilize n x) (F.stabilize n y)) :
    Path.Step
      (Path.trans (F.eventualStabilityPath n hn x y h) (Path.refl y))
      (F.eventualStabilityPath n hn x y h) :=
  Path.Step.trans_refl_right (F.eventualStabilityPath n hn x y h)

/-- The path `eventualStabilityPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def eventualStability_rweq (n : Nat) (hn : F.stableRange ≤ n) (x y : V n)
    (h : Path (F.stabilize n x) (F.stabilize n y)) :
    RwEq
      (Path.trans (F.eventualStabilityPath n hn x y h) (Path.refl y))
      (F.eventualStabilityPath n hn x y h) :=
  rweq_of_step (F.eventualStability_step n hn x y h)

/-- In the stable range the twofold stabilization is injective too. -/
noncomputable def eventualStability_twoStepPath (n : Nat) (hn : F.stableRange ≤ n) (x y : V n)
    (h : Path (F.stabilize (n + 1) (F.stabilize n x)) (F.stabilize (n + 1) (F.stabilize n y))) :
    Path x y :=
  F.eventualStabilityPath n hn x y
    (F.eventualStabilityPath (n + 1) (Nat.le_trans hn (Nat.le_succ n)) _ _ h)

/-- The path `eventualStability_twoStepPath`, composed with the reflexive path, reduces to itself.
-/
noncomputable def eventualStability_twoStep_rweq (n : Nat) (hn : F.stableRange ≤ n) (x y : V n)
    (h : Path (F.stabilize (n + 1) (F.stabilize n x)) (F.stabilize (n + 1) (F.stabilize n y))) :
    RwEq
      (Path.trans (F.eventualStability_twoStepPath n hn x y h) (Path.refl y))
      (F.eventualStability_twoStepPath n hn x y h) :=
  rweq_cmpA_refl_right (F.eventualStability_twoStepPath n hn x y h)

/-- The inverse of `eventualStability_twoStepPath`, composed with it, is trivial. -/
noncomputable def eventualStability_twoStep_cancel_rweq (n : Nat) (hn : F.stableRange ≤ n)
    (x y : V n)
    (h : Path (F.stabilize (n + 1) (F.stabilize n x)) (F.stabilize (n + 1) (F.stabilize n y))) :
    RwEq
      (Path.trans
        (Path.symm (F.eventualStability_twoStepPath n hn x y h))
        (F.eventualStability_twoStepPath n hn x y h))
      (Path.refl y) :=
  rweq_cmpA_inv_left (F.eventualStability_twoStepPath n hn x y h)

/-- Bridge comparing stabilization naturality at identity with action-id laws. -/
noncomputable def stabilizationIdBridgePath (n : Nat) (x : V n) :
    Path (F.stabilize n (F.action (FIHom.id n) x))
      (F.action (FIHom.id (n + 1)) (F.stabilize n x)) :=
  Path.trans
    (Path.congrArg (F.stabilize n) (F.actionIdPath n x))
    (Path.symm (F.actionIdPath (n + 1) (F.stabilize n x)))

/-- The inverse of `stabilizationIdBridgePath`, composed with it, is trivial. -/
noncomputable def stabilizationIdBridge_cancel_rweq (n : Nat) (x : V n) :
    RwEq
      (Path.trans
        (Path.symm (F.stabilizationIdBridgePath n x))
        (F.stabilizationIdBridgePath n x))
      (Path.refl (F.action (FIHom.id (n + 1)) (F.stabilize n x))) :=
  rweq_cmpA_inv_left (F.stabilizationIdBridgePath n x)

/-- The inverse of `actionCompPath`, composed with it, is trivial. -/
noncomputable def actionComposite_cancel_rweq {n m k : Nat}
    (f : FIHom n m) (g : FIHom m k) (x : V n) :
    RwEq
      (Path.trans (Path.symm (F.actionCompPath f g x)) (F.actionCompPath f g x))
      (Path.refl (F.action g (F.action f x))) :=
  rweq_cmpA_inv_left (F.actionCompPath f g x)

end FIModulePathData

/-- The trivial FI-module: all groups are zero. -/
noncomputable def trivialFIModulePathData : FIModulePathData (fun _ => PUnit.{u + 1}) where
  action := fun _ => 0
  stableRange := 0
  actionIdPath := fun _ _ => Path.refl _
  actionCompPath := fun _ _ _ => Path.refl _
  eventualStabilityPath := fun _ _ _ _ _ => Path.refl _
  eventualGeneration := fun _ _ => Subsingleton.elim _ _

/-! ## The permutation modules -/

/-- The groups `ℤⁿ`: an injection `f` sends the basis vector `eᵢ` to `e_{f i}`. This is stable from
`n = 1` on. -/
noncomputable def permutationModule : FIModulePathData (fun n => Fin n →₀ Int) where
  action := fun f => Finsupp.mapDomain.addMonoidHom f.map
  stableRange := 1
  actionIdPath := fun _ _ => Path.stepChain Finsupp.mapDomain_id
  actionCompPath := fun f g x => Path.stepChain
    (Finsupp.mapDomain_comp (f := f.map) (g := g.map) (v := x))
  eventualStabilityPath := fun n _ _ _ h =>
    Path.stepChain (Finsupp.mapDomain_injective (Fin.castSucc_injective n) h.toEq)
  eventualGeneration := by
    intro n hn
    refine (AddSubgroup.eq_top_iff' _).2 fun x => ?_
    rw [← Finsupp.sum_single x]
    refine sum_mem fun j _ => AddSubgroup.subset_closure ?_
    let i : Fin n := ⟨0, hn⟩
    exact ⟨FIHom.comp (FIHom.inclusion n) (FIHom.transposition i.castSucc j),
      Finsupp.single i (x j), Finsupp.mapDomain_single.trans
        (by rw [show (FIHom.comp (FIHom.inclusion n) (FIHom.transposition i.castSucc j)).map i = j
          from Equiv.swap_apply_left _ _])⟩

/-- The stable range can't start at 0: the group `ℤ⁰` is zero, so its images don't generate
`ℤ¹`. -/
theorem permutationModule_not_stable_zero :
    ¬ ∃ F : FIModulePathData (fun n => Fin n →₀ Int), F.stableRange = 0 := by
  rintro ⟨F, h⟩
  have h1 := F.eventualGeneration 0 h.le
  have h2 : AddSubgroup.closure
      {y | ∃ (f : FIHom 0 1) (x : Fin 0 →₀ Int), F.action f x = y} ≤ ⊥ := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro y ⟨f, x, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact AddSubgroup.zero_mem _
  have h3 : (Finsupp.single 0 1 : Fin 1 →₀ Int) ∈ (⊥ : AddSubgroup (Fin 1 →₀ Int)) :=
    h2 (h1 ▸ AddSubgroup.mem_top _)
  exact Finsupp.single_ne_zero.2 one_ne_zero (AddSubgroup.mem_bot.1 h3)

end FIModulePaths
end RepStability
end ComputationalPaths
