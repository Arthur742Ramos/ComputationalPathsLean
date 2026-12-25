/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.PostnikovTower
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Postnikov Systems and Decompositions

This module packages a lightweight notion of Postnikov systems in the
computational-paths setting.  We keep the data minimal: stages, projections,
and bonding maps whose compatibility is expressed with computational paths.
A companion decomposition structure adds sections that split each bond.

## Key Results

- `PostnikovSystem`: stages, projections, and Path-based bonding maps
- `postnikovSystem`: the canonical (identity) system
- `PostnikovDecomposition`: sections that split the bonds
- `bondFiber`: Path-based fiber of a bonding map
- `decomposition_iff`: a system has a decomposition exactly if its bonds are surjective
- `prefixTower`: the finite prefixes of a sequence of bits. The tower determines the sequence, no
  stage does, and each fiber of a bond has two points
- `collapsedTower_no_decomposition`: a system over the point without a decomposition

Nothing here asks a stage to be truncated, so these are towers of types under `A`, and the
homotopy groups of the stages play no role.

## References

- HoTT Book, Chapter 8 (Postnikov systems)
- May, "A Concise Course in Algebraic Topology", Chapter 22
-/

namespace ComputationalPaths
namespace Path
namespace PostnikovSystem

universe u

/-! ## Postnikov systems -/

/-- Data for a Postnikov system over a type `A`. -/
structure _root_.ComputationalPaths.Path.PostnikovSystem (A : Type u) where
  /-- The n-th stage. -/
  stage : Nat → Type u
  /-- Projection from the base to stage n. -/
  proj : (n : Nat) → A → stage n
  /-- Bonding map from stage (n+1) to stage n. -/
  bond : (n : Nat) → stage (n + 1) → stage n
  /-- Compatibility of projections with bonding maps. -/
  bond_comm : (n : Nat) → (a : A) →
    Path (bond n (proj (n + 1) a)) (proj n a)

/-- The canonical Postnikov system with every stage equal to `A`. -/
noncomputable def postnikovSystem (A : Type u) : PostnikovSystem A where
  stage := fun _ => A
  proj := fun _ => _root_.id
  bond := fun _ => _root_.id
  bond_comm := fun _ a => Path.refl a

@[simp] theorem postnikovSystem_proj (A : Type u) (n : Nat) (a : A) :
    (postnikovSystem A).proj n a = a := rfl

@[simp] theorem postnikovSystem_bond (A : Type u) (n : Nat) (a : A) :
    (postnikovSystem A).bond n a = a := rfl

/-! ## Fibers of bonding maps -/

/-- The fiber of a bonding map at a stage element. -/
noncomputable def bondFiber {A : Type u} (P : PostnikovSystem A) (n : Nat) (x : P.stage n) :
    Type u :=
  Sigma fun y : P.stage (n + 1) => Path (P.bond n y) x

/-- The fiber at the image of a basepoint. -/
noncomputable def bondFiberAt {A : Type u} (P : PostnikovSystem A) (n : Nat) (a : A) : Type u :=
  bondFiber P n (P.proj n a)

/-! ## Postnikov decompositions -/

/-- A Postnikov decomposition equips a Postnikov system with sections. -/
structure PostnikovDecomposition (A : Type u) extends PostnikovSystem A where
  /-- Section of the bonding map. -/
  sectionMap : (n : Nat) → stage n → stage (n + 1)
  /-- The section is a left inverse up to a path. -/
  section_left : (n : Nat) → (x : stage n) →
    Path (bond n (sectionMap n x)) x

/-- The canonical decomposition with identity sections. -/
noncomputable def postnikovDecomposition (A : Type u) : PostnikovDecomposition A :=
  { stage := fun _ => A
    proj := fun _ => _root_.id
    bond := fun _ => _root_.id
    bond_comm := fun _ a => Path.refl a
    sectionMap := fun _ => _root_.id
    section_left := fun _ x => Path.refl x }

@[simp] theorem postnikovDecomposition_sectionMap (A : Type u) (n : Nat) (a : A) :
    (postnikovDecomposition A).sectionMap n a = a := rfl

/-- The section yields a canonical point in each fiber. -/
noncomputable def bondFiberSection {A : Type u} (P : PostnikovDecomposition A) (n : Nat)
    (x : P.stage n) :
    bondFiber (P := P.toPostnikovSystem) n x :=
  ⟨P.sectionMap n x, P.section_left n x⟩

/-! ## Summary

We define Postnikov systems as towers of stages with Path-based bonding data,
add a decomposition structure with sections, and package the fibers together
with canonical points coming from sections.
-/

/-! ## Which systems have a decomposition -/

/-- A system has a decomposition exactly if all its bonds are surjective. -/
theorem decomposition_iff {A : Type u} (P : PostnikovSystem A) :
    (∃ D : PostnikovDecomposition A, D.toPostnikovSystem = P) ↔
      ∀ n, Function.Surjective (P.bond n) := by
  constructor
  · rintro ⟨D, rfl⟩ n x
    exact ⟨D.sectionMap n x, (D.section_left n x).toEq⟩
  · intro h
    exact ⟨{ P with
      sectionMap := fun n x => Classical.choose (h n x)
      section_left := fun n x => Path.stepChain (Classical.choose_spec (h n x)) }, rfl⟩

/-- The bond fiber over a point is inhabited exactly if the point is in the image of the bond. -/
theorem bondFiber_nonempty_iff {A : Type u} (P : PostnikovSystem A) (n : Nat) (x : P.stage n) :
    Nonempty (bondFiber P n x) ↔ ∃ y, P.bond n y = x :=
  ⟨fun ⟨y⟩ => ⟨y.1, y.2.toEq⟩, fun ⟨y, h⟩ => ⟨⟨y, Path.stepChain h⟩⟩⟩

/-! ## The prefixes of a sequence of bits -/

/-- Stage `n` holds the first `n` bits of a sequence, and a bond forgets the last bit. -/
noncomputable def prefixTower : PostnikovSystem (Nat → Bool) where
  stage n := Fin n → Bool
  proj _ s i := s i
  bond _ t i := t i.castSucc
  bond_comm _ _ := Path.refl _

/-- The prefixes determine the sequence. -/
theorem prefixTower_separates {s t : Nat → Bool}
    (h : ∀ n, prefixTower.proj n s = prefixTower.proj n t) : s = t :=
  funext fun n => congrFun (h (n + 1)) (Fin.last n)

/-- No single stage determines the sequence. -/
theorem prefixTower_stage_not_injective (n : Nat) :
    ¬ Function.Injective (prefixTower.proj n) := by
  intro h
  have h' : (fun _ => false : Nat → Bool) = fun k => decide (k = n) := by
    refine h (funext fun i => ?_)
    show false = decide ((i : Nat) = n)
    exact (decide_eq_false (Nat.ne_of_lt i.2)).symm
  have := congrFun h' n
  simp at this

/-- Two extensions of a prefix, one for each value of the new bit. -/
noncomputable def extendPrefix (n : Nat) (t : Fin n → Bool) (b : Bool) :
    bondFiber prefixTower n t :=
  ⟨Fin.snoc (α := fun _ => Bool) t b, Path.stepChain (funext fun i => by
    show Fin.snoc (α := fun _ => Bool) t b i.castSucc = t i
    simp)⟩

/-- The two extensions are different. -/
theorem extendPrefix_injective (n : Nat) (t : Fin n → Bool) :
    Function.Injective (extendPrefix n t) := by
  intro b c h
  have h' : Fin.snoc (α := fun _ => Bool) t b (Fin.last n) =
      Fin.snoc (α := fun _ => Bool) t c (Fin.last n) :=
    congrFun (_root_.congrArg Sigma.fst h) (Fin.last n)
  simpa using h'

/-- The prefix tower has a decomposition: new bits can be chosen freely. -/
theorem prefixTower_has_decomposition :
    ∃ D : PostnikovDecomposition (Nat → Bool), D.toPostnikovSystem = prefixTower :=
  (decomposition_iff _).2 fun n t => ⟨(extendPrefix n t false).1, (extendPrefix n t false).2.toEq⟩

/-! ## A system without a decomposition -/

/-- The point over a stage with two elements: the first bond misses `false`. -/
noncomputable def collapsedTower : PostnikovSystem Unit where
  stage n := match n with
    | 0 => Bool
    | _ + 1 => Unit
  proj n _ := match n with
    | 0 => true
    | _ + 1 => ()
  bond n _ := match n with
    | 0 => true
    | _ + 1 => ()
  bond_comm n _ := match n with
    | 0 => Path.refl true
    | _ + 1 => Path.refl ()

/-- The first bond is not surjective, so there is no decomposition. -/
theorem collapsedTower_no_decomposition :
    ¬ ∃ D : PostnikovDecomposition Unit, D.toPostnikovSystem = collapsedTower := by
  rw [decomposition_iff]
  intro h
  obtain ⟨_, hy⟩ := h 0 false
  exact Bool.noConfusion hy

end PostnikovSystem

end Path
end ComputationalPaths
