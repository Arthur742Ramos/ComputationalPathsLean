/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.GroupTheory.Perm.Basic

/-!
# Sequential sets as a model of spectra

A sequential set has a set `E_n` in each level and a map `E_n → E_{n+1}`.  It imitates the
formal side of a sequential spectrum: symmetric group actions on levels, Ω-spectra,
levelwise and stable equivalences, and fibrations.  All equations are witnessed by
computational paths or are equations of points.

## Key Results

| Definition/Theorem          | Description                                    |
|----------------------------|------------------------------------------------|
| `SymmetricSequence`        | Symmetric sequence with Σ-action               |
| `LevelData`                | Levels and structure maps                      |
| `OmegaSpectrumWitness`     | Inverses of the structure maps                 |
| `StableEquivalenceData`    | Stable equivalence with Path certificates      |
| `stable_equiv_of_omega`    | A stable equivalence of Ω-spectra is levelwise |
| `natSpectrum_not_omega`    | The spectrum `succ : ℕ → ℕ` is not an Ω-spectrum |
| `natToInt_stable`          | Its map to the Ω-spectrum `+1 : ℤ → ℤ` is a stable equivalence, but not levelwise |

The levels here are sets and the structure maps go from one level to the next.  There are
no suspensions, loop spaces or homotopy groups, so this is the theory of sequential sets.
"Ω-spectrum" means that the structure maps are bijections, and "stable equivalence" means a
bijection on `StablePoints`, the colimit of the levels.  That colimit is not the stable
`π₀` of a spectrum, which is the colimit of the groups `π_n(E_n)` along suspension.
Fibrations are lifting conditions on points.

## References

- Hovey-Shipley-Smith, "Symmetric spectra"
- Mandell-May-Schwede-Shipley, "Model categories of diagram spectra"
- Schwede, "Symmetric spectra" (book project)
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace CombinatorialSpectra

universe u

/-! ## Symmetric Sequences -/

/-- An action of the symmetric group on `n` letters. -/
structure PermAction (n : Nat) (α : Type u) where
  act : Equiv.Perm (Fin n) → α → α
  /-- The identity acts trivially. -/
  act_one : ∀ x : α, Path (act 1 x) x
  /-- A product acts as the composite. -/
  act_mul : ∀ (g h : Equiv.Perm (Fin n)) (x : α), Path (act (g * h) x) (act g (act h x))

/-- Every permutation acts by a bijection, with the action of the inverse as inverse. -/
theorem PermAction.act_bijective {n : Nat} {α : Type u} (A : PermAction n α)
    (g : Equiv.Perm (Fin n)) : Function.Bijective (A.act g) := by
  constructor
  · intro x y h
    have h' := _root_.congrArg (A.act g⁻¹) h
    rwa [← (A.act_mul _ _ _).toEq, ← (A.act_mul _ _ _).toEq, inv_mul_cancel,
      (A.act_one _).toEq, (A.act_one _).toEq] at h'
  · intro x
    refine ⟨A.act g⁻¹ x, ?_⟩
    rw [← (A.act_mul _ _ _).toEq, mul_inv_cancel, (A.act_one _).toEq]

/-- The symmetric group acting on the letters. -/
noncomputable def lettersAction (n : Nat) : PermAction n (Fin n) where
  act g := g
  act_one _ := Path.refl _
  act_mul _ _ _ := Path.refl _

/-- A symmetric sequence: a graded type with symmetric group action. -/
structure SymmetricSequence where
  level : Nat → Type u
  /-- Σ_n action on level n. -/
  sigma_action : (n : Nat) → PermAction n (level n)

/-- Equivariant map between symmetric sequences. -/
structure SymSeqMorphism (src tgt : SymmetricSequence.{u}) where
  map : (n : Nat) → src.level n → tgt.level n
  equivariant : ∀ (n : Nat) (g : Equiv.Perm (Fin n)) (x : src.level n),
    Path (map n ((src.sigma_action n).act g x)) ((tgt.sigma_action n).act g (map n x))

/-! ## Level Structure and Structure Maps -/

/-- Level data for a sequential spectrum. -/
structure LevelData where
  space : Nat → Type u
  /-- Structure map: E_n → E_{n+1} -/
  structure_map : (n : Nat) → space n → space (n + 1)

/-! ## Ω-Spectra -/

/-- Ω-spectrum recognition: each structure map has a two-sided inverse.  With no loop
spaces here, the structure map is its own adjoint. -/
structure OmegaSpectrumWitness (ld : LevelData.{u}) where
  /-- The inverse of the structure map. -/
  retract : (n : Nat) → ld.space (n + 1) → ld.space n
  /-- `retract` undoes the structure map. -/
  section_retract : ∀ (n : Nat) (x : ld.space n),
    Path (retract n (ld.structure_map n x)) x
  /-- The structure map undoes `retract`. -/
  retract_section : ∀ (n : Nat) (y : ld.space (n + 1)),
    Path (ld.structure_map n (retract n y)) y

/-- An Ω-spectrum is a level data together with the witness. -/
structure OmegaSpectrum where
  levels : LevelData.{u}
  witness : OmegaSpectrumWitness levels

/-! ## Stable Equivalences -/

/-- A map of spectra. -/
structure SpectrumMap (src tgt : LevelData.{u}) where
  level_map : (n : Nat) → src.space n → tgt.space n
  /-- Commutes with structure maps up to Path. -/
  structure_compat : ∀ (n : Nat) (x : src.space n),
    Path
      (tgt.structure_map n (level_map n x))
      (level_map (n + 1) (src.structure_map n x))

/-- Levelwise equivalence data. -/
structure LevelwiseEquivalence (src tgt : LevelData.{u}) extends
    SpectrumMap src tgt where
  level_inv : (n : Nat) → tgt.space n → src.space n
  left_inv : ∀ (n : Nat) (x : src.space n),
    Path (level_inv n (level_map n x)) x
  right_inv : ∀ (n : Nat) (y : tgt.space n),
    Path (level_map n (level_inv n y)) y

/-- One application of a structure map. -/
def StableStep (ld : LevelData.{u}) (a b : Σ n, ld.space n) : Prop :=
  b = ⟨a.1 + 1, ld.structure_map a.1 a.2⟩

/-- The colimit of the levels along the structure maps. -/
def StablePoints (ld : LevelData.{u}) : Type u := Quot (StableStep ld)

/-- The stable class of a point of level `n`. -/
def StablePoints.mk {ld : LevelData.{u}} (n : Nat) (x : ld.space n) :
    StablePoints ld :=
  Quot.mk _ ⟨n, x⟩

/-- A structure map doesn't change the stable class. -/
theorem StablePoints.mk_structure_map {ld : LevelData.{u}} (n : Nat)
    (x : ld.space n) :
    StablePoints.mk (n + 1) (ld.structure_map n x) = StablePoints.mk n x :=
  (Quot.sound (r := StableStep ld) (a := ⟨n, x⟩) rfl).symm

/-- The map on stable points induced by a map of spectra. -/
def SpectrumMap.stableMap {src tgt : LevelData.{u}} (f : SpectrumMap src tgt) :
    StablePoints src → StablePoints tgt :=
  Quot.lift (fun a => StablePoints.mk a.1 (f.level_map a.1 a.2)) (by
    rintro ⟨n, x⟩ _ rfl
    show _ = StablePoints.mk (n + 1) (f.level_map (n + 1) (src.structure_map n x))
    rw [← (f.structure_compat n x).toEq, StablePoints.mk_structure_map])

/-- Stable equivalence: a map of spectra that is bijective on stable points. -/
structure StableEquivalenceData (src tgt : LevelData.{u}) extends
    SpectrumMap src tgt where
  /-- The inverse on stable points. -/
  stable_inv : StablePoints tgt → StablePoints src
  stable_left_inv : ∀ x, Path (stable_inv (toSpectrumMap.stableMap x)) x
  stable_right_inv : ∀ y, Path (toSpectrumMap.stableMap (stable_inv y)) y

/-! ## Spectrum Morphism Composition -/

/-- Identity spectrum map. -/
noncomputable def SpectrumMap.id (ld : LevelData.{u}) : SpectrumMap ld ld :=
  { level_map := fun _ x => x
    structure_compat := fun _ _ => Path.refl _ }

/-- Composition of spectrum maps. -/
noncomputable def SpectrumMap.comp {a b c : LevelData.{u}} (f : SpectrumMap a b)
    (g : SpectrumMap b c) :
    SpectrumMap a c :=
  { level_map := fun n x => g.level_map n (f.level_map n x)
    structure_compat := fun n x =>
      Path.trans
        (g.structure_compat n (f.level_map n x))
        (Path.congrArg (g.level_map (n + 1)) (f.structure_compat n x)) }

/-- A map of Ω-spectra commutes with the inverses of the structure maps. -/
noncomputable def omega_retract_natural (E F : OmegaSpectrum.{u})
    (f : SpectrumMap E.levels F.levels) (n : Nat) (y : E.levels.space (n + 1)) :
    Path (F.witness.retract n (f.level_map (n + 1) y))
      (f.level_map n (E.witness.retract n y)) :=
  Path.stepChain (by
    have hE := (E.witness.retract_section n y).toEq
    have h := (F.witness.section_retract n (f.level_map n (E.witness.retract n y))).toEq
    rw [(f.structure_compat n _).toEq, hE] at h
    exact h)

/-! ## Levelwise vs Stable Model Structure -/

/-- A levelwise surjection with a chosen section.  The levels are sets, so this stands in
for a levelwise fibration, without any homotopy lifting. -/
structure LevelwiseFibration (src tgt : LevelData.{u}) extends
    SpectrumMap src tgt where
  level_inv_lift : (n : Nat) → tgt.space n → src.space n
  /-- The lift is a preimage. -/
  lifting : ∀ (n : Nat) (y : tgt.space n),
    Path (level_map n (level_inv_lift n y)) y

/-- A levelwise fibration for which each level of the source is the pullback of the next
level.  The pullback condition doesn't imply the levelwise one: the inclusion of a point in
a two-point set, with identities as structure maps, satisfies it. -/
structure StableFibration (src tgt : LevelData.{u}) extends
    LevelwiseFibration src tgt where
  /-- Each level of the source is the pullback of the next level along the structure map
  of the target. -/
  desuspend : (n : Nat) → (y : tgt.space n) → (x : src.space (n + 1)) →
    tgt.structure_map n y = level_map (n + 1) x → src.space n
  desuspend_level : ∀ n y x h, Path (level_map n (desuspend n y x h)) y
  desuspend_structure : ∀ n y x h, Path (src.structure_map n (desuspend n y x h)) x
  /-- The other round trip: a point is recovered from its two images.  With the two fields
  above, the comparison map to the pullback is a bijection. -/
  desuspend_self : ∀ n s, Path (desuspend n (level_map n s) (src.structure_map n s)
    (structure_compat n s).toEq) s

/-- A point of the source is determined by its images in the target and in the next
level. -/
theorem StableFibration.ext {src tgt : LevelData.{u}}
    (f : StableFibration src tgt) (n : Nat) {s t : src.space n}
    (h : f.level_map n s = f.level_map n t)
    (h' : src.structure_map n s = src.structure_map n t) : s = t := by
  have key : ∀ y x (hy : f.level_map n s = y) (hx : src.structure_map n s = x)
      (e : tgt.structure_map n y = f.level_map (n + 1) x), f.desuspend n y x e = s := by
    rintro _ _ rfl rfl e
    exact (f.desuspend_self n s).toEq
  exact (key _ _ h h' (f.structure_compat n t).toEq).symm.trans (f.desuspend_self n t).toEq

/-- Between Ω-spectra, every levelwise fibration is a stable fibration. -/
noncomputable def LevelwiseFibration.stable_of_omega (E F : OmegaSpectrum.{u})
    (f : LevelwiseFibration E.levels F.levels) :
    StableFibration E.levels F.levels where
  toLevelwiseFibration := f
  desuspend n _ x _ := E.witness.retract n x
  desuspend_level n y x h := Path.stepChain (by
    rw [← (omega_retract_natural E F f.toSpectrumMap n x).toEq, ← h]
    exact (F.witness.section_retract n y).toEq)
  desuspend_structure n _ x _ := E.witness.retract_section n x
  desuspend_self n s := E.witness.section_retract n s

/-- In an Ω-spectrum, move a point of level `n` down to level zero. -/
def OmegaSpectrumWitness.toZero {ld : LevelData.{u}}
    (w : OmegaSpectrumWitness ld) : (n : Nat) → ld.space n → ld.space 0
  | 0, x => x
  | n + 1, x => w.toZero n (w.retract n x)

theorem OmegaSpectrumWitness.toZero_injective {ld : LevelData.{u}}
    (w : OmegaSpectrumWitness ld) (n : Nat) {x y : ld.space n}
    (h : w.toZero n x = w.toZero n y) : x = y := by
  induction n with
  | zero => exact h
  | succ n ih => rw [← (w.retract_section n x).toEq, ih h, (w.retract_section n y).toEq]

theorem OmegaSpectrumWitness.toZero_surjective {ld : LevelData.{u}}
    (w : OmegaSpectrumWitness ld) (n : Nat) (z : ld.space 0) :
    ∃ x, w.toZero n x = z := by
  induction n with
  | zero => exact ⟨z, rfl⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨ld.structure_map n x, by rw [toZero, (w.section_retract n x).toEq, hx]⟩

/-- The stable points of an Ω-spectrum are the points of level zero. -/
def OmegaSpectrumWitness.stableToZero {ld : LevelData.{u}}
    (w : OmegaSpectrumWitness ld) : StablePoints ld → ld.space 0 :=
  Quot.lift (fun a => w.toZero a.1 a.2) (by
    rintro ⟨n, x⟩ _ rfl
    show _ = w.toZero n (w.retract n (ld.structure_map n x))
    rw [(w.section_retract n x).toEq])

theorem OmegaSpectrumWitness.mk_toZero {ld : LevelData.{u}}
    (w : OmegaSpectrumWitness ld) (n : Nat) (x : ld.space n) :
    StablePoints.mk 0 (w.toZero n x) = StablePoints.mk n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [toZero, ih, ← StablePoints.mk_structure_map, (w.retract_section n x).toEq]

/-- Two points of one level of an Ω-spectrum are stably equal only if they are equal. -/
theorem OmegaSpectrumWitness.mk_injective {ld : LevelData.{u}}
    (w : OmegaSpectrumWitness ld) (n : Nat) {x y : ld.space n}
    (h : StablePoints.mk n x = StablePoints.mk n y) : x = y :=
  w.toZero_injective n (_root_.congrArg w.stableToZero h)

/-- Every stable class of an Ω-spectrum has a representative in each level. -/
theorem OmegaSpectrumWitness.mk_surjective {ld : LevelData.{u}}
    (w : OmegaSpectrumWitness ld) (n : Nat) (z : StablePoints ld) :
    ∃ x, StablePoints.mk n x = z := by
  induction z using Quot.ind with
  | mk a =>
    obtain ⟨m, y⟩ := a
    obtain ⟨x, hx⟩ := w.toZero_surjective n (w.toZero m y)
    exact ⟨x, by rw [← w.mk_toZero, hx]; exact w.mk_toZero m y⟩

/-- Every stable equivalence between Ω-spectra is a levelwise equivalence. -/
theorem stable_equiv_of_omega (E F : OmegaSpectrum.{u})
    (f : StableEquivalenceData E.levels F.levels) (n : Nat) :
    (∀ x y, f.level_map n x = f.level_map n y → x = y) ∧
      ∀ z, ∃ x, f.level_map n x = z := by
  constructor
  · intro x y h
    apply E.witness.mk_injective n
    rw [← (f.stable_left_inv (StablePoints.mk n x)).toEq,
      ← (f.stable_left_inv (StablePoints.mk n y)).toEq]
    show f.stable_inv (StablePoints.mk n (f.level_map n x)) =
      f.stable_inv (StablePoints.mk n (f.level_map n y))
    rw [h]
  · intro z
    obtain ⟨x, hx⟩ := E.witness.mk_surjective n (f.stable_inv (StablePoints.mk n z))
    refine ⟨x, F.witness.mk_injective n ?_⟩
    have h := (f.stable_right_inv (StablePoints.mk n z)).toEq
    rw [← hx] at h
    exact h

/-! ## Two spectra of numbers -/

/-- The integers in every level, with `x ↦ x + 1` as structure map. -/
def intSpectrum : LevelData where
  space _ := Int
  structure_map _ x := x + 1

/-- `intSpectrum` is an Ω-spectrum. -/
noncomputable def intSpectrum_omega : OmegaSpectrumWitness intSpectrum where
  retract := fun _ (x : Int) => x - 1
  section_retract := fun _ (x : Int) => Path.stepChain (Int.add_sub_cancel x 1)
  retract_section := fun _ (x : Int) => Path.stepChain (Int.sub_add_cancel x 1)

/-- The natural numbers in every level, with `x ↦ x + 1` as structure map. -/
def natSpectrum : LevelData where
  space _ := Nat
  structure_map _ x := x + 1

/-- `natSpectrum` is not an Ω-spectrum, because zero is not a successor. -/
theorem natSpectrum_not_omega (w : OmegaSpectrumWitness natSpectrum) : False := by
  have h := (w.retract_section 0 (0 : Nat)).toEq
  exact Nat.succ_ne_zero _ h

/-- The inclusion of `natSpectrum` in `intSpectrum`. -/
noncomputable def natToInt : SpectrumMap natSpectrum intSpectrum where
  level_map _ x := Int.ofNat x
  structure_compat _ _ := Path.refl _

/-- The integer `x - n` of a point `x` of level `n`. -/
def natStableToInt : StablePoints natSpectrum → Int :=
  Quot.lift (fun a => Int.ofNat a.2 - a.1) (by
    have key : ∀ n x : Nat, (x : Int) - n = ((x + 1 : Nat) : Int) - ((n + 1 : Nat) : Int) := by
      omega
    rintro ⟨n, x⟩ _ rfl
    exact key n x)

/-- The stable point of `natSpectrum` with a given integer. -/
def intToNatStable : Int → StablePoints natSpectrum
  | .ofNat x => StablePoints.mk 0 x
  | .negSucc n => StablePoints.mk (n + 1) (0 : Nat)

theorem intToNatStable_sub (n x : Nat) :
    intToNatStable (Int.ofNat x - n) = StablePoints.mk (ld := natSpectrum) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    cases x with
    | zero =>
      show intToNatStable (0 - ((n + 1 : Nat) : Int)) = _
      rw [show (0 - ((n + 1 : Nat) : Int)) = Int.negSucc n by omega]
      rfl
    | succ x =>
      rw [show Int.ofNat (x + 1) - ((n + 1 : Nat) : Int) = Int.ofNat x - n by
        simp only [Int.ofNat_eq_natCast]; omega, ih]
      exact (StablePoints.mk_structure_map (ld := natSpectrum) n x).symm

/-- The stable points of `natSpectrum` are the integers. -/
theorem natStable_left_inv (z : StablePoints natSpectrum) :
    intToNatStable (natStableToInt z) = z := by
  induction z using Quot.ind with
  | mk a => exact intToNatStable_sub a.1 a.2

theorem intStable_eq (z : Int) :
    natToInt.stableMap (intToNatStable z) = StablePoints.mk (ld := intSpectrum) 0 z := by
  cases z with
  | ofNat x => rfl
  | negSucc n =>
    show StablePoints.mk (ld := intSpectrum) (n + 1) (0 : Int) = _
    rw [← intSpectrum_omega.mk_toZero (n + 1) (0 : Int)]
    have h : ∀ (n : Nat) (x : Int), intSpectrum_omega.toZero n x = (x - n : Int) := by
      intro n
      induction n with
      | zero => exact fun x => (Int.sub_zero x).symm
      | succ n ih =>
        intro x
        show intSpectrum_omega.toZero n (x - 1 : Int) = _
        rw [ih]
        show (x - 1 - n : Int) = x - ((n + 1 : Nat) : Int)
        omega
    rw [h, show ((0 : Int) - ((n + 1 : Nat) : Int)) = Int.negSucc n by omega]

/-- The inclusion of `natSpectrum` in `intSpectrum` is a stable equivalence. -/
noncomputable def natToInt_stable : StableEquivalenceData natSpectrum intSpectrum where
  toSpectrumMap := natToInt
  stable_inv := fun z => intToNatStable (intSpectrum_omega.stableToZero z)
  stable_left_inv := fun z => Path.stepChain (by
    obtain ⟨x, rfl⟩ : ∃ x, z = intToNatStable x := ⟨_, (natStable_left_inv z).symm⟩
    rw [intStable_eq]
    rfl)
  stable_right_inv := fun z => Path.stepChain (by
    obtain ⟨x, rfl⟩ := intSpectrum_omega.mk_surjective 0 z
    exact intStable_eq x)

/-- The inclusion is not surjective in any level.  So `stable_equiv_of_omega` needs an
Ω-spectrum as source. -/
theorem natToInt_not_levelwise (n : Nat) : ¬ ∀ z, ∃ x, natToInt.level_map n x = z := by
  intro h
  obtain ⟨x, hx⟩ := h (-1 : Int)
  exact absurd (show Int.ofNat x = -1 from hx) (by rintro ⟨⟩)

end CombinatorialSpectra
end Homotopy
end Path
end ComputationalPaths
