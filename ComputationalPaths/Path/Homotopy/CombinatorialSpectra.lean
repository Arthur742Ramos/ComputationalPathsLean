/-
# Combinatorial Spectra via Computational Paths

This module formalizes combinatorial models of spectra: symmetric sequences,
Day convolution, the levelwise and stable model structures, Ω-spectra
recognition, and smash product monoidal structure — all with Path-valued
coherence witnesses in the computational paths framework.

## Mathematical Background

Spectra can be modeled combinatorially via:

1. **Symmetric sequences**: functors Σ → Type where Σ is the category of
   finite sets and bijections; symmetric monoidal under Day convolution
2. **Day convolution**: (F ⊗_Day G)(n) = ∐_{p+q=n} Σ_n ×_{Σ_p×Σ_q} F(p) × G(q)
3. **Levelwise equivalences**: maps inducing equivalences at each level
4. **Stable equivalences**: maps inducing isomorphisms on homotopy groups π_n^s
5. **Ω-spectra recognition**: a spectrum E is an Ω-spectrum when
   E_n ≃ ΩE_{n+1} for all n
6. **Smash product**: symmetric monoidal structure on spectra via Day convolution

## Key Results

| Definition/Theorem          | Description                                    |
|----------------------------|------------------------------------------------|
| `SymmetricSequence`        | Symmetric sequence with Σ-action               |
| `DayConvolutionData`       | Day convolution product structure              |
| `LevelData`                | Level maps and structure maps                  |
| `OmegaSpectrumWitness`     | Ω-spectrum recognition data                    |
| `StableEquivalenceData`    | Stable equivalence with Path certificates      |
| `SmashProductData`         | Smash product monoidal structure               |
| `HomotopyGroupData`        | Stable homotopy groups π_n^s                   |
| `stable_equiv_of_omega`    | A stable equivalence of Ω-spectra is levelwise |
| `natSpectrum_not_omega`    | The spectrum `succ : ℕ → ℕ` is not an Ω-spectrum |
| `natToInt_stable`          | Its map to the Ω-spectrum `+1 : ℤ → ℤ` is a stable equivalence, but not levelwise |

The levels here are sets and the structure maps go from one level to the next.  There are
no suspensions, loop spaces or homotopy groups, so this is the theory of sequential sets,
which imitates the formal side of spectra.  "Ω-spectrum" means that the structure maps are
bijections, and "stable equivalence" means a bijection on `StablePoints`, the colimit of
the levels.  That colimit is not the stable `π₀` of a spectrum, which is the colimit of the
groups `π_n(E_n)` along suspension.  Fibrations are lifting conditions on points.

## References

- Hovey-Shipley-Smith, "Symmetric spectra"
- Mandell-May-Schwede-Shipley, "Model categories of diagram spectra"
- Schwede, "Symmetric spectra" (book project)
- Elmendorf-Kriz-Mandell-May, "Rings, Modules, and Algebras in Stable
  Homotopy Theory"
-/

import ComputationalPaths.Path.Basic.Core
import ComputationalPaths.Path.Algebra.GroupStructures
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.GroupTheory.Perm.Basic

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
structure SymmetricSequence (S : Type u) where
  level : Nat → Type u
  /-- Σ_n action on level n. -/
  sigma_action : (n : Nat) → PermAction n (level n)

/-- Equivariant map between symmetric sequences. -/
structure SymSeqMorphism (S : Type u) (src tgt : SymmetricSequence S) where
  map : (n : Nat) → src.level n → tgt.level n
  equivariant : ∀ (n : Nat) (g : Equiv.Perm (Fin n)) (x : src.level n),
    Path (map n ((src.sigma_action n).act g x)) ((tgt.sigma_action n).act g (map n x))

/-! ## Day Convolution -/

/-- Summand data for Day convolution at level n: splitting n = p + q. -/
structure DaySummand (S : Type u) (F G : SymmetricSequence S) (n : Nat) where
  p : Nat
  q : Nat
  split : p + q = n
  val_f : F.level p
  val_g : G.level q

/-- Day convolution product structure. -/
structure DayConvolutionData (S : Type u) (F G : SymmetricSequence S) where
  result : SymmetricSequence S
  /-- The convolution at level n is built from DaySummands. -/
  inject : (n : Nat) → DaySummand S F G n → result.level n
  /-- Universality: any compatible family factors through the convolution. -/
  factor : (n : Nat) → (T : Type u) → (f : DaySummand S F G n → T) →
    (result.level n → T)
  /-- The factorization restricts to the given family. -/
  factor_inject : ∀ (n : Nat) (T : Type u) (f : DaySummand S F G n → T)
    (s : DaySummand S F G n), Path (factor n T f (inject n s)) (f s)

/-- Day convolution unit: the sphere spectrum at level 0. -/
structure DayUnit (S : Type u) where
  unit_seq : SymmetricSequence S
  /-- The unit has a single point at level 0. -/
  unit_point : unit_seq.level 0
  /-- Level 0 has only that point. -/
  unit_unique : ∀ x : unit_seq.level 0, Path x unit_point
  /-- Higher levels are empty. -/
  higher_empty : ∀ n : Nat, unit_seq.level (n + 1) → False

/-! ## Level Structure and Structure Maps -/

/-- Level data for a sequential spectrum. -/
structure LevelData (S : Type u) where
  space : Nat → Type u
  /-- Structure map: ΣE_n → E_{n+1} -/
  structure_map : (n : Nat) → space n → space (n + 1)
  /-- Basepoint at each level. -/
  basepoint : (n : Nat) → space n

/-- Adjoint structure map: E_n → ΩE_{n+1}. -/
structure AdjointStructureMap (S : Type u) (ld : LevelData S) where
  adjoint : (n : Nat) → ld.space n → (ld.space (n + 1))
  /-- Coherence: adjoint relates to structure_map via Path. -/
  coherence : ∀ (n : Nat) (x : ld.space n),
    Path
      (adjoint n x) (ld.structure_map n x)

/-! ## Ω-Spectra -/

/-- Ω-spectrum recognition: the adjoint structure maps are equivalences. -/
structure OmegaSpectrumWitness (S : Type u) (ld : LevelData S) where
  adjoint_data : AdjointStructureMap S ld
  /-- The adjoint map has a retraction. -/
  retract : (n : Nat) → ld.space (n + 1) → ld.space n
  /-- retract ∘ adjoint ~ id -/
  section_retract : ∀ (n : Nat) (x : ld.space n),
    Path       (retract n (adjoint_data.adjoint n x)) x
  /-- adjoint ∘ retract ~ id -/
  retract_section : ∀ (n : Nat) (y : ld.space (n + 1)),
    Path
      (adjoint_data.adjoint n (retract n y)) y

/-- An Ω-spectrum is a level data together with the witness. -/
structure OmegaSpectrum (S : Type u) where
  levels : LevelData S
  witness : OmegaSpectrumWitness S levels

/-! ## Stable Homotopy Groups -/

/-- Stable homotopy group data at level n. -/
structure HomotopyGroupData (S : Type u) (ld : LevelData S) (n : Int) where
  carrier : Type u
  /-- Group structure. -/
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  /-- Group axioms with Path witnesses. -/
  add_assoc : ∀ (a b c : carrier),
    Path (add (add a b) c) (add a (add b c))
  add_zero : ∀ (a : carrier),
    Path (add a zero) a
  add_neg : ∀ (a : carrier),
    Path (add a (neg a)) zero
  /-- Commutativity for n ≥ 1 (abelian). -/
  add_comm : ∀ (a b : carrier),
    Path (add a b) (add b a)

/-- Suspension isomorphism on homotopy groups. -/
structure SuspensionIso (S : Type u) (ld : LevelData S)
    (n : Int) (πn πn1 : HomotopyGroupData S ld n) where
  iso_map : πn.carrier → πn1.carrier
  iso_inv : πn1.carrier → πn.carrier
  /-- Round-trip Path witnesses. -/
  left_inv : ∀ (x : πn.carrier),
    Path (iso_inv (iso_map x)) x
  right_inv : ∀ (y : πn1.carrier),
    Path (iso_map (iso_inv y)) y

/-! ## Stable Equivalences -/

/-- A map of spectra. -/
structure SpectrumMap (S : Type u) (src tgt : LevelData S) where
  level_map : (n : Nat) → src.space n → tgt.space n
  /-- Commutes with structure maps up to Path. -/
  structure_compat : ∀ (n : Nat) (x : src.space n),
    Path
      (tgt.structure_map n (level_map n x))
      (level_map (n + 1) (src.structure_map n x))

/-- Levelwise equivalence data. -/
structure LevelwiseEquivalence (S : Type u) (src tgt : LevelData S) extends
    SpectrumMap S src tgt where
  level_inv : (n : Nat) → tgt.space n → src.space n
  left_inv : ∀ (n : Nat) (x : src.space n),
    Path (level_inv n (level_map n x)) x
  right_inv : ∀ (n : Nat) (y : tgt.space n),
    Path (level_map n (level_inv n y)) y

/-- One application of a structure map. -/
def StableStep (S : Type u) (ld : LevelData S) (a b : Σ n, ld.space n) : Prop :=
  b = ⟨a.1 + 1, ld.structure_map a.1 a.2⟩

/-- The colimit of the levels along the structure maps. -/
def StablePoints (S : Type u) (ld : LevelData S) : Type u := Quot (StableStep S ld)

/-- The stable class of a point of level `n`. -/
def StablePoints.mk {S : Type u} {ld : LevelData S} (n : Nat) (x : ld.space n) :
    StablePoints S ld :=
  Quot.mk _ ⟨n, x⟩

/-- A structure map doesn't change the stable class. -/
theorem StablePoints.mk_structure_map {S : Type u} {ld : LevelData S} (n : Nat)
    (x : ld.space n) :
    StablePoints.mk (n + 1) (ld.structure_map n x) = StablePoints.mk n x :=
  (Quot.sound (r := StableStep S ld) (a := ⟨n, x⟩) rfl).symm

/-- The map on stable points induced by a map of spectra. -/
def SpectrumMap.stableMap {S : Type u} {src tgt : LevelData S} (f : SpectrumMap S src tgt) :
    StablePoints S src → StablePoints S tgt :=
  Quot.lift (fun a => StablePoints.mk a.1 (f.level_map a.1 a.2)) (by
    rintro ⟨n, x⟩ _ rfl
    show _ = StablePoints.mk (n + 1) (f.level_map (n + 1) (src.structure_map n x))
    rw [← (f.structure_compat n x).toEq, StablePoints.mk_structure_map])

/-- Stable equivalence: a map of spectra that is bijective on stable points. -/
structure StableEquivalenceData (S : Type u) (src tgt : LevelData S) extends
    SpectrumMap S src tgt where
  /-- The inverse on stable points. -/
  stable_inv : StablePoints S tgt → StablePoints S src
  stable_left_inv : ∀ x, Path (stable_inv (toSpectrumMap.stableMap x)) x
  stable_right_inv : ∀ y, Path (toSpectrumMap.stableMap (stable_inv y)) y

/-! ## Smash Product -/

/-- Smash product of two spectra. -/
structure SmashProductData (S : Type u) (E F : LevelData S) where
  result : LevelData S
  /-- The smash product at level n is built from E_p ∧ F_q. -/
  smash_map : (p q : Nat) → E.space p → F.space q → result.space (p + q)

/-- Smash product associativity RwEq. -/
structure SmashAssocRwEq (S : Type u) (E F G : LevelData S)
    (EF : SmashProductData S E F)
    (EFG_left : SmashProductData S EF.result G)
    (FG : SmashProductData S F G)
    (EFG_right : SmashProductData S E FG.result) where
  /-- Forward: (E ∧ F) ∧ G → E ∧ (F ∧ G) -/
  forward : (n : Nat) → EFG_left.result.space n → EFG_right.result.space n
  /-- Backward: E ∧ (F ∧ G) → (E ∧ F) ∧ G -/
  backward : (n : Nat) → EFG_right.result.space n → EFG_left.result.space n
  /-- Round-trip Path witnesses. -/
  round_left : ∀ (n : Nat) (x : EFG_left.result.space n),
    Path       (backward n (forward n x)) x
  round_right : ∀ (n : Nat) (y : EFG_right.result.space n),
    Path       (forward n (backward n y)) y

/-- Smash associativity: going there and back is the identity. -/
noncomputable def smash_assoc_coherence (S : Type u)
    (E F G : LevelData S)
    (EF : SmashProductData S E F)
    (EFG_left : SmashProductData S EF.result G)
    (FG : SmashProductData S F G)
    (EFG_right : SmashProductData S E FG.result)
    (rweq : SmashAssocRwEq S E F G EF EFG_left FG EFG_right)
    (n : Nat) (x : EFG_left.result.space n) :
    Path       (rweq.backward n (rweq.forward n x)) x :=
  rweq.round_left n x

/-! ## Spectrum Morphism Composition -/

/-- Identity spectrum map. -/
noncomputable def SpectrumMap.id (S : Type u) (ld : LevelData S) : SpectrumMap S ld ld :=
  { level_map := fun _ x => x
    structure_compat := fun _ _ => Path.refl _ }

/-- Composition of spectrum maps. -/
noncomputable def SpectrumMap.comp (S : Type u) {a b c : LevelData S}
    (f : SpectrumMap S a b) (g : SpectrumMap S b c) :
    SpectrumMap S a c :=
  { level_map := fun n x => g.level_map n (f.level_map n x)
    structure_compat := fun n x =>
      Path.trans
        (g.structure_compat n (f.level_map n x))
        (Path.congrArg (g.level_map (n + 1)) (f.structure_compat n x)) }

/-- A map of Ω-spectra commutes with the inverses of the structure maps. -/
noncomputable def omega_retract_natural (S : Type u) (E F : OmegaSpectrum S)
    (f : SpectrumMap S E.levels F.levels) (n : Nat) (y : E.levels.space (n + 1)) :
    Path (F.witness.retract n (f.level_map (n + 1) y))
      (f.level_map n (E.witness.retract n y)) :=
  Path.stepChain (by
    have hE := (E.witness.retract_section n y).toEq
    rw [(E.witness.adjoint_data.coherence n _).toEq] at hE
    have h := (F.witness.section_retract n (f.level_map n (E.witness.retract n y))).toEq
    rw [(F.witness.adjoint_data.coherence n _).toEq, (f.structure_compat n _).toEq, hE] at h
    exact h)

/-! ## Levelwise vs Stable Model Structure -/

/-- A levelwise surjection with a chosen section.  The levels are sets, so this stands in
for a levelwise fibration, without any homotopy lifting. -/
structure LevelwiseFibration (S : Type u) (src tgt : LevelData S) extends
    SpectrumMap S src tgt where
  level_inv_lift : (n : Nat) → tgt.space n → src.space n
  /-- The lift is a preimage. -/
  lifting : ∀ (n : Nat) (y : tgt.space n),
    Path (level_map n (level_inv_lift n y)) y

/-- A levelwise fibration for which each level of the source is the pullback of the next
level.  The pullback condition doesn't imply the levelwise one: the inclusion of a point in
a two-point set, with identities as structure maps, satisfies it. -/
structure StableFibration (S : Type u) (src tgt : LevelData S) extends
    LevelwiseFibration S src tgt where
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
theorem StableFibration.ext {S : Type u} {src tgt : LevelData S}
    (f : StableFibration S src tgt) (n : Nat) {s t : src.space n}
    (h : f.level_map n s = f.level_map n t)
    (h' : src.structure_map n s = src.structure_map n t) : s = t := by
  have key : ∀ y x (hy : f.level_map n s = y) (hx : src.structure_map n s = x)
      (e : tgt.structure_map n y = f.level_map (n + 1) x), f.desuspend n y x e = s := by
    rintro _ _ rfl rfl e
    exact (f.desuspend_self n s).toEq
  exact (key _ _ h h' (f.structure_compat n t).toEq).symm.trans (f.desuspend_self n t).toEq

/-- Between Ω-spectra, every levelwise fibration is a stable fibration. -/
noncomputable def LevelwiseFibration.stable_of_omega {S : Type u} (E F : OmegaSpectrum S)
    (f : LevelwiseFibration S E.levels F.levels) :
    StableFibration S E.levels F.levels where
  toLevelwiseFibration := f
  desuspend n _ x _ := E.witness.retract n x
  desuspend_level n y x h := Path.stepChain (by
    rw [← (omega_retract_natural S E F f.toSpectrumMap n x).toEq, ← h,
      ← (F.witness.adjoint_data.coherence n y).toEq]
    exact (F.witness.section_retract n y).toEq)
  desuspend_structure n _ x _ := Path.stepChain (by
    rw [← (E.witness.adjoint_data.coherence n _).toEq]
    exact (E.witness.retract_section n x).toEq)
  desuspend_self n s := Path.stepChain (by
    rw [← (E.witness.adjoint_data.coherence n s).toEq]
    exact (E.witness.section_retract n s).toEq)

/-- In an Ω-spectrum, move a point of level `n` down to level zero. -/
def OmegaSpectrumWitness.toZero {S : Type u} {ld : LevelData S}
    (w : OmegaSpectrumWitness S ld) : (n : Nat) → ld.space n → ld.space 0
  | 0, x => x
  | n + 1, x => w.toZero n (w.retract n x)

theorem OmegaSpectrumWitness.retract_structure_map {S : Type u} {ld : LevelData S}
    (w : OmegaSpectrumWitness S ld) (n : Nat) (x : ld.space n) :
    w.retract n (ld.structure_map n x) = x := by
  rw [← (w.adjoint_data.coherence n x).toEq]
  exact (w.section_retract n x).toEq

theorem OmegaSpectrumWitness.structure_map_retract {S : Type u} {ld : LevelData S}
    (w : OmegaSpectrumWitness S ld) (n : Nat) (y : ld.space (n + 1)) :
    ld.structure_map n (w.retract n y) = y := by
  rw [← (w.adjoint_data.coherence n _).toEq]
  exact (w.retract_section n y).toEq

theorem OmegaSpectrumWitness.toZero_injective {S : Type u} {ld : LevelData S}
    (w : OmegaSpectrumWitness S ld) (n : Nat) {x y : ld.space n}
    (h : w.toZero n x = w.toZero n y) : x = y := by
  induction n with
  | zero => exact h
  | succ n ih => rw [← w.structure_map_retract n x, ih h, w.structure_map_retract]

theorem OmegaSpectrumWitness.toZero_surjective {S : Type u} {ld : LevelData S}
    (w : OmegaSpectrumWitness S ld) (n : Nat) (z : ld.space 0) :
    ∃ x, w.toZero n x = z := by
  induction n with
  | zero => exact ⟨z, rfl⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨ld.structure_map n x, by rw [toZero, w.retract_structure_map, hx]⟩

/-- The stable points of an Ω-spectrum are the points of level zero. -/
def OmegaSpectrumWitness.stableToZero {S : Type u} {ld : LevelData S}
    (w : OmegaSpectrumWitness S ld) : StablePoints S ld → ld.space 0 :=
  Quot.lift (fun a => w.toZero a.1 a.2) (by
    rintro ⟨n, x⟩ _ rfl
    show _ = w.toZero n (w.retract n (ld.structure_map n x))
    rw [w.retract_structure_map])

theorem OmegaSpectrumWitness.mk_toZero {S : Type u} {ld : LevelData S}
    (w : OmegaSpectrumWitness S ld) (n : Nat) (x : ld.space n) :
    StablePoints.mk 0 (w.toZero n x) = StablePoints.mk n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [toZero, ih, ← StablePoints.mk_structure_map, w.structure_map_retract]

/-- Two points of one level of an Ω-spectrum are stably equal only if they are equal. -/
theorem OmegaSpectrumWitness.mk_injective {S : Type u} {ld : LevelData S}
    (w : OmegaSpectrumWitness S ld) (n : Nat) {x y : ld.space n}
    (h : StablePoints.mk n x = StablePoints.mk n y) : x = y :=
  w.toZero_injective n (_root_.congrArg w.stableToZero h)

/-- Every stable class of an Ω-spectrum has a representative in each level. -/
theorem OmegaSpectrumWitness.mk_surjective {S : Type u} {ld : LevelData S}
    (w : OmegaSpectrumWitness S ld) (n : Nat) (z : StablePoints S ld) :
    ∃ x, StablePoints.mk n x = z := by
  induction z using Quot.ind with
  | mk a =>
    obtain ⟨m, y⟩ := a
    obtain ⟨x, hx⟩ := w.toZero_surjective n (w.toZero m y)
    exact ⟨x, by rw [← w.mk_toZero, hx]; exact w.mk_toZero m y⟩

/-- Every stable equivalence between Ω-spectra is a levelwise equivalence. -/
theorem stable_equiv_of_omega (S : Type u) (E F : OmegaSpectrum S)
    (f : StableEquivalenceData S E.levels F.levels) (n : Nat) :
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
def intSpectrum : LevelData Unit where
  space _ := Int
  structure_map _ x := x + 1
  basepoint _ := 0

/-- `intSpectrum` is an Ω-spectrum. -/
noncomputable def intSpectrum_omega : OmegaSpectrumWitness Unit intSpectrum where
  adjoint_data :=
    { adjoint := fun _ (x : Int) => x + 1
      coherence := fun _ _ => Path.refl _ }
  retract := fun _ (x : Int) => x - 1
  section_retract := fun _ (x : Int) => Path.stepChain (Int.add_sub_cancel x 1)
  retract_section := fun _ (x : Int) => Path.stepChain (Int.sub_add_cancel x 1)

/-- The natural numbers in every level, with `x ↦ x + 1` as structure map. -/
def natSpectrum : LevelData Unit where
  space _ := Nat
  structure_map _ x := x + 1
  basepoint _ := 0

/-- `natSpectrum` is not an Ω-spectrum, because zero is not a successor. -/
theorem natSpectrum_not_omega (w : OmegaSpectrumWitness Unit natSpectrum) : False := by
  have h := w.structure_map_retract 0 (0 : Nat)
  exact Nat.succ_ne_zero _ h

/-- The inclusion of `natSpectrum` in `intSpectrum`. -/
noncomputable def natToInt : SpectrumMap Unit natSpectrum intSpectrum where
  level_map _ x := Int.ofNat x
  structure_compat _ _ := Path.refl _

/-- The integer `x - n` of a point `x` of level `n`. -/
def natStableToInt : StablePoints Unit natSpectrum → Int :=
  Quot.lift (fun a => Int.ofNat a.2 - a.1) (by
    have key : ∀ n x : Nat, (x : Int) - n = ((x + 1 : Nat) : Int) - ((n + 1 : Nat) : Int) := by
      omega
    rintro ⟨n, x⟩ _ rfl
    exact key n x)

/-- The stable point of `natSpectrum` with a given integer. -/
def intToNatStable : Int → StablePoints Unit natSpectrum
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
theorem natStable_left_inv (z : StablePoints Unit natSpectrum) :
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
noncomputable def natToInt_stable : StableEquivalenceData Unit natSpectrum intSpectrum where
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
