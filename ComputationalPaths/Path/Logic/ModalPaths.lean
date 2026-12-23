/-
# Modal Logic via Computational Paths

Kripke frames, the modal operators □ and ◇ on predicates of worlds, the axioms that
hold in reflexive, transitive, symmetric and Euclidean frames, and bisimulations.

The operators quantify over accessible worlds.  A computational path between two worlds
says that they are equal, which is not accessibility; along such a path modal truth is
transported (`transport_box`).

## Key Results

| Definition/Theorem                    | Description                              |
|--------------------------------------|------------------------------------------|
| `KripkeFrame`                        | Worlds with an accessibility relation    |
| `boxOp` / `diamondOp`               | Modal operators                          |
| `reflexive_frame_T`                  | T axiom from reflexive frames            |
| `transitive_frame_4`                 | Axiom 4 from transitive frames           |
| `symmetric_frame_B`                  | Axiom B from symmetric frames            |
| `euclidean_frame_5`                  | Axiom 5 from Euclidean frames            |
| `euclidean_of_axiom_5`               | Axiom 5 holds only in Euclidean frames   |
| `Bisimulation`                       | Relation with the zig and zag conditions |

## References

- Blackburn, de Rijke, Venema, "Modal Logic"
- Hughes & Cresswell, "A New Introduction to Modal Logic"
-/

import ComputationalPaths.Path.Basic

namespace ComputationalPaths
namespace Path
namespace Logic
namespace ModalPaths

universe u

/-! ## Kripke Frames -/

/-- A Kripke frame: a set of worlds with a decidable accessibility relation. -/
structure KripkeFrame (W : Type u) where
  /-- Accessibility relation between worlds. -/
  acc : W → W → Prop
  /-- Decidable accessibility (for computation). -/
  decAcc : DecidableRel acc := by infer_instance

/-- A reflexive Kripke frame (every world accesses itself). -/
structure ReflexiveFrame (W : Type u) extends KripkeFrame W where
  refl : ∀ w : W, acc w w

/-- A transitive Kripke frame. -/
structure TransitiveFrame (W : Type u) extends KripkeFrame W where
  trans : ∀ w₁ w₂ w₃ : W, acc w₁ w₂ → acc w₂ w₃ → acc w₁ w₃

/-- A symmetric Kripke frame. -/
structure SymmetricFrame (W : Type u) extends KripkeFrame W where
  symm : ∀ w₁ w₂ : W, acc w₁ w₂ → acc w₂ w₁

/-- An equivalence frame (S5): reflexive, transitive, symmetric. -/
structure EquivalenceFrame (W : Type u) extends KripkeFrame W where
  refl : ∀ w : W, acc w w
  trans : ∀ w₁ w₂ w₃ : W, acc w₁ w₂ → acc w₂ w₃ → acc w₁ w₃
  symm : ∀ w₁ w₂ : W, acc w₁ w₂ → acc w₂ w₁

/-- A Euclidean Kripke frame: worlds accessible from the same world access each other. -/
structure EuclideanFrame (W : Type u) extends KripkeFrame W where
  euclid : ∀ w₁ w₂ w₃ : W, acc w₁ w₂ → acc w₁ w₃ → acc w₂ w₃

/-- Every equivalence frame is Euclidean. -/
def EquivalenceFrame.toEuclideanFrame {W : Type u} (F : EquivalenceFrame W) :
    EuclideanFrame W where
  toKripkeFrame := F.toKripkeFrame
  euclid := fun w₁ w₂ w₃ h₂ h₃ => F.trans w₂ w₁ w₃ (F.symm w₁ w₂ h₂) h₃

/-- A Euclidean frame that isn't reflexive, so not an equivalence frame: `false` accesses
only `true`, and so does `true`. -/
def lookFrame : EuclideanFrame Bool where
  acc := fun _ w => w = true
  decAcc := fun _ w => inferInstanceAs (Decidable (w = true))
  euclid := fun _ _ _ _ h => h

theorem lookFrame_not_reflexive : ¬ ∀ w, lookFrame.acc w w :=
  fun h => Bool.noConfusion (show false = true from h false)

/-! ## Accessibility chains -/

/-- A chain of accessible worlds. -/
inductive AccPath {W : Type u} (F : KripkeFrame W) : W → W → Type u where
  | single : F.acc w₁ w₂ → AccPath F w₁ w₂
  | refl : AccPath F w w
  | chain : AccPath F w₁ w₂ → AccPath F w₂ w₃ → AccPath F w₁ w₃

/-- Length of an accessibility path. -/
noncomputable def AccPath.length {W : Type u} {F : KripkeFrame W} {w₁ w₂ : W} :
    AccPath F w₁ w₂ → Nat
  | single _ => 1
  | refl => 0
  | chain p q => p.length + q.length

/-- Reverse an accessibility path (requires symmetry). -/
noncomputable def AccPath.reverse {W : Type u} {F : SymmetricFrame W} {w₁ w₂ : W} :
    AccPath F.toKripkeFrame w₁ w₂ → AccPath F.toKripkeFrame w₂ w₁
  | single h => single (F.symm _ _ h)
  | refl => refl
  | chain p q => chain (reverse q) (reverse p)

/-! ## Modal Operators -/

/-- A valuation assigns truth values at worlds. -/
abbrev Valuation (W : Type u) := W → Prop

/-- Box operator: □φ holds at w iff φ holds at all accessible worlds. -/
noncomputable def boxOp {W : Type u} (F : KripkeFrame W) (φ : Valuation W) : Valuation W :=
  fun w => ∀ w' : W, F.acc w w' → φ w'

/-- Diamond operator: ◇φ holds at w iff φ holds at some accessible world. -/
noncomputable def diamondOp {W : Type u} (F : KripkeFrame W) (φ : Valuation W) : Valuation W :=
  fun w => ∃ w' : W, F.acc w w' ∧ φ w'

/-- Box-diamond duality: □φ ↔ ¬◇¬φ. -/
theorem box_diamond_dual {W : Type u} (F : KripkeFrame W) (φ : Valuation W)
    (w : W) :
    boxOp F φ w ↔ ¬ diamondOp F (fun w' => ¬ φ w') w := by
  constructor
  · intro hbox ⟨w', hacc, hneg⟩
    exact hneg (hbox w' hacc)
  · intro hndiam w' hacc
    exact Classical.byContradiction fun h => hndiam ⟨w', hacc, h⟩

/-- Diamond-box duality: ◇φ ↔ ¬□¬φ. -/
theorem diamond_box_dual {W : Type u} (F : KripkeFrame W) (φ : Valuation W)
    (w : W) :
    diamondOp F φ w ↔ ¬ boxOp F (fun w' => ¬ φ w') w := by
  constructor
  · intro ⟨w', hacc, hphi⟩ hbox
    exact hbox w' hacc hphi
  · intro hnbox
    exact Classical.byContradiction fun hndiam =>
      hnbox fun w' hacc hphi => hndiam ⟨w', hacc, hphi⟩

/-! ## Frame Conditions and Axioms -/

/-- T axiom: □φ → φ (from reflexive frames). -/
theorem reflexive_frame_T {W : Type u} (F : ReflexiveFrame W)
    (φ : Valuation W) (w : W) :
    boxOp F.toKripkeFrame φ w → φ w := by
  intro hbox
  exact hbox w (F.refl w)

/-- Axiom 4: □φ → □□φ (from transitive frames). -/
theorem transitive_frame_4 {W : Type u} (F : TransitiveFrame W)
    (φ : Valuation W) (w : W) :
    boxOp F.toKripkeFrame φ w → boxOp F.toKripkeFrame (boxOp F.toKripkeFrame φ) w := by
  intro hbox w₁ h₁ w₂ h₂
  exact hbox w₂ (F.trans w w₁ w₂ h₁ h₂)

/-- Axiom B: φ → □◇φ (from symmetric frames). -/
theorem symmetric_frame_B {W : Type u} (F : SymmetricFrame W)
    (φ : Valuation W) (w : W) :
    φ w → boxOp F.toKripkeFrame (diamondOp F.toKripkeFrame φ) w := by
  intro hphi w' hacc
  exact ⟨w, F.symm w w' hacc, hphi⟩

/-- Axiom 5: ◇φ → □◇φ (from Euclidean frames). -/
theorem euclidean_frame_5 {W : Type u} (F : EuclideanFrame W)
    (φ : Valuation W) (w : W) :
    diamondOp F.toKripkeFrame φ w → boxOp F.toKripkeFrame (diamondOp F.toKripkeFrame φ) w := by
  intro ⟨w', hacc, hphi⟩ w'' hacc'
  exact ⟨w', F.euclid w w'' w' hacc' hacc, hphi⟩

/-- If axiom 5 holds for all valuations, then the frame is Euclidean. -/
theorem euclidean_of_axiom_5 {W : Type u} (F : KripkeFrame W)
    (h : ∀ (φ : Valuation W) (w : W), diamondOp F φ w → boxOp F (diamondOp F φ) w)
    (w₁ w₂ w₃ : W) (h₂ : F.acc w₁ w₂) (h₃ : F.acc w₁ w₃) : F.acc w₂ w₃ := by
  obtain ⟨w, hacc, rfl⟩ := h (fun w => w = w₃) w₁ ⟨w₃, h₃, rfl⟩ w₂ h₂
  exact hacc

/-- K axiom: □(φ → ψ) → □φ → □ψ (for all frames). -/
theorem K_axiom {W : Type u} (F : KripkeFrame W)
    (φ ψ : Valuation W) (w : W) :
    boxOp F (fun w' => φ w' → ψ w') w → boxOp F φ w → boxOp F ψ w := by
  intro himpl hphi w' hacc
  exact himpl w' hacc (hphi w' hacc)

/-- Necessitation: if φ is valid, then □φ is valid. -/
theorem necessitation {W : Type u} (F : KripkeFrame W)
    (φ : Valuation W) (hvalid : ∀ w, φ w) :
    ∀ w, boxOp F φ w := by
  intro w w' _
  exact hvalid w'

/-! ## Box is Monotone -/

/-- Box preserves implication. -/
theorem box_monotone {W : Type u} (F : KripkeFrame W) (φ ψ : Valuation W)
    (h : ∀ w, φ w → ψ w) (w : W) :
    boxOp F φ w → boxOp F ψ w := by
  intro hbox w' hacc
  exact h w' (hbox w' hacc)

/-- Diamond preserves implication. -/
theorem diamond_monotone {W : Type u} (F : KripkeFrame W) (φ ψ : Valuation W)
    (h : ∀ w, φ w → ψ w) (w : W) :
    diamondOp F φ w → diamondOp F ψ w := by
  intro ⟨w', hacc, hphi⟩
  exact ⟨w', hacc, h w' hphi⟩

/-! ## Bisimulation -/

/-- A bisimulation between two Kripke frames.  Valuations aren't part of a frame; the
theorems below ask that they agree on related worlds. -/
structure Bisimulation {W₁ W₂ : Type u}
    (F₁ : KripkeFrame W₁) (F₂ : KripkeFrame W₂) where
  /-- The bisimulation relation. -/
  rel : W₁ → W₂ → Prop
  /-- Forward condition (zig): if related and w₁ accesses w₁',
      then w₂ accesses some w₂' related to w₁'. -/
  zig : ∀ w₁ w₂ w₁', rel w₁ w₂ → F₁.acc w₁ w₁' →
    ∃ w₂', F₂.acc w₂ w₂' ∧ rel w₁' w₂'
  /-- Backward condition (zag): if related and w₂ accesses w₂',
      then w₁ accesses some w₁' related to w₂'. -/
  zag : ∀ w₁ w₂ w₂', rel w₁ w₂ → F₂.acc w₂ w₂' →
    ∃ w₁', F₁.acc w₁ w₁' ∧ rel w₁' w₂'

/-- Identity bisimulation. -/
noncomputable def idBisimulation {W : Type u} (F : KripkeFrame W) :
    Bisimulation F F where
  rel := fun w₁ w₂ => w₁ = w₂
  zig := by
    intro w₁ w₂ w₁' heq hacc
    subst heq
    exact ⟨w₁', hacc, rfl⟩
  zag := by
    intro w₁ w₂ w₂' heq hacc
    subst heq
    exact ⟨w₂', hacc, rfl⟩

/-- Bisimulation preserves box truth. -/
theorem bisimulation_preserves_box {W₁ W₂ : Type u}
    {F₁ : KripkeFrame W₁} {F₂ : KripkeFrame W₂}
    (B : Bisimulation F₁ F₂)
    (φ₁ : Valuation W₁) (φ₂ : Valuation W₂)
    (hphi : ∀ w₁ w₂, B.rel w₁ w₂ → (φ₁ w₁ ↔ φ₂ w₂))
    (w₁ : W₁) (w₂ : W₂) (hrel : B.rel w₁ w₂) :
    boxOp F₁ φ₁ w₁ ↔ boxOp F₂ φ₂ w₂ := by
  constructor
  · intro hbox w₂' hacc₂
    obtain ⟨w₁', hacc₁, hrel'⟩ := B.zag w₁ w₂ w₂' hrel hacc₂
    exact (hphi w₁' w₂' hrel').mp (hbox w₁' hacc₁)
  · intro hbox w₁' hacc₁
    obtain ⟨w₂', hacc₂, hrel'⟩ := B.zig w₁ w₂ w₁' hrel hacc₁
    exact (hphi w₁' w₂' hrel').mpr (hbox w₂' hacc₂)

/-- Bisimulation preserves diamond truth. -/
theorem bisimulation_preserves_diamond {W₁ W₂ : Type u}
    {F₁ : KripkeFrame W₁} {F₂ : KripkeFrame W₂}
    (B : Bisimulation F₁ F₂)
    (φ₁ : Valuation W₁) (φ₂ : Valuation W₂)
    (hphi : ∀ w₁ w₂, B.rel w₁ w₂ → (φ₁ w₁ ↔ φ₂ w₂))
    (w₁ : W₁) (w₂ : W₂) (hrel : B.rel w₁ w₂) :
    diamondOp F₁ φ₁ w₁ ↔ diamondOp F₂ φ₂ w₂ := by
  constructor
  · intro ⟨w₁', hacc₁, hphi₁⟩
    obtain ⟨w₂', hacc₂, hrel'⟩ := B.zig w₁ w₂ w₁' hrel hacc₁
    exact ⟨w₂', hacc₂, (hphi w₁' w₂' hrel').mp hphi₁⟩
  · intro ⟨w₂', hacc₂, hphi₂⟩
    obtain ⟨w₁', hacc₁, hrel'⟩ := B.zag w₁ w₂ w₂' hrel hacc₂
    exact ⟨w₁', hacc₁, (hphi w₁' w₂' hrel').mpr hphi₂⟩

/-! ## Chains and paths between worlds -/

/-- The empty chain at a world.  Reflexivity of the frame isn't used. -/
noncomputable def refl_frame_self_path {W : Type u} (F : ReflexiveFrame W) (w : W) :
    AccPath F.toKripkeFrame w w := AccPath.refl

/-- Accessibility paths compose. -/
noncomputable def acc_path_compose {W : Type u} (F : KripkeFrame W)
    (w₁ w₂ w₃ : W) (p : AccPath F w₁ w₂) (q : AccPath F w₂ w₃) :
    AccPath F w₁ w₃ := AccPath.chain p q

/-- An accessible world is reached by a chain of length one.  Transitivity of the frame
isn't used. -/
noncomputable def trans_frame_path {W : Type u} (F : TransitiveFrame W)
    (w₁ w₂ : W) (h : F.toKripkeFrame.acc w₁ w₂) :
    AccPath F.toKripkeFrame w₁ w₂ := AccPath.single h

/-- A valuation has the same truth value at both ends of a path between worlds. -/
theorem valuation_congrArg {W : Type u} (φ : Valuation W)
    (w₁ w₂ : W) (p : Path w₁ w₂) :
    φ w₁ ↔ φ w₂ :=
  Iff.of_eq (Path.congrArg φ p).toEq

/-- Transport of modal truth along a path between worlds. -/
theorem transport_box {W : Type u} (F : KripkeFrame W)
    (φ : Valuation W) (w₁ w₂ : W) (p : Path w₁ w₂) :
    boxOp F φ w₁ → boxOp F φ w₂ :=
  Path.transport (D := boxOp F φ) p

/-- Box of conjunction distributes. -/
theorem box_conj_distrib {W : Type u} (F : KripkeFrame W)
    (φ ψ : Valuation W) (w : W) :
    boxOp F (fun w' => φ w' ∧ ψ w') w ↔ (boxOp F φ w ∧ boxOp F ψ w) := by
  constructor
  · intro h
    exact ⟨fun w' hw => (h w' hw).1, fun w' hw => (h w' hw).2⟩
  · intro ⟨h₁, h₂⟩ w' hw
    exact ⟨h₁ w' hw, h₂ w' hw⟩

/-- Diamond of disjunction distributes. -/
theorem diamond_disj_distrib {W : Type u} (F : KripkeFrame W)
    (φ ψ : Valuation W) (w : W) :
    diamondOp F (fun w' => φ w' ∨ ψ w') w ↔
      (diamondOp F φ w ∨ diamondOp F ψ w) := by
  constructor
  · intro ⟨w', hacc, hor⟩
    cases hor with
    | inl h => exact Or.inl ⟨w', hacc, h⟩
    | inr h => exact Or.inr ⟨w', hacc, h⟩
  · intro hor
    cases hor with
    | inl h =>
      obtain ⟨w', hacc, hphi⟩ := h
      exact ⟨w', hacc, Or.inl hphi⟩
    | inr h =>
      obtain ⟨w', hacc, hpsi⟩ := h
      exact ⟨w', hacc, Or.inr hpsi⟩

end ModalPaths
end Logic
end Path
end ComputationalPaths
