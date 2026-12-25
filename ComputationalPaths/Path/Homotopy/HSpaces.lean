/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import ComputationalPaths.Path.Homotopy.PointedMapCategory
import ComputationalPaths.Path.Homotopy.JamesConstruction
import ComputationalPaths.Path.Homotopy.SuspensionLoop

/-!
# H-spaces, co-H-spaces, and James splitting

H-spaces and co-H-spaces on pointed types, with all laws holding pointwise, and the
question when the raw loops of a suspension retract onto the James construction.

A co-H-space in this pointwise sense has only the basepoint (`CoHSpace.eq_pt`): the
comultiplication sends a point into one copy of `X` in the wedge, and the collapse map
that forgets that copy returns the basepoint.

## Key Results

- `HSpace`, `HSpaceAssoc`: multiplication/unit data for H-spaces
- `jamesHSpace`: the James construction under concatenation is an associative H-space
- `CoHSpace`, `CoHSpace.eq_pt`: co-H-spaces, which are trivial here
- `JamesSplittingData`: a retraction of raw suspension loops onto the James construction
- `jamesSplittingData_iff`: when such a retraction exists

The Eckmann-Hilton argument, which makes the fundamental group of an H-space abelian, is
`piOne_comm_of_interchange` in `Path/Homotopy/AbelianFundamentalGroup.lean`.  It is not
applied to the H-spaces of this file.

## References

- James, "Reduced product spaces"
- HoTT Book, Chapter 8
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace HSpaces

open PointedMapCategory

universe u

/-! ## H-spaces -/

variable {X : PtdType.{u}}

/-- An H-space structure on a pointed type. -/
structure HSpace (X : PtdType.{u}) where
  /-- Multiplication map. -/
  mul : PtdMap (PtdProduct X X) X
  /-- Left unit law. -/
  mul_left_unit : ∀ x, mul.toFun (X.pt, x) = x
  /-- Right unit law. -/
  mul_right_unit : ∀ x, mul.toFun (x, X.pt) = x

/-- Associativity data for an H-space. -/
structure HSpaceAssoc (X : PtdType.{u}) extends HSpace X where
  /-- Associativity law. -/
  mul_assoc : ∀ x y z,
    mul.toFun (mul.toFun (x, y), z) = mul.toFun (x, mul.toFun (y, z))

/-- Derived left-unit simplification after one multiplication step. -/
theorem HSpaceAssoc.mul_assoc_base_left (h : HSpaceAssoc X) (y z : X.carrier) :
    h.mul.toFun (h.mul.toFun (X.pt, y), z) = h.mul.toFun (y, z) := by
  rw [h.mul_left_unit]

/-- `Path` witness for the derived left-unit simplification. -/
noncomputable def HSpaceAssoc.mul_assoc_base_left_path (h : HSpaceAssoc X) (y z : X.carrier) :
    Path (h.mul.toFun (h.mul.toFun (X.pt, y), z)) (h.mul.toFun (y, z)) :=
  Path.stepChain (HSpaceAssoc.mul_assoc_base_left h y z)

/-- Derived right-unit simplification after one multiplication step. -/
theorem HSpaceAssoc.mul_assoc_base_right (h : HSpaceAssoc X) (x y : X.carrier) :
    h.mul.toFun (h.mul.toFun (x, y), X.pt) = h.mul.toFun (x, y) := by
  rw [h.mul_right_unit]

/-- `Path` witness for the derived right-unit simplification. -/
noncomputable def HSpaceAssoc.mul_assoc_base_right_path (h : HSpaceAssoc X) (x y : X.carrier) :
    Path (h.mul.toFun (h.mul.toFun (x, y), X.pt)) (h.mul.toFun (x, y)) :=
  Path.stepChain (HSpaceAssoc.mul_assoc_base_right h x y)

/-! ## The James construction as an H-space -/

/-- Concatenation makes the James construction an associative H-space. -/
noncomputable def jamesHSpace (X : SuspensionLoop.Pointed) :
    HSpaceAssoc.{u} ⟨JamesConstruction.JamesConstruction X, JamesConstruction.jamesBase X⟩ where
  mul :=
    { toFun := fun p => JamesConstruction.jamesMul X p.1 p.2
      map_pt := JamesConstruction.jamesMul_base_left X _ }
  mul_left_unit := JamesConstruction.jamesMul_base_left X
  mul_right_unit := JamesConstruction.jamesMul_base_right X
  mul_assoc := JamesConstruction.jamesMul_assoc X

/-! ## Co-H-spaces -/

/-- The map `X ∨ X → X` that is the identity on the left copy and sends the right copy to
the basepoint. -/
def collapseRight (X : PtdType.{u}) : PtdMap (PtdCoproduct X X) X where
  toFun := Quot.lift (Sum.elim id (fun _ => X.pt)) fun _ _ h => by cases h <;> rfl
  map_pt := rfl

/-- The map `X ∨ X → X` that sends the left copy to the basepoint and is the identity on
the right copy. -/
def collapseLeft (X : PtdType.{u}) : PtdMap (PtdCoproduct X X) X where
  toFun := Quot.lift (Sum.elim (fun _ => X.pt) id) fun _ _ h => by cases h <;> rfl
  map_pt := rfl

/-- A co-H-space structure on a pointed type: a comultiplication into the wedge that both
collapse maps undo. -/
structure CoHSpace (X : PtdType.{u}) where
  /-- Comultiplication map. -/
  comul : PtdMap X (PtdCoproduct X X)
  /-- Collapsing the right copy after the comultiplication is the identity. -/
  collapseRight_comul : PtdMap.comp (collapseRight X) comul = PtdMap.id X
  /-- Collapsing the left copy after the comultiplication is the identity. -/
  collapseLeft_comul : PtdMap.comp (collapseLeft X) comul = PtdMap.id X

/-- A co-H-space in this pointwise sense has only the basepoint. -/
theorem CoHSpace.eq_pt {X : PtdType.{u}} (h : CoHSpace X) (x : X.carrier) : x = X.pt := by
  have hr : (collapseRight X).toFun (h.comul.toFun x) = x :=
    _root_.congrArg (fun f : PtdMap X X => f.toFun x) h.collapseRight_comul
  have hl : (collapseLeft X).toFun (h.comul.toFun x) = x :=
    _root_.congrArg (fun f : PtdMap X X => f.toFun x) h.collapseLeft_comul
  revert hr hl
  refine Quot.inductionOn (h.comul.toFun x) ?_
  rintro (a | b) hr hl
  · exact hl.symm
  · exact hr.symm

/-! ## James splitting -/

/-- Loop space of the suspension of a pointed type. -/
abbrev jamesLoop (X : SuspensionLoop.Pointed) : Type u :=
  LoopSpace (SuspensionLoop.Suspension X.carrier)
    (SuspensionLoop.Suspension.north (X := X.carrier))

/-- Data packaging a James splitting: a retraction of the raw loops of the suspension
onto the James construction.  The James map is not an equivalence onto raw loops
(`jamesToLoop_not_surjective`), because raw loops carry arbitrary traces. -/
structure JamesSplittingData (X : SuspensionLoop.Pointed) where
  /-- The retraction. -/
  retract : jamesLoop X → JamesConstruction.JamesConstruction X
  /-- It undoes the James map. -/
  retract_toLoop : ∀ j : JamesConstruction.JamesConstruction X,
    Path (retract (JamesConstruction.jamesToLoop X j)) j

/-- The loop of a word records two steps for each letter. -/
theorem loopOfList_length (X : SuspensionLoop.Pointed) (l : List X.carrier) :
    (JamesConstruction.loopOfList X l).steps.length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have h : (JamesConstruction.loopOfList X (x :: xs)).steps.length =
        2 + (JamesConstruction.loopOfList X xs).steps.length := by
      change (Path.trans (JamesConstruction.loopOfElem X x) _).steps.length = _
      simp only [Path.trans, List.length_append]
      rfl
    rw [h, ih, List.length_cons]
    omega

/-- The James map misses the loop at the north pole that records one step. -/
theorem jamesToLoop_not_surjective (X : SuspensionLoop.Pointed) :
    ¬ ∀ l : jamesLoop X, ∃ j, JamesConstruction.jamesToLoop X j = l := by
  intro h
  obtain ⟨j, hj⟩ := h (Path.mk [⟨_, SuspensionLoop.Suspension.north (X := X.carrier), rfl⟩] rfl)
  induction j using Quot.ind with
  | mk l =>
    have h₁ := _root_.congrArg (fun p : jamesLoop X => p.steps.length) hj
    have h₂ := loopOfList_length X (JamesConstruction.reduceList X.pt l)
    have h₃ : (JamesConstruction.loopOfList X
      (JamesConstruction.reduceList X.pt l)).steps.length = 1 := h₁
    omega

/-- Reduced words are an invariant of the James construction. -/
noncomputable def jamesWord (X : SuspensionLoop.Pointed) :
    JamesConstruction.JamesConstruction X → List X.carrier :=
  Quot.lift (JamesConstruction.reduceList X.pt) fun _ _ h => h

/-- A reduced word doesn't contain the basepoint. -/
theorem not_mem_reduceList {A : Type u} (a₀ : A) (l : List A) :
    a₀ ∉ JamesConstruction.reduceList a₀ l := by
  induction l with
  | nil => simp [JamesConstruction.reduceList]
  | cons x xs ih =>
    by_cases h : x = a₀
    · simpa [JamesConstruction.reduceList, h] using ih
    · simp [JamesConstruction.reduceList, h, ih, Ne.symm h]

/-- The raw loops of the suspension retract onto the James construction exactly when
`X` has at most one point besides the basepoint.  All meridians record the same
step, so the James map confuses any two other points. -/
theorem jamesSplittingData_iff (X : SuspensionLoop.Pointed) :
    Nonempty (JamesSplittingData X) ↔
      ∀ x y : X.carrier, x ≠ X.pt → y ≠ X.pt → x = y := by
  constructor
  · rintro ⟨data⟩ x y hx hy
    have rx : JamesConstruction.reduceList X.pt [x] = [x] := by
      simp [JamesConstruction.reduceList, hx]
    have ry : JamesConstruction.reduceList X.pt [y] = [y] := by
      simp [JamesConstruction.reduceList, hy]
    have h : JamesConstruction.jamesToLoop X (Quot.mk _ [x]) =
        JamesConstruction.jamesToLoop X (Quot.mk _ [y]) := by
      change JamesConstruction.loopOfList X (JamesConstruction.reduceList X.pt [x]) =
        JamesConstruction.loopOfList X (JamesConstruction.reduceList X.pt [y])
      rw [rx, ry]
      rfl
    have h' := (data.retract_toLoop (Quot.mk _ [x])).toEq.symm.trans
      ((_root_.congrArg data.retract h).trans (data.retract_toLoop (Quot.mk _ [y])).toEq)
    have h'' : JamesConstruction.reduceList X.pt [x] =
        JamesConstruction.reduceList X.pt [y] := _root_.congrArg (jamesWord X) h'
    rw [rx, ry] at h''
    exact List.head_eq_of_cons_eq h''
  · intro hX
    have words : ∀ l₁ l₂ : List X.carrier, X.pt ∉ l₁ → X.pt ∉ l₂ →
        l₁.length = l₂.length → l₁ = l₂ := by
      intro l₁
      induction l₁ with
      | nil => intro l₂ _ _ h; exact (List.length_eq_zero_iff.mp h.symm).symm
      | cons x xs ih =>
        intro l₂ h₁ h₂ h
        cases l₂ with
        | nil => simp at h
        | cons y ys =>
          simp only [List.mem_cons, not_or] at h₁ h₂
          rw [hX x y (Ne.symm h₁.1) (Ne.symm h₂.1), ih ys h₁.2 h₂.2 (by simpa using h)]
    have inj : ∀ j k, JamesConstruction.jamesToLoop X j =
        JamesConstruction.jamesToLoop X k → j = k := by
      intro j k
      induction j using Quot.ind with
      | mk l₁ =>
        induction k using Quot.ind with
        | mk l₂ =>
          intro h
          apply Quot.sound
          have h₁ := loopOfList_length X (JamesConstruction.reduceList X.pt l₁)
          have h₂ := loopOfList_length X (JamesConstruction.reduceList X.pt l₂)
          have h₃ : (JamesConstruction.loopOfList X
              (JamesConstruction.reduceList X.pt l₁)).steps.length =
              (JamesConstruction.loopOfList X
                (JamesConstruction.reduceList X.pt l₂)).steps.length :=
            _root_.congrArg (fun p : jamesLoop X => p.steps.length) h
          exact words _ _ (not_mem_reduceList _ _) (not_mem_reduceList _ _) (by omega)
    classical
    exact ⟨{
      retract := fun l =>
        if h : ∃ j, JamesConstruction.jamesToLoop X j = l then Classical.choose h
        else JamesConstruction.jamesBase X
      retract_toLoop := fun j => Path.ofEq (by
        have h : ∃ k, JamesConstruction.jamesToLoop X k =
          JamesConstruction.jamesToLoop X j := ⟨j, rfl⟩
        rw [dif_pos h]
        exact inj _ _ (Classical.choose_spec h)) }⟩

end HSpaces
end Homotopy
end Path
end ComputationalPaths
