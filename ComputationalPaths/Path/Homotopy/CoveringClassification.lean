/-
# Covering Space Classification

This module studies the stabilizer of a fiber point under the action of loops on
the fiber, and deck transformations. The classification of connected coverings by
subgroups of the fundamental group is not proved here, and in this setting it has no
content: `π₁(A, a)` has one element (`PiOne.eq_id`), a connected total space has at most
one point (`ConnectedCovering.eq`), and every covering is normal (`isNormalCovering_of_isCovering`).
For coverings of a graph the uniqueness half is `classification_same_stabilizer` in
`CoveringDeep`.

## Key Results

- `coveringLoopLifts`: the loops that fix the chosen fiber point, with closure under
  composition and inverses. `coveringLoopLiftsHom` in `FundamentalGroupoid` is the
  same predicate on classes of loops.
- `fiberAutAtPoint`: a permutation of one fiber, extended by the identity to a deck
  transformation
- `isNormalCovering_of_isCovering`: every covering in the sense of `IsCovering` is normal
- Path witnesses for lifting properties
- Transport coherence for covering maps

## References

- Hatcher, *Algebraic Topology*, Section 1.3
- HoTT Book, Chapter 8.4
- Brown, *Topology and Groupoids*
-/

import ComputationalPaths.Path.Homotopy.CoveringPathLifting
import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths
namespace Path
namespace CoveringClassification

open CoveringSpace

universe u

variable {A : Type u}

/-! ## Connected covering spaces -/

/-- A connected covering space: a covering where the total space is path-connected
    (modeled as: for any two total-space points, there exists a path). -/
structure ConnectedCovering (P : A → Type u) extends IsCovering P where
  /-- The total space is path-connected: any two points are connected by a path. -/
  connected : ∀ (x y : TotalSpace P), Nonempty (Path x y)

/-- The total space of a connected covering has at most one point, because a path contains
an equality of its endpoints. -/
theorem ConnectedCovering.eq {P : A → Type u} (h : ConnectedCovering P) (x y : TotalSpace P) :
    x = y :=
  let ⟨p⟩ := h.connected x y
  p.toEq

/-- A pointed covering space: a covering with a chosen basepoint in the fiber. -/
structure PointedCovering (P : A → Type u) (a : A) extends IsCovering P where
  /-- The chosen basepoint in the fiber over a. -/
  basepoint : P a

/-! ## Subgroup associated to a covering -/

/-- The loop `l` lifts to a loop at the basepoint: transport along `l` fixes the
    basepoint of the fiber. -/
noncomputable def coveringLoopLifts {P : A → Type u} {a : A}
    (pc : PointedCovering P a) (l : LoopSpace A a) : Prop :=
  loopAction l pc.basepoint = pc.basepoint

/-- coveringLoopLifts respects RwEq of loops. -/
noncomputable def coveringLoopLifts_respects_rweq {P : A → Type u} {a : A}
    (pc : PointedCovering P a)
    {l₁ l₂ : LoopSpace A a} (h : RwEq l₁ l₂) :
    coveringLoopLifts pc l₁ ↔ coveringLoopLifts pc l₂ := by
  unfold coveringLoopLifts
  rw [loopAction_respects_rweq h]

/-- The identity loop always lifts to the basepoint. -/
theorem coveringLoopLifts_refl {P : A → Type u} {a : A}
    (pc : PointedCovering P a) :
    coveringLoopLifts pc (Path.refl a) := by
  unfold coveringLoopLifts loopAction fiberTransport
  rfl

/-- If a loop lifts, its reverse lifts. -/
theorem coveringLoopLifts_symm {P : A → Type u} {a : A}
    (pc : PointedCovering P a) (l : LoopSpace A a)
    (hl : coveringLoopLifts pc l) :
    coveringLoopLifts pc (Path.symm l) := by
  unfold coveringLoopLifts loopAction fiberTransport at *
  have : Path.transport (Path.symm l) (Path.transport l pc.basepoint) = pc.basepoint :=
    Path.transport_symm_left l pc.basepoint
  rw [← hl] at this
  rw [Path.transport_symm_left] at this
  exact this

/-- If two loops lift, their composition lifts. -/
theorem coveringLoopLifts_trans {P : A → Type u} {a : A}
    (pc : PointedCovering P a) (l₁ l₂ : LoopSpace A a)
    (h₁ : coveringLoopLifts pc l₁) (h₂ : coveringLoopLifts pc l₂) :
    coveringLoopLifts pc (Path.trans l₁ l₂) := by
  unfold coveringLoopLifts loopAction fiberTransport at *
  rw [Path.transport_trans]
  rw [h₁, h₂]

/-! ## Path witnesses for lifting properties -/

/-- Path witness: identity loop lifts to basepoint. -/
noncomputable def coveringLoopLifts_refl_path {P : A → Type u} {a : A}
    (pc : PointedCovering P a) :
    Path (loopAction (Path.refl a) pc.basepoint) pc.basepoint :=
  Path.stepChain (coveringLoopLifts_refl pc)

/-- Path witness: transport along a loop and its reverse is identity. -/
noncomputable def coveringLoopAction_symm_trans_path {P : A → Type u} {a : A}
    (l : LoopSpace A a) (x : P a) :
    Path (loopAction (Path.symm l) (loopAction l x)) x := by
  unfold loopAction fiberTransport
  exact Path.stepChain (Path.transport_symm_left l x)

/-- Path witness: transport along a loop reverse then forward is identity. -/
noncomputable def coveringLoopAction_trans_symm_path {P : A → Type u} {a : A}
    (l : LoopSpace A a) (x : P a) :
    Path (loopAction l (loopAction (Path.symm l) x)) x := by
  unfold loopAction fiberTransport
  exact Path.stepChain (Path.transport_symm_right l x)

/-! ## Deck transformations from fiber automorphisms -/

open Classical in
/-- Apply `f` on the fiber over `a` and the identity on the other fibers. -/
noncomputable def actAtPoint {P : A → Type u} {a : A} (f : P a → P a) :
    TotalSpace P → TotalSpace P :=
  fun z => if h : z.1 = a then ⟨a, f (h ▸ z.2)⟩ else z

theorem actAtPoint_apply {P : A → Type u} {a : A} (f : P a → P a) (x : P a) :
    actAtPoint f (⟨a, x⟩ : TotalSpace P) = ⟨a, f x⟩ :=
  dif_pos rfl

theorem actAtPoint_apply_ne {P : A → Type u} {a : A} (f : P a → P a) (z : TotalSpace P)
    (h : z.1 ≠ a) : actAtPoint f z = z :=
  dif_neg h

theorem actAtPoint_cancel {P : A → Type u} {a : A} {f k : P a → P a}
    (h : ∀ x, k (f x) = x) (z : TotalSpace P) : actAtPoint k (actAtPoint f z) = z := by
  by_cases hz : z.1 = a
  · obtain ⟨b, x⟩ := z
    have hz' : b = a := hz
    subst hz'
    rw [actAtPoint_apply, actAtPoint_apply, h]
  · rw [actAtPoint_apply_ne f z hz, actAtPoint_apply_ne k z hz]

theorem proj_actAtPoint {P : A → Type u} {a : A} (f : P a → P a) (z : TotalSpace P) :
    proj (actAtPoint f z) = proj z := by
  by_cases hz : z.1 = a
  · obtain ⟨b, x⟩ := z
    have hz' : b = a := hz
    subst hz'
    rw [actAtPoint_apply]
    rfl
  · rw [actAtPoint_apply_ne f z hz]

/-- A bijection `f` of the fiber over `a` gives a deck transformation that acts by `f` on
    that fiber and is the identity on the other ones: see `fiberAutAtPoint_apply` and
    `fiberAutAtPoint_apply_ne`.  Different fibers can be moved independently because no
    path joins different points of the base. -/
noncomputable def fiberAutAtPoint {P : A → Type u} {a : A}
    (f : P a → P a) (finv : P a → P a)
    (hleft : ∀ x, finv (f x) = x)
    (hright : ∀ x, f (finv x) = x) :
    DeckTransformation P where
  toFun := actAtPoint f
  proj_eq := proj_actAtPoint f
  inv := actAtPoint finv
  left_inv := actAtPoint_cancel hleft
  right_inv := actAtPoint_cancel hright

/-- On the fiber over `a`, `fiberAutAtPoint f` is `f`. -/
theorem fiberAutAtPoint_apply {P : A → Type u} {a : A} (f finv : P a → P a)
    (hleft : ∀ x, finv (f x) = x) (hright : ∀ x, f (finv x) = x) (x : P a) :
    (fiberAutAtPoint f finv hleft hright).toFun ⟨a, x⟩ = ⟨a, f x⟩ :=
  actAtPoint_apply f x

/-- On the other fibers, `fiberAutAtPoint f` is the identity. -/
theorem fiberAutAtPoint_apply_ne {P : A → Type u} {a : A} (f finv : P a → P a)
    (hleft : ∀ x, finv (f x) = x) (hright : ∀ x, f (finv x) = x) (z : TotalSpace P)
    (h : z.1 ≠ a) : (fiberAutAtPoint f finv hleft hright).toFun z = z :=
  actAtPoint_apply_ne f z h

theorem actAtPoint_id {P : A → Type u} {a : A} :
    actAtPoint (P := P) (a := a) id = id := by
  funext z
  by_cases hz : z.1 = a
  · obtain ⟨b, x⟩ := z
    have hz' : b = a := hz
    subst hz'
    exact actAtPoint_apply _ x
  · exact actAtPoint_apply_ne _ z hz

/-- The identity fiber automorphism gives the identity deck transformation. -/
theorem fiberAutAtPoint_id {P : A → Type u} {a : A} :
    fiberAutAtPoint (P := P) (a := a) id id (fun _ => rfl) (fun _ => rfl) =
      DeckTransformation.id (P := P) := by
  unfold fiberAutAtPoint DeckTransformation.id
  congr 1 <;> exact actAtPoint_id

/-! ## Normal coverings -/

/-- A covering is normal if the deck transformation group acts transitively
    on each fiber. -/
structure IsNormalCovering (P : A → Type u) extends IsCovering P where
  /-- For any two points in the same fiber, a deck transformation carries
      one to the other. -/
  transitive : ∀ (a : A) (x y : P a),
    ∃ d : DeckTransformation P, d.toFun ⟨a, x⟩ = ⟨a, y⟩

open Classical in
/-- Exchange two elements. -/
noncomputable def swapPoints {X : Type u} (x y : X) : X → X :=
  fun z => if z = x then y else if z = y then x else z

theorem swapPoints_left {X : Type u} (x y : X) : swapPoints x y x = y :=
  if_pos rfl

theorem swapPoints_swapPoints {X : Type u} (x y z : X) :
    swapPoints x y (swapPoints x y z) = z := by
  unfold swapPoints
  by_cases h₁ : z = x
  · by_cases h₂ : y = x <;> simp [h₁, h₂]
  · by_cases h₂ : z = y
    · simp [h₂]
    · simp [h₁, h₂]

/-- Every covering in the sense of `IsCovering` is normal: exchange `x` and `y` in their
fiber and leave the rest alone.  Classically this fails, for example for a connected
three-sheeted covering of the figure eight whose subgroup is not normal; the reason it
holds here is that no path joins different points of the base. -/
noncomputable def isNormalCovering_of_isCovering {P : A → Type u} (hP : IsCovering P) :
    IsNormalCovering P where
  toIsCovering := hP
  transitive := fun a x y =>
    ⟨fiberAutAtPoint (swapPoints x y) (swapPoints x y) (swapPoints_swapPoints x y)
        (swapPoints_swapPoints x y),
      by rw [fiberAutAtPoint_apply, swapPoints_left]⟩

/-- The identity deck transformation fixes every point.  The hypothesis that the covering
    is normal is not used, so this says nothing about normal coverings; see
    `isNormalCovering_of_isCovering`. -/
theorem normalCovering_deck_id_action {P : A → Type u}
    (_hP : IsNormalCovering P) (a : A) (x : P a) :
    (DeckTransformation.id (P := P)).toFun ⟨a, x⟩ = ⟨a, x⟩ := rfl

/-! ## Transport coherence for covering maps -/

/-- Transport in the fiber is compatible with path composition. -/
noncomputable def fiberTransport_trans_path {P : A → Type u} {a b c : A}
    (p : Path a b) (q : Path b c) (x : P a) :
    Path (fiberTransport (Path.trans p q) x)
      (fiberTransport q (fiberTransport p x)) :=
  Path.stepChain (fiberTransport_trans p q x)

/-- Path witness: transport along reflexivity is identity. -/
noncomputable def fiberTransport_refl_path {P : A → Type u} {a : A} (x : P a) :
    Path (fiberTransport (Path.refl a) x) x :=
  Path.stepChain rfl

/-- Path witness: transport along symm then forward is identity. -/
noncomputable def fiberTransport_symm_cancel_path {P : A → Type u} {a b : A}
    (p : Path a b) (x : P a) :
    Path (fiberTransport (Path.symm p) (fiberTransport p x)) x := by
  unfold fiberTransport
  exact Path.stepChain (Path.transport_symm_left p x)

/-- Path witness: transport forward then symm is identity. -/
noncomputable def fiberTransport_cancel_symm_path {P : A → Type u} {a b : A}
    (p : Path a b) (y : P b) :
    Path (fiberTransport p (fiberTransport (Path.symm p) y)) y := by
  unfold fiberTransport
  exact Path.stepChain (Path.transport_symm_right p y)

/-- Composition law of the action of π₁ on the fiber.  In `comp α β` the loop `α` comes
first, so for a general action by transport the factors on the left would be in the other
order.  Both orders hold here, because every loop acts as the identity. -/
noncomputable def fiberAction_comp_path {P : A → Type u} {a : A}
    (α β : π₁(A, a)) (x : P a) :
    Path (fiberAction α (fiberAction β x))
      (fiberAction (LoopQuot.comp α β) x) :=
  Path.stepChain (fiberAction_comp α β x)

/-- The fiber action of the identity is identity. -/
noncomputable def fiberAction_id_path {P : A → Type u} {a : A} (x : P a) :
    Path (fiberAction (Quot.mk _ (Path.refl a)) x) x :=
  Path.stepChain (fiberAction_id x)

/-! ## Summary

1. **Connected/pointed coverings**: the total space of a connected one has at most
   one point
2. **Stabilizer**: the loops that lift to loops at the basepoint are closed under refl,
   symm and trans
3. **Deck transformations**: a permutation of one fiber extends to one
4. **Normal coverings**: every covering in this sense is normal
5. **Transport coherence**: Path witnesses for composition, cancellation
6. **Fiber action paths**: identity and composition laws as Path witnesses
-/

end CoveringClassification
end Path
end ComputationalPaths
