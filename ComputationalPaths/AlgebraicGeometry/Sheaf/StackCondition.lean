/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import ComputationalPaths.Path.Rewrite.TraceCollapse
import Mathlib.Logic.Function.Basic

/-!
# Transport along paths between indices

The first part of the data of a stack is a fibre for each index and a map between the fibres
for each path between two indices, with a functor law. There are no covers here, and no
condition that descent data come from an object.

The maps may depend on the trace of the path. `RwEq` relates any two paths with the same
endpoints, so a transition that respects `RwEq` doesn't depend on the trace at all
(`invariant_iff`). Then it is the ordinary transport.

## Key Results

- `canonical`: the ordinary transport
- `invariant_iff`: to respect `RwEq` means to have the same map for all parallel paths
- `eq_canonical_of_invariant`: a transition that respects `RwEq` is the ordinary transport
- `traceLength`: the transition that adds the length of the trace
- `traceLength_not_invariant` and `traceLength_not_surjective`: it doesn't respect `RwEq`, and it
  isn't bijective
- `doubling_not_transition`: `x ↦ 2 x + length` isn't a transition
-/

namespace ComputationalPaths
namespace Sheaf
namespace StackCondition

open Path

universe u v

/-- Maps between fibres indexed by computational paths. -/
structure DescentTransition (Idx : Type u) (Fiber : Idx → Type v) where
  transport : {i j : Idx} → Path i j → Fiber i → Fiber j
  transport_refl : ∀ (i : Idx) (x : Fiber i),
    Path (transport (Path.refl i) x) x
  transport_trans : ∀ {i j k : Idx} (p : Path i j) (q : Path j k) (x : Fiber i),
    Path (transport (Path.trans p q) x) (transport q (transport p x))

namespace DescentTransition

variable {Idx : Type u} {Fiber : Idx → Type v} (T : DescentTransition Idx Fiber)

/-- Transport along three paths doesn't depend on the brackets. -/
noncomputable def transportThreePath {i j k l : Idx} (p : Path i j) (q : Path j k) (r : Path k l)
    (x : Fiber i) : Path (T.transport (Path.trans p (Path.trans q r)) x)
      (T.transport r (T.transport q (T.transport p x))) :=
  Path.trans (T.transport_trans p (Path.trans q r) x) (T.transport_trans q r (T.transport p x))

/-- A transition respects `RwEq` if paths related by `RwEq` have the same map. As `RwEq` relates
all paths with the same endpoints, this says that the map doesn't depend on the trace: there are
no parallel paths in different classes. -/
def Invariant : Prop :=
  ∀ {i j : Idx} (p q : Path i j), Nonempty (RwEq p q) → ∀ x, T.transport p x = T.transport q x

/-- A transition respects `RwEq` exactly if any two paths with the same endpoints have the same
map. -/
theorem invariant_iff : T.Invariant ↔
    ∀ {i j : Idx} (p q : Path i j) (x : Fiber i), T.transport p x = T.transport q x :=
  ⟨fun h _ _ p q => h p q ⟨QuotientPathInduction.rweqAny p q⟩, fun h _ _ p q _ => h p q⟩

/-- The ordinary transport. -/
noncomputable def canonical (Fiber : Idx → Type v) : DescentTransition Idx Fiber where
  transport := fun p x => Path.transport (D := Fiber) p x
  transport_refl := fun _ _ => Path.refl _
  transport_trans := fun p q x => Path.stepChain (Path.transport_trans (D := Fiber) p q x)

/-- A transition that respects `RwEq` is the ordinary transport. -/
theorem eq_canonical_of_invariant (h : T.Invariant) {i j : Idx} (p : Path i j) (x : Fiber i) :
    T.transport p x = (canonical Fiber).transport p x := by
  have e : i = j := p.toEq
  subst e
  rw [T.invariant_iff.1 h p (Path.refl i) x, (T.transport_refl i x).toEq]
  exact ((canonical Fiber).transport_refl i x).toEq.symm

end DescentTransition

/-! ## A transition that depends on the trace -/

/-- The transition on natural numbers that adds the length of the trace. -/
noncomputable def traceLength (Idx : Type u) : DescentTransition Idx (fun _ => Nat) where
  transport := fun p x => x + p.steps.length
  transport_refl := fun _ _ => Path.refl _
  transport_trans := fun p q x => Path.stepChain (by
    show x + (p.steps ++ q.steps).length = x + p.steps.length + q.steps.length
    rw [List.length_append, Nat.add_assoc])

/-- It doesn't respect `RwEq`: a reflexive path has the length 0, and there is a path with the same
endpoints and one entry. -/
theorem traceLength_not_invariant (Idx : Type u) (i : Idx) : ¬ (traceLength Idx).Invariant :=
  fun h => absurd (h (Path.stepChain (rfl : i = i)) (Path.refl i)
    ⟨QuotientPathInduction.rweqAny _ _⟩ 0) (Nat.one_ne_zero)

/-- It isn't surjective: no number is sent to 0 along a path with one entry. -/
theorem traceLength_not_surjective (Idx : Type u) (i : Idx) :
    ¬ Function.Surjective ((traceLength Idx).transport (Path.stepChain (rfl : i = i))) := by
  intro h
  obtain ⟨x, hx⟩ := h (0 : Nat)
  exact Nat.succ_ne_zero x hx

/-- The maps `x ↦ 2 x + length` don't form a transition. -/
theorem doubling_not_transition (Idx : Type u) (i : Idx) :
    ¬ ∃ T : DescentTransition Idx (fun _ => Nat), ∀ {i j : Idx} (p : Path i j) (x : Nat),
      T.transport p x = 2 * x + p.steps.length := by
  rintro ⟨T, h⟩
  have h1 := (T.transport_refl i 1).toEq
  rw [h] at h1
  exact absurd h1 (by simp [Path.refl])

end StackCondition
end Sheaf
end ComputationalPaths
