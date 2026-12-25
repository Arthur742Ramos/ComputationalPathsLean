/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Data.Nat.Pairing

/-!
# Descriptive Set Theory

Point-set facts on a topology given by its open sets.

* Closed, dense, nowhere dense, meager and comeager sets; a countable union of
  meager sets is meager (`meager_iUnion`).
* Borel sets (`IsBorel`) and the finite levels `IsSigma` and `IsPi`; every level
  is Borel and complementation swaps the two (`isPi_compl_path`).
* Perfect sets and derived sets: a set is perfect exactly when it is closed and
  contained in its derived set.
* Baire space: its points are nowhere dense (`baire_point_nowhereDense`), the
  whole space is perfect (`baire_perfect_univ`), and Cantor space maps into it
  injectively and continuously.

## References

- Kechris, "Classical Descriptive Set Theory"
- Moschovakis, "Descriptive Set Theory"
-/

namespace ComputationalPaths
namespace Path
namespace Logic
namespace DescriptiveSetPaths

universe u

open ComputationalPaths.Path

/-! ## Topology Basics -/

/-- A topology on a type: open sets closed under arbitrary unions and finite
intersections. -/
structure Topology (X : Type u) where
  isOpen : (X → Prop) → Prop
  open_univ : isOpen (fun _ => True)
  open_inter : ∀ U V, isOpen U → isOpen V → isOpen (fun x => U x ∧ V x)
  open_sUnion : ∀ F : (X → Prop) → Prop, (∀ U, F U → isOpen U) →
    isOpen (fun x => ∃ U, F U ∧ U x)

/-- The empty set is open, as the union of no sets. -/
theorem Topology.open_empty {X : Type u} (τ : Topology X) :
    τ.isOpen (fun _ => False) := by
  have h := τ.open_sUnion (fun _ => False) (fun _ h => h.elim)
  have e : (fun x : X => ∃ U : X → Prop, False ∧ U x) = fun _ => False :=
    funext fun _ => propext ⟨fun ⟨_, h, _⟩ => h, False.elim⟩
  exact e ▸ h

/-- Closed sets are complements of open sets. -/
noncomputable def isClosed {X : Type u} (τ : Topology X) (C : X → Prop) : Prop :=
  τ.isOpen (fun x => ¬ C x)

/-! ## Borel Hierarchy -/

/-- The Borel sets: generated from the open sets by complements and countable
unions. -/
inductive IsBorel {X : Type u} (τ : Topology X) : (X → Prop) → Prop where
  | open_ (U : X → Prop) : τ.isOpen U → IsBorel τ U
  | compl (S : X → Prop) : IsBorel τ S → IsBorel τ (fun x => ¬ S x)
  | iUnion (f : Nat → X → Prop) :
      (∀ n, IsBorel τ (f n)) → IsBorel τ (fun x => ∃ n, f n x)

/-- The finite `Σ` levels. Level 1 is the open sets, and level `n + 2` consists of
the countable unions of sets whose complement is at level `n + 1`. Level 0 is
not used and is empty. -/
def IsSigma {X : Type u} (τ : Topology X) : Nat → (X → Prop) → Prop
  | 0, _ => False
  | 1, S => τ.isOpen S
  | n + 2, S => ∃ f : Nat → X → Prop,
      (∀ k, IsSigma τ (n + 1) (fun x => ¬ f k x)) ∧ S = fun x => ∃ k, f k x

/-- The finite `Π` levels: complements of the `Σ` levels, so a set whose
complement is `Σ` is `Π` by definition. -/
def IsPi {X : Type u} (τ : Topology X) (n : Nat) (S : X → Prop) : Prop :=
  IsSigma τ n (fun x => ¬ S x)

/-- Complementing twice gives back the set. -/
noncomputable def compl_compl_path {X : Type u} (S : X → Prop) :
    Path (fun x => ¬ ¬ S x) S :=
  Path.stepChain (funext fun _ => propext Classical.not_not)

/-- Every set at a finite `Σ` level is Borel. -/
theorem isSigma_isBorel {X : Type u} (τ : Topology X) :
    ∀ (n : Nat) (S : X → Prop), IsSigma τ n S → IsBorel τ S
  | 0, _, h => h.elim
  | 1, S, h => IsBorel.open_ S h
  | n + 2, S, h => by
      obtain ⟨f, hf, hS⟩ := h
      rw [hS]
      refine IsBorel.iUnion f fun k => ?_
      have hc := IsBorel.compl _ (isSigma_isBorel τ (n + 1) _ (hf k))
      exact (compl_compl_path (f k)).proof ▸ hc

/-- Every set at a finite `Π` level is Borel. -/
theorem isPi_isBorel {X : Type u} (τ : Topology X) (n : Nat) (S : X → Prop)
    (h : IsPi τ n S) : IsBorel τ S :=
  (compl_compl_path S).proof ▸ IsBorel.compl _ (isSigma_isBorel τ n _ h)

/-- Complementation turns the `Π` level of `¬ S` into the `Σ` level of `S`. -/
noncomputable def isPi_compl_path {X : Type u} (τ : Topology X) (n : Nat)
    (S : X → Prop) : Path (IsPi τ n (fun x => ¬ S x)) (IsSigma τ n S) :=
  Path.congrArg (IsSigma τ n) (compl_compl_path S)

/-! ## Baire Category -/

/-- A set is dense if it intersects every nonempty open set. -/
noncomputable def isDense {X : Type u} (τ : Topology X) (D : X → Prop) : Prop :=
  ∀ U, τ.isOpen U → (∃ x, U x) → ∃ x, U x ∧ D x

/-- A set is nowhere dense if every nonempty open set has a nonempty open subset
missing it. -/
noncomputable def isNowhereDense {X : Type u} (τ : Topology X) (N : X → Prop) : Prop :=
  ∀ U, τ.isOpen U → (∃ x, U x) →
    ∃ V, τ.isOpen V ∧ (∃ x, V x) ∧ (∀ x, V x → U x) ∧ ∀ x, V x → ¬ N x

/-- A set is meager (first category). -/
noncomputable def isMeager {X : Type u} (τ : Topology X) (M : X → Prop) : Prop :=
  ∃ f : Nat → X → Prop, (∀ x, M x → ∃ i, f i x) ∧
    ∀ i, isNowhereDense τ (f i)

/-- A set is comeager if its complement is meager. -/
noncomputable def isComeager {X : Type u} (τ : Topology X) (C : X → Prop) : Prop :=
  isMeager τ (fun x => ¬ C x)

/-- The universe is dense. -/
theorem dense_univ {X : Type u} (τ : Topology X) :
    isDense τ (fun _ => True) := by
  intro U _ ⟨x, hx⟩
  exact ⟨x, hx, trivial⟩

/-- Dense sets are nonempty in nonempty spaces. -/
theorem dense_nonempty {X : Type u} (τ : Topology X) (D : X → Prop)
    (hD : isDense τ D) (hne : ∃ _x : X, True) :
    ∃ x, D x := by
  obtain ⟨x, _⟩ := hne
  obtain ⟨y, _, hy⟩ := hD _ τ.open_univ ⟨x, trivial⟩
  exact ⟨y, hy⟩

/-- Superset of dense is dense. -/
theorem dense_superset {X : Type u} (τ : Topology X) (D E : X → Prop)
    (hD : isDense τ D) (h : ∀ x, D x → E x) :
    isDense τ E := by
  intro U hU hne
  obtain ⟨x, hx, hDx⟩ := hD U hU hne
  exact ⟨x, hx, h x hDx⟩

/-- Empty set is nowhere dense. -/
theorem nowhere_dense_empty {X : Type u} (τ : Topology X) :
    isNowhereDense τ (fun _ => False) := by
  intro U hU hne
  exact ⟨U, hU, hne, fun _ h => h, fun _ _ => not_false⟩

/-- Empty set is meager. -/
theorem meager_empty {X : Type u} (τ : Topology X) :
    isMeager τ (fun _ => False) := by
  exact ⟨fun _ => fun _ => False, fun _ h => absurd h id, fun _ => nowhere_dense_empty τ⟩

/-- Subset of nowhere dense is nowhere dense. -/
theorem nowhere_dense_subset {X : Type u} (τ : Topology X) (N M : X → Prop)
    (hN : isNowhereDense τ N) (h : ∀ x, M x → N x) :
    isNowhereDense τ M := by
  intro U hU hne
  obtain ⟨V, hV, hVne, hVU, hVN⟩ := hN U hU hne
  exact ⟨V, hV, hVne, hVU, fun x hx hm => hVN x hx (h x hm)⟩

/-- A countable union of meager sets is meager. -/
theorem meager_iUnion {X : Type u} (τ : Topology X) (M : Nat → X → Prop)
    (hM : ∀ n, isMeager τ (M n)) : isMeager τ (fun x => ∃ n, M n x) := by
  have hM' : ∀ n, ∃ f : Nat → X → Prop, (∀ x, M n x → ∃ i, f i x) ∧
      ∀ i, isNowhereDense τ (f i) := hM
  let f : Nat → Nat → X → Prop := fun n => Classical.choose (hM' n)
  have hf := fun n => Classical.choose_spec (hM' n)
  refine ⟨fun k => f k.unpair.1 k.unpair.2, ?_, fun k => (hf _).2 _⟩
  rintro x ⟨n, hx⟩
  obtain ⟨i, hi⟩ := (hf n).1 x hx
  refine ⟨Nat.pair n i, ?_⟩
  simp only [Nat.unpair_pair]
  exact hi

/-! ## Perfect Set Property -/

/-- A point is isolated in S. -/
noncomputable def isIsolated {X : Type u} (τ : Topology X) (S : X → Prop) (x : X) : Prop :=
  ∃ U, τ.isOpen U ∧ U x ∧ ∀ y, U y → S y → y = x

/-- A set is perfect if closed and has no isolated points. -/
noncomputable def isPerfect {X : Type u} (τ : Topology X) (S : X → Prop) : Prop :=
  isClosed τ S ∧ ∀ x, S x → ¬ isIsolated τ S x

/-- In a perfect set, every open neighborhood contains another point. -/
theorem perfect_no_isolated {X : Type u} (τ : Topology X) (S : X → Prop)
    (hperf : isPerfect τ S) (x : X) (hx : S x) (U : X → Prop)
    (hU : τ.isOpen U) (hUx : U x) :
    ∃ y, S y ∧ U y ∧ y ≠ x := by
  classical
  by_cases h : ∃ y, S y ∧ U y ∧ y ≠ x
  · exact h
  · exfalso
    apply hperf.2 x hx
    refine ⟨U, hU, hUx, ?_⟩
    intro y hy hSy
    have : ¬ (y ≠ x) := by
      intro hne
      exact h ⟨y, hSy, hy, hne⟩
    exact Classical.not_not.mp this

/-- Perfect and nonempty implies at least two points exist. -/
theorem perfect_two_points {X : Type u} (τ : Topology X) (S : X → Prop)
    (hperf : isPerfect τ S) (x : X) (hx : S x) :
    ∃ y, S y ∧ y ≠ x := by
  obtain ⟨y, hy, _, hne⟩ := perfect_no_isolated τ S hperf x hx
    (fun _ => True) τ.open_univ trivial
  exact ⟨y, hy, hne⟩

/-! ## Cantor-Bendixson -/

/-- The derived set: limit points. -/
noncomputable def derivedSet {X : Type u} (τ : Topology X) (S : X → Prop) : X → Prop :=
  fun x => ∀ U, τ.isOpen U → U x → ∃ y, U y ∧ S y ∧ y ≠ x

/-- Points in a perfect set are limit points. -/
theorem perfect_subset_derived {X : Type u} (τ : Topology X) (S : X → Prop)
    (hperf : isPerfect τ S) : ∀ x, S x → derivedSet τ S x := by
  intro x hx U hU hUx
  obtain ⟨y, hy, hyU, hne⟩ := perfect_no_isolated τ S hperf x hx U hU hUx
  exact ⟨y, hyU, hy, hne⟩

/-- A closed set contained in its derived set is perfect. -/
theorem perfect_of_closed_subset_derived {X : Type u} (τ : Topology X)
    (S : X → Prop) (hS : isClosed τ S) (h : ∀ x, S x → derivedSet τ S x) :
    isPerfect τ S := by
  refine ⟨hS, fun x hx ⟨U, hU, hUx, hiso⟩ => ?_⟩
  obtain ⟨y, hyU, hyS, hne⟩ := h x hx U hU hUx
  exact hne (hiso y hyU hyS)

/-! ## Baire Space -/

/-- The product topology on Baire space: a set is open when each of its points
has a finite initial segment all of whose extensions lie in the set. -/
noncomputable def BaireTopology : Topology (Nat → Nat) where
  isOpen := fun U => ∀ f, U f → ∃ n, ∀ g, (∀ i, i < n → f i = g i) → U g
  open_univ := fun _ _ => ⟨0, fun _ _ => trivial⟩
  open_inter := fun U V hU hV f ⟨hu, hv⟩ => by
    obtain ⟨n₁, hn₁⟩ := hU f hu
    obtain ⟨n₂, hn₂⟩ := hV f hv
    exact ⟨Nat.max n₁ n₂, fun g hg =>
      ⟨hn₁ g (fun i hi => hg i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))),
       hn₂ g (fun i hi => hg i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)))⟩⟩
  open_sUnion := fun _ hF f ⟨U, hU, hf⟩ => by
    obtain ⟨n, hn⟩ := hF U hU f hf
    exact ⟨n, fun g hg => ⟨U, hU, hn g hg⟩⟩

/-- Change the value of a sequence at one place. -/
def bump (g : Nat → Nat) (n v : Nat) : Nat → Nat :=
  fun i => if i = n then v else g i

/-- Points of Baire space are nowhere dense. -/
theorem baire_point_nowhereDense (f : Nat → Nat) :
    isNowhereDense BaireTopology (fun x => x = f) := by
  intro U hU ⟨g, hg⟩
  obtain ⟨n, hn⟩ := hU g hg
  let h := bump g n (f n + 1)
  refine ⟨fun x => ∀ i, i < n + 1 → h i = x i, ?_, ⟨h, fun _ _ => rfl⟩, ?_, ?_⟩
  · intro x hx
    exact ⟨n + 1, fun y hy i hi => (hx i hi).trans (hy i hi)⟩
  · intro x hx
    refine hn x fun i hi => ?_
    have hxi := hx i (Nat.lt_succ_of_lt hi)
    have hne : i ≠ n := Nat.ne_of_lt hi
    simpa [h, bump, hne] using hxi
  · intro x hx hxf
    have hxn := hx n (Nat.lt_succ_self n)
    rw [hxf] at hxn
    simp [h, bump] at hxn

/-- The whole of Baire space is perfect. -/
theorem baire_perfect_univ : isPerfect BaireTopology (fun _ => True) := by
  refine ⟨fun _ h => (h trivial).elim, fun f _ ⟨U, hU, hf, hiso⟩ => ?_⟩
  obtain ⟨n, hn⟩ := hU f hf
  have hg : U (bump f n (f n + 1)) := hn _ fun i hi => by
    simp [bump, Nat.ne_of_lt hi]
  have := congrFun (hiso _ hg trivial) n
  simp [bump] at this

/-- The inclusion of Cantor space `2^ℕ` into Baire space. -/
noncomputable def CantorToBaire : (Nat → Bool) → (Nat → Nat) :=
  fun f n => if f n then 1 else 0

/-- The inclusion of Cantor space is injective. -/
noncomputable def cantorToBaire_injective {f g : Nat → Bool}
    (p : Path (CantorToBaire f) (CantorToBaire g)) : Path f g :=
  Path.stepChain (funext fun n => by
    have h := congrFun p.proof n
    simp only [CantorToBaire] at h
    revert h
    cases f n <;> cases g n <;> simp)

/-- The inclusion of Cantor space is continuous: the preimage of an open set
contains a whole cylinder around each of its points. -/
theorem cantorToBaire_continuous (U : (Nat → Nat) → Prop)
    (hU : BaireTopology.isOpen U) (f : Nat → Bool) (hf : U (CantorToBaire f)) :
    ∃ n, ∀ g : Nat → Bool, (∀ i, i < n → f i = g i) → U (CantorToBaire g) := by
  obtain ⟨n, hn⟩ := hU _ hf
  exact ⟨n, fun g hg => hn _ fun i hi => by simp [CantorToBaire, hg i hi]⟩

end DescriptiveSetPaths
end Logic
end Path
end ComputationalPaths
