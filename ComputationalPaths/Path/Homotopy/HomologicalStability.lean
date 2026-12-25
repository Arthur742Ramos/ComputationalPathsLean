/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.HomologicalAlgebra
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.BigOperators.Fin

/-!
# Homological Stability

An interface for homological stability and the group completion theorem.

A sequence of maps `H n k → H (n + 1) k` is stable in a range if the maps are bijective
for all `k` up to a bound that depends on `n` (`StableIn`).

## Key Results

- `HomologicalStabilityData`: stability of a stabilization sequence for a homology theory
- `StableIn.iterate`: in the stable range, all later groups are the same
- `chern_stable_iff`: the monomials in the Chern classes of `BU(n)` are stable in weight
  `k` exactly when `k ≤ n`.  They are a basis of the cohomology of `BU(n)` in degree `2k`.
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace HomologicalStability

universe u

/-! ## Stabilization sequences -/

/-- A stabilization sequence: objects `X n` with maps `X n → X (n+1)`. -/
structure StabilizationSeq where
  obj : Nat → Type u
  stab : (n : Nat) → obj n → obj (n + 1)

/-- A stable range: bounds on degrees where stabilization is an isomorphism
(on a chosen homology theory). -/
structure StableRange (S : StabilizationSeq.{u}) where
  bound : Nat → Nat
  mono : ∀ n, bound n ≤ bound (n + 1)
  grows : ∀ k, ∃ n, k ≤ bound n

/-- A trivial linear stable range. -/
noncomputable def linearStableRange (S : StabilizationSeq.{u}) : StableRange S where
  bound := fun n => n
  mono := Nat.le_succ
  grows := fun k => ⟨k, Nat.le_refl k⟩

/-! ## Abstract homology and stability -/

/-- Homology as a functor to types in each degree. -/
structure HomologyTheory where
  /-- The homology groups. -/
  H : Type u → Nat → Type u
  /-- The map induced on homology. -/
  map : {X Y : Type u} → (X → Y) → (k : Nat) → H X k → H Y k
  /-- Identities act as identities. -/
  map_id : ∀ (X : Type u) (k : Nat) (x : H X k), Path (map (id : X → X) k x) x
  /-- Composites act as composites. -/
  map_comp : ∀ {X Y Z : Type u} (f : X → Y) (g : Y → Z) (k : Nat) (x : H X k),
    Path (map (g ∘ f) k x) (map g k (map f k x))

/-- The maps `H n k → H (n + 1) k` are bijective for all `k ≤ bound n`. -/
def StableIn (H : Nat → Nat → Type u) (step : (n k : Nat) → H n k → H (n + 1) k)
    (bound : Nat → Nat) : Prop :=
  ∀ n k, k ≤ bound n → Function.Bijective (step n k)

/-- The composite `H n k → H (n + m) k`. -/
def iterateStep {H : Nat → Nat → Type u} (step : (n k : Nat) → H n k → H (n + 1) k)
    (n k : Nat) : (m : Nat) → H n k → H (n + m) k
  | 0, x => x
  | m + 1, x => step (n + m) k (iterateStep step n k m x)

/-- In the stable range, every later group is the same as `H n k`. -/
theorem StableIn.iterate {H : Nat → Nat → Type u}
    {step : (n k : Nat) → H n k → H (n + 1) k} {bound : Nat → Nat}
    (h : StableIn H step bound) (mono : ∀ n, bound n ≤ bound (n + 1)) (n k : Nat)
    (hk : k ≤ bound n) (m : Nat) : Function.Bijective (iterateStep step n k m) := by
  have hm : ∀ m, k ≤ bound (n + m) := by
    intro m
    induction m with
    | zero => exact hk
    | succ m ih => exact Nat.le_trans ih (mono _)
  induction m with
  | zero => exact Function.bijective_id
  | succ m ih => exact (h (n + m) k (hm m)).comp ih

/-- Homological stability data for a stabilization sequence with respect to a homology
theory `hty`: a range in which the induced maps are bijective. -/
structure HomologicalStabilityData (S : StabilizationSeq.{u}) (hty : HomologyTheory.{u}) where
  range : StableRange S
  /-- Stability in the given range. -/
  stable : StableIn (fun n k => hty.H (S.obj n) k) (fun n k => hty.map (S.stab n) k)
    range.bound

/-- A sequence of invertible maps is stable in every range. -/
noncomputable def invertibleStability (S : StabilizationSeq.{u}) (hty : HomologyTheory.{u})
    (back : (n : Nat) → S.obj (n + 1) → S.obj n)
    (left : ∀ n, back n ∘ S.stab n = id) (right : ∀ n, S.stab n ∘ back n = id) :
    HomologicalStabilityData S hty where
  range := linearStableRange S
  stable := by
    intro n k _
    constructor
    · intro x y hxy
      have h : ∀ x, hty.map (back n) k (hty.map (S.stab n) k x) = x := fun x => by
        rw [← (hty.map_comp (S.stab n) (back n) k x).toEq, left]
        exact (hty.map_id _ k x).toEq
      rw [← h x, ← h y]
      exact _root_.congrArg _ hxy
    · intro y
      refine ⟨hty.map (back n) k y, ?_⟩
      show hty.map (S.stab n) k (hty.map (back n) k y) = y
      rw [← (hty.map_comp (back n) (S.stab n) k y).toEq, right]
      exact (hty.map_id _ k y).toEq

/-! ## Example: Chern monomials -/

/-- The weight `Σ (i + 1) aᵢ` of the monomial `c₁^a₀ ⋯ cₙ^aₙ₋₁`. -/
def chernWeight {n : Nat} (a : Fin n → Nat) : Nat := ∑ i, (i.val + 1) * a i

/-- Monomials of weight `k` in the Chern classes `c₁, …, cₙ`. -/
def ChernMonomial (n k : Nat) : Type := {a : Fin n → Nat // chernWeight a = k}

/-- Adding a last exponent `m` adds `(n + 1) m` to the weight. -/
theorem chernWeight_snoc {n : Nat} (a : Fin n → Nat) (m : Nat) :
    chernWeight (Fin.snoc a m : Fin (n + 1) → Nat) = chernWeight a + (n + 1) * m := by
  simp [chernWeight, Fin.sum_univ_castSucc]

/-- Read a monomial in `c₁, …, cₙ` as one in `c₁, …, cₙ₊₁`. -/
def chernStep (n k : Nat) (a : ChernMonomial n k) : ChernMonomial (n + 1) k :=
  ⟨Fin.snoc a.1 0, by rw [chernWeight_snoc, a.2, Nat.mul_zero, Nat.add_zero]⟩

/-- The computational path between the weights of a monomial before and after the step. -/
noncomputable def chernStep_weight_path (n k : Nat) (a : ChernMonomial n k) :
    Path (chernWeight (chernStep n k a).1) (chernWeight a.1) :=
  Path.stepChain ((chernStep n k a).2.trans a.2.symm)

/-- The step is always injective. -/
theorem chernStep_injective (n k : Nat) : Function.Injective (chernStep n k) := by
  intro a b h
  apply Subtype.ext
  funext i
  have h' := congrFun (_root_.congrArg Subtype.val h) i.castSucc
  simpa [chernStep] using h'

/-- The step is bijective exactly when `k ≤ n`: the class `cₙ₊₁` has weight `n + 1`. -/
theorem chern_stable_iff (n k : Nat) :
    Function.Bijective (chernStep n k) ↔ k ≤ n := by
  constructor
  · intro h
    by_contra hk
    have hw : chernWeight (fun i : Fin n => if i.val = 0 then k - (n + 1) else 0) =
        if n = 0 then 0 else k - (n + 1) := by
      cases n with
      | zero => simp [chernWeight]
      | succ n => simp [chernWeight]
    by_cases hn : n = 0
    · subst hn
      obtain ⟨a, ha⟩ := h.2 ⟨fun _ => k, by simp [chernWeight]⟩
      have h' : (Fin.snoc a.1 0 : Fin (0 + 1) → Nat) (Fin.last 0) = k :=
        congrFun (_root_.congrArg Subtype.val ha) (Fin.last 0)
      rw [Fin.snoc_last] at h'
      omega
    · rw [if_neg hn] at hw
      obtain ⟨a, ha⟩ := h.2
        ⟨Fin.snoc (fun i : Fin n => if i.val = 0 then k - (n + 1) else 0) 1, by
          rw [chernWeight_snoc, hw]; omega⟩
      have h' := congrFun (_root_.congrArg Subtype.val ha) (Fin.last n)
      simp [chernStep] at h'
  · intro hk
    refine ⟨chernStep_injective n k, fun b => ?_⟩
    obtain ⟨b, hb⟩ := b
    have hs : b = Fin.snoc (fun i => b i.castSucc) (b (Fin.last n)) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    have hw := hb
    rw [hs, chernWeight_snoc] at hw
    have h0 : b (Fin.last n) = 0 := by
      by_contra h
      have := Nat.mul_le_mul_left (n + 1) (Nat.one_le_iff_ne_zero.mpr h)
      omega
    rw [h0, Nat.mul_zero, Nat.add_zero] at hw
    refine ⟨⟨_, hw⟩, Subtype.ext ?_⟩
    rw [h0] at hs
    exact hs.symm

/-- Chern monomials are stable in the range `k ≤ n`. -/
theorem chern_stableIn : StableIn ChernMonomial chernStep fun n => n :=
  fun n k => (chern_stable_iff n k).mpr

/-- The range can't be larger by one. -/
theorem chern_not_stableIn : ¬ StableIn ChernMonomial chernStep fun n => n + 1 := by
  intro h
  have h' := (chern_stable_iff 0 1).mp (h 0 1 (Nat.le_refl 1))
  exact absurd h' (by decide)

/-! ## Group completion (skeleton) -/

/-- A monoid structure (skeleton). -/
structure Monoid where
  carrier : Type u
  mul : carrier → carrier → carrier
  one : carrier

/-- Group completion data `M → M⁻¹` (skeleton). -/
structure GroupCompletionData (M : Monoid.{u}) where
  completion : Type u
  completionMap : M.carrier → completion

/-- Group completion theorem data for a monoid whose components already act invertibly on
homology: the completion map induces a bijection in every degree. -/
structure GroupCompletionTheorem (M : Monoid.{u}) (hty : HomologyTheory.{u}) where
  gc : GroupCompletionData M
  inducesIso : ∀ k, Function.Bijective (hty.map gc.completionMap k)

end HomologicalStability
end Homotopy
end Path


end ComputationalPaths
