/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fin.Parity
import Mathlib.Data.Fin.VecNotation

/-!
# Čech cohomology with constant coefficients

A cover has a nerve: the finite families of its members with a common point. Cochains of
degree `n` are functions on the families with `n + 1` members, and the coboundary is the
alternating sum over the ways to leave out one member.

## Key Results

- `Nerve.ofCover`: the nerve of a family of subsets
- `Nerve.complex`: the coboundary squares to zero, for every nerve
- `loopSum_coboundary`: on three members the sum around the loop is zero for coboundaries
- `winding_cocycle` and `winding_not_coboundary`: if three members have no common point but any two
  have, as three arcs that cover a circle, there is a cocycle of degree 1 that isn't a coboundary
- `winding_not_cocycle_full`: if the three members have a common point, it isn't a cocycle
- `CoverRefinement`: the maps of nerves and cochains that a refinement induces; any two
  refinements are contiguous
- `mem_nerve_pullbackCover`: pulling a cover back along a surjection keeps the nerve

## References

- Bott and Tu, "Differential Forms in Algebraic Topology", Section 8
-/

namespace ComputationalPaths
namespace Sheaf
namespace Cohomology

open Path

universe u v w

/-- A cochain complex. -/
structure CechComplex where
  cochains : Nat → Type u
  [group : ∀ n, AddCommGroup (cochains n)]
  coboundary : (n : Nat) → cochains n →+ cochains (n + 1)
  coboundary_sq : ∀ (n : Nat) (x : cochains n),
    Path (coboundary (n + 1) (coboundary n x)) 0

/-- The nerve of a cover with the index set `ι`: the families that have a common point. Whether
a family is in the nerve only depends on its members, so the nerve is closed under reindexing. -/
structure Nerve (ι : Type u) where
  mem : {n : Nat} → (Fin (n + 1) → ι) → Prop
  /-- Members can be left out, repeated and permuted. -/
  reindex : ∀ {m n : Nat} {s : Fin (n + 1) → ι}, mem s → ∀ f : Fin (m + 1) → Fin (n + 1),
    mem (s ∘ f)

namespace Nerve

/-- One member can be left out. -/
theorem face {ι : Type u} (K : Nerve ι) {n : Nat} {s : Fin (n + 2) → ι} (h : K.mem s)
    (i : Fin (n + 2)) : K.mem (s ∘ i.succAbove) :=
  K.reindex h i.succAbove

/-- If a member is in the nerve, the pair in which it is repeated is in the nerve too. -/
theorem mem_repeat {ι : Type u} (K : Nerve ι) {i : ι} (h : K.mem (n := 0) fun _ => i) :
    K.mem (n := 1) fun _ => i :=
  K.reindex h fun _ => 0

/-- The nerve of a family of subsets of `X`: the families of indices whose subsets have a common
point. -/
def ofCover {ι : Type u} {X : Type v} (U : ι → X → Prop) : Nerve ι :=
  ⟨fun s => ∃ x, ∀ i, U (s i) x, fun ⟨x, h⟩ f => ⟨x, fun i => h (f i)⟩⟩

variable {ι : Type u} (K : Nerve ι) (A : Type v) [AddCommGroup A]

/-- Cochains of degree `n`. -/
abbrev Cochain (n : Nat) : Type (max u v) := { s : Fin (n + 1) → ι // K.mem s } → A

variable {K A}

/-- The alternating sum over the ways to leave out one member. -/
def delta {n : Nat} (g : K.Cochain A n) : K.Cochain A (n + 1) := fun s =>
  ∑ i : Fin (n + 2), (-1 : Int) ^ (i : Nat) • g ⟨s.1 ∘ i.succAbove, K.face s.2 i⟩

theorem delta_add {n : Nat} (g h : K.Cochain A n) : delta (g + h) = delta g + delta h := by
  funext s
  simp only [delta, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Two members can be left out in two orders, and the signs of the two orders are opposite. -/
theorem delta_delta {n : Nat} (g : K.Cochain A n) : delta (delta g) = 0 := by
  funext s
  simp only [delta, Pi.zero_apply, Finset.smul_sum, smul_smul, ← pow_add]
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun a _ => (a.1.succAbove a.2, a.2.predAbove a.1)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ -
    have h : (⟨(s.1 ∘ (i.succAbove j).succAbove) ∘ (j.predAbove i).succAbove,
          K.face (K.face s.2 _) _⟩ : { s : Fin (n + 1) → ι // K.mem s }) =
        ⟨(s.1 ∘ i.succAbove) ∘ j.succAbove, K.face (K.face s.2 _) _⟩ :=
      Subtype.ext (funext fun k =>
        _root_.congrArg s.1 (Fin.succAbove_succAbove_succAbove_predAbove i j k))
    show _ + _ • g _ = 0
    rw [h, Fin.neg_one_pow_succAbove_add_predAbove, neg_smul, add_neg_cancel]
  · rintro ⟨i, j⟩ - - h
    exact Fin.succAbove_ne i j (_root_.congrArg Prod.fst h)
  · exact fun _ _ => Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  · rintro ⟨i, j⟩ -
    exact Prod.ext (Fin.succAbove_succAbove_predAbove i j) (Fin.predAbove_predAbove_succAbove i j)

variable (K A)

/-- The complex of the cochains. -/
noncomputable def complex : CechComplex where
  cochains := K.Cochain A
  coboundary := fun _ => AddMonoidHom.mk' delta delta_add
  coboundary_sq := fun _ g => Path.stepChain (delta_delta g)

/-- The nerve of a cover whose members have a common point. -/
def full (ι : Type u) : Nerve ι := ⟨fun _ => True, fun _ _ => trivial⟩

/-- The nerve of a cover with three members, any two of which have a common point, but not all
three. A family is in the nerve if it leaves out one member. This is the cover of three points
by their complements. -/
def circle : Nerve (Fin 3) := ofCover fun i v => i ≠ v

end Nerve

/-! ## The loop with three members -/

/-- The value 1 on the step from the last member to the first, and -1 on the way back. -/
def windingValue (a b : Fin 3) : Int :=
  if a = 2 ∧ b = 0 then 1 else if a = 0 ∧ b = 2 then -1 else 0

/-- These values as a cochain of degree 1. -/
def winding (K : Nerve (Fin 3)) : K.Cochain Int 1 := fun s => windingValue (s.1 0) (s.1 1)

theorem delta_winding (K : Nerve (Fin 3)) (s : { s : Fin 3 → Fin 3 // K.mem s }) :
    Nerve.delta (winding K) s = windingValue (s.1 1) (s.1 2) - windingValue (s.1 0) (s.1 2) +
      windingValue (s.1 0) (s.1 1) := by
  unfold Nerve.delta
  rw [Fin.sum_univ_three]
  show (-1 : Int) ^ 0 • windingValue (s.1 1) (s.1 2) +
    (-1 : Int) ^ 1 • windingValue (s.1 0) (s.1 2) +
    (-1 : Int) ^ 2 • windingValue (s.1 0) (s.1 1) = _
  simp only [smul_eq_mul]
  omega

/-- On the nerve of the circle the winding cochain is a cocycle. -/
theorem winding_cocycle : Nerve.delta (winding Nerve.circle) = 0 := by
  funext s
  obtain ⟨s, v, h⟩ := s
  rw [delta_winding]
  have key : ∀ v a b c : Fin 3, a ≠ v → b ≠ v → c ≠ v →
      windingValue b c - windingValue a c + windingValue a b = 0 := by decide
  exact key v _ _ _ (h 0) (h 1) (h 2)

/-- If the three members have a common point, it isn't a cocycle. -/
theorem winding_not_cocycle_full : Nerve.delta (winding (Nerve.full (Fin 3))) ≠ 0 := by
  intro h
  have h1 := congrFun h ⟨![0, 1, 2], trivial⟩
  rw [delta_winding] at h1
  exact absurd h1 (by decide)

/-- The pair of two members, which leaves out a third. -/
def pair (a b v : Fin 3) (ha : a ≠ v) (hb : b ≠ v) :
    { s : Fin 2 → Fin 3 // Nerve.circle.mem s } :=
  ⟨![a, b], v, fun i => by
    match i with
    | 0 => exact ha
    | 1 => exact hb⟩

/-- The sum of the values of a cochain around the loop. -/
def loopSum (g : Nerve.circle.Cochain Int 1) : Int :=
  g (pair 0 1 2 (by decide) (by decide)) + g (pair 1 2 0 (by decide) (by decide)) +
    g (pair 2 0 1 (by decide) (by decide))

/-- The sum around the loop is zero for a coboundary. -/
theorem loopSum_coboundary (f : Nerve.circle.Cochain Int 0) : loopSum (Nerve.delta f) = 0 := by
  have key : ∀ (a b v : Fin 3) (ha : a ≠ v) (hb : b ≠ v), Nerve.delta f (pair a b v ha hb) =
      f ⟨fun _ => b, v, fun _ => hb⟩ - f ⟨fun _ => a, v, fun _ => ha⟩ := by
    intro a b v ha hb
    unfold Nerve.delta
    rw [Fin.sum_univ_two]
    have h0 : (pair a b v ha hb).1 ∘ (0 : Fin 2).succAbove = fun _ => b := by
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    have h1 : (pair a b v ha hb).1 ∘ (1 : Fin 2).succAbove = fun _ => a := by
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    simp only [h0, h1, smul_eq_mul]
    have h : ∀ u w : Int, (-1) ^ 0 * u + (-1) ^ 1 * w = u - w := fun u w => by omega
    exact h _ _
  unfold loopSum
  rw [key, key, key]
  omega

/-- The sum of the winding cochain around the loop is 1. -/
noncomputable def windingPath : Path (loopSum (winding Nerve.circle)) 1 :=
  Path.stepChain (by decide)

/-- So the winding cochain isn't a coboundary. -/
theorem winding_not_coboundary :
    ¬ ∃ f : Nerve.circle.Cochain Int 0, Nerve.delta f = winding Nerve.circle := by
  rintro ⟨f, hf⟩
  have h := loopSum_coboundary f
  rw [hf, windingPath.toEq] at h
  exact absurd h (by decide)

/-! ## Refinements and pullbacks of covers -/

/-- The cover of `Y` by the preimages under `f` of the members of a cover. -/
def pullbackCover {ι : Type u} {X : Type v} {Y : Type w} (f : Y → X) (U : ι → X → Prop) :
    ι → Y → Prop :=
  fun i y => U i (f y)

/-- A refinement of `U` by `V`: each member of `U` lies in a chosen member of `V`. -/
structure CoverRefinement {ι κ : Type u} {X : Type v} (U : ι → X → Prop) (V : κ → X → Prop) where
  /-- The chosen member of `V`. -/
  index : ι → κ
  /-- It contains the member of `U`. -/
  subset : ∀ i x, U i x → V (index i) x

namespace CoverRefinement

variable {ι κ μ : Type u} {X : Type v} {U : ι → X → Prop} {V : κ → X → Prop} {W : μ → X → Prop}

/-- A cover refines itself. -/
def id (U : ι → X → Prop) : CoverRefinement U U := ⟨fun i => i, fun _ _ h => h⟩

/-- The composite of two refinements, `r` first. -/
def comp (r : CoverRefinement U V) (q : CoverRefinement V W) : CoverRefinement U W :=
  ⟨fun i => q.index (r.index i), fun i x h => q.subset _ x (r.subset i x h)⟩

/-- A refinement sends the nerve of `U` into the nerve of `V`. -/
theorem mem (r : CoverRefinement U V) {n : Nat} {s : Fin (n + 1) → ι}
    (h : (Nerve.ofCover U).mem s) : (Nerve.ofCover V).mem (r.index ∘ s) :=
  h.elim fun x hx => ⟨x, fun i => r.subset _ x (hx i)⟩

/-- The induced map on the families of the nerve. -/
def nerveMap (r : CoverRefinement U V) {n : Nat}
    (s : { s : Fin (n + 1) → ι // (Nerve.ofCover U).mem s }) :
    { s : Fin (n + 1) → κ // (Nerve.ofCover V).mem s } :=
  ⟨r.index ∘ s.1, r.mem s.2⟩

theorem nerve_map_id {n : Nat} (s : { s : Fin (n + 1) → ι // (Nerve.ofCover U).mem s }) :
    (id U).nerveMap s = s :=
  rfl

theorem nerve_map_comp (r : CoverRefinement U V) (q : CoverRefinement V W) {n : Nat}
    (s : { s : Fin (n + 1) → ι // (Nerve.ofCover U).mem s }) :
    (r.comp q).nerveMap s = q.nerveMap (r.nerveMap s) :=
  rfl

/-- Any two refinements are contiguous: for a family `s` of the nerve of `U`, the images of `s`
under both, taken together, form a family of the nerve of `V`. -/
theorem contiguous (r r' : CoverRefinement U V) {n : Nat} {s : Fin (n + 1) → ι}
    (h : (Nerve.ofCover U).mem s) :
    (Nerve.ofCover V).mem (n := n + 1 + n)
      (Fin.append (m := n + 1) (n := n + 1) (r.index ∘ s) (r'.index ∘ s)) := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x, fun i => ?_⟩
  refine Fin.addCases (m := n + 1) (n := n + 1)
    (motive := fun i => V (Fin.append (r.index ∘ s) (r'.index ∘ s) i) x) (fun j => ?_)
    (fun j => ?_) i
  · rw [Fin.append_left]
    exact r.subset _ x (hx j)
  · rw [Fin.append_right]
    exact r'.subset _ x (hx j)

variable {A : Type w} [AddCommGroup A]

/-- The induced map on cochains. -/
def cochainMap (r : CoverRefinement U V) {n : Nat} (g : (Nerve.ofCover V).Cochain A n) :
    (Nerve.ofCover U).Cochain A n :=
  fun s => g (r.nerveMap s)

/-- The induced map on cochains commutes with the coboundary. -/
theorem delta_cochainMap (r : CoverRefinement U V) {n : Nat} (g : (Nerve.ofCover V).Cochain A n) :
    Nerve.delta (r.cochainMap g) = r.cochainMap (Nerve.delta g) :=
  rfl

end CoverRefinement

/-- Pulling a cover back along a surjective map doesn't change the nerve. -/
theorem mem_nerve_pullbackCover {ι : Type u} {X : Type v} {Y : Type w} {f : Y → X}
    (hf : Function.Surjective f) (U : ι → X → Prop) {n : Nat} (s : Fin (n + 1) → ι) :
    (Nerve.ofCover (pullbackCover f U)).mem s ↔ (Nerve.ofCover U).mem s := by
  refine ⟨fun ⟨y, h⟩ => ⟨f y, h⟩, fun ⟨x, h⟩ => ?_⟩
  obtain ⟨y, rfl⟩ := hf x
  exact ⟨y, h⟩

/-- Pulling back along the inclusion of a point does change it: the first member of the cover
of the circle doesn't contain the point `0`. -/
theorem not_mem_nerve_pullbackCover_point :
    ∃ s : Fin 1 → Fin 3, Nerve.circle.mem s ∧
      ¬ (Nerve.ofCover (pullbackCover (fun _ : Unit => (0 : Fin 3)) fun i v => i ≠ v)).mem s := by
  refine ⟨fun _ => 0, ⟨1, fun _ => show (0 : Fin 3) ≠ 1 by decide⟩, ?_⟩
  rintro ⟨_, h⟩
  exact h 0 rfl

end Cohomology
end Sheaf
end ComputationalPaths
