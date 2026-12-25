/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Surgery Theory (Topology)

This module formalizes surgery-theoretic constructions from the differential
topology perspective using computational paths. It focuses on the effect of
surgery on the Euler characteristic, the trace of a surgery, the simply
connected L-groups, and the surgery exact sequence — complementing the
homotopy-theoretic treatment in
`ComputationalPaths.Path.Homotopy.SurgeryTheory`.

## Mathematical Background

Surgery modifies a manifold by removing S^k × D^{n-k} and gluing in
D^{k+1} × S^{n-k-1}:
- **Surgery trace**: the cobordism W built from a surgery
- **Effect on homology**: surgery kills π_k and may create π_{n-k-1}
- **Surgery as handle attachment**: surgery = attaching a (k+1)-handle
- **Normal cobordism**: cobordism equipped with a stable normal bundle map
- **Surgery obstruction**: element in L_n(π₁) that vanishes iff surgery
  can make a normal map a homotopy equivalence

## Main results

- `euler_effect_even`, `euler_effect_odd`: surgery on a `k`-sphere in a manifold of
  dimension `n` changes the Euler characteristic by `2 (-1)^(k+1)` if `n` is even, and not at
  all if `n` is odd
- `reverse_surgery`: the surgery on the dual sphere undoes it
- `trace_euler`: the trace has the Euler characteristic of the manifold and one more handle
- `lOrder_periodic`: the L-groups have period 4
- `SurgeryExactSeq.unique_of_vanishing`: exactness gives uniqueness
- `sphereSequence`: the exact sequence of the homotopy spheres of dimension seven that bound
  parallelizable manifolds; there are 28 of them

## References

- Milnor, "A Procedure for Killing the Homotopy Groups of Differentiable
  Manifolds"
- Wall, "Surgery on Compact Manifolds"
- Ranicki, "Algebraic and Geometric Surgery"
- Kervaire-Milnor, "Groups of Homotopy Spheres: I"
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace SurgeryTheory

universe u

/-! ## Surgery Data -/

/-- A surgery on a sphere of dimension `k` in a closed manifold of dimension `n`: the product
`S^k × D^(n-k)` is replaced by `D^(k+1) × S^(n-k-1)`. -/
structure SurgeryDatum (n : Nat) where
  /-- The dimension of the sphere. -/
  surgeryIndex : Nat
  /-- The dimension of the dual sphere. -/
  dualIndex : Nat
  /-- The two spheres link in the manifold. -/
  index_eq : Path (surgeryIndex + dualIndex + 1) n
  /-- The Euler characteristic before the surgery. -/
  eulerBefore : Int

/-- The Euler characteristic of a sphere. -/
def sphereEuler (d : Nat) : Int :=
  1 + (-1) ^ d

/-- The Euler characteristic after the surgery: that of the complement of the sphere, which
the two manifolds have in common, is `eulerBefore` less that of the piece, corrected by that
of the common boundary. -/
def SurgeryDatum.eulerAfter {n : Nat} (S : SurgeryDatum n) : Int :=
  S.eulerBefore - sphereEuler S.surgeryIndex + sphereEuler S.dualIndex

/-- The surgery on the dual sphere. -/
noncomputable def SurgeryDatum.reverse {n : Nat} (S : SurgeryDatum n) : SurgeryDatum n where
  surgeryIndex := S.dualIndex
  dualIndex := S.surgeryIndex
  index_eq := Path.trans (Path.stepChain (by omega)) S.index_eq
  eulerBefore := S.eulerAfter

/-- It undoes the effect of the first one. -/
noncomputable def reverse_surgery {n : Nat} (S : SurgeryDatum n) :
    Path S.reverse.eulerAfter S.eulerBefore :=
  Path.stepChain (by
    show S.eulerBefore - sphereEuler S.surgeryIndex + sphereEuler S.dualIndex -
      sphereEuler S.dualIndex + sphereEuler S.surgeryIndex = S.eulerBefore
    ring)

/-- In a manifold of odd dimension surgery keeps the Euler characteristic. -/
theorem euler_effect_odd {n : Nat} (S : SurgeryDatum n) (hn : Odd n) :
    S.eulerAfter = S.eulerBefore := by
  have h := S.index_eq.toEq
  have h1 : ((-1 : Int)) ^ S.dualIndex = (-1) ^ S.surgeryIndex := by
    rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := S.surgeryIndex)]
    congr 1
    rw [Nat.odd_iff] at hn
    omega
  unfold SurgeryDatum.eulerAfter sphereEuler
  rw [h1]
  ring

/-- In a manifold of even dimension it changes it by 2 or -2. -/
noncomputable def euler_effect_even {n : Nat} (S : SurgeryDatum n) (hn : Even n) :
    Path S.eulerAfter (S.eulerBefore + 2 * (-1) ^ (S.surgeryIndex + 1)) :=
  Path.stepChain (by
    have h := S.index_eq.toEq
    have h1 : ((-1 : Int)) ^ S.dualIndex = (-1) ^ (S.surgeryIndex + 1) := by
      rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := S.surgeryIndex + 1)]
      congr 1
      rw [Nat.even_iff] at hn
      omega
    unfold SurgeryDatum.eulerAfter sphereEuler
    rw [h1, pow_succ]
    ring)

/-- Surgery on two points of the sphere: a tube is attached. -/
noncomputable def sphereToTorus : SurgeryDatum 2 where
  surgeryIndex := 0
  dualIndex := 1
  index_eq := Path.stepChain (by decide)
  eulerBefore := 2

/-- It gives the Euler characteristic of the torus, and the reverse surgery on a circle leads
back to the sphere. -/
theorem sphereToTorus_euler :
    sphereToTorus.eulerAfter = 0 ∧ sphereToTorus.reverse.eulerAfter = 2 := by
  decide +kernel

/-! ## Trace of a surgery -/

/-- The trace of a surgery: the product with an interval and one handle. -/
structure SurgeryTrace (n : Nat) extends SurgeryDatum n where
  /-- The index of the handle. -/
  handleIndex : Nat
  /-- The handle fills the sphere. -/
  handle_eq : Path handleIndex (surgeryIndex + 1)

/-- The Euler characteristic of the trace. -/
def SurgeryTrace.euler {n : Nat} (T : SurgeryTrace n) : Int :=
  T.eulerBefore + (-1) ^ T.handleIndex

/-- The trace in terms of the handle. -/
noncomputable def trace_euler {n : Nat} (T : SurgeryTrace n) :
    Path T.euler (T.eulerBefore - (-1) ^ T.surgeryIndex) :=
  Path.stepChain (by
    unfold SurgeryTrace.euler
    rw [T.handle_eq.toEq, pow_succ]
    ring)

/-- Seen from the other end the trace has the same Euler characteristic, if the dimension of
the manifold is even. -/
theorem trace_euler_reverse {n : Nat} (T : SurgeryTrace n) (hn : Even n) :
    T.euler = T.eulerAfter - (-1) ^ T.dualIndex := by
  have h := T.index_eq.toEq
  have h1 : ((-1 : Int)) ^ T.dualIndex = (-1) ^ (T.surgeryIndex + 1) := by
    rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := T.surgeryIndex + 1)]
    congr 1
    rw [Nat.even_iff] at hn
    omega
  rw [(trace_euler T).toEq, (euler_effect_even T.toSurgeryDatum hn).toEq, h1, pow_succ]
  ring

/-! ## Surgery Obstruction -/

/-- The simply connected L-group in dimension `n` is the group of integers modulo this
number: the integers for 0, and the trivial group for 1. -/
def lOrder (n : Nat) : Nat :=
  if n % 4 = 0 then 0 else if n % 4 = 2 then 2 else 1

/-- The simply connected L-groups. -/
abbrev LGroup (n : Nat) : Type := ZMod (lOrder n)

/-- They have period 4. -/
noncomputable def lOrder_periodic (n : Nat) : Path (lOrder (n + 4)) (lOrder n) :=
  Path.stepChain (by
    unfold lOrder
    rw [Nat.add_mod_right])

/-- They don't have period 2. -/
theorem lOrder_not_two_periodic : lOrder 2 ≠ lOrder 0 := by
  decide

/-- In odd dimensions there is no obstruction. -/
theorem obstruction_odd (n : Nat) (hn : Odd n) (x : LGroup n) : x = 0 := by
  have h : lOrder n = 1 := by
    unfold lOrder
    rw [Nat.odd_iff] at hn
    rw [if_neg (by omega), if_neg (by omega)]
  have key : ∀ m : Nat, m = 1 → ∀ y : ZMod m, y = 0 := by
    rintro _ rfl y
    exact Subsingleton.elim _ _
  exact key _ h x

/-- The obstruction in dimension `4 k`: the difference of the signatures divided by 8. -/
structure SignatureObstruction where
  /-- The signature of the source of the normal map. -/
  sourceSignature : Int
  /-- The signature of the target. -/
  targetSignature : Int
  /-- The obstruction. -/
  obstruction : Int
  /-- The form on the kernel is even and unimodular, so its signature is divisible by 8. -/
  eight_dvd : Path (sourceSignature - targetSignature) (8 * obstruction)

/-- The obstruction vanishes exactly if the signatures agree. -/
theorem SignatureObstruction.vanishes_iff (S : SignatureObstruction) :
    S.obstruction = 0 ↔ S.sourceSignature = S.targetSignature := by
  have h := S.eight_dvd.toEq
  omega

/-! ## Surgery Exact Sequence -/

/-- The surgery exact sequence of a manifold.  The L-group in the higher dimension acts on
the structures through `action`. -/
structure SurgeryExactSeq (N' L' S N L : Type u) [AddCommGroup N'] [AddCommGroup L']
    [AddCommGroup S] [AddCommGroup N] [AddCommGroup L] where
  /-- The obstruction of normal maps to the product with an interval. -/
  sigma' : N' →+ L'
  /-- The action on the base point. -/
  action : L' →+ S
  /-- The normal invariant of a structure. -/
  eta : S →+ N
  /-- The surgery obstruction. -/
  sigma : N →+ L
  /-- Exactness at the higher L-group. -/
  exact_at_L : ∀ x, action x = 0 ↔ ∃ y, sigma' y = x
  /-- Exactness at the structure set. -/
  exact_at_S : ∀ x, eta x = 0 ↔ ∃ y, action y = x
  /-- Exactness at the normal invariants. -/
  exact_at_N : ∀ x, sigma x = 0 ↔ ∃ y, eta y = x

/-- If every element of the higher L-group is an obstruction and the surgery obstruction is
injective, there is one structure only. -/
theorem SurgeryExactSeq.unique_of_vanishing {N' L' S N L : Type u} [AddCommGroup N']
    [AddCommGroup L'] [AddCommGroup S] [AddCommGroup N] [AddCommGroup L]
    (E : SurgeryExactSeq N' L' S N L) (h' : ∀ x, ∃ y, E.sigma' y = x)
    (h : ∀ x, E.sigma x = 0 → x = 0) (s : S) : s = 0 := by
  have h1 : E.eta s = 0 := h _ ((E.exact_at_N _).2 ⟨s, rfl⟩)
  obtain ⟨y, rfl⟩ := (E.exact_at_S s).1 h1
  exact (E.exact_at_L y).2 (h' y)

/-- The part of the sequence for the sphere of dimension seven that comes from the L-group:
an almost parallelizable closed manifold of dimension eight has signature `8 * 28 k`. -/
def sphereSequence : SurgeryExactSeq Int Int (ZMod 28) (ZMod 1) (ZMod 1) where
  sigma' := AddMonoidHom.mk' (fun x => 28 * x) (fun a b => mul_add 28 a b)
  action := (Int.castRingHom (ZMod 28)).toAddMonoidHom
  eta := 0
  sigma := 0
  exact_at_L := fun x => by
    have h : ((x : Int) : ZMod 28) = 0 ↔ (28 : Int) ∣ x := ZMod.intCast_zmod_eq_zero_iff_dvd x 28
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := h.1 hx
      exact ⟨y, hy.symm⟩
    · rintro ⟨y, hy⟩
      exact h.2 ⟨y, hy.symm⟩
  exact_at_S := fun x => ⟨fun _ => ZMod.intCast_surjective x, fun _ => rfl⟩
  exact_at_N := fun x => ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => rfl⟩

/-- The sphere that bounds the E₈ plumbing is exotic: it is not trivial, and 28 copies of it
are. -/
theorem milnor_sphere :
    sphereSequence.action 1 ≠ 0 ∧ sphereSequence.action 28 = 0 ∧
      Fintype.card (ZMod 28) = 28 := by
  refine ⟨fun h => ?_, (sphereSequence.exact_at_L 28).2 ⟨1, rfl⟩, ZMod.card 28⟩
  obtain ⟨y, hy⟩ := (sphereSequence.exact_at_L 1).1 h
  have h1 : 28 * y = (1 : Int) := hy
  omega

end SurgeryTheory
end Topology
end Path
end ComputationalPaths
