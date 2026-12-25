/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Geometry.Floer.FloerComplex
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.Ring

/-!
# Graded paths

This module adds a grading by the integers to a Floer complex: subgroups `part n` of the group of
chains such that every chain is in exactly one way a finite sum of homogeneous ones. The
differential lowers the degree by one, the continuation map keeps it, and the shift raises it by
one. The laws about degrees are given by `Path`s, normalized by `Path.Step`, and compared by
`RwEq`.

A nonzero homogeneous chain has one degree, `grading`. Zero is in all the subgroups, so the laws
about `grading` are for nonzero images. Without this restriction the law of the differential
would bound all degrees by 2 if they are natural numbers (`unrestricted_law_bound`), and for
integers it would be contradictory at zero.

## Key Results

- `differentialDegreePath`, `continuationDegreePath`, `shiftDegreePath`: the degree of the images
- `differential_of_grading_bound`: the differential vanishes on the lowest degree
- `cancellingPairs`: a model with generators in all degrees `n ≥ 0`, with a shift that isn't zero
- `no_degree_zero_shift`: the shift doesn't keep the degree
- `eulerChar_cancel`: a pair of generators in consecutive degrees doesn't change the Euler
  characteristic, and `eulerChar_same_degree`: a pair in the same degree does
-/

namespace ComputationalPaths
namespace Floer
namespace GradedPaths

open Path
open FloerComplex

universe u v

/-- Domain-specific rewrite tags for grading coherence moves. -/
inductive GradedStep : Type
  | differentialDegree
  | continuationDegree
  | shiftDegree
  | shiftCommutes
  | continuationShift

/-- A Floer complex with a grading by the integers. -/
structure GradedFloerPathData (Gen : Type u) [AddCommGroup Gen] where
  complex : FloerComplexPathData Gen
  /-- The chains of degree `n`. -/
  part : Int → AddSubgroup Gen
  /-- Every chain is in exactly one way a finite sum of homogeneous chains. -/
  decompose : ∀ x : Gen, ∃! s : Int →₀ Gen, (∀ n, s n ∈ part n) ∧ (s.sum fun _ y => y) = x
  /-- The degree of a chain. Only its values at nonzero homogeneous chains are determined. -/
  grading : Gen → Int
  gradingPath : ∀ {n : Int} {x : Gen}, x ∈ part n → x ≠ 0 → Path (grading x) n
  shift : Gen →+ Gen
  differential_mem : ∀ {n : Int} {x : Gen}, x ∈ part n → complex.differential x ∈ part (n - 1)
  continuation_mem : ∀ {n : Int} {x : Gen}, x ∈ part n → complex.continuation x ∈ part n
  shift_mem : ∀ {n : Int} {x : Gen}, x ∈ part n → shift x ∈ part (n + 1)
  shiftCommutesPath :
    ∀ x : Gen, Path (shift (complex.differential x)) (complex.differential (shift x))

namespace GradedFloerPathData

variable {Gen : Type u} [AddCommGroup Gen] (G : GradedFloerPathData Gen)

/-- The homogeneous chains. -/
def Homogeneous (x : Gen) : Prop := ∃ n, x ∈ G.part n

variable {G} in
/-- A nonzero homogeneous chain lies in the part of its degree. -/
theorem Homogeneous.mem {x : Gen} (hx : G.Homogeneous x) (h0 : x ≠ 0) :
    x ∈ G.part (G.grading x) := by
  obtain ⟨n, hn⟩ := hx
  rwa [(G.gradingPath hn h0).toEq]

/-- Two different parts have only zero in common. -/
theorem eq_zero_of_mem {m n : Int} {x : Gen} (hm : x ∈ G.part m) (hn : x ∈ G.part n)
    (h : m ≠ n) : x = 0 := by
  by_contra h0
  exact h ((G.gradingPath hm h0).toEq.symm.trans (G.gradingPath hn h0).toEq)

/-- The differential lowers the degree by one where it isn't zero. -/
noncomputable def differentialDegreePath (x : Gen) (h : G.Homogeneous x)
    (hx : G.complex.differential x ≠ 0) :
    Path (G.grading (G.complex.differential x) + 1) (G.grading x) :=
  Path.trans
    (Path.congrArg (fun n => n + 1) (G.gradingPath (G.differential_mem
      (h.mem fun h0 => hx (by rw [h0, map_zero]))) hx))
    (Path.stepChain (Int.sub_add_cancel _ _))

/-- The continuation map keeps the degree. -/
noncomputable def continuationDegreePath (x : Gen) (h : G.Homogeneous x)
    (hx : G.complex.continuation x ≠ 0) :
    Path (G.grading (G.complex.continuation x)) (G.grading x) :=
  G.gradingPath (G.continuation_mem (h.mem fun h0 => hx (by rw [h0, map_zero]))) hx

/-- The shift raises the degree by one. -/
noncomputable def shiftDegreePath (x : Gen) (h : G.Homogeneous x) (hx : G.shift x ≠ 0) :
    Path (G.grading (G.shift x)) (G.grading x + 1) :=
  G.gradingPath (G.shift_mem (h.mem fun h0 => hx (by rw [h0, map_zero]))) hx

/-- The degree of the shift of the image under the continuation map. -/
noncomputable def continuationShiftPath (x : Gen) (h : G.Homogeneous x)
    (hx : G.shift (G.complex.continuation x) ≠ 0) :
    Path (G.grading (G.shift (G.complex.continuation x))) (G.grading x + 1) :=
  Path.trans
    (G.shiftDegreePath _ (h.imp fun _ hn => G.continuation_mem hn) hx)
    (Path.congrArg (fun n => n + 1)
      (G.continuationDegreePath x h fun h0 => hx (by rw [h0, map_zero])))

/-- Step witness: right-unit normalization for differential degree behavior. -/
noncomputable def differentialDegree_step (x : Gen) (h : G.Homogeneous x)
    (hx : G.complex.differential x ≠ 0) :
    Path.Step
      (Path.trans (G.differentialDegreePath x h hx) (Path.refl (G.grading x)))
      (G.differentialDegreePath x h hx) :=
  Path.Step.trans_refl_right (G.differentialDegreePath x h hx)

/-- The path `differentialDegreePath`, composed with the reflexive path, reduces to itself. -/
noncomputable def differentialDegree_rweq (x : Gen) (h : G.Homogeneous x)
    (hx : G.complex.differential x ≠ 0) :
    RwEq
      (Path.trans (G.differentialDegreePath x h hx) (Path.refl (G.grading x)))
      (G.differentialDegreePath x h hx) :=
  rweq_of_step (G.differentialDegree_step x h hx)

/-- If there is nothing below degree `m`, the differential is zero on degree `m`. -/
theorem differential_of_grading_bound {m : Int} (hm : ∀ n < m, ∀ x ∈ G.part n, x = 0) {x : Gen}
    (hx : x ∈ G.part m) : G.complex.differential x = 0 :=
  hm (m - 1) (by omega) _ (G.differential_mem hx)

/-- If all degrees are at least 0, the differential of a chain of degree 0 is zero. -/
theorem differential_of_grading_zero (h0 : ∀ n < 0, ∀ x ∈ G.part n, x = 0) {x : Gen}
    (h : G.Homogeneous x) (hx : G.grading x = 0) : ¬ G.complex.differential x ≠ 0 := by
  intro h1
  have h2 := h.mem fun h3 => h1 (by rw [h3, map_zero])
  rw [hx] at h2
  exact h1 (G.differential_of_grading_bound h0 h2)

/-- Step witness: right-unit normalization for continuation degree behavior. -/
noncomputable def continuationDegree_step (x : Gen) (h : G.Homogeneous x)
    (hx : G.complex.continuation x ≠ 0) :
    Path.Step
      (Path.trans (G.continuationDegreePath x h hx) (Path.refl (G.grading x)))
      (G.continuationDegreePath x h hx) :=
  Path.Step.trans_refl_right (G.continuationDegreePath x h hx)

/-- The path `continuationDegreePath`, composed with the reflexive path, reduces to itself. -/
noncomputable def continuationDegree_rweq (x : Gen) (h : G.Homogeneous x)
    (hx : G.complex.continuation x ≠ 0) :
    RwEq
      (Path.trans (G.continuationDegreePath x h hx) (Path.refl (G.grading x)))
      (G.continuationDegreePath x h hx) :=
  rweq_of_step (G.continuationDegree_step x h hx)

/-- Step witness: left-unit normalization for shift degree behavior. -/
noncomputable def shiftDegree_step (x : Gen) (h : G.Homogeneous x) (hx : G.shift x ≠ 0) :
    Path.Step
      (Path.trans (Path.refl (G.grading (G.shift x))) (G.shiftDegreePath x h hx))
      (G.shiftDegreePath x h hx) :=
  Path.Step.trans_refl_left (G.shiftDegreePath x h hx)

/-- The reflexive path, composed with `shiftDegreePath`, reduces to `shiftDegreePath`. -/
noncomputable def shiftDegree_rweq (x : Gen) (h : G.Homogeneous x) (hx : G.shift x ≠ 0) :
    RwEq
      (Path.trans (Path.refl (G.grading (G.shift x))) (G.shiftDegreePath x h hx))
      (G.shiftDegreePath x h hx) :=
  rweq_of_step (G.shiftDegree_step x h hx)

/-- Step witness: right-unit normalization for shift/differential compatibility. -/
noncomputable def shiftCommutes_step (x : Gen) :
    Path.Step
      (Path.trans (G.shiftCommutesPath x) (Path.refl (G.complex.differential (G.shift x))))
      (G.shiftCommutesPath x) :=
  Path.Step.trans_refl_right (G.shiftCommutesPath x)

/-- The path `shiftCommutesPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def shiftCommutes_rweq (x : Gen) :
    RwEq
      (Path.trans (G.shiftCommutesPath x) (Path.refl (G.complex.differential (G.shift x))))
      (G.shiftCommutesPath x) :=
  rweq_of_step (G.shiftCommutes_step x)

/-- Step witness: right-unit normalization for shifted continuation grading. -/
noncomputable def continuationShift_step (x : Gen) (h : G.Homogeneous x)
    (hx : G.shift (G.complex.continuation x) ≠ 0) :
    Path.Step
      (Path.trans (G.continuationShiftPath x h hx) (Path.refl (G.grading x + 1)))
      (G.continuationShiftPath x h hx) :=
  Path.Step.trans_refl_right (G.continuationShiftPath x h hx)

/-- The path `continuationShiftPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def continuationShift_rweq (x : Gen) (h : G.Homogeneous x)
    (hx : G.shift (G.complex.continuation x) ≠ 0) :
    RwEq
      (Path.trans (G.continuationShiftPath x h hx) (Path.refl (G.grading x + 1)))
      (G.continuationShiftPath x h hx) :=
  rweq_of_step (G.continuationShift_step x h hx)

/-- The inverse of `shiftCommutesPath`, composed with it, is trivial. -/
noncomputable def shiftCommutes_cancel_rweq (x : Gen) :
    RwEq
      (Path.trans (Path.symm (G.shiftCommutesPath x)) (G.shiftCommutesPath x))
      (Path.refl (G.complex.differential (G.shift x))) :=
  rweq_cmpA_inv_left (G.shiftCommutesPath x)

/-- The shift never keeps the degree of a chain that it doesn't send to zero. So the identity is
excluded as shift if there is a nonzero homogeneous chain. -/
theorem no_degree_zero_shift (x : Gen) (h : G.Homogeneous x) (hx : G.shift x ≠ 0) :
    G.grading (G.shift x) ≠ G.grading x := by
  rw [(G.shiftDegreePath x h hx).toEq]
  omega

end GradedFloerPathData

/-- The trivial model: the group is zero. -/
noncomputable def trivialGradedFloerPathData : GradedFloerPathData PUnit.{u + 1} where
  complex := FloerComplex.trivialFloerComplexPathData
  part := fun _ => ⊤
  decompose := fun _ => ⟨0, ⟨fun _ => trivial, rfl⟩, fun _ _ => Finsupp.ext fun _ => rfl⟩
  grading := fun _ => 0
  gradingPath := fun _ h => (h rfl).elim
  shift := 0
  differential_mem := fun _ => trivial
  continuation_mem := fun _ => trivial
  shift_mem := fun _ => trivial
  shiftCommutesPath := fun _ => Path.refl _

/-- If the differential lowered the degree of every element by one, zero included, all degrees
would be at most 2. Here the degrees are natural numbers, and `0 - 1 = 0`. -/
theorem unrestricted_law_bound {Gen : Type u} [AddCommGroup Gen] (F : FloerComplexPathData Gen)
    (grading : Gen → Nat)
    (h : ∀ x, grading (F.differential x) = grading x - 1) (x : Gen) : grading x ≤ 2 := by
  have h1 : ∀ y, grading 0 = grading y - 1 - 1 := fun y => by
    rw [← h, ← h, (F.differentialSquarePath y).toEq]
  have h2 := h1 0
  have h3 := h1 x
  omega

/-! ## Generators in all degrees -/

section Pairs

/-- The chains on a set of generators with degrees: the finite sums with integer coefficients. -/
def supportedPart {S : Type v} (deg : S → Int) (n : Int) : AddSubgroup (S →₀ Int) where
  carrier := {x | ∀ g, deg g ≠ n → x g = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {x y} hx hy g hg => by
    show x g + y g = 0
    rw [hx g hg, hy g hg, add_zero]
  neg_mem' := fun {x} hx g hg => by
    show -x g = 0
    rw [hx g hg, neg_zero]

/-- A chain is in exactly one way a sum of chains on generators of one degree. -/
theorem supportedPart_decompose {S : Type v} (deg : S → Int) (x : S →₀ Int) :
    ∃! s : Int →₀ (S →₀ Int), (∀ n, s n ∈ supportedPart deg n) ∧ (s.sum fun _ y => y) = x := by
  classical
  have key : ∀ s : Int →₀ (S →₀ Int), (∀ n, s n ∈ supportedPart deg n) → ∀ g,
      (s.sum fun _ y => y) g = s (deg g) g := by
    intro s hs g
    rw [Finsupp.sum_apply]
    exact Finsupp.sum_eq_single (deg g) (fun n _ hn => hs n g hn.symm) fun _ => rfl
  let s : Int →₀ (S →₀ Int) := Finsupp.onFinset (x.support.image deg)
    (fun n => x.filter fun g => deg g = n) (by
      intro n hn
      obtain ⟨g, hg⟩ := Finsupp.ne_iff.1 hn
      rw [Finsupp.filter_apply] at hg
      by_cases h : deg g = n
      · rw [if_pos h] at hg
        exact Finset.mem_image.2 ⟨g, Finsupp.mem_support_iff.2 hg, h⟩
      · rw [if_neg h] at hg
        exact absurd rfl hg)
  have hs : ∀ n, s n ∈ supportedPart deg n := fun n g hg =>
    Finsupp.filter_apply_neg (fun g => deg g = n) x hg
  refine ⟨s, ⟨hs, Finsupp.ext fun g => ?_⟩, ?_⟩
  · rw [key s hs]
    exact Finsupp.filter_apply_pos (fun h => deg h = deg g) x rfl
  · rintro t ⟨ht, rfl⟩
    refine Finsupp.ext fun n => Finsupp.ext fun g => ?_
    by_cases h : deg g = n
    · subst h
      rw [← key t ht]
      exact (Finsupp.filter_apply_pos (fun h => deg h = deg g) _ rfl).symm
    · rw [ht n g h, hs n g h]

/-- The degree of the generator `(n, true)` is `n + 1`, that of `(n, false)` is `n`. -/
def pairDegree (g : Nat × Bool) : Int := if g.2 then g.1 + 1 else g.1

/-- The boundary of `(n, true)` is `(n, false)`, and that of `(n, false)` is zero. -/
noncomputable def pairDifferential : (Nat × Bool →₀ Int) →+ (Nat × Bool →₀ Int) :=
  Finsupp.liftAddHom fun g => if g.2 then Finsupp.singleAddHom (g.1, false) else 0

theorem pairDifferential_true (n : Nat) (k : Int) :
    pairDifferential (Finsupp.single (n, true) k) = Finsupp.single (n, false) k :=
  Finsupp.liftAddHom_apply_single _ _ _

theorem pairDifferential_false (n : Nat) (k : Int) :
    pairDifferential (Finsupp.single (n, false) k) = 0 :=
  Finsupp.liftAddHom_apply_single _ _ _

/-- The shift sends the pair with the number `n` to the next pair. -/
noncomputable def pairShift : (Nat × Bool →₀ Int) →+ (Nat × Bool →₀ Int) :=
  Finsupp.mapDomain.addMonoidHom fun g => (g.1 + 1, g.2)

theorem pairShift_single (g : Nat × Bool) (k : Int) :
    pairShift (Finsupp.single g k) = Finsupp.single (g.1 + 1, g.2) k :=
  Finsupp.mapDomain_single

/-- A homomorphism that sends the generators of degree `n` to chains of degree `m` does so for all
chains of degree `n`. -/
theorem map_supportedPart {S : Type v} {deg : S → Int} {n m : Int}
    (f : (S →₀ Int) →+ (S →₀ Int))
    (hf : ∀ g k, deg g = n → f (Finsupp.single g k) ∈ supportedPart deg m) {x : S →₀ Int}
    (hx : x ∈ supportedPart deg n) : f x ∈ supportedPart deg m := by
  have h : x = x.sum fun g k => Finsupp.single g k := (Finsupp.sum_single x).symm
  rw [h, Finsupp.sum, map_sum]
  refine AddSubgroup.sum_mem _ fun g hg => hf g _ ?_
  by_contra h1
  exact Finsupp.mem_support_iff.1 hg (hx g h1)

theorem single_mem {S : Type v} {deg : S → Int} {n : Int} {g : S} (h : deg g = n) (k : Int) :
    Finsupp.single g k ∈ supportedPart deg n := fun g' hg' =>
  Finsupp.single_eq_of_ne fun e => hg' (by rw [e, h])

open Classical in
/-- Generators in all degrees: for each `n` a generator `(n, true)` of degree `n + 1` whose
differential is the generator `(n, false)` of degree `n`. The shift goes from each pair to the
next one. -/
noncomputable def cancellingPairs : GradedFloerPathData (Nat × Bool →₀ Int) where
  complex :=
    { differential := pairDifferential
      continuation := AddMonoidHom.id _
      actionLevel := fun _ => 0
      differentialSquarePath := fun x => Path.stepChain (by
        have h : pairDifferential.comp pairDifferential = 0 := by
          refine Finsupp.addHom_ext fun g k => ?_
          obtain ⟨n, _ | _⟩ := g
          · show pairDifferential (pairDifferential _) = 0
            rw [pairDifferential_false, map_zero]
          · show pairDifferential (pairDifferential _) = 0
            rw [pairDifferential_true, pairDifferential_false]
        exact DFunLike.congr_fun h x)
      continuationChainPath := fun _ => Path.refl _
      actionZeroPath := Path.refl 0
      actionNegPath := fun _ => Path.refl 0
      actionAddPath := fun _ _ => Path.refl 0
      actionDifferentialPath := fun _ => Path.refl 0
      actionFiltrationPath := fun _ => Path.refl 0 }
  part := supportedPart pairDegree
  decompose := supportedPart_decompose pairDegree
  grading := fun x => if h : ∃ g, x g ≠ 0 then pairDegree h.choose else 0
  gradingPath := fun {n x} hx h0 => Path.stepChain (by
    have h : ∃ g, x g ≠ 0 := by
      obtain ⟨g, hg⟩ := Finsupp.ne_iff.1 h0
      exact ⟨g, hg⟩
    rw [dif_pos h]
    by_contra h1
    exact h.choose_spec (hx _ h1))
  shift := pairShift
  differential_mem := fun {n _} hx => map_supportedPart _ (by
    rintro ⟨m, _ | _⟩ k hg
    · rw [pairDifferential_false]
      exact AddSubgroup.zero_mem _
    · rw [pairDifferential_true]
      refine single_mem ?_ k
      have h : (m : Int) + 1 = n := hg
      show (m : Int) = n - 1
      omega) hx
  continuation_mem := fun hx => hx
  shift_mem := fun {n _} hx => map_supportedPart _ (by
    rintro ⟨m, b⟩ k hg
    rw [pairShift_single]
    refine single_mem ?_ k
    rw [← hg]
    cases b <;> simp [pairDegree]) hx
  shiftCommutesPath := fun x => Path.stepChain (by
    have h : pairShift.comp pairDifferential = pairDifferential.comp pairShift := by
      refine Finsupp.addHom_ext fun g k => ?_
      obtain ⟨n, _ | _⟩ := g
      · show pairShift (pairDifferential _) = pairDifferential (pairShift _)
        rw [pairDifferential_false, pairShift_single, pairDifferential_false, map_zero]
      · show pairShift (pairDifferential _) = pairDifferential (pairShift _)
        rw [pairDifferential_true, pairShift_single, pairShift_single, pairDifferential_true]
    exact DFunLike.congr_fun h x)

/-- The differential of the model isn't zero in any degree `n + 1`. -/
theorem cancellingPairs_differential (n : Nat) :
    cancellingPairs.complex.differential (Finsupp.single (n, true) 1) ≠ 0 := by
  show pairDifferential _ ≠ 0
  rw [pairDifferential_true]
  exact Finsupp.single_ne_zero.2 one_ne_zero

end Pairs

/-! ## The Euler characteristic -/

/-- The Euler characteristic of generators with the given degrees. -/
def eulerChar (degrees : List Nat) : Int := (degrees.map fun d => (-1) ^ d).sum

/-- A pair of generators in consecutive degrees, such as arises at a birth of critical points,
doesn't change the Euler characteristic. -/
noncomputable def eulerChar_cancel (n : Nat) (l : List Nat) :
    Path (eulerChar ((n + 1) :: n :: l)) (eulerChar l) :=
  Path.stepChain (by
    simp only [eulerChar, List.map_cons, List.sum_cons, pow_succ]
    ring)

/-- A pair in the same degree changes it. -/
theorem eulerChar_same_degree (n : Nat) (l : List Nat) :
    eulerChar (n :: n :: l) ≠ eulerChar l := by
  intro h
  simp only [eulerChar, List.map_cons, List.sum_cons] at h
  rcases neg_one_pow_eq_or Int n with h1 | h1 <;> rw [h1] at h <;> omega

end GradedPaths
end Floer
end ComputationalPaths
