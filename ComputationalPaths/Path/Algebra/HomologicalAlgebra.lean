/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Rewrite.HomotopyBases
import ComputationalPaths.Path.Homotopy.FundamentalGroup
import ComputationalPaths.Path.Rewrite.Quot
import ComputationalPaths.Path.Rewrite.SimpleEquiv
import ComputationalPaths.Path.Rewrite.TraceCollapse
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.Tactic.Abel

/-!
# Homological algebra with paths

This module deepens the algebraic interface around computational paths by
organizing:

* `C₀` as objects,
* `C₁` as paths with endpoints,
* `C₂` as `RwEq` witnesses between parallel paths.

Boundary maps are defined as formal differences:

* `∂₁(path) = target - source`,
* `∂₂(witness) = path₂ - path₁`.

We prove `∂₁ ∘ ∂₂ = 0`.  For homology the chains are the free abelian groups on the cells
(`chainBoundary1`, `chainBoundary2`), with the triangles `p, q, p · q` as further 2-cells:

* `H₁` is the loops at a point, where two loops are identified when their difference bounds a
  2-chain.  So `p · q` and `q · p` have the same class (`homologous_comm`).
* `H₂` is the 2-cycles modulo the boundaries of the 3-cells listed in `ThreeBoundary`.

A path contains an equality of its ends, so the spaces here are discrete: every 1-chain bounds
(`oneBoundaries_eq_top`), and `H₁` and `H₂` have one element (`h1_eq`, `h2_eq`), as they should
for a discrete space.  That is why `h1EquivPi1` holds without passing to the abelianization.

Near the end the file records that the rules and the listed critical pairs are finitely
many.
-/

namespace ComputationalPaths.Path.Algebra

open ComputationalPaths
open ComputationalPaths.Path

universe u v

noncomputable section

/-! ## Formal differences and chain groups -/

/-- A formal difference `pos - neg`. -/
structure FormalDiff (α : Type u) where
  pos : α
  neg : α

namespace FormalDiff

/-- A formal difference is zero when both entries coincide. -/
noncomputable def IsZero {α : Type u} (x : FormalDiff α) : Prop :=
  x.pos = x.neg

@[simp] theorem isZero_mk {α : Type u} (x y : α) :
    IsZero (FormalDiff.mk x y) ↔ x = y := Iff.rfl

/-- Map a formal difference componentwise. -/
noncomputable def map {α : Type u} {β : Type v} (f : α → β) (x : FormalDiff α) : FormalDiff β :=
  ⟨f x.pos, f x.neg⟩

@[simp] theorem map_pos {α : Type u} {β : Type v}
    (f : α → β) (x : FormalDiff α) :
    (map f x).pos = f x.pos := rfl

@[simp] theorem map_neg {α : Type u} {β : Type v}
    (f : α → β) (x : FormalDiff α) :
    (map f x).neg = f x.neg := rfl

end FormalDiff

/-- Degree-1 cells: computational paths with explicit endpoints. -/
structure OneCell (A : Type u) where
  src : A
  tgt : A
  path : Path src tgt

/-- Degree-2 cells: `RwEq` witnesses between parallel computational paths. -/
structure TwoCell (A : Type u) where
  src : A
  tgt : A
  path₁ : Path src tgt
  path₂ : Path src tgt
  witness : RwEq path₁ path₂

/-- The 0-cells: the points of `A`. -/
abbrev C0 (A : Type u) : Type u := A
/-- The 1-cells: the paths of `A` with their ends. -/
abbrev C1 (A : Type u) : Type u := OneCell A
/-- The 2-cells: the rewrites between paths of `A`. -/
abbrev C2 (A : Type u) : Type (u + 1) := TwoCell A

/-- `∂₁(path) = target - source`. -/
noncomputable def boundary1 {A : Type u} (x : C1 A) : FormalDiff (C0 A) :=
  ⟨x.tgt, x.src⟩

/-- `∂₂(witness) = path₂ - path₁`. -/
noncomputable def boundary2 {A : Type u} (x : C2 A) : FormalDiff (C1 A) :=
  ⟨⟨x.src, x.tgt, x.path₂⟩, ⟨x.src, x.tgt, x.path₁⟩⟩

/-- Extend `∂₁` to formal differences of 1-cells. -/
noncomputable def boundary1OnDiff {A : Type u} (x : FormalDiff (C1 A)) :
    FormalDiff (FormalDiff (C0 A)) :=
  ⟨boundary1 x.pos, boundary1 x.neg⟩

/-- The `RwEq` witness ensures both path representatives induce the same 0-boundary. -/
theorem boundary1_eq_of_rweq {A : Type u} {a b : A}
    {p q : Path a b} (h : RwEq p q) :
    boundary1 (A := A) ⟨a, b, p⟩ = boundary1 (A := A) ⟨a, b, q⟩ := by
  have _ : p.toEq = q.toEq := rweq_toEq h
  rfl

/-- Chain condition: `∂₁ ∘ ∂₂ = 0`. -/
theorem d_comp_d_eq_zero {A : Type u} (x : C2 A) :
    FormalDiff.IsZero (boundary1OnDiff (A := A) (boundary2 (A := A) x)) := by
  cases x with
  | mk src tgt p₁ p₂ h =>
      change boundary1 (A := A) ⟨src, tgt, p₂⟩ =
        boundary1 (A := A) ⟨src, tgt, p₁⟩
      simpa using boundary1_eq_of_rweq
        (A := A) (a := src) (b := tgt) (p := p₂) (q := p₁)
        (h := rweq_symm h)

/-- Build a 2-cell directly from a primitive `Step`. -/
noncomputable def twoCellOfStep {A : Type u} {a b : A}
    {p q : Path a b} (h : Step p q) : C2 A where
  src := a
  tgt := b
  path₁ := p
  path₂ := q
  witness := RwEq.step h

/-- The chain condition also holds for primitive step-generated 2-cells. -/
theorem d_comp_d_eq_zero_of_step {A : Type u} {a b : A}
    {p q : Path a b} (h : Step p q) :
    FormalDiff.IsZero
      (boundary1OnDiff (A := A)
        (boundary2 (A := A) (twoCellOfStep (A := A) (a := a) (b := b) (p := p) (q := q) h))) :=
  d_comp_d_eq_zero (A := A) (twoCellOfStep (A := A) (a := a) (b := b) (p := p) (q := q) h)

/-! ## Chains -/

/-- A triangle: two paths that can be composed.  Its third side is the composite. -/
structure Triangle (A : Type u) where
  src : A
  mid : A
  tgt : A
  first : Path src mid
  second : Path mid tgt

/-- The generator of the 1-chains given by a path. -/
def chain1 {A : Type u} {a b : A} (p : Path a b) : FreeAbelianGroup (C1 A) :=
  FreeAbelianGroup.of ⟨a, b, p⟩

/-- `∂₁` on 1-chains: target minus source. -/
def chainBoundary1 (A : Type u) : FreeAbelianGroup (C1 A) →+ FreeAbelianGroup (C0 A) :=
  FreeAbelianGroup.lift fun x => FreeAbelianGroup.of x.tgt - FreeAbelianGroup.of x.src

/-- The boundary of a generating 2-chain: `path₂ - path₁` for a 2-cell between parallel paths,
and `p + q - p · q` for a triangle. -/
def cellBoundary2 {A : Type u} : C2 A ⊕ Triangle A → FreeAbelianGroup (C1 A)
  | Sum.inl x => chain1 x.path₂ - chain1 x.path₁
  | Sum.inr t => chain1 t.first + chain1 t.second - chain1 (Path.trans t.first t.second)

/-- `∂₂` on 2-chains. -/
def chainBoundary2 (A : Type u) :
    FreeAbelianGroup (C2 A ⊕ Triangle A) →+ FreeAbelianGroup (C1 A) :=
  FreeAbelianGroup.lift cellBoundary2

@[simp] theorem chainBoundary1_chain1 {A : Type u} {a b : A} (p : Path a b) :
    chainBoundary1 A (chain1 p) = FreeAbelianGroup.of b - FreeAbelianGroup.of a :=
  FreeAbelianGroup.lift_apply_of _ _

@[simp] theorem chainBoundary2_of {A : Type u} (x : C2 A ⊕ Triangle A) :
    chainBoundary2 A (FreeAbelianGroup.of x) = cellBoundary2 x :=
  FreeAbelianGroup.lift_apply_of _ _

/-- The chain condition on chains: `∂₁ ∘ ∂₂ = 0`. -/
theorem chainBoundary1_chainBoundary2 {A : Type u} (x : FreeAbelianGroup (C2 A ⊕ Triangle A)) :
    chainBoundary1 A (chainBoundary2 A x) = 0 := by
  have h : (chainBoundary1 A).comp (chainBoundary2 A) = 0 := by
    refine FreeAbelianGroup.lift_ext _ _ fun x => ?_
    show chainBoundary1 A (chainBoundary2 A (FreeAbelianGroup.of x)) = 0
    rw [chainBoundary2_of]
    cases x with
    | inl x => simp [cellBoundary2]
    | inr t => simp [cellBoundary2]
  exact DFunLike.congr_fun h x

/-! ## First homology and the fundamental group -/

/-- The 1-chains that bound a 2-chain. -/
def oneBoundaries (A : Type u) : AddSubgroup (FreeAbelianGroup (C1 A)) :=
  (chainBoundary2 A).range

/-- Two loops are homologous when their difference bounds a 2-chain (Hatcher, Section 2.1). -/
noncomputable def boundary1Rel {A : Type u} (a : A) (p q : Path a a) : Prop :=
  chain1 p - chain1 q ∈ oneBoundaries A

/-- Setoid for first homology at basepoint `a`. -/
noncomputable def boundary1Setoid {A : Type u} (a : A) : Setoid (Path a a) where
  r := boundary1Rel a
  iseqv :=
    { refl := fun p => by
        show chain1 p - chain1 p ∈ oneBoundaries A
        rw [sub_self]
        exact zero_mem _
      symm := fun {p q} h => by
        show chain1 q - chain1 p ∈ oneBoundaries A
        rw [← neg_sub]
        exact neg_mem h
      trans := fun {p q r} hpq hqr => by
        show chain1 p - chain1 r ∈ oneBoundaries A
        rw [← sub_add_sub_cancel (chain1 p) (chain1 q) (chain1 r)]
        exact add_mem hpq hqr }

/-- The first homology of the path complex of `A`, represented by loops at `a`: loops modulo
boundaries of 2-chains. -/
abbrev H1 (A : Type u) (a : A) : Type u :=
  Quot (boundary1Setoid (A := A) a).r

/-- Loops that are equal up to rewriting are homologous. -/
theorem homologous_of_rweq {A : Type u} {a : A} {p q : Path a a} (h : RwEq p q) :
    boundary1Rel a p q :=
  ⟨FreeAbelianGroup.of (Sum.inl ⟨a, a, q, p, rweq_symm h⟩), chainBoundary2_of _⟩

/-- The class of a composite is the sum of the classes. -/
theorem chain1_trans_mem {A : Type u} {a b c : A} (p : Path a b) (q : Path b c) :
    chain1 p + chain1 q - chain1 (Path.trans p q) ∈ oneBoundaries A :=
  ⟨FreeAbelianGroup.of (Sum.inr ⟨a, b, c, p, q⟩), chainBoundary2_of _⟩

/-- The order of two loops doesn't matter in homology. -/
theorem homologous_comm {A : Type u} {a : A} (p q : Path a a) :
    boundary1Rel a (Path.trans p q) (Path.trans q p) := by
  have h := sub_mem (chain1_trans_mem q p) (chain1_trans_mem p q)
  have e : chain1 q + chain1 p - chain1 (Path.trans q p) -
      (chain1 p + chain1 q - chain1 (Path.trans p q)) =
        chain1 (Path.trans p q) - chain1 (Path.trans q p) := by abel
  rwa [e] at h

/-- The map on 1-chains induced by a function. -/
def chainMap1 {A B : Type u} (f : A → B) :
    FreeAbelianGroup (C1 A) →+ FreeAbelianGroup (C1 B) :=
  FreeAbelianGroup.lift fun x => chain1 (Path.congrArg f x.path)

@[simp] theorem chainMap1_chain1 {A B : Type u} (f : A → B) {a b : A} (p : Path a b) :
    chainMap1 f (chain1 p) = chain1 (Path.congrArg f p) :=
  FreeAbelianGroup.lift_apply_of _ _

/-- Induced maps send boundaries to boundaries. -/
theorem chainMap1_mem {A B : Type u} (f : A → B) {x : FreeAbelianGroup (C1 A)}
    (h : x ∈ oneBoundaries A) : chainMap1 f x ∈ oneBoundaries B := by
  obtain ⟨y, rfl⟩ := h
  let g : FreeAbelianGroup (C2 A ⊕ Triangle A) →+ FreeAbelianGroup (C2 B ⊕ Triangle B) :=
    FreeAbelianGroup.lift fun
      | Sum.inl x => FreeAbelianGroup.of (Sum.inl ⟨f x.src, f x.tgt, Path.congrArg f x.path₁,
          Path.congrArg f x.path₂, rweq_congrArg_of_rweq f x.witness⟩)
      | Sum.inr t => FreeAbelianGroup.of (Sum.inr ⟨f t.src, f t.mid, f t.tgt,
          Path.congrArg f t.first, Path.congrArg f t.second⟩)
  have hg : (chainMap1 f).comp (chainBoundary2 A) = (chainBoundary2 B).comp g := by
    refine FreeAbelianGroup.lift_ext _ _ fun x => ?_
    show chainMap1 f (chainBoundary2 A (FreeAbelianGroup.of x)) =
      chainBoundary2 B (g (FreeAbelianGroup.of x))
    rw [chainBoundary2_of, FreeAbelianGroup.lift_apply_of]
    cases x with
    | inl x =>
      rw [chainBoundary2_of]
      simp only [cellBoundary2, map_sub, chainMap1_chain1]
    | inr t =>
      rw [chainBoundary2_of]
      simp only [cellBoundary2, map_sub, map_add, chainMap1_chain1, Path.congrArg_trans]
  exact ⟨g y, (DFunLike.congr_fun hg y).symm⟩

/-- Every 1-chain is a boundary, because every path is a loop that can be rewritten to the
constant loop. -/
theorem oneBoundaries_eq_top (A : Type u) : oneBoundaries A = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using FreeAbelianGroup.induction_on with
  | zero => exact zero_mem _
  | of x =>
    obtain ⟨a, b, p⟩ := x
    obtain rfl := p.toEq
    have h₁ : chain1 p - chain1 (Path.refl a) ∈ oneBoundaries A :=
      homologous_of_rweq (QuotientPathInduction.rweqAny p (Path.refl a))
    have h₂ := chain1_trans_mem (Path.refl a) (Path.refl a)
    have e : chain1 p = chain1 p - chain1 (Path.refl a) + (chain1 (Path.refl a) +
        chain1 (Path.refl a) - chain1 (Path.trans (Path.refl a) (Path.refl a))) := by
      rw [Path.trans_refl_left]; abel
    show chain1 p ∈ oneBoundaries A
    rw [e]
    exact add_mem h₁ h₂
  | neg x h => exact neg_mem h
  | add x y hx hy => exact add_mem hx hy

/-- The first homology has one element. -/
theorem h1_eq {A : Type u} {a : A} (x y : H1 A a) : x = y := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      refine Quot.sound ?_
      show chain1 p - chain1 q ∈ oneBoundaries A
      rw [oneBoundaries_eq_top]
      trivial

/-- Comparison map `H₁ → π₁`.  It is well defined only because `π₁` has one element here. -/
noncomputable def h1ToPi1 {A : Type u} {a : A} : H1 A a → π₁(A, a) :=
  Quot.lift
    (fun p : Path a a => Quot.mk _ p)
    (by
      intro p q _
      exact Quot.sound ⟨QuotientPathInduction.rweqAny p q⟩)

/-- Comparison map `π₁ → H₁`, the Hurewicz map. -/
noncomputable def pi1ToH1 {A : Type u} {a : A} : π₁(A, a) → H1 A a :=
  Quot.lift
    (fun p : Path a a => Quot.mk _ p)
    (by
      rintro p q ⟨h⟩
      exact Quot.sound (homologous_of_rweq h))

@[simp] theorem pi1ToH1_h1ToPi1 {A : Type u} {a : A} (x : H1 A a) :
    pi1ToH1 (h1ToPi1 x) = x := by
  refine Quot.inductionOn x ?_
  intro p
  rfl

@[simp] theorem h1ToPi1_pi1ToH1 {A : Type u} {a : A} (x : π₁(A, a)) :
    h1ToPi1 (pi1ToH1 x) = x := by
  refine Quot.inductionOn x ?_
  intro p
  rfl

/-- `H₁` is equivalent to the fundamental group `π₁`.  In general `H₁` is the abelianization of
`π₁`; here both have one element. -/
noncomputable def h1EquivPi1 (A : Type u) (a : A) : SimpleEquiv (H1 A a) (π₁(A, a)) where
  toFun := h1ToPi1
  invFun := pi1ToH1
  left_inv := pi1ToH1_h1ToPi1
  right_inv := h1ToPi1_pi1ToH1

/-! ## Second homology and 3-cell boundaries -/

/-- A 3-cell records two parallel `RwEq` witnesses between the same pair of paths. -/
structure ThreeCell (A : Type u) where
  src : A
  tgt : A
  path₁ : Path src tgt
  path₂ : Path src tgt
  leftWitness : RwEq path₁ path₂
  rightWitness : RwEq path₁ path₂

namespace ThreeCell

/-- Left 2-cell boundary of a 3-cell. -/
noncomputable def leftBoundary {A : Type u} (x : ThreeCell A) : C2 A :=
  ⟨x.src, x.tgt, x.path₁, x.path₂, x.leftWitness⟩

/-- Right 2-cell boundary of a 3-cell. -/
noncomputable def rightBoundary {A : Type u} (x : ThreeCell A) : C2 A :=
  ⟨x.src, x.tgt, x.path₁, x.path₂, x.rightWitness⟩

end ThreeCell

/-- `∂₃` sends a 3-cell to the formal difference of its two 2-cell boundaries. -/
noncomputable def boundary3 {A : Type u} (x : ThreeCell A) : FormalDiff (C2 A) :=
  ⟨x.rightBoundary, x.leftBoundary⟩

/-- The generator of the 2-chains given by a rewriting between parallel paths. -/
def chain2 {A : Type u} {a b : A} {p q : Path a b} (h : RwEq p q) :
    FreeAbelianGroup (C2 A ⊕ Triangle A) :=
  FreeAbelianGroup.of (Sum.inl ⟨a, b, p, q, h⟩)

/-- The generator of the 2-chains given by a triangle. -/
def triangle {A : Type u} {a b c : A} (p : Path a b) (q : Path b c) :
    FreeAbelianGroup (C2 A ⊕ Triangle A) :=
  FreeAbelianGroup.of (Sum.inr ⟨a, b, c, p, q⟩)

/-- The boundaries of the 3-cells: parallel rewritings, vertical and horizontal composites of
rewritings, and the tetrahedron on three composable paths. -/
inductive ThreeBoundary {A : Type u} : FreeAbelianGroup (C2 A ⊕ Triangle A) → Prop where
  | parallel {a b : A} {p q : Path a b} (h k : RwEq p q) : ThreeBoundary (chain2 h - chain2 k)
  | vertical {a b : A} {p q r : Path a b} (h : RwEq p q) (k : RwEq q r) :
      ThreeBoundary (chain2 h + chain2 k - chain2 (rweq_trans h k))
  | horizontal {a b c : A} {p p' : Path a b} {q q' : Path b c} (h : RwEq p p')
      (k : RwEq q q') :
      ThreeBoundary (triangle p' q' - triangle p q -
        (chain2 h + chain2 k - chain2 (rweq_trans_congr h k)))
  | tetrahedron {a b c d : A} (p : Path a b) (q : Path b c) (r : Path c d) :
      ThreeBoundary (triangle p q + triangle (Path.trans p q) r -
        (triangle q r + triangle p (Path.trans q r)))

/-- The 2-chains that bound a 3-chain. -/
def twoBoundaries (A : Type u) : AddSubgroup (FreeAbelianGroup (C2 A ⊕ Triangle A)) :=
  AddSubgroup.closure {x | ThreeBoundary x}

/-- The 2-cycles: 2-chains with zero boundary. -/
abbrev TwoCycles (A : Type u) : Type (u + 1) := (chainBoundary2 A).ker

theorem chainBoundary2_chain2 {A : Type u} {a b : A} {p q : Path a b} (h : RwEq p q) :
    chainBoundary2 A (chain2 h) = chain1 q - chain1 p :=
  chainBoundary2_of _

theorem chainBoundary2_triangle {A : Type u} {a b c : A} (p : Path a b) (q : Path b c) :
    chainBoundary2 A (triangle p q) = chain1 p + chain1 q - chain1 (Path.trans p q) :=
  chainBoundary2_of _

/-- The boundaries of 3-cells are cycles: `∂₂ ∘ ∂₃ = 0`. -/
theorem twoBoundaries_le (A : Type u) : twoBoundaries A ≤ (chainBoundary2 A).ker := by
  refine (AddSubgroup.closure_le _).2 fun x hx => ?_
  show chainBoundary2 A x = 0
  cases hx with
  | parallel h k => rw [map_sub, chainBoundary2_chain2, chainBoundary2_chain2, sub_self]
  | vertical h k =>
    rw [map_sub, map_add, chainBoundary2_chain2, chainBoundary2_chain2, chainBoundary2_chain2]
    abel
  | horizontal h k =>
    simp only [map_sub, map_add, chainBoundary2_chain2, chainBoundary2_triangle]
    abel
  | tetrahedron p q r =>
    simp only [map_sub, map_add, chainBoundary2_triangle, Path.trans_assoc]
    abel

/-- Two 2-cycles are homologous when they differ by the boundary of a 3-chain. -/
noncomputable def boundary2Rel {A : Type u} (x y : TwoCycles A) : Prop :=
  x.1 - y.1 ∈ twoBoundaries A

/-- Two 2-cycles are related if they differ by a boundary. -/
noncomputable def boundary2Setoid (A : Type u) : Setoid (TwoCycles A) where
  r := boundary2Rel (A := A)
  iseqv :=
    { refl := fun x => by
        show x.1 - x.1 ∈ twoBoundaries A
        rw [sub_self]
        exact zero_mem _
      symm := fun {x y} h => by
        show y.1 - x.1 ∈ twoBoundaries A
        rw [← neg_sub]
        exact neg_mem h
      trans := fun {x y z} hxy hyz => by
        show x.1 - z.1 ∈ twoBoundaries A
        rw [← sub_add_sub_cancel x.1 y.1 z.1]
        exact add_mem hxy hyz }

/-- Second homology of the path complex: 2-cycles modulo boundaries of 3-cells. -/
abbrev H2 (A : Type u) : Type (u + 1) :=
  Quot (boundary2Setoid (A := A)).r

/-- The two sides of a 3-cell are homologous: their difference is a 2-cycle whose class is the
class of zero. -/
theorem h2_identifies_three_boundaries {A : Type u} (x : ThreeCell A) :
    Quot.mk (boundary2Setoid (A := A)).r
        ⟨chain2 x.leftWitness - chain2 x.rightWitness,
          twoBoundaries_le A (AddSubgroup.subset_closure (.parallel _ _))⟩ =
      Quot.mk (boundary2Setoid (A := A)).r 0 := by
  refine Quot.sound ?_
  show chain2 x.leftWitness - chain2 x.rightWitness - 0 ∈ twoBoundaries A
  rw [sub_zero]
  exact AddSubgroup.subset_closure (.parallel _ _)

/-- A 2-cell between different paths is not a cycle, so it has no class in `H₂`. -/
theorem chain2_not_cycle {A : Type u} {a b : A} {p q : Path a b} (h : RwEq p q)
    (hpq : p ≠ q) : chain2 h ∉ (chainBoundary2 A).ker := by
  classical
  intro hk
  have hk' : chainBoundary2 A (chain2 h) = 0 := hk
  rw [chainBoundary2_chain2, sub_eq_zero] at hk'
  have := FreeAbelianGroup.of_injective hk'
  exact hpq (by cases this; rfl)

/-- A rewriting from the constant path to a given path. -/
noncomputable def coneCell {A : Type u} (x : C1 A) : FreeAbelianGroup (C2 A ⊕ Triangle A) :=
  triangle (Path.refl x.src) (Path.refl x.src) +
    chain2 (QuotientPathInduction.rweqAny (QuotientPathInduction.emptyTrace x.path.toEq) x.path)

/-- The second homology has one element: a 2-chain is homologous to the cone on its boundary,
so a cycle is a boundary. -/
theorem h2_eq {A : Type u} (x y : H2 A) : x = y := by
  let cone : FreeAbelianGroup (C1 A) →+ FreeAbelianGroup (C2 A ⊕ Triangle A) :=
    FreeAbelianGroup.lift coneCell
  have hcone : ∀ {a b : A} (p : Path a b), cone (chain1 p) = coneCell ⟨a, b, p⟩ :=
    fun p => FreeAbelianGroup.lift_apply_of _ _
  have sub_mem' : ∀ {z}, ThreeBoundary z → z ∈ twoBoundaries A :=
    fun h => AddSubgroup.subset_closure h
  -- a generator is homologous to the cone on its boundary
  have key : ∀ z : FreeAbelianGroup (C2 A ⊕ Triangle A),
      z - cone (chainBoundary2 A z) ∈ twoBoundaries A := by
    intro z
    induction z using FreeAbelianGroup.induction_on with
    | zero => rw [map_zero, map_zero, sub_zero]; exact zero_mem _
    | of c =>
      cases c with
      | inl c =>
        obtain ⟨a, b, p, q, h⟩ := c
        have e : chain2 h - cone (chainBoundary2 A (chain2 h)) =
            (chain2 (QuotientPathInduction.rweqAny
                (QuotientPathInduction.emptyTrace p.toEq) p) + chain2 h -
              chain2 (rweq_trans (QuotientPathInduction.rweqAny
                (QuotientPathInduction.emptyTrace p.toEq) p) h)) +
            (chain2 (rweq_trans (QuotientPathInduction.rweqAny
                (QuotientPathInduction.emptyTrace p.toEq) p) h) -
              chain2 (QuotientPathInduction.rweqAny
                (QuotientPathInduction.emptyTrace q.toEq) q)) := by
          rw [chainBoundary2_chain2, map_sub, hcone, hcone]
          unfold coneCell
          abel
        show chain2 h - cone (chainBoundary2 A (chain2 h)) ∈ twoBoundaries A
        rw [e]
        exact add_mem (sub_mem' (.vertical _ _)) (sub_mem' (.parallel _ _))
      | inr c =>
        obtain ⟨a, b, c, p, q⟩ := c
        obtain rfl := p.toEq
        obtain rfl := q.toEq
        let hp := QuotientPathInduction.rweqAny (Path.refl a) p
        let hq := QuotientPathInduction.rweqAny (Path.refl a) q
        let hpq := QuotientPathInduction.rweqAny (Path.refl a) (Path.trans p q)
        have e : triangle p q - cone (chainBoundary2 A (triangle p q)) =
            (triangle p q - triangle (Path.refl a) (Path.refl a) -
              (chain2 hp + chain2 hq - chain2 (rweq_trans_congr hp hq))) +
            (chain2 hpq - chain2 (rweq_trans_congr hp hq)) := by
          rw [chainBoundary2_triangle, map_sub, map_add, hcone, hcone, hcone]
          show triangle p q -
            (triangle (Path.refl a) (Path.refl a) + chain2 hp +
              (triangle (Path.refl a) (Path.refl a) + chain2 hq) -
              (triangle (Path.refl a) (Path.refl a) + chain2 hpq)) = _
          abel
        show triangle p q - cone (chainBoundary2 A (triangle p q)) ∈ twoBoundaries A
        rw [e]
        exact add_mem (sub_mem' (.horizontal hp hq))
          (sub_mem' (.parallel hpq (rweq_trans_congr hp hq)))
    | neg z h =>
      rw [map_neg, map_neg, ← neg_sub']
      exact neg_mem h
    | add z w hz hw =>
      rw [map_add, map_add, add_sub_add_comm]
      exact add_mem hz hw
  have cyc : ∀ z : TwoCycles A, z.1 ∈ twoBoundaries A := by
    intro z
    have h := key z.1
    rwa [show chainBoundary2 A z.1 = 0 from z.2, map_zero, sub_zero] at h
  induction x using Quot.ind with
  | _ x =>
    induction y using Quot.ind with
    | _ y => exact Quot.sound (sub_mem (cyc x) (cyc y))

/-- The rules form a finite list, and the list of critical pairs has 33 entries.  This
does not bound the second homology. -/
theorem finiteRules_and_criticalPairs_count :
    ComputationalPaths.Path.Rewriting.HasFiniteStepRuleList ∧
      ComputationalPaths.Path.Rewriting.criticalPairNames.length = 33 :=
  ⟨ComputationalPaths.Path.Rewriting.hasFiniteStepRuleList,
    ComputationalPaths.Path.Rewriting.criticalPairNames_length⟩

/-! ## Euler characteristic on path-level cell data -/

/-- Finite 0/1/2-skeleton data built from computational paths. -/
structure FinitePathComplex (A : Type u) where
  cells0 : List (C0 A)
  cells1 : List (C1 A)
  cells2 : List (C2 A)

/-- Euler characteristic `χ = #C₀ - #C₁ + #C₂`. -/
noncomputable def eulerCharacteristic {A : Type u} (K : FinitePathComplex A) : Int :=
  Int.ofNat K.cells0.length - Int.ofNat K.cells1.length + Int.ofNat K.cells2.length

@[simp] theorem euler_empty {A : Type u} :
    eulerCharacteristic (A := A) ⟨[], [], []⟩ = 0 := by
  simp [eulerCharacteristic]

/-- Formula expansion for `χ` at the computational-path level. -/
theorem euler_formula {A : Type u} (K : FinitePathComplex A) :
    eulerCharacteristic K =
      Int.ofNat K.cells0.length - Int.ofNat K.cells1.length + Int.ofNat K.cells2.length :=
  rfl

/-- Every listed 2-cell satisfies the chain condition `∂₁ ∘ ∂₂ = 0`. -/
theorem finite_chain_condition {A : Type u} (K : FinitePathComplex A) :
    ∀ c ∈ K.cells2,
      FormalDiff.IsZero (boundary1OnDiff (A := A) (boundary2 (A := A) c)) := by
  intro c hc
  exact d_comp_d_eq_zero (A := A) c

end

end ComputationalPaths.Path.Algebra
