/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Knot invariants

This module describes links as closed braids. The moves between diagrams are
a domain-specific step type, an invariant sends each move to a path, and the
number of Fox colourings is such an invariant.

## Mathematical Background

- Every link is the closure of a braid (Alexander).
- Reidemeister moves II and III, conjugation and stabilisation generate the equivalence
  of closed braids (Markov).
- Jones and HOMFLY-PT polynomials are Reidemeister-invariant.
- Vassiliev invariants are finite type invariants obtained from
  extensions to singular diagrams.

## Main results

- `colourings`: the number of Fox colourings is an invariant
- `trefoil_ne_unknot`: no sequence of moves unties the trefoil
- `writhe_stabilise`: the writhe is not an invariant, because stabilisation changes it by 1
- `JonesPolynomial.unlink_value`: the skein relation gives the value `- (q + q⁻¹)` of the
  unlink
- `writhe_finite_type`: the writhe has order 1, and not order 0

## References

- Lickorish, "An Introduction to Knot Theory"
- Kauffman, "Knots and Physics"
- Bar-Natan, "On the Vassiliev knot invariants"
- Birman, "Braids, Links, and Mapping Class Groups"
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace KnotInvariants

universe u

/-! ## Knot diagrams -/

/-- A crossing of a braid: the strand on the left of it, and its sign. -/
abbrev Crossing : Type := Nat × Bool

/-- A link diagram: a braid with `extra + 1` strands, whose ends are joined. -/
structure KnotDiagram where
  /-- Number of strands less one. -/
  extra : Nat
  /-- The crossings from top to bottom. -/
  crossings : List Crossing
  /-- Every crossing has a strand on its right. -/
  wellFormed : ∀ c ∈ crossings, c.1 < extra

/-- Two diagrams with the same strands and crossings are equal. -/
theorem KnotDiagram.ext' {d e : KnotDiagram} (h : d.extra = e.extra)
    (h' : d.crossings = e.crossings) : d = e := by
  cases d
  cases e
  cases h
  cases h'
  rfl

/-- The unknot. -/
def unknotDiagram : KnotDiagram := ⟨0, [], fun _ h => nomatch h⟩

/-- Two separate circles. -/
def unlinkDiagram : KnotDiagram := ⟨1, [], fun _ h => nomatch h⟩

/-- The trefoil: three crossings of two strands. -/
def trefoilDiagram : KnotDiagram := ⟨1, [(0, true), (0, true), (0, true)], by decide⟩

/-! ## Reidemeister moves -/

/-- The moves between closed braids. -/
inductive KnotStep : KnotDiagram → KnotDiagram → Type
  /-- Reidemeister move II: two crossings of opposite sign cancel. -/
  | typeII (d e : KnotDiagram) (u v : List Crossing) (i : Nat) (s : Bool)
      (hn : d.extra = e.extra) (hd : d.crossings = u ++ (i, s) :: (i, !s) :: v)
      (he : e.crossings = u ++ v) : KnotStep d e
  /-- Reidemeister move III, for three crossings of the same sign. -/
  | typeIII (d e : KnotDiagram) (u v : List Crossing) (i : Nat) (s : Bool)
      (hn : d.extra = e.extra)
      (hd : d.crossings = u ++ (i, s) :: (i + 1, s) :: (i, s) :: v)
      (he : e.crossings = u ++ (i + 1, s) :: (i, s) :: (i + 1, s) :: v) : KnotStep d e
  /-- Crossings that don't share a strand change their order. -/
  | far (d e : KnotDiagram) (u v : List Crossing) (i j : Nat) (s t : Bool) (hij : i + 1 < j)
      (hn : d.extra = e.extra) (hd : d.crossings = u ++ (i, s) :: (j, t) :: v)
      (he : e.crossings = u ++ (j, t) :: (i, s) :: v) : KnotStep d e
  /-- The top crossing moves around the closure to the bottom. -/
  | rotate (d e : KnotDiagram) (c : Crossing) (v : List Crossing)
      (hn : d.extra = e.extra) (hd : d.crossings = c :: v)
      (he : e.crossings = v ++ [c]) : KnotStep d e
  /-- Reidemeister move I: a new strand with one crossing. -/
  | stabilise (d e : KnotDiagram) (s : Bool) (hn : e.extra = d.extra + 1)
      (he : e.crossings = d.crossings ++ [(d.extra, s)]) : KnotStep d e

/-- Diagrams of the same link. -/
inductive ReidemeisterEquiv : KnotDiagram → KnotDiagram → Prop
  /-- Reflexivity. -/
  | refl (d : KnotDiagram) : ReidemeisterEquiv d d
  /-- A move forwards. -/
  | forward {d e f : KnotDiagram} : ReidemeisterEquiv d e → KnotStep e f → ReidemeisterEquiv d f
  /-- A move backwards. -/
  | backward {d e f : KnotDiagram} : ReidemeisterEquiv d e → KnotStep f e → ReidemeisterEquiv d f

/-- An invariant sends every move to a path. -/
structure KnotInvariant (α : Type u) where
  /-- The value on a diagram. -/
  value : KnotDiagram → α
  /-- A move keeps the value. -/
  step : ∀ {d e}, KnotStep d e → Path (value d) (value e)

/-- An invariant has the same value on diagrams of the same link. -/
theorem KnotInvariant.value_eq {α : Type u} (I : KnotInvariant α) {d e : KnotDiagram}
    (h : ReidemeisterEquiv d e) : I.value d = I.value e := by
  induction h with
  | refl => rfl
  | forward _ s ih => exact ih.trans (I.step s).toEq
  | backward _ s ih => exact ih.trans (I.step s).toEq.symm

/-! ## Fox colourings -/

section Colourings

variable {R : Type} [CommRing R]

/-- Colours of the strands.  They are written for all numbers, and only those of the strands
matter. -/
abbrev Colours (R : Type) : Type := Nat → R

/-- The colours below a crossing.  The strand that passes under changes its colour from `x`
to `2 y - x`, where `y` is the colour of the strand above. -/
def cross (c : Crossing) (x : Colours R) : Colours R := fun k =>
  if k = c.1 then (if c.2 then x (c.1 + 1) else 2 * x c.1 - x (c.1 + 1))
  else if k = c.1 + 1 then (if c.2 then 2 * x (c.1 + 1) - x c.1 else x c.1)
  else x k

/-- The colours below a list of crossings. -/
def run (w : List Crossing) (x : Colours R) : Colours R :=
  w.foldl (fun y c => cross c y) x

theorem run_append (u v : List Crossing) (x : Colours R) :
    run (u ++ v) x = run v (run u x) := List.foldl_append ..

theorem run_cons (c : Crossing) (v : List Crossing) (x : Colours R) :
    run (c :: v) x = run v (cross c x) := rfl

/-- Move II keeps the colours. -/
theorem cross_cancel (i : Nat) (s : Bool) (x : Colours R) :
    cross (i, !s) (cross (i, s) x) = x := by
  funext k
  cases s <;> simp only [cross, Bool.not_true, Bool.not_false] <;>
    by_cases h : k = i <;> by_cases h' : k = i + 1 <;> simp [h, h']

/-- Move III keeps the colours. -/
theorem cross_braid (i : Nat) (s : Bool) (x : Colours R) :
    cross (i, s) (cross (i + 1, s) (cross (i, s) x)) =
      cross (i + 1, s) (cross (i, s) (cross (i + 1, s) x)) := by
  have e1 : ¬ (i = i + 1 + 1) := by omega
  have e2 : ¬ (i + 1 + 1 = i) := by omega
  funext k
  rcases (show k = i ∨ k = i + 1 ∨ k = i + 2 ∨ k ≠ i ∧ k ≠ i + 1 ∧ k ≠ i + 2 by omega) with
    h | h | h | ⟨h, h', h''⟩
  · rw [h]
    cases s <;> simp [cross, e1, e2]; ring
  · rw [h]
    cases s <;> simp [cross, e1, e2]
  · rw [h]
    cases s <;> simp [cross, e1, e2]; ring
  · cases s <;> simp [cross, h, h', h'']

/-- Distant crossings can be exchanged. -/
theorem cross_far (i j : Nat) (s t : Bool) (h : i + 1 < j) (x : Colours R) :
    cross (j, t) (cross (i, s) x) = cross (i, s) (cross (j, t) x) := by
  have h1 : i ≠ j := by omega
  have h2 : i + 1 ≠ j := by omega
  have h3 : i ≠ j + 1 := by omega
  funext k
  simp only [cross]
  by_cases a : k = i <;> by_cases b : k = i + 1 <;> by_cases c : k = j <;>
    by_cases d : k = j + 1 <;>
    simp [a, b, c, d, h1, h2, h3, h1.symm, h2.symm, h3.symm]

/-- Crossings on the first `n + 1` strands don't change the other colours. -/
theorem run_apply_of_gt (n : Nat) (w : List Crossing) (hw : ∀ c ∈ w, c.1 < n)
    (x : Colours R) (k : Nat) (hk : n < k) : run w x k = x k := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih =>
      have hc := hw c List.mem_cons_self
      rw [run_cons, ih (fun c h => hw c (List.mem_cons_of_mem _ h))]
      show (if k = c.1 then _ else if k = c.1 + 1 then _ else x k) = x k
      rw [if_neg (by omega), if_neg (by omega)]

/-- And they don't look at the other colours. -/
theorem run_congr (n : Nat) (w : List Crossing) (hw : ∀ c ∈ w, c.1 < n)
    (x y : Colours R) (h : ∀ k, k ≤ n → x k = y k) (k : Nat) (hk : k ≤ n) :
    run w x k = run w y k := by
  induction w generalizing x y with
  | nil => exact h k hk
  | cons c w ih =>
      have hc := hw c List.mem_cons_self
      rw [run_cons, run_cons]
      refine ih (fun c h => hw c (List.mem_cons_of_mem _ h)) _ _ (fun j hj => ?_)
      simp only [cross]
      rw [h c.1 (by omega), h (c.1 + 1) (by omega), h j hj]

/-- The colourings of a closed braid: the colours at the bottom are those at the top.  The
unused colours are 0. -/
def Colouring (R : Type) [CommRing R] (d : KnotDiagram) : Type :=
  {x : Colours R // (∀ k, d.extra < k → x k = 0) ∧ run d.crossings x = x}

/-- The crossings of a diagram bring the colours of a colouring back. -/
theorem Colouring.run_eq {d : KnotDiagram} (x : Colouring R d) (w : List Crossing)
    (h : d.crossings = w) : run w x.1 = x.1 := by
  subst h
  exact x.2.2

/-- Diagrams on the same strands have the same colourings if the crossings act in the same
way. -/
def colouringCongr {d e : KnotDiagram} (hn : d.extra = e.extra)
    (h : ∀ x : Colours R, run d.crossings x = run e.crossings x) :
    Colouring R d ≃ Colouring R e :=
  Equiv.subtypeEquivRight (fun x => by rw [hn, h x])

/-- Moving the top crossing to the bottom moves the colours along. -/
def colouringRotate {d e : KnotDiagram} (c : Crossing) (v : List Crossing)
    (hn : d.extra = e.extra) (hd : d.crossings = c :: v) (he : e.crossings = v ++ [c]) :
    Colouring R d ≃ Colouring R e where
  toFun := fun x => ⟨cross c x.1, by
      have hc := d.wellFormed c (by rw [hd]; exact List.mem_cons_self)
      intro k hk
      show (if k = c.1 then _ else if k = c.1 + 1 then _ else x.1 k) = 0
      rw [if_neg (by omega), if_neg (by omega)]
      exact x.2.1 k (by omega), by
      have h := x.run_eq _ hd
      rw [run_cons] at h
      rw [he, run_append, h]
      rfl⟩
  invFun := fun y => ⟨run v y.1, by
      intro k hk
      have hv : ∀ b ∈ v, b.1 < d.extra := fun b hb =>
        d.wellFormed b (by rw [hd]; exact List.mem_cons_of_mem _ hb)
      rw [run_apply_of_gt d.extra v hv _ k hk]
      exact y.2.1 k (by omega), by
      have h := y.run_eq _ he
      rw [run_append] at h
      rw [hd, run_cons]
      exact _root_.congrArg (run v) h⟩
  left_inv := fun x => Subtype.ext (by
    have h := x.run_eq _ hd
    rw [run_cons] at h
    exact h)
  right_inv := fun y => Subtype.ext (by
    have h := y.run_eq _ he
    rw [run_append] at h
    exact h)

/-- Below a stabilised braid the colours are those at the top exactly when they were so
before, and the last strand has the colour of the one next to it. -/
theorem run_stabilise (n : Nat) (w : List Crossing) (hw : ∀ c ∈ w, c.1 < n) (s : Bool)
    (x : Colours R) : run (w ++ [(n, s)]) x = x ↔ run w x = x ∧ x (n + 1) = x n := by
  have h1 : run w x (n + 1) = x (n + 1) := run_apply_of_gt n w hw x _ (by omega)
  have hr : run (w ++ [(n, s)]) x = cross (n, s) (run w x) := by rw [run_append]; rfl
  rw [hr]
  constructor
  · intro h
    have ha := congrFun h n
    have hb := congrFun h (n + 1)
    have hx : run w x n = x n ∧ x (n + 1) = x n := by
      cases s
      · simp only [cross, if_true, Bool.false_eq_true, if_false, h1,
          if_neg (Nat.succ_ne_self n)] at ha hb
        constructor
        · linear_combination ha - hb
        · linear_combination ha - 2 * hb
      · simp only [cross, if_true, h1, if_neg (Nat.succ_ne_self n)] at ha hb
        constructor
        · linear_combination ha - hb
        · exact ha
    refine ⟨funext (fun k => ?_), hx.2⟩
    by_cases hk : k = n
    · rw [hk]
      exact hx.1
    · by_cases hk' : k = n + 1
      · rw [hk']
        exact h1
      · have hc := congrFun h k
        simp only [cross, if_neg hk, if_neg hk'] at hc
        exact hc
  · rintro ⟨ha, hb⟩
    rw [ha]
    funext k
    simp only [cross]
    by_cases hk : k = n
    · cases s <;> simp [hk, hb]; ring
    · by_cases hk' : k = n + 1
      · cases s <;> simp [hk', hb]; ring
      · simp [hk, hk']

/-- A stabilised braid has the same colourings. -/
def colouringStabilise {d e : KnotDiagram} (s : Bool) (hn : e.extra = d.extra + 1)
    (he : e.crossings = d.crossings ++ [(d.extra, s)]) :
    Colouring R d ≃ Colouring R e where
  toFun := fun x => ⟨fun k => if k = d.extra + 1 then x.1 d.extra else x.1 k, by
      intro k hk
      show (if k = d.extra + 1 then _ else x.1 k) = 0
      rw [if_neg (by omega)]
      exact x.2.1 k (by omega), by
      rw [he, run_stabilise d.extra _ d.wellFormed]
      refine ⟨funext (fun k => ?_), ?_⟩
      · by_cases hk : d.extra < k
        · exact run_apply_of_gt d.extra _ d.wellFormed _ k hk
        · rw [run_congr d.extra _ d.wellFormed _ x.1
            (fun j hj => if_neg (by omega)) k (by omega), if_neg (by omega)]
          exact congrFun x.2.2 k
      · show (if d.extra + 1 = d.extra + 1 then _ else _) =
          (if d.extra = d.extra + 1 then _ else _)
        rw [if_pos rfl, if_neg (by omega)]⟩
  invFun := fun y => ⟨fun k => if k = d.extra + 1 then 0 else y.1 k, by
      intro k hk
      by_cases h : k = d.extra + 1
      · exact if_pos h
      · exact (if_neg h).trans (y.2.1 k (by omega)), by
      have h := y.run_eq _ he
      rw [run_stabilise d.extra _ d.wellFormed] at h
      funext k
      by_cases hk : d.extra < k
      · exact run_apply_of_gt d.extra _ d.wellFormed _ k hk
      · rw [run_congr d.extra _ d.wellFormed _ y.1
          (fun j hj => if_neg (by omega)) k (by omega), if_neg (by omega)]
        exact congrFun h.1 k⟩
  left_inv := fun x => Subtype.ext (funext (fun k => by
    show (if k = d.extra + 1 then 0 else if k = d.extra + 1 then _ else x.1 k) = x.1 k
    by_cases h : k = d.extra + 1
    · rw [if_pos h]
      exact (x.2.1 k (by omega)).symm
    · rw [if_neg h, if_neg h]))
  right_inv := fun y => Subtype.ext (funext (fun k => by
    have hy := y.run_eq _ he
    rw [run_stabilise d.extra _ d.wellFormed] at hy
    show (if k = d.extra + 1 then (if d.extra = d.extra + 1 then 0 else y.1 d.extra)
      else if k = d.extra + 1 then 0 else y.1 k) = y.1 k
    by_cases h : k = d.extra + 1
    · rw [if_pos h, if_neg (by omega), h]
      exact hy.2.symm
    · rw [if_neg h, if_neg h]))

/-- Every move gives a bijection of the colourings. -/
def KnotStep.colouring {d e : KnotDiagram} : KnotStep d e → (Colouring R d ≃ Colouring R e)
  | typeII _ _ u v i s hn hd he => colouringCongr hn (fun x => by
      rw [hd, he, run_append, run_append, run_cons, run_cons, cross_cancel])
  | typeIII _ _ u v i s hn hd he => colouringCongr hn (fun x => by
      simp only [hd, he, run_append, run_cons, cross_braid])
  | far _ _ u v i j s t hij hn hd he => colouringCongr hn (fun x => by
      rw [hd, he, run_append, run_append, run_cons, run_cons, run_cons, run_cons,
        cross_far i j s t hij])
  | rotate _ _ c v hn hd he => colouringRotate c v hn hd he
  | stabilise _ _ s hn he => colouringStabilise s hn he

end Colourings

/-- The number of colourings with `n` colours is an invariant. -/
noncomputable def colourings (n : Nat) : KnotInvariant Nat where
  value := fun d => Nat.card (Colouring (ZMod n) d)
  step := fun s => Path.stepChain (Nat.card_congr (KnotStep.colouring s))

/-- A colouring of the unknot is one colour. -/
def unknotColouring : Colouring (ZMod 3) unknotDiagram ≃ ZMod 3 where
  toFun := fun x => x.1 0
  invFun := fun a => ⟨fun k => if k = 0 then a else 0,
    fun k hk => if_neg (Nat.pos_iff_ne_zero.1 hk), rfl⟩
  left_inv := fun x => Subtype.ext (funext (fun k => by
    show (if k = 0 then x.1 0 else 0) = x.1 k
    by_cases h : k = 0
    · rw [if_pos h, h]
    · rw [if_neg h]
      exact (x.2.1 k (Nat.pos_of_ne_zero h)).symm))
  right_inv := fun _ => rfl

/-- With three colours, any two colours at the top of the trefoil come back at the bottom. -/
theorem trefoil_run (x : Colours (ZMod 3)) : run trefoilDiagram.crossings x = x := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  funext k
  show cross (0, true) (cross (0, true) (cross (0, true) x)) k = x k
  simp only [cross]
  by_cases h : k = 0
  · simp only [h, if_true]
    simp
    linear_combination (x 1 - x 0) * h3
  · by_cases h' : k = 1
    · simp only [h', if_true]
      simp
      linear_combination (x 1 - x 0) * h3
    · simp [h, h']

/-- A colouring of the trefoil with three colours is a pair of colours. -/
def trefoilColouring : Colouring (ZMod 3) trefoilDiagram ≃ ZMod 3 × ZMod 3 where
  toFun := fun x => (x.1 0, x.1 1)
  invFun := fun a => ⟨fun k => if k = 0 then a.1 else if k = 1 then a.2 else 0, by
    intro k hk
    have h : 1 < k := hk
    show (if k = 0 then _ else if k = 1 then _ else 0) = 0
    rw [if_neg (by omega), if_neg (by omega)], trefoil_run _⟩
  left_inv := fun x => Subtype.ext (funext (fun k => by
    show (if k = 0 then x.1 0 else if k = 1 then x.1 1 else 0) = x.1 k
    by_cases h : k = 0
    · rw [if_pos h, h]
    · by_cases h' : k = 1
      · rw [if_neg h, if_pos h', h']
      · rw [if_neg h, if_neg h']
        exact (x.2.1 k (show 1 < k by omega)).symm))
  right_inv := fun _ => rfl

/-- The unknot has 3 colourings and the trefoil has 9. -/
theorem colourings_values :
    (colourings 3).value unknotDiagram = 3 ∧ (colourings 3).value trefoilDiagram = 9 := by
  constructor
  · show Nat.card (Colouring (ZMod 3) unknotDiagram) = 3
    rw [Nat.card_congr unknotColouring, Nat.card_zmod]
  · show Nat.card (Colouring (ZMod 3) trefoilDiagram) = 9
    rw [Nat.card_congr trefoilColouring, Nat.card_prod, Nat.card_zmod]

/-- So no sequence of moves unties the trefoil. -/
theorem trefoil_ne_unknot : ¬ ReidemeisterEquiv trefoilDiagram unknotDiagram := by
  intro h
  have h1 := (colourings 3).value_eq h
  rw [colourings_values.1, colourings_values.2] at h1
  omega

/-! ## Writhe -/

/-- The sign of a crossing as a number. -/
def signValue (s : Bool) : Int := if s then 1 else -1

/-- The writhe: the sum of the signs. -/
def writhe (w : List Crossing) : Int := (w.map (fun c => signValue c.2)).sum

theorem writhe_append (u v : List Crossing) : writhe (u ++ v) = writhe u + writhe v := by
  simp [writhe]

/-- Stabilisation changes the writhe by 1 or -1. -/
theorem writhe_stabilise (d : KnotDiagram) (s : Bool) :
    writhe (d.crossings ++ [(d.extra, s)]) ≠ writhe d.crossings := by
  rw [writhe_append]
  cases s <;> simp [writhe, signValue]

/-- So the writhe is not an invariant. -/
theorem writhe_not_invariant :
    ¬ ∃ I : KnotInvariant Int, ∀ d, I.value d = writhe d.crossings := by
  rintro ⟨I, h⟩
  have h1 := (I.step (KnotStep.stabilise unknotDiagram ⟨1, [(0, true)], by decide⟩ true rfl
    rfl)).toEq
  rw [h, h] at h1
  exact absurd h1 (by decide)

/-! ## Polynomial data -/

/-- Three diagrams that differ at one place, with a positive crossing, a negative crossing
and none. -/
structure SkeinTriple where
  /-- The diagram without the crossing. -/
  smooth : KnotDiagram
  /-- The crossings above the place. -/
  above : List Crossing
  /-- The crossings below the place. -/
  below : List Crossing
  /-- Together they are those of the diagram. -/
  split : smooth.crossings = above ++ below
  /-- The strand on the left of the place. -/
  strand : Nat
  /-- It has a strand on its right. -/
  strand_lt : strand < smooth.extra

/-- The diagram with a crossing at the place. -/
def SkeinTriple.crossed (t : SkeinTriple) (s : Bool) : KnotDiagram where
  extra := t.smooth.extra
  crossings := t.above ++ (t.strand, s) :: t.below
  wellFormed := by
    intro c hc
    rcases List.mem_append.1 hc with h | h
    · exact t.smooth.wellFormed c (by rw [t.split]; exact List.mem_append_left _ h)
    · rcases List.mem_cons.1 h with h | h
      · rw [h]
        exact t.strand_lt
      · exact t.smooth.wellFormed c (by rw [t.split]; exact List.mem_append_right _ h)

/-- The Jones polynomial as an invariant with values in the Laurent polynomials in a square
root `q` of the variable, given by their coefficients.  The structure lists its properties, and
the existence of such an invariant is not proved here. -/
structure JonesPolynomial extends KnotInvariant (Int → Int) where
  /-- Only finitely many coefficients are not 0. -/
  finite_support : ∀ d, ∃ N : Nat, ∀ e : Int, N < e.natAbs → value d e = 0
  /-- The unknot has the value 1. -/
  unknot : Path (value unknotDiagram) (fun e => if e = 0 then 1 else 0)
  /-- The skein relation `q⁻² V(+) - q² V(-) = (q - q⁻¹) V(0)`. -/
  skein : ∀ (t : SkeinTriple) (e : Int),
    Path (value (t.crossed true) (e + 2) - value (t.crossed false) (e - 2))
      (value t.smooth (e - 1) - value t.smooth (e + 1))

/-- Two strands with one crossing are a diagram of the unknot. -/
theorem one_crossing_unknot (s : Bool) :
    ReidemeisterEquiv unknotDiagram ⟨1, [(0, s)], by simp⟩ :=
  .forward (.refl _) (KnotStep.stabilise _ _ s rfl rfl)

/-- The skein relation for the unlink `L` of two circles: `(q - q⁻¹) V(L) = q⁻² - q²`. -/
theorem JonesPolynomial.unlink (V : JonesPolynomial) (e : Int) :
    V.value unlinkDiagram (e - 1) - V.value unlinkDiagram (e + 1) =
      (if e = -2 then 1 else 0) - (if e = 2 then 1 else 0) := by
  have h := (V.skein ⟨unlinkDiagram, [], [], rfl, 0, Nat.zero_lt_one⟩ e).toEq
  have hv : ∀ s, V.value ⟨1, [(0, s)], by simp⟩ = fun e => if e = 0 then 1 else 0 :=
    fun s => (V.value_eq (one_crossing_unknot s)).symm.trans V.unknot.toEq
  have h1 : V.value ⟨1, [(0, true)], by simp⟩ (e + 2) -
      V.value ⟨1, [(0, false)], by simp⟩ (e - 2) =
      V.value unlinkDiagram (e - 1) - V.value unlinkDiagram (e + 1) := h
  rw [← h1, hv, hv]
  by_cases a : e = -2 <;> by_cases b : e = 2 <;> simp [a, b]; omega

/-- A sequence of coefficients with finite support and period 2 is 0. -/
theorem eq_zero_of_periodic (f : Int → Int) (N : Nat) (hN : ∀ e : Int, N < e.natAbs → f e = 0)
    (h : ∀ e, f e = f (e + 2)) (e : Int) : f e = 0 := by
  have h1 : ∀ k : Nat, f e = f (e + 2 * k) := by
    intro k
    induction k with
    | zero => rw [Int.natCast_zero, Int.mul_zero, Int.add_zero]
    | succ k ih =>
        rw [ih, h, show e + 2 * (k : Int) + 2 = e + 2 * ((k + 1 : Nat) : Int) by omega]
  rw [h1 (N + e.natAbs + 1)]
  exact hN _ (by omega)

/-- So `V(L) = - (q + q⁻¹)`.  This uses that the coefficients have finite support: the relation
alone determines them only up to a sequence of period 2. -/
theorem JonesPolynomial.unlink_value (V : JonesPolynomial) (e : Int) :
    V.value unlinkDiagram e = if e = 1 ∨ e = -1 then -1 else 0 := by
  obtain ⟨N, hN⟩ := V.finite_support unlinkDiagram
  have h := eq_zero_of_periodic
    (fun e => V.value unlinkDiagram e - if e = 1 ∨ e = -1 then -1 else 0) (N + 1)
    (fun e he => by
      show V.value unlinkDiagram e - (if e = 1 ∨ e = -1 then -1 else 0) = 0
      have h0 := hN e (by omega)
      rw [if_neg (by omega)]
      omega)
    (fun e => by
      show V.value unlinkDiagram e - (if e = 1 ∨ e = -1 then -1 else 0) =
        V.value unlinkDiagram (e + 2) - (if e + 2 = 1 ∨ e + 2 = -1 then -1 else 0)
      have h1 := V.unlink (e + 1)
      rw [show e + 1 - 1 = e by omega, show e + 1 + 1 = e + 2 by omega] at h1
      by_cases a : e = -3
      · rw [if_pos (by omega), if_neg (by omega)] at h1
        rw [if_neg (by omega), if_pos (by omega)]
        omega
      · by_cases b : e = 1
        · rw [if_neg (by omega), if_pos (by omega)] at h1
          rw [if_pos (by omega), if_neg (by omega)]
          omega
        · rw [if_neg (by omega), if_neg (by omega)] at h1
          by_cases c : e = -1
          · rw [if_pos (by omega), if_pos (by omega)]
            omega
          · rw [if_neg (by omega), if_neg (by omega)]
            omega) e
  have h2 : V.value unlinkDiagram e - (if e = 1 ∨ e = -1 then -1 else 0) = 0 := h
  omega

/-! ## Vassiliev and finite type invariants -/

/-- A crossing of a singular braid: `none` stands for a double point. -/
abbrev SingularCrossing : Type := Nat × Option Bool

/-- Number of double points. -/
def doublePoints (w : List SingularCrossing) : Nat :=
  (w.filter (fun c => c.2.isNone)).length

/-- The value at a double point is that at the positive crossing less that at the negative
one.  The crossings in `u` have already been read. -/
def extendSingular (f : List Crossing → Int) (u : List Crossing) :
    List SingularCrossing → Int
  | [] => f u
  | (i, some s) :: w => extendSingular f (u ++ [(i, s)]) w
  | (i, none) :: w =>
      extendSingular f (u ++ [(i, true)]) w - extendSingular f (u ++ [(i, false)]) w

/-- A function has order `n` if it vanishes on braids with more than `n` double points. -/
def FiniteType (f : List Crossing → Int) (n : Nat) : Prop :=
  ∀ w, n < doublePoints w → extendSingular f [] w = 0

/-- Extension of the writhe: with one double point the value is 2, with more it is 0. -/
theorem extend_writhe (w : List SingularCrossing) :
    (doublePoints w = 0 → ∃ c, ∀ u, extendSingular writhe u w = writhe u + c) ∧
      (doublePoints w = 1 → ∀ u, extendSingular writhe u w = 2) ∧
      (2 ≤ doublePoints w → ∀ u, extendSingular writhe u w = 0) := by
  induction w with
  | nil =>
      refine ⟨fun _ => ⟨0, fun u => (add_zero _).symm⟩, fun h => ?_, fun h => ?_⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
  | cons c w ih =>
      obtain ⟨i, s⟩ := c
      cases s with
      | some s =>
          have h : doublePoints ((i, some s) :: w) = doublePoints w := by simp [doublePoints]
          rw [h]
          refine ⟨fun h0 => ?_, fun h1 u => ih.2.1 h1 _, fun h2 u => ih.2.2 h2 _⟩
          obtain ⟨c, hc⟩ := ih.1 h0
          refine ⟨signValue s + c, fun u => ?_⟩
          show extendSingular writhe (u ++ [(i, s)]) w = _
          rw [hc, writhe_append]
          simp [writhe, add_assoc]
      | none =>
          have h : doublePoints ((i, none) :: w) = doublePoints w + 1 := by simp [doublePoints]
          rw [h]
          refine ⟨fun h0 => by omega, fun h1 u => ?_, fun h2 u => ?_⟩
          · obtain ⟨c, hc⟩ := ih.1 (by omega)
            show extendSingular writhe _ w - extendSingular writhe _ w = 2
            rw [hc, hc, writhe_append, writhe_append]
            simp [writhe, signValue]
          · show extendSingular writhe _ w - extendSingular writhe _ w = 0
            by_cases hw : doublePoints w = 1
            · rw [ih.2.1 hw, ih.2.1 hw, sub_self]
            · rw [ih.2.2 (by omega), ih.2.2 (by omega), sub_self]

/-- The writhe has order 1, and not order 0. -/
theorem writhe_finite_type : FiniteType writhe 1 ∧ ¬ FiniteType writhe 0 := by
  refine ⟨fun w h => (extend_writhe w).2.2 h [], fun h => ?_⟩
  exact absurd (h [(0, none)] (by decide)) (by decide)

end KnotInvariants
end Topology
end Path
end ComputationalPaths
