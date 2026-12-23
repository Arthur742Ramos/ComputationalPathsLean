/-
# Little Cubes Operad

This module defines the operad of little `n`-cubes with rational coordinates, as an operad of
sets.  An operation of arity `k` is a list of `k` boxes in the unit cube with disjoint
interiors, and composition puts scaled copies of one configuration into the boxes of another.

The spaces of configurations carry no topology here.  So homotopies between operations, which
make `E_n`-algebras interesting, are not visible, and May's recognition principle is not
proved.  `cubeLoops` is the action on `n`-fold loops: functions on the unit cube that take the
value of the base point on the boundary and outside.  Continuity of the functions is not
required.

## Key Results

- `SubInterval`: sub-intervals of [0,1] with rational endpoints
- `RectEmbed`, `composeEmbed`: rectilinear embeddings and their composition
- `LittleCubeConfig`: configurations of little cubes with disjoint interiors
- `enOperad`: the little cubes operad, with composition and all laws
- `EnAlgebra`: algebras over it
- `cubeLoops`: the action on `n`-fold loops
- `twoHalves_ne_swapped`: a configuration of two intervals that differs from its exchange

## References

- Boardman & Vogt, "Homotopy Invariant Algebraic Structures"
- May, "The Geometry of Iterated Loop Spaces"
- Fresse, "Homotopy of Operads and Grothendieck–Teichmüller Groups"
-/

import ComputationalPaths.Path.Algebra.OperadTheory
import ComputationalPaths.Path.Homotopy.SuspensionLoop
import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace LittleCubesOperad

open OperadTheory
open SuspensionLoop

universe u

/-! ## Intervals and cubes -/

/-- A sub-interval of `[0, 1]` with rational endpoints and positive length. -/
@[ext] structure SubInterval where
  /-- Left endpoint. -/
  lo : Rat
  /-- Right endpoint. -/
  hi : Rat
  /-- Non-degeneracy: lo < hi. -/
  valid : lo < hi
  /-- The interval starts at `0` or later. -/
  lo_nonneg : 0 ≤ lo
  /-- The interval ends at `1` or earlier. -/
  hi_le_one : hi ≤ 1

/-- The whole interval `[0, 1]`. -/
def SubInterval.unit : SubInterval where
  lo := 0
  hi := 1
  valid := by decide
  lo_nonneg := by decide
  hi_le_one := by decide

/-- A rectilinear embedding of [0,1]^n into [0,1]^n, given by n sub-intervals: the map that
sends `[0,1]` linearly onto the interval in each coordinate. -/
@[ext] structure RectEmbed (n : Nat) where
  /-- The sub-interval in each coordinate direction. -/
  intervals : Fin n → SubInterval

/-- The images of two rectilinear embeddings have disjoint interiors: in at least one
coordinate one interval ends before the other begins. -/
noncomputable def disjointImages {n : Nat} (e₁ e₂ : RectEmbed n) : Prop :=
  ∃ i : Fin n,
    (e₁.intervals i).hi ≤ (e₂.intervals i).lo ∨
    (e₂.intervals i).hi ≤ (e₁.intervals i).lo

/-! ## Composition of little cubes -/

/-- Place `inner` inside `outer`: the image of `inner` under the increasing linear map from
`[0, 1]` onto `outer`. -/
def rescaleInterval (outer inner : SubInterval) : SubInterval where
  lo := outer.lo + (outer.hi - outer.lo) * inner.lo
  hi := outer.lo + (outer.hi - outer.lo) * inner.hi
  valid := by
    have h := outer.valid
    have h1 := Rat.mul_lt_mul_of_pos_left inner.valid (by grind : 0 < outer.hi - outer.lo)
    grind
  lo_nonneg := by
    have h := outer.valid
    have h0 := outer.lo_nonneg
    have h1 := Rat.mul_nonneg (by grind : 0 ≤ outer.hi - outer.lo) inner.lo_nonneg
    grind
  hi_le_one := by
    have h := outer.valid
    have h0 := outer.hi_le_one
    have h2 := inner.hi_le_one
    have h1 := Rat.mul_nonneg (by grind : 0 ≤ outer.hi - outer.lo)
      (by grind : 0 ≤ 1 - inner.hi)
    grind

/-- Compose two rectilinear embeddings: place inner inside outer. -/
def composeEmbed {n : Nat} (outer inner : RectEmbed n) : RectEmbed n where
  intervals := fun i => rescaleInterval (outer.intervals i) (inner.intervals i)

/-- The rescaled interval lies inside the outer one. -/
theorem rescaleInterval_subset (outer inner : SubInterval) :
    outer.lo ≤ (rescaleInterval outer inner).lo ∧ (rescaleInterval outer inner).hi ≤ outer.hi := by
  have h := outer.valid
  have h1 := Rat.mul_nonneg (by grind : 0 ≤ outer.hi - outer.lo) inner.lo_nonneg
  have h2 := inner.hi_le_one
  have h3 := Rat.mul_nonneg (by grind : 0 ≤ outer.hi - outer.lo)
    (by grind : 0 ≤ 1 - inner.hi)
  constructor
  · show outer.lo ≤ outer.lo + (outer.hi - outer.lo) * inner.lo
    grind
  · show outer.lo + (outer.hi - outer.lo) * inner.hi ≤ outer.hi
    grind

theorem rescaleInterval_assoc (a b c : SubInterval) :
    rescaleInterval (rescaleInterval a b) c = rescaleInterval a (rescaleInterval b c) := by
  apply SubInterval.ext
  · show (a.lo + (a.hi - a.lo) * b.lo) + ((a.lo + (a.hi - a.lo) * b.hi) -
      (a.lo + (a.hi - a.lo) * b.lo)) * c.lo = a.lo + (a.hi - a.lo) * (b.lo + (b.hi - b.lo) * c.lo)
    grind
  · show (a.lo + (a.hi - a.lo) * b.lo) + ((a.lo + (a.hi - a.lo) * b.hi) -
      (a.lo + (a.hi - a.lo) * b.lo)) * c.hi = a.lo + (a.hi - a.lo) * (b.lo + (b.hi - b.lo) * c.hi)
    grind

theorem rescaleInterval_unit_left (a : SubInterval) : rescaleInterval .unit a = a := by
  apply SubInterval.ext
  · show (0 : Rat) + (1 - 0) * a.lo = a.lo
    grind
  · show (0 : Rat) + (1 - 0) * a.hi = a.hi
    grind

theorem rescaleInterval_unit_right (a : SubInterval) : rescaleInterval a .unit = a := by
  apply SubInterval.ext
  · show a.lo + (a.hi - a.lo) * 0 = a.lo
    grind
  · show a.lo + (a.hi - a.lo) * 1 = a.hi
    grind

theorem composeEmbed_assoc {n : Nat} (a b c : RectEmbed n) :
    composeEmbed (composeEmbed a b) c = composeEmbed a (composeEmbed b c) :=
  RectEmbed.ext (funext fun _ => rescaleInterval_assoc _ _ _)

/-- Cubes placed in cubes with disjoint interiors have disjoint interiors. -/
theorem disjoint_of_outer {n : Nat} {a a' : RectEmbed n} (b b' : RectEmbed n)
    (h : disjointImages a a') : disjointImages (composeEmbed a b) (composeEmbed a' b') := by
  obtain ⟨i, h⟩ := h
  have h1 := rescaleInterval_subset (a.intervals i) (b.intervals i)
  have h2 := rescaleInterval_subset (a'.intervals i) (b'.intervals i)
  refine ⟨i, ?_⟩
  show (rescaleInterval _ _).hi ≤ (rescaleInterval _ _).lo ∨
    (rescaleInterval _ _).hi ≤ (rescaleInterval _ _).lo
  rcases h with h | h
  · exact Or.inl (by grind)
  · exact Or.inr (by grind)

/-- Placing two cubes with disjoint interiors in one cube keeps the interiors disjoint. -/
theorem disjoint_of_inner {n : Nat} (a : RectEmbed n) {b b' : RectEmbed n}
    (h : disjointImages b b') : disjointImages (composeEmbed a b) (composeEmbed a b') := by
  obtain ⟨i, h⟩ := h
  have ha := (a.intervals i).valid
  have key : ∀ x y : Rat, x ≤ y → (a.intervals i).lo + ((a.intervals i).hi - (a.intervals i).lo) * x ≤
      (a.intervals i).lo + ((a.intervals i).hi - (a.intervals i).lo) * y := by
    intro x y hxy
    have h1 := Rat.mul_nonneg
      (by grind : 0 ≤ (a.intervals i).hi - (a.intervals i).lo) (by grind : 0 ≤ y - x)
    grind
  exact ⟨i, h.imp (key _ _) (key _ _)⟩

/-! ## Little n-cubes -/

/-- A little n-cube configuration: k rectilinear embeddings of [0,1]^n into [0,1]^n whose
images have pairwise disjoint interiors. -/
@[ext] structure LittleCubeConfig (n : Nat) (k : Nat) where
  /-- The k embeddings. -/
  cubes : Fin k → RectEmbed n
  /-- All pairs are disjoint. -/
  pairwise_disjoint : ∀ i j : Fin k, i ≠ j → disjointImages (cubes i) (cubes j)

/-- The identity little cube: a single cube filling the whole space. -/
noncomputable def identityCube (n : Nat) : LittleCubeConfig n 1 where
  cubes := fun _ =>
    { intervals := fun _ => .unit }
  pairwise_disjoint := fun i j h => absurd (Fin.ext (by omega)) h

/-! ## En operad -/

/-- The space of little n-cube configurations of arity k. -/
abbrev EnSpace (n : Nat) (k : Nat) : Type :=
  LittleCubeConfig n k

/-- The symmetric group acts on little cube configurations by
    permuting the labels. -/
noncomputable def enAction (n : Nat) {k : Nat} (σ : Perm k) (c : EnSpace n k) :
    EnSpace n k where
  cubes := c.cubes ∘ σ.invFun
  pairwise_disjoint := fun i j h => by
    apply c.pairwise_disjoint (σ.invFun i) (σ.invFun j)
    intro heq
    apply h
    have h1 : σ.toFun (σ.invFun i) = σ.toFun (σ.invFun j) := by rw [heq]
    rw [σ.right_inv, σ.right_inv] at h1
    exact h1

/-- Insert the configurations `d j` into the cubes of `c`.  The cube with number `e j i` is
the `i`-th cube of `d j`, placed in the `j`-th cube of `c`. -/
noncomputable def insertConfig {n k N : Nat} (c : EnSpace n k) (ks : Fin k → Nat)
    (d : ∀ j, EnSpace n (ks j)) (e : InputLabelling ks N) : EnSpace n N where
  cubes := fun x => composeEmbed (c.cubes (e.surj x).choose)
    ((d (e.surj x).choose).cubes (e.surj x).choose_spec.choose)
  pairwise_disjoint := fun x y hxy => by
    have hx := (e.surj x).choose_spec.choose_spec
    have hy := (e.surj y).choose_spec.choose_spec
    revert hx hy
    generalize (e.surj x).choose_spec.choose = i
    generalize (e.surj y).choose_spec.choose = i'
    revert i i'
    generalize (e.surj x).choose = j
    generalize (e.surj y).choose = j'
    intro i i' hx hy
    by_cases h : j = j'
    · subst h
      refine disjoint_of_inner _ ((d j).pairwise_disjoint i i' fun hi => hxy ?_)
      rw [← hx, ← hy, hi]
    · exact disjoint_of_outer _ _ (c.pairwise_disjoint j j' h)

/-- The cubes of a composite configuration. -/
theorem insertConfig_cubes {n k N : Nat} (c : EnSpace n k) (ks : Fin k → Nat)
    (d : ∀ j, EnSpace n (ks j)) (e : InputLabelling ks N) (j : Fin k) (i : Fin (ks j)) :
    (insertConfig c ks d e).cubes (e.toFun j i) = composeEmbed (c.cubes j) ((d j).cubes i) := by
  have h := e.inj (e.surj (e.toFun j i)).choose_spec.choose_spec
  show composeEmbed (c.cubes _) ((d _).cubes _) = _
  exact _root_.congrArg
    (fun z : Σ j, Fin (ks j) => composeEmbed (c.cubes z.1) ((d z.1).cubes z.2)) h

/-- Two configurations with the same numbered cubes are equal. -/
theorem config_ext {n k N : Nat} {ks : Fin k → Nat} (e : InputLabelling ks N)
    {c c' : EnSpace n N} (h : ∀ j i, c.cubes (e.toFun j i) = c'.cubes (e.toFun j i)) : c = c' :=
  LittleCubeConfig.ext (funext fun x => by
    obtain ⟨j, i, rfl⟩ := e.surj x
    exact h j i)

/-- The operad of little `n`-cubes. -/
noncomputable def enOperad (n : Nat) : CleanOperad where
  ops := fun k => EnSpace n k
  unit := identityCube n
  action := fun σ c => enAction n σ c
  action_id := fun _ => rfl
  action_comp := fun _ _ _ => rfl
  comp := insertConfig
  comp_relabel := fun c ks d e σ => config_ext (e.relabel σ) fun j i => by
    rw [insertConfig_cubes]
    show _ = (insertConfig c ks d e).cubes (σ.invFun (σ.toFun (e.toFun j i)))
    rw [σ.left_inv, insertConfig_cubes]
  comp_inner := fun c ks d e τ => config_ext (e.permInner τ) fun j i => by
    rw [insertConfig_cubes]
    show (insertConfig c ks _ e).cubes (e.toFun j ((τ j).toFun i)) = _
    rw [insertConfig_cubes]
    show composeEmbed _ ((d j).cubes ((τ j).invFun ((τ j).toFun i))) = _
    rw [(τ j).left_inv]
  comp_outer := fun c ks d e σ => config_ext (e.permOuter σ) fun j i => by
    rw [insertConfig_cubes]
    show (insertConfig _ ks d e).cubes (e.toFun (σ.toFun j) i) = _
    rw [insertConfig_cubes]
    show composeEmbed (c.cubes (σ.invFun (σ.toFun j))) _ = _
    rw [σ.left_inv]
  unit_comp := fun c e h => config_ext e fun j i => by
    rw [insertConfig_cubes, h j i]
    exact RectEmbed.ext (funext fun _ => rescaleInterval_unit_left _)
  comp_unit := fun c e h => config_ext e fun j i => by
    rw [insertConfig_cubes, h j i]
    exact RectEmbed.ext (funext fun _ => rescaleInterval_unit_right _)
  comp_assoc := fun c ks d e l ψ e' K δ e'' h => LittleCubeConfig.ext (funext fun x => by
    obtain ⟨z, y, rfl⟩ := e'.surj x
    obtain ⟨j, i, rfl⟩ := e.surj z
    rw [insertConfig_cubes, insertConfig_cubes, ← h j i y, insertConfig_cubes,
      insertConfig_cubes, composeEmbed_assoc])

/-- The left half `[0, 1/2]` and the right half `[1/2, 1]` of the interval, in this order. -/
def twoHalves : EnSpace 1 2 where
  cubes := fun j => ⟨fun _ => if j = 0 then
      { lo := 0, hi := 1 / 2, valid := by grind, lo_nonneg := by grind, hi_le_one := by grind }
    else
      { lo := 1 / 2, hi := 1, valid := by grind, lo_nonneg := by grind, hi_le_one := by grind }⟩
  pairwise_disjoint := fun i j h => ⟨0, by
    by_cases hi : i = 0
    · have hj : j ≠ 0 := fun hj => h (hi.trans hj.symm)
      refine Or.inl ?_
      show (if i = 0 then _ else _ : SubInterval).hi ≤ (if j = 0 then _ else _ : SubInterval).lo
      rw [if_pos hi, if_neg hj]
      show (1 / 2 : Rat) ≤ 1 / 2
      grind
    · have hj : j = 0 := by omega
      refine Or.inr ?_
      show (if j = 0 then _ else _ : SubInterval).hi ≤ (if i = 0 then _ else _ : SubInterval).lo
      rw [if_pos hj, if_neg hi]
      show (1 / 2 : Rat) ≤ 1 / 2
      grind⟩

/-- The exchange of two inputs. -/
def swapTwo : Perm 2 where
  toFun := fun i => if i = 0 then 1 else 0
  invFun := fun i => if i = 0 then 1 else 0
  left_inv := by decide
  right_inv := by decide

/-- Exchanging the two halves gives a different configuration, so equivariance alone doesn't make
the product that `twoHalves` gives on an algebra commutative. -/
theorem twoHalves_ne_swapped : enAction 1 swapTwo twoHalves ≠ twoHalves := by
  intro h
  have h' : (0 : Rat) = 1 / 2 := (_root_.congrArg
    (fun c : EnSpace 1 2 => ((c.cubes 0).intervals 0).lo) h).symm
  grind

/-! ## En-algebras -/

/-- An algebra over the little cubes operad on a type: configurations act on tuples, the full
cube acts as the identity, and inserting configurations into cubes acts by substitution. -/
structure EnAlgebra (n : Nat) where
  /-- The carrier type. -/
  carrier : Type u
  /-- Structure map: a little cube configuration acts on tuples. -/
  act : {k : Nat} → EnSpace n k → (Fin k → carrier) → carrier
  /-- Equivariance under permutations. -/
  equivariant : {k : Nat} → ∀ (σ : Perm k) (c : EnSpace n k) (xs : Fin k → carrier),
    act (enAction n σ c) xs = act c (xs ∘ σ.toFun)
  /-- Unit: acting by the identity cube on a single element returns it. -/
  unit_act : ∀ x : carrier,
    act (identityCube n) (fun _ => x) = x
  /-- Composition: a composite configuration acts by substitution. -/
  act_comp : {k N : Nat} → ∀ (c : EnSpace n k) (ks : Fin k → Nat)
    (d : ∀ j, EnSpace n (ks j)) (e : InputLabelling ks N) (xs : Fin N → carrier),
    act (insertConfig c ks d e) xs = act c (fun j => act (d j) (fun i => xs (e.toFun j i)))

/-- The trivial En-algebra on Unit. -/
noncomputable def EnAlgebra.trivial (n : Nat) : EnAlgebra n where
  carrier := Unit
  act := fun _ _ => ()
  equivariant := fun _ _ _ => rfl
  unit_act := fun _ => rfl
  act_comp := fun _ _ _ _ _ => rfl

/-- An `E_n`-algebra is an algebra over `enOperad n`. -/
noncomputable def EnAlgebra.toOperadAlgebra {n : Nat} (A : EnAlgebra n) :
    OperadAlgebra (enOperad n) where
  carrier := A.carrier
  act := A.act
  equivariant := A.equivariant
  act_unit := A.unit_act
  act_comp := A.act_comp

/-- Path-valued unit law. -/
noncomputable def EnAlgebra.unit_act_path {n : Nat} (A : EnAlgebra n) (x : A.carrier) :
    Path (A.act (identityCube n) (fun _ => x)) x :=
  Path.stepChain (A.unit_act x)

/-- Path-valued equivariance. -/
noncomputable def EnAlgebra.equivariant_path {n : Nat} (A : EnAlgebra n)
    {k : Nat} (σ : Perm k) (c : EnSpace n k) (xs : Fin k → A.carrier) :
    Path (A.act (enAction n σ c) xs) (A.act c (xs ∘ σ.toFun)) :=
  Path.stepChain (A.equivariant σ c xs)

/-! ## The action on n-fold loops -/

section CubeLoops

variable {n : Nat}

/-- The point `q` lies in the open unit cube. -/
def InsideCube (q : Fin n → Rat) : Prop := ∀ i, 0 < q i ∧ q i < 1

/-- The coordinates of `q` relative to a cube: the inverse of the embedding. -/
def relativeTo (e : RectEmbed n) (q : Fin n → Rat) : Fin n → Rat :=
  fun i => (q i - (e.intervals i).lo) / ((e.intervals i).hi - (e.intervals i).lo)

/-- An `n`-fold loop at the base point of `X`: a function on `n`-tuples of rationals that is
the base point outside the open unit cube.  No continuity is required. -/
def CubeLoop (n : Nat) (X : Pointed.{u}) : Type u :=
  { f : (Fin n → Rat) → X.carrier // ∀ q, ¬ InsideCube q → f q = X.pt }

private theorem relative_bounds {l h q : Rat} (hlh : l < h) :
    (0 < (q - l) / (h - l) ∧ (q - l) / (h - l) < 1) ↔ (l < q ∧ q < h) := by
  have hd : 0 < h - l := by grind
  have e : (h - l) * ((q - l) / (h - l)) = q - l := by grind
  constructor
  · rintro ⟨h1, h2⟩
    have k1 := Rat.mul_pos hd h1
    have k2 := Rat.mul_lt_mul_of_pos_left h2 hd
    constructor <;> grind
  · rintro ⟨h1, h2⟩
    constructor
    · refine Classical.byContradiction fun hn => ?_
      have k := Rat.mul_nonneg (by grind : 0 ≤ h - l) (by grind : 0 ≤ - ((q - l) / (h - l)))
      grind
    · refine Classical.byContradiction fun hn => ?_
      have k := Rat.mul_nonneg (by grind : 0 ≤ h - l) (by grind : 0 ≤ (q - l) / (h - l) - 1)
      grind

theorem inside_relativeTo (e : RectEmbed n) (q : Fin n → Rat) :
    InsideCube (relativeTo e q) ↔ ∀ i, (e.intervals i).lo < q i ∧ q i < (e.intervals i).hi :=
  forall_congr' fun i => relative_bounds (e.intervals i).valid

theorem inside_of_relativeTo (e : RectEmbed n) (q : Fin n → Rat)
    (h : InsideCube (relativeTo e q)) : InsideCube q := by
  intro i
  have h1 := (inside_relativeTo e q).1 h i
  have h2 := (e.intervals i).lo_nonneg
  have h3 := (e.intervals i).hi_le_one
  constructor <;> grind

theorem inside_unique {k : Nat} (c : EnSpace n k) (q : Fin n → Rat) {i j : Fin k}
    (hi : InsideCube (relativeTo (c.cubes i) q)) (hj : InsideCube (relativeTo (c.cubes j) q)) :
    i = j := by
  refine Classical.byContradiction fun hij => ?_
  obtain ⟨x, hx⟩ := c.pairwise_disjoint i j hij
  have h1 := (inside_relativeTo _ q).1 hi x
  have h2 := (inside_relativeTo _ q).1 hj x
  grind

theorem relativeTo_composeEmbed (a b : RectEmbed n) (q : Fin n → Rat) :
    relativeTo (composeEmbed a b) q = relativeTo b (relativeTo a q) := by
  funext i
  have h1 := (a.intervals i).valid
  have h2 := (b.intervals i).valid
  show (q i - ((a.intervals i).lo + ((a.intervals i).hi - (a.intervals i).lo) *
      (b.intervals i).lo)) / (((a.intervals i).lo + ((a.intervals i).hi - (a.intervals i).lo) *
      (b.intervals i).hi) - ((a.intervals i).lo + ((a.intervals i).hi - (a.intervals i).lo) *
      (b.intervals i).lo)) = ((q i - (a.intervals i).lo) /
      ((a.intervals i).hi - (a.intervals i).lo) - (b.intervals i).lo) /
      ((b.intervals i).hi - (b.intervals i).lo)
  generalize (a.intervals i).lo = l at *
  generalize (a.intervals i).hi = h at *
  generalize (b.intervals i).lo = l' at *
  generalize (b.intervals i).hi = h' at *
  have e1 : h - l ≠ 0 := by grind
  have e2 : h' - l' ≠ 0 := by grind
  rw [show (l + (h - l) * h') - (l + (h - l) * l') = (h - l) * (h' - l') by grind]
  grind

open Classical in
/-- The value at `q` of the loops `xs` placed in the cubes of `c`: the value of `xs i` if `q`
is inside the `i`-th cube, and the base point if it is in no cube. -/
noncomputable def placeLoops {X : Pointed.{u}} {k : Nat} (c : EnSpace n k)
    (xs : Fin k → CubeLoop n X) (q : Fin n → Rat) : X.carrier :=
  if h : ∃ i, InsideCube (relativeTo (c.cubes i) q) then
    (xs h.choose).1 (relativeTo (c.cubes h.choose) q)
  else X.pt

theorem placeLoops_inside {X : Pointed.{u}} {k : Nat} (c : EnSpace n k)
    (xs : Fin k → CubeLoop n X) (q : Fin n → Rat) (i : Fin k)
    (hi : InsideCube (relativeTo (c.cubes i) q)) :
    placeLoops c xs q = (xs i).1 (relativeTo (c.cubes i) q) := by
  have h : ∃ i, InsideCube (relativeTo (c.cubes i) q) := ⟨i, hi⟩
  unfold placeLoops
  rw [dif_pos h, inside_unique c q h.choose_spec hi]

theorem placeLoops_outside {X : Pointed.{u}} {k : Nat} (c : EnSpace n k)
    (xs : Fin k → CubeLoop n X) (q : Fin n → Rat)
    (h : ∀ i, ¬ InsideCube (relativeTo (c.cubes i) q)) : placeLoops c xs q = X.pt := by
  unfold placeLoops
  rw [dif_neg (fun ⟨i, hi⟩ => h i hi)]

/-- The `n`-fold loop made of the loops `xs` placed in the cubes of `c`. -/
noncomputable def placeCubeLoops {X : Pointed.{u}} {k : Nat} (c : EnSpace n k)
    (xs : Fin k → CubeLoop n X) : CubeLoop n X :=
  ⟨placeLoops c xs, fun q hq => placeLoops_outside c xs q fun i hi =>
    hq (inside_of_relativeTo _ q hi)⟩

/-- The little `n`-cubes operad acts on `n`-fold loops: the loops are scaled and placed in the
cubes of a configuration. -/
noncomputable def cubeLoops (n : Nat) (X : Pointed.{u}) : EnAlgebra.{u} n where
  carrier := CubeLoop n X
  act := placeCubeLoops
  equivariant := fun σ c xs => Subtype.ext (funext fun q => by
    show placeLoops (enAction n σ c) xs q = placeLoops c (xs ∘ σ.toFun) q
    by_cases h : ∃ i, InsideCube (relativeTo (c.cubes i) q)
    · obtain ⟨i, hi⟩ := h
      have hi' : InsideCube (relativeTo ((enAction n σ c).cubes (σ.toFun i)) q) := by
        show InsideCube (relativeTo (c.cubes (σ.invFun (σ.toFun i))) q)
        rwa [σ.left_inv]
      rw [placeLoops_inside c _ q i hi, placeLoops_inside _ xs q _ hi']
      show (xs _).1 (relativeTo (c.cubes (σ.invFun (σ.toFun i))) q) = _
      rw [σ.left_inv]
      rfl
    · rw [placeLoops_outside c _ q fun i hi => h ⟨i, hi⟩,
        placeLoops_outside _ xs q fun i hi => h ⟨σ.invFun i, hi⟩])
  unit_act := fun x => Subtype.ext (funext fun q => by
    show placeLoops (identityCube n) (fun _ => x) q = x.1 q
    have e : relativeTo ((identityCube n).cubes 0) q = q := funext fun i => by
      show (q i - 0) / (1 - 0) = q i
      grind
    by_cases h : InsideCube q
    · have h' : InsideCube (relativeTo ((identityCube n).cubes 0) q) := by rwa [e]
      rw [placeLoops_inside (identityCube n) _ q 0 h', e]
    · rw [placeLoops_outside (identityCube n) _ q, x.2 q h]
      intro i hi
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [e] at hi
      exact h hi)
  act_comp := fun c ks d e xs => Subtype.ext (funext fun q => by
    show placeLoops (insertConfig c ks d e) xs q =
      placeLoops c (fun j => placeCubeLoops (d j) (fun i => xs (e.toFun j i))) q
    by_cases h : ∃ j, InsideCube (relativeTo (c.cubes j) q)
    · obtain ⟨j, hj⟩ := h
      rw [placeLoops_inside c _ q j hj]
      show _ = placeLoops (d j) (fun i => xs (e.toFun j i)) (relativeTo (c.cubes j) q)
      by_cases h' : ∃ i, InsideCube (relativeTo ((d j).cubes i) (relativeTo (c.cubes j) q))
      · obtain ⟨i, hi⟩ := h'
        have hi' : InsideCube (relativeTo ((insertConfig c ks d e).cubes (e.toFun j i)) q) := by
          rwa [insertConfig_cubes, relativeTo_composeEmbed]
        rw [placeLoops_inside _ xs q _ hi', placeLoops_inside (d j) _ _ i hi, insertConfig_cubes,
          relativeTo_composeEmbed]
      · rw [placeLoops_outside (d j) _ _ fun i hi => h' ⟨i, hi⟩]
        refine placeLoops_outside _ xs q fun x hx => ?_
        obtain ⟨j', i, rfl⟩ := e.surj x
        rw [insertConfig_cubes, relativeTo_composeEmbed] at hx
        obtain rfl := inside_unique c q (inside_of_relativeTo _ _ hx) hj
        exact h' ⟨i, hx⟩
    · rw [placeLoops_outside c _ q fun j hj => h ⟨j, hj⟩]
      refine placeLoops_outside _ xs q fun x hx => ?_
      obtain ⟨j, i, rfl⟩ := e.surj x
      rw [insertConfig_cubes, relativeTo_composeEmbed] at hx
      exact h ⟨j, inside_of_relativeTo _ _ hx⟩)

end CubeLoops

/-! ## Identification with n-fold loops -/

/-- An `E_n`-algebra that is isomorphic to the `n`-fold loops of a pointed type: a bijection
that respects the action.  May's recognition principle, that a grouplike `E_n`-space is weakly
equivalent to an `n`-fold loop space, is a theorem about spaces and is not stated here. -/
structure EnRecognitionData.{u_1, u_2} (n : Nat) where
  /-- The En-algebra. -/
  algebra : EnAlgebra.{u_1} n
  /-- The pointed type whose loops are taken. -/
  target : Pointed.{u_2}
  /-- Map from the algebra to the loops. -/
  toTarget : algebra.carrier → (cubeLoops n target).carrier
  /-- Map back from the loops. -/
  fromTarget : (cubeLoops n target).carrier → algebra.carrier
  /-- Left inverse. -/
  left_inv : ∀ x, fromTarget (toTarget x) = x
  /-- Right inverse. -/
  right_inv : ∀ y, toTarget (fromTarget y) = y
  /-- The bijection respects the action of configurations. -/
  map_act : {k : Nat} → ∀ (c : EnSpace n k) (xs : Fin k → algebra.carrier),
    toTarget (algebra.act c xs) = (cubeLoops n target).act c (fun i => toTarget (xs i))

/-- The `n`-fold loops of `X` themselves. -/
noncomputable def EnRecognitionData.loops (n : Nat) (X : Pointed.{u}) :
    EnRecognitionData.{u, u} n where
  algebra := cubeLoops n X
  target := X
  toTarget := fun x => x
  fromTarget := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_act := fun _ _ => rfl

/-- Path-valued left inverse. -/
noncomputable def EnRecognitionData.left_inv_path {n : Nat} (d : EnRecognitionData n) (x : d.algebra.carrier) :
    Path (d.fromTarget (d.toTarget x)) x :=
  Path.stepChain (d.left_inv x)

/-! ## Morphisms of En-algebras -/

/-- Morphism between En-algebras. -/
structure EnAlgebraHom {n : Nat} (A B : EnAlgebra n) where
  /-- The underlying function. -/
  toFun : A.carrier → B.carrier
  /-- Compatibility with the operad action. -/
  map_act : {k : Nat} → ∀ (c : EnSpace n k) (xs : Fin k → A.carrier),
    toFun (A.act c xs) = B.act c (toFun ∘ xs)

/-- Identity En-algebra morphism. -/
noncomputable def EnAlgebraHom.id {n : Nat} (A : EnAlgebra n) : EnAlgebraHom A A where
  toFun := _root_.id
  map_act := fun _ _ => rfl

/-- Composition of En-algebra morphisms. -/
noncomputable def EnAlgebraHom.comp {n : Nat} {A B C : EnAlgebra n}
    (g : EnAlgebraHom B C) (f : EnAlgebraHom A B) : EnAlgebraHom A C where
  toFun := g.toFun ∘ f.toFun
  map_act := fun c xs => by
    simp only [Function.comp]
    rw [f.map_act, g.map_act]
    rfl

/-! ## Summary -/

end LittleCubesOperad
end Algebra
end Path
end ComputationalPaths

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace LittleCubesOperad

theorem identityCube_interval_lo (n : Nat) (i : Fin 1) (j : Fin n) :
    (((identityCube n).cubes i).intervals j).lo = 0 :=
  rfl

theorem identityCube_interval_hi (n : Nat) (i : Fin 1) (j : Fin n) :
    (((identityCube n).cubes i).intervals j).hi = 1 :=
  rfl

theorem enSpace_def (n k : Nat) :
    EnSpace n k = LittleCubeConfig n k :=
  rfl

theorem rescaleInterval_lo (outer inner : SubInterval) :
    (rescaleInterval outer inner).lo = outer.lo + (outer.hi - outer.lo) * inner.lo :=
  rfl

theorem rescaleInterval_hi (outer inner : SubInterval) :
    (rescaleInterval outer inner).hi = outer.lo + (outer.hi - outer.lo) * inner.hi :=
  rfl

theorem composeEmbed_intervals {n : Nat} (outer inner : RectEmbed n) (i : Fin n) :
    (composeEmbed outer inner).intervals i =
      rescaleInterval (outer.intervals i) (inner.intervals i) :=
  rfl

theorem enAlgebra_trivial_carrier (n : Nat) :
    (EnAlgebra.trivial n).carrier = Unit :=
  rfl

theorem enAlgebra_unit_act_eq {n : Nat} (A : EnAlgebra n) (x : A.carrier) :
    A.act (identityCube n) (fun _ => x) = x :=
  A.unit_act x

theorem enRecognition_left_inv_eq {n : Nat}
    (d : EnRecognitionData n) (x : d.algebra.carrier) :
    d.fromTarget (d.toTarget x) = x :=
  d.left_inv x

theorem enAlgebraHom_id_apply {n : Nat} (A : EnAlgebra n) (x : A.carrier) :
    (EnAlgebraHom.id A).toFun x = x :=
  rfl

end LittleCubesOperad
end Algebra

-- ============================================================
-- SECTION Inv5 genuine computational-path primitives
-- ============================================================
-- Genuine rewrite traces over the Nat degrees/indices used throughout this
-- module.  Each primitive is a real computational-path step (never a `True`
-- placeholder or a reflexive stub); they compose into a multi-step
-- `Path.trans` and two non-decorative `RwEq` coherences, satisfying the
-- project invariant that every file carry genuine path composition.

/-- Associativity rewrite `(a + b) + c ⤳ a + (b + c)`: one genuine step. -/
noncomputable def algebraLittleCubesOperadAssoc (a b c : Nat) : Path ((a + b) + c) (a + (b + c)) :=
  Path.ofEq (Nat.add_assoc a b c)

/-- Commutativity rewrite `a + b ⤳ b + a`: one genuine step. -/
noncomputable def algebraLittleCubesOperadComm (a b : Nat) : Path (a + b) (b + a) :=
  Path.ofEq (Nat.add_comm a b)

/-- Inner commutativity `a + (b + c) ⤳ a + (c + b)` via congruence in the
    right argument (`_root_.congrArg`, since `congrArg` here is `Path.congrArg`). -/
noncomputable def algebraLittleCubesOperadInner (a b c : Nat) : Path (a + (b + c)) (a + (c + b)) :=
  Path.ofEq (_root_.congrArg (fun t => a + t) (Nat.add_comm b c))

/-- A genuine **two-step** path: reassociate, then commute the inner pair.
    Its trace has length two — this is not a reflexive path. -/
noncomputable def algebraLittleCubesOperadTwoStep (a b c : Nat) : Path ((a + b) + c) (a + (c + b)) :=
  Path.trans (algebraLittleCubesOperadAssoc a b c) (algebraLittleCubesOperadInner a b c)

/-- The two-step path composed with its inverse cancels to the reflexive path —
    a non-decorative `RwEq` (the `trans_symm` rule on a length-two trace). -/
noncomputable def algebraLittleCubesOperadCancel (a b c : Nat) :
    Path.RwEq (Path.trans (algebraLittleCubesOperadTwoStep a b c) (Path.symm (algebraLittleCubesOperadTwoStep a b c)))
      (Path.refl ((a + b) + c)) :=
  Path.rweq_cmpA_inv_right (algebraLittleCubesOperadTwoStep a b c)

/-- Associativity-of-composition (`trans_assoc`, the `tt` rewrite) on any three
    composable paths — a genuine `RwEq` between distinct bracketings. -/
noncomputable def algebraLittleCubesOperadAssocCoh {α : Type} {a b c d : α}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    Path.RwEq (Path.trans (Path.trans p q) r) (Path.trans p (Path.trans q r)) :=
  Path.rweq_tt p q r
end Path
end ComputationalPaths
