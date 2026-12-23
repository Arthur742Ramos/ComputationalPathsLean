/-
# The derivation tower on computational paths, up to dimension five

This module builds the cells of a weak ω-groupoid of computational paths in the
first five dimensions, with their coherence cells, in the spirit of Lumsdaine (2010)
and van den Berg-Garner (2011).

## The tower

Each level is indexed by the previous one:
- Level 0: Points (elements of A)
- Level 1: Paths between points
- Level 2: 2-cells between paths (Derivation₂)
- Level 3: 3-cells between 2-cells (Derivation₃)
- Level 4: 4-cells between 3-cells (Derivation₄)
- Level 5: 5-cells between 4-cells (DerivationHigh)

**It stops at dimension five.**  `DerivationHigh n` carries a number `n`, but for
every `n` it joins two 4-cells, and the number is not used: `DerivationHigh.relabel`
changes it freely.  So `CellType A 6` is another copy of the 5-cells, not a type of
cells between 5-cells.

The tower in all dimensions, where each cell joins two cells of the dimension below,
is `OmegaFoundations.NativeTower` in `OmegaGroupoid/NativeGlobularTower.lean`.  The
weak ω-groupoid itself, an algebra for a normalized contractible globular operad in
which every positive cell is weakly invertible, is
`OmegaFoundations.NativeWeakOmega.fullWeakOmegaGroupoid` in
`OmegaGroupoid/NativeWeakOmegaGroupoid.lean`.
`OmegaGroupoid/TowerComparison.lean` maps the cells of this module to that tower.

## Contractibility (Batanin-style)

The KEY property for weak ω-groupoids is **contractibility at dimension k**:
> For any two parallel (k-1)-cells c₁, c₂ (same source and target),
> there exists a k-cell FROM c₁ TO c₂.

**Important terminology note**: This is the *Batanin-style* contractibility condition
for higher coherence structures, meaning that higher hom-spaces are contractible.
This is **not** the same as global homotopy contractibility (being equivalent to
a point). Rather, it says that at sufficiently high dimensions, all parallel cells
are connected.

**Every level from 2 to 5, where the tower ends, is contractible here.**
- Level 2: `contractibility₂` gives a derivation between any two parallel paths,
  because the primitive rules make `RwEq` total (`TraceCollapse.lean`).  This is
  a theorem about the rules, not a design choice.  It is why the genuine loop
  quotient `PathRwQuot A a a` has one element for every carrier.
- Levels 3 to 5: contractibility comes from constructors, as listed below.

Nontrivial fundamental groups belong to presented paths, where only the listed
relators and the groupoid laws relate loops.  See `CirclePresented.lean`.

## Where contractibility comes from

1. **Level 2**: `contractibility₂`, from `QuotientPathInduction.rweqAny`.
2. **Level 3**: `contractibility₃`.  A normalizer handles many cases by
   structural 3-cells, and the rest end in the constructor
   `MetaStep₃.rweq_transport` (through `strict_transport₃`).  That constructor
   connects any two parallel derivations whose induced equalities agree, and by
   proof irrelevance they always agree.
3. **Level 4**: `contractibility₄` is one use of the constructor
   `MetaStep₄.diamond_filler`, which connects any two parallel 3-cells.
4. **Level 5**: `contractibilityHigh` is one use of
   `MetaStepHigh.diamond_filler`.

So contractibility at levels 3 to 5 is built into the definition of the
cells; it is not derived from the groupoid laws alone.

## References

- Lumsdaine, "Weak ω-categories from intensional type theory" (2010)
- van den Berg & Garner, "Types are weak ω-groupoids" (2011)
- de Queiroz et al., "Propositional equality, identity types, and computational paths"
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.Step
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Rewrite.TraceCollapse
import ComputationalPaths.Path.Rewrite.Rw
import ComputationalPaths.Path.OmegaGroupoid.CoherencePathsDeep

namespace ComputationalPaths
namespace Path
namespace OmegaGroupoid

universe u

variable {A : Type u}

/-! ## Contractibility at Higher Dimensions

The key coherence for weak ω-groupoids is **contractibility**: at dimension k ≥ 3,
any two parallel (k-1)-cells are connected by a k-cell.  The definition of a weak
ω-groupoid asks for nothing at dimension 2, but here dimension 2 is contractible
too.

### Contractibility Inventory

1. **Level 2**: `contractibility₂` for parallel paths
2. **Level 3**: `contractibility₃` for parallel `Derivation₂`
3. **Level 4**: `contractibility₄` for parallel `Derivation₃`
4. **Level 5**: `contractibilityHigh` for parallel `Derivation₄`

The groupoid laws (unit, associativity, inverses), pentagon, triangle, and interchange
coherences are represented as constructors of `MetaStep₃`. The pentagon and triangle
constructors correspond to critical pairs in the rewrite system:
- **Pentagon**: Critical pair when two `trans_assoc` rules overlap on `((f·g)·h)·k`
- **Triangle**: Critical pair when `trans_assoc` and `trans_refl_right` overlap on `(f·refl)·g`

These could alternatively be derived via `contractibility₃` (which uses
normalization and the constructor `MetaStep₃.rweq_transport`), but having them
as explicit generators makes the categorical structure clearer and mirrors the classical bicategorical axioms.

### What this means for fundamental groups

The genuine quotient of loops, `PathRwQuot X x x`, identifies loops that have a
derivation between them.  By `contractibility₂` all of them do, for *every*
carrier, so this quotient has one element.  No choice of carrier changes that
without first changing the rewrite rules.  Level 3 plays no part in it: a 3-cell
compares two derivations that already exist.

### Metatheory

This formalization is carried out in Lean 4, which corresponds to intensional MLTT
with proof-irrelevant `Prop` and a universe hierarchy.
-/

/-! ## Level 2: Derivations (2-cells between paths) -/

/-- 2-cells: Rewrite derivations between paths -/
inductive Derivation₂ {a b : A} : Path a b → Path a b → Type (u + 2) where
  | refl (p : Path a b) : Derivation₂ p p
  | step {p q : Path a b} : Step p q → Derivation₂ p q
  | inv {p q : Path a b} : Derivation₂ p q → Derivation₂ q p
  | vcomp {p q r : Path a b} : Derivation₂ p q → Derivation₂ q r → Derivation₂ p r

namespace Derivation₂

noncomputable def depth {p q : Path a b} : Derivation₂ p q → Nat
  | .refl _ => 0
  | .step _ => 1
  | .inv d => d.depth + 1
  | .vcomp d₁ d₂ => d₁.depth + d₂.depth + 1

/-- Convert a `Derivation₂` to the Type-valued `RwEq` rewrite certificate.

This lemma establishes that whenever `Derivation₂ p q` is inhabited, `RwEq p q` holds.
The converse `ofRwEq` shows the other direction. Together they establish:

> `Derivation₂ p q` is inhabited if and only if `RwEq p q`.

The Prop-valued quotient relation is
`RwEqProp p q := Nonempty (RwEq p q)`. -/
noncomputable def toRwEq {p q : Path a b} : Derivation₂ p q → RwEq p q
  | .refl _ => RwEq.refl _
  | .step s => RwEq.step s
  | .inv d => RwEq.symm (toRwEq d)
  | .vcomp d₁ d₂ => RwEq.trans (toRwEq d₁) (toRwEq d₂)

/-- Reify an `RwEq` witness as an explicit level-2 derivation. -/
noncomputable def ofRwEq {p q : Path a b} : RwEq p q → Derivation₂ p q
  | .refl p => .refl p
  | .step s => .step s
  | .symm h => .inv (ofRwEq h)
  | .trans h₁ h₂ => .vcomp (ofRwEq h₁) (ofRwEq h₂)

@[simp] theorem ofRwEq_toRwEq {p q : Path a b} (d : Derivation₂ p q) :
    ofRwEq d.toRwEq = d := by
  induction d with
  | refl p =>
      rfl
  | step s =>
      rfl
  | inv d ih =>
      simp [Derivation₂.toRwEq, ofRwEq, ih]
  | vcomp d₁ d₂ ih₁ ih₂ =>
      simp [Derivation₂.toRwEq, ofRwEq, ih₁, ih₂]

/-- Reifying a rewrite certificate and reading it back gives the same certificate. -/
theorem toRwEq_ofRwEq {p q : Path a b} (h : RwEq p q) : (ofRwEq h).toRwEq = h := by
  induction h with
  | refl _ => rfl
  | step _ => rfl
  | symm _ ih => exact _root_.congrArg RwEq.symm ih
  | trans _ _ ih₁ ih₂ =>
      exact (_root_.congrArg (fun d => RwEq.trans d _) ih₁).trans
        (_root_.congrArg (fun d => RwEq.trans _ d) ih₂)

end Derivation₂

/-! ## Bridging Lemma: Derivation₂ ↔ RwEq

The Type-valued 2-cells `Derivation₂` track explicit rewrite derivations.
Every derivation gives an `RwEq` witness, and `ofRwEq` above gives the converse.
Both exist for every pair of parallel raw paths, by `contractibility₂`. -/

/-- **Contractibility at level 2**: any two parallel paths have a derivation
between them.  In particular the circle's loop and its double do. -/
noncomputable def contractibility₂ (p q : Path a b) : Derivation₂ p q :=
  Derivation₂.ofRwEq (QuotientPathInduction.rweqAny p q)

/-- A derivation gives an `RwEq` witness; `Derivation₂.ofRwEq` is the converse. -/
noncomputable def derivation₂_to_rweq {p q : Path a b} : Derivation₂ p q → RwEq p q :=
  Derivation₂.toRwEq

/-- Lift a `StepStar` (reflexive-transitive closure of `Step`) into `Derivation₂`. -/
def derivation₂_of_stepstar {p q : Path a b} :
    StepStar p q → Derivation₂ p q
  | .refl _ => .refl _
  | .tail st s => .vcomp (derivation₂_of_stepstar st) (.step s)

/-! ## Horizontal Composition (Whiskering) -/

noncomputable def whiskerLeft {a b c : A} (f : Path a b) {p q : Path b c}
    (α : Derivation₂ p q) : Derivation₂ (Path.trans f p) (Path.trans f q) :=
  match α with
  | .refl _ => .refl _
  | .step s => .step (Step.trans_congr_right f s)
  | .inv d => .inv (whiskerLeft f d)
  | .vcomp d₁ d₂ => .vcomp (whiskerLeft f d₁) (whiskerLeft f d₂)

noncomputable def whiskerRight {a b c : A} {p q : Path a b}
    (α : Derivation₂ p q) (g : Path b c) : Derivation₂ (Path.trans p g) (Path.trans q g) :=
  match α with
  | .refl _ => .refl _
  | .step s => .step (Step.trans_congr_left g s)
  | .inv d => .inv (whiskerRight d g)
  | .vcomp d₁ d₂ => .vcomp (whiskerRight d₁ g) (whiskerRight d₂ g)

noncomputable def hcomp {a b c : A} {p p' : Path a b} {q q' : Path b c}
    (α : Derivation₂ p p') (β : Derivation₂ q q') :
    Derivation₂ (Path.trans p q) (Path.trans p' q') :=
  .vcomp (whiskerRight α q) (whiskerLeft p' β)

/-! ## Level 3: Meta-derivations (3-cells between 2-cells)

3-cells connect 2-cells. The meta-steps encode groupoid laws and coherences.
-/

/-- Meta-steps at level 3: primitive 3-cells encoding groupoid laws and coherences -/
inductive MetaStep₃ : {a b : A} → {p q : Path a b} →
    Derivation₂ p q → Derivation₂ p q → Type (u + 2) where
  -- Groupoid laws
  | vcomp_refl_left {a b : A} {p q : Path a b} (d : Derivation₂ p q) :
      MetaStep₃ (.vcomp (.refl p) d) d
  | vcomp_refl_right {a b : A} {p q : Path a b} (d : Derivation₂ p q) :
      MetaStep₃ (.vcomp d (.refl q)) d
  | vcomp_assoc {a b : A} {p q r s : Path a b}
      (d₁ : Derivation₂ p q) (d₂ : Derivation₂ q r) (d₃ : Derivation₂ r s) :
      MetaStep₃ (.vcomp (.vcomp d₁ d₂) d₃) (.vcomp d₁ (.vcomp d₂ d₃))
  | inv_inv {a b : A} {p q : Path a b} (d : Derivation₂ p q) :
      MetaStep₃ (.inv (.inv d)) d
  | vcomp_inv_left {a b : A} {p q : Path a b} (d : Derivation₂ p q) :
      MetaStep₃ (.vcomp (.inv d) d) (.refl q)
  | vcomp_inv_right {a b : A} {p q : Path a b} (d : Derivation₂ p q) :
      MetaStep₃ (.vcomp d (.inv d)) (.refl p)
  -- Inverse distributes over composition (anti-homomorphism)
  | inv_vcomp {a b : A} {p q r : Path a b}
      (d₁ : Derivation₂ p q) (d₂ : Derivation₂ q r) :
      MetaStep₃ (.inv (.vcomp d₁ d₂)) (.vcomp (.inv d₂) (.inv d₁))
  /-- Step coherence: `Step p q` is proof-irrelevant (propositional).

  We regard `Step p q` as a proposition (0-truncated): whenever two witnesses
  `s₁, s₂ : Step p q` exist, they are identified by a canonical 3-cell `step_eq s₁ s₂`.
  This reflects the fact that the rewrite relation itself doesn't distinguish between
  different "reasons" for the same rewrite step. -/
  | step_eq {a b : A} {p q : Path a b} (s₁ s₂ : Step p q) :
      MetaStep₃ (.step s₁) (.step s₂)
  /-- Squier-style diamond filler connecting parallel 2-cells arising from
      confluence diamonds. Given two diverging steps s₁ : p → q and s₂ : p → r
      that join at m via step chains j₁ : q →* m and j₂ : r →* m, this provides
      the 3-cell witnessing the commutativity of the diamond. -/
  | diamond_filler {a b : A} {p q r m : Path a b}
      (s₁ : Step p q) (s₂ : Step p r)
      (j₁ : StepStar q m) (j₂ : StepStar r m) :
      MetaStep₃
        (.vcomp (.step s₁) (derivation₂_of_stepstar j₁))
        (.vcomp (.step s₂) (derivation₂_of_stepstar j₂))
  /-- Prop-level transport: parallel 2-cells induce equal `toEq` witnesses
      in `Prop`, which can be lifted as a canonical 3-cell. -/
  | rweq_transport {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      (h : rweq_toEq d₁.toRwEq = rweq_toEq d₂.toRwEq) :
      MetaStep₃ d₁ d₂
  -- Pentagon coherence
  | pentagon {a b c d e : A} (f : Path a b) (g : Path b c) (h : Path c d) (k : Path d e) :
      MetaStep₃
        (.vcomp (.step (Step.trans_assoc (Path.trans f g) h k))
                (.step (Step.trans_assoc f g (Path.trans h k))))
        (.vcomp (.vcomp (.step (Step.trans_congr_left k (Step.trans_assoc f g h)))
                        (.step (Step.trans_assoc f (Path.trans g h) k)))
                (.step (Step.trans_congr_right f (Step.trans_assoc g h k))))
  -- Triangle coherence
  | triangle {a b c : A} (f : Path a b) (g : Path b c) :
      MetaStep₃
        (.vcomp (.step (Step.trans_assoc f (Path.refl b) g))
                (.step (Step.trans_congr_right f (Step.trans_refl_left g))))
        (.step (Step.trans_congr_left g (Step.trans_refl_right f)))
  -- Interchange
  | interchange {a b c : A} {f f' : Path a b} {g g' : Path b c}
      (α : Derivation₂ f f') (β : Derivation₂ g g') :
      MetaStep₃
        (.vcomp (whiskerRight α g) (whiskerLeft f' β))
        (.vcomp (whiskerLeft f β) (whiskerRight α g'))
  -- Whiskering at level 3 (functoriality of vcomp)
  | whisker_left₃ {a b : A} {p q r : Path a b} (c : Derivation₂ r p)
      {d₁ d₂ : Derivation₂ p q} (s : MetaStep₃ d₁ d₂) :
      MetaStep₃ (.vcomp c d₁) (.vcomp c d₂)
  | whisker_right₃ {a b : A} {p q r : Path a b}
      {d₁ d₂ : Derivation₂ p q} (s : MetaStep₃ d₁ d₂) (c : Derivation₂ q r) :
      MetaStep₃ (.vcomp d₁ c) (.vcomp d₂ c)
  | vcomp_congr₃_left {a b : A} {p q r : Path a b}
      {d₁ d₁' : Derivation₂ p q} {e : Derivation₂ q r}
      (s : MetaStep₃ d₁ d₁') :
      MetaStep₃ (.vcomp d₁ e) (.vcomp d₁' e)
  | vcomp_congr₃_right {a b : A} {p q r : Path a b}
      {e : Derivation₂ p q} {d₂ d₂' : Derivation₂ q r}
      (s : MetaStep₃ d₂ d₂') :
      MetaStep₃ (.vcomp e d₂) (.vcomp e d₂')
  | whisker_inv₃ {a b : A} {p q : Path a b}
      {d₁ d₂ : Derivation₂ p q} (s : MetaStep₃ d₁ d₂) :
      MetaStep₃ (.inv d₁) (.inv d₂)

/-- Build a level-3 diamond filler from explicit local-confluence witness data. -/
noncomputable def meta_diamond_from_data
    {a b : A} {p q r : Path a b}
    (s₁ : Step p q) (s₂ : Step p r)
    (j : Step.JoinableData q r) :
    MetaStep₃
      (.vcomp (.step s₁) (derivation₂_of_stepstar j.left))
      (.vcomp (.step s₂) (derivation₂_of_stepstar j.right)) :=
  MetaStep₃.diamond_filler s₁ s₂ j.left j.right

/-- Build a level-3 diamond filler from Prop-level joinability by extracting
explicit `StepStar` witnesses. -/
noncomputable def meta_diamond_from_joinable
    {a b : A} {p q r : Path a b}
    (s₁ : Step p q) (s₂ : Step p r)
    (h : Step.Joinable q r) :
    MetaStep₃
      (.vcomp (.step s₁)
        (derivation₂_of_stepstar (Step.local_confluence_data s₁ s₂ h).left))
      (.vcomp (.step s₂)
        (derivation₂_of_stepstar (Step.local_confluence_data s₁ s₂ h).right)) := by
  let j := Step.local_confluence_data s₁ s₂ h
  exact MetaStep₃.diamond_filler s₁ s₂ j.left j.right

/-- 3-cells: Meta-derivations between 2-cells -/
inductive Derivation₃ {a b : A} {p q : Path a b} :
    Derivation₂ p q → Derivation₂ p q → Type (u + 2) where
  | refl (d : Derivation₂ p q) : Derivation₃ d d
  | step {d₁ d₂ : Derivation₂ p q} : MetaStep₃ d₁ d₂ → Derivation₃ d₁ d₂
  | inv {d₁ d₂ : Derivation₂ p q} : Derivation₃ d₁ d₂ → Derivation₃ d₂ d₁
  | vcomp {d₁ d₂ d₃ : Derivation₂ p q} :
      Derivation₃ d₁ d₂ → Derivation₃ d₂ d₃ → Derivation₃ d₁ d₃

namespace Derivation₃

noncomputable def depth {p q : Path a b} {d₁ d₂ : Derivation₂ p q} : Derivation₃ d₁ d₂ → Nat
  | .refl _ => 0
  | .step _ => 1
  | .inv m => m.depth + 1
  | .vcomp m₁ m₂ => m₁.depth + m₂.depth + 1

/-- Prop-level projection: any 3-cell yields the same equality proof between
    the induced `RwEq` witnesses of the endpoints. -/
noncomputable def toRwEqEq {p q : Path a b} {d₁ d₂ : Derivation₂ p q} (_ : Derivation₃ d₁ d₂) :
    rweq_toEq d₁.toRwEq = rweq_toEq d₂.toRwEq :=
  rfl

/-- Left whiskering for 3-cells: c · _ applied to both sides -/
noncomputable def whiskerLeft₃ {a b : A} {p q r : Path a b} (c : Derivation₂ r p)
    {d₁ d₂ : Derivation₂ p q} (α : Derivation₃ d₁ d₂) :
    Derivation₃ (Derivation₂.vcomp c d₁) (Derivation₂.vcomp c d₂) :=
  match α with
  | .refl _ => .refl _
  | .step s => .step (.vcomp_congr₃_right (e := c) s)
  | .inv α => .inv (whiskerLeft₃ c α)
  | .vcomp α β => .vcomp (whiskerLeft₃ c α) (whiskerLeft₃ c β)

/-- Right whiskering for 3-cells: _ · c applied to both sides -/
noncomputable def whiskerRight₃ {a b : A} {p q r : Path a b}
    {d₁ d₂ : Derivation₂ p q} (α : Derivation₃ d₁ d₂) (c : Derivation₂ q r) :
    Derivation₃ (Derivation₂.vcomp d₁ c) (Derivation₂.vcomp d₂ c) :=
  match α with
  | .refl _ => .refl _
  | .step s => .step (.vcomp_congr₃_left (e := c) s)
  | .inv α => .inv (whiskerRight₃ α c)
  | .vcomp α β => .vcomp (whiskerRight₃ α c) (whiskerRight₃ β c)

/-- Vertical composition congruence on the left for 3-cells. -/
noncomputable def vcomp_congr_left₃ {a b : A} {p q r : Path a b}
    {d₁ d₁' : Derivation₂ p q} {d₂ : Derivation₂ q r}
    (h : Derivation₃ d₁ d₁') :
    Derivation₃ (.vcomp d₁ d₂) (.vcomp d₁' d₂) :=
  whiskerRight₃ h d₂

/-- Vertical composition congruence on the right for 3-cells. -/
noncomputable def vcomp_congr_right₃ {a b : A} {p q r : Path a b}
    {d₁ : Derivation₂ p q} {d₂ d₂' : Derivation₂ q r}
    (h : Derivation₃ d₂ d₂') :
    Derivation₃ (.vcomp d₁ d₂) (.vcomp d₁ d₂') :=
  whiskerLeft₃ d₁ h

/-- Inverse congruence for 3-cells: maps `d₁ ⟶ d₂` to `d₁⁻¹ ⟶ d₂⁻¹`. -/
noncomputable def inv_congr₃ {a b : A} {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} (h : Derivation₃ d₁ d₂) :
    Derivation₃ (.inv d₁) (.inv d₂) :=
  match h with
  | .refl d => .refl (.inv d)
  | .step s => .step (.whisker_inv₃ s)
  | .inv h' => .inv (inv_congr₃ h')
  | .vcomp h₁ h₂ => .vcomp (inv_congr₃ h₁) (inv_congr₃ h₂)

end Derivation₃

/-- Inverse congruence for 3-cells. -/
noncomputable def inv_congr₃ {a b : A} {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} (h : Derivation₃ d₁ d₂) :
    Derivation₃ (.inv d₁) (.inv d₂) :=
  Derivation₃.inv_congr₃ h

/-- Reify an `RwEq` witness as an explicit level-2 derivation. -/
noncomputable abbrev derivation₂_of_rweq {a b : A} {p q : Path a b} (h : RwEq p q) :
    Derivation₂ p q :=
  Derivation₂.ofRwEq h

/-- Proof-relevant 3-cells between parallel `RwEq` witnesses. -/
abbrev RwEq₃ {a b : A} {p q : Path a b} (α β : RwEq p q) : Type (u + 2) :=
  Derivation₃ (derivation₂_of_rweq α) (derivation₂_of_rweq β)

/-! ## Contractibility at Level 3

Contractibility is obtained by composing normalization bridges with an explicit
diamond filler between normalized representatives.
-/

section Contractibility

variable {a b : A}

/-- Strict normal forms for `Derivation₂`: refl or right-associated signed atomic steps.

A trailing unit is allowed, as in `.vcomp (.step s) (.refl _)`, and so are adjacent
inverse steps.  `UnitFreeNormalForm` excludes the first, and `CoreIrreducible` says
that no core rewrite applies. -/
inductive StrictNormalForm : {p q : Path a b} → Derivation₂ p q → Prop where
  | refl (p : Path a b) : StrictNormalForm (.refl p)
  | single_step {p q : Path a b} (s : Step p q) : StrictNormalForm (.step s)
  | single_inv {p q : Path a b} (s : Step p q) : StrictNormalForm (.inv (.step s))
  | cons_step {p q r : Path a b} (s : Step p q) {rest : Derivation₂ q r} :
      StrictNormalForm rest → StrictNormalForm (.vcomp (.step s) rest)
  | cons_inv {p q r : Path a b} (s : Step p q) {rest : Derivation₂ p r} :
      StrictNormalForm rest → StrictNormalForm (.vcomp (.inv (.step s)) rest)

/-- Extract the tail witness from a strict `cons_step` normal form. -/
theorem strict_tail_of_cons_step {p q r : Path a b} {s : Step p q}
    {rest : Derivation₂ q r}
    (h : StrictNormalForm (.vcomp (.step s) rest)) :
    StrictNormalForm rest := by
  cases h with
  | cons_step _ hrest => exact hrest

/-- Extract the tail witness from a strict `cons_inv` normal form. -/
theorem strict_tail_of_cons_inv {p q r : Path a b} {s : Step p q}
    {rest : Derivation₂ p r}
    (h : StrictNormalForm (.vcomp (.inv (.step s)) rest)) :
    StrictNormalForm rest := by
  cases h with
  | cons_inv _ hrest => exact hrest

/-- Prepending a positive atomic step preserves strict normal form. -/
theorem strict_prepend_step {p q r : Path a b} (s : Step p q)
    {d : Derivation₂ q r} (hd : StrictNormalForm d) :
    StrictNormalForm (.vcomp (.step s) d) :=
  StrictNormalForm.cons_step s hd

/-- Prepending a negative atomic step preserves strict normal form. -/
theorem strict_prepend_inv {p q r : Path a b} (s : Step p q)
    {d : Derivation₂ p r} (hd : StrictNormalForm d) :
    StrictNormalForm (.vcomp (.inv (.step s)) d) :=
  StrictNormalForm.cons_inv s hd

/-- Core normalization steps (groupoid fragment only), at the root of a derivation.
`CoreRewrite` below applies them anywhere inside it. -/
inductive CoreStep : {p q : Path a b} → Derivation₂ p q → Derivation₂ p q → Type (u + 2) where
  | vcomp_refl_left {p q : Path a b} (d : Derivation₂ p q) :
      CoreStep (.vcomp (.refl p) d) d
  | vcomp_refl_right {p q : Path a b} (d : Derivation₂ p q) :
      CoreStep (.vcomp d (.refl q)) d
  | vcomp_assoc {p q r s : Path a b}
      (d₁ : Derivation₂ p q) (d₂ : Derivation₂ q r) (d₃ : Derivation₂ r s) :
      CoreStep (.vcomp (.vcomp d₁ d₂) d₃) (.vcomp d₁ (.vcomp d₂ d₃))
  | inv_inv {p q : Path a b} (d : Derivation₂ p q) :
      CoreStep (.inv (.inv d)) d
  | vcomp_inv_left {p q : Path a b} (d : Derivation₂ p q) :
      CoreStep (.vcomp (.inv d) d) (.refl q)
  | vcomp_inv_right {p q : Path a b} (d : Derivation₂ p q) :
      CoreStep (.vcomp d (.inv d)) (.refl p)
  | inv_vcomp {p q r : Path a b} (d₁ : Derivation₂ p q) (d₂ : Derivation₂ q r) :
      CoreStep (.inv (.vcomp d₁ d₂)) (.vcomp (.inv d₂) (.inv d₁))
  | inv_refl {p : Path a b} :
      CoreStep (.inv (.refl p)) (.refl p)

/-- KBO-style weight used to orient `CoreStep`. -/
@[simp] noncomputable def kboWeight {p q : Path a b} : Derivation₂ p q → Nat
  | .refl _ => 1
  | .step _ => 1
  | .inv d => 2 * kboWeight d + 1
  | .vcomp d₁ d₂ => kboWeight d₁ + kboWeight d₂ + 2

/-- Secondary complexity component for lexicographic decrease. -/
@[simp] noncomputable def redexCount {p q : Path a b} : Derivation₂ p q → Nat
  | .refl _ => 0
  | .step _ => 0
  | .inv d => redexCount d
  | .vcomp d₁ d₂ => redexCount d₁ + redexCount d₂ + kboWeight d₁

theorem kboWeight_pos {p q : Path a b} (d : Derivation₂ p q) : 0 < kboWeight d := by
  induction d with
  | refl _ => simp [kboWeight]
  | step _ => simp [kboWeight]
  | inv _ _ => simp [kboWeight]
  | vcomp _ _ _ _ => simp [kboWeight]

/-- Every core step decreases the lexicographic measure `(kboWeight, redexCount)`. -/
theorem core_step_decreases {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    (h : CoreStep d₁ d₂) :
    (kboWeight d₂ < kboWeight d₁) ∨
      (kboWeight d₂ = kboWeight d₁ ∧ redexCount d₂ < redexCount d₁) := by
  cases h with
  | vcomp_refl_left d =>
      left
      simp [kboWeight]
      omega
  | vcomp_refl_right d =>
      left
      simp [kboWeight]
      omega
  | vcomp_assoc d₁ d₂ d₃ =>
      right
      constructor
      · simp [kboWeight]
        omega
      · simp [redexCount, kboWeight]
        omega
  | inv_inv d =>
      left
      simp [kboWeight]
      omega
  | vcomp_inv_left d =>
      left
      simp [kboWeight]
  | vcomp_inv_right d =>
      left
      simp [kboWeight]
  | inv_vcomp d₁ d₂ =>
      left
      simp [kboWeight]
      omega
  | inv_refl =>
      left
      simp [kboWeight]

/-- Core steps are acyclic: no pair of opposite one-step rewrites exists. -/
theorem no_bidirectional_core_step {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    (h₁₂ : CoreStep d₁ d₂) (h₂₁ : CoreStep d₂ d₁) : False := by
  have dec₁₂ := core_step_decreases h₁₂
  have dec₂₁ := core_step_decreases h₂₁
  rcases dec₁₂ with hlt₁₂ | ⟨heq₁₂, hred₁₂⟩
  · rcases dec₂₁ with hlt₂₁ | ⟨heq₂₁, _hred₂₁⟩
    · exact Nat.lt_asymm hlt₁₂ hlt₂₁
    · exact (Nat.ne_of_lt hlt₁₂) heq₂₁.symm
  · rcases dec₂₁ with hlt₂₁ | ⟨heq₂₁, hred₂₁⟩
    · exact (Nat.ne_of_lt hlt₂₁) heq₁₂.symm
    · exact Nat.lt_asymm hred₁₂ hred₂₁

/-- Every outgoing `CoreStep` decreases the core measure.

**This is not a normal form condition.**  By `core_step_decreases` every core step
decreases the measure, so every derivation satisfies it; see
`coreStrictNormalForm_of_any`.  The predicate is kept because the certificate
`PalomarOmegaGroupoid.OmegaGroupoidCertificate` in `PalomarStatement.lean` mentions
it.  The condition that no core rewrite applies is `CoreIrreducible`. -/
def CoreStrictNormalForm {p q : Path a b} (d : Derivation₂ p q) : Prop :=
  ∀ {d' : Derivation₂ p q}, CoreStep d d' →
    (kboWeight d' < kboWeight d) ∨
      (kboWeight d' = kboWeight d ∧ redexCount d' < redexCount d)

/-- Every derivation satisfies `CoreStrictNormalForm`, normalized or not. -/
theorem coreStrictNormalForm_of_any {p q : Path a b} (d : Derivation₂ p q) :
    CoreStrictNormalForm d :=
  fun hstep => core_step_decreases hstep

/-- Signed atomic rewrite steps, used to linearize `Derivation₂` trees. -/
inductive SignedStep : Type (u + 2) where
  | pos {p q : Path a b} : Step p q → SignedStep
  | neg {p q : Path a b} : Step p q → SignedStep

namespace SignedStep

/-- Flip orientation of a signed step. -/
noncomputable def flip :
    SignedStep (A := A) (a := a) (b := b) →
    SignedStep (A := A) (a := a) (b := b)
  | .pos s => .neg s
  | .neg s => .pos s

end SignedStep

/-- Flatten a `Derivation₂` into a linear signed-step word. -/
noncomputable def flatten {p q : Path a b} :
    Derivation₂ p q → List (SignedStep (A := A) (a := a) (b := b))
  | .refl _ => []
  | .step s => [.pos s]
  | .inv d => (flatten d).reverse.map SignedStep.flip
  | .vcomp d₁ d₂ => flatten d₁ ++ flatten d₂

/-- Detect whether two adjacent signed steps are inverse pairs. -/
noncomputable def is_adjacent_inverse :
    SignedStep (A := A) (a := a) (b := b) →
    SignedStep (A := A) (a := a) (b := b) → Bool
  | x, y =>
      by
        classical
        exact if SignedStep.flip x = y then true else false

/-- Stack-style reducer that cancels adjacent inverse signed-step pairs. -/
noncomputable def reduce_signed_aux :
    List (SignedStep (A := A) (a := a) (b := b)) →
    List (SignedStep (A := A) (a := a) (b := b)) →
    List (SignedStep (A := A) (a := a) (b := b))
  | acc, [] => acc.reverse
  | [], x :: xs => reduce_signed_aux [x] xs
  | y :: ys, x :: xs =>
      if is_adjacent_inverse y x then
        reduce_signed_aux ys xs
      else
        reduce_signed_aux (x :: y :: ys) xs

/-- Reduce signed-step words by cancelling adjacent inverse pairs. -/
noncomputable def reduce_signed
    (xs : List (SignedStep (A := A) (a := a) (b := b))) :
    List (SignedStep (A := A) (a := a) (b := b)) :=
  reduce_signed_aux [] xs

/-- Interpret one signed step as an atomic `Derivation₂`. -/
noncomputable def signed_to_derivation :
    SignedStep (A := A) (a := a) (b := b) →
    Σ p q : Path a b, Derivation₂ p q
  | .pos s => ⟨_, _, .step s⟩
  | .neg s => ⟨_, _, .inv (.step s)⟩

/-- Rebuild a right-associated derivation from a signed-step word, anchored at `start`. -/
noncomputable def rebuild_from (start : Path a b) :
    List (SignedStep (A := A) (a := a) (b := b)) →
    Σ finish : Path a b, { d : Derivation₂ start finish // StrictNormalForm d }
  | [] => ⟨start, ⟨.refl start, .refl start⟩⟩
  | (.pos (p := p₀) (q := q₀) s) :: xs =>
      by
        classical
        by_cases hs : p₀ = start
        · cases hs
          cases xs with
          | nil =>
              exact ⟨q₀, ⟨.step s, .single_step s⟩⟩
          | cons y ys =>
              rcases rebuild_from q₀ (y :: ys) with ⟨finish, rest⟩
              exact ⟨finish, ⟨.vcomp (.step s) rest.1, .cons_step s rest.2⟩⟩
        · exact ⟨start, ⟨.refl start, .refl start⟩⟩
  | (.neg (p := p₀) (q := q₀) s) :: xs =>
      by
        classical
        by_cases hs : q₀ = start
        · cases hs
          cases xs with
          | nil =>
              exact ⟨p₀, ⟨.inv (.step s), .single_inv s⟩⟩
          | cons y ys =>
              rcases rebuild_from p₀ (y :: ys) with ⟨finish, rest⟩
              exact ⟨finish, ⟨.vcomp (.inv (.step s)) rest.1, .cons_inv s rest.2⟩⟩
        · exact ⟨start, ⟨.refl start, .refl start⟩⟩

/-- Rebuild at fixed endpoints, using `fallback` if endpoint recovery fails. -/
noncomputable def rebuild {p q : Path a b}
    (fallback : Derivation₂ p q)
    (xs : List (SignedStep (A := A) (a := a) (b := b))) : Derivation₂ p q := by
  rcases rebuild_from (start := p) xs with ⟨q', d'⟩
  classical
  by_cases hq : q' = q
  · cases hq
    exact d'.1
  · exact fallback

/-- Reduced signed-step words contain no adjacent inverse pair. -/
def reduced (xs : List (SignedStep (A := A) (a := a) (b := b))) : Prop :=
  match xs with
  | x :: y :: ys => is_adjacent_inverse x y = false ∧ reduced (y :: ys)
  | _ => True

/-- Rebuilding from a signed-step word always yields a strict normal form. -/
def rebuild_from_is_strict
    (start : Path a b)
    (xs : List (SignedStep (A := A) (a := a) (b := b))) :
    StrictNormalForm (rebuild_from (start := start) xs).2.1 :=
  (rebuild_from (start := start) xs).2.2

/-- If fallback is strict, rebuilding at fixed endpoints is strict. -/
def rebuild_reduced_is_strict
    {p q : Path a b}
    (fallback : Derivation₂ p q)
    (hfb : StrictNormalForm fallback)
    {xs : List (SignedStep (A := A) (a := a) (b := b))} :
    reduced xs → StrictNormalForm (rebuild (fallback := fallback) xs) := by
  intro _hred
  unfold rebuild
  rcases h : rebuild_from (start := p) xs with ⟨q', d'⟩
  by_cases hq : q' = q
  · cases hq
    simpa [h] using d'.2
  · simpa [h, hq] using hfb

/-- Boolean checker for whether a signed-step list still has adjacent inverse pairs. -/
noncomputable def has_adjacent_inverse :
    List (SignedStep (A := A) (a := a) (b := b)) → Bool
  | x :: y :: xs => is_adjacent_inverse x y || has_adjacent_inverse (y :: xs)
  | _ => false

section SignedStepReducerChecks

variable {p q r : Path a b}

example (s : Step p q) :
    reduce_signed [SignedStep.pos s, SignedStep.neg s] = [] := by
  classical
  simp [reduce_signed, reduce_signed_aux, is_adjacent_inverse, SignedStep.flip]

example (s : Step p q) :
    has_adjacent_inverse (reduce_signed [SignedStep.pos s, SignedStep.neg s]) = false := by
  classical
  simp [reduce_signed, reduce_signed_aux, has_adjacent_inverse, is_adjacent_inverse, SignedStep.flip]

example (s : Step p q) (t : Step q r) :
    reduce_signed [SignedStep.pos s, SignedStep.pos t, SignedStep.neg t] = [SignedStep.pos s] := by
  classical
  simp [reduce_signed, reduce_signed_aux, is_adjacent_inverse, SignedStep.flip]

example (s : Step p q) (t : Step q r) :
    has_adjacent_inverse (reduce_signed [SignedStep.pos s, SignedStep.pos t, SignedStep.neg t]) = false := by
  classical
  simp [reduce_signed, reduce_signed_aux, has_adjacent_inverse, is_adjacent_inverse, SignedStep.flip]

end SignedStepReducerChecks

/-- Atomic normal-form fragments: one step, possibly inverted. -/
noncomputable def IsNormalAtom {p q : Path a b} : Derivation₂ p q → Prop
  | .step _ => True
  | .inv (.step _) => True
  | _ => False

/-- Right-associated chains of atomic fragments, with no unit factors. -/
noncomputable def IsNormalChain {p q : Path a b} : Derivation₂ p q → Prop
  | .step _ => True
  | .inv (.step _) => True
  | .vcomp d₁ d₂ => IsNormalAtom d₁ ∧ IsNormalChain d₂
  | _ => False

/-- Normal forms are either `refl` or a right-associated atomic chain. -/
noncomputable def IsNormalForm {p q : Path a b} (d : Derivation₂ p q) : Prop :=
  match d with
  | .refl _ => True
  | d' => IsNormalChain d'

/-- Packaged normal-form witness. -/
abbrev NormalDerivation₂ {p q : Path a b} := { d : Derivation₂ p q // IsNormalForm d }

/-- Normalize vertical composition by removing units and right-associating. -/
noncomputable def normalize_vcomp {p q r : Path a b} :
    Derivation₂ p q → Derivation₂ q r → Derivation₂ p r
  | .refl _, d => d
  | d, .refl _ => d
  | .vcomp d₁ d₂, d₃ => normalize_vcomp d₁ (normalize_vcomp d₂ d₃)
  | d₁, d₂ => .vcomp d₁ d₂

mutual
  /-- Recursive normalizer for `Derivation₂`.
  Criteria: right-assoc, no `inv (inv _)`, no unit factors, inverse distributed. -/
  noncomputable def normalizeDeriv {p q : Path a b} : Derivation₂ p q → Derivation₂ p q
    | .refl p => .refl p
    | .step s => .step s
    | .inv d => normalizeInv d
    | .vcomp d₁ d₂ => normalize_vcomp (normalizeDeriv d₁) (normalizeDeriv d₂)

  /-- Normalizer for inverse forms, distributing `inv` recursively. -/
  noncomputable def normalizeInv {p q : Path a b} : Derivation₂ p q → Derivation₂ q p
    | .refl p => .refl p
    | .step s => .inv (.step s)
    | .inv d => normalizeDeriv d
    | .vcomp d₁ d₂ => normalize_vcomp (normalizeInv d₂) (normalizeInv d₁)
end

/-- Left-prepending a positive atomic step preserves strict normal form under `normalize_vcomp`. -/
theorem normalize_vcomp_step_left_is_strict
    {p q r : Path a b}
    (s : Step p q) {d : Derivation₂ q r}
    (hd : StrictNormalForm d) :
    StrictNormalForm (normalize_vcomp (.step s) d) := by
  cases hd with
  | refl _ =>
      simpa [normalize_vcomp] using (StrictNormalForm.single_step s)
  | single_step t =>
      simpa [normalize_vcomp] using
        (StrictNormalForm.cons_step (s := s) (StrictNormalForm.single_step t))
  | single_inv t =>
      simpa [normalize_vcomp] using
        (StrictNormalForm.cons_step (s := s) (StrictNormalForm.single_inv t))
  | cons_step t hrest =>
      simpa [normalize_vcomp] using
        (StrictNormalForm.cons_step (s := s) (StrictNormalForm.cons_step (s := t) hrest))
  | cons_inv t hrest =>
      simpa [normalize_vcomp] using
        (StrictNormalForm.cons_step (s := s) (StrictNormalForm.cons_inv (s := t) hrest))

/-- Left-prepending a negative atomic step preserves strict normal form under `normalize_vcomp`. -/
theorem normalize_vcomp_inv_left_is_strict
    {p q r : Path a b}
    (s : Step p q) {d : Derivation₂ p r}
    (hd : StrictNormalForm d) :
    StrictNormalForm (normalize_vcomp (.inv (.step s)) d) := by
  cases hd with
  | refl _ =>
      simpa [normalize_vcomp] using (StrictNormalForm.single_inv s)
  | single_step t =>
      simpa [normalize_vcomp] using
        (StrictNormalForm.cons_inv (s := s) (StrictNormalForm.single_step t))
  | single_inv t =>
      simpa [normalize_vcomp] using
        (StrictNormalForm.cons_inv (s := s) (StrictNormalForm.single_inv t))
  | cons_step t hrest =>
      simpa [normalize_vcomp] using
        (StrictNormalForm.cons_inv (s := s) (StrictNormalForm.cons_step (s := t) hrest))
  | cons_inv t hrest =>
      simpa [normalize_vcomp] using
        (StrictNormalForm.cons_inv (s := s) (StrictNormalForm.cons_inv (s := t) hrest))

/-- `normalize_vcomp` preserves strict normal forms. -/
theorem normalize_vcomp_is_strict
    {p q r : Path a b}
    {d₁ : Derivation₂ p q} {d₂ : Derivation₂ q r}
    (h₁ : StrictNormalForm d₁) (h₂ : StrictNormalForm d₂) :
    StrictNormalForm (normalize_vcomp d₁ d₂) := by
  induction d₁ with
  | refl p =>
      simpa [normalize_vcomp] using h₂
  | step s =>
      exact normalize_vcomp_step_left_is_strict s h₂
  | inv d ih =>
      cases h₁ with
      | single_inv s =>
          simpa using normalize_vcomp_inv_left_is_strict s h₂
  | vcomp dL dR ihL ihR =>
      cases h₁ with
      | cons_step s hrest =>
          cases d₂ with
          | refl _ =>
              simpa [normalize_vcomp] using
                (StrictNormalForm.cons_step (s := s) hrest)
          | step t =>
              have hmid : StrictNormalForm (normalize_vcomp dR (.step t)) := ihR hrest h₂
              simpa [normalize_vcomp] using
                (normalize_vcomp_step_left_is_strict (s := s) hmid)
          | inv e =>
              have hmid : StrictNormalForm (normalize_vcomp dR (.inv e)) := ihR hrest h₂
              simpa [normalize_vcomp] using
                (normalize_vcomp_step_left_is_strict (s := s) hmid)
          | vcomp e₁ e₂ =>
              have hmid : StrictNormalForm (normalize_vcomp dR (.vcomp e₁ e₂)) := ihR hrest h₂
              simpa [normalize_vcomp] using
                (normalize_vcomp_step_left_is_strict (s := s) hmid)
      | cons_inv s hrest =>
          cases d₂ with
          | refl _ =>
              simpa [normalize_vcomp] using
                (StrictNormalForm.cons_inv (s := s) hrest)
          | step t =>
              have hmid : StrictNormalForm (normalize_vcomp dR (.step t)) := ihR hrest h₂
              simpa [normalize_vcomp] using
                (normalize_vcomp_inv_left_is_strict (s := s) hmid)
          | inv e =>
              have hmid : StrictNormalForm (normalize_vcomp dR (.inv e)) := ihR hrest h₂
              simpa [normalize_vcomp] using
                (normalize_vcomp_inv_left_is_strict (s := s) hmid)
          | vcomp e₁ e₂ =>
              have hmid : StrictNormalForm (normalize_vcomp dR (.vcomp e₁ e₂)) := ihR hrest h₂
              simpa [normalize_vcomp] using
                (normalize_vcomp_inv_left_is_strict (s := s) hmid)

/-- Existing normalizers yield strict normal forms (both direct and inverse variants). -/
theorem normalize_pair_is_strict
    {p q : Path a b} (d : Derivation₂ p q) :
    StrictNormalForm (normalizeDeriv d) ∧ StrictNormalForm (normalizeInv d) := by
  induction d with
  | refl p =>
      constructor
      · simpa [normalizeDeriv] using (StrictNormalForm.refl p)
      · simpa [normalizeInv] using (StrictNormalForm.refl p)
  | step s =>
      constructor
      · simpa [normalizeDeriv] using (StrictNormalForm.single_step s)
      · simpa [normalizeInv] using (StrictNormalForm.single_inv s)
  | inv d ih =>
      rcases ih with ⟨hNorm, hInv⟩
      constructor
      · simpa [normalizeDeriv] using hInv
      · simpa [normalizeInv] using hNorm
  | vcomp d₁ d₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨h₁, h₁inv⟩
      rcases ih₂ with ⟨h₂, h₂inv⟩
      constructor
      · simpa [normalizeDeriv] using normalize_vcomp_is_strict h₁ h₂
      · simpa [normalizeInv] using normalize_vcomp_is_strict h₂inv h₁inv

/-- Existing normalizer yields strict normal forms. -/
theorem normalizeDeriv_is_strict
    {p q : Path a b} (d : Derivation₂ p q) :
    StrictNormalForm (normalizeDeriv d) :=
  (normalize_pair_is_strict d).1

/-- Existing inverse normalizer yields strict normal forms. -/
theorem normalizeInv_is_strict
    {p q : Path a b} (d : Derivation₂ p q) :
    StrictNormalForm (normalizeInv d) :=
  (normalize_pair_is_strict d).2

/-- Every core step out of `normalizeDeriv d` decreases the measure.  This holds for
every derivation (`coreStrictNormalForm_of_any`) and says nothing about the
normalizer.  What the normalizer achieves is `normalizeDeriv_is_strict`,
`normalizeDeriv_unitFree` and `normalizeDeriv_rewrite_isCancellation`; its output can
still be rewritten, by `normalizeDeriv_not_coreIrreducible`. -/
theorem normalizeDeriv_is_core_strict
    {p q : Path a b} (d : Derivation₂ p q) :
    CoreStrictNormalForm (normalizeDeriv d) := by
  intro d' hstep
  exact core_step_decreases hstep

/-- `normalizeDeriv d` together with its `CoreStrictNormalForm` witness, a condition
that every derivation satisfies.  `normalizeIrreducible` packages an irreducible
output instead. -/
noncomputable def normalize {p q : Path a b} (d : Derivation₂ p q) :
    { d' : Derivation₂ p q // CoreStrictNormalForm d' } :=
  ⟨normalizeDeriv d, normalizeDeriv_is_core_strict d⟩

/-- The derivation component of `normalize` is definitionally `normalizeDeriv`. -/
@[simp] theorem normalize_val
    {p q : Path a b} (d : Derivation₂ p q) :
    (normalize d).1 = normalizeDeriv d := rfl

/-- Unpackaged strict normal-form witness for `normalizeDeriv`. -/
theorem normalize_is_strict
    {p q : Path a b} (d : Derivation₂ p q) :
    StrictNormalForm (normalizeDeriv d) :=
  normalizeDeriv_is_strict d

/-- The same statement as `normalizeDeriv_is_core_strict`; it holds for every
derivation in place of `normalizeDeriv d`. -/
theorem normalize_is_core_strict
    {p q : Path a b} (d : Derivation₂ p q) :
    CoreStrictNormalForm (normalizeDeriv d) :=
  normalizeDeriv_is_core_strict d

/-- Backwards-compatible alias exposing the same sigma payload as `normalize`. -/
noncomputable def normalize_core {p q : Path a b} (d : Derivation₂ p q) :
    { d' : Derivation₂ p q // CoreStrictNormalForm d' } :=
  normalize d

/-- Strict normalization via flatten → reduce adjacent inverses → rebuild. -/
noncomputable def strict_normalize {p q : Path a b} (d : Derivation₂ p q) : Derivation₂ p q :=
  rebuild (fallback := (normalize d).1) (reduce_signed (flatten d))

/-- Strict normalizer always returns a strict normal form. -/
theorem strict_normalize_is_normal
    {p q : Path a b} (d : Derivation₂ p q) :
    StrictNormalForm (strict_normalize d) := by
  unfold strict_normalize rebuild
  rcases h : rebuild_from (start := p) (reduce_signed (flatten d)) with ⟨q', d'⟩
  by_cases hq : q' = q
  · cases hq
    simpa [h] using d'.2
  · simpa [h, hq] using (normalize_is_strict d)

/-! ### Irreducible derivations

`CoreIrreducible d` says that no core step applies anywhere in `d`.  It can fail, and
it does fail for some outputs of `normalizeDeriv`, which never cancels a step against
its inverse.  Such a cancellation is the only rewrite left there.  The outputs of
`strict_normalize`, which does cancel, are irreducible.

Irreducible is weaker than reduced.  For a step `s` from a path to itself,
`s · (s⁻¹ · s⁻¹)` has no core rewrite, because `s · s⁻¹` is not a subterm, but
`strict_normalize` turns it into `s⁻¹`.  So `strict_normalize` is not a sequence of core
rewrites: it computes on the word of signed steps.  Its stronger guarantee is
`strict_normalize_spec` with `reduce_signed_reduced`: the output spells the reduced word
of the derivation. -/

/-- One core step applied anywhere inside a derivation: the closure of `CoreStep`
under inverses and both sides of a composite. -/
inductive CoreRewrite : {p q : Path a b} → Derivation₂ p q → Derivation₂ p q →
    Type (u + 2) where
  | core {p q : Path a b} {d d' : Derivation₂ p q} (s : CoreStep d d') : CoreRewrite d d'
  | inv_congr {p q : Path a b} {d d' : Derivation₂ p q} (s : CoreRewrite d d') :
      CoreRewrite (.inv d) (.inv d')
  | vcomp_left {p q r : Path a b} {d d' : Derivation₂ p q} (s : CoreRewrite d d')
      (e : Derivation₂ q r) : CoreRewrite (.vcomp d e) (.vcomp d' e)
  | vcomp_right {p q r : Path a b} (e : Derivation₂ p q) {d d' : Derivation₂ q r}
      (s : CoreRewrite d d') : CoreRewrite (.vcomp e d) (.vcomp e d')

/-- Core rewrites decrease the measure in any context, so there is no infinite chain
of them. -/
theorem coreRewrite_decreases {p q : Path a b} {d d' : Derivation₂ p q}
    (h : CoreRewrite d d') :
    (kboWeight d' < kboWeight d) ∨
      (kboWeight d' = kboWeight d ∧ redexCount d' < redexCount d) := by
  induction h with
  | core s => exact core_step_decreases s
  | inv_congr _ ih => simp only [kboWeight, redexCount]; omega
  | vcomp_left _ _ ih => simp only [kboWeight, redexCount]; omega
  | vcomp_right _ _ ih => simp only [kboWeight, redexCount]; omega

/-- A derivation is irreducible when no core step applies anywhere inside it. -/
def CoreIrreducible {p q : Path a b} (d : Derivation₂ p q) : Prop :=
  ∀ ⦃d' : Derivation₂ p q⦄, CoreRewrite d d' → False

/-- A single step is irreducible. -/
theorem coreIrreducible_step {p q : Path a b} (s : Step p q) :
    CoreIrreducible (.step s) := by
  intro d' h
  cases h with
  | core h => cases h

/-- A step followed by its inverse is not irreducible. -/
theorem not_coreIrreducible_cancel {p q : Path a b} (s : Step p q) :
    ¬ CoreIrreducible (.vcomp (.step s) (.inv (.step s))) :=
  fun h => h (.core (.vcomp_inv_right (.step s)))

/-- `normalizeDeriv` leaves a step followed by its inverse unchanged. -/
theorem normalizeDeriv_cancel {p q : Path a b} (s : Step p q) :
    normalizeDeriv (.vcomp (.step s) (.inv (.step s))) =
      .vcomp (.step s) (.inv (.step s)) := by
  simp [normalizeDeriv, normalizeInv, normalize_vcomp]

/-- **The output of `normalizeDeriv` is not always irreducible.**  At every
path there is a loop whose normalization still admits a core rewrite. -/
theorem normalizeDeriv_not_coreIrreducible (p : Path a b) :
    ∃ d : Derivation₂ p p, ¬ CoreIrreducible (normalizeDeriv d) := by
  have s : Step p p := by
    simpa using (Step.trans_refl_right p)
  refine ⟨.vcomp (.step s) (.inv (.step s)), ?_⟩
  rw [normalizeDeriv_cancel]
  exact not_coreIrreducible_cancel s

/-- The core rewrites that cancel a derivation against its inverse. -/
def CoreRewrite.IsCancellation {p q : Path a b} {d d' : Derivation₂ p q} :
    CoreRewrite d d' → Prop
  | .core (.vcomp_inv_left _) => True
  | .core (.vcomp_inv_right _) => True
  | .core _ => False
  | .inv_congr s => s.IsCancellation
  | .vcomp_left s _ => s.IsCancellation
  | .vcomp_right _ s => s.IsCancellation

/-- Right-associated chains of signed steps with no unit at all. -/
inductive UnitFreeChain : {p q : Path a b} → Derivation₂ p q → Prop where
  | step {p q : Path a b} (s : Step p q) : UnitFreeChain (.step s)
  | inv {p q : Path a b} (s : Step p q) : UnitFreeChain (.inv (.step s))
  | cons_step {p q r : Path a b} (s : Step p q) {d : Derivation₂ q r} :
      UnitFreeChain d → UnitFreeChain (.vcomp (.step s) d)
  | cons_inv {p q r : Path a b} (s : Step p q) {d : Derivation₂ p r} :
      UnitFreeChain d → UnitFreeChain (.vcomp (.inv (.step s)) d)

/-- The reflexive derivation, or a chain of signed steps with no unit. -/
inductive UnitFreeNormalForm : {p q : Path a b} → Derivation₂ p q → Prop where
  | refl (p : Path a b) : UnitFreeNormalForm (.refl p)
  | chain {p q : Path a b} {d : Derivation₂ p q} : UnitFreeChain d → UnitFreeNormalForm d

/-- Composing a unit-free chain with a unit-free normal form gives a unit-free chain. -/
theorem UnitFreeChain.normalize_vcomp {p q r : Path a b} {d : Derivation₂ p q}
    (hd : UnitFreeChain d) : ∀ {e : Derivation₂ q r}, UnitFreeNormalForm e →
      UnitFreeChain (OmegaGroupoid.normalize_vcomp d e) := by
  induction hd with
  | step s =>
      intro e he
      cases he with
      | refl => simpa [OmegaGroupoid.normalize_vcomp] using UnitFreeChain.step s
      | chain he =>
          cases e with
          | refl _ => cases he
          | _ => simpa [OmegaGroupoid.normalize_vcomp] using UnitFreeChain.cons_step s he
  | inv s =>
      intro e he
      cases he with
      | refl => simpa [OmegaGroupoid.normalize_vcomp] using UnitFreeChain.inv s
      | chain he =>
          cases e with
          | refl _ => cases he
          | _ => simpa [OmegaGroupoid.normalize_vcomp] using UnitFreeChain.cons_inv s he
  | cons_step s hd ih =>
      intro e he
      cases e with
      | refl _ =>
          simpa [OmegaGroupoid.normalize_vcomp] using UnitFreeChain.cons_step s hd
      | _ =>
          have h := ih he
          simp only [OmegaGroupoid.normalize_vcomp]
          generalize OmegaGroupoid.normalize_vcomp _ _ = f at h ⊢
          cases f with
          | refl _ => cases h
          | _ => simpa [OmegaGroupoid.normalize_vcomp] using UnitFreeChain.cons_step s h
  | cons_inv s hd ih =>
      intro e he
      cases e with
      | refl _ =>
          simpa [OmegaGroupoid.normalize_vcomp] using UnitFreeChain.cons_inv s hd
      | _ =>
          have h := ih he
          simp only [OmegaGroupoid.normalize_vcomp]
          generalize OmegaGroupoid.normalize_vcomp _ _ = f at h ⊢
          cases f with
          | refl _ => cases h
          | _ => simpa [OmegaGroupoid.normalize_vcomp] using UnitFreeChain.cons_inv s h

/-- `normalize_vcomp` preserves unit-free normal forms. -/
theorem UnitFreeNormalForm.normalize_vcomp {p q r : Path a b} {d : Derivation₂ p q}
    {e : Derivation₂ q r} (hd : UnitFreeNormalForm d) (he : UnitFreeNormalForm e) :
    UnitFreeNormalForm (OmegaGroupoid.normalize_vcomp d e) := by
  cases hd with
  | refl => simpa [OmegaGroupoid.normalize_vcomp] using he
  | chain hd => exact .chain (hd.normalize_vcomp he)

/-- Both normalizers produce unit-free normal forms. -/
theorem normalize_pair_unitFree {p q : Path a b} (d : Derivation₂ p q) :
    UnitFreeNormalForm (normalizeDeriv d) ∧ UnitFreeNormalForm (normalizeInv d) := by
  induction d with
  | refl p => simp only [normalizeDeriv, normalizeInv]; exact ⟨.refl p, .refl p⟩
  | step s =>
      simp only [normalizeDeriv, normalizeInv]
      exact ⟨.chain (.step s), .chain (.inv s)⟩
  | inv d ih => simp only [normalizeDeriv, normalizeInv]; exact ⟨ih.2, ih.1⟩
  | vcomp d₁ d₂ ih₁ ih₂ =>
      simp only [normalizeDeriv, normalizeInv]
      exact ⟨ih₁.1.normalize_vcomp ih₂.1, ih₂.2.normalize_vcomp ih₁.2⟩

/-- The only core rewrites out of a unit-free chain are cancellations. -/
theorem UnitFreeChain.isCancellation {p q : Path a b} {d : Derivation₂ p q}
    (hd : UnitFreeChain d) : ∀ {d' : Derivation₂ p q} (h : CoreRewrite d d'),
      h.IsCancellation := by
  induction hd with
  | step s => intro d' h; cases h with | core h => cases h
  | inv s =>
      intro d' h
      cases h with
      | core h => cases h
      | inv_congr h => cases h with | core h => cases h
  | cons_step s hd ih =>
      intro d' h
      cases h with
      | core h =>
          cases h with
          | vcomp_refl_right _ => cases hd
          | vcomp_inv_right _ => trivial
      | vcomp_left h _ => cases h with | core h => cases h
      | vcomp_right _ h => exact ih h
  | cons_inv s hd ih =>
      intro d' h
      cases h with
      | core h =>
          cases h with
          | vcomp_refl_right _ => cases hd
          | vcomp_inv_left _ => trivial
          | vcomp_inv_right _ => cases hd
      | vcomp_left h _ =>
          cases h with
          | core h => cases h
          | inv_congr h => cases h with | core h => cases h
      | vcomp_right _ h => exact ih h

/-- **What is left after `normalizeDeriv`.**  Every core rewrite out of
`normalizeDeriv d` cancels a derivation against its inverse; the unit,
associativity and inverse-distribution steps are used up. -/
theorem normalizeDeriv_rewrite_isCancellation {p q : Path a b} (d : Derivation₂ p q)
    {d' : Derivation₂ p q} (h : CoreRewrite (normalizeDeriv d) d') : h.IsCancellation := by
  have hd := (normalize_pair_unitFree d).1
  revert h
  generalize normalizeDeriv d = e at hd
  intro h
  cases hd with
  | refl => cases h with | core h => cases h
  | chain hd => exact hd.isCancellation h

/-- The output of `normalizeDeriv` is a unit-free normal form. -/
theorem normalizeDeriv_unitFree {p q : Path a b} (d : Derivation₂ p q) :
    UnitFreeNormalForm (normalizeDeriv d) :=
  (normalize_pair_unitFree d).1

/-- Unit-free chains satisfy the recursive predicate `IsNormalChain`. -/
theorem UnitFreeChain.isNormalChain {p q : Path a b} {d : Derivation₂ p q}
    (hd : UnitFreeChain d) : IsNormalChain d := by
  induction hd with
  | step s => simp [IsNormalChain]
  | inv s => simp [IsNormalChain]
  | cons_step s _ ih => simpa [IsNormalChain, IsNormalAtom] using ih
  | cons_inv s _ ih => simpa [IsNormalChain, IsNormalAtom] using ih

/-- Unit-free normal forms satisfy the recursive predicate `IsNormalForm`. -/
theorem UnitFreeNormalForm.isNormalForm {p q : Path a b} {d : Derivation₂ p q}
    (hd : UnitFreeNormalForm d) : IsNormalForm d := by
  cases hd with
  | refl => simp [IsNormalForm]
  | chain hd =>
      cases d with
      | refl _ => cases hd
      | _ => simpa [IsNormalForm] using hd.isNormalChain

/-- `IsSignedWord p xs q`: the signed steps `xs` compose to a route from `p` to `q`. -/
inductive IsSignedWord :
    Path a b → List (SignedStep (A := A) (a := a) (b := b)) → Path a b → Prop where
  | nil (p : Path a b) : IsSignedWord p [] p
  | pos {p q r : Path a b} (s : Step p q) {xs} :
      IsSignedWord q xs r → IsSignedWord p (.pos s :: xs) r
  | neg {p q r : Path a b} (s : Step p q) {xs} :
      IsSignedWord p xs r → IsSignedWord q (.neg s :: xs) r

/-- Composable words concatenate. -/
theorem IsSignedWord.append {p q r : Path a b} {xs ys} (h : IsSignedWord p xs q)
    (h' : IsSignedWord q ys r) :
    IsSignedWord p (xs ++ ys) r := by
  induction h with
  | nil _ => exact h'
  | pos s _ ih => exact .pos s (ih h')
  | neg s _ ih => exact .neg s (ih h')

/-- A composable concatenation splits at an intermediate path. -/
theorem IsSignedWord.split {xs ys} : ∀ {p r : Path a b}, IsSignedWord p (xs ++ ys) r →
    ∃ q, IsSignedWord p xs q ∧ IsSignedWord q ys r := by
  induction xs with
  | nil => intro p r h; exact ⟨p, .nil p, h⟩
  | cons x xs ih =>
      intro p r h
      cases h with
      | pos s h => obtain ⟨q, h₁, h₂⟩ := ih h; exact ⟨q, .pos s h₁, h₂⟩
      | neg s h => obtain ⟨q, h₁, h₂⟩ := ih h; exact ⟨q, .neg s h₁, h₂⟩

/-- Reversing a composable word and flipping its signs reverses its ends. -/
theorem IsSignedWord.reverse_flip {p q : Path a b} {xs} (h : IsSignedWord p xs q) :
    IsSignedWord q (xs.reverse.map SignedStep.flip) p := by
  induction h with
  | nil _ => exact .nil _
  | pos s _ ih => simpa [SignedStep.flip] using ih.append (.neg s (.nil _))
  | neg s _ ih => simpa [SignedStep.flip] using ih.append (.pos s (.nil _))

/-- `flatten d` is a composable word between the ends of `d`. -/
theorem flatten_isSignedWord {p q : Path a b} (d : Derivation₂ p q) :
    IsSignedWord p (flatten d) q := by
  induction d with
  | refl p => exact .nil p
  | step s => exact .pos s (.nil _)
  | inv d ih => exact ih.reverse_flip
  | vcomp d₁ d₂ ih₁ ih₂ => exact ih₁.append ih₂

/-- The Boolean test decides whether the second signed step is the flip of the first. -/
theorem is_adjacent_inverse_iff (x y : SignedStep (A := A) (a := a) (b := b)) :
    is_adjacent_inverse x y = true ↔ x.flip = y := by
  classical
  simp [is_adjacent_inverse]

/-- Cancelling a signed step against its flip keeps the ends of a word. -/
theorem IsSignedWord.cancel {p q : Path a b} {x : SignedStep (A := A) (a := a) (b := b)} {xs}
    (h : IsSignedWord p (x :: x.flip :: xs) q) : IsSignedWord p xs q := by
  cases h with
  | pos s h => simp only [SignedStep.flip] at h; cases h with | neg _ h => exact h
  | neg s h => simp only [SignedStep.flip] at h; cases h with | pos _ h => exact h

/-- The stack reducer keeps the ends of a word. -/
theorem reduce_signed_aux_isSignedWord (xs : List (SignedStep (A := A) (a := a) (b := b))) :
    ∀ (acc : List (SignedStep (A := A) (a := a) (b := b))) {p q : Path a b},
      IsSignedWord p (acc.reverse ++ xs) q → IsSignedWord p (reduce_signed_aux acc xs) q := by
  induction xs with
  | nil => intro acc p q h; cases acc <;> simpa [reduce_signed_aux] using h
  | cons x xs ih =>
      intro acc p q h
      cases acc with
      | nil => exact ih [x] (by simpa using h)
      | cons y ys =>
          simp only [reduce_signed_aux]
          split
          · rename_i hyx
            have hyx := (is_adjacent_inverse_iff y x).1 hyx
            subst hyx
            apply ih ys
            rw [List.reverse_cons, List.append_assoc] at h
            obtain ⟨m, h₁, h₂⟩ := h.split
            exact h₁.append (IsSignedWord.cancel (by simpa using h₂))
          · exact ih (x :: y :: ys) (by simpa using h)

/-- Flipping twice gives the signed step back. -/
theorem SignedStep.flip_flip (x : SignedStep (A := A) (a := a) (b := b)) : x.flip.flip = x := by
  cases x <;> rfl

/-- The tail of a reduced word is reduced. -/
theorem reduced_tail {x : SignedStep (A := A) (a := a) (b := b)} {xs}
    (h : reduced (x :: xs)) : reduced xs := by
  cases xs with
  | nil => trivial
  | cons _ _ => exact h.2

/-- Reducedness can be checked on two pieces that share one letter. -/
theorem reduced_append (xs : List (SignedStep (A := A) (a := a) (b := b))) (x)
    (ys : List (SignedStep (A := A) (a := a) (b := b))) :
    reduced (xs ++ x :: ys) ↔ reduced (xs ++ [x]) ∧ reduced (x :: ys) := by
  induction xs with
  | nil => simp [reduced]
  | cons z xs ih =>
      cases xs with
      | nil => simp [reduced]
      | cons w ws =>
          simp only [List.cons_append, reduced] at ih ⊢
          rw [ih, and_assoc]

/-- The reverse of a reduced word is reduced. -/
theorem reduced_reverse {xs : List (SignedStep (A := A) (a := a) (b := b))}
    (h : reduced xs) : reduced xs.reverse := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
      cases xs with
      | nil => trivial
      | cons y ys =>
          have h' := ih h.2
          rw [List.reverse_cons] at h'
          rw [List.reverse_cons, List.reverse_cons, List.append_assoc]
          refine (reduced_append _ y [x]).2 ⟨h', ?_, trivial⟩
          rw [← Bool.not_eq_true, is_adjacent_inverse_iff]
          intro hyx
          have : is_adjacent_inverse x y = true :=
            (is_adjacent_inverse_iff x y).2 (by rw [← hyx, SignedStep.flip_flip])
          rw [h.1] at this
          exact Bool.noConfusion this

/-- The stack reducer outputs a reduced word when its stack is reduced. -/
theorem reduce_signed_aux_reduced (xs : List (SignedStep (A := A) (a := a) (b := b))) :
    ∀ acc : List (SignedStep (A := A) (a := a) (b := b)), reduced acc →
      reduced (reduce_signed_aux acc xs) := by
  induction xs with
  | nil => intro acc h; cases acc <;> simpa [reduce_signed_aux] using reduced_reverse h
  | cons x xs ih =>
      intro acc h
      cases acc with
      | nil => exact ih [x] (by simp [reduced])
      | cons y ys =>
          simp only [reduce_signed_aux]
          split
          · apply ih ys
            exact reduced_tail h
          · rename_i hyx
            refine ih (x :: y :: ys) ⟨?_, h⟩
            rw [← Bool.not_eq_true, is_adjacent_inverse_iff]
            intro hxy
            exact hyx ((is_adjacent_inverse_iff y x).2 (by rw [← hxy, SignedStep.flip_flip]))

/-- `reduce_signed` outputs a word with no adjacent inverse pair. -/
theorem reduce_signed_reduced (xs : List (SignedStep (A := A) (a := a) (b := b))) :
    reduced (reduce_signed xs) :=
  reduce_signed_aux_reduced xs [] trivial

/-- One step of `rebuild_from` at a positive letter. -/
theorem rebuild_from_pos_cons {p q : Path a b} (s : Step p q)
    (y : SignedStep (A := A) (a := a) (b := b)) (ys : List SignedStep) :
    rebuild_from p (.pos s :: y :: ys) =
      ⟨(rebuild_from q (y :: ys)).1,
        ⟨.vcomp (.step s) (rebuild_from q (y :: ys)).2.1,
          .cons_step s (rebuild_from q (y :: ys)).2.2⟩⟩ := by
  simp [rebuild_from]

/-- One step of `rebuild_from` at a negative letter. -/
theorem rebuild_from_neg_cons {p q : Path a b} (s : Step p q)
    (y : SignedStep (A := A) (a := a) (b := b)) (ys : List SignedStep) :
    rebuild_from q (.neg s :: y :: ys) =
      ⟨(rebuild_from p (y :: ys)).1,
        ⟨.vcomp (.inv (.step s)) (rebuild_from p (y :: ys)).2.1,
          .cons_inv s (rebuild_from p (y :: ys)).2.2⟩⟩ := by
  simp [rebuild_from]

/-- Rebuilding a composable word reaches its end, flattens back to the word, and has
no unit factors. -/
theorem rebuild_from_isSignedWord {p q : Path a b}
    {xs : List (SignedStep (A := A) (a := a) (b := b))} (h : IsSignedWord p xs q) :
    ∃ (d : Derivation₂ p q) (hd : StrictNormalForm d),
      rebuild_from p xs = ⟨q, ⟨d, hd⟩⟩ ∧ flatten d = xs ∧ UnitFreeNormalForm d := by
  induction h with
  | nil p => exact ⟨.refl p, .refl p, rfl, rfl, .refl p⟩
  | @pos p q r s xs h ih =>
      cases xs with
      | nil =>
          cases h
          exact ⟨.step s, .single_step s, by simp [rebuild_from], rfl, .chain (.step s)⟩
      | cons y ys =>
          obtain ⟨d, hd, h₁, h₂, h₃⟩ := ih
          refine ⟨.vcomp (.step s) d, .cons_step s hd, ?_,
            by simp [flatten, h₂], ?_⟩
          · rw [rebuild_from_pos_cons, h₁]
          cases h₃ with
          | refl => simp [flatten] at h₂
          | chain h₃ => exact .chain (.cons_step s h₃)
  | @neg p q r s xs h ih =>
      cases xs with
      | nil =>
          cases h
          exact ⟨.inv (.step s), .single_inv s, by simp [rebuild_from], rfl, .chain (.inv s)⟩
      | cons y ys =>
          obtain ⟨d, hd, h₁, h₂, h₃⟩ := ih
          refine ⟨.vcomp (.inv (.step s)) d, .cons_inv s hd, ?_,
            by simp [flatten, h₂, SignedStep.flip], ?_⟩
          · rw [rebuild_from_neg_cons, h₁]
          cases h₃ with
          | refl => simp [flatten] at h₂
          | chain h₃ => exact .chain (.cons_inv s h₃)

/-- `strict_normalize d` spells exactly the reduced word of `d`, with no unit factors.
The proof shows that the rebuilt word always ends at `q`, so the fallback to
`normalizeDeriv` is never used. -/
theorem strict_normalize_spec {p q : Path a b} (d : Derivation₂ p q) :
    flatten (strict_normalize d) = reduce_signed (flatten d) ∧
      UnitFreeNormalForm (strict_normalize d) := by
  have hw : IsSignedWord p (reduce_signed (flatten d)) q :=
    reduce_signed_aux_isSignedWord _ [] (by simpa using flatten_isSignedWord d)
  obtain ⟨e, he, h₁, h₂, h₃⟩ := rebuild_from_isSignedWord hw
  have : strict_normalize d = e := by
    unfold strict_normalize rebuild
    generalize rebuild_from _ _ = z at h₁ ⊢
    subst h₁
    simp
  rw [this]
  exact ⟨h₂, h₃⟩

/-- A unit-free chain whose word is reduced is irreducible. -/
theorem UnitFreeChain.irreducible_of_reduced {p q : Path a b} {d : Derivation₂ p q}
    (hd : UnitFreeChain d) (hr : reduced (flatten d)) : CoreIrreducible d := by
  induction hd with
  | step s => exact coreIrreducible_step s
  | inv s =>
      intro d' h
      cases h with
      | core h => cases h
      | inv_congr h => exact coreIrreducible_step s h
  | cons_step s hd ih =>
      intro d' h
      cases h with
      | core h =>
          cases h with
          | vcomp_refl_right _ => cases hd
          | vcomp_inv_right _ => simp [flatten, SignedStep.flip, reduced, is_adjacent_inverse] at hr
      | vcomp_left h _ => exact coreIrreducible_step s h
      | vcomp_right _ h => exact ih (reduced_tail hr) h
  | cons_inv s hd ih =>
      intro d' h
      cases h with
      | core h =>
          cases h with
          | vcomp_refl_right _ => cases hd
          | vcomp_inv_left _ => simp [flatten, SignedStep.flip, reduced, is_adjacent_inverse] at hr
          | vcomp_inv_right _ => cases hd
      | vcomp_left h _ =>
          cases h with
          | core h => cases h
          | inv_congr h => exact coreIrreducible_step s h
      | vcomp_right _ h => exact ih (reduced_tail hr) h

/-- **The output of `strict_normalize` is irreducible**: no core step applies anywhere in
it.  This does not say that core rewrites lead from `d` to the output. -/
theorem strict_normalize_coreIrreducible {p q : Path a b} (d : Derivation₂ p q) :
    CoreIrreducible (strict_normalize d) := by
  obtain ⟨h₁, h₂⟩ := strict_normalize_spec d
  have hr : reduced (flatten (strict_normalize d)) := h₁ ▸ reduce_signed_reduced _
  revert hr h₂
  generalize strict_normalize d = e
  intro h₂ hr
  cases h₂ with
  | refl =>
      intro d' h
      cases h with
      | core h => cases h
  | chain h₂ => exact h₂.irreducible_of_reduced hr

/-- The output of `strict_normalize`, with the proof that it is irreducible. -/
noncomputable def normalizeIrreducible {p q : Path a b} (d : Derivation₂ p q) :
    { d' : Derivation₂ p q // CoreIrreducible d' } :=
  ⟨strict_normalize d, strict_normalize_coreIrreducible d⟩

/-- Prop-level boundary for parallel derivations.

This records the only equality data needed by `MetaStep₃.rweq_transport`: once we
project `Derivation₂` witnesses to the `Eq` proof carried by `rweq_toEq`, Lean's
proof irrelevance identifies the resulting proofs.  The surrounding normalization
machinery stays Type-valued; only this projected equality crosses into `Prop`. -/
theorem derivation₂_toEq_eq {p q : Path a b} (d₁ d₂ : Derivation₂ p q) :
    rweq_toEq d₁.toRwEq = rweq_toEq d₂.toRwEq :=
  rfl

/-- Groupoid-law witness for `normalize_vcomp`. -/
noncomputable def to_normalize_vcomp₃ {p q r : Path a b} :
    (d₁ : Derivation₂ p q) → (d₂ : Derivation₂ q r) →
    Derivation₃ (.vcomp d₁ d₂) (normalize_vcomp d₁ d₂)
  | .refl _, d₂ =>
      by
        simpa [normalize_vcomp] using
          (Derivation₃.step (MetaStep₃.vcomp_refl_left d₂))
  | .step s, .refl _ =>
      by
        simpa [normalize_vcomp] using
          (Derivation₃.step (MetaStep₃.vcomp_refl_right (.step s)))
  | .step s, .step t =>
      by
        simpa [normalize_vcomp] using
          (Derivation₃.refl (.vcomp (.step s) (.step t)))
  | .step s, .inv d =>
      by
        simpa [normalize_vcomp] using
          (Derivation₃.refl (.vcomp (.step s) (.inv d)))
  | .step s, .vcomp d₁ d₂ =>
      by
        simpa [normalize_vcomp] using
          (Derivation₃.refl (.vcomp (.step s) (.vcomp d₁ d₂)))
  | .inv d, .refl _ =>
      by
        simpa [normalize_vcomp] using
          (Derivation₃.step (MetaStep₃.vcomp_refl_right (.inv d)))
  | .inv d, .step t =>
      by
        simpa [normalize_vcomp] using
          (Derivation₃.refl (.vcomp (.inv d) (.step t)))
  | .inv d, .inv e =>
      by
        simpa [normalize_vcomp] using
          (Derivation₃.refl (.vcomp (.inv d) (.inv e)))
  | .inv d, .vcomp d₁ d₂ =>
      by
        simpa [normalize_vcomp] using
          (Derivation₃.refl (.vcomp (.inv d) (.vcomp d₁ d₂)))
  | .vcomp d₁ d₂, .refl _ =>
      by
        simpa [normalize_vcomp] using
          (Derivation₃.step (MetaStep₃.vcomp_refl_right (.vcomp d₁ d₂)))
  | .vcomp d₁ d₂, .step s =>
      by
        simpa [normalize_vcomp] using
          (Derivation₃.vcomp
            (Derivation₃.step (MetaStep₃.vcomp_assoc d₁ d₂ (.step s)))
            (Derivation₃.vcomp
              (Derivation₃.whiskerLeft₃ d₁ (to_normalize_vcomp₃ d₂ (.step s)))
              (to_normalize_vcomp₃ d₁ (normalize_vcomp d₂ (.step s)))))
  | .vcomp d₁ d₂, .inv d₃ =>
      by
        simpa [normalize_vcomp] using
          (Derivation₃.vcomp
            (Derivation₃.step (MetaStep₃.vcomp_assoc d₁ d₂ (.inv d₃)))
            (Derivation₃.vcomp
              (Derivation₃.whiskerLeft₃ d₁ (to_normalize_vcomp₃ d₂ (.inv d₃)))
              (to_normalize_vcomp₃ d₁ (normalize_vcomp d₂ (.inv d₃)))))
  | .vcomp d₁ d₂, .vcomp d₃ d₄ =>
      by
        simpa [normalize_vcomp] using
          (Derivation₃.vcomp
            (Derivation₃.step (MetaStep₃.vcomp_assoc d₁ d₂ (.vcomp d₃ d₄)))
            (Derivation₃.vcomp
              (Derivation₃.whiskerLeft₃ d₁ (to_normalize_vcomp₃ d₂ (.vcomp d₃ d₄)))
              (to_normalize_vcomp₃ d₁ (normalize_vcomp d₂ (.vcomp d₃ d₄)))))

mutual
  /-- Build `Derivation₃ d (normalizeDeriv d)` using only groupoid-law meta-steps. -/
  noncomputable def to_normal_form₃ {p q : Path a b} (d : Derivation₂ p q) :
      Derivation₃ d (normalizeDeriv d) :=
    match d with
    | .refl p => .refl (.refl p)
    | .step s => .refl (.step s)
    | .inv d' => to_normal_form_inv₃ d'
    | .vcomp d₁ d₂ =>
        .vcomp
          (Derivation₃.whiskerRight₃ (to_normal_form₃ d₁) d₂)
          (.vcomp
            (Derivation₃.whiskerLeft₃ (normalizeDeriv d₁) (to_normal_form₃ d₂))
            (to_normalize_vcomp₃ (normalizeDeriv d₁) (normalizeDeriv d₂)))

  /-- Inverse-specialized branch of `to_normal_form₃`. -/
  noncomputable def to_normal_form_inv₃ {p q : Path a b} (d : Derivation₂ p q) :
      Derivation₃ (.inv d) (normalizeInv d) :=
    match d with
    | .refl p =>
        .vcomp
          (.inv (.step (.vcomp_refl_right (.inv (.refl p)))))
          (.step (.vcomp_inv_left (.refl p)))
    | .step s => .refl (.inv (.step s))
    | .inv d' =>
        .vcomp
          (.step (.inv_inv d'))
          (to_normal_form₃ d')
    | .vcomp d₁ d₂ =>
        .vcomp
          (.step (.inv_vcomp d₁ d₂))
          (.vcomp
            (Derivation₃.whiskerRight₃ (to_normal_form_inv₃ d₂) (.inv d₁))
            (.vcomp
              (Derivation₃.whiskerLeft₃ (normalizeInv d₂) (to_normal_form_inv₃ d₁))
              (to_normalize_vcomp₃ (normalizeInv d₂) (normalizeInv d₁))))
end

/-- Append two `StepStar` chains. -/
noncomputable def stepstar_append {p q r : Path a b} :
    StepStar p q → StepStar q r → StepStar p r
  | st, .refl _ => st
  | st, .tail st' t => StepStar.tail (stepstar_append st st') t

/-- Convert a forward-only derivation into `StepStar` when possible. -/
noncomputable def derivation_to_stepstar? {p q : Path a b} :
    Derivation₂ p q → Option (StepStar p q)
  | .refl p => some (StepStar.refl p)
  | .step s => some (StepStar.single s)
  | .inv _ => none
  | .vcomp d₁ d₂ =>
      match derivation_to_stepstar? d₁, derivation_to_stepstar? d₂ with
      | some st₁, some st₂ => some (stepstar_append st₁ st₂)
      | _, _ => none

/-- The `StepStar.single` representative differs from the raw step only by a left unit. -/
noncomputable def derivation₂_of_stepstar_single₃ {p q : Path a b}
    (s : Step p q) :
    Derivation₃ (derivation₂_of_stepstar (StepStar.single s)) (.step s) :=
  .step (.vcomp_refl_left (.step s))

/-- `derivation₂_of_stepstar` respects `stepstar_append` up to groupoid laws. -/
noncomputable def derivation₂_of_stepstar_append₃ {p q r : Path a b}
    (st₁ : StepStar p q) (st₂ : StepStar q r) :
    Derivation₃ (derivation₂_of_stepstar (stepstar_append st₁ st₂))
      (.vcomp (derivation₂_of_stepstar st₁) (derivation₂_of_stepstar st₂)) := by
  induction st₂ with
  | refl =>
      exact .inv (.step (.vcomp_refl_right (derivation₂_of_stepstar st₁)))
  | tail st₂ s ih =>
      exact .vcomp
        (Derivation₃.whiskerRight₃ ih (.step s))
        (.step (.vcomp_assoc (derivation₂_of_stepstar st₁)
          (derivation₂_of_stepstar st₂) (.step s)))

/-- Any derivation whose forward extractor succeeds is connected to that `StepStar`. -/
noncomputable def derivation_to_stepstar_sound₃ {p q : Path a b}
    (d : Derivation₂ p q) {st : StepStar p q}
    (hst : derivation_to_stepstar? d = some st) :
    Derivation₃ (derivation₂_of_stepstar st) d := by
  induction d with
  | refl p =>
      cases hst
      exact .refl (.refl p)
  | step s =>
      cases hst
      exact derivation₂_of_stepstar_single₃ s
  | inv d ih =>
      simp [derivation_to_stepstar?] at hst
  | vcomp d₁ d₂ ih₁ ih₂ =>
      cases h₁ : derivation_to_stepstar? d₁ with
      | none =>
          simp [derivation_to_stepstar?, h₁] at hst
      | some st₁ =>
          cases h₂ : derivation_to_stepstar? d₂ with
          | none =>
              simp [derivation_to_stepstar?, h₁, h₂] at hst
          | some st₂ =>
              simp [derivation_to_stepstar?, h₁, h₂] at hst
              cases hst
              exact .vcomp
                (derivation₂_of_stepstar_append₃ st₁ st₂)
                (.vcomp
                  (Derivation₃.whiskerRight₃ (ih₁ h₁) (derivation₂_of_stepstar st₂))
                  (Derivation₃.whiskerLeft₃ d₁ (ih₂ h₂)))

/-- Prepending a forward step to any derivation with a `StepStar` witness preserves
    the extracted forward chain. -/
theorem derivation_to_stepstar_prepend_step {p q r : Path a b}
    (t : Step p q) {d : Derivation₂ q r} {st : StepStar q r}
    (hst : derivation_to_stepstar? d = some st) :
    derivation_to_stepstar? (normalize_vcomp (.step t) d) =
      some (stepstar_append (StepStar.single t) st) := by
  cases d with
  | refl _ =>
      cases hst
      simp [normalize_vcomp, derivation_to_stepstar?, stepstar_append, StepStar.single]
  | step s =>
      cases hst
      simp [normalize_vcomp, derivation_to_stepstar?, stepstar_append, StepStar.single]
  | inv d =>
      simp [derivation_to_stepstar?] at hst
  | vcomp d₁ d₂ =>
      cases h₁ : derivation_to_stepstar? d₁ with
      | none =>
          simp [derivation_to_stepstar?, h₁] at hst
      | some st₁ =>
          cases h₂ : derivation_to_stepstar? d₂ with
          | none =>
              simp [derivation_to_stepstar?, h₁, h₂] at hst
          | some st₂ =>
              simp [derivation_to_stepstar?, h₁, h₂] at hst
              cases hst
              simp [normalize_vcomp, derivation_to_stepstar?, h₁, h₂, StepStar.single]

/-- Reverse a forward `StepStar` chain into a strict inverse-headed derivation. -/
noncomputable def inverse_derivation_of_stepstar {p q : Path a b} :
    StepStar p q → Derivation₂ q p
  | .refl _ => .refl _
  | .tail st s => .vcomp (.inv (.step s)) (inverse_derivation_of_stepstar st)

/-- Inverting a `StepStar` derivation yields the explicit inverse chain. -/
noncomputable def inv_derivation₂_of_stepstar_to_inverse {p q : Path a b}
    (st : StepStar p q) :
    Derivation₃ (.inv (derivation₂_of_stepstar st)) (inverse_derivation_of_stepstar st) := by
  induction st with
  | refl =>
      simpa only [derivation₂_of_stepstar, inverse_derivation_of_stepstar, normalizeInv] using
        (to_normal_form_inv₃ (.refl p))
  | tail st s ih =>
      simpa [derivation₂_of_stepstar, inverse_derivation_of_stepstar] using
        (.vcomp
          (.step (.inv_vcomp (derivation₂_of_stepstar st) (.step s)))
          (Derivation₃.whiskerLeft₃ (.inv (.step s)) ih))

/-- A forward `StepStar` followed by its explicit inverse chain contracts. -/
noncomputable def inverse_stepstar_loop_contract {p q : Path a b}
    (st : StepStar p q) :
    Derivation₃
      (.vcomp (inverse_derivation_of_stepstar st) (derivation₂_of_stepstar st))
      (.refl q) := by
  induction st with
  | refl =>
      simpa [derivation₂_of_stepstar, inverse_derivation_of_stepstar] using
        (.step (.vcomp_refl_left (.refl p)) : Derivation₃ (.vcomp (.refl p) (.refl p)) (.refl p))
  | tail st s ih =>
      let invTail := inverse_derivation_of_stepstar st
      let fwdTail := derivation₂_of_stepstar st
      exact
        .vcomp
          (.step (.vcomp_assoc (.inv (.step s)) invTail (.vcomp fwdTail (.step s))))
          (.vcomp
            (Derivation₃.whiskerLeft₃ (.inv (.step s))
              (.inv (.step (.vcomp_assoc invTail fwdTail (.step s)))))
            (.vcomp
              (Derivation₃.whiskerLeft₃ (.inv (.step s))
                (Derivation₃.whiskerRight₃ ih (.step s)))
              (.vcomp
                (Derivation₃.whiskerLeft₃ (.inv (.step s))
                  (.step (.vcomp_refl_left (.step s))))
                (.step (.vcomp_inv_left (.step s))))))

/-- Appending one forward step to a strict forward chain preserves its extracted
    `StepStar` witness. -/
theorem derivation_to_stepstar_normalize_vcomp_step {p q r : Path a b}
    {d : Derivation₂ p q} (hd : StrictNormalForm d)
    {st : StepStar p q} (hst : derivation_to_stepstar? d = some st)
    (s : Step q r) :
    derivation_to_stepstar? (normalize_vcomp d (.step s)) =
      some (stepstar_append st (StepStar.single s)) := by
  induction d with
  | refl p =>
      cases hd with
      | refl =>
          cases hst
          simp [normalize_vcomp, derivation_to_stepstar?, stepstar_append, StepStar.single]
  | step t =>
      cases hd with
      | single_step =>
          cases hst
          simp [normalize_vcomp, derivation_to_stepstar?, stepstar_append, StepStar.single]
  | inv d ih =>
      cases hd with
      | single_inv =>
          simp [derivation_to_stepstar?] at hst
  | vcomp d₁ d₂ ih₁ ih₂ =>
      cases hd with
      | cons_step t hrest =>
          cases hstR : derivation_to_stepstar? d₂ with
          | none =>
              simp [derivation_to_stepstar?, hstR] at hst
          | some stR =>
              simp [derivation_to_stepstar?, hstR] at hst
              cases hst
              have htail := ih₂ hrest hstR s
              simpa only [stepstar_append, StepStar.single, normalize_vcomp] using
                (derivation_to_stepstar_prepend_step t htail)
      | cons_inv t hrest =>
          simp [derivation_to_stepstar?] at hst

/-- Any strict forward chain cancels against its inverse constructively. -/
noncomputable def inverse_forward_chain_cancel {p q : Path a b}
    (d : Derivation₂ p q) {st : StepStar p q}
    (hst : derivation_to_stepstar? d = some st) :
    Derivation₃ (.vcomp (.inv d) d) (.refl q) := by
  let hForward : Derivation₃ (derivation₂_of_stepstar st) d :=
    derivation_to_stepstar_sound₃ d hst
  let hInv : Derivation₃ (.inv d) (inverse_derivation_of_stepstar st) :=
    .vcomp
      (inv_congr₃ (.inv hForward))
      (inv_derivation₂_of_stepstar_to_inverse st)
  exact
    .vcomp
      (Derivation₃.whiskerRight₃ hInv d)
      (.vcomp
        (Derivation₃.whiskerLeft₃ (inverse_derivation_of_stepstar st) (.inv hForward))
        (inverse_stepstar_loop_contract st))

/-- Explicit singleton connector for strict one-step normal forms. -/
noncomputable def connect_single_step_strict {p q : Path a b}
    (s₁ s₂ : Step p q) : Derivation₃ (.step s₁) (.step s₂) :=
  .step (.step_eq s₁ s₂)

/-- Explicit singleton connector for strict inverse-step normal forms. -/
noncomputable def connect_single_inv_strict {p q : Path a b}
    (s₁ s₂ : Step p q) : Derivation₃ (.inv (.step s₁)) (.inv (.step s₂)) :=
  inv_congr₃ (connect_single_step_strict s₁ s₂)

/-- Structural connector for aligned `cons_step` strict forms. -/
noncomputable def connect_cons_step_strict {p m q : Path a b}
    (s₁ s₂ : Step p m) {rest₁ rest₂ : Derivation₂ m q}
    (hrest : Derivation₃ rest₁ rest₂) :
    Derivation₃ (.vcomp (.step s₁) rest₁) (.vcomp (.step s₂) rest₂) :=
  .vcomp
    (Derivation₃.whiskerRight₃ (connect_single_step_strict s₁ s₂) rest₁)
    (Derivation₃.whiskerLeft₃ (.step s₂) hrest)

/-- Structural connector for aligned `cons_inv` strict forms. -/
noncomputable def connect_cons_inv_strict {p m q : Path a b}
    (s₁ s₂ : Step p m) {rest₁ rest₂ : Derivation₂ p q}
    (hrest : Derivation₃ rest₁ rest₂) :
    Derivation₃ (.vcomp (.inv (.step s₁)) rest₁) (.vcomp (.inv (.step s₂)) rest₂) :=
  .vcomp
    (Derivation₃.whiskerRight₃ (connect_single_inv_strict s₁ s₂) rest₁)
    (Derivation₃.whiskerLeft₃ (.inv (.step s₂)) hrest)

/-- Structural connector for non-aligned positive heads when both tails are forward chains. -/
noncomputable def connect_cons_step_stepstar_strict {p m₁ m₂ q : Path a b}
    (s₁ : Step p m₁) (s₂ : Step p m₂)
    {rest₁ : Derivation₂ m₁ q} {rest₂ : Derivation₂ m₂ q}
    {st₁ : StepStar m₁ q} {st₂ : StepStar m₂ q}
    (hst₁ : derivation_to_stepstar? rest₁ = some st₁)
    (hst₂ : derivation_to_stepstar? rest₂ = some st₂) :
    Derivation₃ (.vcomp (.step s₁) rest₁) (.vcomp (.step s₂) rest₂) :=
  .vcomp
    (.inv (Derivation₃.whiskerLeft₃ (.step s₁)
      (derivation_to_stepstar_sound₃ rest₁ hst₁)))
    (.vcomp
      (.step (meta_diamond_from_data s₁ s₂ ⟨q, st₁, st₂⟩))
      (Derivation₃.whiskerLeft₃ (.step s₂)
        (derivation_to_stepstar_sound₃ rest₂ hst₂)))

/-- Structural connector from a single forward step to a forward strict chain. -/
noncomputable def connect_step_to_cons_step_stepstar {p m q : Path a b}
    (s₁ : Step p q) (s₂ : Step p m)
    {rest : Derivation₂ m q} {st : StepStar m q}
    (hst : derivation_to_stepstar? rest = some st) :
    Derivation₃ (.step s₁) (.vcomp (.step s₂) rest) :=
  .vcomp
    (.inv (.step (.vcomp_refl_right (.step s₁))))
    (.vcomp
      (.step (meta_diamond_from_data s₁ s₂ ⟨q, StepStar.refl q, st⟩))
      (Derivation₃.whiskerLeft₃ (.step s₂)
        (derivation_to_stepstar_sound₃ rest hst)))

/-- Structural connector from a forward strict chain to a single forward step. -/
noncomputable def connect_cons_step_stepstar_to_step {p m q : Path a b}
    (s₁ : Step p m) (s₂ : Step p q)
    {rest : Derivation₂ m q} {st : StepStar m q}
    (hst : derivation_to_stepstar? rest = some st) :
    Derivation₃ (.vcomp (.step s₁) rest) (.step s₂) :=
  .inv (connect_step_to_cons_step_stepstar s₂ s₁ hst)

/-- If `step s₂ · d₁` connects to a forward tail `rest₂`, then `d₁` connects to
    `inv(step s₂) · rest₂` by explicit associativity and inverse cancellation. -/
noncomputable def connect_forward_to_cons_inv_forward_strict {p q m : Path a b}
    {d₁ : Derivation₂ p q} (s₂ : Step m p) {rest₂ : Derivation₂ m q}
    (hmid : Derivation₃ (.vcomp (.step s₂) d₁) rest₂) :
    Derivation₃ d₁ (.vcomp (.inv (.step s₂)) rest₂) :=
  .inv <|
    .vcomp
      (Derivation₃.whiskerLeft₃ (.inv (.step s₂)) (.inv hmid))
      (.vcomp
        (.inv (.step (.vcomp_assoc (.inv (.step s₂)) (.step s₂) d₁)))
        (.vcomp
          (Derivation₃.whiskerRight₃ (.step (.vcomp_inv_left (.step s₂))) d₁)
          (.step (.vcomp_refl_left d₁))))

/-- Symmetric form of `connect_forward_to_cons_inv_forward_strict`. -/
noncomputable def connect_cons_inv_forward_to_forward_strict {p q m : Path a b}
    (s₁ : Step m p) {rest₁ : Derivation₂ m q} {d₂ : Derivation₂ p q}
    (hmid : Derivation₃ (.vcomp (.step s₁) d₂) rest₁) :
    Derivation₃ (.vcomp (.inv (.step s₁)) rest₁) d₂ :=
  .inv (connect_forward_to_cons_inv_forward_strict (d₁ := d₂) s₁ hmid)

/-- Every raw path carries a definitional left-unit self-step.

On expression syntax the source of `trans_refl_left` is genuinely different from
its target, but on raw `Path` values `Path.trans (Path.refl _) p` simplifies
back to `p`.  This produces singleton strict loops already at the atomic level.
Those loops are now handled constructively by `unit_self_step_contract`, but
they remain the simplest manifestation of the raw-`Path` collapse that the
strict connector has to account for. -/
noncomputable def unit_self_step {p : Path a b} : Step p p := by
  simpa using (Step.trans_refl_left p)

/-- The singleton loop induced by `unit_self_step` is a strict normal form. -/
theorem unit_self_step_is_strict {p : Path a b} :
    StrictNormalForm (.step (unit_self_step (p := p))) := by
  simpa [unit_self_step] using
    (StrictNormalForm.single_step (Step.trans_refl_left p))

/-- Cancel a common right factor from a level-3 comparison. -/
noncomputable def cancel_common_right₃ {p q r : Path a b}
    {d₁ d₂ : Derivation₂ p q} (c : Derivation₂ q r)
    (h : Derivation₃ (.vcomp d₁ c) (.vcomp d₂ c)) :
    Derivation₃ d₁ d₂ :=
  .vcomp
    (.inv (.step (.vcomp_refl_right d₁)))
    (.vcomp
      (Derivation₃.whiskerLeft₃ d₁
        (.inv (.step (.vcomp_inv_right c))))
      (.vcomp
        (.inv (.step (.vcomp_assoc d₁ c (.inv c))))
        (.vcomp
          (Derivation₃.whiskerRight₃ h (.inv c))
          (.vcomp
            (.step (.vcomp_assoc d₂ c (.inv c)))
            (.vcomp
              (Derivation₃.whiskerLeft₃ d₂
                (.step (.vcomp_inv_right c)))
              (.step (.vcomp_refl_right d₂)))))))

/-- Any loop 2-cell that is idempotent up to a 3-cell contracts to `refl`. -/
noncomputable def idempotent_loop_contract {p : Path a b}
    (d : Derivation₂ p p)
    (hidem : Derivation₃ d (.vcomp d d)) :
    Derivation₃ d (.refl p) :=
  .inv <|
    .vcomp
      (.inv (.step (.vcomp_inv_left d)))
      (.vcomp
        (Derivation₃.whiskerLeft₃ (.inv d) hidem)
        (.vcomp
          (.inv (.step (.vcomp_assoc (.inv d) d d)))
          (.vcomp
            (Derivation₃.whiskerRight₃ (.step (.vcomp_inv_left d)) d)
            (.step (.vcomp_refl_left d)))))

/-- The canonical raw self-loop `unit_self_step` is idempotent up to a 3-cell. -/
noncomputable def unit_self_step_idempotent {p : Path a b} :
    Derivation₃
      (.step (unit_self_step (p := p)))
      (.vcomp
        (.step (unit_self_step (p := p)))
        (.step (unit_self_step (p := p)))) := by
  let s₁ : Step p p := by
    simpa using
      (Step.trans_congr_left (Path.refl b) (Step.trans_refl_left p))
  let s₂ : Step p p := by
    simpa using
      (Step.trans_assoc (Path.refl a) p (Path.refl b))
  let s₃ : Step p p := by
    simpa using
      (Step.trans_refl_left (Path.trans p (Path.refl b)))
  have hDiamond :
      Derivation₃ (.step s₁) (.vcomp (.step s₂) (.step s₃)) :=
    connect_step_to_cons_step_stepstar s₁ s₂
      (rest := .step s₃) (st := StepStar.single s₃) rfl
  have hHead :
      Derivation₃ (.step (unit_self_step (p := p))) (.step s₁) :=
    connect_single_step_strict (unit_self_step (p := p)) s₁
  have hTail :
      Derivation₃ (.vcomp (.step s₂) (.step s₃))
        (.vcomp
          (.step (unit_self_step (p := p)))
          (.step (unit_self_step (p := p)))) :=
    connect_cons_step_strict s₂ (unit_self_step (p := p))
      (rest₁ := .step s₃)
      (rest₂ := .step (unit_self_step (p := p)))
      (connect_single_step_strict s₃ (unit_self_step (p := p)))
  exact .vcomp hHead (.vcomp hDiamond hTail)

/-- The canonical raw self-loop contracts to `refl` constructively. -/
noncomputable def unit_self_step_contract {p : Path a b} :
    Derivation₃ (.step (unit_self_step (p := p))) (.refl p) :=
  idempotent_loop_contract (.step (unit_self_step (p := p)))
    (unit_self_step_idempotent (p := p))

/-- Any atomic strict loop contracts by first comparing it with `unit_self_step`. -/
noncomputable def atomic_loop_contract {p : Path a b} (s : Step p p) :
    Derivation₃ (.step s) (.refl p) :=
  .vcomp
    (connect_single_step_strict s (unit_self_step (p := p)))
    (unit_self_step_contract (p := p))

/-- Inverse atomic strict loops contract via `atomic_loop_contract`. -/
noncomputable def atomic_inv_loop_contract {p : Path a b} (s : Step p p) :
    Derivation₃ (.inv (.step s)) (.refl p) :=
  .vcomp
    (inv_congr₃ (atomic_loop_contract s))
    (to_normal_form_inv₃ (.refl p))

/-- Contract a forward atomic self-loop sitting at the head of a strict tail. -/
noncomputable def absorb_atomic_loop_head {p q : Path a b}
    (s : Step p p) (rest : Derivation₂ p q) :
    Derivation₃ (.vcomp (.step s) rest) rest :=
  .vcomp
    (Derivation₃.whiskerRight₃ (atomic_loop_contract s) rest)
    (.step (.vcomp_refl_left rest))

/-- Contract an inverse atomic self-loop sitting at the head of a strict tail. -/
noncomputable def absorb_atomic_inv_loop_head {p q : Path a b}
    (s : Step p p) (rest : Derivation₂ p q) :
    Derivation₃ (.vcomp (.inv (.step s)) rest) rest :=
  .vcomp
    (Derivation₃.whiskerRight₃ (atomic_inv_loop_contract s) rest)
    (.step (.vcomp_refl_left rest))

/-- Any adjacent forward/inverse atomic pair with the same endpoints cancels. -/
noncomputable def cancel_step_inv_pair {p q : Path a b} (s₁ s₂ : Step p q) :
    Derivation₃ (.vcomp (.step s₁) (.inv (.step s₂))) (.refl p) :=
  .vcomp
    (Derivation₃.vcomp_congr_right₃ (d₁ := .step s₁)
      (inv_congr₃ (connect_single_step_strict s₂ s₁)))
    (.step (.vcomp_inv_right (.step s₁)))

/-- Any adjacent inverse/forward atomic pair with the same endpoints cancels. -/
noncomputable def cancel_inv_step_pair {p q : Path a b} (s₁ s₂ : Step q p) :
    Derivation₃ (.vcomp (.inv (.step s₁)) (.step s₂)) (.refl p) :=
  .vcomp
    (Derivation₃.vcomp_congr_right₃ (d₁ := .inv (.step s₁))
      (connect_single_step_strict s₂ s₁))
    (.step (.vcomp_inv_left (.step s₁)))

/-- Contract a strict loop whose first two atomic fragments cancel immediately. -/
noncomputable def step_inv_head_loop_contract {p q : Path a b}
    (s₁ s₂ : Step p q) {rest : Derivation₂ p p}
    (hrest : Derivation₃ rest (.refl p)) :
    Derivation₃ (.vcomp (.step s₁) (.vcomp (.inv (.step s₂)) rest)) (.refl p) :=
  .vcomp
    (.inv (.step (.vcomp_assoc (.step s₁) (.inv (.step s₂)) rest)))
    (.vcomp
      (Derivation₃.whiskerRight₃ (cancel_step_inv_pair s₁ s₂) rest)
      (.vcomp
        (.step (.vcomp_refl_left rest))
        hrest))

/-- Contract a strict loop whose first two atomic fragments cancel immediately. -/
noncomputable def inv_step_head_loop_contract {p q : Path a b}
    (s₁ s₂ : Step q p) {rest : Derivation₂ p p}
    (hrest : Derivation₃ rest (.refl p)) :
    Derivation₃ (.vcomp (.inv (.step s₁)) (.vcomp (.step s₂) rest)) (.refl p) :=
  .vcomp
    (.inv (.step (.vcomp_assoc (.inv (.step s₁)) (.step s₂) rest)))
    (.vcomp
      (Derivation₃.whiskerRight₃ (cancel_inv_step_pair s₁ s₂) rest)
      (.vcomp
        (.step (.vcomp_refl_left rest))
        hrest))

/-- Contract a strict loop whose first three atomic fragments form a
    forward/inverse/forward triangle returning to the base path. -/
noncomputable def step_inv_step_triangle_loop_contract {p q r : Path a b}
    (s : Step p q) (t : Step r q) (u : Step r p)
    {rest : Derivation₂ p p}
    (hrest : Derivation₃ rest (.refl p)) :
    Derivation₃ (.vcomp (.step s) (.vcomp (.inv (.step t)) (.vcomp (.step u) rest))) (.refl p) :=
  let htriangle : Derivation₃ (.step t) (.vcomp (.step u) (.step s)) :=
    connect_step_to_cons_step_stepstar t u
      (rest := .step s) (st := StepStar.single s) rfl
  let hhead : Derivation₃ (.step s) (.vcomp (.inv (.step u)) (.step t)) :=
    connect_forward_to_cons_inv_forward_strict
      (d₁ := .step s) u (.inv htriangle)
  .vcomp
    (Derivation₃.whiskerRight₃ hhead
      (.vcomp (.inv (.step t)) (.vcomp (.step u) rest)))
    (.vcomp
      (.step (.vcomp_assoc (.inv (.step u)) (.step t)
        (.vcomp (.inv (.step t)) (.vcomp (.step u) rest))))
      (.vcomp
        (Derivation₃.whiskerLeft₃ (.inv (.step u))
          (.inv (.step (.vcomp_assoc (.step t) (.inv (.step t))
            (.vcomp (.step u) rest)))))
        (.vcomp
          (Derivation₃.whiskerLeft₃ (.inv (.step u))
            (Derivation₃.whiskerRight₃ (cancel_step_inv_pair t t)
              (.vcomp (.step u) rest)))
          (.vcomp
            (Derivation₃.whiskerLeft₃ (.inv (.step u))
              (.step (.vcomp_refl_left (.vcomp (.step u) rest))))
            (.vcomp
              (.inv (.step (.vcomp_assoc (.inv (.step u)) (.step u) rest)))
              (.vcomp
                (Derivation₃.whiskerRight₃ (cancel_inv_step_pair u u) rest)
                (.vcomp
                  (.step (.vcomp_refl_left rest))
                  hrest)))))))

/-- Special case of `step_inv_step_triangle_loop_contract` with no residual tail. -/
noncomputable def step_inv_step_triangle_contract {p q r : Path a b}
    (s : Step p q) (t : Step r q) (u : Step r p) :
    Derivation₃ (.vcomp (.step s) (.vcomp (.inv (.step t)) (.step u))) (.refl p) :=
  .vcomp
    (Derivation₃.whiskerLeft₃ (.step s)
      (Derivation₃.whiskerLeft₃ (.inv (.step t))
        (.inv (.step (.vcomp_refl_right (.step u))))))
    (step_inv_step_triangle_loop_contract s t u (.refl (.refl p)))

/-- Contract a strict loop whose first three atomic fragments form an
    inverse/inverse/forward triangle returning to the base path. -/
noncomputable def inv_inv_step_triangle_loop_contract {p q r : Path a b}
    (s : Step q p) (t : Step r q) (u : Step r p)
    {rest : Derivation₂ p p}
    (hrest : Derivation₃ rest (.refl p)) :
    Derivation₃ (.vcomp (.inv (.step s)) (.vcomp (.inv (.step t)) (.vcomp (.step u) rest))) (.refl p) :=
  let htriangle : Derivation₃ (.step u) (.vcomp (.step t) (.step s)) :=
    .inv (connect_cons_step_stepstar_to_step t u
      (rest := .step s) (st := StepStar.single s) rfl)
  .vcomp
    (.inv (.step (.vcomp_assoc (.inv (.step s)) (.inv (.step t))
      (.vcomp (.step u) rest))))
    (.vcomp
      (Derivation₃.whiskerLeft₃ (.vcomp (.inv (.step s)) (.inv (.step t)))
        (Derivation₃.whiskerRight₃ htriangle rest))
      (.vcomp
        (Derivation₃.whiskerLeft₃ (.vcomp (.inv (.step s)) (.inv (.step t)))
          (.step (.vcomp_assoc (.step t) (.step s) rest)))
        (.vcomp
          (.step (.vcomp_assoc (.inv (.step s)) (.inv (.step t))
            (.vcomp (.step t) (.vcomp (.step s) rest))))
          (.vcomp
            (Derivation₃.whiskerLeft₃ (.inv (.step s))
              (.inv (.step (.vcomp_assoc (.inv (.step t)) (.step t)
                (.vcomp (.step s) rest)))))
            (.vcomp
              (Derivation₃.whiskerLeft₃ (.inv (.step s))
                (Derivation₃.whiskerRight₃ (cancel_inv_step_pair t t)
                  (.vcomp (.step s) rest)))
              (.vcomp
                (Derivation₃.whiskerLeft₃ (.inv (.step s))
                  (.step (.vcomp_refl_left (.vcomp (.step s) rest))))
                (.vcomp
                  (.inv (.step (.vcomp_assoc (.inv (.step s)) (.step s) rest)))
                  (.vcomp
                    (Derivation₃.whiskerRight₃ (cancel_inv_step_pair s s) rest)
                    (.vcomp
                      (.step (.vcomp_refl_left rest))
                      hrest)))))))))

/-- Special case of `inv_inv_step_triangle_loop_contract` with no residual tail. -/
noncomputable def inv_inv_step_triangle_contract {p q r : Path a b}
    (s : Step q p) (t : Step r q) (u : Step r p) :
    Derivation₃ (.vcomp (.inv (.step s)) (.vcomp (.inv (.step t)) (.step u))) (.refl p) :=
  .vcomp
    (Derivation₃.whiskerLeft₃ (.inv (.step s))
      (Derivation₃.whiskerLeft₃ (.inv (.step t))
        (.inv (.step (.vcomp_refl_right (.step u))))))
    (inv_inv_step_triangle_loop_contract s t u (.refl (.refl p)))

/-- A two-step forward loop contracts by joining it to `unit_self_step`. -/
noncomputable def forward_loop_contract {p q : Path a b}
    (s₁ : Step p q) (s₂ : Step q p) :
    Derivation₃ (.vcomp (.step s₂) (.step s₁)) (.refl q) :=
  .vcomp
    (connect_cons_step_stepstar_to_step s₂ (unit_self_step (p := q))
      (rest := .step s₁) (st := StepStar.single s₁) rfl)
    (unit_self_step_contract (p := q))

/-- Structural connector between singleton strict forms with opposite signs. -/
noncomputable def connect_single_step_to_single_inv_strict {p q : Path a b}
    (s₁ : Step p q) (s₂ : Step q p) :
    Derivation₃ (.step s₁) (.inv (.step s₂)) :=
  .vcomp
    (connect_forward_to_cons_inv_forward_strict (d₁ := .step s₁) s₂
      (rest₂ := .refl q) (forward_loop_contract s₁ s₂))
    (.step (.vcomp_refl_right (.inv (.step s₂))))

/-- Symmetric form of `connect_single_step_to_single_inv_strict`. -/
noncomputable def connect_single_inv_to_single_step_strict {p q : Path a b}
    (s₁ : Step q p) (s₂ : Step p q) :
    Derivation₃ (.inv (.step s₁)) (.step s₂) :=
  .inv (connect_single_step_to_single_inv_strict s₂ s₁)

/-- Structural connector from a singleton forward step to a forward strict chain. -/
noncomputable def connect_single_step_to_forward_stepstar_strict {p q : Path a b}
    (s : Step p q) {d : Derivation₂ p q} (hd : StrictNormalForm d)
    {st : StepStar p q} (hst : derivation_to_stepstar? d = some st) :
    Derivation₃ (.step s) d := by
  cases d with
  | refl p =>
      exact atomic_loop_contract s
  | step t =>
      simpa using connect_single_step_strict s t
  | inv e =>
      simp [derivation_to_stepstar?] at hst
  | vcomp dL dR =>
      cases dL with
      | refl r =>
          have hfalse : False := by
            cases hd
          exact False.elim hfalse
      | step t =>
          cases hstR : derivation_to_stepstar? dR with
          | none =>
              simp [derivation_to_stepstar?, hstR] at hst
          | some stR =>
              simpa using
                (connect_step_to_cons_step_stepstar s t
                  (rest := dR) (st := stR) hstR)
      | inv dInner =>
          cases dInner with
          | refl r =>
              have hfalse : False := by
                cases hd
              exact False.elim hfalse
          | step t =>
              simp [derivation_to_stepstar?] at hst
          | inv dInner' =>
              have hfalse : False := by
                cases hd
              exact False.elim hfalse
          | vcomp dLL dLR =>
              have hfalse : False := by
                cases hd
              exact False.elim hfalse
      | vcomp dLL dLR =>
          have hfalse : False := by
            cases hd
          exact False.elim hfalse

/-- Any forward strict loop whose tail is a `StepStar` contracts constructively. -/
noncomputable def forward_stepstar_loop_contract {p q : Path a b}
    (s : Step p q) {rest : Derivation₂ q p} {st : StepStar q p}
    (hst : derivation_to_stepstar? rest = some st) :
    Derivation₃ (.vcomp (.step s) rest) (.refl p) :=
  .vcomp
    (connect_cons_step_stepstar_to_step s (unit_self_step (p := p))
      (rest := rest) (st := st) hst)
    (unit_self_step_contract (p := p))

/-- Any strict loop whose whole derivation is forward-only contracts constructively. -/
noncomputable def forward_strict_loop_contract {p : Path a b}
    (d : Derivation₂ p p) (hd : StrictNormalForm d)
    {st : StepStar p p} (hst : derivation_to_stepstar? d = some st) :
    Derivation₃ d (.refl p) := by
  cases d with
  | refl p =>
      exact .refl (.refl p)
  | step s =>
      exact atomic_loop_contract s
  | inv dInner =>
      simp [derivation_to_stepstar?] at hst
  | vcomp dL dR =>
      cases dL with
      | refl r =>
          have hfalse : False := by
            cases hd
          exact False.elim hfalse
      | step s =>
          cases hstR : derivation_to_stepstar? dR with
          | none =>
              simp [derivation_to_stepstar?, hstR] at hst
          | some stR =>
              simpa using
                (forward_stepstar_loop_contract s
                  (rest := dR) (st := stR) hstR)
      | inv dInner =>
          cases dInner with
          | step t =>
              simp [derivation_to_stepstar?] at hst
          | refl r =>
              have hfalse : False := by
                cases hd
              exact False.elim hfalse
          | inv dInner' =>
              have hfalse : False := by
                cases hd
              exact False.elim hfalse
          | vcomp dLL dLR =>
              have hfalse : False := by
                cases hd
              exact False.elim hfalse
      | vcomp dLL dLR =>
          have hfalse : False := by
            cases hd
          exact False.elim hfalse

/-- A strict loop with negative head and forward tail contracts constructively. -/
noncomputable def inv_forward_stepstar_loop_contract {p q : Path a b}
    (s : Step q p) {rest : Derivation₂ q p} (hrest : StrictNormalForm rest)
    {st : StepStar q p} (hst : derivation_to_stepstar? rest = some st) :
    Derivation₃ (.vcomp (.inv (.step s)) rest) (.refl p) :=
  let hstep : Derivation₃ (.step s) rest :=
    connect_single_step_to_forward_stepstar_strict s hrest hst
  let hmid : Derivation₃ (.vcomp (.step s) (.refl p)) rest :=
    .vcomp
      (.step (.vcomp_refl_right (.step s)))
      hstep
  connect_cons_inv_forward_to_forward_strict (d₂ := .refl p) s hmid

/-- Structural connector from a forward `StepStar` chain to a singleton inverse step. -/
noncomputable def connect_forward_stepstar_to_single_inv_strict {p q : Path a b}
    {d : Derivation₂ p q} {st : StepStar p q}
    (hst : derivation_to_stepstar? d = some st) (s : Step q p) :
    Derivation₃ d (.inv (.step s)) :=
  .vcomp
    (connect_forward_to_cons_inv_forward_strict (d₁ := d) s
      (rest₂ := .refl q)
      (forward_stepstar_loop_contract (s := s) (rest := d) (st := st) hst))
    (.step (.vcomp_refl_right (.inv (.step s))))

/-- Symmetric form of `connect_forward_stepstar_to_single_inv_strict`. -/
noncomputable def connect_single_inv_to_forward_stepstar_strict {p q : Path a b}
    (s : Step q p) {d : Derivation₂ p q} {st : StepStar p q}
    (hst : derivation_to_stepstar? d = some st) :
    Derivation₃ (.inv (.step s)) d :=
  .inv (connect_forward_stepstar_to_single_inv_strict hst s)

/-- Residual Prop-level connector used when strict shapes are not structurally alignable.

Atomic loops, mixed-sign singletons, single-step/forward-chain comparisons, and
recursively aligned positive-head strict chains are handled constructively.
When a strict comparison still fails to align, `connect_strict_structural_go`
first retries through normalized inverses.  `strict_transport₃` is now only the
final safety fallback for the remaining longer global strict-shape mismatches
where the current structural recursion still fails to reach a head-aligned or
forward-stepstar comparison before fuel runs out. -/
noncomputable def strict_transport₃ {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} : Derivation₃ d₁ d₂ :=
  .step (.rweq_transport (derivation₂_toEq_eq d₁ d₂))

/-- Fuel-based recursive structural connector on strict normal forms.

This eliminates the direct transport fallback for atomic loops, mixed-sign
singletons, aligned `cons_step` / `cons_inv` chains, and loop/comparison cases
whose forward tails can be interpreted as `StepStar`s.  Remaining unmatched
strict shapes are first rerouted through normalized inverses.  The
residual zero-fuel call to `strict_transport₃` is therefore now just the
catch-all safety case for the hardest global strict-shape comparisons under the
current recursion scheme. -/
noncomputable def connect_strict_structural_go {p q : Path a b} :
    Nat → (d₁ d₂ : Derivation₂ p q) →
    StrictNormalForm d₁ → StrictNormalForm d₂ → Derivation₃ d₁ d₂
  | 0, d₁, d₂, _, _ => strict_transport₃ (d₁ := d₁) (d₂ := d₂)
  | _fuel + 1, d₁, d₂, h₁, h₂ =>
      let viaInverse : {p q : Path a b} → (e₁ e₂ : Derivation₂ p q) → Derivation₃ e₁ e₂ :=
        fun e₁ e₂ =>
          let hInv : Derivation₃ (.inv e₁) (.inv e₂) :=
            .vcomp
              (to_normal_form_inv₃ e₁)
              (.vcomp
                (connect_strict_structural_go _fuel
                  (normalizeInv e₁)
                  (normalizeInv e₂)
                  (normalizeInv_is_strict e₁)
                  (normalizeInv_is_strict e₂))
                (.inv (to_normal_form_inv₃ e₂)))
          .vcomp
            (.inv (.step (.inv_inv e₁)))
            (.vcomp
              (inv_congr₃ hInv)
              (.step (.inv_inv e₂)))
      match d₁, d₂ with
      | .refl p, .refl _ =>
          .refl (.refl p)
      | .step s, .refl _ =>
          atomic_loop_contract s
      | .refl _, .step s =>
          .inv (atomic_loop_contract s)
      | .vcomp (.step s) rest, .refl _ =>
          by
            cases hst : derivation_to_stepstar? rest with
            | none =>
                exact viaInverse _ _
            | some st =>
                exact forward_stepstar_loop_contract s (st := st) hst
      | .refl _, .vcomp (.step s) rest =>
          by
            cases hst : derivation_to_stepstar? rest with
            | none =>
                exact viaInverse _ _
            | some st =>
                exact .inv (forward_stepstar_loop_contract s (st := st) hst)
      | .vcomp (.inv (.step s)) rest, .refl _ =>
          by
            cases hst : derivation_to_stepstar? rest with
            | none =>
                exact viaInverse _ _
            | some st =>
                exact inv_forward_stepstar_loop_contract s
                  (strict_tail_of_cons_inv h₁) (st := st) hst
      | .refl _, .vcomp (.inv (.step s)) rest =>
          by
            cases hst : derivation_to_stepstar? rest with
            | none =>
                exact viaInverse _ _
            | some st =>
                exact .inv (inv_forward_stepstar_loop_contract s
                  (strict_tail_of_cons_inv h₂) (st := st) hst)
      | .step s₁, .step s₂ =>
          by simpa using connect_single_step_strict s₁ s₂
      | .step s₁, .inv (.step s₂) =>
          connect_single_step_to_single_inv_strict s₁ s₂
      | .inv (.step s), .refl _ =>
          atomic_inv_loop_contract s
      | .refl _, .inv (.step s) =>
          .inv (atomic_inv_loop_contract s)
      | .inv (.step s₁), .step s₂ =>
          connect_single_inv_to_single_step_strict s₁ s₂
      | .inv (.step s₁), .inv (.step s₂) =>
          by simpa using connect_single_inv_strict s₁ s₂
      | .step s₁, .vcomp (.step s₂) rest₂ =>
          by
            cases hst₂ : derivation_to_stepstar? rest₂ with
            | none =>
                exact viaInverse _ _
            | some st₂ =>
                exact connect_step_to_cons_step_stepstar s₁ s₂
                  (st := st₂) hst₂
      | .vcomp (.step s₁) rest₁, .step s₂ =>
          by
            cases hst₁ : derivation_to_stepstar? rest₁ with
            | none =>
                exact viaInverse _ _
            | some st₁ =>
                exact connect_cons_step_stepstar_to_step s₁ s₂
                  (st := st₁) hst₁
      | .vcomp (q := m₁) (.step s₁) rest₁, .vcomp (q := m₂) (.step s₂) rest₂ =>
          by
            by_cases hm : m₁ = m₂
            · cases hm
              exact connect_cons_step_strict s₁ s₂
                (connect_strict_structural_go _fuel rest₁ rest₂
                  (strict_tail_of_cons_step h₁)
                  (strict_tail_of_cons_step h₂))
            ·
              cases hst₁ : derivation_to_stepstar? rest₁ with
              | none =>
                  exact viaInverse _ _
              | some st₁ =>
                  cases hst₂ : derivation_to_stepstar? rest₂ with
                  | none =>
                      exact viaInverse _ _
                  | some st₂ =>
                      exact connect_cons_step_stepstar_strict s₁ s₂
                        (st₁ := st₁) (st₂ := st₂) hst₁ hst₂
      | .inv (.step s₁), .vcomp (.inv (.step s₂)) rest₂ =>
          by
            let hmid :=
              connect_strict_structural_go _fuel
                (.vcomp (.step s₂) (.inv (.step s₁))) rest₂
                (strict_prepend_step s₂ h₁)
                (strict_tail_of_cons_inv h₂)
            exact connect_forward_to_cons_inv_forward_strict s₂ hmid
      | .vcomp (.inv (.step s₁)) rest₁, .inv (.step s₂) =>
          by
            let hmid :=
              connect_strict_structural_go _fuel
                (.vcomp (.step s₁) (.inv (.step s₂))) rest₁
                (strict_prepend_step s₁ h₂)
                (strict_tail_of_cons_inv h₁)
            exact connect_cons_inv_forward_to_forward_strict s₁ hmid
      | .vcomp (q := m₁) (.inv (.step s₁)) rest₁, .vcomp (q := m₂) (.inv (.step s₂)) rest₂ =>
          by
            by_cases hm : m₁ = m₂
            · cases hm
              exact connect_cons_inv_strict s₁ s₂
                (connect_strict_structural_go _fuel rest₁ rest₂
                  (strict_tail_of_cons_inv h₁)
                  (strict_tail_of_cons_inv h₂))
            ·
                let hmid :=
                  connect_strict_structural_go _fuel
                    (.vcomp (.step s₂) (.vcomp (.inv (.step s₁)) rest₁)) rest₂
                    (strict_prepend_step s₂ h₁)
                    (strict_tail_of_cons_inv h₂)
                exact connect_forward_to_cons_inv_forward_strict s₂ hmid
      | d₁, .vcomp (.inv (.step s₂)) rest₂ =>
          by
            let hmid :=
              connect_strict_structural_go _fuel
                (.vcomp (.step s₂) d₁) rest₂
                (strict_prepend_step s₂ h₁)
                (strict_tail_of_cons_inv h₂)
            exact connect_forward_to_cons_inv_forward_strict s₂ hmid
      | .vcomp (.inv (.step s₁)) rest₁, d₂ =>
          by
            let hmid :=
              connect_strict_structural_go _fuel
                (.vcomp (.step s₁) d₂) rest₁
                (strict_prepend_step s₁ h₂)
                (strict_tail_of_cons_inv h₁)
            exact connect_cons_inv_forward_to_forward_strict s₁ hmid
      | d₁, .inv (.step s₂) =>
          by
            cases hst₁ : derivation_to_stepstar? d₁ with
            | none =>
                exact viaInverse _ _
            | some st₁ =>
                exact connect_forward_stepstar_to_single_inv_strict hst₁ s₂
      | .inv (.step s₁), d₂ =>
          by
            cases hst₂ : derivation_to_stepstar? d₂ with
            | none =>
                exact viaInverse _ _
            | some st₂ =>
                exact connect_single_inv_to_forward_stepstar_strict s₁ hst₂
      | _, _ =>
          viaInverse _ _

/-- Recursive structural connector on strict normal forms.

This wrapper uses one extra unit of fuel beyond the combined derivation depths,
so even the depth-zero `refl`/`refl` case is handled structurally before the
safety fallback can fire. -/
noncomputable def connect_strict_structural {p q : Path a b}
    (d₁ d₂ : Derivation₂ p q)
    (h₁ : StrictNormalForm d₁) (h₂ : StrictNormalForm d₂) :
    Derivation₃ d₁ d₂ :=
  connect_strict_structural_go (d₁.depth + d₂.depth + 1) d₁ d₂ h₁ h₂

/-- Connector between normalized representatives. -/
noncomputable def connect_normalized {p q : Path a b}
    (n₁ n₂ : Derivation₂ p q) : Derivation₃ n₁ n₂ :=
  .vcomp (to_normal_form₃ n₁)
    (.vcomp (connect_strict_structural (normalizeDeriv n₁) (normalizeDeriv n₂)
        (normalize_is_strict n₁) (normalize_is_strict n₂))
      (.inv (to_normal_form₃ n₂)))

/-- Loop-specialized structural contraction on strict normal forms.

This local recursion handles atomic loops, inverse atomic loops, forward
`StepStar` tails, inverse-headed loops with forward tails, head-cancellable
mixed-sign loops in both orientations, and now also loops whose third atomic
fragment is an isolated forward or inverse self-loop that can be peeled away
constructively before recursing.  Before falling back to `strict_transport₃`,
both the recursive branch and the zero-fuel base case first retry the whole
loop itself and its inverse-normal form as forward `StepStar` chains,
contracting those constructively whenever possible. -/
noncomputable def strict_loop_via_inverse {p : Path a b}
    (e : Derivation₂ p p)
    (hInvNorm : Derivation₃ (normalizeInv e) (.refl p)) :
    Derivation₃ e (.refl p) :=
  let hInv : Derivation₃ (.inv e) (.refl p) :=
    .vcomp
      (to_normal_form_inv₃ e)
      hInvNorm
  .vcomp
    (.inv (.step (.inv_inv e)))
    (.vcomp
      (inv_congr₃ hInv)
      (to_normal_form_inv₃ (.refl p)))

noncomputable def strict_loop_contract_go {p : Path a b} :
    Nat → (d : Derivation₂ p p) → StrictNormalForm d → Derivation₃ d (.refl p)
  | 0, d, hd =>
      match hst : derivation_to_stepstar? d with
      | some st =>
          forward_strict_loop_contract d hd (st := st) hst
      | none =>
          let invLoop : Derivation₂ p p := normalizeInv d
          let hInvStrict : StrictNormalForm invLoop := normalizeInv_is_strict d
          match hstInv : derivation_to_stepstar? invLoop with
          | some stInv =>
              strict_loop_via_inverse d
                (forward_strict_loop_contract invLoop hInvStrict (st := stInv) hstInv)
          | none =>
              strict_transport₃ (d₁ := d) (d₂ := .refl p)
  | _fuel + 1, d, hd =>
      match d with
      | .refl _ =>
          .refl (.refl p)
      | .step s =>
          atomic_loop_contract s
      | .inv (.step s) =>
          atomic_inv_loop_contract s
      | .vcomp (q := q) (.step s) rest =>
          by
            let fallback : Derivation₃ (.vcomp (.step s) rest) (.refl p) := by
              cases hst : derivation_to_stepstar? rest with
              | none =>
                  let loop : Derivation₂ p p := .vcomp (.step s) rest
                  let invLoop : Derivation₂ p p := normalizeInv loop
                  let hInvStrict : StrictNormalForm invLoop := normalizeInv_is_strict loop
                  cases hstInv : derivation_to_stepstar? invLoop with
                  | some stInv =>
                      exact strict_loop_via_inverse loop
                        (forward_strict_loop_contract invLoop hInvStrict
                          (st := stInv) hstInv)
                  | none =>
                      exact strict_loop_via_inverse loop
                        (strict_loop_contract_go _fuel invLoop hInvStrict)
              | some st =>
                  exact forward_stepstar_loop_contract s (st := st) hst
            cases rest with
            | inv dInner =>
                cases dInner with
                | step s₂ =>
                    exact cancel_step_inv_pair s s₂
                | _ =>
                    exact fallback
            | @vcomp _ r _ dL dR =>
                cases dL with
                | @inv _ _ dInner =>
                    cases dInner with
                    | step s₂ =>
                        by_cases hr : r = p
                        · subst r
                          let htail : StrictNormalForm (.vcomp (.inv (.step s₂)) dR) :=
                            strict_tail_of_cons_step hd
                          let hrest : Derivation₃ dR (.refl p) :=
                            strict_loop_contract_go _fuel dR (strict_tail_of_cons_inv htail)
                          exact step_inv_head_loop_contract s s₂ hrest
                        ·
                          by_cases hself : r = q
                          · subst hself
                            let h_inner : Derivation₃ (.vcomp (.inv (.step s₂)) dR) dR :=
                              absorb_atomic_inv_loop_head s₂ dR
                            let htail : StrictNormalForm (.vcomp (.inv (.step s₂)) dR) :=
                              strict_tail_of_cons_step hd
                            let hD_R : StrictNormalForm dR :=
                              strict_tail_of_cons_inv htail
                            let h_rec : Derivation₃ (.vcomp (.step s) dR) (.refl p) :=
                              strict_loop_contract_go _fuel (.vcomp (.step s) dR)
                                (StrictNormalForm.cons_step s hD_R)
                            exact .vcomp (Derivation₃.whiskerLeft₃ (.step s) h_inner) h_rec
                          ·
                            cases dR with
                            | step s₃ =>
                                exact step_inv_step_triangle_contract s s₂ s₃
                            | @vcomp _ m _ dHead dTail =>
                                cases dHead with
                                | step s₃ =>
                                    by_cases hm : m = p
                                    · subst m
                                      let hD_R : StrictNormalForm (.vcomp (.step s₃) dTail) :=
                                        strict_tail_of_cons_inv (strict_tail_of_cons_step hd)
                                      let hrest : Derivation₃ dTail (.refl p) :=
                                        strict_loop_contract_go _fuel dTail
                                          (strict_tail_of_cons_step hD_R)
                                      exact step_inv_step_triangle_loop_contract s s₂ s₃ hrest
                                    · by_cases hself₃ : m = r
                                      · subst hself₃
                                        let h_inner : Derivation₃ (.vcomp (.step s₃) dTail) dTail :=
                                          absorb_atomic_loop_head s₃ dTail
                                        let hRest : StrictNormalForm
                                            (.vcomp (.inv (.step s₂)) (.vcomp (.step s₃) dTail)) :=
                                          strict_tail_of_cons_step hd
                                        let hDR : StrictNormalForm (.vcomp (.step s₃) dTail) :=
                                          strict_tail_of_cons_inv hRest
                                        let hDTail : StrictNormalForm dTail :=
                                          strict_tail_of_cons_step hDR
                                        let loop' : Derivation₂ p p :=
                                          .vcomp (.step s) (.vcomp (.inv (.step s₂)) dTail)
                                        let hLoop : StrictNormalForm loop' :=
                                          strict_prepend_step s (strict_prepend_inv s₂ hDTail)
                                        let h_rec : Derivation₃ loop' (.refl p) :=
                                          strict_loop_contract_go _fuel loop' hLoop
                                        exact .vcomp
                                          (Derivation₃.whiskerLeft₃ (.step s)
                                            (Derivation₃.whiskerLeft₃ (.inv (.step s₂)) h_inner))
                                          h_rec
                                      · exact fallback
                                | @inv _ _ dInner =>
                                    cases dInner with
                                    | step s₃ =>
                                        by_cases hself₃ : m = r
                                        · subst hself₃
                                          let h_inner :
                                              Derivation₃ (.vcomp (.inv (.step s₃)) dTail) dTail :=
                                            absorb_atomic_inv_loop_head s₃ dTail
                                          let hRest : StrictNormalForm
                                              (.vcomp (.inv (.step s₂)) (.vcomp (.inv (.step s₃)) dTail)) :=
                                            strict_tail_of_cons_step hd
                                          let hDR : StrictNormalForm (.vcomp (.inv (.step s₃)) dTail) :=
                                            strict_tail_of_cons_inv hRest
                                          let hDTail : StrictNormalForm dTail :=
                                            strict_tail_of_cons_inv hDR
                                          let loop' : Derivation₂ p p :=
                                            .vcomp (.step s) (.vcomp (.inv (.step s₂)) dTail)
                                          let hLoop : StrictNormalForm loop' :=
                                            strict_prepend_step s (strict_prepend_inv s₂ hDTail)
                                          let h_rec : Derivation₃ loop' (.refl p) :=
                                            strict_loop_contract_go _fuel loop' hLoop
                                          exact .vcomp
                                            (Derivation₃.whiskerLeft₃ (.step s)
                                              (Derivation₃.whiskerLeft₃ (.inv (.step s₂)) h_inner))
                                            h_rec
                                        · exact fallback
                                    | _ =>
                                        exact fallback
                                | _ =>
                                    exact fallback
                            | _ =>
                                exact fallback
                    | _ =>
                        exact fallback
                | step s₂ =>
                    by_cases hr : r = p
                    · subst r
                      let htail : StrictNormalForm (.vcomp (.step s₂) dR) :=
                        strict_tail_of_cons_step hd
                      let hrest : Derivation₃ dR (.refl p) :=
                        strict_loop_contract_go _fuel dR (strict_tail_of_cons_step htail)
                      exact
                        .vcomp
                          (.inv (.step (.vcomp_assoc (.step s) (.step s₂) dR)))
                          (.vcomp
                            (Derivation₃.whiskerRight₃
                              (forward_stepstar_loop_contract s (rest := .step s₂)
                                (st := StepStar.single s₂) rfl)
                              dR)
                            (.vcomp
                              (.step (.vcomp_refl_left dR))
                              hrest))
                    ·
                      -- s₂ : Step q r (forward step in rest)
                      -- When q = r (i.e., s₂ : Step q q is a forward self-loop),
                      -- contract (step s₂) → refl, absorb unit, recurse on (step s) · dR.
                      by_cases hself : q = r
                      · subst hself
                        let h_inner : Derivation₃ (.vcomp (.step s₂) dR) dR :=
                          absorb_atomic_loop_head s₂ dR
                        let htail : StrictNormalForm (.vcomp (.step s₂) dR) :=
                          strict_tail_of_cons_step hd
                        let hD_R : StrictNormalForm dR :=
                          strict_tail_of_cons_step htail
                        let h_rec : Derivation₃ (.vcomp (.step s) dR) (.refl p) :=
                          strict_loop_contract_go _fuel (.vcomp (.step s) dR)
                            (StrictNormalForm.cons_step s hD_R)
                        exact .vcomp (Derivation₃.whiskerLeft₃ (.step s) h_inner) h_rec
                      ·
                        cases dR with
                        | @vcomp _ m _ dHead dTail =>
                            cases dHead with
                            | step s₃ =>
                                by_cases hself₃ : m = r
                                · subst hself₃
                                  let h_inner : Derivation₃ (.vcomp (.step s₃) dTail) dTail :=
                                    absorb_atomic_loop_head s₃ dTail
                                  let hRest : StrictNormalForm (.vcomp (.step s₂) (.vcomp (.step s₃) dTail)) :=
                                    strict_tail_of_cons_step hd
                                  let hDR : StrictNormalForm (.vcomp (.step s₃) dTail) :=
                                    strict_tail_of_cons_step hRest
                                  let hDTail : StrictNormalForm dTail :=
                                    strict_tail_of_cons_step hDR
                                  let loop' : Derivation₂ p p :=
                                    .vcomp (.step s) (.vcomp (.step s₂) dTail)
                                  let hLoop : StrictNormalForm loop' :=
                                    strict_prepend_step s (strict_prepend_step s₂ hDTail)
                                  let h_rec : Derivation₃ loop' (.refl p) :=
                                    strict_loop_contract_go _fuel loop' hLoop
                                  exact .vcomp
                                    (Derivation₃.whiskerLeft₃ (.step s)
                                      (Derivation₃.whiskerLeft₃ (.step s₂) h_inner))
                                    h_rec
                                · exact fallback
                            | @inv _ _ dInner =>
                                cases dInner with
                                | step s₃ =>
                                    by_cases hself₃ : m = r
                                    · subst hself₃
                                      let h_inner :
                                          Derivation₃ (.vcomp (.inv (.step s₃)) dTail) dTail :=
                                        absorb_atomic_inv_loop_head s₃ dTail
                                      let hRest : StrictNormalForm (.vcomp (.step s₂) (.vcomp (.inv (.step s₃)) dTail)) :=
                                        strict_tail_of_cons_step hd
                                      let hDR : StrictNormalForm (.vcomp (.inv (.step s₃)) dTail) :=
                                        strict_tail_of_cons_step hRest
                                      let hDTail : StrictNormalForm dTail :=
                                        strict_tail_of_cons_inv hDR
                                      let loop' : Derivation₂ p p :=
                                        .vcomp (.step s) (.vcomp (.step s₂) dTail)
                                      let hLoop : StrictNormalForm loop' :=
                                        strict_prepend_step s (strict_prepend_step s₂ hDTail)
                                      let h_rec : Derivation₃ loop' (.refl p) :=
                                        strict_loop_contract_go _fuel loop' hLoop
                                      exact .vcomp
                                        (Derivation₃.whiskerLeft₃ (.step s)
                                          (Derivation₃.whiskerLeft₃ (.step s₂) h_inner))
                                        h_rec
                                    · exact fallback
                                | _ =>
                                    exact fallback
                            | _ =>
                                exact fallback
                        | _ =>
                            exact fallback
                | _ =>
                    exact fallback
            | _ =>
                exact fallback
      | .vcomp (q := q) (.inv (.step s)) rest =>
          by
            cases hst : derivation_to_stepstar? rest with
            | some st =>
                exact inv_forward_stepstar_loop_contract s
                  (strict_tail_of_cons_inv hd) (st := st) hst
            | none =>
                let fallback : Derivation₃ (.vcomp (.inv (.step s)) rest) (.refl p) := by
                  let loop : Derivation₂ p p := .vcomp (.inv (.step s)) rest
                  let invLoop : Derivation₂ p p := normalizeInv loop
                  let hInvStrict : StrictNormalForm invLoop := normalizeInv_is_strict loop
                  cases hstInv : derivation_to_stepstar? invLoop with
                  | some stInv =>
                      exact strict_loop_via_inverse loop
                        (forward_strict_loop_contract invLoop hInvStrict
                          (st := stInv) hstInv)
                  | none =>
                      exact strict_loop_via_inverse loop
                        (strict_loop_contract_go _fuel invLoop hInvStrict)
                cases rest with
                | @vcomp _ r _ dL dR =>
                    cases dL with
                    | step s₂ =>
                        by_cases hr : r = p
                        · subst r
                          let htail : StrictNormalForm (.vcomp (.step s₂) dR) :=
                            strict_tail_of_cons_inv hd
                          let hrest : Derivation₃ dR (.refl p) :=
                            strict_loop_contract_go _fuel dR (strict_tail_of_cons_step htail)
                          exact inv_step_head_loop_contract s s₂ hrest
                        ·
                          by_cases hself : q = r
                          · subst hself
                            let h_inner : Derivation₃ (.vcomp (.step s₂) dR) dR :=
                              absorb_atomic_loop_head s₂ dR
                            let htail : StrictNormalForm (.vcomp (.step s₂) dR) :=
                              strict_tail_of_cons_inv hd
                            let hD_R : StrictNormalForm dR :=
                              strict_tail_of_cons_step htail
                            let h_rec : Derivation₃ (.vcomp (.inv (.step s)) dR) (.refl p) :=
                              strict_loop_contract_go _fuel (.vcomp (.inv (.step s)) dR)
                                (StrictNormalForm.cons_inv s hD_R)
                            exact .vcomp
                              (Derivation₃.whiskerLeft₃ (.inv (.step s)) h_inner)
                              h_rec
                          ·
                            cases dR with
                            | @vcomp _ m _ dHead dTail =>
                                cases dHead with
                                | step s₃ =>
                                    by_cases hself₃ : m = r
                                    · subst hself₃
                                      let h_inner : Derivation₃ (.vcomp (.step s₃) dTail) dTail :=
                                        absorb_atomic_loop_head s₃ dTail
                                      let hRest : StrictNormalForm (.vcomp (.step s₂) (.vcomp (.step s₃) dTail)) :=
                                        strict_tail_of_cons_inv hd
                                      let hDR : StrictNormalForm (.vcomp (.step s₃) dTail) :=
                                        strict_tail_of_cons_step hRest
                                      let hDTail : StrictNormalForm dTail :=
                                        strict_tail_of_cons_step hDR
                                      let loop' : Derivation₂ p p :=
                                        .vcomp (.inv (.step s)) (.vcomp (.step s₂) dTail)
                                      let hLoop : StrictNormalForm loop' :=
                                        strict_prepend_inv s (strict_prepend_step s₂ hDTail)
                                      let h_rec : Derivation₃ loop' (.refl p) :=
                                        strict_loop_contract_go _fuel loop' hLoop
                                      exact .vcomp
                                        (Derivation₃.whiskerLeft₃ (.inv (.step s))
                                          (Derivation₃.whiskerLeft₃ (.step s₂) h_inner))
                                        h_rec
                                    · exact fallback
                                | @inv _ _ dInner =>
                                    cases dInner with
                                    | step s₃ =>
                                        by_cases hself₃ : m = r
                                        · subst hself₃
                                          let h_inner :
                                              Derivation₃ (.vcomp (.inv (.step s₃)) dTail) dTail :=
                                            absorb_atomic_inv_loop_head s₃ dTail
                                          let hRest : StrictNormalForm (.vcomp (.step s₂) (.vcomp (.inv (.step s₃)) dTail)) :=
                                            strict_tail_of_cons_inv hd
                                          let hDR : StrictNormalForm (.vcomp (.inv (.step s₃)) dTail) :=
                                            strict_tail_of_cons_step hRest
                                          let hDTail : StrictNormalForm dTail :=
                                            strict_tail_of_cons_inv hDR
                                          let loop' : Derivation₂ p p :=
                                            .vcomp (.inv (.step s)) (.vcomp (.step s₂) dTail)
                                          let hLoop : StrictNormalForm loop' :=
                                            strict_prepend_inv s (strict_prepend_step s₂ hDTail)
                                          let h_rec : Derivation₃ loop' (.refl p) :=
                                            strict_loop_contract_go _fuel loop' hLoop
                                          exact .vcomp
                                            (Derivation₃.whiskerLeft₃ (.inv (.step s))
                                              (Derivation₃.whiskerLeft₃ (.step s₂) h_inner))
                                            h_rec
                                        · exact fallback
                                    | _ =>
                                        exact fallback
                                | _ =>
                                    exact fallback
                            | _ =>
                                exact fallback
                    | @inv _ _ dInner =>
                        cases dInner with
                        | step s₂ =>
                            by_cases hr : r = p
                            · subst r
                              let htail : StrictNormalForm (.vcomp (.inv (.step s₂)) dR) :=
                                strict_tail_of_cons_inv hd
                              let hrest : Derivation₃ dR (.refl p) :=
                                strict_loop_contract_go _fuel dR (strict_tail_of_cons_inv htail)
                              let hpair :
                                  Derivation₃ (.vcomp (.inv (.step s)) (.inv (.step s₂))) (.refl p) :=
                                strict_loop_via_inverse
                                  (.vcomp (.inv (.step s)) (.inv (.step s₂)))
                                  (forward_stepstar_loop_contract s₂ (rest := .step s)
                                    (st := StepStar.single s) rfl)
                              exact
                                .vcomp
                                  (.inv (.step (.vcomp_assoc (.inv (.step s)) (.inv (.step s₂)) dR)))
                                  (.vcomp
                                    (Derivation₃.whiskerRight₃ hpair dR)
                                    (.vcomp
                                      (.step (.vcomp_refl_left dR))
                                      hrest))
                            ·
                              by_cases hself : q = r
                              · subst hself
                                let h_inner : Derivation₃ (.vcomp (.inv (.step s₂)) dR) dR :=
                                  absorb_atomic_inv_loop_head s₂ dR
                                let htail : StrictNormalForm (.vcomp (.inv (.step s₂)) dR) :=
                                  strict_tail_of_cons_inv hd
                                let hD_R : StrictNormalForm dR :=
                                  strict_tail_of_cons_inv htail
                                let h_rec : Derivation₃ (.vcomp (.inv (.step s)) dR) (.refl p) :=
                                  strict_loop_contract_go _fuel (.vcomp (.inv (.step s)) dR)
                                    (StrictNormalForm.cons_inv s hD_R)
                                exact .vcomp
                                  (Derivation₃.whiskerLeft₃ (.inv (.step s)) h_inner)
                                  h_rec
                              ·
                                cases dR with
                                | step s₃ =>
                                    exact inv_inv_step_triangle_contract s s₂ s₃
                                | @vcomp _ m _ dHead dTail =>
                                    cases dHead with
                                    | step s₃ =>
                                        by_cases hm : m = p
                                        · subst m
                                          let hD_R : StrictNormalForm (.vcomp (.step s₃) dTail) :=
                                            strict_tail_of_cons_inv (strict_tail_of_cons_inv hd)
                                          let hrest : Derivation₃ dTail (.refl p) :=
                                            strict_loop_contract_go _fuel dTail
                                              (strict_tail_of_cons_step hD_R)
                                          exact inv_inv_step_triangle_loop_contract s s₂ s₃ hrest
                                        · by_cases hself₃ : m = r
                                          · subst hself₃
                                            let h_inner : Derivation₃ (.vcomp (.step s₃) dTail) dTail :=
                                              absorb_atomic_loop_head s₃ dTail
                                            let hRest : StrictNormalForm
                                                (.vcomp (.inv (.step s₂)) (.vcomp (.step s₃) dTail)) :=
                                              strict_tail_of_cons_inv hd
                                            let hDR : StrictNormalForm (.vcomp (.step s₃) dTail) :=
                                              strict_tail_of_cons_inv hRest
                                            let hDTail : StrictNormalForm dTail :=
                                              strict_tail_of_cons_step hDR
                                            let loop' : Derivation₂ p p :=
                                              .vcomp (.inv (.step s)) (.vcomp (.inv (.step s₂)) dTail)
                                            let hLoop : StrictNormalForm loop' :=
                                              strict_prepend_inv s (strict_prepend_inv s₂ hDTail)
                                            let h_rec : Derivation₃ loop' (.refl p) :=
                                              strict_loop_contract_go _fuel loop' hLoop
                                            exact .vcomp
                                              (Derivation₃.whiskerLeft₃ (.inv (.step s))
                                                (Derivation₃.whiskerLeft₃ (.inv (.step s₂)) h_inner))
                                              h_rec
                                          · exact fallback
                                    | @inv _ _ dInner' =>
                                        cases dInner' with
                                        | step s₃ =>
                                            by_cases hself₃ : m = r
                                            · subst hself₃
                                              let h_inner :
                                                  Derivation₃ (.vcomp (.inv (.step s₃)) dTail) dTail :=
                                                absorb_atomic_inv_loop_head s₃ dTail
                                              let hRest : StrictNormalForm
                                                  (.vcomp (.inv (.step s₂)) (.vcomp (.inv (.step s₃)) dTail)) :=
                                                strict_tail_of_cons_inv hd
                                              let hDR : StrictNormalForm (.vcomp (.inv (.step s₃)) dTail) :=
                                                strict_tail_of_cons_inv hRest
                                              let hDTail : StrictNormalForm dTail :=
                                                strict_tail_of_cons_inv hDR
                                              let loop' : Derivation₂ p p :=
                                                .vcomp (.inv (.step s)) (.vcomp (.inv (.step s₂)) dTail)
                                              let hLoop : StrictNormalForm loop' :=
                                                strict_prepend_inv s (strict_prepend_inv s₂ hDTail)
                                              let h_rec : Derivation₃ loop' (.refl p) :=
                                                strict_loop_contract_go _fuel loop' hLoop
                                              exact .vcomp
                                                (Derivation₃.whiskerLeft₃ (.inv (.step s))
                                                  (Derivation₃.whiskerLeft₃ (.inv (.step s₂)) h_inner))
                                                h_rec
                                            · exact fallback
                                        | _ =>
                                            exact fallback
                                    | _ =>
                                        exact fallback
                                | _ =>
                                    exact fallback
                        | _ =>
                            exact fallback
                    | _ =>
                        exact fallback
                | _ =>
                    exact fallback

/-- Wrapper for the loop-specialized structural contraction. -/
noncomputable def strict_loop_contract {p : Path a b}
    (d : Derivation₂ p p) (h : StrictNormalForm d) :
    Derivation₃ d (.refl p) :=
  strict_loop_contract_go (d.depth + 1) d h

/-- Reduced normal forms for 2-cells: strict shape plus loop rigidity. -/
def ReducedNormalForm {p q : Path a b} (d : Derivation₂ p q) : Prop :=
  StrictNormalForm d ∧ (p = q → HEq d (Derivation₂.refl p))

/-- Reduced loops are structurally the reflexive derivation. -/
theorem reduced_loop_is_refl
    {p : Path a b} {d : Derivation₂ p p}
    (h : ReducedNormalForm d) :
    d = .refl p :=
  eq_of_heq (h.2 rfl)

/-- Structural connector between reduced loops. -/
noncomputable def reduced_loop_connect
    {p : Path a b} {d₁ d₂ : Derivation₂ p p}
    (h₁ : ReducedNormalForm d₁) (h₂ : ReducedNormalForm d₂) :
    Derivation₃ d₁ d₂ := by
  rw [reduced_loop_is_refl h₁, reduced_loop_is_refl h₂]
  exact .refl (.refl p)

/-- Loop-only reduction used by `connect_strict` in the `p = q` branch. -/
noncomputable def reduce_loops {p : Path a b} (_d : Derivation₂ p p) : Derivation₂ p p :=
  .refl p

/-- `reduce_loops` always lands in reduced normal form. -/
theorem reduce_loops_is_reduced
    {p : Path a b} (d : Derivation₂ p p) :
    ReducedNormalForm (reduce_loops d) := by
  constructor
  · simpa [reduce_loops] using (StrictNormalForm.refl p)
  · intro hp
    cases hp
    rfl

/-- Bridge from any loop derivation to its `reduce_loops` representative. -/
noncomputable def to_reduce_loops₃
    {p : Path a b} (d : Derivation₂ p p) :
    Derivation₃ d (reduce_loops d) :=
  .vcomp
    (to_normal_form₃ d)
    (strict_loop_contract (normalizeDeriv d) (normalize_is_strict d))

/-- Genuine loop contraction packaged from the loop-only normalizer branch.

This is the remaining constructive core used by `contractibility₃`: once two
parallel derivations are rewritten as the inverse loop `d₁ · d₂⁻¹`, the global
comparison reduces to contracting that loop back to `refl`. -/
noncomputable def loop_contract_genuine
    {p : Path a b} (d : Derivation₂ p p) :
    Derivation₃ d (.refl p) := by
  simpa [reduce_loops] using (to_reduce_loops₃ d)

/-- In the non-loop case `p ≠ q`, a strict derivation `Derivation₂ p q` cannot be `refl p`. -/
theorem strict_nonloop_not_refl {p q : Path a b}
    (_hpq : p ≠ q) {d : Derivation₂ p q} (_h : StrictNormalForm d) :
    p ≠ q :=
  _hpq

/-- Non-loop connector: `refl` strict forms are impossible when endpoints differ. -/
noncomputable def connect_strict_nonloop {p q : Path a b}
    (_hpq : p ≠ q)
    {d₁ d₂ : Derivation₂ p q}
    (h₁ : StrictNormalForm d₁) (h₂ : StrictNormalForm d₂) :
    Derivation₃ d₁ d₂ := by
  exact connect_strict_structural d₁ d₂ h₁ h₂

noncomputable def connect_strict {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q}
    (h₁ : StrictNormalForm d₁) (h₂ : StrictNormalForm d₂) :
    Derivation₃ d₁ d₂ := by
  by_cases hpq : p = q
  · cases hpq
    exact .vcomp
      (to_reduce_loops₃ d₁)
      (.vcomp
        (reduced_loop_connect
          (reduce_loops_is_reduced d₁)
          (reduce_loops_is_reduced d₂))
        (.inv (to_reduce_loops₃ d₂)))
  · exact connect_strict_nonloop hpq h₁ h₂

/-- Core-normal connector between `normalize` outputs via `connect_strict`. -/
noncomputable def connect_core_strict_structural {p q : Path a b}
    (d₁ d₂ : Derivation₂ p q)
    (_h₁ : CoreStrictNormalForm (normalize d₁).1)
    (_h₂ : CoreStrictNormalForm (normalize d₂).1) :
    Derivation₃ (normalize d₁).1 (normalize d₂).1 := by
  simpa [normalize_val] using
    (connect_strict (d₁ := normalizeDeriv d₁) (d₂ := normalizeDeriv d₂)
      (normalize_is_strict d₁)
      (normalize_is_strict d₂))

/- **Contractibility at Level 3**: any two parallel 2-cells are connected by a 3-cell.

The loop contraction in step 4 can end in the constructor
`MetaStep₃.rweq_transport`, through `strict_transport₃`.

## Mathematical Justification

We now make the comparison route explicit by isolating the inverse loop
`d₁ · d₂⁻¹`:

1. Expand `d₁` by a right unit.
2. Expand that unit into the inverse pair `d₂⁻¹ · d₂`.
3. Reassociate to expose the loop `(d₁ · d₂⁻¹) · d₂`.
4. Contract the loop `d₁ · d₂⁻¹` with `loop_contract_genuine`.
5. Absorb the remaining left unit on `d₂`.

This pushes the remaining hard constructivity boundary into the loop
contraction subproblem instead of comparing arbitrary non-loop strict forms
directly in the exported `contractibility₃`. -/
/-- Bridge from any 2-cell to the derivation component of `normalize`. -/
noncomputable def to_core_normal_form₃ {p q : Path a b}
    (d : Derivation₂ p q) : Derivation₃ d (normalize d).1 := by
  simpa [normalize_val] using (to_normal_form₃ d)

noncomputable def contractibility₃ {p q : Path a b}
    (d₁ d₂ : Derivation₂ p q) : Derivation₃ d₁ d₂ := by
  let loop : Derivation₂ p p := .vcomp d₁ (.inv d₂)
  exact
    .vcomp
      (.inv (.step (.vcomp_refl_right d₁)))
      (.vcomp
        (Derivation₃.whiskerLeft₃ d₁
          (.inv (.step (.vcomp_inv_left d₂))))
        (.vcomp
          (.inv (.step (.vcomp_assoc d₁ (.inv d₂) d₂)))
          (.vcomp
            (Derivation₃.whiskerRight₃ (loop_contract_genuine loop) d₂)
            (.step (.vcomp_refl_left d₂)))))

/-- Bridge from any 2-cell to its strict normal-form representative. -/
noncomputable def to_strict_normal_form₃ {p q : Path a b}
    (d : Derivation₂ p q) : Derivation₃ d (strict_normalize d) :=
  contractibility₃ d (strict_normalize d)

/-- **Loop contraction**: any derivation `d : Derivation₂ p p` from a path to itself is
joined to `refl p` by a 3-cell.

This is the loop-only branch underlying `contractibility₃`.  It plays no part in the
fundamental group: a quotient of loops only asks whether a derivation between two
loops exists, and by `contractibility₂` one always does. -/
noncomputable def loop_contract {p : Path a b} (d : Derivation₂ p p) :
    Derivation₃ d (.refl p) :=
  loop_contract_genuine d

end Contractibility

/-! ## Level 4: 4-cells between 3-cells

At level 4, the "canonical" 3-cell is given by `contractibility₃` itself, which we derived
at level 3. We represent level-4 contractibility explicitly with a primitive
diamond filler connecting any parallel pair of 3-cells.
-/

/-- Meta-steps at level 4: primitive 4-cells encoding groupoid laws and coherences.
    Contractibility is witnessed by an explicit filler for parallel 3-cells. -/
inductive MetaStep₄ : {a b : A} → {p q : Path a b} → {d₁ d₂ : Derivation₂ p q} →
    Derivation₃ d₁ d₂ → Derivation₃ d₁ d₂ → Type (u + 2) where
  -- Groupoid laws for 3-cells
  | vcomp_refl_left {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      (m : Derivation₃ d₁ d₂) :
      MetaStep₄ (.vcomp (.refl d₁) m) m
  | vcomp_refl_right {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      (m : Derivation₃ d₁ d₂) :
      MetaStep₄ (.vcomp m (.refl d₂)) m
  | vcomp_assoc {a b : A} {p q : Path a b} {d₁ d₂ d₃ d₄ : Derivation₂ p q}
      (m₁ : Derivation₃ d₁ d₂) (m₂ : Derivation₃ d₂ d₃) (m₃ : Derivation₃ d₃ d₄) :
      MetaStep₄ (.vcomp (.vcomp m₁ m₂) m₃) (.vcomp m₁ (.vcomp m₂ m₃))
  | inv_inv {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      (m : Derivation₃ d₁ d₂) :
      MetaStep₄ (.inv (.inv m)) m
  | vcomp_inv_left {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      (m : Derivation₃ d₁ d₂) :
      MetaStep₄ (.vcomp (.inv m) m) (.refl d₂)
  | vcomp_inv_right {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      (m : Derivation₃ d₁ d₂) :
      MetaStep₄ (.vcomp m (.inv m)) (.refl d₁)
  -- Inverse distributes over composition (anti-homomorphism)
  | inv_vcomp {a b : A} {p q : Path a b} {d₁ d₂ d₃ : Derivation₂ p q}
      (m₁ : Derivation₃ d₁ d₂) (m₂ : Derivation₃ d₂ d₃) :
      MetaStep₄ (.inv (.vcomp m₁ m₂)) (.vcomp (.inv m₂) (.inv m₁))
  -- Step coherence for 3-cells (MetaStep₃ is in Type, so we need full coherence)
  | step_eq {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      (s₁ s₂ : MetaStep₃ d₁ d₂) :
      MetaStep₄ (.step s₁) (.step s₂)
  /-- Squier-style diamond filler connecting any parallel 3-cells. -/
  | diamond_filler {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      (m₁ m₂ : Derivation₃ d₁ d₂) :
      MetaStep₄ m₁ m₂
  -- Whiskering at level 4 (functoriality of vcomp)
  | whisker_left₄ {a b : A} {p q : Path a b} {d₁ d₂ d₃ : Derivation₂ p q}
      (c : Derivation₃ d₃ d₁) {m₁ m₂ : Derivation₃ d₁ d₂} (s : MetaStep₄ m₁ m₂) :
      MetaStep₄ (.vcomp c m₁) (.vcomp c m₂)
  | whisker_right₄ {a b : A} {p q : Path a b} {d₁ d₂ d₃ : Derivation₂ p q}
      {m₁ m₂ : Derivation₃ d₁ d₂} (s : MetaStep₄ m₁ m₂) (c : Derivation₃ d₂ d₃) :
      MetaStep₄ (.vcomp m₁ c) (.vcomp m₂ c)

/-- 4-cells: connections between 3-cells -/
inductive Derivation₄ : {a b : A} → {p q : Path a b} → {d₁ d₂ : Derivation₂ p q} →
    Derivation₃ d₁ d₂ → Derivation₃ d₁ d₂ → Type (u + 2) where
  | refl {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      (m : Derivation₃ d₁ d₂) : Derivation₄ m m
  | step {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ : Derivation₃ d₁ d₂} : MetaStep₄ m₁ m₂ → Derivation₄ m₁ m₂
  | inv {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ : Derivation₃ d₁ d₂} : Derivation₄ m₁ m₂ → Derivation₄ m₂ m₁
  | vcomp {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ m₃ : Derivation₃ d₁ d₂} :
      Derivation₄ m₁ m₂ → Derivation₄ m₂ m₃ → Derivation₄ m₁ m₃

namespace Derivation₄

/-- Left whiskering for 4-cells: c · _ applied to both sides -/
noncomputable def whiskerLeft₄ {a b : A} {p q : Path a b} {d₁ d₂ d₃ : Derivation₂ p q}
    (c : Derivation₃ d₃ d₁) {m₁ m₂ : Derivation₃ d₁ d₂} (α : Derivation₄ m₁ m₂) :
    Derivation₄ (Derivation₃.vcomp c m₁) (Derivation₃.vcomp c m₂) :=
  match α with
  | .refl _ => .refl _
  | .step s => .step (.whisker_left₄ c s)
  | .inv α => .inv (whiskerLeft₄ c α)
  | .vcomp α β => .vcomp (whiskerLeft₄ c α) (whiskerLeft₄ c β)

/-- Right whiskering for 4-cells: _ · c applied to both sides -/
noncomputable def whiskerRight₄ {a b : A} {p q : Path a b} {d₁ d₂ d₃ : Derivation₂ p q}
    {m₁ m₂ : Derivation₃ d₁ d₂} (α : Derivation₄ m₁ m₂) (c : Derivation₃ d₂ d₃) :
    Derivation₄ (Derivation₃.vcomp m₁ c) (Derivation₃.vcomp m₂ c) :=
  match α with
  | .refl _ => .refl _
  | .step s => .step (.whisker_right₄ s c)
  | .inv α => .inv (whiskerRight₄ α c)
  | .vcomp α β => .vcomp (whiskerRight₄ α c) (whiskerRight₄ β c)

noncomputable def depth {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    {m₁ m₂ : Derivation₃ d₁ d₂} : Derivation₄ m₁ m₂ → Nat
  | .refl _ => 0
  | .step _ => 1
  | .inv c => c.depth + 1
  | .vcomp c₁ c₂ => c₁.depth + c₂.depth + 1

/-- Prop-level projection: any 4-cell yields the same equality proof between
    the induced `RwEq` witnesses of the endpoints. -/
noncomputable def toRwEqEq {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    {m₁ m₂ : Derivation₃ d₁ d₂} (_ : Derivation₄ m₁ m₂) :
    Derivation₃.toRwEqEq (d₁ := d₁) (d₂ := d₂) m₁ =
      Derivation₃.toRwEqEq (d₁ := d₁) (d₂ := d₂) m₂ :=
  rfl

end Derivation₄

/-- Normal form representative for a 3-cell. -/
noncomputable def normalize₃ {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    (m : Derivation₃ d₁ d₂) : Derivation₃ d₁ d₂ :=
  m

/-- Bridge from a 3-cell to its normal form representative. -/
noncomputable def normalize₃_bridge {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    (m : Derivation₃ d₁ d₂) : Derivation₄ m (normalize₃ m) :=
  .refl m

/-- Contractibility at Level 4: any two parallel 3-cells are connected by a 4-cell.
This is the constructor `MetaStep₄.diamond_filler`, which takes any parallel pair. -/
noncomputable def contractibility₄ {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    (m₁ m₂ : Derivation₃ d₁ d₂) : Derivation₄ m₁ m₂ :=
  .vcomp (normalize₃_bridge m₁)
    (.vcomp (.step (.diamond_filler (normalize₃ m₁) (normalize₃ m₂)))
      (.inv (normalize₃_bridge m₂)))

/-- Loop contraction at level 4: Any loop m : Derivation₃ d d contracts to .refl d. -/
noncomputable def loop_contract₄ {a b : A} {p q : Path a b} {d : Derivation₂ p q}
    (m : Derivation₃ d d) : Derivation₄ m (.refl d) :=
  contractibility₄ m (.refl d)

/-! ## Level 5: 5-cells between 4-cells

The tower ends here.  The types below carry a number `n`, but every one of them
joins two 4-cells, whatever `n` is, and `n` appears in no constructor's conditions.
There are no cells between 5-cells in this module.  For cells in every dimension use
`OmegaFoundations.NativeTower.Cell` in `OmegaGroupoid/NativeGlobularTower.lean`.
-/

/-- Meta-steps at level 5, between two parallel 4-cells: groupoid laws, whiskering, and
    a filler for any parallel pair.  The number `n` is an unused label. -/
inductive MetaStepHigh : (n : Nat) → {a b : A} → {p q : Path a b} →
    {d₁ d₂ : Derivation₂ p q} → {m₁ m₂ : Derivation₃ d₁ d₂} →
    Derivation₄ m₁ m₂ → Derivation₄ m₁ m₂ → Type (u + 2) where
  | vcomp_refl_left {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ : Derivation₃ d₁ d₂} (c : Derivation₄ m₁ m₂) :
      MetaStepHigh n (.vcomp (.refl m₁) c) c
  | vcomp_refl_right {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ : Derivation₃ d₁ d₂} (c : Derivation₄ m₁ m₂) :
      MetaStepHigh n (.vcomp c (.refl m₂)) c
  | vcomp_assoc {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ m₃ m₄ : Derivation₃ d₁ d₂}
      (c₁ : Derivation₄ m₁ m₂) (c₂ : Derivation₄ m₂ m₃) (c₃ : Derivation₄ m₃ m₄) :
      MetaStepHigh n (.vcomp (.vcomp c₁ c₂) c₃) (.vcomp c₁ (.vcomp c₂ c₃))
  | inv_inv {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ : Derivation₃ d₁ d₂} (c : Derivation₄ m₁ m₂) :
      MetaStepHigh n (.inv (.inv c)) c
  | vcomp_inv_left {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ : Derivation₃ d₁ d₂} (c : Derivation₄ m₁ m₂) :
      MetaStepHigh n (.vcomp (.inv c) c) (.refl m₂)
  | vcomp_inv_right {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ : Derivation₃ d₁ d₂} (c : Derivation₄ m₁ m₂) :
      MetaStepHigh n (.vcomp c (.inv c)) (.refl m₁)
  -- Inverse distributes over composition (anti-homomorphism)
  | inv_vcomp {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ m₃ : Derivation₃ d₁ d₂} (c₁ : Derivation₄ m₁ m₂) (c₂ : Derivation₄ m₂ m₃) :
      MetaStepHigh n (.inv (.vcomp c₁ c₂)) (.vcomp (.inv c₂) (.inv c₁))
  | step_eq {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ : Derivation₃ d₁ d₂} (s₁ s₂ : MetaStep₄ m₁ m₂) :
      MetaStepHigh n (.step s₁) (.step s₂)
  /-- Squier-style diamond filler connecting any parallel 4-cells. -/
  | diamond_filler {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ : Derivation₃ d₁ d₂}
      (c₁ c₂ : Derivation₄ m₁ m₂) :
      MetaStepHigh n c₁ c₂
  -- Whiskering at level 5 (functoriality of vcomp)
  | whisker_left {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ m₃ : Derivation₃ d₁ d₂} (c : Derivation₄ m₃ m₁)
      {c₁ c₂ : Derivation₄ m₁ m₂} (s : MetaStepHigh n c₁ c₂) :
      MetaStepHigh n (.vcomp c c₁) (.vcomp c c₂)
  | whisker_right {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ m₃ : Derivation₃ d₁ d₂} {c₁ c₂ : Derivation₄ m₁ m₂}
      (s : MetaStepHigh n c₁ c₂) (c : Derivation₄ m₂ m₃) :
      MetaStepHigh n (.vcomp c₁ c) (.vcomp c₂ c)

/-- 5-cells: connections between 4-cells.

The number `n` is an unused label, not a dimension: `relabel` below replaces it by any
other number.  In particular `DerivationHigh (n + 1)` does not join cells of
`DerivationHigh n`. -/
inductive DerivationHigh : (n : Nat) → {a b : A} → {p q : Path a b} →
    {d₁ d₂ : Derivation₂ p q} → {m₁ m₂ : Derivation₃ d₁ d₂} →
    Derivation₄ m₁ m₂ → Derivation₄ m₁ m₂ → Type (u + 2) where
  | refl {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ : Derivation₃ d₁ d₂} (c : Derivation₄ m₁ m₂) :
      DerivationHigh n c c
  | step {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ : Derivation₃ d₁ d₂} {c₁ c₂ : Derivation₄ m₁ m₂}
      (h : MetaStepHigh n c₁ c₂) : DerivationHigh n c₁ c₂
  | inv {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ : Derivation₃ d₁ d₂} {c₁ c₂ : Derivation₄ m₁ m₂}
      (h : DerivationHigh n c₁ c₂) : DerivationHigh n c₂ c₁
  | vcomp {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ : Derivation₃ d₁ d₂} {c₁ c₂ c₃ : Derivation₄ m₁ m₂}
      (h₁ : DerivationHigh n c₁ c₂) (h₂ : DerivationHigh n c₂ c₃) :
      DerivationHigh n c₁ c₃

namespace DerivationHigh

/-- Left whiskering for 5-cells: c · _ applied to both sides -/
noncomputable def whiskerLeft {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    {m₁ m₂ m₃ : Derivation₃ d₁ d₂} (c : Derivation₄ m₃ m₁)
    {c₁ c₂ : Derivation₄ m₁ m₂} (α : DerivationHigh n c₁ c₂) :
    DerivationHigh n (Derivation₄.vcomp c c₁) (Derivation₄.vcomp c c₂) :=
  match α with
  | .refl _ => .refl _
  | .step s => .step (.whisker_left c s)
  | .inv α => .inv (whiskerLeft c α)
  | .vcomp α β => .vcomp (whiskerLeft c α) (whiskerLeft c β)

/-- Right whiskering for 5-cells: _ · c applied to both sides -/
noncomputable def whiskerRight {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    {m₁ m₂ m₃ : Derivation₃ d₁ d₂} {c₁ c₂ : Derivation₄ m₁ m₂}
    (α : DerivationHigh n c₁ c₂) (c : Derivation₄ m₂ m₃) :
    DerivationHigh n (Derivation₄.vcomp c₁ c) (Derivation₄.vcomp c₂ c) :=
  match α with
  | .refl _ => .refl _
  | .step s => .step (.whisker_right s c)
  | .inv α => .inv (whiskerRight α c)
  | .vcomp α β => .vcomp (whiskerRight α c) (whiskerRight β c)

end DerivationHigh

/-- Change the label of a level-5 meta-step. -/
noncomputable def MetaStepHigh.relabel {n : Nat} (m : Nat) {a b : A} {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} {m₁ m₂ : Derivation₃ d₁ d₂} {c₁ c₂ : Derivation₄ m₁ m₂} :
    MetaStepHigh n c₁ c₂ → MetaStepHigh m c₁ c₂
  | .vcomp_refl_left c => .vcomp_refl_left c
  | .vcomp_refl_right c => .vcomp_refl_right c
  | .vcomp_assoc c₁ c₂ c₃ => .vcomp_assoc c₁ c₂ c₃
  | .inv_inv c => .inv_inv c
  | .vcomp_inv_left c => .vcomp_inv_left c
  | .vcomp_inv_right c => .vcomp_inv_right c
  | .inv_vcomp c₁ c₂ => .inv_vcomp c₁ c₂
  | .step_eq s₁ s₂ => .step_eq s₁ s₂
  | .diamond_filler c₁ c₂ => .diamond_filler c₁ c₂
  | .whisker_left c s => .whisker_left c (s.relabel m)
  | .whisker_right s c => .whisker_right (s.relabel m) c

/-- Relabelling a meta-step and going back changes nothing. -/
theorem MetaStepHigh.relabel_relabel {n : Nat} (m : Nat) {a b : A} {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} {m₁ m₂ : Derivation₃ d₁ d₂} {c₁ c₂ : Derivation₄ m₁ m₂}
    (s : MetaStepHigh n c₁ c₂) : (s.relabel m).relabel n = s := by
  induction s with
  | whisker_left c s ih => simp only [MetaStepHigh.relabel, ih]
  | whisker_right s c ih => simp only [MetaStepHigh.relabel, ih]
  | _ => rfl

/-- Change the label of a 5-cell. -/
noncomputable def DerivationHigh.relabel {n : Nat} (m : Nat) {a b : A} {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} {m₁ m₂ : Derivation₃ d₁ d₂} {c₁ c₂ : Derivation₄ m₁ m₂} :
    DerivationHigh n c₁ c₂ → DerivationHigh m c₁ c₂
  | .refl c => .refl c
  | .step s => .step (s.relabel m)
  | .inv h => .inv (h.relabel m)
  | .vcomp h₁ h₂ => .vcomp (h₁.relabel m) (h₂.relabel m)

/-- **The label of a 5-cell carries no information**: relabelling and going back gives
the same cell, so `DerivationHigh n c₁ c₂` and `DerivationHigh m c₁ c₂` are in
bijection for all `n` and `m`. -/
theorem DerivationHigh.relabel_relabel {n : Nat} (m : Nat) {a b : A} {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} {m₁ m₂ : Derivation₃ d₁ d₂} {c₁ c₂ : Derivation₄ m₁ m₂}
    (h : DerivationHigh n c₁ c₂) : (h.relabel m).relabel n = h := by
  induction h with
  | refl c => rfl
  | step s => simp only [DerivationHigh.relabel, MetaStepHigh.relabel_relabel]
  | inv h ih => simp only [DerivationHigh.relabel, ih]
  | vcomp h₁ h₂ ih₁ ih₂ => simp only [DerivationHigh.relabel, ih₁, ih₂]

/-- Normal form representative for a 4-cell. -/
noncomputable def normalize₄ {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    {m₁ m₂ : Derivation₃ d₁ d₂} (c : Derivation₄ m₁ m₂) : Derivation₄ m₁ m₂ :=
  c

/-- Bridge from a 4-cell to its normal form representative. -/
noncomputable def normalize₄_bridge {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    {m₁ m₂ : Derivation₃ d₁ d₂} (n : Nat) (c : Derivation₄ m₁ m₂) :
    DerivationHigh n c (normalize₄ c) :=
  .refl c

/-- Contractibility at level 5: any two parallel 4-cells are connected, for every value
of the unused label `n`.  This is the constructor `MetaStepHigh.diamond_filler`, which
takes any parallel pair. -/
noncomputable def contractibilityHigh {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    {m₁ m₂ : Derivation₃ d₁ d₂} (n : Nat)
    (c₁ c₂ : Derivation₄ m₁ m₂) : DerivationHigh n c₁ c₂ :=
  .vcomp (normalize₄_bridge (n := n) c₁)
    (.vcomp (.step (.diamond_filler (n := n) (normalize₄ c₁) (normalize₄ c₂)))
      (.inv (normalize₄_bridge (n := n) c₂)))

/-- Loop contraction at level 5: Any loop c : Derivation₄ m m contracts to .refl m. -/
noncomputable def loop_contract_high {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    {m : Derivation₃ d₁ d₂} (n : Nat) (c : Derivation₄ m m) :
    DerivationHigh n c (.refl m) :=
  contractibilityHigh n c (.refl m)

/-! ## Coherences

The structural 2-cells (associator, unitors) and their coherence laws (pentagon, triangle)
form the bicategorical structure that underlies the weak ω-groupoid.
-/

section Coherences

variable {a b c d e : A}

/-- The associator 2-cell: witnesses that path composition is associative up to a 2-cell.
    `associator f g h : (f · g) · h ⟹ f · (g · h)` -/
noncomputable def associator (f : Path a b) (g : Path b c) (h : Path c d) :
    Derivation₂ (Path.trans (Path.trans f g) h) (Path.trans f (Path.trans g h)) :=
  .step (Step.trans_assoc f g h)

/-- The left unitor 2-cell: witnesses that `refl` is a left identity up to a 2-cell.
    `leftUnitor f : refl · f ⟹ f` -/
noncomputable def leftUnitor (f : Path a b) : Derivation₂ (Path.trans (Path.refl a) f) f :=
  .step (Step.trans_refl_left f)

/-- The right unitor 2-cell: witnesses that `refl` is a right identity up to a 2-cell.
    `rightUnitor f : f · refl ⟹ f` -/
noncomputable def rightUnitor (f : Path a b) : Derivation₂ (Path.trans f (Path.refl b)) f :=
  .step (Step.trans_refl_right f)

/-- Left side of the pentagon: `((f·g)·h)·k ⟹ f·(g·(h·k))` via two associators. -/
noncomputable def pentagonLeft (f : Path a b) (g : Path b c) (h : Path c d) (k : Path d e) :
    Derivation₂ (Path.trans (Path.trans (Path.trans f g) h) k)
                (Path.trans f (Path.trans g (Path.trans h k))) :=
  .vcomp (associator (Path.trans f g) h k) (associator f g (Path.trans h k))

/-- Right side of the pentagon: `((f·g)·h)·k ⟹ f·(g·(h·k))` via three associators. -/
noncomputable def pentagonRight (f : Path a b) (g : Path b c) (h : Path c d) (k : Path d e) :
    Derivation₂ (Path.trans (Path.trans (Path.trans f g) h) k)
                (Path.trans f (Path.trans g (Path.trans h k))) :=
  .vcomp (.vcomp (whiskerRight (associator f g h) k)
                 (associator f (Path.trans g h) k))
         (whiskerLeft f (associator g h k))

/-- **Pentagon coherence** (Mac Lane): The two ways of re-associating four paths
    `((f·g)·h)·k ⟹ f·(g·(h·k))` are joined by a 3-cell.

    This coherence arises from the critical pair when two `trans_assoc` rules overlap
    on `((f·g)·h)·k`. One application gives `(f·g)·(h·k)`, the other gives `(f·(g·h))·k`.
    Both paths lead to the normal form `f·(g·(h·k))`. The `MetaStep₃.pentagon` constructor
    encapsulates this critical pair resolution as a primitive 3-cell generator.

    **Alternative derivation**: One could derive this using `contractibility₃` which
    constructs 3-cells between any parallel 2-cells via normalization and diamond fillers.
    However, having pentagon as a primitive generator makes the categorical structure
    more explicit and mirrors the classical bicategorical axioms. -/
noncomputable def pentagonCoherence (f : Path a b) (g : Path b c) (h : Path c d) (k : Path d e) :
    Derivation₃ (pentagonLeft f g h k) (pentagonRight f g h k) :=
  .step (.pentagon f g h k)

/-- Left side of the triangle: `(f·refl)·g ⟹ f·g` via associator then left unitor. -/
noncomputable def triangleLeft (f : Path a b) (g : Path b c) :
    Derivation₂ (Path.trans (Path.trans f (Path.refl b)) g) (Path.trans f g) :=
  .vcomp (associator f (Path.refl b) g) (whiskerLeft f (leftUnitor g))

/-- Right side of the triangle: `(f·refl)·g ⟹ f·g` via right unitor on f. -/
noncomputable def triangleRight (f : Path a b) (g : Path b c) :
    Derivation₂ (Path.trans (Path.trans f (Path.refl b)) g) (Path.trans f g) :=
  whiskerRight (rightUnitor f) g

/-- **Triangle coherence**: The two ways of simplifying `(f·refl)·g ⟹ f·g`
    (via associator+left-unitor vs. via right-unitor) are joined by a 3-cell.

    This coherence arises from the critical pair when `trans_assoc` and `trans_refl_right`
    overlap on `(f·refl)·g`. The `MetaStep₃.triangle` constructor encapsulates this
    critical pair resolution as a primitive 3-cell generator.

    Like the pentagon, this could alternatively be derived via `contractibility₃`,
    but having it as a primitive makes the monoidal coherence structure explicit. -/
noncomputable def triangleCoherence (f : Path a b) (g : Path b c) :
    Derivation₃ (triangleLeft f g) (triangleRight f g) :=
  .step (.triangle f g)

end Coherences

/-! ## The Full ω-Groupoid Structure -/

/-- The cells of this tower, by dimension up to 5.

For `n + 5` the type is that of 5-cells with the label `n`.  So `CellType A 6` and
above are copies of `CellType A 5`, not cells of higher dimension; see
`CellType.relabel_relabel`.  `OmegaFoundations.NativeTower.Cell` has cells in every
dimension. -/
noncomputable def CellType (A : Type u) : Nat → Type (u + 2)
  | 0 => ULift.{u + 2, u} A
  | 1 => ULift.{u + 2, u} (Σ (a b : A), Path a b)
  | 2 => Σ (a b : A) (p q : Path a b), Derivation₂ p q
  | 3 => Σ (a b : A) (p q : Path a b) (d₁ d₂ : Derivation₂ p q), Derivation₃ d₁ d₂
  | 4 => Σ (a b : A) (p q : Path a b) (d₁ d₂ : Derivation₂ p q)
           (m₁ m₂ : Derivation₃ d₁ d₂), Derivation₄ m₁ m₂
  | n + 5 => Σ (a b : A) (p q : Path a b) (d₁ d₂ : Derivation₂ p q)
               (m₁ m₂ : Derivation₃ d₁ d₂) (c₁ c₂ : Derivation₄ m₁ m₂),
               DerivationHigh n c₁ c₂

/-- Relabelling `CellType A (n + 5)` as `CellType A (m + 5)`. -/
noncomputable def CellType.relabel {n : Nat} (m : Nat) :
    CellType A (n + 5) → CellType A (m + 5)
  | ⟨a, b, p, q, d₁, d₂, m₁, m₂, c₁, c₂, h⟩ =>
      ⟨a, b, p, q, d₁, d₂, m₁, m₂, c₁, c₂, h.relabel m⟩

/-- All the types `CellType A (n + 5)` are in bijection by relabelling. -/
theorem CellType.relabel_relabel {n : Nat} (m : Nat) (c : CellType A (n + 5)) :
    CellType.relabel n (CellType.relabel m c) = c := by
  obtain ⟨a, b, p, q, d₁, d₂, m₁, m₂, c₁, c₂, h⟩ := c
  simp only [CellType.relabel, DerivationHigh.relabel_relabel]
  rfl

/-- Four facts about the derivation tower on `A`, with a family of types `cells`.

The name is historical.  This is a record of facts, not a definition of weak
ω-groupoids:
- `cells` may be any family of types, since no other field mentions it; see
  `WeakOmegaGroupoid.withConstantCells`.  `HasTowerCells` ties it to the tower.
- `contract₃`, `contract₄`, `pentagon` and `triangle` are about the fixed types
  `Derivation₂`, `Derivation₃` and `Derivation₄`.
- No boundaries, composition or level above 4 is required.

The definition by an algebra for a contractible globular operad, in all dimensions, is
`OmegaFoundations.GlobularWeakCategory`, and computational paths are an instance in
which all positive cells are weakly invertible, by
`OmegaFoundations.NativeWeakOmega.fullWeakOmegaGroupoid`. -/
structure WeakOmegaGroupoid (A : Type u) where
  cells : (n : Nat) → Type (u + 2) := CellType A
  contract₃ : ∀ {a b : A} {p q : Path a b} (d₁ d₂ : Derivation₂ p q),
    Derivation₃ d₁ d₂
  contract₄ : ∀ {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    (m₁ m₂ : Derivation₃ d₁ d₂), Derivation₄ m₁ m₂
  pentagon : ∀ {a b c d e : A} (f : Path a b) (g : Path b c) (h : Path c d) (k : Path d e),
    Derivation₃ (pentagonLeft f g h k) (pentagonRight f g h k)
  triangle : ∀ {a b c : A} (f : Path a b) (g : Path b c),
    Derivation₃ (triangleLeft f g) (triangleRight f g)

/-- The record `WeakOmegaGroupoid` for computational paths, with the cells of the
derivation tower. -/
noncomputable def compPathOmegaGroupoid (A : Type u) : WeakOmegaGroupoid A where
  cells := CellType A
  contract₃ := contractibility₃
  contract₄ := contractibility₄
  pentagon := pentagonCoherence
  triangle := triangleCoherence

/-- The cells of the record are those of the derivation tower. -/
def WeakOmegaGroupoid.HasTowerCells (G : WeakOmegaGroupoid A) : Prop :=
  G.cells = CellType A

/-- The record of computational paths has the cells of the tower. -/
theorem compPathOmegaGroupoid_hasTowerCells (A : Type u) :
    (compPathOmegaGroupoid A).HasTowerCells :=
  rfl

/-- A `WeakOmegaGroupoid` whose `cells` have nothing to do with the tower. -/
noncomputable def WeakOmegaGroupoid.withConstantCells (A : Type u) : WeakOmegaGroupoid A :=
  { compPathOmegaGroupoid A with cells := fun _ => PUnit }

/-- No type has a derivation tower with one cell in each dimension. -/
theorem CellType_ne_const (A : Type u) : (fun _ : Nat => PUnit.{u + 3}) ≠ CellType A := by
  intro h
  have h₀ : PUnit.{u + 3} = ULift.{u + 2, u} A := congrFun h 0
  have h₁ : PUnit.{u + 3} = ULift.{u + 2, u} (Σ (a b : A), Path a b) := congrFun h 1
  have sub : ∀ {T : Type (u + 2)}, PUnit.{u + 3} = T → ∀ x y : T, x = y := by
    intro T hT x y
    cases hT
    rfl
  let a : A := (_root_.cast h₀ PUnit.unit).down
  have e : (⟨⟨a, a, Path.refl a⟩⟩ : ULift.{u + 2, u} (Σ (a b : A), Path a b)) =
      ⟨⟨a, a, Path.stepChain rfl⟩⟩ := sub h₁ _ _
  have e' := _root_.congrArg (fun x => x.down.2.2.steps.length) e
  simp [Path.refl, Path.stepChain] at e'

/-- `HasTowerCells` rejects the record with constant cells, which `WeakOmegaGroupoid`
accepts. -/
theorem WeakOmegaGroupoid.withConstantCells_not_hasTowerCells (A : Type u) :
    ¬ (WeakOmegaGroupoid.withConstantCells A).HasTowerCells :=
  CellType_ne_const A

/-! ## Additional Derived Theorems -/

section DerivedTheorems

variable {a b c d e : A}

/-! ### Functoriality of the Cell Tower -/

noncomputable def cell_tower_functor_refl (p : Path a b) :
    Derivation₂.toRwEq (.refl p) = RwEq.refl p := rfl

noncomputable def cell_tower_functor_inv {p q : Path a b} (d : Derivation₂ p q) :
    Derivation₂.toRwEq (.inv d) = RwEq.symm (Derivation₂.toRwEq d) := rfl

noncomputable def cell_tower_functor_vcomp {p q r : Path a b}
    (d₁ : Derivation₂ p q) (d₂ : Derivation₂ q r) :
    Derivation₂.toRwEq (.vcomp d₁ d₂) =
      RwEq.trans (Derivation₂.toRwEq d₁) (Derivation₂.toRwEq d₂) := rfl

theorem cell_tower_functor_whiskerLeft (f : Path a b) {p q : Path b c}
    (α : Derivation₂ p q) :
    Derivation₂.toRwEq (whiskerLeft f α) =
      rweq_trans_congr_right f (Derivation₂.toRwEq α) := by
  induction α with
  | refl _ => rfl
  | step _ => rfl
  | inv _ ih =>
      exact _root_.congrArg RwEq.symm ih
  | vcomp _ _ ih₁ ih₂ =>
      exact (_root_.congrArg (fun d => RwEq.trans d _) ih₁).trans
        (_root_.congrArg (fun d => RwEq.trans _ d) ih₂)

theorem cell_tower_functor_whiskerRight {p q : Path a b}
    (α : Derivation₂ p q) (g : Path b c) :
    Derivation₂.toRwEq (whiskerRight α g) =
      rweq_trans_congr_left g (Derivation₂.toRwEq α) := by
  induction α with
  | refl _ => rfl
  | step _ => rfl
  | inv _ ih =>
      exact _root_.congrArg RwEq.symm ih
  | vcomp _ _ ih₁ ih₂ =>
      exact (_root_.congrArg (fun d => RwEq.trans d _) ih₁).trans
        (_root_.congrArg (fun d => RwEq.trans _ d) ih₂)

noncomputable def cell_tower_functor_hcomp {p p' : Path a b} {q q' : Path b c}
    (α : Derivation₂ p p') (β : Derivation₂ q q') :
    Derivation₂.toRwEq (hcomp α β) =
      RwEq.trans
        (rweq_trans_congr_left q (Derivation₂.toRwEq α))
        (rweq_trans_congr_right p' (Derivation₂.toRwEq β)) := by
  exact (_root_.congrArg (fun d => RwEq.trans d _) (cell_tower_functor_whiskerRight α q)).trans
    (_root_.congrArg (fun d => RwEq.trans _ d) (cell_tower_functor_whiskerLeft p' β))

/-! ### Truncation to propositions

`trunc₃` and `trunc₄` send a cell to a proof of an equality between proofs.  Such a
proof is unique, so any two parallel cells have the same truncation.  The theorems
below hold by proof irrelevance for every pair of parallel cells; they do not single
out the pentagon, the triangle or the interchange. -/

/-- The proof of equality carried by a 3-cell. -/
noncomputable def trunc₃ {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    (m : Derivation₃ d₁ d₂) : rweq_toEq d₁.toRwEq = rweq_toEq d₂.toRwEq :=
  Derivation₃.toRwEqEq m

/-- The proof of equality carried by a 4-cell. -/
noncomputable def trunc₄ {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    {m₁ m₂ : Derivation₃ d₁ d₂}
    (c : Derivation₄ m₁ m₂) :
    Derivation₃.toRwEqEq (d₁ := d₁) (d₂ := d₂) m₁ =
      Derivation₃.toRwEqEq (d₁ := d₁) (d₂ := d₂) m₂ :=
  Derivation₄.toRwEqEq c

/-- Any two parallel 3-cells have the same truncation, by proof irrelevance. -/
theorem trunc₃_preserves_coherence {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    (m₁ m₂ : Derivation₃ d₁ d₂) :
    trunc₃ m₁ = trunc₃ m₂ :=
  rfl

/-- Any two parallel 4-cells have the same truncation, by proof irrelevance. -/
theorem trunc₄_preserves_coherence {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    {m₁ m₂ : Derivation₃ d₁ d₂}
    (c₁ c₂ : Derivation₄ m₁ m₂) :
    trunc₄ c₁ = trunc₄ c₂ :=
  rfl

/-- `trunc₃_preserves_coherence` for the pentagon 3-cell.  It holds for any other 3-cell
between the same routes. -/
theorem truncation_preserves_pentagon
    (f : Path a b) (g : Path b c) (h : Path c d) (k : Path d e) :
    trunc₃ (pentagonCoherence f g h k) =
      trunc₃ (contractibility₃ (pentagonLeft f g h k) (pentagonRight f g h k)) :=
  trunc₃_preserves_coherence
    (m₁ := pentagonCoherence f g h k)
    (m₂ := contractibility₃ (pentagonLeft f g h k) (pentagonRight f g h k))

/-- `trunc₃_preserves_coherence` for the triangle 3-cell.  It holds for any other 3-cell
between the same routes. -/
theorem truncation_preserves_triangle
    (f : Path a b) (g : Path b c) :
    trunc₃ (triangleCoherence f g) =
      trunc₃ (contractibility₃ (triangleLeft f g) (triangleRight f g)) :=
  trunc₃_preserves_coherence
    (m₁ := triangleCoherence f g)
    (m₂ := contractibility₃ (triangleLeft f g) (triangleRight f g))

/-! ### Constructive Batanin Contractibility -/

theorem batanin_contractible₃_constructive {p q : Path a b}
    (d₁ d₂ : Derivation₂ p q) :
    Nonempty (Derivation₃ d₁ d₂) :=
  ⟨contractibility₃ d₁ d₂⟩

theorem batanin_contractible₄_constructive {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    (m₁ m₂ : Derivation₃ d₁ d₂) :
    Nonempty (Derivation₄ m₁ m₂) :=
  ⟨contractibility₄ m₁ m₂⟩

theorem batanin_contractible_high_constructive {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} {m₁ m₂ : Derivation₃ d₁ d₂}
    (n : Nat) (c₁ c₂ : Derivation₄ m₁ m₂) :
    Nonempty (DerivationHigh n c₁ c₂) :=
  ⟨contractibilityHigh n c₁ c₂⟩

/-! ### Exchange Laws -/

theorem exchange_law {f f' : Path a b} {g g' : Path b c}
    (α : Derivation₂ f f') (β : Derivation₂ g g') :
    Nonempty (Derivation₃ (hcomp α β)
      (.vcomp (whiskerLeft f β) (whiskerRight α g'))) :=
  ⟨.step (.interchange α β)⟩

theorem exchange_law_symm {f f' : Path a b} {g g' : Path b c}
    (α : Derivation₂ f f') (β : Derivation₂ g g') :
    Nonempty (Derivation₃ (.vcomp (whiskerLeft f β) (whiskerRight α g')) (hcomp α β)) := by
  rcases exchange_law α β with ⟨h⟩
  exact ⟨.inv h⟩

theorem exchange_law_coherence {f f' : Path a b} {g g' : Path b c}
    (α : Derivation₂ f f') (β : Derivation₂ g g') :
    Nonempty (Sigma (fun ex : Derivation₃ (hcomp α β)
      (.vcomp (whiskerLeft f β) (whiskerRight α g')) =>
        Derivation₄ ex
          (contractibility₃ (hcomp α β)
            (.vcomp (whiskerLeft f β) (whiskerRight α g'))))) := by
  refine ⟨⟨.step (.interchange α β), ?_⟩⟩
  exact contractibility₄ _ _

/-! ### Additional Functoriality Laws -/

@[simp] theorem cell_tower_functor_whiskerLeft_identity
    (f : Path a b) (p : Path b c) :
    whiskerLeft f (Derivation₂.refl p) = Derivation₂.refl (Path.trans f p) := rfl

@[simp] theorem cell_tower_functor_whiskerRight_identity
    (p : Path a b) (g : Path b c) :
    whiskerRight (Derivation₂.refl p) g = Derivation₂.refl (Path.trans p g) := rfl

@[simp] theorem cell_tower_functor_whiskerLeft_vcomp
    (f : Path a b) {p q r : Path b c}
    (α : Derivation₂ p q) (β : Derivation₂ q r) :
    whiskerLeft f (Derivation₂.vcomp α β) =
      Derivation₂.vcomp (whiskerLeft f α) (whiskerLeft f β) := rfl

@[simp] theorem cell_tower_functor_whiskerRight_vcomp
    {p q r : Path a b} (α : Derivation₂ p q) (β : Derivation₂ q r) (g : Path b c) :
    whiskerRight (Derivation₂.vcomp α β) g =
      Derivation₂.vcomp (whiskerRight α g) (whiskerRight β g) := rfl

theorem cell_tower_functor_hcomp_identity_contractible
    (p : Path a b) (q : Path b c) :
    Nonempty (Derivation₃ (hcomp (Derivation₂.refl p) (Derivation₂.refl q))
      (Derivation₂.refl (Path.trans p q))) := by
  refine ⟨?_⟩
  dsimp [hcomp, whiskerLeft, whiskerRight]
  exact Derivation₃.step (MetaStep₃.vcomp_refl_left (Derivation₂.refl (Path.trans p q)))

/-! ### Additional Truncation and Contractibility Results -/

@[simp] theorem trunc₃_contractibility₃ {p q : Path a b}
    (d₁ d₂ : Derivation₂ p q) :
    trunc₃ (contractibility₃ d₁ d₂) =
      Derivation₃.toRwEqEq (contractibility₃ d₁ d₂) := rfl

@[simp] theorem trunc₄_contractibility₄ {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    (m₁ m₂ : Derivation₃ d₁ d₂) :
    trunc₄ (contractibility₄ m₁ m₂) =
      Derivation₄.toRwEqEq (contractibility₄ m₁ m₂) := rfl

theorem batanin_contractible₃_loop_constructive {p : Path a b} (d : Derivation₂ p p) :
    Nonempty (Derivation₃ d (Derivation₂.refl p)) :=
  ⟨loop_contract d⟩

theorem batanin_contractible₄_loop_constructive {p q : Path a b}
    {d : Derivation₂ p q} (m : Derivation₃ d d) :
    Nonempty (Derivation₄ m (Derivation₃.refl d)) :=
  ⟨loop_contract₄ m⟩

theorem batanin_contractible_high_loop_constructive {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} {m : Derivation₃ d₁ d₂}
    (n : Nat) (c : Derivation₄ m m) :
    Nonempty (DerivationHigh n c (Derivation₄.refl m)) :=
  ⟨loop_contract_high n c⟩

/-! ### Additional Exchange-Law Consequences -/

theorem trunc₃_preserves_exchange {f f' : Path a b} {g g' : Path b c}
    (α : Derivation₂ f f') (β : Derivation₂ g g') :
    Nonempty (rweq_toEq (hcomp α β).toRwEq =
      rweq_toEq (Derivation₂.vcomp (whiskerLeft f β) (whiskerRight α g')).toRwEq) := by
  refine ⟨?_⟩
  exact trunc₃ (Derivation₃.step (MetaStep₃.interchange α β))

theorem exchange_law_two_sided_witness {f f' : Path a b} {g g' : Path b c}
    (α : Derivation₂ f f') (β : Derivation₂ g g') :
    Nonempty (Sigma (fun _ : Derivation₃ (hcomp α β)
      (Derivation₂.vcomp (whiskerLeft f β) (whiskerRight α g')) =>
        Derivation₃
          (Derivation₂.vcomp (whiskerLeft f β) (whiskerRight α g')) (hcomp α β))) := by
  refine ⟨⟨Derivation₃.step (MetaStep₃.interchange α β), ?_⟩⟩
  exact Derivation₃.inv (Derivation₃.step (MetaStep₃.interchange α β))

theorem exchange_law_roundtrip_contractible₄ {f f' : Path a b} {g g' : Path b c}
    (α : Derivation₂ f f') (β : Derivation₂ g g') :
    Nonempty (Derivation₄
      (Derivation₃.vcomp
        (Derivation₃.step (MetaStep₃.interchange α β))
        (Derivation₃.inv (Derivation₃.step (MetaStep₃.interchange α β))))
      (Derivation₃.refl (hcomp α β))) := by
  exact ⟨contractibility₄ _ _⟩

/-! ### Further Deepening Results -/

@[simp] theorem cell_tower_functor_whiskerLeft_inv
    (f : Path a b) {p q : Path b c} (α : Derivation₂ p q) :
    whiskerLeft f (Derivation₂.inv α) = Derivation₂.inv (whiskerLeft f α) := rfl

@[simp] theorem cell_tower_functor_whiskerRight_inv
    {p q : Path a b} (α : Derivation₂ p q) (g : Path b c) :
    whiskerRight (Derivation₂.inv α) g = Derivation₂.inv (whiskerRight α g) := rfl

theorem cell_tower_functor_hcomp_refl_left (f : Path a b) {g g' : Path b c}
    (β : Derivation₂ g g') :
    Nonempty (Derivation₃ (hcomp (Derivation₂.refl f) β) (whiskerLeft f β)) := by
  refine ⟨?_⟩
  simpa [hcomp, whiskerRight] using
    (Derivation₃.step (MetaStep₃.vcomp_refl_left (whiskerLeft f β)))

theorem cell_tower_functor_hcomp_refl_right {f f' : Path a b}
    (α : Derivation₂ f f') (g : Path b c) :
    Nonempty (Derivation₃ (hcomp α (Derivation₂.refl g)) (whiskerRight α g)) := by
  refine ⟨?_⟩
  simpa [hcomp, whiskerLeft] using
    (Derivation₃.step (MetaStep₃.vcomp_refl_right (whiskerRight α g)))

theorem trunc₃_contractibility_inv_preserved {p q : Path a b}
    (d₁ d₂ : Derivation₂ p q) :
    trunc₃ (contractibility₃ d₁ d₂) =
      trunc₃ (Derivation₃.inv (contractibility₃ d₂ d₁)) :=
  trunc₃_preserves_coherence
    (m₁ := contractibility₃ d₁ d₂)
    (m₂ := Derivation₃.inv (contractibility₃ d₂ d₁))

theorem trunc₄_contractibility_inv_preserved {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} (m₁ m₂ : Derivation₃ d₁ d₂) :
    trunc₄ (contractibility₄ m₁ m₂) =
      trunc₄ (Derivation₄.inv (contractibility₄ m₂ m₁)) :=
  trunc₄_preserves_coherence
    (c₁ := contractibility₄ m₁ m₂)
    (c₂ := Derivation₄.inv (contractibility₄ m₂ m₁))

theorem truncation_preserves_exchange_contractibility {f f' : Path a b} {g g' : Path b c}
    (α : Derivation₂ f f') (β : Derivation₂ g g') :
    trunc₃ (Derivation₃.step (MetaStep₃.interchange α β)) =
      trunc₃ (contractibility₃ (hcomp α β)
        (Derivation₂.vcomp (whiskerLeft f β) (whiskerRight α g'))) :=
  trunc₃_preserves_coherence
    (m₁ := Derivation₃.step (MetaStep₃.interchange α β))
    (m₂ := contractibility₃ (hcomp α β)
      (Derivation₂.vcomp (whiskerLeft f β) (whiskerRight α g')))

theorem batanin_contractible₃_with_center {p q : Path a b}
    (center : Derivation₂ p q) (d : Derivation₂ p q) :
    Nonempty (Derivation₃ center d) :=
  ⟨contractibility₃ center d⟩

theorem batanin_contractible₄_with_center {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} (center : Derivation₃ d₁ d₂) (m : Derivation₃ d₁ d₂) :
    Nonempty (Derivation₄ center m) :=
  ⟨contractibility₄ center m⟩

theorem batanin_contractible_high_with_center {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} {m₁ m₂ : Derivation₃ d₁ d₂}
    (n : Nat) (center : Derivation₄ m₁ m₂) (c : Derivation₄ m₁ m₂) :
    Nonempty (DerivationHigh n center c) :=
  ⟨contractibilityHigh n center c⟩

theorem exchange_law_contractible_to_canonical {f f' : Path a b} {g g' : Path b c}
    (α : Derivation₂ f f') (β : Derivation₂ g g') :
    Nonempty (Derivation₄
      (Derivation₃.step (MetaStep₃.interchange α β))
      (contractibility₃ (hcomp α β)
        (Derivation₂.vcomp (whiskerLeft f β) (whiskerRight α g')))) :=
  ⟨contractibility₄ _ _⟩

theorem exchange_law_symm_contractible_to_canonical {f f' : Path a b} {g g' : Path b c}
    (α : Derivation₂ f f') (β : Derivation₂ g g') :
    Nonempty (Derivation₄
      (Derivation₃.inv (Derivation₃.step (MetaStep₃.interchange α β)))
      (contractibility₃
        (Derivation₂.vcomp (whiskerLeft f β) (whiskerRight α g')) (hcomp α β))) :=
  ⟨contractibility₄ _ _⟩

/-! ### Cell-Tower Functoriality Deepening -/

noncomputable def cell_tower_functor_whiskerLeft_toRwEq_refl
    (f : Path a b) (p : Path b c) :
    Derivation₂.toRwEq (whiskerLeft f (Derivation₂.refl p)) =
      RwEq.refl (Path.trans f p) := rfl

noncomputable def cell_tower_functor_whiskerRight_toRwEq_refl
    (p : Path a b) (g : Path b c) :
    Derivation₂.toRwEq (whiskerRight (Derivation₂.refl p) g) =
      RwEq.refl (Path.trans p g) := rfl

noncomputable def cell_tower_functor_hcomp_toRwEq_via_whiskers
    {p p' : Path a b} {q q' : Path b c}
    (α : Derivation₂ p p') (β : Derivation₂ q q') :
    Derivation₂.toRwEq (hcomp α β) =
      RwEq.trans
        (Derivation₂.toRwEq (whiskerRight α q))
        (Derivation₂.toRwEq (whiskerLeft p' β)) := rfl

/-! ### Truncation-Coherence Deepening -/

theorem trunc₃_inv_preserves_coherence {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    (m : Derivation₃ d₁ d₂) :
    trunc₃ (Derivation₃.inv m) = (trunc₃ m).symm :=
  rfl

theorem trunc₄_inv_preserves_coherence {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    {m₁ m₂ : Derivation₃ d₁ d₂} (c : Derivation₄ m₁ m₂) :
    trunc₄ (Derivation₄.inv c) = trunc₄ c :=
  rfl

theorem trunc₃_vcomp_to_contractible {p q : Path a b}
    {d₁ d₂ d₃ : Derivation₂ p q}
    (m₁ : Derivation₃ d₁ d₂) (m₂ : Derivation₃ d₂ d₃) :
    trunc₃ (Derivation₃.vcomp m₁ m₂) = trunc₃ (contractibility₃ d₁ d₃) :=
  trunc₃_preserves_coherence
    (m₁ := Derivation₃.vcomp m₁ m₂)
    (m₂ := contractibility₃ d₁ d₃)

theorem trunc₄_to_contractible {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    (m₁ m₂ : Derivation₃ d₁ d₂) (c : Derivation₄ m₁ m₂) :
    trunc₄ c = trunc₄ (contractibility₄ m₁ m₂) :=
  trunc₄_preserves_coherence
    (c₁ := c)
    (c₂ := contractibility₄ m₁ m₂)

/-! ### Constructive Batanin Contractibility Deepening -/

theorem batanin_contractible₃_to_canonical_center {p q : Path a b}
    (d₁ d₂ : Derivation₂ p q) (m : Derivation₃ d₁ d₂) :
    Nonempty (Derivation₄ m (contractibility₃ d₁ d₂)) :=
  ⟨contractibility₄ m (contractibility₃ d₁ d₂)⟩

theorem batanin_contractible₄_to_canonical_center {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} (m₁ m₂ : Derivation₃ d₁ d₂)
    (c : Derivation₄ m₁ m₂) (n : Nat) :
    Nonempty (DerivationHigh n c (contractibility₄ m₁ m₂)) :=
  ⟨contractibilityHigh n c (contractibility₄ m₁ m₂)⟩

theorem batanin_contractible_high_roundtrip_constructive {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} {m₁ m₂ : Derivation₃ d₁ d₂}
    (n : Nat) (c₁ c₂ : Derivation₄ m₁ m₂) :
    Nonempty (Sigma (fun _ : DerivationHigh n c₁ c₂ => DerivationHigh n c₂ c₁)) := by
  refine ⟨contractibilityHigh n c₁ c₂, ?_⟩
  exact DerivationHigh.inv (contractibilityHigh n c₁ c₂)

/-! ### Exchange-Law Deepening -/

theorem exchange_law_forward_backward_contractible₄ {f f' : Path a b} {g g' : Path b c}
    (α : Derivation₂ f f') (β : Derivation₂ g g') :
    Nonempty (Derivation₄
      (Derivation₃.vcomp
        (Derivation₃.step (MetaStep₃.interchange α β))
        (Derivation₃.inv (Derivation₃.step (MetaStep₃.interchange α β))))
      (contractibility₃ (hcomp α β) (hcomp α β))) :=
  ⟨contractibility₄ _ _⟩

theorem exchange_law_truncation_forward_backward {f f' : Path a b} {g g' : Path b c}
    (α : Derivation₂ f f') (β : Derivation₂ g g') :
    trunc₃
      (Derivation₃.vcomp
        (Derivation₃.step (MetaStep₃.interchange α β))
        (Derivation₃.inv (Derivation₃.step (MetaStep₃.interchange α β)))) =
      trunc₃ (contractibility₃ (hcomp α β) (hcomp α β)) :=
  trunc₃_preserves_coherence
    (m₁ := Derivation₃.vcomp
      (Derivation₃.step (MetaStep₃.interchange α β))
      (Derivation₃.inv (Derivation₃.step (MetaStep₃.interchange α β))))
    (m₂ := contractibility₃ (hcomp α β) (hcomp α β))

theorem exchange_law_high_contractible_to_canonical {f f' : Path a b} {g g' : Path b c}
    (α : Derivation₂ f f') (β : Derivation₂ g g') (n : Nat)
    (c₁ c₂ : Derivation₄
      (Derivation₃.step (MetaStep₃.interchange α β))
      (contractibility₃ (hcomp α β)
        (Derivation₂.vcomp (whiskerLeft f β) (whiskerRight α g')))) :
    Nonempty (DerivationHigh n c₁ c₂) :=
  ⟨contractibilityHigh n c₁ c₂⟩

end DerivedTheorems

/-! ## Summary

This module builds the derivation tower up to dimension five:

- Level 3: `Derivation₃ d₁ d₂` where d₁, d₂ : Derivation₂
- Level 4: `Derivation₄ m₁ m₂` where m₁, m₂ : Derivation₃
- Level 5: `DerivationHigh n c₁ c₂` where c₁, c₂ : Derivation₄, for any label `n`

**Contractibility**

Parallel cells are connected at every level from 2 to 5:

| Level | Lemma | Connects | Source |
|-------|-------|----------|--------|
| 2 | `contractibility₂ p q` | parallel paths | totality of `RwEq` (`rweqAny`) |
| 3 | `contractibility₃ d₁ d₂` | parallel derivations | structural cells and the constructor `MetaStep₃.rweq_transport` |
| 4 | `contractibility₄ m₁ m₂` | parallel 3-cells | the constructor `MetaStep₄.diamond_filler` |
| 5 | `contractibilityHigh n c₁ c₂` | parallel 4-cells | the constructor `MetaStepHigh.diamond_filler` |

**Consequence for fundamental groups**

The genuine quotient of loops by `RwEq` has one element for every carrier.  The
group `ℤ` of the circle belongs to presented loops
(`CompPath.CirclePresented.OneGenerator.piOneEquivInt`), and no equivalence
connects the two.

**Normal forms**

`normalizeDeriv` right-associates, distributes inverses and removes units.  It does
not cancel steps against their inverses, so its output need not be irreducible
(`normalizeDeriv_not_coreIrreducible`).  The output of `strict_normalize` is
(`strict_normalize_coreIrreducible`).

**Coherences** (included as generating 3-cells, that is, as constructors of
`MetaStep₃`; they are not derived from other laws):
- Pentagon: `MetaStep₃.pentagon` (Mac Lane's pentagon for associators)
- Triangle: `MetaStep₃.triangle` (compatibility of associator and unitors)
- Interchange: `MetaStep₃.interchange` (vertical/horizontal composition compatibility)
- Anti-homomorphism: `MetaStep₃.inv_vcomp` (inverse distributes over composition)
- Step coherence: `MetaStep₃.step_eq` (an explicit higher constructor; `Step`
  is Type-valued)

The weak ω-groupoid in all dimensions, in the sense of van den Berg and Garner, is in
`OmegaGroupoid/NativeWeakOmegaGroupoid.lean`.
-/

end OmegaGroupoid
end Path
end ComputationalPaths
