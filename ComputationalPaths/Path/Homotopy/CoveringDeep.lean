/-
# Covering Space Theory via Computational Paths

Path lifting, monodromy and deck transformations for maps with step lifting, and the
classification of connected coverings of a graph by stabilizers.

A `Step` in a type contains a proof that its two ends are equal.  So every map has the
lifting property of `CoveringMap`, in exactly one way (`CoveringMap.ofFun`,
`CoveringMap.ext_of_proj`), monodromy fixes every point of the fiber
(`monodromy_eq_self`), and sections 1 to 4 hold for arbitrary maps.  Section 5 uses edges
that join different points, and there coverings carry information.

## Contents

1. **Covering space lifting property** — Given a covering map `p` and a path in
   the base, lift it step by step.
2. **Monodromy action** — The fundamental group acts on the fiber via path
   lifting.  Well-definedness proved via `RwEq`: if `RwEq path1 path2` then
   they induce the same monodromy.
3. **Deck transformations** — Automorphisms of the covering commute with
   projection, proved using `Path`/`Step` structure.
4. **Stabilizers** — Loops that fix a point of the fiber; here every loop does.
5. **Coverings of a graph** — `GraphCovering` is a covering of a graph, and
   `classification_same_stabilizer` proves that two connected coverings with the same
   stabilizer are isomorphic.  That every subgroup occurs as a stabilizer is not proved.
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
namespace ComputationalPaths

open Path

universe u v

/-! ## 1. Covering map and lifting -/

/-- A map `proj` with a function `liftStep` that lifts each base `Step` to a total-space
    `Step` starting at a specified fiber point.

    Every map `E → B` has exactly one such structure (`CoveringMap.ofFun`,
    `CoveringMap.ext_of_proj`), because the ends of a `Step` are equal.  So this is not the
    topological notion: the constant map from `Bool` to a point qualifies.  For coverings
    of a graph see `GraphCovering`, and for spaces Mathlib's `IsCoveringMap`. -/
structure CoveringMap (E B : Type u) where
  proj : E → B
  liftStep : ∀ (s : Step B) (e : E), proj e = s.src → Step E
  liftStep_src : ∀ s e h, (liftStep s e h).src = e
  liftStep_tgt_proj : ∀ s e h, proj (liftStep s e h).tgt = s.tgt

/-- Every map lifts steps: the lift of a step at `e` is the constant step at `e`. -/
def CoveringMap.ofFun {E B : Type u} (f : E → B) : CoveringMap E B where
  proj := f
  liftStep := fun _ e _ => ⟨e, e, rfl⟩
  liftStep_src := fun _ _ _ => rfl
  liftStep_tgt_proj := fun s _ h => h.trans s.proof

/-- The lift of a step is determined: it is the constant step. -/
theorem CoveringMap.liftStep_eq {E B : Type u} (cov : CoveringMap E B) (s : Step B) (e : E)
    (h : cov.proj e = s.src) : cov.liftStep s e h = ⟨e, e, rfl⟩ := by
  have hs := cov.liftStep_src s e h
  revert hs
  generalize cov.liftStep s e h = t
  obtain ⟨x, y, hxy⟩ := t
  intro hs
  have hs' : x = e := hs
  subst hs'
  subst hxy
  rfl

/-- Two covering maps with the same projection are equal. -/
theorem CoveringMap.ext_of_proj {E B : Type u} {c d : CoveringMap E B}
    (h : c.proj = d.proj) : c = d := by
  have hl : ∀ s e hc hd, c.liftStep s e hc = d.liftStep s e hd := fun s e hc hd =>
    (c.liftStep_eq s e hc).trans (d.liftStep_eq s e hd).symm
  cases c
  cases d
  cases h
  congr 1
  funext s e hc
  exact hl s e hc hc

/-! ## 1a. Well-formed step chains and honest lifting -/

/-- A composable list of elementary steps from `a` to `b`.

Unlike the raw `Path.steps` metadata, this type carries the source/target
threading needed for genuine path lifting. -/
inductive StepChain (A : Type u) : A → A → Type u where
  | nil (a : A) : StepChain A a a
  | cons {a b : A} (s : ComputationalPaths.Step A) (hsrc : s.src = a)
      (tail : StepChain A s.tgt b) : StepChain A a b

namespace StepChain

variable {A : Type u}

/-- Forget a well-formed chain to the underlying step list. -/
noncomputable def toSteps {a b : A} : StepChain A a b → List (ComputationalPaths.Step A)
  | nil _ => []
  | cons s _ tail => s :: toSteps tail

/-- Realize a well-formed step chain as a computational path. -/
noncomputable def toPath {a b : A} : StepChain A a b → Path a b
  | nil a => Path.refl a
  | cons s hsrc tail =>
      Path.mk (s :: toSteps tail)
        (hsrc.symm.trans (s.proof.trans (toPath tail).proof))

@[simp] theorem toSteps_nil (a : A) :
    toSteps (nil (A := A) a) = [] := rfl

@[simp] theorem toSteps_cons {a b : A} (s : ComputationalPaths.Step A)
    (hsrc : s.src = a) (tail : StepChain A s.tgt b) :
    toSteps (cons s hsrc tail) = s :: toSteps tail := rfl

@[simp] theorem toPath_nil (a : A) :
    toPath (nil (A := A) a) = Path.refl a := rfl

@[simp] theorem toPath_steps {a b : A} (chain : StepChain A a b) :
    (toPath chain).steps = toSteps chain := by
  cases chain <;> rfl

/-- Concatenate composable step chains. -/
noncomputable def append {a b c : A}
    (left : StepChain A a b) (right : StepChain A b c) :
    StepChain A a c :=
  match left with
  | nil _ => right
  | cons s hsrc tail => cons s hsrc (append tail right)

@[simp] theorem append_nil_left {a b : A} (chain : StepChain A a b) :
    append (nil (A := A) a) chain = chain := rfl

@[simp] theorem toSteps_append {a b c : A}
    (left : StepChain A a b) (right : StepChain A b c) :
    toSteps (append left right) = toSteps left ++ toSteps right := by
  induction left with
  | nil _ => rfl
  | cons s hsrc tail ih =>
      simp [append, toSteps, ih]

@[simp] theorem toPath_append_steps {a b c : A}
    (left : StepChain A a b) (right : StepChain A b c) :
    (toPath (append left right)).steps =
      (Path.trans (toPath left) (toPath right)).steps := by
  simp [toPath_steps, toSteps_append, Path.trans]

end StepChain

/-- Result of lifting a well-formed base chain from a specified point upstairs. -/
structure ChainLiftResult (cov : CoveringMap E B) (start : E) (targetBase : B) where
  endpoint : E
  endpoint_proj : cov.proj endpoint = targetBase
  path : Path start endpoint

/-- Lift one base step from a point whose projection is the chain source. -/
noncomputable def liftStepFrom (cov : CoveringMap E B)
    {a : B} (s : ComputationalPaths.Step B) (hsrc : s.src = a)
    (e : E) (he : cov.proj e = a) : ComputationalPaths.Step E :=
  cov.liftStep s e (he.trans hsrc.symm)

/-- Lift a composable chain step-by-step, threading the upstairs endpoint. -/
noncomputable def liftChain (cov : CoveringMap E B)
    {a b : B} (chain : StepChain B a b) (e : E) (he : cov.proj e = a) :
    ChainLiftResult cov e b :=
  match chain with
  | StepChain.nil _ =>
      { endpoint := e
        endpoint_proj := he
        path := Path.refl e }
  | StepChain.cons s hsrc tail =>
      let hstart : cov.proj e = s.src := he.trans hsrc.symm
      let lifted := cov.liftStep s e hstart
      let tailLift := liftChain cov tail lifted.tgt (cov.liftStep_tgt_proj s e hstart)
      { endpoint := tailLift.endpoint
        endpoint_proj := tailLift.endpoint_proj
        path :=
          Path.mk (lifted :: tailLift.path.steps)
            ((cov.liftStep_src s e hstart).symm.trans
              (lifted.proof.trans tailLift.path.proof)) }

@[simp] theorem liftChain_nil_endpoint (cov : CoveringMap E B)
    (a : B) (e : E) (he : cov.proj e = a) :
    (liftChain cov (StepChain.nil a) e he).endpoint = e := rfl

@[simp] theorem liftChain_nil_path (cov : CoveringMap E B)
    (a : B) (e : E) (he : cov.proj e = a) :
    (liftChain cov (StepChain.nil a) e he).path = Path.refl e := rfl

/-- The lift of any chain ends where it starts, because each lifted step does. -/
theorem liftChain_endpoint_eq (cov : CoveringMap E B)
    {a b : B} (chain : StepChain B a b) (e : E) (he : cov.proj e = a) :
    (liftChain cov chain e he).endpoint = e := by
  induction chain generalizing e with
  | nil _ => rfl
  | cons s hsrc tail ih =>
      refine (ih (cov.liftStep s e (he.trans hsrc.symm)).tgt
        (cov.liftStep_tgt_proj s e (he.trans hsrc.symm))).trans ?_
      rw [cov.liftStep_eq]

/-- Lifting a concatenated chain has the endpoint obtained by lifting the left
chain and then continuing with the right chain. -/
theorem liftChain_append_endpoint (cov : CoveringMap E B)
    {a b c : B} (left : StepChain B a b) (right : StepChain B b c)
    (e : E) (he : cov.proj e = a) :
    (liftChain cov (StepChain.append left right) e he).endpoint =
      (liftChain cov right
        (liftChain cov left e he).endpoint
        (liftChain cov left e he).endpoint_proj).endpoint := by
  induction left generalizing e with
  | nil _ => rfl
  | cons s hsrc tail ih =>
      simpa only [liftChain, StepChain.append] using
        ih right (cov.liftStep s e (he.trans hsrc.symm)).tgt
          (cov.liftStep_tgt_proj s e (he.trans hsrc.symm))

/-- Lifting a concatenated chain concatenates the recorded upstairs trace. -/
theorem liftChain_append_steps (cov : CoveringMap E B)
    {a b c : B} (left : StepChain B a b) (right : StepChain B b c)
    (e : E) (he : cov.proj e = a) :
    (liftChain cov (StepChain.append left right) e he).path.steps =
      (liftChain cov left e he).path.steps ++
        (liftChain cov right
          (liftChain cov left e he).endpoint
          (liftChain cov left e he).endpoint_proj).path.steps := by
  induction left generalizing e with
  | nil _ => rfl
  | cons s hsrc tail ih =>
      simpa only [liftChain, StepChain.append, List.cons_append] using
        congrArg (fun steps => cov.liftStep s e (he.trans hsrc.symm) :: steps)
          (ih right (cov.liftStep s e (he.trans hsrc.symm)).tgt
            (cov.liftStep_tgt_proj s e (he.trans hsrc.symm)))

/-- Lift a path in the base to a path in the total space, starting at fiber
    point `e` above `a`.

    This equality-only transport intentionally ignores `Path.steps`, because raw
    `Path` values do not guarantee that their stored steps are composable.  Use
    `liftChain` for genuine step-by-step lifting. -/
noncomputable def liftPath (cov : CoveringMap E B)
    {a b : B} (p : Path a b) (e : E) (he : cov.proj e = a) :
    { e' : E // cov.proj e' = b } := by
  exact ⟨e, he.trans p.proof⟩

/-- Equality-only uniqueness: two values identified with the same transported
    endpoint are equal.  Genuine trace-level lifting is handled by `liftChain`. -/
theorem liftPath_unique (cov : CoveringMap E B)
    {a b : B} (p : Path a b) (e : E) (he : cov.proj e = a)
    (lift1 lift2 : { e' : E // cov.proj e' = b })
    (h1 : lift1 = liftPath cov p e he)
    (h2 : lift2 = liftPath cov p e he) :
    lift1 = lift2 := by
  rw [h1, h2]

/-! ## 2. Monodromy action -/

/-- The fiber of the covering map over a point `b`. -/
noncomputable def Fiber (cov : CoveringMap E B) (b : B) : Type u :=
  { e : E // cov.proj e = b }

/-- Equality-only monodromy transport for raw `Path` loops.

Raw `Path.steps` metadata is not known to be composable, so this operation uses
only the proof field.  Use `chainMonodromy` from `PathLifting` for monodromy
that records actual lifted step traces. -/
noncomputable def monodromy (cov : CoveringMap E B) {b : B}
    (γ : Path b b) : Fiber cov b → Fiber cov b :=
  fun ⟨e, he⟩ => liftPath cov γ e he

/-- The monodromy of every loop is the identity of the fiber. -/
theorem monodromy_eq_self (cov : CoveringMap E B) {b : B}
    (γ : Path b b) (fiber : Fiber cov b) : monodromy cov γ fiber = fiber := by
  rcases fiber with ⟨e, he⟩
  rfl

/-- Equality-only monodromy respects path composition.  The corresponding
    trace-level statement is `chainMonodromy_append`. -/
theorem monodromy_trans (cov : CoveringMap E B) {b : B}
    (γ₁ γ₂ : Path b b) (fiber : Fiber cov b) :
    monodromy cov (Path.trans γ₁ γ₂) fiber =
      monodromy cov γ₂ (monodromy cov γ₁ fiber) := by
  rcases fiber with ⟨e, he⟩
  apply Subtype.ext
  rfl

/-- Equality-only monodromy of `Path.refl` is the identity on fibers. -/
theorem monodromy_refl (cov : CoveringMap E B) {b : B}
    (fiber : Fiber cov b) :
    monodromy cov (Path.refl b) fiber = fiber := by
  rcases fiber with ⟨e, he⟩
  apply Subtype.ext
  rfl

/-- Equality-only `RwEq`-invariance for raw-path monodromy.

For step-trace monodromy this is not automatic; `HomotopyLiftingCoveringMap`
records the required homotopy-lifting property. -/
noncomputable def monodromy_rweq_invariant (cov : CoveringMap E B) {b : B}
    {γ₁ γ₂ : Path b b} (h : RwEq γ₁ γ₂) (fiber : Fiber cov b) :
    monodromy cov γ₁ fiber = monodromy cov γ₂ fiber := by
  induction h with
  | refl _ => rfl
  | step _ =>
      rcases fiber with ⟨e, he⟩
      apply Subtype.ext
      rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Equality-only monodromy gives a group action of raw loops on the fiber.
    The group operation in π₁ is `Path.trans` (composition of loops),
    and the identity is `Path.refl`. -/
structure MonodromyAction (cov : CoveringMap E B) (b : B) where
  /-- The action on fibers -/
  act : Path b b → Fiber cov b → Fiber cov b
  /-- Identity: refl acts trivially -/
  act_refl : ∀ f, act (Path.refl b) f = f
  /-- Composition: trans acts as sequential monodromy -/
  act_trans : ∀ γ₁ γ₂ f, act (Path.trans γ₁ γ₂) f = act γ₂ (act γ₁ f)

/-- Construct the canonical monodromy action from a covering map. -/
noncomputable def MonodromyAction.ofCovering (cov : CoveringMap E B) (b : B) :
    MonodromyAction cov b where
  act := monodromy cov
  act_refl := monodromy_refl cov
  act_trans := monodromy_trans cov

/-! ## 3. Deck transformations -/

/-- A deck transformation is an automorphism of the total space that commutes
    with the covering projection. -/
structure DeckTransformation (cov : CoveringMap E B) where
  toFun : E → E
  inv : E → E
  left_inv : ∀ e, inv (toFun e) = e
  right_inv : ∀ e, toFun (inv e) = e
  commutes : ∀ e, cov.proj (toFun e) = cov.proj e

namespace DeckTransformation

variable {E B : Type u} {cov : CoveringMap E B}

/-- A deck transformation maps a `Step` in `E` to another `Step` in `E`,
    preserving the projection to `B`.  Uses `congrArg` on the step proof. -/
noncomputable def mapStep (φ : DeckTransformation cov) (s : Step E) : Step E where
  src := φ.toFun s.src
  tgt := φ.toFun s.tgt
  proof := _root_.congrArg φ.toFun s.proof

/-- A deck transformation maps a `Path` in `E` to another `Path` in `E`,
    preserving the projection to `B`.  This uses the same step-mapping
    mechanism as `Path.congrArg`. -/
noncomputable def mapPath (φ : DeckTransformation cov) {a b : E}
    (p : Path a b) : Path (φ.toFun a) (φ.toFun b) :=
  Path.congrArg φ.toFun p

/-- The projection of a deck-transformed path has the same underlying equality
    as the original projected path (up to commutes). -/
theorem proj_mapPath_proof (φ : DeckTransformation cov) {a b : E}
    (p : Path a b) :
    cov.proj (φ.toFun a) = cov.proj (φ.toFun b) := by
  rw [φ.commutes a, φ.commutes b]
  exact _root_.congrArg cov.proj p.proof

/-- Deck transformations preserve `RwEq`: if `RwEq p q` in `E`,
    then `RwEq (φ.mapPath p) (φ.mapPath q)`. -/
noncomputable def mapPath_preserves_rweq (φ : DeckTransformation cov)
    {a b : E} {p q : Path a b} (h : RwEq p q) :
    RwEq (mapPath φ p) (mapPath φ q) := by
  simpa [mapPath] using
    (rweq_congrArg_of_rweq (f := φ.toFun) (p := p) (q := q) h)

/-- Composition of deck transformations. -/
noncomputable def comp (φ ψ : DeckTransformation cov) : DeckTransformation cov where
  toFun := φ.toFun ∘ ψ.toFun
  inv := ψ.inv ∘ φ.inv
  left_inv e := by simp [Function.comp, φ.left_inv, ψ.left_inv]
  right_inv e := by simp [Function.comp, φ.right_inv, ψ.right_inv]
  commutes e := by simp [Function.comp, φ.commutes, ψ.commutes]

/-- The identity deck transformation. -/
noncomputable def id : DeckTransformation cov where
  toFun := _root_.id
  inv := _root_.id
  left_inv _ := rfl
  right_inv _ := rfl
  commutes _ := rfl

/-- Composition with `Path.trans`: mapping a composite path equals composing
    the mapped paths via `Path.trans`.  This connects deck transformations
    directly to the `Path.trans` structure. -/
theorem mapPath_trans (φ : DeckTransformation cov)
    {a b c : E} (p : Path a b) (q : Path b c) :
    mapPath φ (Path.trans p q) =
      Path.trans (mapPath φ p) (mapPath φ q) := by
  simp [mapPath]

/-- Mapping preserves symmetry of paths. -/
theorem mapPath_symm (φ : DeckTransformation cov)
    {a b : E} (p : Path a b) :
    mapPath φ (Path.symm p) = Path.symm (mapPath φ p) := by
  simp [mapPath]

end DeckTransformation

/-! ## 4. Stabilizers -/

/-- The stabilizer subgroup: loops in the base whose monodromy fixes a
    chosen basepoint `e₀` in the fiber.  Expressed as a predicate on loops
    (a subgroup of π₁(B, b₀) modulo `RwEq`).  Every loop satisfies it
    (`monodromy_eq_self`); `GraphCovering.Stabilizes` is the notion that can fail. -/
noncomputable def stabilizerSubgroup (cov : CoveringMap E B)
    (b₀ : B) (e₀ : Fiber cov b₀) (γ : Path b₀ b₀) : Prop :=
  monodromy cov γ e₀ = e₀

/-- The stabilizer is closed under `Path.trans` (group multiplication). -/
theorem stabilizerSubgroup_trans (cov : CoveringMap E B)
    {b₀ : B} {e₀ : Fiber cov b₀}
    {γ₁ γ₂ : Path b₀ b₀}
    (h₁ : stabilizerSubgroup cov b₀ e₀ γ₁)
    (h₂ : stabilizerSubgroup cov b₀ e₀ γ₂) :
    stabilizerSubgroup cov b₀ e₀ (Path.trans γ₁ γ₂) := by
  unfold stabilizerSubgroup at *
  rw [monodromy_trans cov γ₁ γ₂ e₀, h₁, h₂]

/-- The stabilizer contains `Path.refl` (the identity element). -/
theorem stabilizerSubgroup_refl (cov : CoveringMap E B)
    {b₀ : B} {e₀ : Fiber cov b₀} :
    stabilizerSubgroup cov b₀ e₀ (Path.refl b₀) := by
  unfold stabilizerSubgroup
  exact monodromy_refl cov e₀

/-- The stabilizer is closed under `Path.symm` (group inversion). -/
theorem stabilizerSubgroup_symm (cov : CoveringMap E B)
    {b₀ : B} {e₀ : Fiber cov b₀}
    {γ : Path b₀ b₀}
    (h : stabilizerSubgroup cov b₀ e₀ γ) :
    stabilizerSubgroup cov b₀ e₀ (Path.symm γ) := by
  rcases e₀ with ⟨e, he⟩
  unfold stabilizerSubgroup monodromy
  apply Subtype.ext
  rfl

/-- The stabilizer is `RwEq`-saturated: if `γ₁` stabilizes `e₀` and
    `RwEq γ₁ γ₂`, then `γ₂` also stabilizes `e₀`. -/
theorem stabilizerSubgroup_rweq (cov : CoveringMap E B)
    {b₀ : B} {e₀ : Fiber cov b₀}
    {γ₁ γ₂ : Path b₀ b₀}
    (h : stabilizerSubgroup cov b₀ e₀ γ₁)
    (hr : RwEq γ₁ γ₂) :
    stabilizerSubgroup cov b₀ e₀ γ₂ := by
  unfold stabilizerSubgroup at *
  rw [← monodromy_rweq_invariant cov hr e₀]
  exact h

/-- Membership in the stabilizer means that the monodromy fixes the basepoint.  This
    unfolds the definition.  The classification of coverings by stabilizers is
    `classification_same_stabilizer` below. -/
theorem classification_sketch (cov : CoveringMap E B)
    {b₀ : B} {e₀ : Fiber cov b₀}
    (γ : Path b₀ b₀) :
    stabilizerSubgroup cov b₀ e₀ γ ↔ monodromy cov γ e₀ = e₀ :=
  Iff.rfl

/-! ## 5. Coverings of a graph

Now the base is a graph: a type `B` of vertices and a type `R a b` of edges from `a` to
`b`, which may join different vertices.  A covering is given by its fibers and, for every
edge, the bijection between the fibers over its ends that sends a point to the end of the
unique lift of the edge starting there. -/

/-- A covering of the graph `R` on `B`: over every edge `r` from `a` to `b` and every point
of the fiber over `a` there is one lift of `r` that starts at the point, and it ends at
`act r x`; over every point of the fiber over `b` there is one lift that ends there, and it
starts at `actInv r y`.  This is the description of a covering by the action on its fibers
(Hatcher, *Algebraic Topology*, Section 1.3). -/
structure GraphCovering {B : Type u} (R : B → B → Type v) where
  /-- The fiber over a vertex. -/
  fib : B → Type u
  /-- The end of the lift that starts at a given point. -/
  act : {a b : B} → R a b → fib a → fib b
  /-- The start of the lift that ends at a given point. -/
  actInv : {a b : B} → R a b → fib b → fib a
  /-- The lift that ends at the end of the lift from `x` starts at `x`. -/
  actInv_act : ∀ {a b : B} (r : R a b) (x : fib a), actInv r (act r x) = x
  /-- The lift that starts at the start of the lift to `y` ends at `y`. -/
  act_actInv : ∀ {a b : B} (r : R a b) (y : fib b), act r (actInv r y) = y

/-- Edge paths in a graph; edges may be crossed in both directions. -/
inductive EdgePath {B : Type u} (R : B → B → Type v) (a : B) : B → Type (max u v) where
  | nil : EdgePath R a a
  | fwd {b c : B} (w : EdgePath R a b) (r : R b c) : EdgePath R a c
  | bwd {b c : B} (w : EdgePath R a b) (r : R c b) : EdgePath R a c

namespace EdgePath

variable {B : Type u} {R : B → B → Type v}

/-- Concatenation of edge paths. -/
def append {a b : B} (w : EdgePath R a b) : {c : B} → EdgePath R b c → EdgePath R a c
  | _, nil => w
  | _, fwd w' r => fwd (append w w') r
  | _, bwd w' r => bwd (append w w') r

/-- The reversed edge path. -/
def reverse {a : B} : {b : B} → EdgePath R a b → EdgePath R b a
  | _, nil => nil
  | _, fwd w r => append (bwd nil r) (reverse w)
  | _, bwd w r => append (fwd nil r) (reverse w)

end EdgePath

namespace GraphCovering

variable {B : Type u} {R : B → B → Type v}

/-- The end of the lift of an edge path that starts at a given point. -/
def transport (P : GraphCovering R) {a : B} : {b : B} → EdgePath R a b → P.fib a → P.fib b
  | _, .nil, x => x
  | _, .fwd w r, x => P.act r (P.transport w x)
  | _, .bwd w r, x => P.actInv r (P.transport w x)

theorem transport_append (P : GraphCovering R) {a b c : B} (w : EdgePath R a b)
    (w' : EdgePath R b c) (x : P.fib a) :
    P.transport (w.append w') x = P.transport w' (P.transport w x) := by
  induction w' with
  | nil => rfl
  | fwd w' r ih => exact _root_.congrArg (P.act r) ih
  | bwd w' r ih => exact _root_.congrArg (P.actInv r) ih

theorem transport_reverse (P : GraphCovering R) {a b : B} (w : EdgePath R a b)
    (x : P.fib a) : P.transport w.reverse (P.transport w x) = x := by
  induction w with
  | nil => rfl
  | fwd w r ih =>
      rw [EdgePath.reverse, transport_append]
      show P.transport w.reverse (P.actInv r (P.act r (P.transport w x))) = x
      rw [P.actInv_act, ih]
  | bwd w r ih =>
      rw [EdgePath.reverse, transport_append]
      show P.transport w.reverse (P.act r (P.actInv r (P.transport w x))) = x
      rw [P.act_actInv, ih]

/-- The loop `w` lifts to a loop at `x`. -/
def Stabilizes (P : GraphCovering R) {b : B} (x : P.fib b) (w : EdgePath R b b) : Prop :=
  P.transport w x = x

/-- Every point of the total space can be reached from `x₀` by the lift of an edge path. -/
def ConnectedFrom (P : GraphCovering R) {b₀ : B} (x₀ : P.fib b₀) : Prop :=
  ∀ (b : B) (x : P.fib b), ∃ w : EdgePath R b₀ b, P.transport w x₀ = x

/-- An isomorphism of coverings: bijections of the fibers that respect the lifts of
edges. -/
structure Iso (P Q : GraphCovering R) where
  /-- The map on each fiber. -/
  toFun : (b : B) → P.fib b → Q.fib b
  /-- The inverse map on each fiber. -/
  invFun : (b : B) → Q.fib b → P.fib b
  /-- Left inverse law. -/
  left_inv : ∀ b x, invFun b (toFun b x) = x
  /-- Right inverse law. -/
  right_inv : ∀ b y, toFun b (invFun b y) = y
  /-- Lifts of edges go to lifts of edges. -/
  map_act : ∀ {a b : B} (r : R a b) (x : P.fib a), toFun b (P.act r x) = Q.act r (toFun a x)

/-- An isomorphism respects the lifts of edge paths. -/
theorem Iso.map_transport {P Q : GraphCovering R} (φ : Iso P Q) {a b : B}
    (w : EdgePath R a b) (x : P.fib a) :
    φ.toFun b (P.transport w x) = Q.transport w (φ.toFun a x) := by
  induction w with
  | nil => rfl
  | fwd w r ih => exact (φ.map_act r _).trans (_root_.congrArg (Q.act r) ih)
  | bwd w r ih =>
      show φ.toFun _ (P.actInv r (P.transport w x)) = Q.actInv r (Q.transport w (φ.toFun _ x))
      rw [← ih, ← Q.actInv_act r (φ.toFun _ (P.actInv r (P.transport w x))), ← φ.map_act,
        P.act_actInv]

/-- If the loops that fix `x₀` also fix `y₀`, two edge paths that take `x₀` to the same
point take `y₀` to the same point. -/
theorem transport_eq_of_stabilizes {P Q : GraphCovering R} {b₀ : B} {x₀ : P.fib b₀}
    {y₀ : Q.fib b₀} (h : ∀ w, P.Stabilizes x₀ w → Q.Stabilizes y₀ w) {b : B}
    (w w' : EdgePath R b₀ b) (hw : P.transport w x₀ = P.transport w' x₀) :
    Q.transport w y₀ = Q.transport w' y₀ := by
  have h₁ : P.Stabilizes x₀ (w.append w'.reverse) := by
    show P.transport _ x₀ = x₀
    rw [transport_append, hw, transport_reverse]
  have h₂ : Q.transport (w.append w'.reverse) y₀ = y₀ := h _ h₁
  rw [transport_append] at h₂
  -- transport along the reversed path is injective
  have inj : ∀ {a c : B} (v : EdgePath R a c) (p q : Q.fib c),
      Q.transport v.reverse p = Q.transport v.reverse q → p = q := by
    intro a c v
    induction v with
    | nil => exact fun _ _ e => e
    | fwd v r ih =>
        intro p q e
        rw [EdgePath.reverse, transport_append, transport_append] at e
        have e' : Q.actInv r p = Q.actInv r q := ih _ _ e
        rw [← Q.act_actInv r p, e', Q.act_actInv]
    | bwd v r ih =>
        intro p q e
        rw [EdgePath.reverse, transport_append, transport_append] at e
        have e' : Q.act r p = Q.act r q := ih _ _ e
        rw [← Q.actInv_act r p, e', Q.actInv_act]
  apply inj w'
  rw [h₂, transport_reverse]

end GraphCovering

/-- **Uniqueness in the classification of coverings** (Hatcher, Proposition 1.37, for
    graphs).  Let `P` and `Q` be connected coverings of a graph with points `x₀` and `y₀`
    over `b₀`.  If the same loops at `b₀` lift to loops at `x₀` and at `y₀`, there is an
    isomorphism of coverings that takes `x₀` to `y₀`. -/
theorem classification_same_stabilizer {B : Type u} {R : B → B → Type v}
    (P Q : GraphCovering R) {b₀ : B} (x₀ : P.fib b₀) (y₀ : Q.fib b₀)
    (hP : P.ConnectedFrom x₀) (hQ : Q.ConnectedFrom y₀)
    (h_stab : ∀ w : EdgePath R b₀ b₀, P.Stabilizes x₀ w ↔ Q.Stabilizes y₀ w) :
    ∃ φ : GraphCovering.Iso P Q, φ.toFun b₀ x₀ = y₀ := by
  have hPQ := fun {b : B} => GraphCovering.transport_eq_of_stabilizes (b := b)
    (fun w => (h_stab w).mp)
  have hQP := fun {b : B} => GraphCovering.transport_eq_of_stabilizes (b := b)
    (fun w => (h_stab w).mpr)
  let f : (b : B) → P.fib b → Q.fib b := fun b x =>
    Q.transport (Classical.choose (hP b x)) y₀
  let k : (b : B) → Q.fib b → P.fib b := fun b y =>
    P.transport (Classical.choose (hQ b y)) x₀
  -- the value of `f` can be computed with any path to `x`
  have hf : ∀ {b : B} (w : EdgePath R b₀ b), f b (P.transport w x₀) = Q.transport w y₀ :=
    fun {b} w => hPQ _ _ (Classical.choose_spec (hP b (P.transport w x₀)))
  have hk : ∀ {b : B} (w : EdgePath R b₀ b), k b (Q.transport w y₀) = P.transport w x₀ :=
    fun {b} w => hQP _ _ (Classical.choose_spec (hQ b (Q.transport w y₀)))
  refine ⟨⟨f, k, ?_, ?_, ?_⟩, hf .nil⟩
  · intro b x
    obtain ⟨w, rfl⟩ := hP b x
    rw [hf, hk]
  · intro b y
    obtain ⟨w, rfl⟩ := hQ b y
    rw [hk, hf]
  · intro a b r x
    obtain ⟨w, rfl⟩ := hP a x
    rw [hf]
    exact hf (.fwd w r)

/-- Conversely, an isomorphism that takes `x₀` to `y₀` identifies the loops that lift to
    loops there. -/
theorem GraphCovering.Iso.stabilizes_iff {B : Type u} {R : B → B → Type v}
    {P Q : GraphCovering R} (φ : GraphCovering.Iso P Q) {b₀ : B} (x₀ : P.fib b₀)
    (w : EdgePath R b₀ b₀) :
    P.Stabilizes x₀ w ↔ Q.Stabilizes (φ.toFun b₀ x₀) w := by
  unfold GraphCovering.Stabilizes
  rw [← φ.map_transport]
  constructor
  · intro h
    rw [h]
  · intro h
    rw [← φ.left_inv b₀ (P.transport w x₀), h, φ.left_inv]

/-- The connected double covering of the circle, as a graph with one vertex and one
    edge: the edge exchanges the two points of the fiber. -/
def circleDoubleCover : GraphCovering (fun _ _ : Unit => Unit) where
  fib := fun _ => Bool
  act := fun _ => not
  actInv := fun _ => not
  actInv_act := fun _ x => by cases x <;> rfl
  act_actInv := fun _ x => by cases x <;> rfl

/-- The double covering is connected, and the loop that runs once around the circle does not
    lift to a loop.  So it is not isomorphic to the covering of the circle by itself,
    where every loop lifts. -/
theorem circleDoubleCover_spec :
    circleDoubleCover.ConnectedFrom (b₀ := ()) true ∧
      ¬ circleDoubleCover.Stabilizes (b := ()) true (.fwd .nil ()) := by
  constructor
  · intro b x
    cases b
    cases x
    · exact ⟨.fwd .nil (), rfl⟩
    · exact ⟨.nil, rfl⟩
  · intro h
    exact Bool.noConfusion h

end ComputationalPaths
