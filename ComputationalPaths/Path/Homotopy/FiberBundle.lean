/-
# Fiber Bundles in the Computational Paths Framework

This module formalizes the set-level part of the theory of fiber bundles. A fiber
bundle is a map `p : E → B` that is locally trivial: around every point of B, the
total space E looks like a product B × F. Here there is no topology and no cover. We
record a map with a bijection of each fiber with F, the transition functions between
two such identifications, and structure groups.

## Mathematical Background

A fiber bundle with fiber F consists of:
- A total space E, base space B, and projection p : E → B
- For each point b : B, the fiber p⁻¹(b) is "equivalent" to F
- Local triviality: B is covered by open-like sets on which p is a product

The third condition is missing here. A "trivialization" below is a pair of mutually
inverse maps between each fiber and the model fiber F, chosen point by point. For
topological bundles use Mathlib's `FiberBundle`.

## Key Results

| Definition/Theorem | Statement |
|-------------------|-----------|
| `FiberBundleData` | Bundle projection with fiber identification |
| `FiberwiseTrivialization` | A map with a bijection of each fiber with F |
| `TransitionFunction` | Transition between two trivializations |
| `transition_cocycle` | Cocycle condition `g₁₃ = g₂₃ ∘ g₁₂` |
| `CocycleData.ofTrivializations` | Three trivializations satisfy it |
| `StructureGroup` | Group of fiber automorphisms |
| `structureGroup_id` | Identity is a structure group element |
| `structureGroup_comp` | Structure group is closed under composition |
| `structureGroup_inv` | Structure group is closed under inverses |
| `trivialBundle` | The trivial bundle B × F → B |
| `pullbackBundle` | Pullback of a bundle along a map |

## References

- Husemöller, "Fibre Bundles"
- Steenrod, "The Topology of Fibre Bundles"
- HoTT Book, Chapter 8
-/

import ComputationalPaths.Path.Homotopy.Fibration
import ComputationalPaths.Path.Rewrite.SimpleEquiv
import ComputationalPaths.Path.Rewrite.RwEq
import Batteries.Tactic.Alias

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace FiberBundle

open Fibration

universe u

/-! ## Fiber Bundle Data

A fiber bundle is given by a projection map together with a way to identify
each fiber with a model fiber F.
-/

/-- A map `E → B` with a bijection of each fiber with F.  The bijections are chosen point
by point; nothing says that they fit together locally. -/
structure FiberBundleData (B : Type u) (E : Type u) (F : Type u) where
  /-- The bundle projection. -/
  proj : E → B
  /-- Identification of the fiber over each point with F. -/
  fiberEquiv : (b : B) → SimpleEquiv (Fiber proj b) F

namespace FiberBundleData

variable {B : Type u} {E : Type u} {F : Type u}

/-- The fiber over a point b, as a subtype of E. -/
noncomputable def fiberAt (bd : FiberBundleData B E F) (b : B) : Type u :=
  Fiber bd.proj b

/-- Map from a fiber to the model fiber F. -/
noncomputable def fiberToModel (bd : FiberBundleData B E F) (b : B) :
    Fiber bd.proj b → F :=
  bd.fiberEquiv b

/-- Map from the model fiber F to a fiber. -/
noncomputable def modelToFiber (bd : FiberBundleData B E F) (b : B) :
    F → Fiber bd.proj b :=
  (bd.fiberEquiv b).invFun

/-- Round-trip from fiber through model and back is identity. -/
theorem fiber_roundtrip (bd : FiberBundleData B E F) (b : B)
    (x : Fiber bd.proj b) :
    bd.modelToFiber b (bd.fiberToModel b x) = x :=
  (bd.fiberEquiv b).left_inv x

/-- Round-trip from model through fiber and back is identity. -/
theorem model_roundtrip (bd : FiberBundleData B E F) (b : B)
    (f : F) : bd.fiberToModel b (bd.modelToFiber b f) = f :=
  (bd.fiberEquiv b).right_inv f

/-- `Path`-typed round-trip from fiber. -/
noncomputable def fiber_roundtrip_path (bd : FiberBundleData B E F) (b : B)
    (x : Fiber bd.proj b) :
    Path (bd.modelToFiber b (bd.fiberToModel b x)) x :=
  Path.stepChain (fiber_roundtrip bd b x)

/-- `Path`-typed round-trip from model. -/
noncomputable def model_roundtrip_path (bd : FiberBundleData B E F) (b : B)
    (f : F) : Path (bd.fiberToModel b (bd.modelToFiber b f)) f :=
  Path.stepChain (model_roundtrip bd b f)

end FiberBundleData

/-! ## Fiberwise trivializations

A local trivialization is a product decomposition of the total space over
an open subset of the base. Without a topology we only have the bijections of the
single fibers with F.
-/

/-- A map `E → B` with mutually inverse maps between each fiber and F.  This is the data
of `FiberBundleData`, unbundled.  It is not a local trivialization: there is no open set
and no continuity. -/
structure FiberwiseTrivialization (B : Type u) (E : Type u) (F : Type u) where
  /-- The bundle projection. -/
  proj : E → B
  /-- Forward map: fiber element to the model fiber. -/
  trivialize : (b : B) → Fiber proj b → F
  /-- Inverse map: model fiber to fiber element. -/
  untrivialize : (b : B) → F → Fiber proj b
  /-- Round-trip property (fiber → model → fiber). -/
  left_inv : ∀ (b : B) (x : Fiber proj b),
    untrivialize b (trivialize b x) = x
  /-- Round-trip property (model → fiber → model). -/
  right_inv : ∀ (b : B) (f : F),
    trivialize b (untrivialize b f) = f

namespace FiberwiseTrivialization

variable {B : Type u} {E : Type u} {F : Type u}

/-- The `SimpleEquiv` between the fiber over `b` and F. -/
noncomputable def toEquiv (lt : FiberwiseTrivialization B E F) (b : B) :
    SimpleEquiv (Fiber lt.proj b) F where
  toFun := lt.trivialize b
  invFun := lt.untrivialize b
  left_inv := lt.left_inv b
  right_inv := lt.right_inv b

/-- A fiberwise trivialization yields a `FiberBundleData`. -/
noncomputable def toFiberBundleData (lt : FiberwiseTrivialization B E F) :
    FiberBundleData B E F where
  proj := lt.proj
  fiberEquiv := lt.toEquiv

/-- `Path`-typed left inverse. -/
noncomputable def left_inv_path (lt : FiberwiseTrivialization B E F) (b : B)
    (x : Fiber lt.proj b) :
    Path (lt.untrivialize b (lt.trivialize b x)) x :=
  Path.stepChain (lt.left_inv b x)

/-- `Path`-typed right inverse. -/
noncomputable def right_inv_path (lt : FiberwiseTrivialization B E F) (b : B)
    (f : F) : Path (lt.trivialize b (lt.untrivialize b f)) f :=
  Path.stepChain (lt.right_inv b f)

end FiberwiseTrivialization

/-! ### Former name -/

@[deprecated FiberwiseTrivialization (since := "2026-12-23"), reducible]
alias LocalTrivializationSimple := FiberwiseTrivialization
@[deprecated FiberwiseTrivialization.left_inv_path (since := "2026-12-23"), reducible]
alias LocalTrivializationSimple.left_inv_path := FiberwiseTrivialization.left_inv_path
@[deprecated FiberwiseTrivialization.right_inv_path (since := "2026-12-23"), reducible]
alias LocalTrivializationSimple.right_inv_path := FiberwiseTrivialization.right_inv_path
@[deprecated FiberwiseTrivialization.toEquiv (since := "2026-12-23"), reducible]
alias LocalTrivializationSimple.toEquiv := FiberwiseTrivialization.toEquiv
@[deprecated FiberwiseTrivialization.toFiberBundleData (since := "2026-12-23"), reducible]
alias LocalTrivializationSimple.toFiberBundleData := FiberwiseTrivialization.toFiberBundleData

/-! ## Transition Functions

Given two trivializations of the same fibers, the transition function
describes how to pass from one trivialization to the other.
-/

/-- A transition function between two trivializations. -/
structure TransitionFunction (F : Type u) where
  /-- The transition map from F to F. -/
  toFun : F → F
  /-- The inverse transition map. -/
  invFun : F → F
  /-- Left inverse. -/
  left_inv : ∀ f, invFun (toFun f) = f
  /-- Right inverse. -/
  right_inv : ∀ f, toFun (invFun f) = f

namespace TransitionFunction

variable {F : Type u}

/-- The identity transition function. -/
noncomputable def id : TransitionFunction F where
  toFun := _root_.id
  invFun := _root_.id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Composition of transition functions. -/
noncomputable def comp (g h : TransitionFunction F) : TransitionFunction F where
  toFun := g.toFun ∘ h.toFun
  invFun := h.invFun ∘ g.invFun
  left_inv := fun f => by
    simp [Function.comp]
    rw [g.left_inv, h.left_inv]
  right_inv := fun f => by
    simp [Function.comp]
    rw [h.right_inv, g.right_inv]

/-- Inverse of a transition function. -/
noncomputable def inv (t : TransitionFunction F) : TransitionFunction F where
  toFun := t.invFun
  invFun := t.toFun
  left_inv := t.right_inv
  right_inv := t.left_inv

/-- Composition with identity on the left. -/
theorem id_comp (t : TransitionFunction F) :
    ∀ f, (comp id t).toFun f = t.toFun f :=
  fun _ => rfl

/-- Composition with identity on the right. -/
theorem comp_id (t : TransitionFunction F) :
    ∀ f, (comp t id).toFun f = t.toFun f :=
  fun _ => rfl

/-- Transition functions compose associatively on values. -/
theorem comp_assoc (g h k : TransitionFunction F) :
    ∀ f, (comp (comp g h) k).toFun f = (comp g (comp h k)).toFun f :=
  fun _ => rfl

/-- Composition with inverse gives identity. -/
theorem comp_inv (t : TransitionFunction F) :
    ∀ f, (comp t (inv t)).toFun f = f := by
  intro f
  simp [comp, inv, Function.comp]
  exact t.right_inv f

/-- Inverse composed with original gives identity. -/
theorem inv_comp (t : TransitionFunction F) :
    ∀ f, (comp (inv t) t).toFun f = f := by
  intro f
  simp [comp, inv, Function.comp]
  exact t.left_inv f

/-- `Path`-typed id_comp. -/
noncomputable def id_comp_path (t : TransitionFunction F) (f : F) :
    Path ((comp id t).toFun f) (t.toFun f) :=
  Path.stepChain (id_comp t f)

/-- `Path`-typed comp_id. -/
noncomputable def comp_id_path (t : TransitionFunction F) (f : F) :
    Path ((comp t id).toFun f) (t.toFun f) :=
  Path.stepChain (comp_id t f)

/-- `Path`-typed comp_inv. -/
noncomputable def comp_inv_path (t : TransitionFunction F) (f : F) :
    Path ((comp t (inv t)).toFun f) f :=
  Path.stepChain (comp_inv t f)

/-- `Path`-typed inv_comp. -/
noncomputable def inv_comp_path (t : TransitionFunction F) (f : F) :
    Path ((comp (inv t) t).toFun f) f :=
  Path.stepChain (inv_comp t f)

/-- `Path`-typed left inverse. -/
noncomputable def left_inv_path (t : TransitionFunction F) (f : F) :
    Path (t.invFun (t.toFun f)) f :=
  Path.stepChain (t.left_inv f)

/-- `Path`-typed right inverse. -/
noncomputable def right_inv_path (t : TransitionFunction F) (f : F) :
    Path (t.toFun (t.invFun f)) f :=
  Path.stepChain (t.right_inv f)

/-- `Path`-typed associativity of transition-function composition on values. -/
noncomputable def comp_assoc_path (g h k : TransitionFunction F) (f : F) :
    Path ((comp (comp g h) k).toFun f) ((comp g (comp h k)).toFun f) :=
  Path.stepChain (comp_assoc g h k f)

end TransitionFunction

/-- Transition function from the first trivialization to the second, over `b`: the
coordinate `f` in chart 1 goes to the coordinate of the same point in chart 2. -/
noncomputable def transitionSimple {B : Type u} {E : Type u} {F : Type u}
    (proj : E → B)
    (triv1 : (b : B) → Fiber proj b → F)
    (untriv1 : (b : B) → F → Fiber proj b)
    (triv2 : (b : B) → Fiber proj b → F)
    (untriv2 : (b : B) → F → Fiber proj b)
    (left1 : ∀ b x, untriv1 b (triv1 b x) = x)
    (right1 : ∀ b f, triv1 b (untriv1 b f) = f)
    (left2 : ∀ b x, untriv2 b (triv2 b x) = x)
    (right2 : ∀ b f, triv2 b (untriv2 b f) = f)
    (b : B) : TransitionFunction F where
  toFun := fun f => triv2 b (untriv1 b f)
  invFun := fun f => triv1 b (untriv2 b f)
  left_inv := fun f => by rw [left2, right1]
  right_inv := fun f => by rw [left1, right2]

/-- `Path`-typed left inverse for `transitionSimple`. -/
noncomputable def transitionSimple_left_inv_path {B : Type u} {E : Type u} {F : Type u}
    (proj : E → B)
    (triv1 : (b : B) → Fiber proj b → F)
    (untriv1 : (b : B) → F → Fiber proj b)
    (triv2 : (b : B) → Fiber proj b → F)
    (untriv2 : (b : B) → F → Fiber proj b)
    (left1 : ∀ b x, untriv1 b (triv1 b x) = x)
    (right1 : ∀ b f, triv1 b (untriv1 b f) = f)
    (left2 : ∀ b x, untriv2 b (triv2 b x) = x)
    (right2 : ∀ b f, triv2 b (untriv2 b f) = f)
    (b : B) (f : F) :
    Path
      ((transitionSimple proj triv1 untriv1 triv2 untriv2 left1 right1 left2 right2 b).invFun
        ((transitionSimple proj triv1 untriv1 triv2 untriv2 left1 right1 left2 right2 b).toFun f))
      f :=
  Path.stepChain
    ((transitionSimple proj triv1 untriv1 triv2 untriv2 left1 right1 left2 right2 b).left_inv f)

/-- `Path`-typed right inverse for `transitionSimple`. -/
noncomputable def transitionSimple_right_inv_path {B : Type u} {E : Type u} {F : Type u}
    (proj : E → B)
    (triv1 : (b : B) → Fiber proj b → F)
    (untriv1 : (b : B) → F → Fiber proj b)
    (triv2 : (b : B) → Fiber proj b → F)
    (untriv2 : (b : B) → F → Fiber proj b)
    (left1 : ∀ b x, untriv1 b (triv1 b x) = x)
    (right1 : ∀ b f, triv1 b (untriv1 b f) = f)
    (left2 : ∀ b x, untriv2 b (triv2 b x) = x)
    (right2 : ∀ b f, triv2 b (untriv2 b f) = f)
    (b : B) (f : F) :
    Path
      ((transitionSimple proj triv1 untriv1 triv2 untriv2 left1 right1 left2 right2 b).toFun
        ((transitionSimple proj triv1 untriv1 triv2 untriv2 left1 right1 left2 right2 b).invFun f))
      f :=
  Path.stepChain
    ((transitionSimple proj triv1 untriv1 triv2 untriv2 left1 right1 left2 right2 b).right_inv f)

/-! ## Cocycle Condition

For three trivializations, the transition functions satisfy
  g₁₃ = g₂₃ ∘ g₁₂
(the cocycle condition), where `gᵢⱼ` changes coordinates from chart i to chart j, as in
`transitionSimple`. Steenrod writes `gⱼᵢ` for this map, so his condition is
`gₖⱼ gⱼᵢ = gₖᵢ` (*The Topology of Fibre Bundles*, Section 2).
-/

/-- Cocycle data: three transition functions satisfying the cocycle condition. -/
structure CocycleData (F : Type u) where
  /-- Transition from chart 1 to chart 2. -/
  g12 : TransitionFunction F
  /-- Transition from chart 2 to chart 3. -/
  g23 : TransitionFunction F
  /-- Transition from chart 1 to chart 3. -/
  g13 : TransitionFunction F
  /-- The cocycle condition: g13 = g23 ∘ g12. -/
  cocycle : ∀ f, g13.toFun f = (TransitionFunction.comp g23 g12).toFun f

/-- `Path`-typed cocycle condition. -/
noncomputable def transition_cocycle {F : Type u} (cd : CocycleData F) (f : F) :
    Path (cd.g13.toFun f) ((TransitionFunction.comp cd.g23 cd.g12).toFun f) :=
  Path.stepChain (cd.cocycle f)

/-- The transition functions between three trivializations of one map satisfy the cocycle
condition. -/
noncomputable def CocycleData.ofTrivializations {B : Type u} {E : Type u} {F : Type u}
    (proj : E → B)
    (triv1 triv2 triv3 : (b : B) → Fiber proj b → F)
    (untriv1 untriv2 untriv3 : (b : B) → F → Fiber proj b)
    (left1 : ∀ b x, untriv1 b (triv1 b x) = x)
    (right1 : ∀ b f, triv1 b (untriv1 b f) = f)
    (left2 : ∀ b x, untriv2 b (triv2 b x) = x)
    (right2 : ∀ b f, triv2 b (untriv2 b f) = f)
    (left3 : ∀ b x, untriv3 b (triv3 b x) = x)
    (right3 : ∀ b f, triv3 b (untriv3 b f) = f)
    (b : B) : CocycleData F where
  g12 := transitionSimple proj triv1 untriv1 triv2 untriv2 left1 right1 left2 right2 b
  g23 := transitionSimple proj triv2 untriv2 triv3 untriv3 left2 right2 left3 right3 b
  g13 := transitionSimple proj triv1 untriv1 triv3 untriv3 left1 right1 left3 right3 b
  cocycle := fun f => by
    show triv3 b (untriv1 b f) = triv3 b (untriv2 b (triv2 b (untriv1 b f)))
    rw [left2]

/-- The order of the factors matters.  There are transition functions on a three-element
fiber that satisfy `g13 = g23 ∘ g12` but not `g13 = g12 ∘ g23`. -/
theorem cocycle_order_matters :
    ∃ cd : CocycleData (Fin 3),
      ∃ f, cd.g13.toFun f ≠ (TransitionFunction.comp cd.g12 cd.g23).toFun f := by
  let s : TransitionFunction (Fin 3) :=
    { toFun := fun x => if x = 0 then 1 else if x = 1 then 0 else 2
      invFun := fun x => if x = 0 then 1 else if x = 1 then 0 else 2
      left_inv := by decide
      right_inv := by decide }
  let t : TransitionFunction (Fin 3) :=
    { toFun := fun x => if x = 1 then 2 else if x = 2 then 1 else 0
      invFun := fun x => if x = 1 then 2 else if x = 2 then 1 else 0
      left_inv := by decide
      right_inv := by decide }
  exact ⟨⟨s, t, TransitionFunction.comp t s, fun _ => rfl⟩, 0, by decide⟩

/-- Trivial cocycle data where all transitions are identity. -/
noncomputable def trivialCocycle (F : Type u) : CocycleData F where
  g12 := TransitionFunction.id
  g23 := TransitionFunction.id
  g13 := TransitionFunction.id
  cocycle := fun _ => rfl

/-- `Path`-typed cocycle witness for the trivial cocycle. -/
noncomputable def trivialCocycle_path (F : Type u) (f : F) :
    Path
      ((trivialCocycle F).g13.toFun f)
      ((TransitionFunction.comp (trivialCocycle F).g23 (trivialCocycle F).g12).toFun f) :=
  transition_cocycle (trivialCocycle F) f

/-! ## Structure Group

The structure group of a fiber bundle is the group of self-equivalences of F
that appear as transition functions.
-/

/-- A structure group is a collection of fiber automorphisms closed under
    composition, inversion, and containing the identity. -/
structure StructureGroup (F : Type u) where
  /-- The underlying set of automorphisms. -/
  mem : TransitionFunction F → Prop
  /-- The identity is in the structure group. -/
  id_mem : mem TransitionFunction.id
  /-- Closed under composition. -/
  comp_mem : ∀ {g h}, mem g → mem h → mem (TransitionFunction.comp g h)
  /-- Closed under inverses. -/
  inv_mem : ∀ {g}, mem g → mem (TransitionFunction.inv g)

namespace StructureGroup

variable {F : Type u}

/-- The identity is a structure group element. -/
theorem structureGroup_id (G : StructureGroup F) :
    G.mem TransitionFunction.id :=
  G.id_mem

/-- Structure group is closed under composition. -/
theorem structureGroup_comp (G : StructureGroup F)
    {g h : TransitionFunction F} (hg : G.mem g) (hh : G.mem h) :
    G.mem (TransitionFunction.comp g h) :=
  G.comp_mem hg hh

/-- Structure group is closed under inverses. -/
theorem structureGroup_inv (G : StructureGroup F)
    {g : TransitionFunction F} (hg : G.mem g) :
    G.mem (TransitionFunction.inv g) :=
  G.inv_mem hg

/-- Membership predicate used by the maximal structure group:
it records explicit left/right inverse laws as data, not just truth. -/
def maximalWitness (g : TransitionFunction F) : Prop :=
  (∀ f, (TransitionFunction.comp (TransitionFunction.inv g) g).toFun f = f) ∧
  (∀ f, (TransitionFunction.comp g (TransitionFunction.inv g)).toFun f = f)

/-- The maximal structure group: all automorphisms of F. -/
noncomputable def maximal : StructureGroup F where
  mem := maximalWitness
  id_mem := by
    constructor
    · intro f
      exact TransitionFunction.inv_comp (t := TransitionFunction.id) f
    · intro f
      exact TransitionFunction.comp_inv (t := TransitionFunction.id) f
  comp_mem := by
    intro g h _hg _hh
    constructor
    · intro f
      exact TransitionFunction.inv_comp (t := TransitionFunction.comp g h) f
    · intro f
      exact TransitionFunction.comp_inv (t := TransitionFunction.comp g h) f
  inv_mem := by
    intro g _hg
    constructor
    · intro f
      exact TransitionFunction.inv_comp (t := TransitionFunction.inv g) f
    · intro f
      exact TransitionFunction.comp_inv (t := TransitionFunction.inv g) f

/-- The trivial structure group: only the identity. -/
noncomputable def trivial : StructureGroup F where
  mem := fun g => ∀ f, g.toFun f = f
  id_mem := fun _ => rfl
  comp_mem := fun hg hh f => by simp [TransitionFunction.comp, Function.comp, hh f, hg f]
  inv_mem := fun {g} hg f => by
    show g.invFun f = f
    have h1 := g.left_inv f
    have h2 := hg f
    rw [h2] at h1
    exact h1

end StructureGroup

/-! ## Trivial Bundle

The trivial bundle is the product projection B × F → B.
-/

/-- The trivial bundle B × F → B. -/
noncomputable def trivialBundle (B : Type u) (F : Type u) :
    FiberBundleData B (B × F) F where
  proj := Prod.fst
  fiberEquiv := fun b => {
    toFun := fun ⟨⟨_, f⟩, _⟩ => f
    invFun := fun f => ⟨⟨b, f⟩, rfl⟩
    left_inv := fun ⟨⟨b', f⟩, hb⟩ => by
      simp at hb
      subst hb
      rfl
    right_inv := fun _ => rfl
  }

/-- The trivial bundle has identity transition functions. -/
theorem trivialBundle_transition (B : Type u) (F : Type u) (b : B) :
    ∀ f : F, (trivialBundle B F).fiberToModel b
      ((trivialBundle B F).modelToFiber b f) = f :=
  fun f => (trivialBundle B F).model_roundtrip b f

/-- `Path`-typed trivial bundle transition. -/
noncomputable def trivialBundle_transition_path (B : Type u) (F : Type u) (b : B) (f : F) :
    Path ((trivialBundle B F).fiberToModel b
      ((trivialBundle B F).modelToFiber b f)) f :=
  Path.stepChain (trivialBundle_transition B F b f)

/-! ## Pullback Bundle

Given a bundle E → B and a map f : A → B, the pullback bundle f*E → A
has fibers (f*E)_a = E_{f(a)}.
-/

/-- The total space of a pullback bundle. -/
noncomputable def PullbackTotal {A : Type u} {B : Type u} {E : Type u}
    (f : A → B) (proj : E → B) : Type u :=
  { p : A × E // f p.1 = proj p.2 }

/-- Projection from pullback total space to A. -/
noncomputable def pullbackProj {A : Type u} {B : Type u} {E : Type u}
    (f : A → B) (proj : E → B) : PullbackTotal f proj → A :=
  fun ⟨p, _⟩ => p.1

/-- Fiber of the pullback over a point a is equivalent to the fiber over f(a). -/
noncomputable def pullbackFiberEquiv {A : Type u} {B : Type u} {E : Type u}
    (f : A → B) (proj : E → B) (a : A) :
    SimpleEquiv (Fiber (pullbackProj f proj) a) (Fiber proj (f a)) where
  toFun := fun ⟨⟨⟨a', e⟩, hfe⟩, ha⟩ => by
    simp [pullbackProj] at ha
    exact ⟨e, by rw [← hfe, ha]⟩
  invFun := fun ⟨e, he⟩ => ⟨⟨⟨a, e⟩, he.symm⟩, rfl⟩
  left_inv := fun ⟨⟨⟨a', e⟩, hfe⟩, ha⟩ => by
    simp [pullbackProj] at ha
    subst ha
    rfl
  right_inv := fun ⟨e, he⟩ => rfl

/-- Pullback of a fiber bundle along a map. -/
noncomputable def pullbackBundle {A : Type u} {B : Type u} {E : Type u} {F : Type u}
    (f : A → B) (bd : FiberBundleData B E F) :
    FiberBundleData A (PullbackTotal f bd.proj) F where
  proj := pullbackProj f bd.proj
  fiberEquiv := fun a =>
    SimpleEquiv.trans (pullbackFiberEquiv f bd.proj a) (bd.fiberEquiv (f a))

/-- `Path`-typed pullback fiber round-trip. -/
noncomputable def pullbackBundle_roundtrip_path {A : Type u} {B : Type u} {E : Type u} {F : Type u}
    (f : A → B) (bd : FiberBundleData B E F) (a : A) (x : Fiber (pullbackProj f bd.proj) a) :
    Path ((pullbackBundle f bd).modelToFiber a ((pullbackBundle f bd).fiberToModel a x)) x :=
  Path.stepChain ((pullbackBundle f bd).fiber_roundtrip a x)

/-! ## Additional computational-path bundle laws -/

/-- Identity transition map acts as a computational path witness. -/
noncomputable def transition_id_toFun_path {F : Type u} (f : F) :
    Path (TransitionFunction.id.toFun f) f :=
  Path.stepChain rfl

/-- Composition of transition maps is computationally tracked by a path witness. -/
noncomputable def transition_comp_toFun_path {F : Type u}
    (g h : TransitionFunction F) (f : F) :
    Path ((TransitionFunction.comp g h).toFun f) (g.toFun (h.toFun f)) :=
  Path.stepChain rfl

/-- Inverse-then-map transition route contracts to identity by computational path. -/
noncomputable def transition_inv_comp_toFun_path {F : Type u}
    (t : TransitionFunction F) (f : F) :
    Path ((TransitionFunction.comp (TransitionFunction.inv t) t).toFun f) f :=
  Path.trans
    (transition_comp_toFun_path (TransitionFunction.inv t) t f)
    (TransitionFunction.left_inv_path t f)

/-- Map-then-inverse transition route contracts to identity by computational path. -/
noncomputable def transition_comp_inv_toFun_path {F : Type u}
    (t : TransitionFunction F) (f : F) :
    Path ((TransitionFunction.comp t (TransitionFunction.inv t)).toFun f) f :=
  Path.trans
    (transition_comp_toFun_path t (TransitionFunction.inv t) f)
    (TransitionFunction.right_inv_path t f)

/-- Composition with an inverse and its reverse trace cancel coherently. -/
noncomputable def transition_comp_inv_cancel {F : Type u}
    (t : TransitionFunction F) (f : F) :
    RwEq
      (Path.trans (transition_comp_inv_toFun_path t f)
        (Path.symm (transition_comp_inv_toFun_path t f)))
      (Path.refl ((TransitionFunction.comp t
        (TransitionFunction.inv t)).toFun f)) :=
  rweq_cmpA_inv_right (transition_comp_inv_toFun_path t f)

/-- Trivial bundle fibers satisfy round-trip by computational path. -/
noncomputable def trivialBundle_fiber_roundtrip_path₂ (B : Type u) (F : Type u) (b : B)
    (x : Fiber (trivialBundle B F).proj b) :
    Path ((trivialBundle B F).modelToFiber b ((trivialBundle B F).fiberToModel b x)) x :=
  (trivialBundle B F).fiber_roundtrip_path b x

/-- Pullback bundle model points satisfy round-trip by computational path. -/
noncomputable def pullbackBundle_model_roundtrip_path {A : Type u} {B : Type u} {E : Type u} {F : Type u}
    (f : A → B) (bd : FiberBundleData B E F) (a : A) (y : F) :
    Path ((pullbackBundle f bd).fiberToModel a ((pullbackBundle f bd).modelToFiber a y)) y :=
  Path.stepChain ((pullbackBundle f bd).model_roundtrip a y)

/-! ## Summary

We have formalized:
- Maps with a bijection of each fiber with a model fiber
- Transition functions with composition, inversion, cocycle condition
- Structure groups (closed under id, comp, inv)
- Trivial bundles and pullback bundles
- Path witnesses for all key identities
-/

end FiberBundle
end Homotopy
end Path
end ComputationalPaths
