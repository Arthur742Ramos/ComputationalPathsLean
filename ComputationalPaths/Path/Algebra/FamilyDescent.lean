/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Logic.Equiv.Defs

/-!
# Descent Theory

Families of types over a base, descent along a surjection, the Beck-Chevalley
condition for functions on finite sets, and invariant functions of a group
action. The conditions are stated with paths.

## Main results
- `descend`: a family with descent data along a surjection comes from the base
- `cocycle_unit`: the cocycle condition implies the unit condition
- `invariantEquiv`: G-invariant functions are the functions on the quotient
- `equalizer_descent`: functions on the base as functions that agree on the kernel pair
- `beck_chevalley`: the Beck-Chevalley condition holds for a pullback square
- `beck_chevalley_fails`: it can fail for a commutative square
-/

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace DescentDeep

universe u v w

/-! ## Descent along a surjection -/

section Descent

variable {X : Type u} {Y : Type v} (p : X → Y)

/-- Descent data for a family over `X`: identifications of the fibres over points with the same
image. -/
structure DescentDatum (E : X → Type w) where
  /-- The identifications. -/
  glue : ∀ {x x' : X}, p x = p x' → E x → E x'
  /-- The cocycle condition. -/
  cocycle : ∀ {x x' x'' : X} (h : p x = p x') (h' : p x' = p x'') (e : E x),
    Path (glue h' (glue h e)) (glue (h.trans h') e)
  /-- The identifications are injective. -/
  injective : ∀ {x x' : X} (h : p x = p x'), Function.Injective (glue h)

namespace DescentDatum

variable {p} {E : X → Type w} (D : DescentDatum p E)

/-- The cocycle condition and injectivity imply that a point is glued to itself by the
identity. -/
noncomputable def cocycle_unit (x : X) (e : E x) : Path (D.glue (rfl : p x = p x) e) e :=
  Path.stepChain (D.injective rfl (D.cocycle rfl rfl e).toEq)

/-- The pullback of a family over `Y` has descent data by transport. -/
noncomputable def pullback (F : Y → Type w) : DescentDatum p (fun x => F (p x)) where
  glue := fun h e => h ▸ e
  cocycle := fun {x x' x''} h h' e => Path.stepChain (by
    have key : ∀ (y y' y'' : Y) (h : y = y') (h' : y' = y'') (e : F y),
        (h' ▸ (h ▸ e : F y') : F y'') = (h.trans h' ▸ e : F y'') := by
      rintro y _ _ rfl rfl e
      rfl
    exact key _ _ _ h h' e)
  injective := fun {x x'} h e e' he => by
    have key : ∀ (y y' : Y) (h : y = y') (e e' : F y),
        (h ▸ e : F y') = (h ▸ e' : F y') → e = e' := by
      rintro y _ rfl e e' he
      exact he
    exact key _ _ h e e' he

/-- The family over `Y` of the compatible elements of the fibres. -/
def Descended (y : Y) : Type (max u w) :=
  { s : ∀ x, p x = y → E x // ∀ x x' (h : p x = y) (h' : p x' = y),
      D.glue (h.trans h'.symm) (s x h) = s x' h' }

/-- Descent is effective: the fibre of the new family over `p x` is the fibre of the old one
over `x`. -/
def descend (x : X) : D.Descended (p x) ≃ E x where
  toFun := fun s => s.1 x rfl
  invFun := fun e => ⟨fun _ h => D.glue h.symm e, fun _ _ h h' =>
    (D.cocycle h.symm (h.trans h'.symm) e).toEq⟩
  left_inv := fun s => Subtype.ext (funext fun x' => funext fun h => s.2 x x' rfl h)
  right_inv := fun e => (D.cocycle_unit x e).toEq

/-- The equivalence is compatible with the descent data. -/
theorem descend_glue {x x' : X} (h : p x = p x') (e : E x) :
    ((D.descend x).symm e).1 x' h.symm = D.glue h e := rfl

end DescentDatum

/-- Functions on the base of a surjection are the functions on the total space that agree on
points with the same image. -/
theorem equalizer_descent (hp : Function.Surjective p) {Z : Type w} (f : X → Z) :
    (∀ x x', p x = p x' → f x = f x') ↔ ∃! g : Y → Z, ∀ x, g (p x) = f x := by
  constructor
  · intro h
    refine ⟨fun y => f (hp y).choose, fun x => h _ _ (hp (p x)).choose_spec, ?_⟩
    intro g hg
    funext y
    calc g y = g (p (hp y).choose) := by rw [(hp y).choose_spec]
      _ = f (hp y).choose := hg _
  · rintro ⟨g, hg, _⟩ x x' h
    rw [← hg x, ← hg x', h]

end Descent

/-! ## Descent for a group action -/

section Invariant

variable {G : Type u} {X : Type v} [Group G] [MulAction G X] {Z : Type w}

/-- The functions that are invariant under the group. -/
structure InvariantMap (G : Type u) (X : Type v) [Group G] [MulAction G X] (Z : Type w) where
  /-- The function. -/
  toFun : X → Z
  /-- It is invariant. -/
  invariant : ∀ (g : G) x, toFun (g • x) = toFun x

/-- The invariant functions are the functions on the quotient. -/
def invariantEquiv : InvariantMap G X Z ≃ (MulAction.orbitRel.Quotient G X → Z) where
  toFun := fun f => Quotient.lift f.toFun (by
    rintro _ x ⟨g, rfl⟩
    exact f.invariant g x)
  invFun := fun f => ⟨fun x => f (Quotient.mk _ x), fun g x =>
    _root_.congrArg f (Quotient.sound ⟨g, rfl⟩)⟩
  left_inv := fun _ => rfl
  right_inv := fun f => funext (fun x => Quotient.inductionOn x (fun _ => rfl))

end Invariant

/-! ## The Beck-Chevalley condition -/

section BeckChevalley

/-- A commutative square of maps. -/
structure BCSquare (A : Type u) (B : Type u) (C : Type u) (D : Type u) where
  /-- The top map. -/
  top : A → B
  /-- The left map. -/
  left : A → C
  /-- The right map. -/
  right : B → D
  /-- The bottom map. -/
  bottom : C → D
  /-- It commutes. -/
  comm : ∀ a, Path (right (top a)) (bottom (left a))

/-- The square is a pullback: a point of `A` is a pair of points with the same image. -/
def BCSquare.IsPullback {A B C D : Type u} (S : BCSquare A B C D) : Prop :=
  ∀ b c, S.right b = S.bottom c → ∃! a, S.top a = b ∧ S.left a = c

/-- The direct image of a function: the sum over the fibres. -/
def pushforward {A B : Type u} [Fintype A] [DecidableEq B] (f : A → B) (φ : A → Int) (b : B) :
    Int :=
  ∑ a, if f a = b then φ a else 0

/-- The Beck-Chevalley condition: for a pullback square the two ways to move a function from
`C` to `B` agree. -/
noncomputable def beck_chevalley {A B C D : Type u} [Fintype A] [Fintype C] [DecidableEq B]
    [DecidableEq C] [DecidableEq D] (S : BCSquare A B C D) (h : S.IsPullback) (φ : C → Int)
    (b : B) :
    Path (pushforward S.top (fun a => φ (S.left a)) b) (pushforward S.bottom φ (S.right b)) :=
  Path.stepChain (by
    unfold pushforward
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun a _ => S.left a) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro a ha
      have h1 : S.top a = b := (Finset.mem_filter.1 ha).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [← (S.comm a).toEq, h1]⟩
    · intro a ha a' ha' e
      have h1 : S.top a = b := (Finset.mem_filter.1 ha).2
      have h2 : S.top a' = b := (Finset.mem_filter.1 ha').2
      exact (h b (S.left a) (by rw [← h1, (S.comm a).toEq])).unique ⟨h1, rfl⟩ ⟨h2, e.symm⟩
    · intro c hc
      have h1 : S.bottom c = S.right b := (Finset.mem_filter.1 hc).2
      obtain ⟨a, ⟨ha, hac⟩, _⟩ := h b c h1.symm
      exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, hac⟩)

/-- The square of the maps from two points to one point, with the pairs at the corner. -/
noncomputable def productSquare : BCSquare (Bool × Bool) Bool Bool Unit where
  top := Prod.fst
  left := Prod.snd
  right := fun _ => ()
  bottom := fun _ => ()
  comm := fun _ => Path.refl _

/-- It is a pullback, and a fibre of its top map has two points. -/
theorem productSquare_pullback : productSquare.IsPullback ∧
    pushforward productSquare.top (fun _ => 1) true = 2 :=
  ⟨fun b c _ => ⟨(b, c), ⟨rfl, rfl⟩, fun _ h => Prod.ext h.1 h.2⟩, by decide⟩

/-- The same square with only the pairs of equal points at the corner. -/
noncomputable def diagonalSquare : BCSquare Bool Bool Bool Unit where
  top := id
  left := id
  right := fun _ => ()
  bottom := fun _ => ()
  comm := fun _ => Path.refl _

/-- It commutes, but the Beck-Chevalley condition fails: the two sides are 1 and 2. -/
theorem beck_chevalley_fails :
    pushforward diagonalSquare.top (fun _ => 1) true = 1 ∧
      pushforward diagonalSquare.bottom (fun _ => 1) (diagonalSquare.right true) = 2 :=
  ⟨by decide, by decide⟩

end BeckChevalley

end DescentDeep
end Algebra
end Path
end ComputationalPaths
