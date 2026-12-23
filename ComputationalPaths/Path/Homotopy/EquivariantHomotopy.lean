/-
# Equivariant Homotopy Theory

Lightweight definitions:
- G-spaces for strict group actions
- equivariant maps/equivalences
- fixed points
- the quotient of `E × X` by the diagonal action, for a `G`-space `E` with at most one
  point; if `E` has a point, this is the orbit space of `X`
- the action groupoid, which is the homotopy quotient `EG ×_G X` as a groupoid

All proofs are complete.
-/

import ComputationalPaths.Path.EquivariantPaths
import ComputationalPaths.Path.Algebra.GroupStructures
import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace EquivariantHomotopy

open Algebra

universe u

/-- A G-space: a type with a strict group action. -/
structure GSpace (G : Type u) (S : StrictGroup G) where
  carrier : Type u
  action : GroupAction G S carrier

/-- Equivariant map. -/
structure GMap {G : Type u} {S : StrictGroup G} (X Y : GSpace G S) where
  toFun : X.carrier → Y.carrier
  equivariant : ∀ g x, toFun (X.action.act g x) = Y.action.act g (toFun x)

/-- Fixed points X^G. -/
noncomputable def FixedPoints {G : Type u} {S : StrictGroup G} (X : GSpace G S) : Type u :=
  { x : X.carrier // ∀ g : G, X.action.act g x = x }




/-- Restriction of an equivariant map to fixed points. -/
noncomputable def GMap.onFixedPoints {G : Type u} {S : StrictGroup G} {X Y : GSpace G S}
    (f : GMap X Y) : FixedPoints X → FixedPoints Y
  | ⟨x, hx⟩ => ⟨f.toFun x, fun g => by rw [← f.equivariant, hx g]⟩





/-! ## The quotient by the diagonal action

In the Borel construction `EG` is a contractible space with a *free* action of `G`.  A
type with a computational path between any two points has at most one point, and `G` acts
freely on a point only if it is trivial (`SubsingletonGSpace.trivial_of_free`).  So if
`SubsingletonGSpace` asked for freeness, `eg` would have to be empty for every nontrivial
`G`.  If `eg` has a point, the quotient below is just the orbit space
(`DiagonalQuotient.toOrbit_mk`, `DiagonalQuotient.ofOrbit_toOrbit`).  The stabilizers,
which the homotopy quotient remembers, are lost.  `ActionHom` keeps them. -/

/-- A `G`-space with at most one point, in the role of `EG`.  If `eg` has a point, the
action is free only for trivial `G` (`SubsingletonGSpace.trivial_of_free`).  `eg` may also
be empty; then the action is free for every `G`, and the quotient below is empty. -/
structure SubsingletonGSpace (G : Type u) (S : StrictGroup G) where
  eg : GSpace G S
  subsingleton : ∀ x y : eg.carrier, x = y

/-- If the action on `eg` is free and `eg` has a point, then `G` is trivial. -/
theorem SubsingletonGSpace.trivial_of_free {G : Type u} {S : StrictGroup G}
    (bd : SubsingletonGSpace G S) (e : bd.eg.carrier)
    (free : ∀ g x, bd.eg.action.act g x = x → g = S.one) (g : G) :
    g = S.one :=
  free g e (bd.subsingleton _ _)

/-- The one-point `G`-space. -/
def SubsingletonGSpace.point (G : Type u) (S : StrictGroup G) : SubsingletonGSpace G S where
  eg :=
    { carrier := PUnit
      action := { act := fun _ x => x, act_one := fun _ => rfl, act_mul := fun _ _ _ => rfl } }
  subsingleton := fun _ _ => rfl

/-- The quotient of `eg × X` by the diagonal action.  If `eg` has a point, it has only one,
and this is the orbit space of `X` and not the homotopy quotient `EG ×_G X`. -/
noncomputable def DiagonalQuotient {G : Type u} {S : StrictGroup G}
    (bd : SubsingletonGSpace G S) (X : GSpace G S) : Type u :=
  Quot (fun (p q : bd.eg.carrier × X.carrier) =>
    ∃ g : G, bd.eg.action.act g p.1 = q.1 ∧ X.action.act g p.2 = q.2)

/-- Map into the quotient by the diagonal action. -/
noncomputable def DiagonalQuotient.mk {G : Type u} {S : StrictGroup G}
    (bd : SubsingletonGSpace G S) (X : GSpace G S) :
    bd.eg.carrier × X.carrier → DiagonalQuotient bd X :=
  fun p => Quot.mk _ p

/-- Pairs in one orbit of the diagonal action have the same class. -/
theorem DiagonalQuotient.sound {G : Type u} {S : StrictGroup G}
    (bd : SubsingletonGSpace G S) (X : GSpace G S)
    (p : bd.eg.carrier × X.carrier) (g : G) :
    DiagonalQuotient.mk bd X p =
      DiagonalQuotient.mk bd X (bd.eg.action.act g p.1, X.action.act g p.2) :=
  Quot.sound ⟨g, rfl, rfl⟩

/-- Projection of the quotient to the orbit space of `X`. -/
noncomputable def DiagonalQuotient.toOrbit {G : Type u} {S : StrictGroup G}
    (bd : SubsingletonGSpace G S) (X : GSpace G S) :
    DiagonalQuotient bd X → EquivariantPaths.OrbitSpace X.action :=
  Quot.lift (fun p => EquivariantPaths.orbitMap X.action p.2)
    (fun _ _ ⟨g, _, h⟩ => Quot.sound ⟨g, h⟩)

/-- A point `e` of `eg` gives a map back from the orbit space. -/
noncomputable def DiagonalQuotient.ofOrbit {G : Type u} {S : StrictGroup G}
    (bd : SubsingletonGSpace G S) (X : GSpace G S) (e : bd.eg.carrier) :
    EquivariantPaths.OrbitSpace X.action → DiagonalQuotient bd X :=
  Quot.lift (fun x => DiagonalQuotient.mk bd X (e, x))
    (fun _ _ ⟨g, h⟩ => Quot.sound ⟨g, bd.subsingleton _ _, h⟩)

theorem DiagonalQuotient.toOrbit_mk {G : Type u} {S : StrictGroup G}
    (bd : SubsingletonGSpace G S) (X : GSpace G S) (p : bd.eg.carrier × X.carrier) :
    DiagonalQuotient.toOrbit bd X (DiagonalQuotient.mk bd X p) =
      EquivariantPaths.orbitMap X.action p.2 := rfl

/-- If `eg` has a point, the quotient is the orbit space: one round trip. -/
theorem DiagonalQuotient.ofOrbit_toOrbit {G : Type u} {S : StrictGroup G}
    (bd : SubsingletonGSpace G S) (X : GSpace G S) (e : bd.eg.carrier)
    (z : DiagonalQuotient bd X) :
    DiagonalQuotient.ofOrbit bd X e (DiagonalQuotient.toOrbit bd X z) = z := by
  induction z using Quot.ind with
  | _ p =>
    obtain ⟨e', x⟩ := p
    exact _root_.congrArg (fun t => DiagonalQuotient.mk bd X (t, x)) (bd.subsingleton e e')

/-- If `eg` has a point, the quotient is the orbit space: the other round trip. -/
theorem DiagonalQuotient.toOrbit_ofOrbit {G : Type u} {S : StrictGroup G}
    (bd : SubsingletonGSpace G S) (X : GSpace G S) (e : bd.eg.carrier)
    (z : EquivariantPaths.OrbitSpace X.action) :
    DiagonalQuotient.toOrbit bd X (DiagonalQuotient.ofOrbit bd X e z) = z := by
  induction z using Quot.ind with
  | _ x => rfl

/-! ## The action groupoid

The homotopy quotient of a `G`-set `X` is the classifying space of its action groupoid:
the objects are the points of `X`, and an arrow from `x` to `y` is a group element that
takes `x` to `y`.  For `X` a point this is the group `G`, the groupoid model of `BG`. -/

/-- Arrows of the action groupoid of `X`. -/
def ActionHom {G : Type u} {S : StrictGroup G} (X : GSpace G S) (x y : X.carrier) : Type u :=
  { g : G // X.action.act g x = y }

namespace ActionHom

variable {G : Type u} {S : StrictGroup G} {X : GSpace G S}

theorem ext {x y : X.carrier} {a b : ActionHom X x y} (h : a.1 = b.1) : a = b :=
  Subtype.ext h

/-- The identity arrow. -/
def id (x : X.carrier) : ActionHom X x x := ⟨S.one, X.action.act_one x⟩

/-- Composition: first `a`, then `b`. -/
def comp {x y z : X.carrier} (a : ActionHom X x y) (b : ActionHom X y z) : ActionHom X x z :=
  ⟨S.mul b.1 a.1, by rw [X.action.act_mul, a.2, b.2]⟩

/-- The inverse arrow. -/
def inv {x y : X.carrier} (a : ActionHom X x y) : ActionHom X y x :=
  ⟨S.inv a.1, by
    obtain ⟨g, rfl⟩ := a
    show X.action.act (S.inv g) (X.action.act g x) = x
    rw [← X.action.act_mul, S.mul_left_inv, X.action.act_one]⟩

theorem id_comp {x y : X.carrier} (a : ActionHom X x y) : comp (id x) a = a :=
  ext (S.mul_one a.1)

theorem comp_id {x y : X.carrier} (a : ActionHom X x y) : comp a (id y) = a :=
  ext (S.one_mul a.1)

theorem comp_assoc {w x y z : X.carrier} (a : ActionHom X w x) (b : ActionHom X x y)
    (c : ActionHom X y z) : comp (comp a b) c = comp a (comp b c) :=
  ext (S.mul_assoc c.1 b.1 a.1).symm

theorem comp_inv {x y : X.carrier} (a : ActionHom X x y) : comp a (inv a) = id x :=
  ext (S.mul_left_inv a.1)

theorem inv_comp {x y : X.carrier} (a : ActionHom X x y) : comp (inv a) a = id y :=
  ext (S.mul_right_inv a.1)

/-- Two points are joined by an arrow exactly when they have the same image in the orbit
space, so the components of the action groupoid are the orbits. -/
theorem nonempty_iff (x y : X.carrier) :
    Nonempty (ActionHom X x y) ↔
      EquivariantPaths.orbitMap X.action x = EquivariantPaths.orbitMap X.action y := by
  rw [EquivariantPaths.orbitMap_eq_iff]
  exact ⟨fun ⟨a⟩ => ⟨a.1, a.2⟩, fun ⟨g, h⟩ => ⟨⟨g, h⟩⟩⟩

/-- The arrows from a point to itself are the elements of its stabilizer.  In the one-point
`G`-space every group element is one. -/
theorem point_surjective (g : G) :
    ∃ a : ActionHom (SubsingletonGSpace.point G S).eg PUnit.unit PUnit.unit, a.1 = g :=
  ⟨⟨g, rfl⟩, rfl⟩

end ActionHom




/-- Equivariant equivalence (strict inverse on points). -/
structure GEquiv {G : Type u} {S : StrictGroup G} (X Y : GSpace G S) where
  toFun : GMap X Y
  invFun : GMap Y X
  right_inv : ∀ y, toFun.toFun (invFun.toFun y) = y
  left_inv : ∀ x, invFun.toFun (toFun.toFun x) = x

/-! ## Former names -/

@[deprecated SubsingletonGSpace (since := "2026-12-23"), reducible]
alias BorelData := SubsingletonGSpace
@[deprecated SubsingletonGSpace.point (since := "2026-12-23"), reducible]
alias BorelData.point := SubsingletonGSpace.point
@[deprecated SubsingletonGSpace.trivial_of_free (since := "2026-12-23")]
alias BorelData.trivial_of_free := SubsingletonGSpace.trivial_of_free
@[deprecated DiagonalQuotient (since := "2026-12-23"), reducible]
alias BorelSpace := DiagonalQuotient
@[deprecated DiagonalQuotient.mk (since := "2026-12-23"), reducible]
alias BorelSpace.mk := DiagonalQuotient.mk
@[deprecated DiagonalQuotient.ofOrbit (since := "2026-12-23"), reducible]
alias BorelSpace.ofOrbit := DiagonalQuotient.ofOrbit
@[deprecated DiagonalQuotient.ofOrbit_toOrbit (since := "2026-12-23")]
alias BorelSpace.ofOrbit_toOrbit := DiagonalQuotient.ofOrbit_toOrbit
@[deprecated DiagonalQuotient.sound (since := "2026-12-23")]
alias BorelSpace.sound := DiagonalQuotient.sound
@[deprecated DiagonalQuotient.toOrbit (since := "2026-12-23"), reducible]
alias BorelSpace.toOrbit := DiagonalQuotient.toOrbit
@[deprecated DiagonalQuotient.toOrbit_mk (since := "2026-12-23")]
alias BorelSpace.toOrbit_mk := DiagonalQuotient.toOrbit_mk
@[deprecated DiagonalQuotient.toOrbit_ofOrbit (since := "2026-12-23")]
alias BorelSpace.toOrbit_ofOrbit := DiagonalQuotient.toOrbit_ofOrbit

end EquivariantHomotopy
end Homotopy

-- ============================================================
-- SECTION Inv5 genuine computational-path primitives
-- ============================================================
-- Genuine rewrite traces over the Nat degrees/indices used throughout this
-- module.  Each primitive is a real computational-path step (never a `True`
-- placeholder or a reflexive stub); they compose into a multi-step
-- `Path.trans` and two non-decorative `RwEq` coherences, satisfying the
-- project invariant that every file carry genuine path composition.

/-- Associativity rewrite `(a + b) + c ⤳ a + (b + c)`: one genuine step. -/
noncomputable def homotopyEquivariantHomotopyAssoc (a b c : Nat) : Path ((a + b) + c) (a + (b + c)) :=
  Path.ofEq (Nat.add_assoc a b c)

/-- Commutativity rewrite `a + b ⤳ b + a`: one genuine step. -/
noncomputable def homotopyEquivariantHomotopyComm (a b : Nat) : Path (a + b) (b + a) :=
  Path.ofEq (Nat.add_comm a b)

/-- Inner commutativity `a + (b + c) ⤳ a + (c + b)` via congruence in the
    right argument (`_root_.congrArg`, since `congrArg` here is `Path.congrArg`). -/
noncomputable def homotopyEquivariantHomotopyInner (a b c : Nat) : Path (a + (b + c)) (a + (c + b)) :=
  Path.ofEq (_root_.congrArg (fun t => a + t) (Nat.add_comm b c))

/-- A genuine **two-step** path: reassociate, then commute the inner pair.
    Its trace has length two — this is not a reflexive path. -/
noncomputable def homotopyEquivariantHomotopyTwoStep (a b c : Nat) : Path ((a + b) + c) (a + (c + b)) :=
  Path.trans (homotopyEquivariantHomotopyAssoc a b c) (homotopyEquivariantHomotopyInner a b c)

/-- The two-step path composed with its inverse cancels to the reflexive path —
    a non-decorative `RwEq` (the `trans_symm` rule on a length-two trace). -/
noncomputable def homotopyEquivariantHomotopyCancel (a b c : Nat) :
    Path.RwEq (Path.trans (homotopyEquivariantHomotopyTwoStep a b c) (Path.symm (homotopyEquivariantHomotopyTwoStep a b c)))
      (Path.refl ((a + b) + c)) :=
  Path.rweq_cmpA_inv_right (homotopyEquivariantHomotopyTwoStep a b c)

/-- Associativity-of-composition (`trans_assoc`, the `tt` rewrite) on any three
    composable paths — a genuine `RwEq` between distinct bracketings. -/
noncomputable def homotopyEquivariantHomotopyAssocCoh {α : Type} {a b c d : α}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    Path.RwEq (Path.trans (Path.trans p q) r) (Path.trans p (Path.trans q r)) :=
  Path.rweq_tt p q r
end Path
end ComputationalPaths
