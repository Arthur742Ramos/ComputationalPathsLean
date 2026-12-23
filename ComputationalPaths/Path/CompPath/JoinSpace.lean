/-
# Join space via computational paths

Defines the join `X * Y` as the computational pushout of the projection maps
`X × Y → X` and `X × Y → Y`.  This provides canonical inclusions and a
`Path`-valued glue constructor without introducing axioms.

We develop functoriality, symmetry, associativity,
join with unit, join with empty, path algebra for glue paths,
transport along glue paths, and iterated joins.

`JoinSpace` is a quotient type without higher paths, so it is the set of components of the
homotopy join.  If both factors are inhabited it has one point (`joinSpace_unique`).

## Key Results

- `JoinSpace`: the join type.
- `JoinSpace.inl`/`JoinSpace.inr`: canonical inclusions.
- `JoinSpace.glue`: the join glue path.
- `JoinSpace.glueInv`: inverse glue path.
- `JoinSpace.glueTri`: triangle of glue paths.
- `joinMap`: functoriality of the join.
- `joinSymmMap`: symmetry of the join.
- `joinAssoc`: associativity, `(X * Y) * Z ≃ X * (Y * Z)`.
- `JoinUnit`: X * 1 via pushout, a cone.
- `joinEmptyEquiv`: the empty type is the unit of the join, `X * 0 ≃ X`.
- `iterJoin`: iterated join X^{*n}, with `X^{*0} = 0`.
- `iterJoinSuccEquiv`: `X^{*(n+1)} ≃ X * X^{*n}` for every `n`.

## References

- Hatcher, *Algebraic Topology*, §0.3
- HoTT Book, Chapter 8 (joins and spheres)
-/

import ComputationalPaths.Path.CompPath.PushoutCompPath
import ComputationalPaths.Path.Rewrite.SimpleEquiv

namespace ComputationalPaths
namespace Path
namespace CompPath

universe u

/-! ## Join space -/

/-- Join of `X` and `Y` as the computational pushout of the projections. -/
noncomputable def JoinSpace (X : Type u) (Y : Type u) : Type u :=
  Pushout (A := X) (B := Y) (C := X × Y) Prod.fst Prod.snd

namespace JoinSpace

variable {X : Type u} {Y : Type u}

/-- Left inclusion into the join. -/
noncomputable def inl (x : X) : JoinSpace X Y :=
  Pushout.inl (A := X) (B := Y) (C := X × Y) (f := Prod.fst) (g := Prod.snd) x

/-- Right inclusion into the join. -/
noncomputable def inr (y : Y) : JoinSpace X Y :=
  Pushout.inr (A := X) (B := Y) (C := X × Y) (f := Prod.fst) (g := Prod.snd) y

/-- Glue path connecting left and right points for each `(x, y)`. -/
noncomputable def glue (x : X) (y : Y) :
    Path (inl (X := X) (Y := Y) x) (inr (X := X) (Y := Y) y) :=
  Pushout.glue (A := X) (B := Y) (C := X × Y) (f := Prod.fst) (g := Prod.snd) (x, y)

/-- Inverse glue path from right to left. -/
noncomputable def glueInv (x : X) (y : Y) :
    Path (inr (X := X) (Y := Y) y) (inl (X := X) (Y := Y) x) :=
  Path.symm (glue x y)

/-- Triangle: glue(x,y) ⬝ glueInv(x',y) connects inl x to inl x'. -/
noncomputable def glueTri (x x' : X) (y : Y) :
    Path (inl (X := X) (Y := Y) x) (inl (X := X) (Y := Y) x') :=
  Path.trans (glue x y) (glueInv x' y)

/-- Dual triangle: glueInv(x,y) ⬝ glue(x,y') connects inr y to inr y'. -/
noncomputable def glueTriR (x : X) (y y' : Y) :
    Path (inr (X := X) (Y := Y) y) (inr (X := X) (Y := Y) y') :=
  Path.trans (glueInv x y) (glue x y')

/-- The glue path cancels with its inverse up to rewrite equivalence. -/
noncomputable def glue_cancel_rweq (x : X) (y : Y) :
    RwEq (Path.trans (glue x y) (Path.symm (glue x y)))
      (Path.refl (inl (X := X) (Y := Y) x)) :=
  rweq_cmpA_inv_right (glue x y)

/-- Path from glue(x,y) to glue(x,y) is refl. -/
theorem glue_self_toEq (x : X) (y : Y) :
    (Path.trans (glue x y) (Path.symm (glue x y))).toEq =
    (rfl : (inl x : JoinSpace X Y) = inl x) := by
  exact rweq_toEq (glue_cancel_rweq (X := X) (Y := Y) x y)

/-- `glueTri` is independent of the `Y` parameter at the `RwEq` level after step-chain wrapping. -/
noncomputable def glueTri_param_indep_rweq (x x' : X) (y y' : Y) :
    RwEq (Path.stepChain ((glueTri x x' y).toEq))
      (Path.stepChain ((glueTri x x' y').toEq)) := by
  apply rweq_of_eq
  exact _root_.congrArg Path.stepChain
    (Subsingleton.elim (glueTri x x' y).proof (glueTri x x' y').proof)

/-- All paths inl x → inl x' have the same proof (proof irrelevance). -/
theorem glueTri_proof_unique (x x' : X) (y y' : Y) :
    (glueTri x x' y).proof = (glueTri x x' y').proof := by
  simp

end JoinSpace

/-! ## Compatibility aliases -/

/-- Alias for the join space. -/
abbrev Join (X : Type u) (Y : Type u) : Type u := JoinSpace X Y

/-! ## Functoriality -/

/-- Functoriality of the join: maps `f : X₁ → X₂` and `g : Y₁ → Y₂`
    induce a map `X₁ * Y₁ → X₂ * Y₂`. -/
noncomputable def joinMap {X₁ X₂ Y₁ Y₂ : Type u}
    (f : X₁ → X₂) (g : Y₁ → Y₂) : JoinSpace X₁ Y₁ → JoinSpace X₂ Y₂ :=
  Quot.lift
    (fun s => match s with
      | Sum.inl x => JoinSpace.inl (X := X₂) (Y := Y₂) (f x)
      | Sum.inr y => JoinSpace.inr (X := X₂) (Y := Y₂) (g y))
    (fun a b r => by
      cases r with
      | glue c => exact (JoinSpace.glue (f c.1) (g c.2)).proof)

/-- The join map preserves left inclusions. -/
theorem joinMap_inl {X₁ X₂ Y₁ Y₂ : Type u}
    (f : X₁ → X₂) (g : Y₁ → Y₂) (x : X₁) :
    joinMap f g (JoinSpace.inl x) = JoinSpace.inl (f x) := rfl

/-- The join map preserves right inclusions. -/
theorem joinMap_inr {X₁ X₂ Y₁ Y₂ : Type u}
    (f : X₁ → X₂) (g : Y₁ → Y₂) (y : Y₁) :
    joinMap f g (JoinSpace.inr y) = JoinSpace.inr (g y) := rfl

/-- Join map composition law. -/
theorem joinMap_comp {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Type u}
    (f₁ : X₁ → X₂) (g₁ : Y₁ → Y₂)
    (f₂ : X₂ → X₃) (g₂ : Y₂ → Y₃)
    (z : JoinSpace X₁ Y₁) :
    joinMap f₂ g₂ (joinMap f₁ g₁ z) =
      joinMap (f₂ ∘ f₁) (g₂ ∘ g₁) z := by
  refine Quot.inductionOn z ?_
  intro s
  cases s <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- Path-level compatibility of `joinMap` composition on glue generators. -/
noncomputable def joinMap_comp_rweq {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Type u}
    (f₁ : X₁ → X₂) (g₁ : Y₁ → Y₂)
    (f₂ : X₂ → X₃) (g₂ : Y₂ → Y₃)
    (x : X₁) (y : Y₁) :
    RwEq
      (Path.congrArg (joinMap f₂ g₂)
        (Path.congrArg (joinMap f₁ g₁) (JoinSpace.glue (X := X₁) (Y := Y₁) x y)))
      (Path.congrArg (joinMap (f₂ ∘ f₁) (g₂ ∘ g₁))
        (JoinSpace.glue (X := X₁) (Y := Y₁) x y)) := by
  apply rweq_of_eq
  have hcomp :
      (fun z => joinMap f₂ g₂ (joinMap f₁ g₁ z)) =
        joinMap (f₂ ∘ f₁) (g₂ ∘ g₁) := by
    funext z
    exact joinMap_comp f₁ g₁ f₂ g₂ z
  calc
    Path.congrArg (joinMap f₂ g₂)
      (Path.congrArg (joinMap f₁ g₁) (JoinSpace.glue (X := X₁) (Y := Y₁) x y))
        =
      Path.congrArg (fun z => joinMap f₂ g₂ (joinMap f₁ g₁ z))
        (JoinSpace.glue (X := X₁) (Y := Y₁) x y) := by
          simp
    _ =
      Path.congrArg (joinMap (f₂ ∘ f₁) (g₂ ∘ g₁))
        (JoinSpace.glue (X := X₁) (Y := Y₁) x y) := by
          simp [hcomp]

/-- The identity join map is the identity function. -/
theorem joinMap_id {X Y : Type u} (z : JoinSpace X Y) :
    joinMap id id z = z := by
  refine Quot.inductionOn z ?_
  intro s
  cases s <;> rfl

/-- Path witness: joinMap id id is the identity. -/
noncomputable def joinMap_id_path {X Y : Type u} (z : JoinSpace X Y) :
    Path (joinMap (id : X → X) (id : Y → Y) z) z :=
  Path.stepChain (joinMap_id z)

/-! ## Symmetry of the join -/

/-- Symmetry map: X * Y → Y * X. -/
noncomputable def joinSymmMap {X Y : Type u} : JoinSpace X Y → JoinSpace Y X :=
  Quot.lift
    (fun s => match s with
      | Sum.inl x => JoinSpace.inr (X := Y) (Y := X) x
      | Sum.inr y => JoinSpace.inl (X := Y) (Y := X) y)
    (fun a b r => by
      cases r with
      | glue c => exact (JoinSpace.glueInv c.2 c.1).proof)

/-- Symmetry maps left to right. -/
theorem joinSymmMap_inl {X Y : Type u} (x : X) :
    joinSymmMap (JoinSpace.inl (X := X) (Y := Y) x) =
    JoinSpace.inr (X := Y) (Y := X) x := rfl

/-- Symmetry maps right to left. -/
theorem joinSymmMap_inr {X Y : Type u} (y : Y) :
    joinSymmMap (JoinSpace.inr (X := X) (Y := Y) y) =
    JoinSpace.inl (X := Y) (Y := X) y := rfl

/-- Double symmetry returns to the original element. -/
theorem joinSymmMap_involutive {X Y : Type u} (z : JoinSpace X Y) :
    joinSymmMap (joinSymmMap z) = z := by
  refine Quot.inductionOn z ?_
  intro s
  cases s <;> rfl

/-- Naturality of join symmetry with respect to join maps. -/
theorem joinSymmMap_nat {X₁ X₂ Y₁ Y₂ : Type u}
    (f : X₁ → X₂) (g : Y₁ → Y₂) (z : JoinSpace X₁ Y₁) :
    joinSymmMap (X := X₂) (Y := Y₂) (joinMap f g z) =
      joinMap g f (joinSymmMap (X := X₁) (Y := Y₁) z) := by
  refine Quot.inductionOn z ?_
  intro s
  cases s <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- Path-level naturality of symmetry on glue generators. -/
noncomputable def joinSymmMap_nat_rweq {X₁ X₂ Y₁ Y₂ : Type u}
    (f : X₁ → X₂) (g : Y₁ → Y₂) (x : X₁) (y : Y₁) :
    RwEq
      (Path.congrArg (joinSymmMap (X := X₂) (Y := Y₂))
        (Path.congrArg (joinMap f g) (JoinSpace.glue (X := X₁) (Y := Y₁) x y)))
      (Path.congrArg (joinMap g f)
        (Path.congrArg (joinSymmMap (X := X₁) (Y := Y₁))
          (JoinSpace.glue (X := X₁) (Y := Y₁) x y))) := by
  apply rweq_of_eq
  have hnat :
      (fun z => joinSymmMap (X := X₂) (Y := Y₂) (joinMap f g z)) =
        (fun z => joinMap g f (joinSymmMap (X := X₁) (Y := Y₁) z)) := by
    funext z
    exact joinSymmMap_nat f g z
  calc
    Path.congrArg (joinSymmMap (X := X₂) (Y := Y₂))
      (Path.congrArg (joinMap f g) (JoinSpace.glue (X := X₁) (Y := Y₁) x y))
        =
      Path.congrArg (fun z => joinSymmMap (X := X₂) (Y := Y₂) (joinMap f g z))
        (JoinSpace.glue (X := X₁) (Y := Y₁) x y) := by
          simp
    _ =
      Path.congrArg (fun z => joinMap g f (joinSymmMap (X := X₁) (Y := Y₁) z))
        (JoinSpace.glue (X := X₁) (Y := Y₁) x y) := by
          simp [hnat]
    _ =
      Path.congrArg (joinMap g f)
        (Path.congrArg (joinSymmMap (X := X₁) (Y := Y₁))
          (JoinSpace.glue (X := X₁) (Y := Y₁) x y)) := by
          simp

/-- Path witness of the double symmetry involution. -/
noncomputable def joinSymmMap_involutive_path {X Y : Type u} (z : JoinSpace X Y) :
    Path (joinSymmMap (joinSymmMap z)) z :=
  Path.stepChain (joinSymmMap_involutive z)

/-! ## Associativity of the join -/

/-- `(X * Y) * Z → X * (Y * Z)`: a point of a factor goes to the same point. -/
noncomputable def joinAssocMap {X Y Z : Type u} :
    JoinSpace (JoinSpace X Y) Z → JoinSpace X (JoinSpace Y Z) :=
  Quot.lift
    (fun s => match s with
      | Sum.inl w => Quot.lift
          (fun s => match s with
            | Sum.inl x => JoinSpace.inl x
            | Sum.inr y => JoinSpace.inr (JoinSpace.inl y))
          (fun a b r => by
            cases r with
            | glue c => exact (JoinSpace.glue c.1 (JoinSpace.inl c.2)).proof) w
      | Sum.inr z => JoinSpace.inr (JoinSpace.inr z))
    (fun a b r => by
      cases r with
      | glue c =>
        obtain ⟨w, z⟩ := c
        induction w using Quot.ind with
        | mk s =>
          cases s with
          | inl x => exact (JoinSpace.glue x (JoinSpace.inr z)).proof
          | inr y => exact _root_.congrArg JoinSpace.inr (JoinSpace.glue y z).proof)

/-- `X * (Y * Z) → (X * Y) * Z`. -/
noncomputable def joinAssocInv {X Y Z : Type u} :
    JoinSpace X (JoinSpace Y Z) → JoinSpace (JoinSpace X Y) Z :=
  Quot.lift
    (fun s => match s with
      | Sum.inl x => JoinSpace.inl (JoinSpace.inl x)
      | Sum.inr w => Quot.lift
          (fun s => match s with
            | Sum.inl y => JoinSpace.inl (JoinSpace.inr y)
            | Sum.inr z => JoinSpace.inr z)
          (fun a b r => by
            cases r with
            | glue c => exact (JoinSpace.glue (JoinSpace.inr c.1) c.2).proof) w)
    (fun a b r => by
      cases r with
      | glue c =>
        obtain ⟨x, w⟩ := c
        induction w using Quot.ind with
        | mk s =>
          cases s with
          | inl y => exact _root_.congrArg JoinSpace.inl (JoinSpace.glue x y).proof
          | inr z => exact (JoinSpace.glue (JoinSpace.inl x) z).proof)

/-- **The join is associative.** -/
noncomputable def joinAssoc (X Y Z : Type u) :
    SimpleEquiv (JoinSpace (JoinSpace X Y) Z) (JoinSpace X (JoinSpace Y Z)) where
  toFun := joinAssocMap
  invFun := joinAssocInv
  left_inv := by
    intro w
    induction w using Quot.ind with
    | mk s =>
      cases s with
      | inl w =>
        induction w using Quot.ind with
        | mk s => cases s <;> rfl
      | inr z => rfl
  right_inv := by
    intro w
    induction w using Quot.ind with
    | mk s =>
      cases s with
      | inl x => rfl
      | inr w =>
        induction w using Quot.ind with
        | mk s => cases s <;> rfl

/-- If both factors are inhabited, the join has one point.  This is all that is left of
the join in types without higher paths. -/
theorem joinSpace_unique {X Y : Type u} (x : X) (y : Y) (w : JoinSpace X Y) :
    w = JoinSpace.inl x := by
  induction w using Quot.ind with
  | mk s =>
    cases s with
    | inl x' => exact (JoinSpace.glueTri x' x y).proof
    | inr y' => exact (JoinSpace.glueInv x y').proof

/-! ## Join with unit -/

/-- Join with the unit type X * 1. -/
noncomputable def JoinUnit (X : Type u) : Type u := JoinSpace X PUnit'

/-- Left inclusion into X * 1. -/
noncomputable def joinUnitInl {X : Type u} (x : X) : JoinUnit X :=
  JoinSpace.inl x

/-- The cone point of X * 1. -/
noncomputable def joinUnitConePoint (X : Type u) : JoinUnit X :=
  JoinSpace.inr PUnit'.unit

/-- X * 1 is a cone: every point inl x is connected to the cone point. -/
noncomputable def joinUnitGlue {X : Type u} (x : X) :
    Path (joinUnitInl x) (joinUnitConePoint X) :=
  JoinSpace.glue x PUnit'.unit

/-- X * 1 is path-connected (the cone contracts to the cone point). -/
noncomputable instance joinUnit_connected {X : Type u} [Nonempty X] :
    IsPathConnected (JoinUnit X) where
  base := joinUnitConePoint X
  connected := fun z =>
    Path.stepChain (by
      refine Quot.inductionOn z ?_
      intro s
      cases s with
      | inl x => exact (joinUnitGlue x).proof.symm
      | inr u => cases u; rfl)

/-! ## Join with empty -/

/-- Join with the empty type. -/
noncomputable def JoinEmpty (X : Type u) : Type u := JoinSpace X PEmpty

/-- Left inclusion is the only way into X * 0. -/
noncomputable def joinEmptyInl {X : Type u} (x : X) : JoinEmpty X :=
  JoinSpace.inl x

/-- **The empty type is the unit of the join**: `X * 0 ≃ X`. -/
noncomputable def joinEmptyEquiv (X : Type u) : SimpleEquiv (JoinEmpty X) X where
  toFun := Quot.lift
    (fun s => match s with
      | Sum.inl x => x
      | Sum.inr e => e.elim)
    (fun a b r => by
      cases r with
      | glue c => exact c.2.elim)
  invFun := joinEmptyInl
  left_inv := by
    intro w
    induction w using Quot.ind with
    | mk s =>
      cases s with
      | inl x => rfl
      | inr e => exact e.elim
  right_inv := fun _ => rfl

/-- The one-point type is not a unit for the join: `X * 1` is a cone, and no bijection
relates it to `X` when `X` has two points. -/
theorem joinUnit_not_equiv {X : Type u} {x x' : X} (h : x ≠ x') :
    ¬ Nonempty (SimpleEquiv (JoinUnit X) X) := fun ⟨e⟩ =>
  h ((e.right_inv x).symm.trans
    ((_root_.congrArg e.toFun
      ((joinSpace_unique x PUnit'.unit (e.invFun x)).trans
        (joinSpace_unique x PUnit'.unit (e.invFun x')).symm)).trans (e.right_inv x')))

/-! ## Transport along glue paths -/

/-- Transport along a glue path in a constant family. -/
theorem joinSpace_transport_glue_const
    {X Y : Type u} (D : Type u) (x : X) (y : Y) (d : D) :
    Path.transport (D := fun _ : JoinSpace X Y => D) (JoinSpace.glue x y) d = d := by
  simp [Path.transport_const]

/-! ## Iterated join -/

/-- Iterated join: X^{*n} = X * X * ⋯ * X (n copies).  The join of no copies is the empty
type, the unit of the join (`joinEmptyEquiv`). -/
noncomputable def iterJoin (X : Type u) : Nat → Type u
  | 0 => PEmpty
  | 1 => X
  | Nat.succ (Nat.succ n) => JoinSpace X (iterJoin X (n + 1))

/-- X^{*0} = 0 (the empty type). -/
theorem iterJoin_zero (X : Type u) : iterJoin X 0 = PEmpty := rfl

/-- X^{*1} = X. -/
theorem iterJoin_one (X : Type u) : iterJoin X 1 = X := rfl

/-- X^{*2} = X * X. -/
theorem iterJoin_two (X : Type u) :
    iterJoin X 2 = JoinSpace X X := rfl

/-- Path witnesses for iterated join equalities. -/
noncomputable def iterJoin_zero_path (X : Type u) :
    Path (iterJoin X 0) PEmpty := Path.refl _

noncomputable def iterJoin_one_path (X : Type u) :
    Path (iterJoin X 1) X := Path.refl _

/-- `X^{*(n+1)} ≃ X * X^{*n}` for every `n`.  For `n = 0` this needs `X^{*0}` to be the unit
of the join. -/
noncomputable def iterJoinSuccEquiv (X : Type u) :
    (n : Nat) → SimpleEquiv (JoinSpace X (iterJoin X n)) (iterJoin X (n + 1))
  | 0 => joinEmptyEquiv X
  | _ + 1 => SimpleEquiv.refl _

end CompPath
end Path
end ComputationalPaths
