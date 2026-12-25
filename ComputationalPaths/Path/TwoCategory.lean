/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.DoubleGroupoid

/-!
# Path 2-Category Structure

A 2-category is a bicategory whose composition of 1-cells is strictly associative and
unital and whose associator and unitors are identities.  This module defines 2-categories
in this way, on top of `WeakBicategory`, and shows that computational paths form one:
`Path.trans` concatenates traces, so its laws hold as equations of raw paths.

## Key Results

- `Path1Cell`/`Path2Cell`: explicit `Path`-based 1/2-cells for the path 2-category.
- `TwoCategory`: a (strict) 2-category, extending `WeakBicategory`.
- `pathTwoCategory`: the computational-path 2-category.
- `commutativeMonoidTwoCategory`: a commutative monoid as the 2-cells on one object, an
  example whose 2-cells carry data.
- `twistedBicategory_not_strict`: a bicategory with an associator that is not an identity.
- `pathTwoCategory_to_weakBicategory`: compatibility with `weakBicategory`.

## References

- Johnson and Yau, *2-Dimensional Categories*, Definition 2.3.2 and Proposition 2.3.4
- Leinster, "Higher Operads, Higher Categories"
- HoTT Book, Chapter 2
-/

namespace ComputationalPaths
namespace Path

/-! ## Two-category interface -/

universe u v w

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- A 2-category: a bicategory where composition of 1-cells is strictly associative and
unital, and where the associator and the unitors are identity 2-cells.  The last three
fields are heterogeneous equalities, because the two sides have the same type only after
the strict laws are used.  The laws for 2-cells, the pentagon and the triangle are fields
of `WeakBicategory`. -/
structure TwoCategory.{u_1, u_2} (Obj : Type u) extends WeakBicategory.{_, u_1,
    u_2} (Obj := Obj) where
  /-- Composition of 1-cells is associative. -/
  comp_assoc :
    ∀ {a b c d : Obj} (f : Hom a b) (g : Hom b c) (h : Hom c d),
      comp (comp f g) h = comp f (comp g h)
  /-- Identities are left units for 1-cells. -/
  id_comp : ∀ {a b : Obj} (f : Hom a b), comp (id₁ a) f = f
  /-- Identities are right units for 1-cells. -/
  comp_id : ∀ {a b : Obj} (f : Hom a b), comp f (id₁ b) = f
  /-- The associator is an identity. -/
  assoc_eq_id :
    ∀ {a b c d : Obj} (f : Hom a b) (g : Hom b c) (h : Hom c d),
      HEq (assoc f g h) (id₂ (comp (comp f g) h))
  /-- The left unitor is an identity. -/
  leftUnitor_eq_id : ∀ {a b : Obj} (f : Hom a b), HEq (leftUnitor f) (id₂ f)
  /-- The right unitor is an identity. -/
  rightUnitor_eq_id : ∀ {a b : Obj} (f : Hom a b), HEq (rightUnitor f) (id₂ f)

namespace TwoCategory

variable {Obj : Type u}

/-- Left route of Mac Lane's pentagon in a `TwoCategory`. -/
noncomputable def pentagonLeftRoute (C : TwoCategory (Obj := Obj))
    {a b c d e : Obj}
    (f : C.Hom a b) (g : C.Hom b c) (h : C.Hom c d) (k : C.Hom d e) :
    C.TwoCell (C.comp (C.comp (C.comp f g) h) k)
      (C.comp f (C.comp g (C.comp h k))) :=
  C.vcomp
    (C.vcomp (C.whiskerRight k (C.assoc f g h))
      (C.assoc f (C.comp g h) k))
    (C.whiskerLeft f (C.assoc g h k))

/-- Right route of Mac Lane's pentagon in a `TwoCategory`. -/
noncomputable def pentagonRightRoute (C : TwoCategory (Obj := Obj))
    {a b c d e : Obj}
    (f : C.Hom a b) (g : C.Hom b c) (h : C.Hom c d) (k : C.Hom d e) :
    C.TwoCell (C.comp (C.comp (C.comp f g) h) k)
      (C.comp f (C.comp g (C.comp h k))) :=
  C.vcomp (C.assoc (C.comp f g) h k) (C.assoc f g (C.comp h k))

/-- Left route of Mac Lane's triangle in a `TwoCategory`. -/
noncomputable def triangleLeftRoute (C : TwoCategory (Obj := Obj))
    {a b c : Obj} (f : C.Hom a b) (g : C.Hom b c) :
    C.TwoCell (C.comp (C.comp f (C.id₁ b)) g) (C.comp f g) :=
  C.vcomp
    (C.assoc f (C.id₁ b) g)
    (C.whiskerLeft f (C.leftUnitor g))

/-- Right route of Mac Lane's triangle in a `TwoCategory`. -/
noncomputable def triangleRightRoute (C : TwoCategory (Obj := Obj))
    {a b c : Obj} (f : C.Hom a b) (g : C.Hom b c) :
    C.TwoCell (C.comp (C.comp f (C.id₁ b)) g) (C.comp f g) :=
  C.whiskerRight g (C.rightUnitor f)

/-- Pentagon coherence as a computational-path 3-cell between the two composites of
associators. -/
noncomputable def pentagon_path (C : TwoCategory (Obj := Obj))
    {a b c d e : Obj}
    (f : C.Hom a b) (g : C.Hom b c) (h : C.Hom c d) (k : C.Hom d e) :
    CellPath (pentagonLeftRoute C f g h k) (pentagonRightRoute C f g h k) :=
  Path.stepChain (_root_.congrArg PLift.up
    ((C.pentagon_left f g h k).trans (C.pentagon_right f g h k).symm))

/-- Triangle coherence as a computational-path 3-cell between the two composites of the
associator and the unitors. -/
noncomputable def triangle_path (C : TwoCategory (Obj := Obj))
    {a b c : Obj} (f : C.Hom a b) (g : C.Hom b c) :
    CellPath (triangleLeftRoute C f g) (triangleRightRoute C f g) :=
  Path.stepChain (_root_.congrArg PLift.up
    ((C.triangle_left f g).trans (C.triangle_right f g).symm))

/-- Explicit computational-path witness for the pentagon identity. -/
noncomputable def pentagonPath (C : TwoCategory (Obj := Obj))
    {a b c d e : Obj}
    (f : C.Hom a b) (g : C.Hom b c) (h : C.Hom c d) (k : C.Hom d e) :
    CellPath (pentagonLeftRoute C f g h k) (pentagonRightRoute C f g h k) :=
  C.pentagon_path f g h k

/-- Explicit computational-path witness for the triangle identity. -/
noncomputable def trianglePath (C : TwoCategory (Obj := Obj))
    {a b c : Obj} (f : C.Hom a b) (g : C.Hom b c) :
    CellPath (triangleLeftRoute C f g) (triangleRightRoute C f g) :=
  C.triangle_path f g

/-- Unfolded form of `pentagonLeftRoute`. -/
theorem pentagonLeftRoute_def (C : TwoCategory (Obj := Obj))
    {a b c d e : Obj}
    (f : C.Hom a b) (g : C.Hom b c) (h : C.Hom c d) (k : C.Hom d e) :
    pentagonLeftRoute C f g h k =
      C.vcomp
        (C.vcomp (C.whiskerRight k (C.assoc f g h))
          (C.assoc f (C.comp g h) k))
        (C.whiskerLeft f (C.assoc g h k)) := by
  rfl

/-- Unfolded form of `pentagonRightRoute`. -/
theorem pentagonRightRoute_def (C : TwoCategory (Obj := Obj))
    {a b c d e : Obj}
    (f : C.Hom a b) (g : C.Hom b c) (h : C.Hom c d) (k : C.Hom d e) :
    pentagonRightRoute C f g h k =
      C.vcomp (C.assoc (C.comp f g) h k) (C.assoc f g (C.comp h k)) := by
  rfl

/-- Unfolded form of `triangleLeftRoute`. -/
theorem triangleLeftRoute_def (C : TwoCategory (Obj := Obj))
    {a b c : Obj} (f : C.Hom a b) (g : C.Hom b c) :
    triangleLeftRoute C f g =
      C.vcomp
        (C.assoc f (C.id₁ b) g)
        (C.whiskerLeft f (C.leftUnitor g)) := by
  rfl

/-- Unfolded form of `triangleRightRoute`. -/
theorem triangleRightRoute_def (C : TwoCategory (Obj := Obj))
    {a b c : Obj} (f : C.Hom a b) (g : C.Hom b c) :
    triangleRightRoute C f g = C.whiskerRight g (C.rightUnitor f) := by
  rfl

/-- `pentagonPath` is the packaged pentagon coherence witness. -/
theorem pentagonPath_eq_pentagon_path (C : TwoCategory (Obj := Obj))
    {a b c d e : Obj}
    (f : C.Hom a b) (g : C.Hom b c) (h : C.Hom c d) (k : C.Hom d e) :
    pentagonPath C f g h k = C.pentagon_path f g h k := by
  rfl

/-- `trianglePath` is the packaged triangle coherence witness. -/
theorem trianglePath_eq_triangle_path (C : TwoCategory (Obj := Obj))
    {a b c : Obj} (f : C.Hom a b) (g : C.Hom b c) :
    trianglePath C f g = C.triangle_path f g := by
  rfl

/-- Vertical composition is associative in any `TwoCategory`. -/
theorem vcomp_assoc_apply (C : TwoCategory (Obj := Obj))
    {a b : Obj} {f g h i : C.Hom a b}
    (η : C.TwoCell f g) (θ : C.TwoCell g h) (ι : C.TwoCell h i) :
    C.vcomp (C.vcomp η θ) ι = C.vcomp η (C.vcomp θ ι) :=
  C.vcomp_assoc η θ ι

/-- Left identity for vertical composition in any `TwoCategory`. -/
theorem vcomp_left_id_apply (C : TwoCategory (Obj := Obj))
    {a b : Obj} {f g : C.Hom a b} (η : C.TwoCell f g) :
    C.vcomp (C.id₂ f) η = η :=
  C.vcomp_left_id η

/-- Right identity for vertical composition in any `TwoCategory`. -/
theorem vcomp_right_id_apply (C : TwoCategory (Obj := Obj))
    {a b : Obj} {f g : C.Hom a b} (η : C.TwoCell f g) :
    C.vcomp η (C.id₂ g) = η :=
  C.vcomp_right_id η

/-- Horizontal-right unit compatibility in any `TwoCategory`. -/
theorem hcomp_id_left_apply (C : TwoCategory (Obj := Obj))
    {a b c : Obj} {f g : C.Hom a b} {h : C.Hom b c}
    (η : C.TwoCell f g) :
    C.hcomp η (C.id₂ h) = C.whiskerRight h η :=
  C.hcomp_id_left η

/-- Horizontal-left unit compatibility in any `TwoCategory`. -/
theorem hcomp_id_right_apply (C : TwoCategory (Obj := Obj))
    {a b c : Obj} {f : C.Hom a b} {g h : C.Hom b c}
    (η : C.TwoCell g h) :
    C.hcomp (C.id₂ f) η = C.whiskerLeft f η :=
  C.hcomp_id_right η

/-- Interchange law between horizontal and vertical composition. -/
theorem interchange_apply (C : TwoCategory (Obj := Obj))
    {a b c : Obj} {f₀ f₁ f₂ : C.Hom a b} {g₀ g₁ g₂ : C.Hom b c}
    (η₁ : C.TwoCell f₀ f₁) (η₂ : C.TwoCell f₁ f₂)
    (θ₁ : C.TwoCell g₀ g₁) (θ₂ : C.TwoCell g₁ g₂) :
    C.vcomp (C.hcomp η₁ θ₁) (C.hcomp η₂ θ₂) =
      C.hcomp (C.vcomp η₁ η₂) (C.vcomp θ₁ θ₂) :=
  C.interchange η₁ η₂ θ₁ θ₂

end TwoCategory

/-! ## Path 2-category -/

/-- 0-cells in the path 2-category are points of the underlying type. -/
abbrev Path0Cell (A : Type u) : Type u :=
  A

/-- 1-cells in the path 2-category are computational paths. -/
abbrev Path1Cell {A : Type u} (a b : A) : Type u :=
  Path a b

/-- 2-cells in the path 2-category are rewrite equalities (propositional). -/
abbrev Path2Cell {A : Type u} {a b : A} (p q : Path a b) : Prop :=
  Nonempty (RwEq (A := A) (a := a) (b := b) p q)

/-- The 2-category carried by computational paths.  Its 1-cells are raw paths, whose
composition is strictly associative and unital. -/
noncomputable def pathTwoCategory (A : Type u) : TwoCategory (Obj := A) where
  toWeakBicategory := weakBicategory A
  comp_assoc := fun p q r => Path.trans_assoc p q r
  id_comp := fun p => Path.trans_refl_left p
  comp_id := fun p => Path.trans_refl_right p
  assoc_eq_id := fun _ _ _ => proof_irrel_heq _ _
  leftUnitor_eq_id := fun _ => proof_irrel_heq _ _
  rightUnitor_eq_id := fun _ => proof_irrel_heq _ _

/-- The underlying bicategory of the path 2-category is the standard path bicategory. -/
@[simp] theorem pathTwoCategory_to_weakBicategory (A : Type u) :
    (pathTwoCategory A).toWeakBicategory = weakBicategory A := by
  rfl

/-! ## Examples whose 2-cells carry data -/

section Examples

universe w'

variable {M : Type w'} {mul : M → M → M} {one : M}

/-- A commutative monoid as the 2-cells of a 2-category with one object and one 1-cell. -/
def commutativeMonoidTwoCategory (M : Type w') (mul : M → M → M) (one : M)
    (assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (one_mul : ∀ x, mul one x = x) (mul_one : ∀ x, mul x one = x)
    (comm : ∀ x y, mul x y = mul y x) : TwoCategory Unit where
  toWeakBicategory := twoFoldDeloopingBicategory M mul one assoc one_mul mul_one comm
  comp_assoc := fun _ _ _ => rfl
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc_eq_id := fun _ _ _ => HEq.rfl
  leftUnitor_eq_id := fun _ => HEq.rfl
  rightUnitor_eq_id := fun _ => HEq.rfl

end Examples

/-- The sign of the associator below: `-1` when all three 1-cells are the nontrivial one. -/
def associatorSign (x y z : Bool) : Bool := x && y && z

/-- One object, the group of order two as the 1-cells (`false` is the identity), and two
automorphisms, `1 = false` and `-1 = true`, of each 1-cell.  The associator is `-1` on the
nontrivial 1-cell three times.  This is the bicategory of the nontrivial 3-cocycle of the
group of order two. -/
def twistedBicategory : WeakBicategory.{0, 1, 1} Unit where
  Hom := fun _ _ => Bool
  TwoCell := fun x y => {_s : Bool // x = y}
  id₁ := fun _ => false
  comp := fun x y => x ^^ y
  id₂ := fun _ => ⟨false, rfl⟩
  vcomp := fun η θ => ⟨η.1 ^^ θ.1, η.2.trans θ.2⟩
  whiskerLeft := fun x _ _ η => ⟨η.1, _root_.congrArg (x ^^ ·) η.2⟩
  whiskerRight := fun x η => ⟨η.1, _root_.congrArg (· ^^ x) η.2⟩
  hcomp := fun η θ => ⟨η.1 ^^ θ.1, by rw [η.2, θ.2]⟩
  assoc := fun x y z => ⟨associatorSign x y z, Bool.xor_assoc x y z⟩
  leftUnitor := fun x => ⟨false, Bool.false_xor x⟩
  rightUnitor := fun x => ⟨false, Bool.xor_false x⟩
  pentagon := fun x y z t => ⟨associatorSign (x ^^ y) z t ^^ associatorSign x y (z ^^ t), by
    rw [Bool.xor_assoc, Bool.xor_assoc]⟩
  triangle := fun x y => ⟨false, by rw [Bool.xor_false]⟩
  vcomp_assoc := fun η θ ι => Subtype.ext (Bool.xor_assoc η.1 θ.1 ι.1)
  vcomp_left_id := fun η => Subtype.ext (Bool.false_xor η.1)
  vcomp_right_id := fun η => Subtype.ext (Bool.xor_false η.1)
  hcomp_id := fun _ _ => rfl
  interchange := fun η₁ η₂ θ₁ θ₂ => Subtype.ext (by
    show ((η₁.1 ^^ θ₁.1) ^^ (η₂.1 ^^ θ₂.1)) = ((η₁.1 ^^ η₂.1) ^^ (θ₁.1 ^^ θ₂.1))
    cases η₁.1 <;> cases η₂.1 <;> cases θ₁.1 <;> cases θ₂.1 <;> rfl)
  hcomp_id_left := fun η => Subtype.ext (Bool.xor_false η.1)
  hcomp_id_right := fun η => Subtype.ext (Bool.false_xor η.1)
  assocInv := fun x y z => ⟨associatorSign x y z, (Bool.xor_assoc x y z).symm⟩
  assoc_assocInv := fun x y z => Subtype.ext (Bool.xor_self (associatorSign x y z))
  assocInv_assoc := fun x y z => Subtype.ext (Bool.xor_self (associatorSign x y z))
  leftUnitorInv := fun x => ⟨false, (Bool.false_xor x).symm⟩
  leftUnitor_leftUnitorInv := fun _ => rfl
  leftUnitorInv_leftUnitor := fun _ => rfl
  rightUnitorInv := fun x => ⟨false, (Bool.xor_false x).symm⟩
  rightUnitor_rightUnitorInv := fun _ => rfl
  rightUnitorInv_rightUnitor := fun _ => rfl
  assoc_natural := by
    rintro _ _ _ _ x _ y _ z _ ⟨η, rfl⟩ ⟨θ, rfl⟩ ⟨ι, rfl⟩
    refine Subtype.ext ?_
    show (((η ^^ θ) ^^ ι) ^^ associatorSign x y z) =
      (associatorSign x y z ^^ (η ^^ (θ ^^ ι)))
    rw [Bool.xor_comm, Bool.xor_assoc η]
  leftUnitor_natural := fun η => Subtype.ext (Bool.xor_comm η.1 false)
  rightUnitor_natural := fun η => Subtype.ext (Bool.xor_comm η.1 false)
  pentagon_left := fun x y z t => Subtype.ext (by
    show ((associatorSign x y z ^^ associatorSign x (y ^^ z) t) ^^ associatorSign y z t) =
      (associatorSign (x ^^ y) z t ^^ associatorSign x y (z ^^ t))
    cases x <;> cases y <;> cases z <;> cases t <;> rfl)
  pentagon_right := fun _ _ _ _ => rfl
  triangle_left := fun x y => Subtype.ext (by
    show (associatorSign x false y ^^ false) = false
    cases x <;> cases y <;> rfl)
  triangle_right := fun _ _ => rfl

/-- `twistedBicategory` is not a 2-category, although its composition of 1-cells is strictly
associative and unital: its associator is not an identity. -/
theorem twistedBicategory_not_strict :
    ¬ ∃ C : TwoCategory Unit, C.toWeakBicategory = twistedBicategory := by
  rintro ⟨C, hC⟩
  have h : ∀ (W : WeakBicategory.{0, 1, 1} Unit), C.toWeakBicategory = W →
      ∀ (f g k : W.Hom () ()), HEq (W.assoc f g k) (W.id₂ (W.comp (W.comp f g) k)) := by
    rintro _ rfl f g k
    exact C.assoc_eq_id f g k
  have h' := h _ hC true true true
  have h'' : (⟨true, rfl⟩ : {_s : Bool // ((true ^^ true) ^^ true) = (true ^^ (true ^^ true))}) =
      ⟨false, rfl⟩ := eq_of_heq h'
  exact absurd (_root_.congrArg Subtype.val h'') (by decide)

end Path
end ComputationalPaths
