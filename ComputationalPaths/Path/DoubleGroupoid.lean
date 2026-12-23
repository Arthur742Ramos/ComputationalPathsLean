/-
# Double groupoids and the 2-groupoid of computational paths

In a double groupoid (Ehresmann; Brown and Spencer) there are two groupoids on the same
objects, one of horizontal and one of vertical arrows, and squares with four edges that
compose in both directions.  `EdgeDoubleGroupoid` is this notion.

The older name `DoubleGroupoid` belongs to a smaller structure: a weak 2-groupoid, whose
2-cells are squares with two edges only.  Computational paths and rewrite equalities form
one, `pathDoubleGroupoid`.

## Key Results

- `EdgeDoubleGroupoid`: horizontal arrows, vertical arrows, squares and the interchange law
- `commutingSquares`: the double groupoid of commuting squares of a groupoid
- `intSquares_not_all`: with the integers as edges, not every boundary has a square
- `pathEdgeDoubleGroupoid`: commuting squares of path classes
- `twoCell_iff_square`: a 2-cell between two paths is a square with constant vertical edges
- `edgelessSquares_iff`: a group gives squares without edges exactly when it is commutative
- `DoubleGroupoid`, `pathDoubleGroupoid`: the weak 2-groupoid of computational paths

## References

- Brown and Spencer, "Double groupoids and crossed modules"
- Leinster, "Higher Operads, Higher Categories"
-/

import ComputationalPaths.Path.Bicategory
import ComputationalPaths.Path.Rewrite.Quot
import ComputationalPaths.Path.Rewrite.TraceCollapse

namespace ComputationalPaths
namespace Path

/-! ## The weak 2-groupoid -/

universe u' v w

/-- A weak 2-groupoid, under an older name.  Its 2-cells have two edges, so this is not a
double groupoid; that notion is `EdgeDoubleGroupoid`.  The interchange law is the field
`interchange` of `WeakBicategory`. -/
structure DoubleGroupoid.{u_1, u_2} (Obj : Type u') extends WeakTwoGroupoid.{_, u_1, u_2} Obj

namespace DoubleGroupoid

open TwoCell

universe u

variable {A : Type u}
variable {a b c : A}

/-! ## Operations on the 2-cells of paths -/

/-- Vertical composition of 2-cells between paths. -/
@[simp] noncomputable def squareVComp {p q r : Path a b}
    (η : TwoCell (A := A) (a := a) (b := b) p q)
    (θ : TwoCell (A := A) (a := a) (b := b) q r) :
    TwoCell (A := A) (a := a) (b := b) p r :=
  TwoCell.comp (A := A) (a := a) (b := b) (p := p) (q := q) (r := r) η θ

/-- Horizontal composition of 2-cells between paths. -/
@[simp] noncomputable def squareHComp {f g : Path a b} {h k : Path b c}
    (η : TwoCell (A := A) (a := a) (b := b) f g)
    (θ : TwoCell (A := A) (a := b) (b := c) h k) :
    TwoCell (A := A) (a := a) (b := c)
      (Path.trans f h) (Path.trans g k) :=
  TwoCell.hcomp (A := A) (a := a) (b := b) (c := c)
    (f := f) (g := g) (h := h) (k := k) η θ

/-- Interchange law for the two compositions. -/
@[simp] theorem square_interchange
    {f₀ f₁ f₂ : Path a b} {g₀ g₁ g₂ : Path b c}
    (η₁ : TwoCell (A := A) (a := a) (b := b) f₀ f₁)
    (η₂ : TwoCell (A := A) (a := a) (b := b) f₁ f₂)
    (θ₁ : TwoCell (A := A) (a := b) (b := c) g₀ g₁)
    (θ₂ : TwoCell (A := A) (a := b) (b := c) g₁ g₂) :
    squareVComp (squareHComp η₁ θ₁) (squareHComp η₂ θ₂) =
      squareHComp (squareVComp η₁ η₂) (squareVComp θ₁ θ₂) :=
  TwoCell.comp_hcomp_hcomp (A := A) (a := a) (b := b) (c := c)
    (η₁ := η₁) (η₂ := η₂) (θ₁ := θ₁) (θ₂ := θ₂)

/-- Computational paths and their 2-cells, as a weak 2-groupoid. -/
noncomputable def pathDoubleGroupoid (A : Type u) : DoubleGroupoid (Obj := A) where
  toWeakTwoGroupoid := weakTwoGroupoid A

/-- The underlying bicategory is the standard bicategory of computational paths. -/
@[simp] theorem pathDoubleGroupoid_to_weakBicategory (A : Type u) :
    (pathDoubleGroupoid A).toWeakBicategory = weakBicategory A := by
  rfl

end DoubleGroupoid

/-! ## Double groupoids -/

/-- A groupoid on a type of objects, with strict laws. -/
structure EdgeGroupoid (Obj : Type u') where
  /-- Arrows. -/
  Hom : Obj → Obj → Type v
  /-- Identities. -/
  id : ∀ a, Hom a a
  /-- Composition, in diagrammatic order. -/
  comp : ∀ {a b c : Obj}, Hom a b → Hom b c → Hom a c
  /-- Inverses. -/
  inv : ∀ {a b : Obj}, Hom a b → Hom b a
  assoc : ∀ {a b c d : Obj} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    comp (comp f g) h = comp f (comp g h)
  id_comp : ∀ {a b : Obj} (f : Hom a b), comp (id a) f = f
  comp_id : ∀ {a b : Obj} (f : Hom a b), comp f (id b) = f
  comp_inv : ∀ {a b : Obj} (f : Hom a b), comp f (inv f) = id a
  inv_comp : ∀ {a b : Obj} (f : Hom a b), comp (inv f) f = id b

/-- A double groupoid: a groupoid `H` of horizontal and a groupoid `V` of vertical arrows on
the same objects, and squares with a top, a left, a right and a bottom edge.  Squares form a
groupoid under horizontal pasting (over `H`) and under vertical pasting (over `V`), and the
two compositions satisfy the interchange law.  The laws that compare squares with different
edges are heterogeneous equalities; the edges agree by the laws of `H` and `V`. -/
structure EdgeDoubleGroupoid (Obj : Type u') where
  /-- Horizontal arrows. -/
  H : EdgeGroupoid.{u', v} Obj
  /-- Vertical arrows. -/
  V : EdgeGroupoid.{u', v} Obj
  /-- Squares with the edges top, left, right and bottom. -/
  Square : ∀ {a b c d : Obj}, H.Hom a b → V.Hom a c → V.Hom b d → H.Hom c d → Type w
  /-- The square that is constant in the horizontal direction. -/
  hId : ∀ {a c : Obj} (l : V.Hom a c), Square (H.id a) l l (H.id c)
  /-- The square that is constant in the vertical direction. -/
  vId : ∀ {a b : Obj} (t : H.Hom a b), Square t (V.id a) (V.id b) t
  /-- Horizontal pasting along a common vertical edge. -/
  hComp : ∀ {a b c a' b' c' : Obj} {t : H.Hom a b} {t' : H.Hom b c}
    {l : V.Hom a a'} {m : V.Hom b b'} {r : V.Hom c c'} {s : H.Hom a' b'} {s' : H.Hom b' c'},
    Square t l m s → Square t' m r s' → Square (H.comp t t') l r (H.comp s s')
  /-- Vertical pasting along a common horizontal edge. -/
  vComp : ∀ {a b c d e f : Obj} {t : H.Hom a b} {m : H.Hom c d} {s : H.Hom e f}
    {l : V.Hom a c} {l' : V.Hom c e} {r : V.Hom b d} {r' : V.Hom d f},
    Square t l r m → Square m l' r' s → Square t (V.comp l l') (V.comp r r') s
  /-- Horizontal inverse. -/
  hInv : ∀ {a b c d : Obj} {t : H.Hom a b} {l : V.Hom a c} {r : V.Hom b d} {s : H.Hom c d},
    Square t l r s → Square (H.inv t) r l (H.inv s)
  /-- Vertical inverse. -/
  vInv : ∀ {a b c d : Obj} {t : H.Hom a b} {l : V.Hom a c} {r : V.Hom b d} {s : H.Hom c d},
    Square t l r s → Square s (V.inv l) (V.inv r) t
  hComp_assoc : ∀ {a b c d a' b' c' d' : Obj}
    {t : H.Hom a b} {t' : H.Hom b c} {t'' : H.Hom c d}
    {l : V.Hom a a'} {m : V.Hom b b'} {n : V.Hom c c'} {r : V.Hom d d'}
    {s : H.Hom a' b'} {s' : H.Hom b' c'} {s'' : H.Hom c' d'}
    (α : Square t l m s) (β : Square t' m n s') (γ : Square t'' n r s''),
    HEq (hComp (hComp α β) γ) (hComp α (hComp β γ))
  hId_hComp : ∀ {a b c d : Obj}
    {t : H.Hom a b} {l : V.Hom a c} {r : V.Hom b d} {s : H.Hom c d}
    (α : Square t l r s), HEq (hComp (hId l) α) α
  hComp_hId : ∀ {a b c d : Obj}
    {t : H.Hom a b} {l : V.Hom a c} {r : V.Hom b d} {s : H.Hom c d}
    (α : Square t l r s), HEq (hComp α (hId r)) α
  hComp_hInv : ∀ {a b c d : Obj}
    {t : H.Hom a b} {l : V.Hom a c} {r : V.Hom b d} {s : H.Hom c d}
    (α : Square t l r s), HEq (hComp α (hInv α)) (hId l)
  hInv_hComp : ∀ {a b c d : Obj}
    {t : H.Hom a b} {l : V.Hom a c} {r : V.Hom b d} {s : H.Hom c d}
    (α : Square t l r s), HEq (hComp (hInv α) α) (hId r)
  vComp_assoc : ∀ {a b c d e f g h : Obj}
    {t : H.Hom a b} {m : H.Hom c d} {n : H.Hom e f} {s : H.Hom g h}
    {l : V.Hom a c} {l' : V.Hom c e} {l'' : V.Hom e g}
    {r : V.Hom b d} {r' : V.Hom d f} {r'' : V.Hom f h}
    (α : Square t l r m) (β : Square m l' r' n) (γ : Square n l'' r'' s),
    HEq (vComp (vComp α β) γ) (vComp α (vComp β γ))
  vId_vComp : ∀ {a b c d : Obj}
    {t : H.Hom a b} {l : V.Hom a c} {r : V.Hom b d} {s : H.Hom c d}
    (α : Square t l r s), HEq (vComp (vId t) α) α
  vComp_vId : ∀ {a b c d : Obj}
    {t : H.Hom a b} {l : V.Hom a c} {r : V.Hom b d} {s : H.Hom c d}
    (α : Square t l r s), HEq (vComp α (vId s)) α
  vComp_vInv : ∀ {a b c d : Obj}
    {t : H.Hom a b} {l : V.Hom a c} {r : V.Hom b d} {s : H.Hom c d}
    (α : Square t l r s), HEq (vComp α (vInv α)) (vId t)
  vInv_vComp : ∀ {a b c d : Obj}
    {t : H.Hom a b} {l : V.Hom a c} {r : V.Hom b d} {s : H.Hom c d}
    (α : Square t l r s), HEq (vComp (vInv α) α) (vId s)
  /-- The two constant squares at a point agree. -/
  hId_id : ∀ a : Obj, hId (V.id a) = vId (H.id a)
  /-- Horizontally constant squares compose vertically. -/
  hId_comp : ∀ {a b c : Obj} (l : V.Hom a b) (l' : V.Hom b c),
    hId (V.comp l l') = vComp (hId l) (hId l')
  /-- Vertically constant squares compose horizontally. -/
  vId_comp : ∀ {a b c : Obj} (t : H.Hom a b) (t' : H.Hom b c),
    vId (H.comp t t') = hComp (vId t) (vId t')
  /-- The interchange law for a two-by-two array of squares. -/
  interchange : ∀ {a b c a' b' c' a'' b'' c'' : Obj}
    {t : H.Hom a b} {t' : H.Hom b c} {m : H.Hom a' b'} {m' : H.Hom b' c'}
    {s : H.Hom a'' b''} {s' : H.Hom b'' c''}
    {l : V.Hom a a'} {n : V.Hom b b'} {r : V.Hom c c'}
    {l' : V.Hom a' a''} {n' : V.Hom b' b''} {r' : V.Hom c' c''}
    (α : Square t l n m) (β : Square t' n r m')
    (γ : Square m l' n' s) (δ : Square m' n' r' s'),
    vComp (hComp α β) (hComp γ δ) = hComp (vComp α γ) (vComp β δ)

private theorem plift_heq {p q : Prop} (x : PLift p) (y : PLift q) : HEq x y := by
  have h : p = q := propext ⟨fun _ => y.down, fun _ => x.down⟩
  subst h
  exact heq_of_eq (Subsingleton.elim x y)

namespace EdgeGroupoid

variable {Obj : Type u'} (G : EdgeGroupoid.{u', v} Obj)

theorem square_hInv {a b c d : Obj} {t : G.Hom a b} {l : G.Hom a c} {r : G.Hom b d}
    {s : G.Hom c d} (h : G.comp t r = G.comp l s) :
    G.comp (G.inv t) l = G.comp r (G.inv s) := by
  have h1 : G.comp (G.inv t) (G.comp (G.comp t r) (G.inv s)) =
      G.comp (G.inv t) (G.comp (G.comp l s) (G.inv s)) := by rw [h]
  rw [G.assoc l, G.comp_inv, G.comp_id, G.assoc t, ← G.assoc (G.inv t), G.inv_comp,
    G.id_comp] at h1
  exact h1.symm

theorem square_vInv {a b c d : Obj} {t : G.Hom a b} {l : G.Hom a c} {r : G.Hom b d}
    {s : G.Hom c d} (h : G.comp t r = G.comp l s) :
    G.comp s (G.inv r) = G.comp (G.inv l) t := by
  have h1 : G.comp (G.inv l) (G.comp (G.comp t r) (G.inv r)) =
      G.comp (G.inv l) (G.comp (G.comp l s) (G.inv r)) := by rw [h]
  rw [G.assoc t, G.comp_inv, G.comp_id, G.assoc l, ← G.assoc (G.inv l), G.inv_comp,
    G.id_comp] at h1
  exact h1.symm

end EdgeGroupoid

/-- The double groupoid of commuting squares of a groupoid: there is one square with the
edges `t`, `l`, `r`, `s` if `t` followed by `r` equals `l` followed by `s`, and none
otherwise. -/
def commutingSquares {Obj : Type u'} (G : EdgeGroupoid.{u', v} Obj) :
    EdgeDoubleGroupoid.{u', v, 0} Obj where
  H := G
  V := G
  Square := fun t l r s => PLift (G.comp t r = G.comp l s)
  hId := fun l => ⟨(G.id_comp l).trans (G.comp_id l).symm⟩
  vId := fun t => ⟨(G.comp_id t).trans (G.id_comp t).symm⟩
  hComp := fun α β => ⟨by rw [G.assoc, β.down, ← G.assoc, α.down, G.assoc]⟩
  vComp := fun α β => ⟨by rw [← G.assoc, α.down, G.assoc, β.down, G.assoc]⟩
  hInv := fun α => ⟨G.square_hInv α.down⟩
  vInv := fun α => ⟨G.square_vInv α.down⟩
  hComp_assoc := fun _ _ _ => plift_heq _ _
  hId_hComp := fun _ => plift_heq _ _
  hComp_hId := fun _ => plift_heq _ _
  hComp_hInv := fun _ => plift_heq _ _
  hInv_hComp := fun _ => plift_heq _ _
  vComp_assoc := fun _ _ _ => plift_heq _ _
  vId_vComp := fun _ => plift_heq _ _
  vComp_vId := fun _ => plift_heq _ _
  vComp_vInv := fun _ => plift_heq _ _
  vInv_vComp := fun _ => plift_heq _ _
  hId_id := fun _ => Subsingleton.elim _ _
  hId_comp := fun _ _ => Subsingleton.elim _ _
  vId_comp := fun _ _ => Subsingleton.elim _ _
  interchange := fun _ _ _ _ => Subsingleton.elim _ _

/-- The integers under addition, as a groupoid with one object. -/
def intEdges : EdgeGroupoid.{0, 0} Unit where
  Hom := fun _ _ => Int
  id := fun _ => 0
  comp := fun m n => m + n
  inv := fun n => -n
  assoc := fun m n k => Int.add_assoc m n k
  id_comp := fun n => Int.zero_add n
  comp_id := fun n => Int.add_zero n
  comp_inv := fun n => Int.add_right_neg n
  inv_comp := fun n => Int.add_left_neg n

/-- Not every boundary has a square: with integer edges there is none whose top edge is `1`
and whose other edges are `0`. -/
theorem intSquares_not_all :
    ¬ Nonempty ((commutingSquares intEdges).Square (a := ()) (b := ()) (c := ()) (d := ())
      (1 : Int) (0 : Int) (0 : Int) (0 : Int)) :=
  fun ⟨α⟩ => absurd (show (1 : Int) + 0 = 0 + 0 from α.down) (by decide)

/-- Path classes form a groupoid. -/
noncomputable def pathClassEdges (A : Type u') : EdgeGroupoid.{u', u'} A where
  Hom := fun a b => PathRwQuot A a b
  id := fun a => PathRwQuot.refl a
  comp := fun x y => PathRwQuot.trans x y
  inv := fun x => PathRwQuot.symm x
  assoc := fun x y z => PathRwQuot.trans_assoc x y z
  id_comp := fun x => PathRwQuot.trans_refl_left x
  comp_id := fun x => PathRwQuot.trans_refl_right x
  comp_inv := fun x => PathRwQuot.trans_symm x
  inv_comp := fun x => PathRwQuot.symm_trans x

/-- The double groupoid of commuting squares of path classes. -/
noncomputable def pathEdgeDoubleGroupoid (A : Type u') : EdgeDoubleGroupoid.{u', u', 0} A :=
  commutingSquares (pathClassEdges A)

/-- A 2-cell between two paths is a square whose vertical edges are constant.  Both always
exist here, because parallel paths are always related by `RwEq`. -/
theorem twoCell_iff_square {A : Type u'} {a b : A} (p q : Path a b) :
    TwoCell p q ↔ Nonempty ((pathEdgeDoubleGroupoid A).Square
      (Quot.mk _ p) (PathRwQuot.refl a) (PathRwQuot.refl b) (Quot.mk _ q)) := by
  constructor
  · rintro ⟨h⟩
    refine ⟨⟨?_⟩⟩
    show PathRwQuot.trans (Quot.mk _ p) (PathRwQuot.refl b) =
      PathRwQuot.trans (PathRwQuot.refl a) (Quot.mk _ q)
    rw [PathRwQuot.trans_refl_right, PathRwQuot.trans_refl_left]
    exact Quot.sound ⟨h⟩
  · exact fun _ => QuotientPathInduction.rweq_total p q

/-- Squares without edges, with elements of a type `M` as squares and one multiplication as
both compositions.  Commutativity makes the interchange law hold. -/
def edgelessSquares (M : Type w) (mul : M → M → M) (one : M) (inv : M → M)
    (assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (one_mul : ∀ x, mul one x = x) (mul_one : ∀ x, mul x one = x)
    (mul_inv : ∀ x, mul x (inv x) = one) (inv_mul : ∀ x, mul (inv x) x = one)
    (comm : ∀ x y, mul x y = mul y x) : EdgeDoubleGroupoid.{0, 0, w} Unit where
  H := ⟨fun _ _ => Unit, fun _ => (), fun _ _ => (), fun _ => (), fun _ _ _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  V := ⟨fun _ _ => Unit, fun _ => (), fun _ _ => (), fun _ => (), fun _ _ _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  Square := fun _ _ _ _ => M
  hId := fun _ => one
  vId := fun _ => one
  hComp := mul
  vComp := mul
  hInv := inv
  vInv := inv
  hComp_assoc := fun x y z => heq_of_eq (assoc x y z)
  hId_hComp := fun x => heq_of_eq (one_mul x)
  hComp_hId := fun x => heq_of_eq (mul_one x)
  hComp_hInv := fun x => heq_of_eq (mul_inv x)
  hInv_hComp := fun x => heq_of_eq (inv_mul x)
  vComp_assoc := fun x y z => heq_of_eq (assoc x y z)
  vId_vComp := fun x => heq_of_eq (one_mul x)
  vComp_vId := fun x => heq_of_eq (mul_one x)
  vComp_vInv := fun x => heq_of_eq (mul_inv x)
  vInv_vComp := fun x => heq_of_eq (inv_mul x)
  hId_id := fun _ => rfl
  hId_comp := fun _ _ => (one_mul one).symm
  vId_comp := fun _ _ => (one_mul one).symm
  interchange := fun x y z t => by
    show mul (mul x y) (mul z t) = mul (mul x z) (mul y t)
    rw [assoc, assoc, ← assoc y, ← assoc z, comm y z]

/-- For a monoid, and so for a group, the interchange law for squares without edges says that it is
commutative. -/
theorem edgelessSquares_iff {M : Type w} {mul : M → M → M} {one : M}
    (assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (one_mul : ∀ x, mul one x = x) (mul_one : ∀ x, mul x one = x) :
    (∀ x y z t : M, mul (mul x y) (mul z t) = mul (mul x z) (mul y t)) ↔
      ∀ x y : M, mul x y = mul y x := by
  constructor
  · intro h x y
    have h' := h one x y one
    rwa [one_mul, mul_one, one_mul, mul_one] at h'
  · intro comm x y z t
    rw [assoc, assoc, ← assoc y, ← assoc z, comm y z]

end Path
end ComputationalPaths
