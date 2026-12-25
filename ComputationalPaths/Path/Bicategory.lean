/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Rewrite.Step

/-!
# Bicategorical primitives for computational paths

Computational paths (rewrites between elements of a type) naturally assemble
into a weak 2-category: the 0-cells are the elements themselves, 1-cells are
the paths between points, and 2-cells witness rewrites between parallel paths.
This file packages the basic 2-cell operations (vertical composition,
whiskering, horizontal composition, and the canonical associator and unitors) and the
bicategory that they form.

`TwoCell` is a proposition, so a theorem whose conclusion is a `TwoCell` only names a chosen
2-cell between two paths, and an equation between two 2-cells holds by proof irrelevance.
The names `vcomp_assoc`, `assoc_naturality`, `unitor_naturality` and `hcomp_vcomp_naturality`
belong to the first kind; the laws as equations are `vcomp_assoc_eq`, `assoc_naturality_eq`,
`leftUnitor_naturality_eq`, `rightUnitor_naturality_eq` and `interchange_law`.

## Main definitions

- `WeakBicategoryData`: the operations of a bicategory, without laws
- `WeakBicategory`: a bicategory, with all laws as equations between 2-cells
- `WeakTwoGroupoid`: a bicategory with invertible 2-cells and weakly invertible 1-cells
- `weakBicategory`, `weakTwoGroupoid`: the examples given by computational paths
- `twoFoldDelooping_isBicategory_iff`: a monoid gives a bicategory with one object and one
  1-cell exactly when it is commutative

## References

- Johnson and Yau, *2-Dimensional Categories*, Chapter 2
-/

namespace ComputationalPaths
namespace Path

universe u

/-- A higher coherence cell carried by a computational path between lifted
witnesses. We use `PLift` so the construction works uniformly for cells living
in any sort (including `Prop`). -/
abbrev CellPath {α : Sort u} (x y : α) : Type u :=
  Path (PLift.up x) (PLift.up y)

namespace CellPath

variable {α : Sort u} {x y z : α}

/-- Identity higher cell. -/
@[simp] noncomputable def refl (x : α) : CellPath x x :=
  Path.refl (PLift.up x)

/-- Turn an equality into a computational-path witness. -/
@[simp] noncomputable def ofEq (h : x = y) : CellPath x y :=
  Path.stepChain (_root_.congrArg PLift.up h)

/-- Vertical composition of higher cells. -/
@[simp] noncomputable def comp (η : CellPath x y) (θ : CellPath y z) : CellPath x z :=
  Path.trans η θ

end CellPath

/-- Two-cells between computational paths `p` and `q` are rewrite equalities
`RwEq p q`.  These witnesses match the algebraic 2-arrows usually written
`A_{2rw}(a,b)` in the computational-path literature. -/
abbrev TwoCell {A : Type u} {a b : A}
    (p q : Path a b) : Prop :=
  RwEqProp (A := A) (a := a) (b := b) p q

namespace TwoCell

variable {A : Type u}
variable {a b c d : A}

/-- 3-cells between parallel 2-cells are computational paths between lifted
witnesses. -/
abbrev ThreeCell {p q : Path a b}
    (η θ : TwoCell (A := A) (a := a) (b := b) p q) : Type :=
  CellPath η θ

namespace ThreeCell

/-- The reflexive 3-cell. -/
@[simp] noncomputable def refl {p q : Path a b}
    (η : TwoCell (A := A) (a := a) (b := b) p q) :
    ThreeCell (A := A) (a := a) (b := b) η η :=
  CellPath.refl η

/-- An equality of 2-cells gives a 3-cell. -/
@[simp] noncomputable def ofEq {p q : Path a b}
    {η θ : TwoCell (A := A) (a := a) (b := b) p q}
    (h : η = θ) :
    ThreeCell (A := A) (a := a) (b := b) η θ :=
  Path.stepChain (_root_.congrArg PLift.up h)

end ThreeCell

/-- Identity 2-cell on a computational path. -/
@[simp] theorem id (p : Path a b) : TwoCell (A := A) (a := a) (b := b) p p :=
  ⟨RwEq.refl _⟩

/-- Vertical composition of 2-cells (categorical composition inside each
`Hom(a,b)` category). -/
@[simp] theorem comp {p q r : Path a b}
    (η : TwoCell (A := A) (a := a) (b := b) p q)
    (θ : TwoCell (A := A) (a := a) (b := b) q r) :
    TwoCell (A := A) (a := a) (b := b) p r := by
  rcases η with ⟨η'⟩
  rcases θ with ⟨θ'⟩
  exact ⟨RwEq.trans η' θ'⟩

/-- The composite of three 2-cells, bracketed to the right.  This is a chosen 2-cell and
not the associative law, which is `vcomp_assoc_eq`. -/
@[simp] theorem vcomp_assoc {p q r s : Path a b}
    (η₁ : TwoCell (A := A) (a := a) (b := b) p q)
    (η₂ : TwoCell (A := A) (a := a) (b := b) q r)
    (η₃ : TwoCell (A := A) (a := a) (b := b) r s) :
    TwoCell (A := A) (a := a) (b := b) p s := by
  rcases η₁ with ⟨η₁'⟩
  rcases η₂ with ⟨η₂'⟩
  rcases η₃ with ⟨η₃'⟩
  exact ⟨rweq_trans η₁' (rweq_trans η₂' η₃')⟩

/-- Vertical composition is associative as an equality of 2-cells. -/
@[simp] theorem vcomp_assoc_eq {p q r s : Path a b}
    (η₁ : TwoCell (A := A) (a := a) (b := b) p q)
    (η₂ : TwoCell (A := A) (a := a) (b := b) q r)
    (η₃ : TwoCell (A := A) (a := a) (b := b) r s) :
    comp (comp η₁ η₂) η₃ = comp η₁ (comp η₂ η₃) := by
  apply Subsingleton.elim

/-- Left identity law for vertical composition. -/
@[simp] theorem vcomp_id_left_eq {p q : Path a b}
    (η : TwoCell (A := A) (a := a) (b := b) p q) :
    comp (id (A := A) (a := a) (b := b) p) η = η := by
  apply Subsingleton.elim

/-- Right identity law for vertical composition. -/
@[simp] theorem vcomp_id_right_eq {p q : Path a b}
    (η : TwoCell (A := A) (a := a) (b := b) p q) :
    comp η (id (A := A) (a := a) (b := b) q) = η := by
  apply Subsingleton.elim

/-- Vertical composition is functorial in the hom-category sense. -/
@[simp] theorem vertical_functoriality {p q r s : Path a b}
    (η₁ : TwoCell (A := A) (a := a) (b := b) p q)
    (η₂ : TwoCell (A := A) (a := a) (b := b) q r)
    (η₃ : TwoCell (A := A) (a := a) (b := b) r s) :
    comp (comp η₁ η₂) η₃ = comp η₁ (comp η₂ η₃) :=
  vcomp_assoc_eq (A := A) (a := a) (b := b) η₁ η₂ η₃

/-- The composite of three 2-cells, bracketed to the left. -/
@[simp] theorem vcomp_functorial_step_left {p q r s : Path a b}
    (η₁ : TwoCell (A := A) (a := a) (b := b) p q)
    (η₂ : TwoCell (A := A) (a := a) (b := b) q r)
    (η₃ : TwoCell (A := A) (a := a) (b := b) r s) :
    TwoCell (A := A) (a := a) (b := b) p s := by
  rcases η₁ with ⟨η₁'⟩
  rcases η₂ with ⟨η₂'⟩
  rcases η₃ with ⟨η₃'⟩
  exact ⟨rweq_trans (rweq_trans η₁' η₂') η₃'⟩

/-- The composite of three 2-cells, bracketed to the right. -/
@[simp] theorem vcomp_functorial_step_right {p q r s : Path a b}
    (η₁ : TwoCell (A := A) (a := a) (b := b) p q)
    (η₂ : TwoCell (A := A) (a := a) (b := b) q r)
    (η₃ : TwoCell (A := A) (a := a) (b := b) r s) :
    TwoCell (A := A) (a := a) (b := b) p s := by
  rcases η₁ with ⟨η₁'⟩
  rcases η₂ with ⟨η₂'⟩
  rcases η₃ with ⟨η₃'⟩
  exact ⟨rweq_trans η₁' (rweq_trans η₂' η₃')⟩

/-- Vertical composition is functorial in the first variable. -/
@[simp] theorem vcomp_functorial_left_eq {p q r : Path a b}
    {η₁ η₂ : TwoCell (A := A) (a := a) (b := b) p q}
    (θ : TwoCell (A := A) (a := a) (b := b) q r)
    (hη : η₁ = η₂) :
    comp η₁ θ = comp η₂ θ := by
  cases hη
  rfl

/-- Vertical composition is functorial in the second variable. -/
@[simp] theorem vcomp_functorial_right_eq {p q r : Path a b}
    (η : TwoCell (A := A) (a := a) (b := b) p q)
    {θ₁ θ₂ : TwoCell (A := A) (a := a) (b := b) q r}
    (hθ : θ₁ = θ₂) :
    comp η θ₁ = comp η θ₂ := by
  cases hθ
  rfl

/-- Left whiskering: precompose a 2-cell with a fixed 1-cell. -/
@[simp] theorem whiskerLeft (f : Path a b) {g h : Path b c}
    (η : TwoCell (A := A) (a := b) (b := c) g h) :
    TwoCell (A := A) (a := a) (b := c) (Path.trans f g) (Path.trans f h) := by
  rcases η with ⟨η'⟩
  exact ⟨rweq_trans_congr_right f η'⟩

/-- The composite of two left-whiskered 2-cells.  That it equals the whiskered composite is
`whiskerLeft_comp_eq`. -/
@[simp] theorem whiskerLeft_comp (f : Path a b) {g₀ g₁ g₂ : Path b c}
    (η₁ : TwoCell (A := A) (a := b) (b := c) g₀ g₁)
    (η₂ : TwoCell (A := A) (a := b) (b := c) g₁ g₂) :
    TwoCell (A := A) (a := a) (b := c) (Path.trans f g₀) (Path.trans f g₂) := by
  rcases η₁ with ⟨η₁'⟩
  rcases η₂ with ⟨η₂'⟩
  exact ⟨rweq_trans (rweq_trans_congr_right f η₁') (rweq_trans_congr_right f η₂')⟩

/-- Right whiskering: postcompose a 2-cell with a fixed 1-cell. -/
@[simp] theorem whiskerRight {f g : Path a b} (h : Path b c)
    (η : TwoCell (A := A) (a := a) (b := b) f g) :
    TwoCell (A := A) (a := a) (b := c) (Path.trans f h) (Path.trans g h) := by
  rcases η with ⟨η'⟩
  exact ⟨rweq_trans_congr_left h η'⟩

/-- The composite of two right-whiskered 2-cells.  That it equals the whiskered composite is
`whiskerRight_comp_eq`. -/
@[simp] theorem whiskerRight_comp {f₀ f₁ f₂ : Path a b} (h : Path b c)
    (η₁ : TwoCell (A := A) (a := a) (b := b) f₀ f₁)
    (η₂ : TwoCell (A := A) (a := a) (b := b) f₁ f₂) :
    TwoCell (A := A) (a := a) (b := c) (Path.trans f₀ h) (Path.trans f₂ h) := by
  rcases η₁ with ⟨η₁'⟩
  rcases η₂ with ⟨η₂'⟩
  exact ⟨rweq_trans (rweq_trans_congr_left h η₁') (rweq_trans_congr_left h η₂')⟩

/-- The left-whiskered identity 2-cell. -/
@[simp] theorem id2_whiskerLeft (f : Path a b) (g : Path b c) :
    TwoCell (A := A) (a := a) (b := c) (Path.trans f g) (Path.trans f g) := by
  exact ⟨rweq_trans_congr_right f (RwEq.refl g)⟩

/-- The right-whiskered identity 2-cell. -/
@[simp] theorem id2_whiskerRight (f : Path a b) (g : Path b c) :
    TwoCell (A := A) (a := a) (b := c) (Path.trans f g) (Path.trans f g) := by
  exact ⟨rweq_trans_congr_left g (RwEq.refl f)⟩

/-- Horizontal composition of 2-cells.  This is the operation denoted
`∘ₕ` (or `circ_h`) in many texts and is defined by first whiskering on the
right, then whiskering on the left. -/
@[simp] theorem hcomp {f g : Path a b} {h k : Path b c}
    (η : TwoCell (A := A) (a := a) (b := b) f g)
    (θ : TwoCell (A := A) (a := b) (b := c) h k) :
    TwoCell (A := A) (a := a) (b := c)
      (Path.trans f h) (Path.trans g k) :=
  comp
    (whiskerRight (A := A) (a := a) (b := b) (c := c) (h := h) η)
    (whiskerLeft  (A := A) (a := a) (b := b) (c := c) (f := g) θ)

/-- A chosen 2-cell from `f₀ · g₀` to `f₂ · g₂` made of four 2-cells.  The law that the two
ways of composing them agree is `interchange_law`. -/
@[simp] theorem hcomp_vcomp_naturality
    {f₀ f₁ f₂ : Path a b} {g₀ g₁ g₂ : Path b c}
    (η₁ : TwoCell (A := A) (a := a) (b := b) f₀ f₁)
    (η₂ : TwoCell (A := A) (a := a) (b := b) f₁ f₂)
    (θ₁ : TwoCell (A := A) (a := b) (b := c) g₀ g₁)
    (θ₂ : TwoCell (A := A) (a := b) (b := c) g₁ g₂) :
    TwoCell (A := A) (a := a) (b := c) (Path.trans f₀ g₀) (Path.trans f₂ g₂) := by
  rcases η₁ with ⟨η₁'⟩
  rcases η₂ with ⟨η₂'⟩
  rcases θ₁ with ⟨θ₁'⟩
  rcases θ₂ with ⟨θ₂'⟩
  exact ⟨rweq_trans
    (rweq_trans_congr_left (q := g₀) (rweq_trans η₁' η₂'))
    (rweq_trans_congr_right f₂ (rweq_trans θ₁' θ₂'))⟩

/-- The same 2-cell as `hcomp_vcomp_naturality`. -/
@[simp] theorem hcomp_functorial_step
    {f₀ f₁ f₂ : Path a b} {g₀ g₁ g₂ : Path b c}
    (η₁ : TwoCell (A := A) (a := a) (b := b) f₀ f₁)
    (η₂ : TwoCell (A := A) (a := a) (b := b) f₁ f₂)
    (θ₁ : TwoCell (A := A) (a := b) (b := c) g₀ g₁)
    (θ₂ : TwoCell (A := A) (a := b) (b := c) g₁ g₂) :
    TwoCell (A := A) (a := a) (b := c) (Path.trans f₀ g₀) (Path.trans f₂ g₂) :=
  hcomp_vcomp_naturality (A := A) (a := a) (b := b) (c := c) η₁ η₂ θ₁ θ₂

/-- The chosen 2-cell of `hcomp_vcomp_naturality` with an identity as the last 2-cell. -/
@[simp] theorem hcomp_functorial_left_step
    {f₀ f₁ f₂ : Path a b} {g₀ g₁ : Path b c}
    (η₁ : TwoCell (A := A) (a := a) (b := b) f₀ f₁)
    (η₂ : TwoCell (A := A) (a := a) (b := b) f₁ f₂)
    (θ : TwoCell (A := A) (a := b) (b := c) g₀ g₁) :
    TwoCell (A := A) (a := a) (b := c) (Path.trans f₀ g₀) (Path.trans f₂ g₁) := by
  simpa using
    (hcomp_vcomp_naturality (A := A) (a := a) (b := b) (c := c)
      (f₀ := f₀) (f₁ := f₁) (f₂ := f₂)
      (g₀ := g₀) (g₁ := g₁) (g₂ := g₁)
      η₁ η₂ θ (id (A := A) (a := b) (b := c) g₁))

/-- The chosen 2-cell of `hcomp_vcomp_naturality` with an identity as the second 2-cell. -/
@[simp] theorem hcomp_functorial_right_step
    {f₀ f₁ : Path a b} {g₀ g₁ g₂ : Path b c}
    (η : TwoCell (A := A) (a := a) (b := b) f₀ f₁)
    (θ₁ : TwoCell (A := A) (a := b) (b := c) g₀ g₁)
    (θ₂ : TwoCell (A := A) (a := b) (b := c) g₁ g₂) :
    TwoCell (A := A) (a := a) (b := c) (Path.trans f₀ g₀) (Path.trans f₁ g₂) := by
  simpa using
    (hcomp_vcomp_naturality (A := A) (a := a) (b := b) (c := c)
      (f₀ := f₀) (f₁ := f₁) (f₂ := f₁)
      (g₀ := g₀) (g₁ := g₁) (g₂ := g₂)
      η (id (A := A) (a := a) (b := b) f₁) θ₁ θ₂)

/-- Horizontal composition preserves identity 2-cells in both arguments. -/
@[simp] theorem hcomp_id_eq (f : Path a b) (g : Path b c) :
    hcomp (A := A) (a := a) (b := b) (c := c)
      (id (A := A) (a := a) (b := b) f)
      (id (A := A) (a := b) (b := c) g) =
    id (A := A) (a := a) (b := c) (Path.trans f g) := by
  apply Subsingleton.elim

/-- Horizontal composition is functorial in the left variable. -/
@[simp] theorem hcomp_functorial_left_eq
    {f₀ f₁ f₂ : Path a b} {g₀ g₁ : Path b c}
    (η₁ : TwoCell (A := A) (a := a) (b := b) f₀ f₁)
    (η₂ : TwoCell (A := A) (a := a) (b := b) f₁ f₂)
    (θ : TwoCell (A := A) (a := b) (b := c) g₀ g₁) :
    comp
      (hcomp (A := A) (a := a) (b := b) (c := c) η₁ θ)
      (hcomp (A := A) (a := a) (b := b) (c := c)
        η₂ (id (A := A) (a := b) (b := c) g₁)) =
    hcomp (A := A) (a := a) (b := b) (c := c)
      (comp (A := A) (a := a) (b := b) η₁ η₂) θ := by
  apply Subsingleton.elim

/-- Horizontal composition is functorial in the right variable. -/
@[simp] theorem hcomp_functorial_right_eq
    {f₀ f₁ : Path a b} {g₀ g₁ g₂ : Path b c}
    (η : TwoCell (A := A) (a := a) (b := b) f₀ f₁)
    (θ₁ : TwoCell (A := A) (a := b) (b := c) g₀ g₁)
    (θ₂ : TwoCell (A := A) (a := b) (b := c) g₁ g₂) :
    comp
      (hcomp (A := A) (a := a) (b := b) (c := c) η θ₁)
      (hcomp (A := A) (a := a) (b := b) (c := c)
        (id (A := A) (a := a) (b := b) f₁) θ₂) =
    hcomp (A := A) (a := a) (b := b) (c := c)
      η (comp (A := A) (a := b) (b := c) θ₁ θ₂) := by
  apply Subsingleton.elim

/-- Horizontal composition is functorial in the first variable as equality. -/
@[simp] theorem hcomp_functorial_left_of_eq
    {f₀ f₁ : Path a b} {g₀ g₁ : Path b c}
    {η₁ η₂ : TwoCell (A := A) (a := a) (b := b) f₀ f₁}
    (θ : TwoCell (A := A) (a := b) (b := c) g₀ g₁)
    (hη : η₁ = η₂) :
    hcomp (A := A) (a := a) (b := b) (c := c) η₁ θ =
      hcomp (A := A) (a := a) (b := b) (c := c) η₂ θ := by
  cases hη
  rfl

/-- Horizontal composition is functorial in the second variable as equality. -/
@[simp] theorem hcomp_functorial_right_of_eq
    {f₀ f₁ : Path a b} {g₀ g₁ : Path b c}
    (η : TwoCell (A := A) (a := a) (b := b) f₀ f₁)
    {θ₁ θ₂ : TwoCell (A := A) (a := b) (b := c) g₀ g₁}
    (hθ : θ₁ = θ₂) :
    hcomp (A := A) (a := a) (b := b) (c := c) η θ₁ =
      hcomp (A := A) (a := a) (b := b) (c := c) η θ₂ := by
  cases hθ
  rfl

/-- Associator 2-cell witnessing `((hg)f) ⇒ (h(gf))`. -/
@[simp] theorem assoc (p : Path a b) (q : Path b c) (r : Path c d) :
    TwoCell (A := A) (a := a) (b := d)
      (Path.trans (Path.trans p q) r)
      (Path.trans p (Path.trans q r)) :=
  ⟨rweq_of_step (Step.trans_assoc (A := A)
    (a := a) (b := b) (c := c) (d := d) p q r)⟩

/-- The diagonal of the naturality square of the associator: a chosen 2-cell.  That the two
sides of the square agree is `assoc_naturality_eq`. -/
@[simp] theorem assoc_naturality
    {p p' : Path a b} {q q' : Path b c} {r r' : Path c d}
    (η : TwoCell (A := A) (a := a) (b := b) p p')
    (θ : TwoCell (A := A) (a := b) (b := c) q q')
    (ι : TwoCell (A := A) (a := c) (b := d) r r') :
    TwoCell (A := A) (a := a) (b := d)
      (Path.trans (Path.trans p q) r)
      (Path.trans p' (Path.trans q' r')) := by
  rcases η with ⟨η'⟩
  rcases θ with ⟨θ'⟩
  rcases ι with ⟨ι'⟩
  exact ⟨rweq_trans
    (rweq_trans_congr_left (q := r) (rweq_trans_congr η' θ'))
    (rweq_trans
      (rweq_trans_congr_right (Path.trans p' q') ι')
      (rweq_of_step (Step.trans_assoc (A := A)
        (a := a) (b := b) (c := c) (d := d) p' q' r')))⟩

/-- Left unitor 2-cell witnessing `(1 ∘ f) ⇒ f`. -/
@[simp] theorem leftUnitor (p : Path a b) :
    TwoCell (A := A) (a := a) (b := b)
      (Path.trans (Path.refl a) p) p :=
  ⟨rweq_of_step (Step.trans_refl_left (A := A) (a := a) (b := b) p)⟩

/-- Right unitor 2-cell witnessing `(f ∘ 1) ⇒ f`. -/
@[simp] theorem rightUnitor (p : Path a b) :
    TwoCell (A := A) (a := a) (b := b)
      (Path.trans p (Path.refl b)) p :=
  ⟨rweq_of_step (Step.trans_refl_right (A := A) (a := a) (b := b) p)⟩

/-- A chosen 2-cell that removes a unit on the left, applies `η`, and adds a unit on the
right.  The naturality squares are `leftUnitor_naturality_eq` and
`rightUnitor_naturality_eq`. -/
@[simp] theorem unitor_naturality {p q : Path a b}
    (η : TwoCell (A := A) (a := a) (b := b) p q) :
    TwoCell (A := A) (a := a) (b := b)
      (Path.trans (Path.refl a) p)
      (Path.trans q (Path.refl b)) := by
  rcases η with ⟨η'⟩
  exact ⟨rweq_trans
    (rweq_of_step (Step.trans_refl_left (A := A) (a := a) (b := b) p))
    (rweq_trans
      η'
      (rweq_symm (rweq_of_step (Step.trans_refl_right (A := A) (a := a) (b := b) q))))⟩

/-- The naturality square of the associator commutes. -/
theorem assoc_naturality_eq
    {p p' : Path a b} {q q' : Path b c} {r r' : Path c d}
    (η : TwoCell (A := A) (a := a) (b := b) p p')
    (θ : TwoCell (A := A) (a := b) (b := c) q q')
    (ι : TwoCell (A := A) (a := c) (b := d) r r') :
    comp (hcomp (hcomp η θ) ι) (assoc (A := A) p' q' r') =
      comp (assoc (A := A) p q r) (hcomp η (hcomp θ ι)) := by
  apply Subsingleton.elim

/-- The naturality square of the left unitor commutes. -/
theorem leftUnitor_naturality_eq {p q : Path a b}
    (η : TwoCell (A := A) (a := a) (b := b) p q) :
    comp (whiskerLeft (A := A) (Path.refl a) η) (leftUnitor (A := A) q) =
      comp (leftUnitor (A := A) p) η := by
  apply Subsingleton.elim

/-- The naturality square of the right unitor commutes. -/
theorem rightUnitor_naturality_eq {p q : Path a b}
    (η : TwoCell (A := A) (a := a) (b := b) p q) :
    comp (whiskerRight (A := A) (Path.refl b) η) (rightUnitor (A := A) q) =
      comp (rightUnitor (A := A) p) η := by
  apply Subsingleton.elim

/-- Left whiskering of a composite is the composite of the whiskered 2-cells. -/
theorem whiskerLeft_comp_eq (f : Path a b) {g₀ g₁ g₂ : Path b c}
    (η₁ : TwoCell (A := A) (a := b) (b := c) g₀ g₁)
    (η₂ : TwoCell (A := A) (a := b) (b := c) g₁ g₂) :
    whiskerLeft (A := A) f (comp η₁ η₂) =
      comp (whiskerLeft (A := A) f η₁) (whiskerLeft (A := A) f η₂) := by
  apply Subsingleton.elim

/-- Right whiskering of a composite is the composite of the whiskered 2-cells. -/
theorem whiskerRight_comp_eq {f₀ f₁ f₂ : Path a b} (h : Path b c)
    (η₁ : TwoCell (A := A) (a := a) (b := b) f₀ f₁)
    (η₂ : TwoCell (A := A) (a := a) (b := b) f₁ f₂) :
    whiskerRight (A := A) h (comp η₁ η₂) =
      comp (whiskerRight (A := A) h η₁) (whiskerRight (A := A) h η₂) := by
  apply Subsingleton.elim

/-- Horizontal composition exchanges with vertical composition (the
interchange law).  This is one of its two sides; the other is `interchange'`, and
`interchange_law` says that they agree. -/
@[simp] theorem interchange
    {f₀ f₁ f₂ : Path a b} {g₀ g₁ g₂ : Path b c}
    (η₁ : TwoCell (A := A) (a := a) (b := b) f₀ f₁)
    (η₂ : TwoCell (A := A) (a := a) (b := b) f₁ f₂)
    (θ₁ : TwoCell (A := A) (a := b) (b := c) g₀ g₁)
    (θ₂ : TwoCell (A := A) (a := b) (b := c) g₁ g₂) :
    TwoCell (A := A) (a := a) (b := c)
      (Path.trans f₀ g₀) (Path.trans f₂ g₂) :=
  comp
    (hcomp (A := A) (a := a) (b := b) (c := c) η₁ θ₁)
    (hcomp (A := A) (a := a) (b := b) (c := c) η₂ θ₂)

/-- The alternative way of composing the same four 2-cells horizontally
then vertically, useful for establishing the interchange equality. -/
@[simp] theorem interchange'
    {f₀ f₁ f₂ : Path a b} {g₀ g₁ g₂ : Path b c}
    (η₁ : TwoCell (A := A) (a := a) (b := b) f₀ f₁)
    (η₂ : TwoCell (A := A) (a := a) (b := b) f₁ f₂)
    (θ₁ : TwoCell (A := A) (a := b) (b := c) g₀ g₁)
    (θ₂ : TwoCell (A := A) (a := b) (b := c) g₁ g₂) :
    TwoCell (A := A) (a := a) (b := c)
      (Path.trans f₀ g₀) (Path.trans f₂ g₂) :=
  hcomp (A := A) (a := a) (b := b) (c := c)
    (comp (A := A) (a := a) (b := b) η₁ η₂)
    (comp (A := A) (a := b) (b := c) θ₁ θ₂)

/-- Interchange composite as a canonical step-based 2-cell. -/
@[simp] theorem interchange_step_two_cell
    {f₀ f₁ f₂ : Path a b} {g₀ g₁ g₂ : Path b c}
    (η₁ : TwoCell (A := A) (a := a) (b := b) f₀ f₁)
    (η₂ : TwoCell (A := A) (a := a) (b := b) f₁ f₂)
    (θ₁ : TwoCell (A := A) (a := b) (b := c) g₀ g₁)
    (θ₂ : TwoCell (A := A) (a := b) (b := c) g₁ g₂) :
    TwoCell (A := A) (a := a) (b := c) (Path.trans f₀ g₀) (Path.trans f₂ g₂) :=
  interchange (A := A) (a := a) (b := b) (c := c)
    (η₁ := η₁) (η₂ := η₂) (θ₁ := θ₁) (θ₂ := θ₂)

/-- Alternative interchange composite as a canonical step-based 2-cell. -/
@[simp] theorem interchange'_step_two_cell
    {f₀ f₁ f₂ : Path a b} {g₀ g₁ g₂ : Path b c}
    (η₁ : TwoCell (A := A) (a := a) (b := b) f₀ f₁)
    (η₂ : TwoCell (A := A) (a := a) (b := b) f₁ f₂)
    (θ₁ : TwoCell (A := A) (a := b) (b := c) g₀ g₁)
    (θ₂ : TwoCell (A := A) (a := b) (b := c) g₁ g₂) :
    TwoCell (A := A) (a := a) (b := c) (Path.trans f₀ g₀) (Path.trans f₂ g₂) :=
  interchange' (A := A) (a := a) (b := b) (c := c)
    (η₁ := η₁) (η₂ := η₂) (θ₁ := θ₁) (θ₂ := θ₂)

/-- A chosen 2-cell between the two outer bracketings of four paths, made of three
associators. -/
@[simp] theorem pentagon_step
    {a b c d e : A}
    (p : Path a b) (q : Path b c)
    (r : Path c d) (s : Path d e) :
    TwoCell (A := A) (a := a) (b := e)
      (Path.trans (Path.trans (Path.trans p q) r) s)
      (Path.trans p (Path.trans q (Path.trans r s))) := by
  exact ⟨rweq_trans
    (rweq_trans_congr_left (q := s) (rweq_tt p q r))
    (rweq_trans
      (rweq_tt p (Path.trans q r) s)
      (rweq_trans_congr_right p (rweq_tt q r s)))⟩

/-- The chosen 2-cell between the two outer bracketings of four paths.  Mac Lane's pentagon,
which compares the two routes between them, is `pentagon_left_route_eq_right_route`. -/
@[simp] theorem pentagon
    {a b c d e : A}
    (p : Path a b) (q : Path b c)
    (r : Path c d) (s : Path d e) :
    TwoCell (A := A) (a := a) (b := e)
      (Path.trans (Path.trans (Path.trans p q) r) s)
      (Path.trans p (Path.trans q (Path.trans r s))) := by
  exact pentagon_step (A := A) (a := a) (b := b) (c := c) (d := d) (e := e) p q r s

/-- A chosen 2-cell that removes a reflexive path between two factors.  Mac Lane's triangle,
which compares the two ways to do this, is `triangle_left_route_eq_right_route`. -/
@[simp] theorem triangle
    {a b c : A} (p : Path a b) (q : Path b c) :
    TwoCell (A := A) (a := a) (b := c)
      (Path.trans (Path.trans p (Path.refl b)) q)
      (Path.trans p q) := by
  exact ⟨rweq_trans_congr_left (q := q) (rweq_cmpA_refl_right p)⟩

/-- Left route of Mac Lane's pentagon, built by vertical composition of
associator 2-cells and whiskering. -/
@[simp] theorem pentagonLeftRoute
    {a b c d e : A}
    (p : Path a b) (q : Path b c)
    (r : Path c d) (s : Path d e) :
    TwoCell (A := A) (a := a) (b := e)
      (Path.trans (Path.trans (Path.trans p q) r) s)
      (Path.trans p (Path.trans q (Path.trans r s))) :=
  comp
    (comp
      (whiskerRight (A := A) (a := a) (b := d) (c := e)
        (h := s) (assoc (A := A) (a := a) (b := b) (c := c) (d := d) p q r))
      (assoc (A := A) (a := a) (b := b) (c := d) (d := e)
        p (Path.trans q r) s))
    (whiskerLeft (A := A) (a := a) (b := b) (c := e)
      (f := p) (assoc (A := A) (a := b) (b := c) (c := d) (d := e) q r s))

/-- Right route of Mac Lane's pentagon. -/
@[simp] theorem pentagonRightRoute
    {a b c d e : A}
    (p : Path a b) (q : Path b c)
    (r : Path c d) (s : Path d e) :
    TwoCell (A := A) (a := a) (b := e)
      (Path.trans (Path.trans (Path.trans p q) r) s)
      (Path.trans p (Path.trans q (Path.trans r s))) :=
  comp
    (assoc (A := A) (a := a) (b := c) (c := d) (d := e)
      (Path.trans p q) r s)
    (assoc (A := A) (a := a) (b := b) (c := c) (d := e)
      p q (Path.trans r s))

/-- The two pentagon routes are equal as proofs of the same 2-cell statement. -/
@[simp] theorem pentagon_left_route_eq_right_route
    {a b c d e : A}
    (p : Path a b) (q : Path b c)
    (r : Path c d) (s : Path d e) :
    pentagonLeftRoute (A := A) (a := a) (b := b) (c := c) (d := d) (e := e) p q r s =
      pentagonRightRoute (A := A) (a := a) (b := b) (c := c) (d := d) (e := e) p q r s := by
  apply Subsingleton.elim

/-- Left route of Mac Lane's triangle. -/
@[simp] theorem triangleLeftRoute
    {a b c : A} (p : Path a b) (q : Path b c) :
    TwoCell (A := A) (a := a) (b := c)
      (Path.trans (Path.trans p (Path.refl b)) q)
      (Path.trans p q) :=
  comp
    (assoc (A := A) (a := a) (b := b) (c := b) (d := c)
      p (Path.refl b) q)
    (whiskerLeft (A := A) (a := a) (b := b) (c := c)
      (f := p) (leftUnitor (A := A) (a := b) (b := c) q))

/-- Right route of Mac Lane's triangle. -/
@[simp] theorem triangleRightRoute
    {a b c : A} (p : Path a b) (q : Path b c) :
    TwoCell (A := A) (a := a) (b := c)
      (Path.trans (Path.trans p (Path.refl b)) q)
      (Path.trans p q) :=
  whiskerRight (A := A) (a := a) (b := b) (c := c)
    (h := q) (rightUnitor (A := A) (a := a) (b := b) p)

/-- The two triangle routes are equal as proofs of the same 2-cell statement. -/
@[simp] theorem triangle_left_route_eq_right_route
    {a b c : A} (p : Path a b) (q : Path b c) :
    triangleLeftRoute (A := A) (a := a) (b := b) (c := c) p q =
      triangleRightRoute (A := A) (a := a) (b := b) (c := c) p q := by
  apply Subsingleton.elim

/-- Interchange law: vertical composition of horizontal composites agrees with
horizontal composition of vertical composites. -/
@[simp] theorem interchange_law
    {f₀ f₁ f₂ : Path a b} {g₀ g₁ g₂ : Path b c}
    (η₁ : TwoCell (A := A) (a := a) (b := b) f₀ f₁)
    (η₂ : TwoCell (A := A) (a := a) (b := b) f₁ f₂)
    (θ₁ : TwoCell (A := A) (a := b) (b := c) g₀ g₁)
    (θ₂ : TwoCell (A := A) (a := b) (b := c) g₁ g₂) :
    comp
        (hcomp (A := A) (a := a) (b := b) (c := c) η₁ θ₁)
        (hcomp (A := A) (a := a) (b := b) (c := c) η₂ θ₂) =
      hcomp (A := A) (a := a) (b := b) (c := c)
        (comp (A := A) (a := a) (b := b) η₁ η₂)
        (comp (A := A) (a := b) (b := c) θ₁ θ₂) := by
  apply Subsingleton.elim

/-- Interchange in canonical form: `interchange` equals horizontal composition
of vertical composites. -/
@[simp] theorem interchange_eq_hcomp_vcomp
    {f₀ f₁ f₂ : Path a b} {g₀ g₁ g₂ : Path b c}
    (η₁ : TwoCell (A := A) (a := a) (b := b) f₀ f₁)
    (η₂ : TwoCell (A := A) (a := a) (b := b) f₁ f₂)
    (θ₁ : TwoCell (A := A) (a := b) (b := c) g₀ g₁)
    (θ₂ : TwoCell (A := A) (a := b) (b := c) g₁ g₂) :
    interchange (A := A) (a := a) (b := b) (c := c)
        (η₁ := η₁) (η₂ := η₂) (θ₁ := θ₁) (θ₂ := θ₂) =
      hcomp (A := A) (a := a) (b := b) (c := c)
        (comp (A := A) (a := a) (b := b) η₁ η₂)
        (comp (A := A) (a := b) (b := c) θ₁ θ₂) := by
  simp

/-- The alternative interchange composite equals the vertical composite of
horizontal composites. -/
@[simp] theorem interchange'_eq_vcomp_hcomp
    {f₀ f₁ f₂ : Path a b} {g₀ g₁ g₂ : Path b c}
    (η₁ : TwoCell (A := A) (a := a) (b := b) f₀ f₁)
    (η₂ : TwoCell (A := A) (a := a) (b := b) f₁ f₂)
    (θ₁ : TwoCell (A := A) (a := b) (b := c) g₀ g₁)
    (θ₂ : TwoCell (A := A) (a := b) (b := c) g₁ g₂) :
    interchange' (A := A) (a := a) (b := b) (c := c)
        (η₁ := η₁) (η₂ := η₂) (θ₁ := θ₁) (θ₂ := θ₂) =
      comp
        (hcomp (A := A) (a := a) (b := b) (c := c) η₁ θ₁)
        (hcomp (A := A) (a := a) (b := b) (c := c) η₂ θ₂) := by
  simp

/-- The same chosen 2-cell as `pentagon`. -/
@[simp] theorem pentagon_coherence_two_cell
    {a b c d e : A}
    (p : Path a b) (q : Path b c)
    (r : Path c d) (s : Path d e) :
    TwoCell (A := A) (a := a) (b := e)
      (Path.trans (Path.trans (Path.trans p q) r) s)
      (Path.trans p (Path.trans q (Path.trans r s))) :=
  pentagon (A := A) (a := a) (b := b) (c := c) (d := d) (e := e) p q r s

/-- Horizontal composition is functorial with respect to vertical composition. -/
@[simp] theorem horizontal_functoriality
    {f₀ f₁ f₂ : Path a b} {g₀ g₁ g₂ : Path b c}
    (η₁ : TwoCell (A := A) (a := a) (b := b) f₀ f₁)
    (η₂ : TwoCell (A := A) (a := a) (b := b) f₁ f₂)
    (θ₁ : TwoCell (A := A) (a := b) (b := c) g₀ g₁)
    (θ₂ : TwoCell (A := A) (a := b) (b := c) g₁ g₂) :
    comp
        (hcomp (A := A) (a := a) (b := b) (c := c) η₁ θ₁)
        (hcomp (A := A) (a := a) (b := b) (c := c) η₂ θ₂) =
      hcomp (A := A) (a := a) (b := b) (c := c)
        (comp (A := A) (a := a) (b := b) η₁ η₂)
        (comp (A := A) (a := b) (b := c) θ₁ θ₂) :=
  interchange_law (A := A) (a := a) (b := b) (c := c) η₁ η₂ θ₁ θ₂

/-- Pentagon coherence promoted to a computational-path 3-cell. -/
@[simp] noncomputable def pentagonCoherence
    {a b c d e : A}
    (p : Path a b) (q : Path b c)
    (r : Path c d) (s : Path d e) :
    ThreeCell (A := A) (a := a) (b := e)
      (pentagonLeftRoute (A := A) (a := a) (b := b) (c := c) (d := d) (e := e) p q r s)
      (pentagonRightRoute (A := A) (a := a) (b := b) (c := c) (d := d) (e := e) p q r s) :=
  Path.stepChain
    (_root_.congrArg PLift.up
      (pentagon_left_route_eq_right_route (A := A)
        (a := a) (b := b) (c := c) (d := d) (e := e) p q r s))

/-- Triangle coherence promoted to a computational-path 3-cell. -/
@[simp] noncomputable def triangleCoherence
    {a b c : A} (p : Path a b) (q : Path b c) :
    ThreeCell (A := A) (a := a) (b := c)
      (triangleLeftRoute (A := A) (a := a) (b := b) (c := c) p q)
      (triangleRightRoute (A := A) (a := a) (b := b) (c := c) p q) :=
  Path.stepChain
    (_root_.congrArg PLift.up
      (triangle_left_route_eq_right_route (A := A)
        (a := a) (b := b) (c := c) p q))

/-- The pentagon 3-cell is exactly the lifted route-equality step chain. -/
@[simp] theorem pentagonCoherence_toEq
    {a b c d e : A}
    (p : Path a b) (q : Path b c)
    (r : Path c d) (s : Path d e) :
    Path.toEq (pentagonCoherence (A := A) (a := a) (b := b) (c := c) (d := d) (e := e) p q r s) =
      _root_.congrArg PLift.up
        (pentagon_left_route_eq_right_route (A := A)
          (a := a) (b := b) (c := c) (d := d) (e := e) p q r s) := by
  rfl

/-- The triangle 3-cell is exactly the lifted route-equality step chain. -/
@[simp] theorem triangleCoherence_toEq
    {a b c : A} (p : Path a b) (q : Path b c) :
    Path.toEq (triangleCoherence (A := A) (a := a) (b := b) (c := c) p q) =
      _root_.congrArg PLift.up
        (triangle_left_route_eq_right_route (A := A)
          (a := a) (b := b) (c := c) p q) := by
  rfl

/-- Pentagon coherence is left-unital under 3-cell composition. -/
@[simp] theorem pentagonCoherence_comp_left_refl
    {a b c d e : A}
    (p : Path a b) (q : Path b c)
    (r : Path c d) (s : Path d e) :
    CellPath.comp
      (CellPath.refl
        (pentagonLeftRoute (A := A) (a := a) (b := b) (c := c) (d := d) (e := e) p q r s))
      (pentagonCoherence (A := A) (a := a) (b := b) (c := c) (d := d) (e := e) p q r s) =
    pentagonCoherence (A := A) (a := a) (b := b) (c := c) (d := d) (e := e) p q r s := by
  simp [CellPath.comp, CellPath.refl]
  rfl

/-- Pentagon coherence is right-unital under 3-cell composition. -/
@[simp] theorem pentagonCoherence_comp_right_refl
    {a b c d e : A}
    (p : Path a b) (q : Path b c)
    (r : Path c d) (s : Path d e) :
    CellPath.comp
      (pentagonCoherence (A := A) (a := a) (b := b) (c := c) (d := d) (e := e) p q r s)
      (CellPath.refl
        (pentagonRightRoute (A := A) (a := a) (b := b) (c := c) (d := d) (e := e) p q r s)) =
    pentagonCoherence (A := A) (a := a) (b := b) (c := c) (d := d) (e := e) p q r s := by
  simp [CellPath.comp, CellPath.refl]
  rfl

/-- Every 2-cell is invertible (since TwoCell lives in Prop). -/
@[simp] theorem inv {p q : Path a b}
    (η : TwoCell (A := A) (a := a) (b := b) p q) :
    TwoCell (A := A) (a := a) (b := b) q p := by
  rcases η with ⟨η'⟩
  exact ⟨RwEq.symm η'⟩

/-- Left inverse law for 2-cell inversion. -/
theorem inv_comp_cancel {p q : Path a b}
    (η : TwoCell (A := A) (a := a) (b := b) p q) :
    comp (inv η) η = RwEq.refl q := by
  apply Subsingleton.elim

/-- Right inverse law for 2-cell inversion. -/
theorem comp_inv_cancel {p q : Path a b}
    (η : TwoCell (A := A) (a := a) (b := b) p q) :
    comp η (inv η) = RwEq.refl p := by
  apply Subsingleton.elim

/-- Double inversion is the identity. -/
@[simp] theorem inv_inv {p q : Path a b}
    (η : TwoCell (A := A) (a := a) (b := b) p q) :
    inv (inv η) = η := by
  apply Subsingleton.elim

/-- Inversion reverses vertical composition (anti-homomorphism). -/
@[simp] theorem inv_comp_antihom {p q r : Path a b}
    (η : TwoCell (A := A) (a := a) (b := b) p q)
    (θ : TwoCell (A := A) (a := a) (b := b) q r) :
    inv (comp η θ) = comp (inv θ) (inv η) := by
  apply Subsingleton.elim

/-- Inversion distributes over horizontal composition. -/
@[simp] theorem inv_hcomp_distrib {f g : Path a b} {h k : Path b c}
    (η : TwoCell (A := A) (a := a) (b := b) f g)
    (θ : TwoCell (A := A) (a := b) (b := c) h k) :
    inv (hcomp (A := A) (a := a) (b := b) (c := c) η θ) =
      hcomp (A := A) (a := a) (b := b) (c := c) (inv η) (inv θ) := by
  apply Subsingleton.elim

/-- Left whiskering commutes with inversion. -/
@[simp] theorem whiskerLeft_inv (f : Path a b) {g h : Path b c}
    (η : TwoCell (A := A) (a := b) (b := c) g h) :
    inv (whiskerLeft (A := A) (a := a) (b := b) (c := c) f η) =
      whiskerLeft (A := A) (a := a) (b := b) (c := c) f (inv η) := by
  apply Subsingleton.elim

/-- Right whiskering commutes with inversion. -/
@[simp] theorem whiskerRight_inv {f g : Path a b} (h : Path b c)
    (η : TwoCell (A := A) (a := a) (b := b) f g) :
    inv (whiskerRight (A := A) (a := a) (b := b) (c := c) h η) =
      whiskerRight (A := A) (a := a) (b := b) (c := c) h (inv η) := by
  apply Subsingleton.elim

/-- The identity 2-cell is self-inverse. -/
@[simp] theorem inv_id (p : Path a b) :
    inv (id (A := A) (a := a) (b := b) p) = id (A := A) (a := a) (b := b) p := by
  apply Subsingleton.elim

/-- The associator is invertible with explicit inverse. -/
@[simp] theorem assoc_inv (p : Path a b) (q : Path b c) (r : Path c d) :
    TwoCell (A := A) (a := a) (b := d)
      (Path.trans p (Path.trans q r))
      (Path.trans (Path.trans p q) r) :=
  inv (assoc (A := A) (a := a) (b := b) (c := c) (d := d) p q r)

/-- The left unitor is invertible with explicit inverse. -/
@[simp] theorem leftUnitor_inv (p : Path a b) :
    TwoCell (A := A) (a := a) (b := b)
      p (Path.trans (Path.refl a) p) :=
  inv (leftUnitor (A := A) (a := a) (b := b) p)

/-- The right unitor is invertible with explicit inverse. -/
@[simp] theorem rightUnitor_inv (p : Path a b) :
    TwoCell (A := A) (a := a) (b := b)
      p (Path.trans p (Path.refl b)) :=
  inv (rightUnitor (A := A) (a := a) (b := b) p)

/-- The associator composes with its inverse to the identity (left). -/
theorem assoc_assoc_inv (p : Path a b) (q : Path b c) (r : Path c d) :
    comp (assoc (A := A) (a := a) (b := b) (c := c) (d := d) p q r)
      (assoc_inv (A := A) (a := a) (b := b) (c := c) (d := d) p q r) =
    RwEq.refl (Path.trans (Path.trans p q) r) := by
  apply Subsingleton.elim

/-- The associator composes with its inverse to the identity (right). -/
theorem assoc_inv_assoc (p : Path a b) (q : Path b c) (r : Path c d) :
    comp (assoc_inv (A := A) (a := a) (b := b) (c := c) (d := d) p q r)
      (assoc (A := A) (a := a) (b := b) (c := c) (d := d) p q r) =
    RwEq.refl (Path.trans p (Path.trans q r)) := by
  apply Subsingleton.elim

/-- Eckmann-Hilton: for endomorphism 2-cells on the reflexivity path,
vertical composition is commutative. -/
@[simp] theorem eckmann_hilton
    (η θ : TwoCell (A := A) (a := a) (b := a) (Path.refl a) (Path.refl a)) :
    comp η θ = comp θ η := by
  apply Subsingleton.elim

/-- The two standard ways of composing four 2-cells coincide.  Since
`TwoCell` values live in `Prop`, the equality follows from proof
irrelevance, but the lemma is recorded for convenient rewriting. -/
@[simp] theorem interchange_eq_interchange'
    {f₀ f₁ f₂ : Path a b} {g₀ g₁ g₂ : Path b c}
    (η₁ : TwoCell (A := A) (a := a) (b := b) f₀ f₁)
    (η₂ : TwoCell (A := A) (a := a) (b := b) f₁ f₂)
    (θ₁ : TwoCell (A := A) (a := b) (b := c) g₀ g₁)
    (θ₂ : TwoCell (A := A) (a := b) (b := c) g₁ g₂) :
    interchange (A := A) (a := a) (b := b) (c := c)
        (η₁ := η₁) (η₂ := η₂) (θ₁ := θ₁) (θ₂ := θ₂) =
      interchange' (A := A) (a := a) (b := b) (c := c)
        (η₁ := η₁) (η₂ := η₂) (θ₁ := θ₁) (θ₂ := θ₂) := by
  apply Subsingleton.elim

/-- Convenient `simp`-friendly restatement of the interchange law.  It
rewrites a vertical composite of horizontal composites into a horizontal
composite of vertical composites. -/
@[simp] theorem comp_hcomp_hcomp
    {f₀ f₁ f₂ : Path a b} {g₀ g₁ g₂ : Path b c}
    (η₁ : TwoCell (A := A) (a := a) (b := b) f₀ f₁)
    (η₂ : TwoCell (A := A) (a := a) (b := b) f₁ f₂)
    (θ₁ : TwoCell (A := A) (a := b) (b := c) g₀ g₁)
    (θ₂ : TwoCell (A := A) (a := b) (b := c) g₁ g₂) :
    comp
        (hcomp (A := A) (a := a) (b := b) (c := c) η₁ θ₁)
        (hcomp (A := A) (a := a) (b := b) (c := c) η₂ θ₂) =
      hcomp (A := A) (a := a) (b := b) (c := c)
        (comp (A := A) (a := a) (b := b)
          (p := f₀) (q := f₁) (r := f₂) η₁ η₂)
        (comp (A := A) (a := b) (b := c)
          (p := g₀) (q := g₁) (r := g₂) θ₁ θ₂) := by
  exact interchange_law (A := A) (a := a) (b := b) (c := c) η₁ η₂ θ₁ θ₂

end TwoCell

namespace Tactic

open Lean.Elab.Tactic

syntax (name := rwEqAuto) "rwEq_auto" : tactic

macro_rules
  | `(tactic| rwEq_auto) =>
      `(tactic|
        first
          | simp (config := {contextual := true})
          | exact RwEq.refl _
          | refine RwEq.symm ?_; rwEq_auto
          | refine RwEq.trans ?_ ?_; first | rwEq_auto | rwEq_auto)

syntax (name := twoCellAuto) "twoCell_auto" : tactic

macro_rules
  | `(tactic| twoCell_auto) =>
      `(tactic| rwEq_auto)

end Tactic

section WeakBicategoryStructure

universe u' v w

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- The operations of a bicategory without any law: 0-, 1- and 2-cells, vertical and
horizontal composition, whiskering, and chosen 2-cells of the shapes of the associator,
the unitors, the pentagon and the triangle.  `WeakBicategory` adds the laws. -/
structure WeakBicategoryData (Obj : Type u') where
  Hom : Obj → Obj → Sort v
  TwoCell : ∀ {a b : Obj}, Hom a b → Hom a b → Sort w
  id₁ : ∀ a, Hom a a
  comp :
    ∀ {a b c : Obj}, Hom a b → Hom b c → Hom a c
  id₂ :
    ∀ {a b : Obj} (f : Hom a b), TwoCell f f
  vcomp :
    ∀ {a b : Obj} {f g h : Hom a b},
      TwoCell f g → TwoCell g h → TwoCell f h
  whiskerLeft :
    ∀ {a b c : Obj} (f : Hom a b) {g h : Hom b c},
      TwoCell g h → TwoCell (comp f g) (comp f h)
  whiskerRight :
    ∀ {a b c : Obj} {f g : Hom a b} (h : Hom b c),
      TwoCell f g → TwoCell (comp f h) (comp g h)
  hcomp :
    ∀ {a b c : Obj} {f g : Hom a b} {h k : Hom b c},
      TwoCell f g → TwoCell h k →
        TwoCell (comp f h) (comp g k)
  assoc :
    ∀ {a b c d : Obj},
      (f : Hom a b) → (g : Hom b c) → (h : Hom c d) →
      TwoCell (comp (comp f g) h) (comp f (comp g h))
  leftUnitor :
    ∀ {a b : Obj} (f : Hom a b),
      TwoCell (comp (id₁ a) f) f
  rightUnitor :
    ∀ {a b : Obj} (f : Hom a b),
      TwoCell (comp f (id₁ b)) f
  pentagon :
    ∀ {a b c d e : Obj},
      (f : Hom a b) → (g : Hom b c) → (h : Hom c d) → (k : Hom d e) →
      TwoCell (comp (comp (comp f g) h) k)
              (comp f (comp g (comp h k)))
  triangle :
    ∀ {a b c : Obj},
      (f : Hom a b) → (g : Hom b c) →
      TwoCell (comp (comp f (id₁ b)) g) (comp f g)

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- A bicategory (Bénabou; Johnson and Yau, *2-Dimensional Categories*,
Definition 2.1.3), written with composition in diagrammatic order.

Vertical composition makes each `Hom a b` a category, horizontal composition is a
functor, whiskering is horizontal composition with an identity, the associator and the
unitors are invertible and natural, and the pentagon and the triangle commute.  The
fields `pentagon` and `triangle` of `WeakBicategoryData` are the common values of the two
sides of these diagrams. -/
structure WeakBicategory.{u₀, v₀, w₀} (Obj : Type u₀)
    extends WeakBicategoryData.{u₀, v₀, w₀} Obj where
  /-- Vertical composition is associative. -/
  vcomp_assoc :
    ∀ {a b : Obj} {f g h i : Hom a b}
      (η : TwoCell f g) (θ : TwoCell g h) (ι : TwoCell h i),
      vcomp (vcomp η θ) ι = vcomp η (vcomp θ ι)
  /-- Left identity for vertical composition. -/
  vcomp_left_id :
    ∀ {a b : Obj} {f g : Hom a b} (η : TwoCell f g),
      vcomp (id₂ f) η = η
  /-- Right identity for vertical composition. -/
  vcomp_right_id :
    ∀ {a b : Obj} {f g : Hom a b} (η : TwoCell f g),
      vcomp η (id₂ g) = η
  /-- Horizontal composition preserves identity 2-cells. -/
  hcomp_id :
    ∀ {a b c : Obj} (f : Hom a b) (g : Hom b c),
      hcomp (id₂ f) (id₂ g) = id₂ (comp f g)
  /-- Interchange law between vertical and horizontal composition. -/
  interchange :
    ∀ {a b c : Obj} {f₀ f₁ f₂ : Hom a b} {g₀ g₁ g₂ : Hom b c}
      (η₁ : TwoCell f₀ f₁) (η₂ : TwoCell f₁ f₂)
      (θ₁ : TwoCell g₀ g₁) (θ₂ : TwoCell g₁ g₂),
      vcomp (hcomp η₁ θ₁) (hcomp η₂ θ₂) =
        hcomp (vcomp η₁ η₂) (vcomp θ₁ θ₂)
  /-- Right whiskering is horizontal composition with an identity on the right. -/
  hcomp_id_left :
    ∀ {a b c : Obj} {f g : Hom a b} {h : Hom b c}
      (η : TwoCell f g),
      hcomp η (id₂ h) = whiskerRight h η
  /-- Left whiskering is horizontal composition with an identity on the left. -/
  hcomp_id_right :
    ∀ {a b c : Obj} {f : Hom a b} {g h : Hom b c}
      (η : TwoCell g h),
      hcomp (id₂ f) η = whiskerLeft f η
  /-- The inverse of the associator. -/
  assocInv :
    ∀ {a b c d : Obj} (f : Hom a b) (g : Hom b c) (h : Hom c d),
      TwoCell (comp f (comp g h)) (comp (comp f g) h)
  assoc_assocInv :
    ∀ {a b c d : Obj} (f : Hom a b) (g : Hom b c) (h : Hom c d),
      vcomp (assoc f g h) (assocInv f g h) = id₂ (comp (comp f g) h)
  assocInv_assoc :
    ∀ {a b c d : Obj} (f : Hom a b) (g : Hom b c) (h : Hom c d),
      vcomp (assocInv f g h) (assoc f g h) = id₂ (comp f (comp g h))
  /-- The inverse of the left unitor. -/
  leftUnitorInv : ∀ {a b : Obj} (f : Hom a b), TwoCell f (comp (id₁ a) f)
  leftUnitor_leftUnitorInv :
    ∀ {a b : Obj} (f : Hom a b),
      vcomp (leftUnitor f) (leftUnitorInv f) = id₂ (comp (id₁ a) f)
  leftUnitorInv_leftUnitor :
    ∀ {a b : Obj} (f : Hom a b),
      vcomp (leftUnitorInv f) (leftUnitor f) = id₂ f
  /-- The inverse of the right unitor. -/
  rightUnitorInv : ∀ {a b : Obj} (f : Hom a b), TwoCell f (comp f (id₁ b))
  rightUnitor_rightUnitorInv :
    ∀ {a b : Obj} (f : Hom a b),
      vcomp (rightUnitor f) (rightUnitorInv f) = id₂ (comp f (id₁ b))
  rightUnitorInv_rightUnitor :
    ∀ {a b : Obj} (f : Hom a b),
      vcomp (rightUnitorInv f) (rightUnitor f) = id₂ f
  /-- Naturality of the associator in all three arguments. -/
  assoc_natural :
    ∀ {a b c d : Obj} {f f' : Hom a b} {g g' : Hom b c} {h h' : Hom c d}
      (η : TwoCell f f') (θ : TwoCell g g') (ι : TwoCell h h'),
      vcomp (hcomp (hcomp η θ) ι) (assoc f' g' h') =
        vcomp (assoc f g h) (hcomp η (hcomp θ ι))
  /-- Naturality of the left unitor. -/
  leftUnitor_natural :
    ∀ {a b : Obj} {f g : Hom a b} (η : TwoCell f g),
      vcomp (whiskerLeft (id₁ a) η) (leftUnitor g) = vcomp (leftUnitor f) η
  /-- Naturality of the right unitor. -/
  rightUnitor_natural :
    ∀ {a b : Obj} {f g : Hom a b} (η : TwoCell f g),
      vcomp (whiskerRight (id₁ b) η) (rightUnitor g) = vcomp (rightUnitor f) η
  /-- The pentagon cell is the composite of three associators. -/
  pentagon_left :
    ∀ {a b c d e : Obj}
      (f : Hom a b) (g : Hom b c) (h : Hom c d) (k : Hom d e),
      vcomp
          (vcomp (whiskerRight k (assoc f g h)) (assoc f (comp g h) k))
          (whiskerLeft f (assoc g h k)) = pentagon f g h k
  /-- The pentagon cell is the composite of two associators. -/
  pentagon_right :
    ∀ {a b c d e : Obj}
      (f : Hom a b) (g : Hom b c) (h : Hom c d) (k : Hom d e),
      vcomp (assoc (comp f g) h k) (assoc f g (comp h k)) = pentagon f g h k
  /-- The triangle cell is the associator followed by the left unitor. -/
  triangle_left :
    ∀ {a b c : Obj} (f : Hom a b) (g : Hom b c),
      vcomp (assoc f (id₁ b) g) (whiskerLeft f (leftUnitor g)) = triangle f g
  /-- The triangle cell is the whiskered right unitor. -/
  triangle_right :
    ∀ {a b c : Obj} (f : Hom a b) (g : Hom b c),
      whiskerRight g (rightUnitor f) = triangle f g

end WeakBicategoryStructure

/-! ### What the laws exclude

With one object, one 1-cell and the elements of a monoid `M` as 2-cells, where one
multiplication is both the vertical and the horizontal composition, the interchange law
says that `M` is commutative.  This is the Eckmann–Hilton argument with content that can
fail.  The monoid laws are needed: `mul x y := x` satisfies interchange on every type.
So the operations of `twoFoldDelooping M` form a bicategory exactly when `M` is
commutative.  In `weakBicategory` below all laws hold for free, because `TwoCell` is a
proposition there. -/

section Delooping

universe w'

/-- The interchange law for the operations of a bicategory: composing two 2-cells side by
side and then vertically agrees with composing vertically first. -/
def WeakBicategoryData.Interchange.{u₀, v₀, w₀} {Obj : Type u₀}
    (W : WeakBicategoryData.{u₀, v₀, w₀} Obj) : Prop :=
  ∀ {a b c : Obj} {f₀ f₁ f₂ : W.Hom a b} {g₀ g₁ g₂ : W.Hom b c}
    (η₁ : W.TwoCell f₀ f₁) (η₂ : W.TwoCell f₁ f₂)
    (θ₁ : W.TwoCell g₀ g₁) (θ₂ : W.TwoCell g₁ g₂),
    W.vcomp (W.hcomp η₁ θ₁) (W.hcomp η₂ θ₂) =
      W.hcomp (W.vcomp η₁ η₂) (W.vcomp θ₁ θ₂)

/-- The interchange law for a bicategory.  It always holds: `WeakBicategory.interchange_holds`. -/
def WeakBicategory.Interchange.{u₀, v₀, w₀} {Obj : Type u₀}
    (W : WeakBicategory.{u₀, v₀, w₀} Obj) : Prop :=
  W.toWeakBicategoryData.Interchange

/-- Every bicategory satisfies the interchange law. -/
theorem WeakBicategory.interchange_holds.{u₀, v₀, w₀} {Obj : Type u₀}
    (W : WeakBicategory.{u₀, v₀, w₀} Obj) : W.Interchange :=
  fun η₁ η₂ θ₁ θ₂ => W.interchange η₁ η₂ θ₁ θ₂

/-- One object, one 1-cell and `M` as the 2-cells, with `mul` as both vertical
and horizontal composition.  These are only the operations; they form a bicategory when
`mul` is a commutative monoid (`twoFoldDeloopingBicategory`). -/
def twoFoldDelooping (M : Type w') (mul : M → M → M) (one : M) :
    WeakBicategoryData Unit where
  Hom := fun _ _ => Unit
  TwoCell := fun _ _ => M
  id₁ := fun _ => ()
  comp := fun _ _ => ()
  id₂ := fun _ => one
  vcomp := fun η θ => mul η θ
  whiskerLeft := fun _ _ _ η => η
  whiskerRight := fun _ η => η
  hcomp := fun η θ => mul η θ
  assoc := fun _ _ _ => one
  leftUnitor := fun _ => one
  rightUnitor := fun _ => one
  pentagon := fun _ _ _ _ => one
  triangle := fun _ _ => one

/-- For a monoid `M`, interchange holds in `twoFoldDelooping M` exactly when
`M` is commutative. -/
theorem twoFoldDelooping_interchange_iff {M : Type w'} {mul : M → M → M} {one : M}
    (assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (one_mul : ∀ x, mul one x = x) (mul_one : ∀ x, mul x one = x) :
    (twoFoldDelooping M mul one).Interchange ↔ ∀ x y : M, mul x y = mul y x := by
  constructor
  · intro h x y
    have h' : mul (mul one x) (mul y one) = mul (mul one y) (mul x one) :=
      h (a := ()) (b := ()) (c := ()) (f₀ := ()) (f₁ := ()) (f₂ := ())
        (g₀ := ()) (g₁ := ()) (g₂ := ()) one y x one
    simpa only [one_mul, mul_one] using h'
  · intro comm
    have key : ∀ w x y z : M, mul (mul w y) (mul x z) = mul (mul w x) (mul y z) := by
      intro w x y z
      rw [assoc, assoc, ← assoc y, ← assoc x, comm y x]
    intro _ _ _ _ _ _ _ _ _ η₁ η₂ θ₁ θ₂
    exact key η₁ η₂ θ₁ θ₂

/-- For words in two letters under concatenation the operations are associative and unital,
and the interchange law fails. -/
theorem twoFoldDelooping_words_not_interchange :
    ¬ (twoFoldDelooping (List Bool) (· ++ ·) []).Interchange := by
  rw [twoFoldDelooping_interchange_iff List.append_assoc List.nil_append List.append_nil]
  exact fun h => absurd (h [true] [false]) (by decide)

/-- A commutative monoid is a bicategory with one object and one 1-cell. -/
def twoFoldDeloopingBicategory (M : Type w') (mul : M → M → M) (one : M)
    (assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (one_mul : ∀ x, mul one x = x) (mul_one : ∀ x, mul x one = x)
    (comm : ∀ x y, mul x y = mul y x) : WeakBicategory Unit where
  toWeakBicategoryData := twoFoldDelooping M mul one
  vcomp_assoc := assoc
  vcomp_left_id := one_mul
  vcomp_right_id := mul_one
  hcomp_id := fun _ _ => one_mul one
  interchange := (twoFoldDelooping_interchange_iff assoc one_mul mul_one).2 comm
  hcomp_id_left := mul_one
  hcomp_id_right := one_mul
  assocInv := fun _ _ _ => one
  assoc_assocInv := fun _ _ _ => one_mul one
  assocInv_assoc := fun _ _ _ => one_mul one
  leftUnitorInv := fun _ => one
  leftUnitor_leftUnitorInv := fun _ => one_mul one
  leftUnitorInv_leftUnitor := fun _ => one_mul one
  rightUnitorInv := fun _ => one
  rightUnitor_rightUnitorInv := fun _ => one_mul one
  rightUnitorInv_rightUnitor := fun _ => one_mul one
  assoc_natural := fun η θ ι =>
    (mul_one _).trans ((assoc η θ ι).trans (one_mul _).symm)
  leftUnitor_natural := fun η => (mul_one η).trans (one_mul η).symm
  rightUnitor_natural := fun η => (mul_one η).trans (one_mul η).symm
  pentagon_left := fun _ _ _ _ => (_root_.congrArg (mul · one) (one_mul one)).trans (one_mul one)
  pentagon_right := fun _ _ _ _ => one_mul one
  triangle_left := fun _ _ => one_mul one
  triangle_right := fun _ _ => rfl

/-- The operations that a monoid gives on one object and one 1-cell satisfy the laws of a
bicategory exactly when the monoid is commutative. -/
theorem twoFoldDelooping_isBicategory_iff {M : Type w'} {mul : M → M → M} {one : M}
    (assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (one_mul : ∀ x, mul one x = x) (mul_one : ∀ x, mul x one = x) :
    (∃ W : WeakBicategory Unit, W.toWeakBicategoryData = twoFoldDelooping M mul one) ↔
      ∀ x y : M, mul x y = mul y x := by
  constructor
  · rintro ⟨W, hW⟩
    have h : W.toWeakBicategoryData.Interchange := W.interchange_holds
    rw [hW] at h
    exact (twoFoldDelooping_interchange_iff assoc one_mul mul_one).1 h
  · exact fun comm => ⟨twoFoldDeloopingBicategory M mul one assoc one_mul mul_one comm, rfl⟩

end Delooping

section WeakTwoGroupoidStructure

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- A weak 2-groupoid: a bicategory where every 2-cell is invertible and every 1-cell has
an inverse up to (invertible) 2-cells. -/
structure WeakTwoGroupoid.{u', u_1, u_2} (Obj : Type u')
    extends WeakBicategory.{u', u_1, u_2} Obj where
  /-- Inversion on 2-cells. -/
  inv₂ :
    ∀ {a b : Obj} {f g : Hom a b}, TwoCell f g → TwoCell g f
  /-- Left inverse law for 2-cells. -/
  vcomp_left_inv :
    ∀ {a b : Obj} {f g : Hom a b} (η : TwoCell f g), vcomp (inv₂ η) η = id₂ g
  /-- Right inverse law for 2-cells. -/
  vcomp_right_inv :
    ∀ {a b : Obj} {f g : Hom a b} (η : TwoCell f g), vcomp η (inv₂ η) = id₂ f
  /-- Inversion on 1-cells. -/
  inv₁ :
    ∀ {a b : Obj}, Hom a b → Hom b a
  /-- Left inverse law witnessed by a 2-cell. -/
  leftInv₁ :
    ∀ {a b : Obj} (f : Hom a b),
      TwoCell (comp (inv₁ f) f) (id₁ b)
  /-- Right inverse law witnessed by a 2-cell. -/
  rightInv₁ :
    ∀ {a b : Obj} (f : Hom a b),
      TwoCell (comp f (inv₁ f)) (id₁ a)

end WeakTwoGroupoidStructure

/-- Computational paths and rewrite-equality 2-cells form a bicategory.  Its 2-cells are
propositions, so every equation between 2-cells holds by proof irrelevance. -/
noncomputable def weakBicategory (A : Type u) :
    WeakBicategory (Obj := A) where
  Hom := fun a b => Path a b
  TwoCell := fun {a b} p q =>
    TwoCell (A := A) (a := a) (b := b) p q
  id₁ := fun a => Path.refl a
  comp := fun p q => Path.trans p q
  id₂ := fun {a b} f =>
    TwoCell.id (A := A) (a := a) (b := b) f
  vcomp := fun {a b} {f g h} η θ =>
    TwoCell.comp (A := A) (a := a) (b := b)
      (p := f) (q := g) (r := h) η θ
  whiskerLeft := fun {a b c} f {g h} η =>
    (TwoCell.whiskerLeft (A := A) (a := a) (b := b) (c := c)
      (f := f) (g := g) (h := h) η)
  whiskerRight := fun {a b c} {f g} h η =>
    (TwoCell.whiskerRight (A := A) (a := a) (b := b) (c := c)
      (f := f) (g := g) (h := h) η)
  hcomp := fun {a b c} {f g} {h k} η θ =>
    (TwoCell.hcomp (A := A) (a := a) (b := b) (c := c)
      (f := f) (g := g) (h := h) (k := k) η θ)
  assoc := fun {a b c d} f g h =>
    TwoCell.assoc (A := A) (a := a) (b := b) (c := c) (d := d) f g h
  leftUnitor := fun {a b} (f : Path a b) =>
    TwoCell.leftUnitor (A := A) (a := a) (b := b) f
  rightUnitor := fun {a b} (f : Path a b) =>
    TwoCell.rightUnitor (A := A) (a := a) (b := b) f
  pentagon := fun {a b c d e}
      (f : Path a b) (g : Path b c) (h : Path c d) (k : Path d e) =>
    TwoCell.pentagon (A := A) (a := a) (b := b) (c := c)
      (d := d) (e := e) f g h k
  triangle := fun {a b c} (f : Path a b) (g : Path b c) =>
    TwoCell.triangle (A := A) (a := a) (b := b) (c := c) f g
  vcomp_assoc := by intros; apply Subsingleton.elim
  vcomp_left_id := by intros; apply Subsingleton.elim
  vcomp_right_id := by intros; apply Subsingleton.elim
  hcomp_id := by intros; apply Subsingleton.elim
  interchange := by intros; apply Subsingleton.elim
  hcomp_id_left := by intros; apply Subsingleton.elim
  hcomp_id_right := by intros; apply Subsingleton.elim
  assocInv := fun p q r => TwoCell.assoc_inv p q r
  assoc_assocInv := by intros; apply Subsingleton.elim
  assocInv_assoc := by intros; apply Subsingleton.elim
  leftUnitorInv := fun p => TwoCell.leftUnitor_inv p
  leftUnitor_leftUnitorInv := by intros; apply Subsingleton.elim
  leftUnitorInv_leftUnitor := by intros; apply Subsingleton.elim
  rightUnitorInv := fun p => TwoCell.rightUnitor_inv p
  rightUnitor_rightUnitorInv := by intros; apply Subsingleton.elim
  rightUnitorInv_rightUnitor := by intros; apply Subsingleton.elim
  assoc_natural := by intros; apply Subsingleton.elim
  leftUnitor_natural := by intros; apply Subsingleton.elim
  rightUnitor_natural := by intros; apply Subsingleton.elim
  pentagon_left := by intros; apply Subsingleton.elim
  pentagon_right := by intros; apply Subsingleton.elim
  triangle_left := by intros; apply Subsingleton.elim
  triangle_right := by intros; apply Subsingleton.elim

/-- Computational paths organise into a weak 2-groupoid: every path has an
inverse up to rewrite equality. -/
noncomputable def weakTwoGroupoid (A : Type u) :
    WeakTwoGroupoid (Obj := A) where
  toWeakBicategory := weakBicategory A
  inv₂ := fun η => TwoCell.inv η
  vcomp_left_inv := by intros; apply Subsingleton.elim
  vcomp_right_inv := by intros; apply Subsingleton.elim
  inv₁ := fun {_ _} f => Path.symm f
  leftInv₁ := fun {_ _} f =>
    ⟨rweq_cmpA_inv_left (A := A) (p := f)⟩
  rightInv₁ := fun {_ _} f =>
    ⟨rweq_cmpA_inv_right (A := A) (p := f)⟩

end Path
end ComputationalPaths
