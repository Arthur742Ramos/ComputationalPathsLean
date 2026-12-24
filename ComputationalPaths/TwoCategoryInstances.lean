/-
# Concrete instances of the 2-category typeclasses

We build a `StrictTwoCategory` whose objects are types in a fixed universe,
1-cells are functions, and 2-cells between parallel functions are
`PLift (f = g)` (propositional equality lifted to `Type`).  The laws for
2-cells hold because `PLift (f = g)` is a subsingleton.  The instances of `HasVcompAssoc`,
`HasHcompFunctorial` and `HasInterchange` repeat three of them.

`EqTwoCat` has no 2-cells between different functions.  `monoidTwoCat` has more 2-cells: one
for each element of a commutative monoid.  `optionTwoMonad` is a 2-monad on `EqTwoCat`, and
its strict algebras include pointed types (`pointedAlgebra`).
-/

import ComputationalPaths.Path.Category.TwoCategories

/-!
# Examples of strict 2-categories and a 2-monad

- `EqTwoCat`: types, functions, and equalities of functions as 2-cells.
- `monoidTwoCat`: one object and one 1-cell, with a commutative monoid as 2-cells.
- `no_wordTwoCat`: 2-cells on an identity 1-cell cannot be words in two letters
  under concatenation.
- `optionTwoMonad`: `Option` as a 2-monad on `EqTwoCat`; its strict algebras are
  given by a chosen point (`pointedAlgebra`, `algebra_eq_pointed`).
-/

namespace ComputationalPaths

universe u

/-- Two proofs of propositions that are both true are heterogeneously equal. -/
private theorem plift_heq {p q : Prop} (x : PLift p) (y : PLift q) : HEq x y := by
  have h : p = q := propext ⟨fun _ => y.down, fun _ => x.down⟩
  subst h
  exact heq_of_eq (Subsingleton.elim x y)

-- ============================================================
-- §1  The "Type / Fun / PLift Eq" strict 2-category
-- ============================================================

/-- Canonical strict 2-category: 0-cells = types, 1-cells = functions,
    2-cells = `PLift (f = g)` (propositional equality lifted to `Type 0`). -/
noncomputable def EqTwoCat : StrictTwoCategory.{u+1, u, 0} where
  Obj   := Type u
  Hom   := fun A B => (A → B)
  TwoHom := fun f g => PLift (f = g)
  id₁   := fun _ => id
  comp₁ := fun f g => g ∘ f
  id₂   := fun _ => ⟨rfl⟩
  vcomp := fun ⟨α⟩ ⟨β⟩ => ⟨α.trans β⟩
  hcomp := fun {_ _ _} {f f'} {g g'} ⟨α⟩ ⟨β⟩ =>
    ⟨show g ∘ f = g' ∘ f' from α ▸ β ▸ rfl⟩
  assoc₁ := fun _ _ _ => rfl
  leftId₁ := fun _ => rfl
  rightId₁ := fun _ => rfl
  vcomp_assoc := fun _ _ _ => Subsingleton.elim _ _
  id_vcomp := fun _ => Subsingleton.elim _ _
  vcomp_id := fun _ => Subsingleton.elim _ _
  hcomp_id := fun _ _ => Subsingleton.elim _ _
  interchange := fun _ _ _ _ => Subsingleton.elim _ _
  hcomp_assoc := fun _ _ _ => plift_heq _ _
  id_hcomp := fun _ => plift_heq _ _
  hcomp_id₁ := fun _ => plift_heq _ _

/-- Left unit for vertical composition in `EqTwoCat`, computed directly. -/
theorem eqTwoCat_vcomp_id_left {A B : Type u} {f g : A → B}
    (α : PLift (f = g)) :
    EqTwoCat.vcomp (EqTwoCat.id₂ f) α = α := by
  cases α
  rfl

/-- Right unit for vertical composition in `EqTwoCat`, computed directly. -/
theorem eqTwoCat_vcomp_id_right {A B : Type u} {f g : A → B}
    (α : PLift (f = g)) :
    EqTwoCat.vcomp α (EqTwoCat.id₂ g) = α := by
  cases α
  rfl

/-- Associativity of vertical composition follows by direct path computation. -/
theorem eqTwoCat_vcomp_assoc_explicit {A B : Type u} {f g h i : A → B}
    (α : PLift (f = g)) (β : PLift (g = h)) (γ : PLift (h = i)) :
    EqTwoCat.vcomp (EqTwoCat.vcomp α β) γ = EqTwoCat.vcomp α (EqTwoCat.vcomp β γ) := by
  cases α
  cases β
  cases γ
  rfl

-- Any two elements of `PLift (f = g)` are equal.
private theorem plift_eq_subsingleton {α : Prop} (a b : PLift α) : a = b := by
  cases a; cases b; congr

-- ============================================================
-- §2  HasVcompAssoc — vertical composition is associative
-- ============================================================

noncomputable instance instHasVcompAssoc_EqTwoCat : HasVcompAssoc EqTwoCat.{u} where
  vcomp_assoc := fun _ _ _ => plift_eq_subsingleton _ _

-- ============================================================
-- §3  HasHcompFunctorial — hcomp preserves identities
-- ============================================================

noncomputable instance instHasHcompFunctorial_EqTwoCat : HasHcompFunctorial EqTwoCat.{u} where
  hcomp_id := fun _ _ => plift_eq_subsingleton _ _

-- ============================================================
-- §4  HasInterchange — the interchange law
-- ============================================================

noncomputable instance instHasInterchange_EqTwoCat : HasInterchange EqTwoCat.{u} where
  interchange := fun _ _ _ _ => plift_eq_subsingleton _ _

-- ============================================================
-- §5  A commutative monoid as a 2-category
-- ============================================================

/-- One object, one 1-cell, and the elements of a commutative monoid as 2-cells. -/
def monoidTwoCat (M : Type u) (mul : M → M → M) (one : M)
    (assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (one_mul : ∀ x, mul one x = x) (mul_one : ∀ x, mul x one = x)
    (comm : ∀ x y, mul x y = mul y x) : StrictTwoCategory.{0, 0, u} where
  Obj := Unit
  Hom := fun _ _ => Unit
  TwoHom := fun _ _ => M
  id₁ := fun _ => ()
  comp₁ := fun _ _ => ()
  id₂ := fun _ => one
  vcomp := mul
  hcomp := mul
  assoc₁ := fun _ _ _ => rfl
  leftId₁ := fun _ => rfl
  rightId₁ := fun _ => rfl
  vcomp_assoc := assoc
  id_vcomp := one_mul
  vcomp_id := mul_one
  hcomp_id := fun _ _ => one_mul one
  interchange := fun x y z t => by
    show mul (mul x z) (mul y t) = mul (mul x y) (mul z t)
    rw [assoc, assoc, ← assoc z, ← assoc y, comm z y]
  hcomp_assoc := fun x y z => heq_of_eq (assoc x y z)
  id_hcomp := fun x => heq_of_eq (one_mul x)
  hcomp_id₁ := fun x => heq_of_eq (mul_one x)

/-- No strict 2-category with one object and one 1-cell has the words in two letters, under
concatenation, as its 2-cells: by the Eckmann–Hilton argument the 2-cells commute. -/
theorem no_wordTwoCat :
    ¬ ∃ (C : StrictTwoCategory.{0, 0, 0}) (a : C.Obj)
      (e : C.TwoHom (C.id₁ a) (C.id₁ a) → List Bool),
      (∀ α β, e (C.vcomp α β) = e α ++ e β) ∧ ∃ α β, e α = [true] ∧ e β = [false] := by
  rintro ⟨C, a, e, he, α, β, hα, hβ⟩
  have h := _root_.congrArg e (C.endo_id₁_comm α β)
  rw [he, he, hα, hβ] at h
  exact absurd h (by decide)

-- ============================================================
-- §6  A 2-monad
-- ============================================================

/-- Adding a point, as a 2-monad on types and functions. -/
noncomputable def optionTwoMonad : TwoMonad EqTwoCat.{u} where
  T := Option
  TMap := fun f => Option.map f
  TMap₂ := fun ⟨h⟩ => ⟨h ▸ rfl⟩
  η := fun _ => some
  μ := fun _ => Option.join
  TMap_id := fun A => funext fun x => by cases x <;> rfl
  TMap_comp := fun f g => funext fun x => by cases x <;> rfl
  TMap₂_id := fun _ => Subsingleton.elim (α := PLift _) _ _
  TMap₂_vcomp := fun _ _ => Subsingleton.elim (α := PLift _) _ _
  TMap₂_hcomp := fun _ _ => plift_heq _ _
  η_natural := fun _ => rfl
  μ_natural := fun f => funext fun x => by rcases x with _ | _ | _ <;> rfl
  η_natural₂ := fun _ => plift_heq _ _
  μ_natural₂ := fun _ => plift_heq _ _
  assocLaw := fun A => funext fun x => by rcases x with _ | _ | _ | _ <;> rfl
  leftUnitLaw := fun A => funext fun x => by cases x <;> rfl
  rightUnitLaw := fun A => funext fun x => by cases x <;> rfl

/-- A type with a chosen point is a strict algebra for `optionTwoMonad`. -/
noncomputable def pointedAlgebra (A : Type u) (a : A) : StrictAlgebra EqTwoCat optionTwoMonad where
  carrier := A
  action := fun x => Option.getD x a
  assocLaw := funext fun x => by rcases x with _ | _ | _ <;> rfl
  unitLaw := rfl

/-- Every strict algebra for `optionTwoMonad` is given by its point. -/
theorem algebra_eq_pointed (X : StrictAlgebra EqTwoCat.{u} optionTwoMonad) :
    ∃ a : X.carrier, X.action = fun x : Option X.carrier => Option.getD x a := by
  refine ⟨X.action none, funext fun x => ?_⟩
  cases x with
  | none => rfl
  | some y => exact congrFun X.unitLaw y

end ComputationalPaths
