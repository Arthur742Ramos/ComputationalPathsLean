/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Syntax

/-!
# Values of the groupoid model

In the groupoid model of `Model.lean` every type denotes a groupoid that varies
along the context.  All these groupoids share one set of values, `Val M`, which
holds their points and their arrows alike: an arrow of a type is a point of its
identity types.

* `Model S`: a groupoid that interprets the graph, and a set with an action of
  that groupoid for each family symbol.
* `Val M`: base points, arrows of the base, points of families, pairs, and `star`,
  which is the only arrow of a type without loops.
* `one`, `inv`, `mul`: total operations on values.  The groupoid laws hold for
  them as soon as the values are arrows that fit together.
-/

namespace ComputationalPaths.DependentPath

open TypedPath

universe u

variable {G : Graph.{u}}

/-- Data for the groupoid model: a groupoid for the base type, and for each family
symbol a set over each point with an action of the arrows. -/
structure Model (S : Families.{u} G) extends Interp G where
  /-- Points of all families. -/
  El : Type u
  /-- The points of a family over a base point. -/
  Fib : S.Sym → B.Ob → El → Prop
  /-- Transport along an arrow. -/
  act : B.Ar → El → El
  act_fib : ∀ {F p x}, Fib F (B.src p) x → Fib F (B.tgt p) (act p x)
  act_one : ∀ {F v x}, Fib F v x → act (B.one v) x = x
  act_mul : ∀ {F p q x} (h : B.tgt p = B.src q), Fib F (B.src p) x →
    act (B.mul p q h) x = act q (act p x)
  /-- The given points. -/
  pt : ∀ {F v}, S.Pt F v → El
  pt_fib : ∀ {F v} (x : S.Pt F v), Fib F (vertex v) (pt x)
  act_pt : ∀ {F v w} {e : G.Edge v w} {x : S.Pt F v} {y : S.Pt F w},
    S.Over e x y → act (edge e) (pt x) = pt y
  /-- A loop at each point of the base that commutes with all arrows.  The eta step
  for pairs of base points is read as this loop on the first component.  The
  identity loops always qualify. -/
  turn : B.Ob → B.Ar
  src_turn : ∀ v, B.src (turn v) = v
  tgt_turn : ∀ v, B.tgt (turn v) = v
  turn_natural : ∀ p, B.mul (turn (B.src p)) p (tgt_turn _) =
    B.mul p (turn (B.tgt p)) (src_turn _).symm
  /-- If the calculus has the triangle rule for pairs, there is no turn. -/
  turn_eq : S.Triangle → ∀ v, turn v = B.one v

attribute [simp] Model.src_turn Model.tgt_turn

variable {S : Families.{u} G}

namespace Model

/-- The arrow of a base path, with its ends. -/
def arrowAux (M : Model S) : {v w : G.Vertex} → BasePath G v w →
    { p : M.B.Ar // M.B.src p = M.vertex v ∧ M.B.tgt p = M.vertex w }
  | _, _, .edge e => ⟨M.edge e, M.src_edge e, M.tgt_edge e⟩
  | _, _, .refl v => ⟨M.B.one (M.vertex v), M.B.src_one _, M.B.tgt_one _⟩
  | _, _, .symm p =>
      let a := M.arrowAux p
      ⟨M.B.inv a.1, (M.B.src_inv _).trans a.2.2, (M.B.tgt_inv _).trans a.2.1⟩
  | _, _, .trans p q =>
      let a := M.arrowAux p
      let b := M.arrowAux q
      ⟨M.B.mul a.1 b.1 (a.2.2.trans b.2.1.symm), (M.B.src_mul _ _ _).trans a.2.1,
        (M.B.tgt_mul _ _ _).trans b.2.2⟩

/-- The arrow of a base path. -/
def arrow (M : Model S) {v w : G.Vertex} (p : BasePath G v w) : M.B.Ar := (M.arrowAux p).1

theorem src_arrow (M : Model S) {v w : G.Vertex} (p : BasePath G v w) :
    M.B.src (M.arrow p) = M.vertex v := (M.arrowAux p).2.1

theorem tgt_arrow (M : Model S) {v w : G.Vertex} (p : BasePath G v w) :
    M.B.tgt (M.arrow p) = M.vertex w := (M.arrowAux p).2.2

/-- The model validates the relations: related base paths have the same arrow. -/
def Validates (M : Model S) (R : Relations G) : Prop :=
  ∀ v w (p q : BasePath G v w), R v w p q → M.arrow p = M.arrow q

end Model

/-- Values of the model. -/
inductive Val (M : Model S) : Type u where
  /-- A point of the base. -/
  | ob (x : M.B.Ob)
  /-- An arrow of the base. -/
  | ar (p : M.B.Ar)
  /-- A point of a family. -/
  | el (x : M.El)
  /-- A point or an arrow of a pair type. -/
  | pair (x y : Val M)
  /-- The arrow of a type without loops. -/
  | star

namespace Val

variable {M : Model S}

/-- The identity arrow at a value. -/
def one : Val M → Val M
  | ob x => ar (M.B.one x)
  | pair x y => pair x.one y.one
  | _ => star

/-- The inverse of an arrow. -/
def inv : Val M → Val M
  | ar p => ar (M.B.inv p)
  | pair x y => pair x.inv y.inv
  | x => x

open Classical in
/-- The composite of two arrows, and `star` if they do not fit together. -/
noncomputable def mul : Val M → Val M → Val M
  | ar p, ar q => if h : M.B.tgt p = M.B.src q then ar (M.B.mul p q h) else star
  | pair x y, pair x' y' => pair (x.mul x') (y.mul y')
  | _, _ => star

/-- First component. -/
def fst : Val M → Val M
  | pair x _ => x
  | _ => star

/-- Second component. -/
def snd : Val M → Val M
  | pair _ y => y
  | _ => star

/-- The action of an arrow of the base on a point of a family. -/
def act : Val M → Val M → Val M
  | ar p, el x => el (M.act p x)
  | _, x => x

/-- The arrow of the eta step at a pair.  At a pair of base points it turns the
first component, and elsewhere it is the identity. -/
def turn : Val M → Val M
  | pair (ob x) (ob y) => pair (ar (M.turn x)) (ar (M.B.one y))
  | x => x.one

theorem turn_eq_one (h : S.Triangle) (x : Val M) : x.turn = x.one := by
  cases x with
  | pair x y => cases x <;> cases y <;> first | rfl | simp only [turn, one, M.turn_eq h]
  | _ => rfl

theorem mul_ar {p q : M.B.Ar} (h : M.B.tgt p = M.B.src q) :
    mul (ar p) (ar q) = (ar (M.B.mul p q h) : Val M) := by
  simp only [mul, dif_pos h]

@[simp] theorem mul_pair (x y x' y' : Val M) :
    mul (pair x y) (pair x' y') = pair (x.mul x') (y.mul y') := rfl

@[simp] theorem mul_star_star : mul (star : Val M) star = star := rfl

@[simp] theorem star_mul (x : Val M) : mul star x = star := by cases x <;> rfl

@[simp] theorem mul_star (x : Val M) : mul x star = star := by cases x <;> rfl

@[simp] theorem one_mul_one (x : Val M) : mul x.one x.one = x.one := by
  induction x with
  | ob x => exact (mul_ar (by simp)).trans (congrArg ar (M.B.one_mul _ _ _))
  | pair x y ih ih' => exact congr2 pair ih ih'
  | _ => rfl

theorem inv_one (x : Val M) : inv x.one = x.one := by
  induction x with
  | ob x =>
      refine congrArg ar (Gpd.eq_inv_of_mul M.B (x := x) (by simp) ?_).symm
      simp
  | pair x y ih ih' => exact congr2 pair ih ih'
  | _ => rfl

@[simp] theorem one_inv (x : Val M) : one x.inv = x.one := by
  induction x with
  | pair x y ih ih' => exact congr2 pair ih ih'
  | _ => rfl

theorem mul_assoc (x : Val M) : ∀ y z, mul (mul x y) z = mul x (mul y z) := by
  induction x with
  | ar p =>
      intro y z
      cases y with
      | ar q =>
          cases z with
          | ar r =>
              by_cases h : M.B.tgt p = M.B.src q <;> by_cases h' : M.B.tgt q = M.B.src r <;>
                simp [mul, h, h', M.B.assoc]
          | _ => by_cases h : M.B.tgt p = M.B.src q <;> simp [mul, h]
      | pair y y' => cases z <;> rfl
      | _ => rfl
  | pair x x' ih ih' =>
      intro y z
      cases y with
      | pair y y' =>
          cases z with
          | pair z z' => exact congr2 pair (ih y z) (ih' y' z')
          | _ => rfl
      | ar q =>
          cases z with
          | ar r => by_cases h' : M.B.tgt q = M.B.src r <;> simp [mul, h']
          | _ => rfl
      | _ => rfl
  | _ => intro y z; cases y <;> cases z <;> simp [mul]

theorem inv_mul_rev (x : Val M) : ∀ y, inv (mul x y) = mul y.inv x.inv := by
  induction x with
  | ar p =>
      rintro (_ | q | _ | _ | _) <;> try rfl
      by_cases h : M.B.tgt p = M.B.src q
      · rw [mul_ar h]
        refine Eq.trans ?_ (mul_ar (by simp [h])).symm
        refine congrArg ar (Gpd.eq_inv_of_mul M.B (x := M.B.tgt q) (by simp) ?_).symm
        have e : M.B.mul (M.B.inv p) (M.B.mul p q h) (by simp) = q := by
          rw [← M.B.assoc _ _ _ (by simp) (by simpa using h),
            M.B.mul_congr (M.B.inv_mul p (by simp)) rfl _ (by simpa using h)]
          simp
        rw [M.B.assoc _ _ _ _ _ (by simp) (by simp [h]), M.B.mul_congr rfl e _ (by simp)]
        simp
      · simp [mul, inv, h, Ne.symm h]
  | pair x x' ih ih' =>
      rintro (_ | _ | _ | ⟨y, y'⟩ | _) <;> try rfl
      exact congr2 pair (ih y) (ih' y')
  | _ => intro y; cases y <;> rfl

end Val

end ComputationalPaths.DependentPath
