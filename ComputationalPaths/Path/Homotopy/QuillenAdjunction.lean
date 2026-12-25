/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.ModelCategory
import Mathlib.Logic.IsEmpty.Defs

/-!
# Quillen Adjunctions for Path Model Categories

This module defines Quillen adjunction data for model categories built from
computational paths. The adjunction is expressed using `Path`-valued hom
equivalences, and the Quillen conditions are recorded as preservation of
cofibrations and fibrations.

## Key Results

- `PathSimpleEquiv`: path-valued equivalence data.
- `ModelFunctor`: path-level functors between model categories.
- `ModelAdjunction`: adjunction data for model functors, natural in both variables, with
  `ModelAdjunction.unit_natural` and `ModelAdjunction.triangle`.
- `LeftQuillen`, `RightQuillen`, `QuillenAdjunction`.
- `identityQuillenAdjunction`: identity Quillen adjunction.
- `ModelAdjunction.objEquiv`: the unit and counit are paths, so an adjunction is an
  equivalence on objects.
- `isEmpty_quillen_bool_unit`: there is none between `Bool` and `Unit`.
- `notQuillenAdjunction`: the swap on `Bool`, a Quillen adjunction other than the
  identity.

## References

- Quillen, "Homotopical Algebra"
- Hovey, "Model Categories"
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace QuillenAdjunction

universe u v

/-! ## Path-based equivalences -/

/-- Path-based equivalence structure. -/
structure PathSimpleEquiv (α : Type u) (β : Type v) where
  /-- Forward map. -/
  toFun : α → β
  /-- Inverse map. -/
  invFun : β → α
  /-- Inverse after forward map, witnessed by a path. -/
  left_inv : ∀ x : α, Path (invFun (toFun x)) x
  /-- Forward after inverse map, witnessed by a path. -/
  right_inv : ∀ y : β, Path (toFun (invFun y)) y

/-- Identity path equivalence. -/
noncomputable def pathSimpleEquivRefl (α : Type u) : PathSimpleEquiv α α :=
  { toFun := _root_.id
    invFun := _root_.id
    left_inv := fun x => Path.refl x
    right_inv := fun x => Path.refl x }

/-! ## Model-category functors -/

section ModelFunctor

variable {A : Type u} {B : Type v}

/-- A path-level functor between model categories. -/
structure ModelFunctor (M : ModelCategory A) (N : ModelCategory B) where
  /-- Action on objects. -/
  obj : A → B
  /-- Action on paths. -/
  map : {a b : A} → Path a b → Path (obj a) (obj b)
  /-- Preservation of reflexive paths. -/
  map_refl : ∀ a, Path (map (Path.refl a)) (Path.refl (obj a))
  /-- Preservation of path composition. -/
  map_trans : ∀ {a b c : A} (p : Path a b) (q : Path b c),
    Path (map (Path.trans p q)) (Path.trans (map p) (map q))

namespace ModelFunctor

/-- Identity model functor. -/
noncomputable def id (M : ModelCategory A) : ModelFunctor M M :=
  { obj := _root_.id
    map := fun p => p
    map_refl := fun a => Path.refl (Path.refl a)
    map_trans := fun p q => Path.refl (Path.trans p q) }

end ModelFunctor

end ModelFunctor

/-! ## Adjunction data -/

section ModelAdjunction

variable {A : Type u} {B : Type v}
variable {M : ModelCategory A} {N : ModelCategory B}
variable {F : ModelFunctor M N} {G : ModelFunctor N M}

/-- Adjunction data for model functors, expressed with path equivalences that are natural in
both variables. -/
structure ModelAdjunction (M : ModelCategory A) (N : ModelCategory B)
    (F : ModelFunctor M N) (G : ModelFunctor N M) where
  /-- Path equivalence between hom types. -/
  homEquiv :
    ∀ a b, PathSimpleEquiv (Path (F.obj a) b) (Path a (G.obj b))
  /-- Naturality in the first variable: the transpose of `F p · q` is `p` followed by the
  transpose of `q`. -/
  homEquiv_natural_left : ∀ {a' a : A} {b : B} (p : Path a' a) (q : Path (F.obj a) b),
    Path ((homEquiv a' b).toFun (Path.trans (F.map p) q))
      (Path.trans p ((homEquiv a b).toFun q))
  /-- Naturality in the second variable: the transpose of `q · r` is the transpose of `q`
  followed by `G r`. -/
  homEquiv_natural_right : ∀ {a : A} {b b' : B} (q : Path (F.obj a) b) (r : Path b b'),
    Path ((homEquiv a b').toFun (Path.trans q r))
      (Path.trans ((homEquiv a b).toFun q) (G.map r))

namespace ModelAdjunction

/-- Unit of a model adjunction. -/
noncomputable def unit (adj : ModelAdjunction M N F G) (a : A) :
    Path a (G.obj (F.obj a)) :=
  (adj.homEquiv a (F.obj a)).toFun (Path.refl (F.obj a))

/-- Counit of a model adjunction. -/
noncomputable def counit (adj : ModelAdjunction M N F G) (b : B) :
    Path (F.obj (G.obj b)) b :=
  (adj.homEquiv (G.obj b) b).invFun (Path.refl (G.obj b))

/-- The transpose of `q` is the unit followed by `G q`. -/
noncomputable def toFun_eq_unit (adj : ModelAdjunction M N F G) {a : A} {b : B}
    (q : Path (F.obj a) b) :
    Path ((adj.homEquiv a b).toFun q) (Path.trans (adj.unit a) (G.map q)) :=
  Path.trans
    (Path.stepChain (_root_.congrArg (adj.homEquiv a b).toFun (Path.trans_refl_left q).symm))
    (adj.homEquiv_natural_right (Path.refl (F.obj a)) q)

/-- The unit is natural: `p · η = η · G (F p)`. -/
noncomputable def unit_natural (adj : ModelAdjunction M N F G) {a a' : A} (p : Path a a') :
    Path (Path.trans p (adj.unit a')) (Path.trans (adj.unit a) (G.map (F.map p))) :=
  Path.trans (Path.symm (adj.homEquiv_natural_left p (Path.refl (F.obj a'))))
    (Path.trans
      (Path.stepChain (_root_.congrArg (adj.homEquiv a (F.obj a')).toFun
        (Path.trans_refl_right (F.map p))))
      (adj.toFun_eq_unit (F.map p)))

/-- A triangle identity: `F η` followed by the counit is the identity. -/
theorem triangle (adj : ModelAdjunction M N F G) (a : A) :
    Path.trans (F.map (adj.unit a)) (adj.counit (F.obj a)) = Path.refl (F.obj a) := by
  have h := (adj.homEquiv_natural_left (adj.unit a) (adj.counit (F.obj a))).toEq
  have hc : (adj.homEquiv (G.obj (F.obj a)) (F.obj a)).toFun (adj.counit (F.obj a)) =
      Path.refl (G.obj (F.obj a)) := ((adj.homEquiv _ _).right_inv _).toEq
  rw [hc, Path.trans_refl_right] at h
  have h' := _root_.congrArg (adj.homEquiv a (F.obj a)).invFun h
  exact ((adj.homEquiv _ _).left_inv _).toEq.symm.trans
    (h'.trans ((adj.homEquiv _ _).left_inv _).toEq)

end ModelAdjunction

end ModelAdjunction

/-! ## Quillen conditions -/

section QuillenConditions

variable {A : Type u} {B : Type v}

/-- Left Quillen condition: preserves cofibrations and trivial cofibrations. -/
noncomputable def LeftQuillen (M : ModelCategory A) (N : ModelCategory B)
    (F : ModelFunctor M N) : Prop :=
  (∀ {a b : A} (p : Path a b), M.cof p → N.cof (F.map p)) ∧
  (∀ {a b : A} (p : Path a b),
    ModelCategory.trivialCofibration M p →
      ModelCategory.trivialCofibration N (F.map p))

/-- Right Quillen condition: preserves fibrations and trivial fibrations. -/
noncomputable def RightQuillen (M : ModelCategory A) (N : ModelCategory B)
    (F : ModelFunctor M N) : Prop :=
  (∀ {a b : A} (p : Path a b), M.fib p → N.fib (F.map p)) ∧
  (∀ {a b : A} (p : Path a b),
    ModelCategory.trivialFibration M p →
      ModelCategory.trivialFibration N (F.map p))

end QuillenConditions

/-! ## Quillen adjunctions -/

section QuillenAdjunction

variable {A : Type u} {B : Type v}

/-- Quillen adjunction between model categories. -/
structure _root_.ComputationalPaths.Path.Homotopy.QuillenAdjunction (M : ModelCategory A)
    (N : ModelCategory B) where
  /-- Left adjoint functor. -/
  left : ModelFunctor M N
  /-- Right adjoint functor. -/
  right : ModelFunctor N M
  /-- Path-based adjunction data. -/
  adj : ModelAdjunction M N left right
  /-- Left adjoint preserves cofibrations and trivial cofibrations. -/
  left_quillen : LeftQuillen M N left
  /-- Right adjoint preserves fibrations and trivial fibrations. -/
  right_quillen : RightQuillen N M right

/-- Identity adjunction for a model category. -/
noncomputable def identityAdjunction (M : ModelCategory A) :
    ModelAdjunction M M (ModelFunctor.id M) (ModelFunctor.id M) :=
  { homEquiv := fun a b => pathSimpleEquivRefl (Path a b)
    homEquiv_natural_left := fun _ _ => Path.refl _
    homEquiv_natural_right := fun _ _ => Path.refl _ }

/-- Identity Quillen adjunction on a model category. -/
noncomputable def identityQuillenAdjunction (M : ModelCategory A) : QuillenAdjunction M M :=
  { left := ModelFunctor.id M
    right := ModelFunctor.id M
    adj := identityAdjunction (M := M)
    left_quillen := by
      refine And.intro ?_ ?_
      · intro a b p h
        exact h
      · intro a b p h
        exact h
    right_quillen := by
      refine And.intro ?_ ?_
      · intro a b p h
        exact h
      · intro a b p h
        exact h }

/-- Identity Quillen adjunction for the path model structure. -/
noncomputable def pathModelQuillenAdjunction (A : Type u) :
    QuillenAdjunction (pathModelCategory A) (pathModelCategory A) :=
  identityQuillenAdjunction (M := pathModelCategory A)

end QuillenAdjunction

/-! ## What an adjunction says about objects -/

section Objects

variable {A : Type u} {B : Type v}
variable {M : ModelCategory A} {N : ModelCategory B}

namespace ModelAdjunction

variable {F : ModelFunctor M N} {G : ModelFunctor N M}

/-- The left adjoint of a model adjunction is injective on objects, since the unit
is a path. -/
theorem left_injective (adj : ModelAdjunction M N F G) {a a' : A}
    (h : F.obj a = F.obj a') : a = a' :=
  (adj.unit a).toEq.trans ((_root_.congrArg G.obj h).trans (adj.unit a').toEq.symm)

/-- It is also surjective on objects, since the counit is a path. -/
theorem left_surjective (adj : ModelAdjunction M N F G) (b : B) :
    ∃ a, F.obj a = b :=
  ⟨G.obj b, (adj.counit b).toEq⟩

/-- On objects a model adjunction is an equivalence, with the unit and the counit
as the two round trips. -/
noncomputable def objEquiv (adj : ModelAdjunction M N F G) : PathSimpleEquiv A B where
  toFun := F.obj
  invFun := G.obj
  left_inv := fun a => Path.symm (adj.unit a)
  right_inv := fun b => adj.counit b

end ModelAdjunction

/-- There is no Quillen adjunction between the path model categories of `Bool` and
`Unit`, because they have different numbers of objects. -/
theorem isEmpty_quillen_bool_unit :
    IsEmpty (QuillenAdjunction (pathModelCategory Bool) (pathModelCategory Unit)) := by
  constructor
  intro Q
  have h : true = false := Q.adj.left_injective (a := true) (a' := false) rfl
  exact Bool.noConfusion h

end Objects

/-! ## A Quillen adjunction that is not the identity -/

section Negation

/-- Negating both endpoints of every step twice changes nothing. -/
theorem step_map_not_not (s : ComputationalPaths.Step Bool) :
    (s.map Bool.not).map Bool.not = s := by
  cases s with
  | mk x y h => cases h; cases x <;> rfl

/-- Negation of a path from `!a` to `b`, moved to start at `a`. -/
noncomputable def negTranspose {a b : Bool} (p : Path (!a) b) : Path a (!b) :=
  ⟨p.steps.map (ComputationalPaths.Step.map Bool.not), by
    rw [← p.proof, Bool.not_not]⟩

/-- Negation of a path from `a` to `!b`, moved to end at `b`. -/
noncomputable def negTransposeInv {a b : Bool} (p : Path a (!b)) : Path (!a) b :=
  ⟨p.steps.map (ComputationalPaths.Step.map Bool.not), by
    rw [p.proof, Bool.not_not]⟩

/-- Raw paths with the same endpoints are equal when their traces are. -/
theorem path_eq_of_steps_eq {A : Type u} {a b : A} {p q : Path a b}
    (h : p.steps = q.steps) : p = q := by
  cases p
  cases q
  cases h
  rfl

/-- Negating a trace twice gives it back. -/
theorem map_not_not_steps (l : List (ComputationalPaths.Step Bool)) :
    (l.map (ComputationalPaths.Step.map Bool.not)).map
      (ComputationalPaths.Step.map Bool.not) = l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
      simp only [List.map_cons, step_map_not_not, ih]

/-- The functor on `Bool` that swaps the two objects. -/
noncomputable def notFunctor :
    ModelFunctor (pathModelCategory Bool) (pathModelCategory Bool) where
  obj := Bool.not
  map := fun p => Path.congrArg Bool.not p
  map_refl := fun a => Path.stepChain (by simp [Path.congrArg, Path.refl])
  map_trans := fun p q => Path.stepChain (Path.congrArg_trans Bool.not p q)

/-- The swap is adjoint to itself, on raw paths. -/
noncomputable def notAdjunction :
    ModelAdjunction (pathModelCategory Bool) (pathModelCategory Bool)
      notFunctor notFunctor where
  homEquiv := fun a b =>
    { toFun := fun p => negTranspose (a := a) (b := b) p
      invFun := fun p => negTransposeInv (a := a) (b := b) p
      left_inv := fun p => Path.stepChain (by
        cases p with
        | mk l h =>
          exact path_eq_of_steps_eq (map_not_not_steps l))
      right_inv := fun p => Path.stepChain (by
        cases p with
        | mk l h =>
          exact path_eq_of_steps_eq (map_not_not_steps l)) }
  homEquiv_natural_left := fun p q => Path.stepChain (path_eq_of_steps_eq (by
    change ((p.steps.map (ComputationalPaths.Step.map Bool.not)) ++ q.steps).map
        (ComputationalPaths.Step.map Bool.not) =
      p.steps ++ q.steps.map (ComputationalPaths.Step.map Bool.not)
    rw [List.map_append, map_not_not_steps]))
  homEquiv_natural_right := fun q r => Path.stepChain (path_eq_of_steps_eq (by
    change (q.steps ++ r.steps).map (ComputationalPaths.Step.map Bool.not) =
      q.steps.map (ComputationalPaths.Step.map Bool.not) ++
        r.steps.map (ComputationalPaths.Step.map Bool.not)
    rw [List.map_append]))

/-- The swap as a Quillen adjunction. -/
noncomputable def notQuillenAdjunction :
    QuillenAdjunction (pathModelCategory Bool) (pathModelCategory Bool) where
  left := notFunctor
  right := notFunctor
  adj := notAdjunction
  left_quillen :=
    ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, path_is_weak_equivalence (A := Bool) _⟩⟩
  right_quillen :=
    ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, path_is_weak_equivalence (A := Bool) _⟩⟩

/-- It differs from the identity adjunction on objects. -/
theorem notQuillenAdjunction_ne_identity :
    notQuillenAdjunction.left.obj true ≠
      (pathModelQuillenAdjunction Bool).left.obj true := by
  show (!true) ≠ true
  decide

end Negation

end QuillenAdjunction
end Homotopy
end Path
end ComputationalPaths
