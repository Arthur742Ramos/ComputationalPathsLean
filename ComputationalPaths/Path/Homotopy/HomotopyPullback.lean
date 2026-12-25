/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.CompPath.PullbackPaths
import ComputationalPaths.Path.Homotopy.HoTT

/-!
# Homotopy Properties of Pullback Squares

This module defines homotopy pullback squares by comparison with the computational
pullback `CompPath.Pullback`, whose points are pairs `(x, y)` with a path from `f x` to
`g y`, trace included.

## Key Results

- `HomotopyPullbackSquare`: a square that commutes up to Path-valued homotopy and whose
  comparison map to the computational pullback is bijective.
- `HomotopyPullbackSquare.of_eq`: a strictly commuting square, with a trace for each point
  and a bijective comparison map.  If some trace is never used, the comparison map is
  surjective only when `f x ≠ g y` for all `x` and `y` (`ne_of_compareOfEq_surjective`).
- `HomotopyPullbackSquare.ofTraces`: the pairs with `f x = g y`, together with a list of
  steps, are a homotopy pullback.
- `pullback_square_commutes`: the square of the computational pullback is one.
- `not_homotopyPullback_empty`: a commuting square that is not a homotopy pullback.

## References

- HoTT Book, Chapter 2 (pullbacks and homotopies).
-/

namespace ComputationalPaths
namespace Path
namespace HomotopyPullback

open HoTT
open CompPath

universe u

/-! ## Definition -/

/-- A homotopy pullback square.  For maps f : X → Z and g : Y → Z with projections
    p1 : P → X and p2 : P → Y, a homotopy from f ∘ p1 to g ∘ p2 is given such that the
    comparison map P → Pullback, p ↦ (p1 p, p2 p, comm p), is bijective.

    The points of the computational pullback carry the trace of a path, so `P` has a point
    for every such path.  The type of pairs with `f x = g y` has only one point for each
    pair, so it doesn't satisfy this unless it is empty; with a list of steps added to each
    pair it does (`ofTraces`). -/
structure HomotopyPullbackSquare {X Y Z P : Type u}
    (f : X → Z) (g : Y → Z) (p1 : P → X) (p2 : P → Y) : Type u where
  /-- Pointwise homotopy witnessing the commutative square. -/
  comm : FunHomotopy (fun p => f (p1 p)) (fun p => g (p2 p))
  /-- The comparison map to the computational pullback is injective. -/
  compare_injective : ∀ p q : P,
    CompPath.Pullback.mk (f := f) (g := g) (p1 p) (p2 p) (comm p) =
      CompPath.Pullback.mk (p1 q) (p2 q) (comm q) → p = q
  /-- The comparison map to the computational pullback is surjective. -/
  compare_surjective : ∀ z : CompPath.Pullback X Y Z f g,
    ∃ p : P, CompPath.Pullback.mk (p1 p) (p2 p) (comm p) = z

namespace HomotopyPullbackSquare

/-! ## Basic properties -/

/-- The comparison map to the computational pullback, for a square that commutes by the
equality `h` and has a trace `t p` for each point `p`. -/
noncomputable def compareOfEq {X Y Z P : Type u} {f : X → Z} {g : Y → Z}
    {p1 : P → X} {p2 : P → Y}
    (h : (fun p => f (p1 p)) = (fun p => g (p2 p)))
    (t : P → List (ComputationalPaths.Step Z)) (p : P) :
    CompPath.Pullback X Y Z f g :=
  CompPath.Pullback.mk (p1 p) (p2 p) (Path.mk (t p) (_root_.congrArg (fun k => k p) h))

/-- If some trace `s` is never used, the comparison map is surjective only if `f` and `g`
agree at no pair of points, because the pullback has a point with trace `s` over each such
pair.  So one fixed trace, for example a single step, is enough only when `P` is empty. -/
theorem ne_of_compareOfEq_surjective {X Y Z P : Type u} {f : X → Z} {g : Y → Z}
    {p1 : P → X} {p2 : P → Y}
    (h : (fun p => f (p1 p)) = (fun p => g (p2 p)))
    (t : P → List (ComputationalPaths.Step Z))
    (s : List (ComputationalPaths.Step Z)) (hs : ∀ p, t p ≠ s)
    (surj : ∀ z, ∃ p : P, compareOfEq h t p = z) (x : X) (y : Y) : f x ≠ g y := by
  intro e
  obtain ⟨p, hp⟩ := surj (CompPath.Pullback.mk x y (Path.mk s e))
  exact hs p (_root_.congrArg
    (fun z : CompPath.Pullback X Y Z f g => (CompPath.Pullback.comm z).steps) hp)

/-- A square that commutes by the equality `h`, with a trace for each point of `P`, is a
homotopy pullback square if its comparison map is bijective.  See `ofTraces` for an
example. -/
noncomputable def of_eq {X Y Z P : Type u} {f : X → Z} {g : Y → Z}
    {p1 : P → X} {p2 : P → Y}
    (h : (fun p => f (p1 p)) = (fun p => g (p2 p)))
    (t : P → List (ComputationalPaths.Step Z))
    (inj : ∀ p q : P, compareOfEq h t p = compareOfEq h t q → p = q)
    (surj : ∀ z, ∃ p : P, compareOfEq h t p = z) :
    HomotopyPullbackSquare f g p1 p2 where
  comm := fun p => Path.mk (t p) (_root_.congrArg (fun k => k p) h)
  compare_injective := inj
  compare_surjective := surj

/-- The set of pairs `(x, y)` with `f x = g y`, together with a list of steps in `Z`, is a
homotopy pullback of `f` and `g`. -/
noncomputable def ofTraces {X Y Z : Type u} (f : X → Z) (g : Y → Z) :
    HomotopyPullbackSquare f g
      (fun p : {q : X × Y // f q.1 = g q.2} × List (ComputationalPaths.Step Z) => p.1.1.1)
      (fun p => p.1.1.2) :=
  of_eq (funext fun p => p.1.2) (fun p => p.2)
    (by
      rintro ⟨⟨⟨x, y⟩, e⟩, s⟩ ⟨⟨⟨x', y'⟩, e'⟩, s'⟩ h
      have h1 : (x, y) = (x', y') := _root_.congrArg CompPath.Pullback.pair h
      have h2 : s = s' := _root_.congrArg
        (fun z : CompPath.Pullback X Y Z f g => (CompPath.Pullback.comm z).steps) h
      cases h1
      cases h2
      rfl)
    (by
      rintro ⟨⟨x, y⟩, ⟨s, e⟩⟩
      exact ⟨(⟨(x, y), e⟩, s), rfl⟩)

/-- The homotopy of a homotopy pullback square, reversed. -/
noncomputable def symm {X Y Z P : Type u} {f : X → Z} {g : Y → Z}
    {p1 : P → X} {p2 : P → Y} (h : HomotopyPullbackSquare f g p1 p2) :
    FunHomotopy (fun p => g (p2 p)) (fun p => f (p1 p)) :=
  fun p => Path.symm (h.comm p)

/-- The homotopy of `of_eq` at `p` is the path with trace `t p` and proof `h` at `p`. -/
noncomputable def of_eq_apply_path {X Y Z P : Type u} {f : X → Z} {g : Y → Z}
    {p1 : P → X} {p2 : P → Y}
    (h : (fun p => f (p1 p)) = (fun p => g (p2 p)))
    (t : P → List (ComputationalPaths.Step Z))
    (inj : ∀ p q : P, compareOfEq h t p = compareOfEq h t q → p = q)
    (surj : ∀ z, ∃ p : P, compareOfEq h t p = z) (p : P) :
    Path ((of_eq h t inj surj).comm p)
      (Path.mk (t p) (_root_.congrArg (fun k => k p) h)) :=
  Path.refl _

end HomotopyPullbackSquare

/-! ## Pullback square in the path setting -/

/-- `Path` witness for the first projection of a pullback constructor. -/
noncomputable def pullback_fst_mk_path {A B C : Type u} {f : A → C} {g : B → C}
    (a : A) (b : B) (h : Path (f a) (g b)) :
    Path
      (CompPath.Pullback.fst (CompPath.Pullback.mk (A := A) (B := B) (C := C) (f := f)
      (g := g) a b h))
      a :=
  Path.stepChain (CompPath.Pullback.fst_mk (A := A) (B := B) (C := C) (f := f) (g := g) a b h)

/-- `Path` witness for the second projection of a pullback constructor. -/
noncomputable def pullback_snd_mk_path {A B C : Type u} {f : A → C} {g : B → C}
    (a : A) (b : B) (h : Path (f a) (g b)) :
    Path
      (CompPath.Pullback.snd (CompPath.Pullback.mk (A := A) (B := B) (C := C) (f := f)
      (g := g) a b h))
      b :=
  Path.stepChain (CompPath.Pullback.snd_mk (A := A) (B := B) (C := C) (f := f) (g := g) a b h)

/-- `Path` witness for the commuting path of a pullback constructor. -/
noncomputable def pullback_comm_mk_path {A B C : Type u} {f : A → C} {g : B → C}
    (a : A) (b : B) (h : Path (f a) (g b)) :
    Path
      (CompPath.Pullback.comm (CompPath.Pullback.mk (A := A) (B := B) (C := C) (f := f)
      (g := g) a b h))
      h :=
  Path.stepChain (CompPath.Pullback.comm_mk (A := A) (B := B) (C := C) (f := f) (g := g) a b h)

/-- `Path` witness for eta expansion of pullback elements. -/
noncomputable def pullback_mk_eta_path {A B C : Type u} {f : A → C} {g : B → C}
    (x : CompPath.Pullback A B C f g) :
    Path
      (CompPath.Pullback.mk (A := A) (B := B) (C := C) (f := f) (g := g)
        (CompPath.Pullback.fst x) (CompPath.Pullback.snd x) (CompPath.Pullback.comm x))
      x :=
  Path.stepChain (CompPath.Pullback.mk_eta (A := A) (B := B) (C := C) (f := f) (g := g) x)

/-- `Path` witness for the first projection of a lifted pullback cone. -/
noncomputable def pullback_fst_lift_path {A B C X : Type u} {f : A → C} {g : B → C}
    (p : X → A) (q : X → B) (h : ∀ x : X, Path (f (p x)) (g (q x))) (x : X) :
    Path
      (CompPath.Pullback.fst (CompPath.Pullback.lift (A := A) (B := B) (C := C) (f := f)
      (g := g) p q h x))
      (p x) :=
  Path.stepChain (CompPath.Pullback.fst_lift (A := A) (B := B) (C := C) (f := f) (g := g) p q h x)

/-- `Path` witness for the second projection of a lifted pullback cone. -/
noncomputable def pullback_snd_lift_path {A B C X : Type u} {f : A → C} {g : B → C}
    (p : X → A) (q : X → B) (h : ∀ x : X, Path (f (p x)) (g (q x))) (x : X) :
    Path
      (CompPath.Pullback.snd (CompPath.Pullback.lift (A := A) (B := B) (C := C) (f := f)
      (g := g) p q h x))
      (q x) :=
  Path.stepChain (CompPath.Pullback.snd_lift (A := A) (B := B) (C := C) (f := f) (g := g) p q h x)

/-- `Path` witness for the commuting component of a lifted pullback cone. -/
noncomputable def pullback_comm_lift_path {A B C X : Type u} {f : A → C} {g : B → C}
    (p : X → A) (q : X → B) (h : ∀ x : X, Path (f (p x)) (g (q x))) (x : X) :
    Path
      (CompPath.Pullback.comm (CompPath.Pullback.lift (A := A) (B := B) (C := C) (f := f)
      (g := g) p q h x))
      (h x) :=
  Path.stepChain (CompPath.Pullback.comm_lift (A := A) (B := B) (C := C) (f := f) (g := g) p q h x)

/-- `Path` witness for the left round-trip of the pullback universal property. -/
noncomputable def pullback_cone_left_inv_path {A B C X : Type u} {f : A → C} {g : B → C}
    (k : X → CompPath.Pullback A B C f g) :
    Path
      ((CompPath.Pullback.coneEquiv (A := A) (B := B) (C := C) (f := f) (g := g) X).invFun
        ((CompPath.Pullback.coneEquiv (A := A) (B := B) (C := C) (f := f) (g := g) X).toFun k))
      k :=
  Path.stepChain
    ((CompPath.Pullback.coneEquiv (A := A) (B := B) (C := C) (f := f) (g := g) X).left_inv k)

/-- `Path` witness for the right round-trip of the pullback universal property. -/
noncomputable def pullback_cone_right_inv_path {A B C X : Type u} {f : A → C} {g : B → C}
    (c : CompPath.Pullback.Cone (A := A) (B := B) (C := C) (f := f) (g := g) X) :
    Path
      ((CompPath.Pullback.coneEquiv (A := A) (B := B) (C := C) (f := f) (g := g) X).toFun
        ((CompPath.Pullback.coneEquiv (A := A) (B := B) (C := C) (f := f) (g := g) X).invFun c))
      c :=
  Path.stepChain
    ((CompPath.Pullback.coneEquiv (A := A) (B := B) (C := C) (f := f) (g := g) X).right_inv c)

/-- Re-export the sigma-style path eta witness for computational pullbacks. -/
noncomputable def pullback_path_eta {A B C : Type u} {f : A → C} {g : B → C}
    {x y : CompPath.Pullback A B C f g} (p : Path x y) :
    RwEq
      (CompPath.Pullback.pathFromData (A := A) (B := B) (C := C) (f := f) (g := g)
        (CompPath.Pullback.pathToData (A := A) (B := B) (C := C) (f := f) (g := g) p))
      p :=
  CompPath.Pullback.path_eta (A := A) (B := B) (C := C) (f := f) (g := g) p

/-- The square of the computational pullback is a homotopy pullback square; its comparison
map is the identity. -/
noncomputable def pullback_square_commutes {A B C : Type u} (f : A → C) (g : B → C) :
    HomotopyPullbackSquare f g
      (CompPath.Pullback.fst (f := f) (g := g))
      (CompPath.Pullback.snd (f := f) (g := g)) where
  comm := fun x => CompPath.Pullback.comm (f := f) (g := g) x
  compare_injective := fun _ _ h => h
  compare_surjective := fun z => ⟨z, rfl⟩

/-- The empty type is not the homotopy pullback of two maps that agree at some pair of
points, although the square always commutes. -/
theorem not_homotopyPullback_empty {A B C : Type} (f : A → C) (g : B → C)
    (a : A) (b : B) (h : f a = g b)
    (sq : HomotopyPullbackSquare f g (fun x : Empty => x.elim) (fun x : Empty => x.elim)) :
    False := by
  obtain ⟨p, _⟩ := sq.compare_surjective (CompPath.Pullback.mk a b (Path.ofEq h))
  exact p.elim

/-- Pointwise access to the commuting path of the canonical computational pullback square. -/
noncomputable def pullback_square_commutes_path {A B C : Type u} (f : A → C) (g : B → C)
    (x : CompPath.Pullback A B C f g) :
    Path (f (CompPath.Pullback.fst x)) (g (CompPath.Pullback.snd x)) :=
  (pullback_square_commutes f g).comm x

/-! ## Summary

We defined homotopy pullback squares by a bijective comparison map to the computational
pullback, and showed that the square of the computational pullback is one and that a
commuting square need not be.
-/

end HomotopyPullback
end Path
end ComputationalPaths
