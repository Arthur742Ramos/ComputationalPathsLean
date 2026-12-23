/-
# The Quotient Groupoid of Computational Paths

`PathQuotientGroupoid A` is the groupoid with the elements of `A` as objects and the classes
`PathRwQuot A a b` of paths up to rewriting as arrows.  This module proves its groupoid
laws, its property as a quotient, and functoriality.

It is not a free groupoid, although its former name `FreeGroupoid`, which the file still
has, says so.  The free groupoid on a graph extends any assignment of arrows to edges.  `StepGraphMorphism.universal_property` covers only
assignments to all paths that already preserve identities, composition, inverses and
rewrite steps, which is the property of a quotient.  Moreover all paths with the same
endpoints are related by rewriting, so there is at most one arrow between two objects
(`pathQuotientGroupoid_hom_eq`), and every such assignment sends every loop to the identity
(`StepGraphMorphism.onPath_loop`).

The free groupoid on a graph is `Presented.freeGroupoid` in
`Homotopy/PresentedFundamentalGroup.lean`.  `Presented.freeGroupoidFunctorEquiv` is its
universal property, and `Presented.freeGroupoid_loop_ne_id` shows that a loop in the
graph is not the identity there.

All proofs use the explicit `Path.trans`, `Path.symm`, `Path.refl`,
`Step`, and `RwEq` constructors from the core library.
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Rewrite.Quot
import ComputationalPaths.Path.Rewrite.TraceCollapse
import Batteries.Tactic.Alias
namespace ComputationalPaths.Path.Algebra

open ComputationalPaths
open ComputationalPaths.Path

universe u v w

noncomputable section

/-! ## Groupoid and Functor interfaces -/

/-- Minimal groupoid interface: a category with inverses. -/
structure CPGroupoid where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : (a : Obj) → Hom a a
  comp : {a b c : Obj} → Hom a b → Hom b c → Hom a c
  inv : {a b : Obj} → Hom a b → Hom b a
  comp_assoc :
    ∀ {a b c d : Obj} (f : Hom a b) (g : Hom b c) (h : Hom c d),
      comp (comp f g) h = comp f (comp g h)
  id_comp : ∀ {a b : Obj} (f : Hom a b), comp (id a) f = f
  comp_id : ∀ {a b : Obj} (f : Hom a b), comp f (id b) = f
  inv_comp : ∀ {a b : Obj} (f : Hom a b), comp (inv f) f = id b
  comp_inv : ∀ {a b : Obj} (f : Hom a b), comp f (inv f) = id a

namespace CPGroupoid

variable {G : CPGroupoid.{u, v}} {a b c : G.Obj}

/-- A right inverse is the inverse. -/
theorem eq_inv_of_comp_eq_id {f : G.Hom a b} {g : G.Hom b a}
    (h : G.comp f g = G.id a) : g = G.inv f := by
  rw [← G.id_comp g, ← G.inv_comp f, G.comp_assoc, h, G.comp_id]

theorem inv_inv (f : G.Hom a b) : G.inv (G.inv f) = f :=
  (eq_inv_of_comp_eq_id (G.inv_comp f)).symm

theorem inv_id (a : G.Obj) : G.inv (G.id a) = G.id a :=
  (eq_inv_of_comp_eq_id (G.id_comp (G.id a))).symm

theorem inv_comp_rev (f : G.Hom a b) (g : G.Hom b c) :
    G.inv (G.comp f g) = G.comp (G.inv g) (G.inv f) := by
  refine (eq_inv_of_comp_eq_id ?_).symm
  rw [G.comp_assoc, ← G.comp_assoc g, G.comp_inv, G.id_comp, G.comp_inv]

end CPGroupoid

/-- Functor between `CPGroupoid`s. -/
structure CPFunctor (G H : CPGroupoid) where
  obj : G.Obj → H.Obj
  map : {a b : G.Obj} → G.Hom a b → H.Hom (obj a) (obj b)
  map_id : ∀ a, map (G.id a) = H.id (obj a)
  map_comp :
    ∀ {a b c : G.Obj} (f : G.Hom a b) (g : G.Hom b c),
      map (G.comp f g) = H.comp (map f) (map g)

/-- Functors preserve inverses. -/
theorem CPFunctor.map_inv {G H : CPGroupoid} (F : CPFunctor G H) {a b : G.Obj}
    (f : G.Hom a b) : F.map (G.inv f) = H.inv (F.map f) :=
  CPGroupoid.eq_inv_of_comp_eq_id (by rw [← F.map_comp, G.comp_inv, F.map_id])

/-! ## Groupoid laws from Step constructors -/

section PathQuotientLaws

variable {A : Type u}

/-- Left identity via `Step.trans_refl_left`. -/
theorem pathQuotient_id_comp {a b : A} (x : PathRwQuot A a b) :
    PathRwQuot.trans (PathRwQuot.refl a) x = x := by
  refine Quot.inductionOn x (fun p => ?_)
  exact Quot.sound (rweqProp_of_rweq (RwEq.step (Step.trans_refl_left p)))

/-- Right identity via `Step.trans_refl_right`. -/
theorem pathQuotient_comp_id {a b : A} (x : PathRwQuot A a b) :
    PathRwQuot.trans x (PathRwQuot.refl b) = x := by
  refine Quot.inductionOn x (fun p => ?_)
  exact Quot.sound (rweqProp_of_rweq (RwEq.step (Step.trans_refl_right p)))

/-- Associativity via `Step.trans_assoc`. -/
theorem pathQuotient_comp_assoc {a b c d : A}
    (x : PathRwQuot A a b) (y : PathRwQuot A b c) (z : PathRwQuot A c d) :
    PathRwQuot.trans (PathRwQuot.trans x y) z =
      PathRwQuot.trans x (PathRwQuot.trans y z) := by
  refine Quot.inductionOn x (fun p => ?_)
  refine Quot.inductionOn y (fun q => ?_)
  refine Quot.inductionOn z (fun r => ?_)
  exact Quot.sound (rweqProp_of_rweq (RwEq.step (Step.trans_assoc p q r)))

/-- Left inverse via `Step.symm_trans`. -/
theorem pathQuotient_inv_comp {a b : A} (x : PathRwQuot A a b) :
    PathRwQuot.trans (PathRwQuot.symm x) x = PathRwQuot.refl b := by
  refine Quot.inductionOn x (fun p => ?_)
  exact Quot.sound (rweqProp_of_rweq (RwEq.step (Step.symm_trans p)))

/-- Right inverse via `Step.trans_symm`. -/
theorem pathQuotient_comp_inv {a b : A} (x : PathRwQuot A a b) :
    PathRwQuot.trans x (PathRwQuot.symm x) = PathRwQuot.refl a := by
  refine Quot.inductionOn x (fun p => ?_)
  exact Quot.sound (rweqProp_of_rweq (RwEq.step (Step.trans_symm p)))

end PathQuotientLaws

/-! ## The Quotient Groupoid of Paths -/

/-- The groupoid of paths modulo `RwEq`: objects are the elements of `A`, arrows are the
classes in `PathRwQuot`.

This is not a free groupoid.  Between two objects there is one arrow if they are equal and
none otherwise (`pathQuotientGroupoid_hom_eq`, `pathQuotientGroupoid_hom_nonempty_iff`).
The free groupoid on a graph is `Presented.freeGroupoid`. -/
noncomputable def PathQuotientGroupoid (A : Type u) : CPGroupoid where
  Obj := A
  Hom := fun a b => PathRwQuot A a b
  id := fun a => PathRwQuot.refl a
  comp := fun x y => PathRwQuot.trans x y
  inv := fun x => PathRwQuot.symm x
  comp_assoc := fun x y z => pathQuotient_comp_assoc x y z
  id_comp := fun x => pathQuotient_id_comp x
  comp_id := fun x => pathQuotient_comp_id x
  inv_comp := fun x => pathQuotient_inv_comp x
  comp_inv := fun x => pathQuotient_comp_inv x

/-- There is at most one arrow between two objects. -/
theorem pathQuotientGroupoid_hom_eq {A : Type u} {a b : A}
    (x y : (PathQuotientGroupoid A).Hom a b) :
    x = y := by
  refine Quot.inductionOn x (fun p => ?_)
  refine Quot.inductionOn y (fun q => ?_)
  exact Quot.sound (rweqProp_of_rweq (QuotientPathInduction.rweqAny p q))

/-- There is an arrow between two objects exactly when they are equal. -/
theorem pathQuotientGroupoid_hom_nonempty_iff {A : Type u} (a b : A) :
    Nonempty ((PathQuotientGroupoid A).Hom a b) ↔ a = b :=
  ⟨fun ⟨x⟩ => PathRwQuot.toEq x, fun h => ⟨PathRwQuot.ofEq h⟩⟩

/-- The class of a path. -/
noncomputable def ofPath {A : Type u} {a b : A} (p : Path a b) :
    (PathQuotientGroupoid A).Hom a b :=
  Quot.mk _ p

/-- Paths related by a `Step` have the same class. -/
theorem ofPath_eq_of_step {A : Type u} {a b : A}
    {p q : Path a b} (h : Step p q) :
    ofPath p = ofPath (A := A) q :=
  Quot.sound (rweqProp_of_rweq (RwEq.step h))

/-- Paths related by `RwEq` have the same class. -/
theorem ofPath_eq_of_rweq {A : Type u} {a b : A}
    {p q : Path a b} (h : RwEq p q) :
    ofPath p = ofPath (A := A) q :=
  Quot.sound (rweqProp_of_rweq h)

/-! ## The Property as a Quotient -/

/-- An assignment of arrows of a groupoid to all paths of `A` that preserves
identities, composition and inverses, and is constant on `Step`s.

This is more than a graph morphism: it is a functor on paths that respects rewriting. So
factoring it through `PathQuotientGroupoid A` is the property of a quotient, not of a free
groupoid. -/
structure StepGraphMorphism (A : Type u) (G : CPGroupoid.{v, w}) where
  obj : A → G.Obj
  onPath : {a b : A} → Path a b → G.Hom (obj a) (obj b)
  onRefl : ∀ a, onPath (Path.refl a) = G.id (obj a)
  onTrans : ∀ {a b c : A} (p : Path a b) (q : Path b c),
      onPath (Path.trans p q) = G.comp (onPath p) (onPath q)
  onSymm : ∀ {a b : A} (p : Path a b),
      onPath (Path.symm p) = G.inv (onPath p)
  onStep : ∀ {a b : A} {p q : Path a b}, Step p q → onPath p = onPath q

namespace StepGraphMorphism

variable {A : Type u} {G : CPGroupoid.{v, w}}

/-- A Step-graph morphism respects the full `RwEq` closure. -/
theorem onRwEq (F : StepGraphMorphism A G)
    {a b : A} {p q : Path a b} (h : RwEq p q) :
    F.onPath p = F.onPath q := by
  induction h with
  | refl _ => rfl
  | step hStep => exact F.onStep hStep
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Every such assignment sends every loop to the identity, since every loop is
related to the constant one by rewriting.  In particular a loop cannot be sent to a
nontrivial automorphism, as a free groupoid would allow. -/
theorem onPath_loop (F : StepGraphMorphism A G) {a : A} (p : Path a a) :
    F.onPath p = G.id (F.obj a) :=
  (F.onRwEq (QuotientPathInduction.rweqAny p (Path.refl a))).trans (F.onRefl a)

/-- Canonical factorization through the quotient. -/
noncomputable def factorHom (F : StepGraphMorphism A G) {a b : A} :
    PathRwQuot A a b → G.Hom (F.obj a) (F.obj b) :=
  Quot.lift F.onPath (fun _p _q h => F.onRwEq (rweq_of_rweqProp h))

@[simp] theorem factorHom_mk (F : StepGraphMorphism A G)
    {a b : A} (p : Path a b) :
    F.factorHom (Quot.mk _ p) = F.onPath p := rfl

/-- The factorization as a groupoid functor from `PathQuotientGroupoid A`. -/
noncomputable def factorFunctor (F : StepGraphMorphism A G) :
    CPFunctor (PathQuotientGroupoid A) G where
  obj := F.obj
  map := fun x => F.factorHom x
  map_id := by
    intro a
    show F.factorHom (Quot.mk _ (Path.refl a)) = G.id (F.obj a)
    exact F.onRefl a
  map_comp := by
    intro a b c x y
    refine Quot.inductionOn x (fun p => ?_)
    refine Quot.inductionOn y (fun q => ?_)
    show F.onPath (Path.trans p q) = G.comp (F.onPath p) (F.onPath q)
    exact F.onTrans p q

/-- Uniqueness: any lift agreeing on raw paths equals `factorHom`. -/
theorem factorHom_unique (F : StepGraphMorphism A G)
    (φ : {a b : A} → PathRwQuot A a b → G.Hom (F.obj a) (F.obj b))
    (hφ : ∀ {a b : A} (p : Path a b), φ (Quot.mk _ p) = F.onPath p)
    {a b : A} (x : PathRwQuot A a b) :
    φ x = F.factorHom x := by
  refine Quot.inductionOn x (fun p => ?_)
  simp [hφ]

/-- The property of the quotient: an assignment that already respects the groupoid
operations and the rewrite steps factors through `PathQuotientGroupoid A`, by
`factorFunctor` and by no other family of maps.  This is not the universal property of a
free groupoid, for which see `Presented.freeGroupoidFunctorEquiv`. -/
theorem universal_property (F : StepGraphMorphism A G) :
    -- Existence: factorFunctor agrees with F on raw paths
    (∀ {a b : A} (p : Path a b),
      F.factorFunctor.map (ofPath p) = F.onPath p) ∧
    -- Uniqueness: any other lift agreeing on raw paths agrees everywhere
    (∀ (lift : {a b : A} → (PathQuotientGroupoid A).Hom a b → G.Hom (F.obj a) (F.obj b)),
      (∀ {a b : A} (p : Path a b), lift (ofPath p) = F.onPath p) →
      ∀ {a b : A} (x : (PathQuotientGroupoid A).Hom a b), lift x = F.factorFunctor.map x) := by
  constructor
  · intro a b p; rfl
  · intro lift hlift a b x
    refine Quot.inductionOn x (fun p => ?_)
    exact hlift p

end StepGraphMorphism

/-! ## Functoriality -/

/-- A function `f : A → B` induces a groupoid functor `PathQuotientGroupoid A →
PathQuotientGroupoid B` via `Path.congrArg`. -/
noncomputable def PathQuotientGroupoid.map {A B : Type u} (f : A → B) :
    CPFunctor (PathQuotientGroupoid A) (PathQuotientGroupoid B) where
  obj := f
  map := fun {a b} x =>
    Quot.lift
      (fun p => Quot.mk _ (Path.congrArg f p))
      (fun p q h =>
        Quot.sound (rweqProp_of_rweq (rweq_congrArg_of_rweq f (rweq_of_rweqProp h))))
      x
  map_id := by
    intro a
    rfl
  map_comp := by
    intro a b c x y
    refine Quot.inductionOn x (fun p => ?_)
    refine Quot.inductionOn y (fun q => ?_)
    show Quot.mk _ (Path.congrArg f (Path.trans p q)) =
      PathRwQuot.trans (Quot.mk _ (Path.congrArg f p)) (Quot.mk _ (Path.congrArg f q))
    exact Quot.sound (rweqProp_of_rweq (rweq_of_eq (Path.congrArg_trans f p q)))

/-- `PathQuotientGroupoid.map` preserves identity functions. -/
theorem PathQuotientGroupoid.map_id_eq {A : Type u} {a b : A}
    (x : (PathQuotientGroupoid A).Hom a b) :
    (PathQuotientGroupoid.map (id : A → A)).map x = x := by
  refine Quot.inductionOn x (fun p => ?_)
  show Quot.mk _ (Path.congrArg id p) = Quot.mk _ p
  exact Quot.sound (rweqProp_of_rweq (rweq_of_eq (Path.congrArg_id p)))

/-- `PathQuotientGroupoid.map` preserves composition of functions. -/
theorem PathQuotientGroupoid.map_comp_eq {A B C : Type u} (f : A → B) (g : B → C)
    {a b : A} (x : (PathQuotientGroupoid A).Hom a b) :
    (PathQuotientGroupoid.map g).map ((PathQuotientGroupoid.map f).map x) =
      (PathQuotientGroupoid.map (g ∘ f)).map x := by
  refine Quot.inductionOn x (fun p => ?_)
  show Quot.mk _ (Path.congrArg g (Path.congrArg f p)) =
    Quot.mk _ (Path.congrArg (g ∘ f) p)
  exact Quot.sound (rweqProp_of_rweq (rweq_symm (rweq_of_eq (Path.congrArg_comp g f p))))

/-! ## Former names

`FreeGroupoid` and `free_comp_assoc` are cited in the companion book. -/

@[deprecated PathQuotientGroupoid (since := "2026-12-23"), reducible]
alias FreeGroupoid := PathQuotientGroupoid
@[deprecated PathQuotientGroupoid.map (since := "2026-12-23"), reducible]
alias FreeGroupoid.map := PathQuotientGroupoid.map
@[deprecated PathQuotientGroupoid.map_id_eq (since := "2026-12-23")]
alias FreeGroupoid.map_id_eq := PathQuotientGroupoid.map_id_eq
@[deprecated PathQuotientGroupoid.map_comp_eq (since := "2026-12-23")]
alias FreeGroupoid.map_comp_eq := PathQuotientGroupoid.map_comp_eq
@[deprecated pathQuotientGroupoid_hom_eq (since := "2026-12-23")]
alias freeGroupoid_hom_eq := pathQuotientGroupoid_hom_eq
@[deprecated pathQuotientGroupoid_hom_nonempty_iff (since := "2026-12-23")]
alias freeGroupoid_hom_nonempty_iff := pathQuotientGroupoid_hom_nonempty_iff
@[deprecated pathQuotient_id_comp (since := "2026-12-23")]
alias free_id_comp := pathQuotient_id_comp
@[deprecated pathQuotient_comp_id (since := "2026-12-23")]
alias free_comp_id := pathQuotient_comp_id
@[deprecated pathQuotient_comp_assoc (since := "2026-12-23")]
alias free_comp_assoc := pathQuotient_comp_assoc
@[deprecated pathQuotient_inv_comp (since := "2026-12-23")]
alias free_inv_comp := pathQuotient_inv_comp
@[deprecated pathQuotient_comp_inv (since := "2026-12-23")]
alias free_comp_inv := pathQuotient_comp_inv

end

end ComputationalPaths.Path.Algebra
