/-
# Fundamental Groupoid via Computational Paths

Objects are elements of a type, morphisms are computational paths, composition
is `trans`, inverse is `symm`, identity is `refl`.

Morphisms are compared as raw paths, that is with their traces.  With this equality they
form a category with an involution `inv`, not a groupoid: `f` followed by `inv f` keeps
the steps of both.  The inverse laws are proved only for the underlying equalities
(`comp_inv_left_toEq`, `comp_inv_right_toEq`), and `comp_inv_eq_id_iff` says that
`f` followed by `inv f` is the identity only when the trace of `f` is empty.  The inverse
laws hold in the quotient by `RwEq` (`PathRwQuot`).
-/

import ComputationalPaths.Path.Basic

namespace ComputationalPaths
namespace Path
namespace FundGroupoidPaths

universe u v w

variable {A : Type u} {B : Type v} {C : Type w}

/-! ## Morphisms -/

/-- A morphism is a computational path, trace included. -/
structure Mor (A : Type u) (x y : A) where
  path : Path x y

/-- Identity morphism: the reflexive path. -/
@[simp] noncomputable def Mor.id (x : A) : Mor A x x :=
  ⟨Path.refl x⟩

/-- Composition of morphisms: path concatenation. -/
@[simp] noncomputable def Mor.comp {x y z : A} (f : Mor A x y) (g : Mor A y z) : Mor A x z :=
  ⟨Path.trans f.path g.path⟩

/-- Inverse morphism: path symmetry. -/
@[simp] noncomputable def Mor.inv {x y : A} (f : Mor A x y) : Mor A y x :=
  ⟨Path.symm f.path⟩

/-- Morphisms from the same path are equal. -/
theorem Mor.ext {x y : A} (f g : Mor A x y) (h : f.path = g.path) : f = g := by
  cases f; cases g; congr

/-! ## Category laws, and inverse laws for the underlying equality -/

/-- Left identity law -/
theorem comp_id_left {x y : A} (f : Mor A x y) :
    Mor.comp (Mor.id x) f = f := by
  cases f; simp

/-- Right identity law -/
theorem comp_id_right {x y : A} (f : Mor A x y) :
    Mor.comp f (Mor.id y) = f := by
  cases f; simp

/-- Associativity of composition -/
theorem comp_assoc {x y z w : A} (f : Mor A x y) (g : Mor A y z) (h : Mor A z w) :
    Mor.comp (Mor.comp f g) h = Mor.comp f (Mor.comp g h) := by
  cases f; cases g; cases h; simp

/-- Left inverse: (inv f) ∘ f has trivial underlying equality -/
theorem comp_inv_left_toEq {x y : A} (f : Mor A x y) :
    (Mor.comp (Mor.inv f) f).path.toEq = (Path.refl y).toEq := by
  cases f with | mk p => cases p with | mk s h => cases h; simp

/-- Right inverse: f ∘ (inv f) has trivial underlying equality -/
theorem comp_inv_right_toEq {x y : A} (f : Mor A x y) :
    (Mor.comp f (Mor.inv f)).path.toEq = (Path.refl x).toEq := by
  cases f with | mk p => cases p with | mk s h => cases h; simp

/-- As raw paths, `f` followed by `inv f` is the identity exactly when the trace of `f` is
empty. -/
theorem comp_inv_eq_id_iff {x y : A} (f : Mor A x y) :
    Mor.comp f (Mor.inv f) = Mor.id x ↔ f.path.steps = [] := by
  constructor
  · intro h
    have hs := _root_.congrArg (fun m : Mor A x x => m.path.steps) h
    exact (List.append_eq_nil_iff.mp hs).1
  · intro h
    obtain ⟨⟨s, e⟩⟩ := f
    cases e
    cases h
    rfl

/-- Inverting twice gives the morphism back. -/
theorem inv_inv {x y : A} (f : Mor A x y) :
    Mor.inv (Mor.inv f) = f := by
  apply Mor.ext; exact Path.symm_symm f.path

/-- Inverse of composition reverses order -/
theorem inv_comp {x y z : A} (f : Mor A x y) (g : Mor A y z) :
    Mor.inv (Mor.comp f g) = Mor.comp (Mor.inv g) (Mor.inv f) := by
  cases f; cases g; simp

/-- Inverse of identity is identity -/
theorem inv_id (x : A) : Mor.inv (Mor.id x) = Mor.id x := by
  simp

/-! ## Functors between fundamental groupoids -/

/-- A functor induced by a function. -/
noncomputable def mapMor (f : A → B) {x y : A} (m : Mor A x y) : Mor B (f x) (f y) :=
  ⟨Path.congrArg f m.path⟩

/-- Functor preserves identity. -/
@[simp] theorem mapMor_id (f : A → B) (x : A) :
    mapMor f (Mor.id x) = Mor.id (f x) := by
  simp [mapMor]

/-- Functor preserves composition. -/
@[simp] theorem mapMor_comp (f : A → B) {x y z : A}
    (m : Mor A x y) (n : Mor A y z) :
    mapMor f (Mor.comp m n) = Mor.comp (mapMor f m) (mapMor f n) := by
  cases m; cases n; simp [mapMor]

/-- Functor preserves inverse. -/
@[simp] theorem mapMor_inv (f : A → B) {x y : A} (m : Mor A x y) :
    mapMor f (Mor.inv m) = Mor.inv (mapMor f m) := by
  cases m; simp [mapMor]

/-- Composition of functors. -/
theorem mapMor_mapMor (f : A → B) (g : B → C) {x y : A} (m : Mor A x y) :
    mapMor g (mapMor f m) = mapMor (g ∘ f) m := by
  cases m; simp [mapMor]

/-- Identity functor. -/
theorem mapMor_id_fun {x y : A} (m : Mor A x y) :
    mapMor (fun a => a) m = m := by
  cases m; simp [mapMor]

/-! ## Natural transformations as paths -/

/-- A natural transformation between the functors induced by `f, g : A → B`: a family of
    morphisms `f x ⟶ g x` whose naturality squares commute as raw paths. -/
structure NatTransPath (f g : A → B) where
  component : (x : A) → Mor B (f x) (g x)
  naturality : ∀ {x y : A} (m : Mor A x y),
    Mor.comp (mapMor f m) (component y) = Mor.comp (component x) (mapMor g m)

/-- Identity natural transformation. -/
noncomputable def NatTransPath.idNat (f : A → B) : NatTransPath f f where
  component := fun x => Mor.id (f x)
  naturality := fun _m => (comp_id_right _).trans (comp_id_left _).symm

/-- Vertical composition of natural transformations. -/
noncomputable def NatTransPath.vcomp {f g h : A → B}
    (α : NatTransPath f g) (β : NatTransPath g h) : NatTransPath f h where
  component := fun x => Mor.comp (α.component x) (β.component x)
  naturality := fun m => by
    rw [← comp_assoc, α.naturality m, comp_assoc, β.naturality m, comp_assoc]

/-- Componentwise reversal of a natural transformation.  Its squares are the reversed squares
    of `α` at reversed morphisms.  It is not an inverse for `vcomp`: composing `α` with its
    reversal keeps both traces, and gives the identity only if all components of `α` have
    empty traces (`NatTransPath.vcomp_inv_eq_id_iff`). -/
noncomputable def NatTransPath.inv {f g : A → B} (α : NatTransPath f g) : NatTransPath g f where
  component := fun x => Mor.inv (α.component x)
  naturality := fun m => by
    have h := _root_.congrArg Mor.inv (α.naturality (Mor.inv m))
    rw [inv_comp, inv_comp, mapMor_inv, mapMor_inv, inv_inv, inv_inv] at h
    exact h.symm

/-- `α` followed by its componentwise reversal is the identity transformation exactly when
    every component of `α` has an empty trace. -/
theorem NatTransPath.vcomp_inv_eq_id_iff {f g : A → B} (α : NatTransPath f g) :
    (NatTransPath.vcomp α (NatTransPath.inv α)).component = (NatTransPath.idNat f).component ↔
      ∀ x, (α.component x).path.steps = [] :=
  ⟨fun h x => (comp_inv_eq_id_iff _).mp (congrFun h x),
    fun h => funext fun x => (comp_inv_eq_id_iff _).mpr (h x)⟩

/-- Naturality is a condition: the one-step loops at the points of `Bool` are not the
    components of a natural transformation from the identity to itself. -/
theorem NatTransPath.not_natural_bool (α : NatTransPath (fun b : Bool => b) (fun b => b)) :
    α.component true ≠ ⟨Path.mk [Step.mk true true rfl] rfl⟩ := by
  intro h
  have hn := α.naturality (x := true) (y := true) ⟨Path.mk [Step.mk false false rfl] rfl⟩
  rw [h] at hn
  have hs := _root_.congrArg (fun m : Mor Bool true true => (m.path.steps.map Step.src)) hn
  simp [mapMor] at hs

/-- Left identity for vertical composition -/
theorem NatTransPath.vcomp_id_left {f g : A → B} (α : NatTransPath f g) :
    (NatTransPath.vcomp (NatTransPath.idNat f) α).component =
      α.component := by
  funext x; exact comp_id_left _

/-- Right identity for vertical composition -/
theorem NatTransPath.vcomp_id_right {f g : A → B} (α : NatTransPath f g) :
    (NatTransPath.vcomp α (NatTransPath.idNat g)).component =
      α.component := by
  funext x; exact comp_id_right _

/-- Associativity of vertical composition -/
theorem NatTransPath.vcomp_assoc {f g h k : A → B}
    (α : NatTransPath f g) (β : NatTransPath g h) (γ : NatTransPath h k) :
    (NatTransPath.vcomp (NatTransPath.vcomp α β) γ).component =
      (NatTransPath.vcomp α (NatTransPath.vcomp β γ)).component := by
  funext x; exact comp_assoc _ _ _

/-! ## Loop space -/

/-- The raw loops at a point, with their traces. -/
noncomputable def LoopSpace (A : Type u) (x : A) := Mor A x x

/-- Loop composition. -/
noncomputable def LoopSpace.mul {x : A} (l₁ l₂ : LoopSpace A x) : LoopSpace A x :=
  Mor.comp l₁ l₂

/-- Loop identity. -/
noncomputable def LoopSpace.one (x : A) : LoopSpace A x :=
  Mor.id x

/-- Loop inverse. -/
noncomputable def LoopSpace.inv' {x : A} (l : LoopSpace A x) : LoopSpace A x :=
  Mor.inv l

/-- Loop multiplication is associative. -/
theorem LoopSpace.mul_assoc {x : A} (l₁ l₂ l₃ : LoopSpace A x) :
    LoopSpace.mul (LoopSpace.mul l₁ l₂) l₃ = LoopSpace.mul l₁ (LoopSpace.mul l₂ l₃) :=
  comp_assoc l₁ l₂ l₃

/-- Left unit for loop multiplication. -/
theorem LoopSpace.one_mul {x : A} (l : LoopSpace A x) :
    LoopSpace.mul (LoopSpace.one x) l = l :=
  comp_id_left l

/-- Right unit for loop multiplication. -/
theorem LoopSpace.mul_one {x : A} (l : LoopSpace A x) :
    LoopSpace.mul l (LoopSpace.one x) = l :=
  comp_id_right l

/-! ## Conjugation and transport -/

/-- Conjugation of a loop by a morphism. -/
noncomputable def conjugate {x y : A} (f : Mor A x y) (l : LoopSpace A x) : LoopSpace A y :=
  Mor.comp (Mor.inv f) (Mor.comp l f)

/-- Transport of morphisms along paths in the base. -/
noncomputable def transportMor {x y x' y' : A}
    (p : Path x x') (q : Path y y') (f : Mor A x y) : Mor A x' y' :=
  Mor.comp (⟨Path.symm p⟩) (Mor.comp f ⟨q⟩)

/-- Transport by reflexive paths is the identity. -/
theorem transportMor_refl {x y : A} (f : Mor A x y) :
    transportMor (Path.refl x) (Path.refl y) f = f := by
  cases f with | mk p => cases p with | mk s h => cases h; simp [transportMor]

/-! ## Discrete groupoid -/

/-- Any two raw paths with the same end points are equal, traces included.  A point has
loops with an empty and with a one-step trace, so this holds only for types without
elements (`isPathDiscrete_iff`); it isn't the usual notion of a discrete type.  Up to
`RwEq` any two parallel paths agree, in every type. -/
noncomputable def IsPathDiscrete (A : Type u) : Prop :=
  ∀ (x y : A) (p q : Path x y), p = q

/-- A type is path-discrete exactly when it has no elements. -/
theorem isPathDiscrete_iff : IsPathDiscrete A ↔ (A → False) := by
  constructor
  · intro h a
    have hs := _root_.congrArg Path.steps (h a a (Path.refl a) (Path.ofEq rfl))
    simp at hs
  · intro h x
    exact (h x).elim

/-- In a path-discrete type, all morphisms agree. -/
theorem discrete_mor_unique (h : IsPathDiscrete A) {x y : A}
    (f g : Mor A x y) : f = g :=
  Mor.ext f g (h _ _ _ _)

/-- Constant map sends all morphisms to the identity (at the proof level). -/
theorem mapMor_const_toEq {x y : A} (b : B) (m : Mor A x y) :
    (mapMor (fun _ => b) m).path.toEq = (Mor.id b).path.toEq := by
  cases m with | mk p => cases p with | mk s h => cases h; simp

/-! ## Whiskering in the fundamental groupoid -/

/-- Left whiskering: precompose with a fixed morphism. -/
noncomputable def whiskerLeft' {x y z : A} (f : Mor A x y) {g h : Mor A y z}
    (e : g = h) : Mor.comp f g = Mor.comp f h :=
  _root_.congrArg (Mor.comp f) e

/-- Right whiskering: postcompose with a fixed morphism. -/
noncomputable def whiskerRight' {x y z : A} {f g : Mor A x y} (e : f = g)
    (h : Mor A y z) : Mor.comp f h = Mor.comp g h :=
  _root_.congrArg (fun t => Mor.comp t h) e

/-- Whiskering by refl is refl. -/
theorem whiskerLeft'_rfl {x y z : A} (f : Mor A x y) (g : Mor A y z) :
    whiskerLeft' f (rfl : g = g) = rfl := rfl

/-- Whiskering by refl is refl. -/
theorem whiskerRight'_rfl {x y z : A} (f : Mor A x y) (h : Mor A y z) :
    whiskerRight' (rfl : f = f) h = rfl := rfl

end FundGroupoidPaths
end Path
end ComputationalPaths
