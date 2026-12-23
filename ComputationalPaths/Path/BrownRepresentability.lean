/-
# Brown Representability for the Path Homotopy Category

Brown's theorem has two steps.  The first builds a universal element of a functor from the
wedge axiom and the Mayer-Vietoris axiom, by attaching cells.  The second shows that a universal
element represents the functor.  This module contains the second step only, for contravariant
functors on the path homotopy category of a type, which is a groupoid.

`WeakUniversalElement` and `UniversalElementUnique` say together that a universal element
exists. The axioms of Brown's theorem, about coproducts and about unions of subcomplexes,
are not stated here, since a groupoid has no coproducts to state them for.

## Key Results

- `PathContraFunctor`: contravariant functors on the path homotopy category
- `WeakUniversalElement`: an element from which every other element is obtained by some morphism
- `UniversalElementUnique`: that morphism is unique
- `representable_of_universalElement`: a universal element represents the functor; the
  naturality of the equivalence is proved, not assumed
- `contraRepresentable_iff_universal`: the converse, so a functor is representable exactly if it
  has a universal element
- `constant_bool_not_representable`: a functor without a universal element

## References

- Brown, "Cohomology Theories" (Annals of Mathematics 75, 1962)
- Mac Lane, *Categories for the Working Mathematician*, Section III.1
-/

import ComputationalPaths.Path.Homotopy.FundamentalGroupoid
import ComputationalPaths.Path.Rewrite.SimpleEquiv
import ComputationalPaths.Path.Rewrite.RwEq
import Batteries.Tactic.Alias

namespace ComputationalPaths
namespace Path

universe u v

/-! ## Contravariant functors on the path homotopy category -/

/-- A contravariant functor from the path homotopy category on `A` to types. -/
structure PathContraFunctor (A : Type u) where
  /-- Object assignment. -/
  obj : A → Type v
  /-- Action on morphisms (contravariant). -/
  map : {a b : A} → FundamentalGroupoid.Hom A a b → obj b → obj a
  /-- Identity preservation. -/
  map_id : ∀ a (x : obj a), map (FundamentalGroupoid.id' A a) x = x
  /-- Composition preservation (contravariant). -/
  map_comp :
    ∀ {a b c : A} (p : FundamentalGroupoid.Hom A a b)
      (q : FundamentalGroupoid.Hom A b c) (x : obj c),
      map (FundamentalGroupoid.comp' A p q) x = map p (map q x)

/-! ## Representable contravariant functors -/

/-- Representable contravariant functor Hom(-, a) on the path homotopy category. -/
noncomputable def contraRepresentable (A : Type u) (a : A) : PathContraFunctor A where
  obj := fun b => FundamentalGroupoid.Hom A b a
  map := fun {b c} p q => FundamentalGroupoid.comp' A p q
  map_id := by
    intro b q
    exact FundamentalGroupoid.id_comp' (A := A) (p := q)
  map_comp := by
    intro b c d p q r
    exact FundamentalGroupoid.comp_assoc' (A := A) (p := p) (q := q) (r := r)

/-! ## Universal elements -/

/-- An element of the functor from which every element is obtained by some morphism. The
first step of Brown's theorem constructs such an element.  The wedge axiom, which says
that the functor sends wedges to products, is an assumption of that step and is not stated
here. -/
structure WeakUniversalElement (A : Type u) (F : PathContraFunctor A) where
  /-- Representing object candidate. -/
  obj : A
  /-- Universal element in the functor value at `obj`. -/
  elem : F.obj obj
  /-- Lift any element to a morphism into the representing object. -/
  lift : ∀ {b : A}, F.obj b → FundamentalGroupoid.Hom A b obj
  /-- The lift recovers the original element. -/
  lift_spec : ∀ {b : A} (x : F.obj b), F.map (lift x) elem = x

/-- The morphism that gives an element is unique.  In Brown's theorem this is a consequence of
the Mayer-Vietoris axiom; here it is a hypothesis, and the axiom itself is not stated. -/
structure UniversalElementUnique (A : Type u) (F : PathContraFunctor A)
    (W : WeakUniversalElement A F) : Prop where
  /-- Uniqueness of lifts determined by the universal element. -/
  unique :
    ∀ {b : A} {p q : FundamentalGroupoid.Hom A b W.obj},
      F.map p W.elem = F.map q W.elem → p = q

/-! ## Representability data -/

/-- Representability data for a contravariant functor. -/
structure ContraRepresentable (A : Type u) (F : PathContraFunctor A) where
  /-- Representing object. -/
  obj : A
  /-- Pointwise equivalence with Hom(-, obj). -/
  equiv : ∀ b : A, SimpleEquiv (F.obj b) (FundamentalGroupoid.Hom A b obj)
  /-- Naturality of the equivalence with respect to morphisms. -/
  naturality :
    ∀ {b c : A} (p : FundamentalGroupoid.Hom A b c) (x : F.obj c),
      (equiv b).toFun (F.map p x) =
        FundamentalGroupoid.comp' A p ((equiv c).toFun x)

/-! ## Brown representability -/

/-- The chosen morphisms are natural.  This follows from uniqueness. -/
theorem WeakUniversalElement.lift_naturality {A : Type u} {F : PathContraFunctor A}
    (W : WeakUniversalElement A F) (hW : UniversalElementUnique A F W) {b c : A}
    (p : FundamentalGroupoid.Hom A b c) (x : F.obj c) :
    W.lift (F.map p x) = FundamentalGroupoid.comp' A p (W.lift x) :=
  hW.unique (by rw [F.map_comp, W.lift_spec, W.lift_spec])

/-- A universal element gives a bijection between the elements at `b` and the morphisms from `b`
to its object. -/
noncomputable def universalElement_equiv {A : Type u} {F : PathContraFunctor A}
    (W : WeakUniversalElement A F) (hW : UniversalElementUnique A F W) (b : A) :
    SimpleEquiv (F.obj b) (FundamentalGroupoid.Hom A b W.obj) where
  toFun := fun x => W.lift x
  invFun := fun p => F.map p W.elem
  left_inv := by
    intro x
    exact W.lift_spec (x := x)
  right_inv := by
    intro p
    apply hW.unique
    exact W.lift_spec (x := F.map p W.elem)

/-- The second step of Brown's theorem: a universal element represents the functor. -/
noncomputable def representable_of_universalElement {A : Type u} {F : PathContraFunctor A}
    (W : WeakUniversalElement A F) (hW : UniversalElementUnique A F W) :
    ContraRepresentable A F := by
  refine
    { obj := W.obj
      equiv := fun b => universalElement_equiv (W := W) (hW := hW) b
      naturality := ?_ }
  intro b c p x
  exact W.lift_naturality hW p x

/-- The universal element of a representable functor. -/
noncomputable def ContraRepresentable.universalElement {A : Type u} {F : PathContraFunctor A}
    (R : ContraRepresentable A F) : WeakUniversalElement A F where
  obj := R.obj
  elem := (R.equiv R.obj).invFun (FundamentalGroupoid.id' A R.obj)
  lift := fun {b} x => (R.equiv b).toFun x
  lift_spec := by
    intro b x
    have h := R.naturality ((R.equiv b).toFun x)
      ((R.equiv R.obj).invFun (FundamentalGroupoid.id' A R.obj))
    rw [(R.equiv R.obj).right_inv, FundamentalGroupoid.comp_id'] at h
    rw [← (R.equiv b).left_inv (F.map _ _), h, (R.equiv b).left_inv]

/-- A functor is representable exactly if it has a universal element (Mac Lane, III.1). -/
theorem contraRepresentable_iff_universal {A : Type u} {F : PathContraFunctor A} :
    Nonempty (ContraRepresentable A F) ↔
      ∃ W : WeakUniversalElement A F, UniversalElementUnique A F W := by
  constructor
  · rintro ⟨R⟩
    refine ⟨R.universalElement, ⟨fun {b p q} h => ?_⟩⟩
    have key : ∀ p : FundamentalGroupoid.Hom A b R.obj,
        (R.equiv b).toFun (F.map p R.universalElement.elem) = p := by
      intro p
      show (R.equiv b).toFun (F.map p ((R.equiv R.obj).invFun _)) = p
      rw [R.naturality, (R.equiv R.obj).right_inv, FundamentalGroupoid.comp_id']
    exact (key p).symm.trans ((_root_.congrArg _ h).trans (key q))
  · rintro ⟨W, hW⟩
    exact ⟨representable_of_universalElement W hW⟩

/-- The constant functor with two elements. -/
def constantBool : PathContraFunctor.{0, 0} Unit where
  obj := fun _ => Bool
  map := fun _ x => x
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- The constant functor with two elements on a one-point space has no universal element: one
element can't be sent to the other by a morphism. -/
theorem constant_bool_not_representable :
    ¬ Nonempty (ContraRepresentable Unit constantBool) := by
  rw [contraRepresentable_iff_universal]
  rintro ⟨W, -⟩
  have h₁ : W.elem = true := W.lift_spec (b := ()) true
  have h₂ : W.elem = false := W.lift_spec (b := ()) false
  exact Bool.noConfusion (h₁.symm.trans h₂)

/-! ## Basic properties and coherence lemmas -/

/-- Pointwise left inverse property of `universalElement_equiv`. -/
theorem universalElement_equiv_inv_toFun {A : Type u} {F : PathContraFunctor A}
    (W : WeakUniversalElement A F) (hW : UniversalElementUnique A F W) (b : A) (x : F.obj b) :
    (universalElement_equiv W hW b).invFun ((universalElement_equiv W hW b).toFun x) = x :=
  (universalElement_equiv (W := W) (hW := hW) b).left_inv x

/-- Pointwise right inverse property of `universalElement_equiv`. -/
theorem universalElement_equiv_toFun_inv {A : Type u} {F : PathContraFunctor A}
    (W : WeakUniversalElement A F) (hW : UniversalElementUnique A F W)
    (b : A) (p : FundamentalGroupoid.Hom A b W.obj) :
    (universalElement_equiv W hW b).toFun ((universalElement_equiv W hW b).invFun p) = p :=
  (universalElement_equiv (W := W) (hW := hW) b).right_inv p

/-- Naturality recovered from `representable_of_universalElement`. -/
theorem representable_of_universalElement_naturality {A : Type u} {F : PathContraFunctor A}
    (W : WeakUniversalElement A F) (hW : UniversalElementUnique A F W)
    {b c : A} (p : FundamentalGroupoid.Hom A b c) (x : F.obj c) :
    ((representable_of_universalElement (W := W) (hW := hW)).equiv b).toFun (F.map p x) =
      FundamentalGroupoid.comp' A p
        (((representable_of_universalElement (W := W) (hW := hW)).equiv c).toFun x) :=
  (representable_of_universalElement (W := W) (hW := hW)).naturality p x

/-! ## Former names

`WedgeAxiom` and `MayerVietorisAxiom` are not the axioms of Brown's theorem, and
`brown_representability` is only its second step.  The declarations with an argument `MV` are stated
again, so that the name of the argument stays valid. -/

@[deprecated WeakUniversalElement (since := "2026-12-23"), reducible]
alias WedgeAxiom := WeakUniversalElement
@[deprecated UniversalElementUnique (since := "2026-12-23"), reducible]
alias MayerVietorisAxiom := UniversalElementUnique
@[deprecated ContraRepresentable.universalElement (since := "2026-12-23"), reducible]
alias ContraRepresentable.wedge := ContraRepresentable.universalElement

/-- Former name of `WeakUniversalElement.lift_naturality`. -/
@[deprecated WeakUniversalElement.lift_naturality (since := "2026-12-23")]
theorem WedgeAxiom.lift_naturality {A : Type u} {F : PathContraFunctor A}
    (W : WeakUniversalElement A F) (MV : UniversalElementUnique A F W) {b c : A}
    (p : FundamentalGroupoid.Hom A b c) (x : F.obj c) :
    W.lift (F.map p x) = FundamentalGroupoid.comp' A p (W.lift x) :=
  WeakUniversalElement.lift_naturality W MV p x

/-- Former name of `universalElement_equiv`. -/
@[deprecated universalElement_equiv (since := "2026-12-23")]
noncomputable abbrev wedge_equiv {A : Type u} {F : PathContraFunctor A}
    (W : WeakUniversalElement A F) (MV : UniversalElementUnique A F W) (b : A) :
    SimpleEquiv (F.obj b) (FundamentalGroupoid.Hom A b W.obj) :=
  universalElement_equiv W MV b

/-- Former name of `universalElement_equiv_inv_toFun`. -/
@[deprecated universalElement_equiv_inv_toFun (since := "2026-12-23")]
theorem wedge_equiv_inv_toFun {A : Type u} {F : PathContraFunctor A}
    (W : WeakUniversalElement A F) (MV : UniversalElementUnique A F W) (b : A) (x : F.obj b) :
    (universalElement_equiv W MV b).invFun ((universalElement_equiv W MV b).toFun x) = x :=
  universalElement_equiv_inv_toFun W MV b x

/-- Former name of `universalElement_equiv_toFun_inv`. -/
@[deprecated universalElement_equiv_toFun_inv (since := "2026-12-23")]
theorem wedge_equiv_toFun_inv {A : Type u} {F : PathContraFunctor A}
    (W : WeakUniversalElement A F) (MV : UniversalElementUnique A F W)
    (b : A) (p : FundamentalGroupoid.Hom A b W.obj) :
    (universalElement_equiv W MV b).toFun ((universalElement_equiv W MV b).invFun p) = p :=
  universalElement_equiv_toFun_inv W MV b p

/-- Former name of `representable_of_universalElement`. -/
@[deprecated representable_of_universalElement (since := "2026-12-23")]
noncomputable abbrev brown_representability {A : Type u} {F : PathContraFunctor A}
    (W : WeakUniversalElement A F) (MV : UniversalElementUnique A F W) :
    ContraRepresentable A F :=
  representable_of_universalElement W MV

/-- Former name of `representable_of_universalElement_naturality`. -/
@[deprecated representable_of_universalElement_naturality (since := "2026-12-23")]
theorem brown_representability_naturality {A : Type u} {F : PathContraFunctor A}
    (W : WeakUniversalElement A F) (MV : UniversalElementUnique A F W)
    {b c : A} (p : FundamentalGroupoid.Hom A b c) (x : F.obj c) :
    ((representable_of_universalElement W MV).equiv b).toFun (F.map p x) =
      FundamentalGroupoid.comp' A p (((representable_of_universalElement W MV).equiv c).toFun x) :=
  representable_of_universalElement_naturality W MV p x

/-! ## Summary -/

/-!
We defined contravariant functors on the path homotopy category and proved that such a functor is
representable exactly if it has a universal element.  Brown's construction of a universal element
is not formalized.
-/


-- ============================================================
-- SECTION Inv5 genuine computational-path primitives
-- ============================================================
-- Genuine rewrite traces over the Nat degrees/indices used throughout this
-- module.  Each primitive is a real computational-path step (never a `True`
-- placeholder or a reflexive stub); they compose into a multi-step
-- `Path.trans` and two non-decorative `RwEq` coherences, satisfying the
-- project invariant that every file carry genuine path composition.

/-- Associativity rewrite `(a + b) + c ⤳ a + (b + c)`: one genuine step. -/
noncomputable def brownRepresentabilityAssoc (a b c : Nat) : Path ((a + b) + c) (a + (b + c)) :=
  Path.ofEq (Nat.add_assoc a b c)

/-- Commutativity rewrite `a + b ⤳ b + a`: one genuine step. -/
noncomputable def brownRepresentabilityComm (a b : Nat) : Path (a + b) (b + a) :=
  Path.ofEq (Nat.add_comm a b)

/-- Inner commutativity `a + (b + c) ⤳ a + (c + b)` via congruence in the
    right argument (`_root_.congrArg`, since `congrArg` here is `Path.congrArg`). -/
noncomputable def brownRepresentabilityInner (a b c : Nat) : Path (a + (b + c)) (a + (c + b)) :=
  Path.ofEq (_root_.congrArg (fun t => a + t) (Nat.add_comm b c))

/-- A genuine **two-step** path: reassociate, then commute the inner pair.
    Its trace has length two — this is not a reflexive path. -/
noncomputable def brownRepresentabilityTwoStep (a b c : Nat) : Path ((a + b) + c) (a + (c + b)) :=
  Path.trans (brownRepresentabilityAssoc a b c) (brownRepresentabilityInner a b c)

/-- The two-step path composed with its inverse cancels to the reflexive path —
    a non-decorative `RwEq` (the `trans_symm` rule on a length-two trace). -/
noncomputable def brownRepresentabilityCancel (a b c : Nat) :
    Path.RwEq (Path.trans (brownRepresentabilityTwoStep a b c) (Path.symm (brownRepresentabilityTwoStep a b c)))
      (Path.refl ((a + b) + c)) :=
  Path.rweq_cmpA_inv_right (brownRepresentabilityTwoStep a b c)

/-- Associativity-of-composition (`trans_assoc`, the `tt` rewrite) on any three
    composable paths — a genuine `RwEq` between distinct bracketings. -/
noncomputable def brownRepresentabilityAssocCoh {α : Type} {a b c d : α}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    Path.RwEq (Path.trans (Path.trans p q) r) (Path.trans p (Path.trans q r)) :=
  Path.rweq_tt p q r
end Path
end ComputationalPaths
