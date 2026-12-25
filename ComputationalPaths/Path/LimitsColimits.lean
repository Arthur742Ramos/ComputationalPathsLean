/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.PathAlgebraHomomorphism
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.IsEmpty.Basic

/-!
# Limits and Colimits of Types

This module treats the category of types and functions, with functions wrapped as
path algebra homomorphisms so that they act on computational paths.  Binary
products and equalizers are the limits defined here, binary coproducts and
coequalizers the colimits; general limits and colimits are not treated.

## Key Results
- `productConeEquiv`, `equalizerForkEquiv`: universal properties of products and
  equalizers.
- `coproductCoconeEquiv`, `coequalizerCoconeEquiv`: universal properties of
  coproducts and coequalizers.
- `PathAdjunction.preservesProducts`: a right adjoint preserves binary products.
- `PathAdjunction.preservesCoproducts`: a left adjoint preserves binary coproducts.
- `readerAdjunction`: `X ↦ X × S` is left adjoint to `X ↦ (S → X)`.
- `not_preservesProducts_constBool`: the constant functor at `Bool` preserves no
  products, so it is not a right adjoint.

## References
- Mac Lane, "Categories for the Working Mathematician"
-/

namespace ComputationalPaths
namespace Path
namespace LimitsColimits

universe u v w

/-! ## Morphisms -/

/-- Morphisms: functions, as path algebra homomorphisms. -/
abbrev Hom (A : Type u) (B : Type v) : Type (max u v) :=
  PathAlgebraHom A B

namespace PathAlgebraHom

/-- Extensionality for path algebra homomorphisms. -/
@[ext] theorem ext {A : Type u} {B : Type v} {f g : PathAlgebraHom A B}
    (h : forall x, f x = g x) : f = g := by
  cases f with
  | mk ffun =>
      cases g with
      | mk gfun =>
          have hfun : ffun = gfun := funext h
          cases hfun
          rfl

end PathAlgebraHom

/-! ## Products (limits) -/

section Products

variable {A : Type u} {B : Type v}

/-- Binary product object of types. -/
noncomputable def Product (A : Type u) (B : Type v) : Type (max u v) :=
  A × B

/-- First projection from the product. -/
noncomputable def productFst (A : Type u) (B : Type v) : Hom (Product A B) A where
  toFun := Prod.fst

/-- Second projection from the product. -/
noncomputable def productSnd (A : Type u) (B : Type v) : Hom (Product A B) B where
  toFun := Prod.snd

/-- Pairing map into the product. -/
noncomputable def productPair {X : Type w} (f : Hom X A) (g : Hom X B) : Hom X (Product A B) where
  toFun := fun x => (f x, g x)

/-- A cone over the product diagram with vertex `X`. -/
abbrev ProductCone (X : Type w) (A : Type u) (B : Type v) : Type (max u v w) :=
  Hom X A × Hom X B

/-- Extract the product cone from a map into the product. -/
noncomputable def productConeMap {X : Type w} (h : Hom X (Product A B)) : ProductCone X A B :=
  (⟨fun x => (h x).1⟩, ⟨fun x => (h x).2⟩)

/-- Build the product map from a product cone. -/
noncomputable def productConeInv {X : Type w} (c : ProductCone X A B) : Hom X (Product A B) :=
  productPair c.1 c.2

/-- Universal property: maps into the product are equivalent to product cones. -/
noncomputable def productConeEquiv {X : Type w} :
    SimpleEquiv (Hom X (Product A B)) (ProductCone X A B) where
  toFun := productConeMap (A := A) (B := B)
  invFun := productConeInv (A := A) (B := B)
  left_inv := by
    intro h
    cases h with
    | mk hfun =>
      apply PathAlgebraHom.ext
      intro x
      cases hfun x with
      | mk a b => rfl
  right_inv := by
    intro c
    cases c with
    | mk f g =>
        cases f
        cases g
        rfl

/-- Path witness for the product η-law from the universal property. -/
noncomputable def productCone_eta_path {X : Type w} (h : Hom X (Product A B)) :
    Path (productConeInv (A := A) (B := B) (X := X)
        (productConeMap (A := A) (B := B) h)) h :=
  Path.stepChain ((productConeEquiv (A := A) (B := B) (X := X)).left_inv h)

/-- Uniqueness of product mediating maps as a computational path. -/
noncomputable def productCone_unique_path {X : Type w} {h₁ h₂ : Hom X (Product A B)}
    (hc : productConeMap (A := A) (B := B) h₁ =
        productConeMap (A := A) (B := B) h₂) :
    Path h₁ h₂ := by
  have η₁ := productCone_eta_path (A := A) (B := B) (X := X) h₁
  have η₂ := productCone_eta_path (A := A) (B := B) (X := X) h₂
  have middle :
      Path
        (productConeInv (A := A) (B := B) (X := X)
          (productConeMap (A := A) (B := B) h₁))
        (productConeInv (A := A) (B := B) (X := X)
          (productConeMap (A := A) (B := B) h₂)) :=
    Path.congrArg (productConeInv (A := A) (B := B) (X := X)) (Path.stepChain hc)
  exact Path.trans (Path.symm η₁) (Path.trans middle η₂)

/-- Equality-form uniqueness of product mediating maps. -/
theorem productCone_unique {X : Type w} {h₁ h₂ : Hom X (Product A B)}
    (hc : productConeMap (A := A) (B := B) h₁ =
        productConeMap (A := A) (B := B) h₂) :
    h₁ = h₂ :=
  (productCone_unique_path (A := A) (B := B) (X := X) hc).toEq

end Products

/-! ## Equalizers (limits) -/

section Equalizers

variable {A : Type u} {B : Type v}

/-- Equalizer of two morphisms of types. -/
def Equalizer (f g : Hom A B) : Type u :=
  { a : A // f a = g a }

/-- The canonical inclusion into the equalizer. -/
noncomputable def equalizerInclusion (f g : Hom A B) : Hom (Equalizer f g) A where
  toFun := fun x => x.1

/-- The equalizer inclusion satisfies the equalizing path. -/
noncomputable def equalizerInclusion_path {f g : Hom A B} (x : Equalizer f g) :
    Path (f (equalizerInclusion f g x)) (g (equalizerInclusion f g x)) :=
  Path.stepChain x.2

/-- An equalizer fork with vertex `X`. -/
abbrev EqualizerFork (X : Type w) (f g : Hom A B) : Type (max u w) :=
  { h : Hom X A // forall x : X, f (h x) = g (h x) }

/-- Lift a fork into the equalizer. -/
noncomputable def equalizerLift {X : Type w} {f g : Hom A B}
    (h : Hom X A) (p : forall x : X, f (h x) = g (h x)) :
    Hom X (Equalizer f g) where
  toFun := fun x => (⟨h x, p x⟩ : { a : A // f a = g a })

/-- Extract the equalizer fork from a map into the equalizer. -/
noncomputable def equalizerForkMap {X : Type w} {f g : Hom A B} (k : Hom X (Equalizer f g)) :
    EqualizerFork X f g :=
  ⟨⟨fun x => (k x).val⟩, fun x => (k x).property⟩

/-- Build the equalizer map from a fork. -/
noncomputable def equalizerForkInv {X : Type w} {f g : Hom A B} :
    EqualizerFork X f g -> Hom X (Equalizer f g)
  | ⟨h, p⟩ => equalizerLift h p

/-- Universal property: maps into the equalizer are equivalent to equalizer forks. -/
noncomputable def equalizerForkEquiv {X : Type w} {f g : Hom A B} :
    SimpleEquiv (Hom X (Equalizer f g)) (EqualizerFork X f g) where
  toFun := equalizerForkMap (f := f) (g := g)
  invFun := equalizerForkInv (f := f) (g := g)
  left_inv := by
    intro k
    cases k with
    | mk kfun =>
      apply PathAlgebraHom.ext
      intro x
      rfl
  right_inv := by
    intro c
    cases c with
    | mk h p =>
        cases h
        rfl

/-- Path witness for the equalizer η-law from the universal property. -/
noncomputable def equalizerFork_eta_path {X : Type w} {f g : Hom A B}
    (k : Hom X (Equalizer f g)) :
    Path (equalizerForkInv (f := f) (g := g) (X := X)
        (equalizerForkMap (f := f) (g := g) k)) k :=
  Path.stepChain ((equalizerForkEquiv (f := f) (g := g) (X := X)).left_inv k)

/-- Uniqueness of equalizer mediating maps as a computational path. -/
noncomputable def equalizerFork_unique_path {X : Type w} {f g : Hom A B}
    {k₁ k₂ : Hom X (Equalizer f g)}
    (hc : equalizerForkMap (f := f) (g := g) k₁ =
        equalizerForkMap (f := f) (g := g) k₂) :
    Path k₁ k₂ := by
  have η₁ := equalizerFork_eta_path (f := f) (g := g) (X := X) k₁
  have η₂ := equalizerFork_eta_path (f := f) (g := g) (X := X) k₂
  have middle :
      Path
        (equalizerForkInv (f := f) (g := g) (X := X)
          (equalizerForkMap (f := f) (g := g) k₁))
        (equalizerForkInv (f := f) (g := g) (X := X)
          (equalizerForkMap (f := f) (g := g) k₂)) :=
    Path.congrArg (equalizerForkInv (f := f) (g := g) (X := X)) (Path.stepChain hc)
  exact Path.trans (Path.symm η₁) (Path.trans middle η₂)

/-- Equality-form uniqueness of equalizer mediating maps. -/
theorem equalizerFork_unique {X : Type w} {f g : Hom A B}
    {k₁ k₂ : Hom X (Equalizer f g)}
    (hc : equalizerForkMap (f := f) (g := g) k₁ =
        equalizerForkMap (f := f) (g := g) k₂) :
    k₁ = k₂ :=
  (equalizerFork_unique_path (f := f) (g := g) (X := X) hc).toEq

end Equalizers

/-! ## Coproducts (colimits) -/

section Coproducts

variable {A : Type u} {B : Type v}

/-- Binary coproduct object of types. -/
noncomputable def Coproduct (A : Type u) (B : Type v) : Type (max u v) :=
  Sum A B

/-- Left injection into the coproduct. -/
noncomputable def coproductInl (A : Type u) (B : Type v) : Hom A (Coproduct A B) where
  toFun := Sum.inl

/-- Right injection into the coproduct. -/
noncomputable def coproductInr (A : Type u) (B : Type v) : Hom B (Coproduct A B) where
  toFun := Sum.inr

/-- Recursor out of the coproduct. -/
noncomputable def coproductRec {X : Type w} (f : Hom A X) (g : Hom B X) :
    Hom (Coproduct A B) X where
  toFun := fun
    | Sum.inl a => f a
    | Sum.inr b => g b

/-- A cocone over the coproduct diagram with vertex `X`. -/
abbrev CoproductCocone (X : Type w) (A : Type u) (B : Type v) : Type (max u v w) :=
  Hom A X × Hom B X

/-- Extract the coproduct cocone from a map out of the coproduct. -/
noncomputable def coproductCoconeMap {X : Type w} (h : Hom (Coproduct A B) X) :
    CoproductCocone X A B :=
  (⟨fun a => h (Sum.inl a)⟩, ⟨fun b => h (Sum.inr b)⟩)

/-- Build the coproduct map from a cocone. -/
noncomputable def coproductCoconeInv {X : Type w} (c : CoproductCocone X A B) :
    Hom (Coproduct A B) X :=
  coproductRec c.1 c.2

/-- Universal property: maps out of the coproduct are equivalent to cocones. -/
noncomputable def coproductCoconeEquiv {X : Type w} :
    SimpleEquiv (Hom (Coproduct A B) X) (CoproductCocone X A B) where
  toFun := coproductCoconeMap (A := A) (B := B)
  invFun := coproductCoconeInv (A := A) (B := B)
  left_inv := by
    intro h
    apply PathAlgebraHom.ext
    intro x
    cases x with
    | inl a => rfl
    | inr b => rfl
  right_inv := by
    intro c
    cases c with
    | mk f g =>
        cases f
        cases g
        rfl

/-- Path witness for the coproduct η-law from the universal property. -/
noncomputable def coproductCocone_eta_path {X : Type w} (h : Hom (Coproduct A B) X) :
    Path (coproductCoconeInv (A := A) (B := B) (X := X)
        (coproductCoconeMap (A := A) (B := B) h)) h :=
  Path.stepChain ((coproductCoconeEquiv (A := A) (B := B) (X := X)).left_inv h)

/-- Uniqueness of coproduct mediating maps as a computational path. -/
noncomputable def coproductCocone_unique_path {X : Type w}
    {h₁ h₂ : Hom (Coproduct A B) X}
    (hc : coproductCoconeMap (A := A) (B := B) h₁ =
        coproductCoconeMap (A := A) (B := B) h₂) :
    Path h₁ h₂ := by
  have η₁ := coproductCocone_eta_path (A := A) (B := B) (X := X) h₁
  have η₂ := coproductCocone_eta_path (A := A) (B := B) (X := X) h₂
  have middle :
      Path
        (coproductCoconeInv (A := A) (B := B) (X := X)
          (coproductCoconeMap (A := A) (B := B) h₁))
        (coproductCoconeInv (A := A) (B := B) (X := X)
          (coproductCoconeMap (A := A) (B := B) h₂)) :=
    Path.congrArg (coproductCoconeInv (A := A) (B := B) (X := X)) (Path.stepChain hc)
  exact Path.trans (Path.symm η₁) (Path.trans middle η₂)

/-- Equality-form uniqueness of coproduct mediating maps. -/
theorem coproductCocone_unique {X : Type w}
    {h₁ h₂ : Hom (Coproduct A B) X}
    (hc : coproductCoconeMap (A := A) (B := B) h₁ =
        coproductCoconeMap (A := A) (B := B) h₂) :
    h₁ = h₂ :=
  (coproductCocone_unique_path (A := A) (B := B) (X := X) hc).toEq

end Coproducts

/-! ## Coequalizers (colimits) -/

section Coequalizers

variable {A : Type u} {B : Type v}

/-- Relation generating the coequalizer: identify `f a` with `g a`. -/
inductive CoequalizerRel (f g : Hom A B) : B -> B -> Prop
  | glue (a : A) : CoequalizerRel f g (f a) (g a)

/-- Coequalizer of two morphisms of types. -/
noncomputable def Coequalizer (f g : Hom A B) : Type v :=
  Quot (CoequalizerRel f g)

/-- The canonical map into the coequalizer. -/
noncomputable def coequalizerMk (f g : Hom A B) : Hom B (Coequalizer f g) where
  toFun := fun b => Quot.mk (CoequalizerRel f g) b

/-- The coequalizer map identifies `f a` and `g a`. -/
@[simp] theorem coequalizerMk_glue (f g : Hom A B) (a : A) :
    coequalizerMk f g (f a) = coequalizerMk f g (g a) := by
  apply Quot.sound
  exact CoequalizerRel.glue (f := f) (g := g) a

/-- A cocone over the coequalizer diagram with vertex `X`. -/
abbrev CoequalizerCocone (X : Type w) (f g : Hom A B) : Type (max v w) :=
  { h : Hom B X // forall a : A, h (f a) = h (g a) }

/-- Descend a cocone to the coequalizer. -/
noncomputable def coequalizerDesc {X : Type w} {f g : Hom A B} (c : CoequalizerCocone X f g) :
    Hom (Coequalizer f g) X where
  toFun :=
    Quot.lift
      (fun b => c.1 b)
      (fun _ _ h => by
        cases h with
        | glue a => exact c.2 a)

/-- Build a coequalizer cocone from a map out of the coequalizer. -/
noncomputable def coequalizerCoconeMap {X : Type w} {f g : Hom A B} (h : Hom (Coequalizer f g) X) :
    CoequalizerCocone X f g :=
  ⟨
    ⟨fun b => h (Quot.mk (CoequalizerRel f g) b)⟩,
    by
      intro a
      have hrel : Quot.mk (CoequalizerRel f g) (f a) =
          Quot.mk (CoequalizerRel f g) (g a) :=
        Quot.sound (CoequalizerRel.glue (f := f) (g := g) a)
      simpa using _root_.congrArg h.toFun hrel
  ⟩

/-- Build the coequalizer map from a cocone. -/
noncomputable def coequalizerCoconeInv {X : Type w} {f g : Hom A B} :
    CoequalizerCocone X f g -> Hom (Coequalizer f g) X :=
  fun c => coequalizerDesc c

/-- Universal property: maps out of the coequalizer are equivalent to cocones. -/
noncomputable def coequalizerCoconeEquiv {X : Type w} {f g : Hom A B} :
    SimpleEquiv (Hom (Coequalizer f g) X) (CoequalizerCocone X f g) where
  toFun := coequalizerCoconeMap (f := f) (g := g)
  invFun := coequalizerCoconeInv (f := f) (g := g)
  left_inv := by
    intro h
    apply PathAlgebraHom.ext
    intro x
    refine Quot.inductionOn x (fun b => ?_)
    rfl
  right_inv := by
    intro c
    apply Subtype.ext
    apply PathAlgebraHom.ext
    intro b
    rfl

/-- Path witness for the coequalizer η-law from the universal property. -/
noncomputable def coequalizerCocone_eta_path {X : Type w} {f g : Hom A B}
    (h : Hom (Coequalizer f g) X) :
    Path (coequalizerCoconeInv (f := f) (g := g) (X := X)
        (coequalizerCoconeMap (f := f) (g := g) h)) h :=
  Path.stepChain ((coequalizerCoconeEquiv (f := f) (g := g) (X := X)).left_inv h)

/-- Uniqueness of coequalizer mediating maps as a computational path. -/
noncomputable def coequalizerCocone_unique_path {X : Type w} {f g : Hom A B}
    {h₁ h₂ : Hom (Coequalizer f g) X}
    (hc : coequalizerCoconeMap (f := f) (g := g) h₁ =
        coequalizerCoconeMap (f := f) (g := g) h₂) :
    Path h₁ h₂ := by
  have η₁ := coequalizerCocone_eta_path (f := f) (g := g) (X := X) h₁
  have η₂ := coequalizerCocone_eta_path (f := f) (g := g) (X := X) h₂
  have middle :
      Path
        (coequalizerCoconeInv (f := f) (g := g) (X := X)
          (coequalizerCoconeMap (f := f) (g := g) h₁))
        (coequalizerCoconeInv (f := f) (g := g) (X := X)
          (coequalizerCoconeMap (f := f) (g := g) h₂)) :=
    Path.congrArg (coequalizerCoconeInv (f := f) (g := g) (X := X)) (Path.stepChain hc)
  exact Path.trans (Path.symm η₁) (Path.trans middle η₂)

/-- Equality-form uniqueness of coequalizer mediating maps. -/
theorem coequalizerCocone_unique {X : Type w} {f g : Hom A B}
    {h₁ h₂ : Hom (Coequalizer f g) X}
    (hc : coequalizerCoconeMap (f := f) (g := g) h₁ =
        coequalizerCoconeMap (f := f) (g := g) h₂) :
    h₁ = h₂ :=
  (coequalizerCocone_unique_path (f := f) (g := g) (X := X) hc).toEq

end Coequalizers

/-! ## Functors and adjunctions -/

section Functoriality

/-- Endofunctors of the category of types at a fixed universe level. -/
structure PathFunctor where
  obj : Type u → Type u
  map : {A B : Type u} → Hom A B → Hom (obj A) (obj B)
  map_id : ∀ (A : Type u), map (PathAlgebraHom.id A) = PathAlgebraHom.id (obj A)
  map_comp : ∀ {A B C : Type u} (f : Hom A B) (g : Hom B C),
    map (PathAlgebraHom.comp f g) = PathAlgebraHom.comp (map f) (map g)

/-- `F` preserves binary products: the map `F (A × B) → F A × F B` given by the
projections is bijective. -/
def PreservesProducts (F : PathFunctor.{u}) : Prop :=
  ∀ A B : Type u, Function.Bijective
    (productPair (F.map (productFst A B)) (F.map (productSnd A B))).toFun

/-- `F` preserves binary coproducts: the map `F A + F B → F (A + B)` given by the
injections is bijective. -/
def PreservesCoproducts (F : PathFunctor.{u}) : Prop :=
  ∀ A B : Type u, Function.Bijective
    (coproductRec (F.map (coproductInl A B)) (F.map (coproductInr A B))).toFun

/-- An adjunction between `F` and `G`: a bijection of hom sets, natural in both
arguments. -/
structure PathAdjunction (F G : PathFunctor.{u}) where
  homEquiv : ∀ (A B : Type u), SimpleEquiv (Hom (F.obj A) B) (Hom A (G.obj B))
  natural_left : ∀ {A' A B : Type u} (f : Hom A' A) (h : Hom (F.obj A) B),
    Path (homEquiv A' B (PathAlgebraHom.comp (F.map f) h))
      (PathAlgebraHom.comp f (homEquiv A B h))
  natural_right : ∀ {A B B' : Type u} (h : Hom (F.obj A) B) (g : Hom B B'),
    Path (homEquiv A B' (PathAlgebraHom.comp h g))
      (PathAlgebraHom.comp (homEquiv A B h) (G.map g))

namespace PathAdjunction

variable {F G : PathFunctor.{u}}

/-- The bijection of hom sets is injective. -/
theorem homEquiv_injective (adj : PathAdjunction F G) {A B : Type u} {h k : Hom (F.obj A) B}
    (e : adj.homEquiv A B h = adj.homEquiv A B k) : h = k := by
  have := _root_.congrArg (adj.homEquiv A B).invFun e
  rwa [(adj.homEquiv A B).left_inv, (adj.homEquiv A B).left_inv] at this

/-- Right adjoints preserve binary products. -/
theorem preservesProducts (adj : PathAdjunction F G) : PreservesProducts G := by
  intro A B
  let φ := productPair (G.map (productFst A B)) (G.map (productSnd A B))
  let X := Product (G.obj A) (G.obj B)
  let l := (adj.homEquiv X A).invFun (productFst (G.obj A) (G.obj B))
  let r := (adj.homEquiv X B).invFun (productSnd (G.obj A) (G.obj B))
  let k : Hom X (G.obj (Product A B)) := adj.homEquiv X (Product A B) (productPair l r)
  have hfst : PathAlgebraHom.comp k (G.map (productFst A B)) =
      productFst (G.obj A) (G.obj B) :=
    ((adj.natural_right (productPair l r) (productFst A B)).toEq).symm.trans
      ((adj.homEquiv X A).right_inv _)
  have hsnd : PathAlgebraHom.comp k (G.map (productSnd A B)) =
      productSnd (G.obj A) (G.obj B) :=
    ((adj.natural_right (productPair l r) (productSnd A B)).toEq).symm.trans
      ((adj.homEquiv X B).right_inv _)
  have hright : PathAlgebraHom.comp k φ = PathAlgebraHom.id X :=
    productCone_unique (Prod.ext hfst hsnd)
  have hleft : PathAlgebraHom.comp φ k = PathAlgebraHom.id (G.obj (Product A B)) := by
    let j := (adj.homEquiv _ (Product A B)).invFun
      (PathAlgebraHom.id (G.obj (Product A B)))
    have hj : adj.homEquiv _ _ j = PathAlgebraHom.id (G.obj (Product A B)) :=
      (adj.homEquiv _ _).right_inv _
    have key : PathAlgebraHom.comp (F.map φ) (productPair l r) = j := by
      have side : ∀ {C : Type u} (π : Hom (Product A B) C) (m : Hom (F.obj X) C),
          PathAlgebraHom.comp φ (adj.homEquiv X C m) = G.map π →
          PathAlgebraHom.comp (F.map φ) m = PathAlgebraHom.comp j π := by
        intro C π m hm
        apply adj.homEquiv_injective
        rw [(adj.natural_left φ m).toEq, (adj.natural_right j π).toEq, hj, hm]
        rfl
      apply productCone_unique
      refine Prod.ext (side (productFst A B) l ?_) (side (productSnd A B) r ?_)
      · exact _root_.congrArg (PathAlgebraHom.comp φ) ((adj.homEquiv X A).right_inv _)
      · exact _root_.congrArg (PathAlgebraHom.comp φ) ((adj.homEquiv X B).right_inv _)
    calc PathAlgebraHom.comp φ k
        = adj.homEquiv _ _ (PathAlgebraHom.comp (F.map φ) (productPair l r)) :=
          ((adj.natural_left φ (productPair l r)).toEq).symm
      _ = PathAlgebraHom.id _ := by rw [key, hj]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨k.toFun, fun z => _root_.congrArg (fun m => m.toFun z) hleft,
      fun z => _root_.congrArg (fun m => m.toFun z) hright⟩

/-- Left adjoints preserve binary coproducts. -/
theorem preservesCoproducts (adj : PathAdjunction F G) : PreservesCoproducts F := by
  intro A B
  let ψ := coproductRec (F.map (coproductInl A B)) (F.map (coproductInr A B))
  let Y := Coproduct (F.obj A) (F.obj B)
  let l := adj.homEquiv A Y (coproductInl (F.obj A) (F.obj B))
  let r := adj.homEquiv B Y (coproductInr (F.obj A) (F.obj B))
  let k : Hom (F.obj (Coproduct A B)) Y :=
    (adj.homEquiv (Coproduct A B) Y).invFun (coproductRec l r)
  have hk : adj.homEquiv (Coproduct A B) Y k = coproductRec l r :=
    (adj.homEquiv (Coproduct A B) Y).right_inv _
  have hinl : PathAlgebraHom.comp (F.map (coproductInl A B)) k =
      coproductInl (F.obj A) (F.obj B) := by
    apply adj.homEquiv_injective
    rw [(adj.natural_left (coproductInl A B) k).toEq, hk]
    rfl
  have hinr : PathAlgebraHom.comp (F.map (coproductInr A B)) k =
      coproductInr (F.obj A) (F.obj B) := by
    apply adj.homEquiv_injective
    rw [(adj.natural_left (coproductInr A B) k).toEq, hk]
    rfl
  have hright : PathAlgebraHom.comp ψ k = PathAlgebraHom.id Y :=
    coproductCocone_unique (Prod.ext hinl hinr)
  have hleft : PathAlgebraHom.comp k ψ = PathAlgebraHom.id (F.obj (Coproduct A B)) := by
    let i := adj.homEquiv _ _ (PathAlgebraHom.id (F.obj (Coproduct A B)))
    have key : PathAlgebraHom.comp (coproductRec l r) (G.map ψ) = i := by
      have side : ∀ {C : Type u} (ι : Hom C (Coproduct A B))
          (m : Hom (F.obj C) Y), PathAlgebraHom.comp m ψ = F.map ι →
          PathAlgebraHom.comp (adj.homEquiv C Y m) (G.map ψ) =
            PathAlgebraHom.comp ι i := by
        intro C ι m hm
        rw [← (adj.natural_right m ψ).toEq, hm, ← (adj.natural_left ι _).toEq]
        rfl
      apply coproductCocone_unique
      refine Prod.ext (side (coproductInl A B) (coproductInl (F.obj A) (F.obj B)) ?_)
        (side (coproductInr A B) (coproductInr (F.obj A) (F.obj B)) ?_)
      · rfl
      · rfl
    apply adj.homEquiv_injective
    rw [(adj.natural_right k ψ).toEq, hk, key]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨k.toFun, fun z => _root_.congrArg (fun m => m.toFun z) hright,
      fun z => _root_.congrArg (fun m => m.toFun z) hleft⟩

end PathAdjunction

end Functoriality

/-! ## An adjunction, and a functor without one -/

section Examples

variable (S : Type u)

/-- `X ↦ X × S`. -/
noncomputable def timesFunctor : PathFunctor.{u} where
  obj := fun A => A × S
  map := fun f => ⟨fun p => (f p.1, p.2)⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- `X ↦ (S → X)`. -/
noncomputable def readerFunctor : PathFunctor.{u} where
  obj := fun A => S → A
  map := fun f => ⟨fun h s => f (h s)⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Currying: `X ↦ X × S` is left adjoint to `X ↦ (S → X)`. -/
noncomputable def readerAdjunction : PathAdjunction (timesFunctor S) (readerFunctor S) where
  homEquiv := fun _ _ =>
    { toFun := fun h => ⟨fun a s => h.toFun (a, s)⟩
      invFun := fun k => ⟨fun p => k.toFun p.1 p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  natural_left := fun _ _ => Path.refl _
  natural_right := fun _ _ => Path.refl _

/-- The constant functor at `Bool`. -/
noncomputable def constBool : PathFunctor.{u} where
  obj := fun _ => ULift.{u} Bool
  map := fun _ => PathAlgebraHom.id _
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- The constant functor at `Bool` preserves no binary product. -/
theorem not_bijective_constBool (A B : Type u) :
    ¬ Function.Bijective (productPair (constBool.map (productFst A B))
      (constBool.map (productSnd A B))).toFun := by
  intro h
  obtain ⟨z, hz⟩ := h.2 ((⟨true⟩, ⟨false⟩) : ULift.{u} Bool × ULift.{u} Bool)
  have h1 : z = (⟨true⟩ : ULift.{u} Bool) := _root_.congrArg Prod.fst hz
  have h2 : z = (⟨false⟩ : ULift.{u} Bool) := _root_.congrArg Prod.snd hz
  exact Bool.noConfusion (_root_.congrArg ULift.down (h1.symm.trans h2))

/-- So it does not preserve binary products. -/
theorem not_preservesProducts_constBool : ¬ PreservesProducts (constBool.{u}) :=
  fun h => not_bijective_constBool.{u} PUnit PUnit (h PUnit.{u + 1} PUnit.{u + 1})

/-- And it has no left adjoint. -/
theorem constBool_no_left_adjoint (F : PathFunctor.{u}) :
    IsEmpty (PathAdjunction F constBool) :=
  ⟨fun adj => not_preservesProducts_constBool adj.preservesProducts⟩

end Examples

end LimitsColimits
end Path
end ComputationalPaths
