/-
# Simplicial model categories and hammock localization

This module records lightweight data for simplicial model categories in the
computational paths framework. We package mapping spaces as simplicial sets,
define hammock localization data, and introduce framings via simplicial and
cosimplicial resolutions.

## Key Results

- `SimplicialModelCategory`: model category with simplicial mapping spaces.
- `MappingSpaceData`: mapping spaces with Kan filler data.
- `HammockLocalization`: hammock localization data.
- `CosimplicialObject`, `CosimplicialResolution`: cosimplicial resolutions.
- `Framing`: paired simplicial and cosimplicial resolutions.
- `discreteEnrichment`: a monoid as a simplicial enrichment with one object.
- `interval_not_mappingSpace`: mapping spaces are Kan, and the interval isn't.

## References

- Dwyer and Kan, "Function complexes in homotopical algebra"
- Hirschhorn, "Model Categories and Their Localizations"
- Hovey, "Model Categories"
-/

import ComputationalPaths.Path.ModelCategory
import ComputationalPaths.Path.Homotopy.KanComplex
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Rewrite.TraceCollapse

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace SimplicialModel

open KanComplex

universe u v

/-! ## Mapping spaces -/

/-- Mapping spaces valued in simplicial sets, each with a Kan filler property. -/
structure MappingSpaceData.{u_1} (A : Type u) where
  /-- Mapping space simplicial set. -/
  map : A → A → SSetData.{u_1}
  /-- The simplicial identities. -/
  identities : ∀ a b : A, SimplicialIdentities (map a b)
  /-- Each mapping space is a Kan complex. -/
  kan : ∀ a b : A, KanFillerProperty (map a b)

namespace MappingSpaceData

variable {A : Type u}

/-- Map(a,b) as a simplicial set. -/
abbrev Map (M : MappingSpaceData A) (a b : A) : SSetData :=
  M.map a b

/-- Mapping spaces are Kan. -/
noncomputable def map_is_kan (M : MappingSpaceData A) (a b : A) :
    KanFillerProperty (Map M a b) :=
  M.kan a b

end MappingSpaceData

/-! ## Simplicial enrichment -/

/-- Simplicial enrichment data for a type of objects. -/
structure SimplicialEnrichment.{u_1} (A : Type u) extends MappingSpaceData.{_, u_1} A where
  /-- Identity 0-simplex. -/
  id0 : ∀ a : A, (map a a).obj 0
  /-- Composition on 0-simplices. -/
  comp0 : ∀ {a b c : A}, (map a b).obj 0 → (map b c).obj 0 → (map a c).obj 0
  /-- Left identity law `id ∘ f ⤳ f`: a genuine computational path between the
      distinct 0-simplices `comp0 (id0 a) f` and `f` of the mapping space. -/
  id_comp : ∀ {a b : A} (f : (map a b).obj 0), Path (comp0 (id0 a) f) f
  /-- Right identity law `f ∘ id ⤳ f`: a genuine computational path. -/
  comp_id : ∀ {a b : A} (f : (map a b).obj 0), Path (comp0 f (id0 b)) f
  /-- Associativity law `(f ∘ g) ∘ h ⤳ f ∘ (g ∘ h)`: a genuine computational path
      between the two bracketings of a triple composite. -/
  comp_assoc :
    ∀ {a b c d : A} (f : (map a b).obj 0) (g : (map b c).obj 0)
      (h : (map c d).obj 0),
      Path (comp0 (comp0 f g) h) (comp0 f (comp0 g h))

/-! ## Simplicial model categories -/

/-- A simplicial model category structure on computational paths. -/
structure SimplicialModelCategory.{u_1, u_2} (A : Type u) extends ModelCategory A where
  /-- Simplicial enrichment on mapping spaces. -/
  enrichment : SimplicialEnrichment.{_, u_1} A
  /-- Tensor with a simplicial set. -/
  tensor : A → SSetData.{u_2} → A
  /-- Cotensor with a simplicial set. -/
  cotensor : A → SSetData → A
  /-- The simplicial unit `Δ[0]` (the point). -/
  unitSSet : SSetData
  /-- Tensor unit law `a ⊗ Δ[0] ⤳ a`: a genuine computational path in `A` between
      the distinct expressions `tensor a Δ[0]` and `a`. -/
  tensor_unit : ∀ a : A, Path (tensor a unitSSet) a
  /-- Cotensor unit law `a^{Δ[0]} ⤳ a`: a genuine computational path in `A`. -/
  cotensor_unit : ∀ a : A, Path (cotensor a unitSSet) a

namespace SimplicialModelCategory

variable {A : Type u}

/-- Mapping space in a simplicial model category. -/
abbrev mappingSpace (M : SimplicialModelCategory A) (a b : A) : SSetData :=
  M.enrichment.map a b

/-- Mapping spaces are Kan. -/
noncomputable def mappingSpace_is_kan (M : SimplicialModelCategory A) (a b : A) :
    KanFillerProperty (mappingSpace M a b) :=
  M.enrichment.kan a b

end SimplicialModelCategory

/-! ## Hammock localization -/

/-- Hammock localization data for a model category. -/
structure HammockLocalization.{u_1} {A : Type u} (M : ModelCategory A) where
  /-- Mapping space simplicial set. -/
  map : A → A → SSetData.{u_1}
  /-- Localization map from paths to 0-simplices. -/
  localize : {a b : A} → Path a b → (map a b).obj 0
  /-- Localization respects rewrite equality: rewrite-equal paths land on the
      same 0-simplex.  Rewrite equality relates any two paths with the same endpoints,
      so this field makes `localize` constant on each `Path a b`: see `localize_eq` and
      `length_not_recoverable`. -/
  localize_rweq :
    ∀ {a b : A} {p q : Path a b}, RwEq p q → localize p = localize q

/-! ## Simplicial and cosimplicial objects -/

/-- A simplicial object in a type, with faces and degeneracies as paths. -/
structure SimplicialObject (A : Type u) where
  /-- Object in each degree. -/
  obj : Nat → A
  /-- Face maps `dᵢ : Xₙ₊₁ → Xₙ` as computational paths. -/
  face : (n : Nat) → Fin (n + 2) → Path (obj (n + 1)) (obj n)
  /-- Degeneracy maps `sᵢ : Xₙ → Xₙ₊₁` as computational paths. -/
  degen : (n : Nat) → Fin (n + 1) → Path (obj n) (obj (n + 1))

/-- A cosimplicial object in a type, with cofaces and codegeneracies as paths. -/
structure CosimplicialObject (A : Type u) where
  /-- Object in each degree. -/
  obj : Nat → A
  /-- Coface maps `dⁱ : Xₙ → Xₙ₊₁` as computational paths. -/
  coface : (n : Nat) → Fin (n + 2) → Path (obj n) (obj (n + 1))
  /-- Codegeneracy maps `sⁱ : Xₙ₊₁ → Xₙ` as computational paths. -/
  codegen : (n : Nat) → Fin (n + 1) → Path (obj (n + 1)) (obj n)

/-! ## Resolutions and framings -/

/-- A simplicial resolution of an object in a model category. -/
structure SimplicialResolution {A : Type u} (M : ModelCategory A) (X : A) where
  /-- Underlying simplicial object. -/
  simplicial : SimplicialObject A
  /-- Augmentation `X₀ ⤳ X`, a genuine computational path to the resolved
      object. -/
  augmentation : Path (simplicial.obj 0) X

/-- A cosimplicial resolution of an object in a model category. -/
structure CosimplicialResolution {A : Type u} (M : ModelCategory A) (X : A) where
  /-- Underlying cosimplicial object. -/
  cosimplicial : CosimplicialObject A
  /-- Coaugmentation `X ⤳ X⁰`, a genuine computational path from the object. -/
  coaugmentation : Path X (cosimplicial.obj 0)

/-- A framing packages simplicial and cosimplicial resolutions. -/
structure Framing {A : Type u} (M : SimplicialModelCategory A) (X : A) where
  /-- Cosimplicial resolution. -/
  cosimplicial : CosimplicialResolution (M := M.toModelCategory) X
  /-- Simplicial resolution. -/
  simplicial : SimplicialResolution (M := M.toModelCategory) X

/-! ## Hammock localization forgets traces -/

/-- Rewrite equality relates any two paths with the same endpoints, so a hammock
localization of this form takes the same value on all of them. -/
theorem HammockLocalization.localize_eq {A : Type u} {M : ModelCategory A}
    (H : HammockLocalization.{u, v} M) {a b : A} (p q : Path a b) :
    H.localize p = H.localize q :=
  H.localize_rweq (QuotientPathInduction.rweqAny p q)

/-- In particular the number of steps of a path can't be recovered from its image. -/
theorem HammockLocalization.length_not_recoverable {A : Type u} {M : ModelCategory A}
    (H : HammockLocalization.{u, v} M) (a : A) :
    ¬ ∃ g : (H.map a a).obj 0 → Nat, ∀ p : Path a a, g (H.localize p) = p.steps.length := by
  rintro ⟨g, hg⟩
  have h0 := hg (Path.refl a)
  have h1 := hg (Path.stepChain rfl)
  rw [H.localize_eq (Path.stepChain rfl) (Path.refl a), h0] at h1
  exact absurd h1 (by simp [Path.refl, Path.stepChain])

/-! ## Examples of mapping spaces -/

/-- A type with a unital and associative operation, as a simplicial enrichment with
one object.  The mapping space is discrete, so it is a Kan complex. -/
noncomputable def discreteEnrichment (X : Type v) (e : X) (op : X → X → X)
    (hl : ∀ x, op e x = x) (hr : ∀ x, op x e = x)
    (ha : ∀ x y z, op (op x y) z = op x (op y z)) :
    SimplicialEnrichment.{0, v} Unit where
  map := fun _ _ => discreteSSet X
  identities := fun _ _ => discreteSSet_identities X
  kan := fun _ _ => discreteKan X
  id0 := fun _ => e
  comp0 := fun x y => op x y
  id_comp := fun x => Path.stepChain (hl x)
  comp_id := fun x => Path.stepChain (hr x)
  comp_assoc := fun x y z => Path.stepChain (ha x y z)

/-- The natural numbers under addition. -/
noncomputable def natEnrichment : SimplicialEnrichment.{0, 0} Unit :=
  discreteEnrichment Nat 0 (fun x y => x + y) Nat.zero_add Nat.add_zero Nat.add_assoc

/-- Composition there is addition. -/
noncomputable def natEnrichment_comp :
    Path (natEnrichment.comp0 (a := ()) (b := ()) (c := ()) (2 : Nat) (3 : Nat))
      (5 : Nat) :=
  Path.refl (5 : Nat)

/-- The interval can't be a mapping space, because it isn't a Kan complex. -/
theorem interval_not_mappingSpace {A : Type u} (M : MappingSpaceData.{u, 0} A) (a b : A) :
    M.map a b ≠ intervalSSet := by
  intro h
  exact interval_not_kan ⟨h ▸ M.kan a b⟩

end SimplicialModel
end Homotopy
end Path
end ComputationalPaths
