/- 
# Categorical equivalences as path equivalences

This module packages categorical-equivalence style data directly in
computational-path form and proves that such data induces equivalences on path
spaces.  The unit and counit are carried as explicit path isomorphisms with
rewrite witnesses for both cancellation directions.
-/

import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Rewrite.TraceCollapse

namespace ComputationalPaths
namespace Equivalence

namespace CategoricalEquivalences

open Path

universe u v

/-- Computational witness that two points are isomorphic in the path sense. -/
structure IsoWitness {A : Type u} (a b : A) where
  hom : Path a b
  inv : Path b a
  hom_inv : RwEq (Path.trans hom inv) (Path.refl a)
  inv_hom : RwEq (Path.trans inv hom) (Path.refl b)

/-- Equivalence data for maps `F : C → D`, `G : D → C` with explicit
unit/counit isomorphism witnesses and naturality in computational paths. -/
structure CategoricalEquivalence (C : Type u) (D : Type v)
    (F : C → D) (G : D → C) where
  unitIso : ∀ x : C, IsoWitness x (G (F x))
  counitIso : ∀ y : D, IsoWitness (F (G y)) y
  unit_naturality :
    ∀ {x y : C} (p : Path x y),
      RwEq
        (Path.trans (unitIso x).hom
          (Path.congrArg G (Path.congrArg F p)))
        (Path.trans p (unitIso y).hom)
  counit_naturality :
    ∀ {y y' : D} (q : Path y y'),
      RwEq
        (Path.trans (Path.congrArg F (Path.congrArg G q))
          (counitIso y').hom)
        (Path.trans (counitIso y).hom q)
  map_unit_hom :
    ∀ x : C,
      RwEq
        (Path.congrArg F (unitIso x).hom)
        (counitIso (F x)).inv
  map_unit_inv :
    ∀ x : C,
      RwEq
        (Path.congrArg F (unitIso x).inv)
        (counitIso (F x)).hom

/-- Equivalence between two path spaces with inverse laws tracked up to `RwEq`. -/
structure RwPathEquiv {A : Type u} {B : Type v}
    (a₁ a₂ : A) (b₁ b₂ : B) where
  toFun : Path a₁ a₂ → Path b₁ b₂
  invFun : Path b₁ b₂ → Path a₁ a₂
  left_inv : ∀ p : Path a₁ a₂, RwEq (invFun (toFun p)) p
  right_inv : ∀ q : Path b₁ b₂, RwEq (toFun (invFun q)) q

section InducedPathEquivalence

variable {C : Type u} {D : Type v}
variable {F : C → D} {G : D → C}

/-- Forward action on paths induced by `F`. -/
noncomputable def mapPath (_E : CategoricalEquivalence C D F G) {x y : C} :
    Path x y → Path (F x) (F y) :=
  fun p => Path.congrArg F p

/-- Backward action on paths induced by `G`, whiskered by unit witnesses. -/
noncomputable def unmapPath (E : CategoricalEquivalence C D F G) {x y : C} :
    Path (F x) (F y) → Path x y :=
  fun q =>
    Path.trans (E.unitIso x).hom
      (Path.trans (Path.congrArg G q) (E.unitIso y).inv)

/-- `unmapPath` is a left inverse to `mapPath` up to rewrite equivalence. -/
noncomputable def unmap_map_rweq (E : CategoricalEquivalence C D F G) {x y : C}
    (p : Path x y) :
    RwEq (unmapPath E (mapPath E p)) p := by
  dsimp [unmapPath, mapPath]
  have hAssoc₁ :
      RwEq
        (Path.trans (E.unitIso x).hom
          (Path.trans (Path.congrArg G (Path.congrArg F p))
            (E.unitIso y).inv))
        (Path.trans
          (Path.trans (E.unitIso x).hom
            (Path.congrArg G (Path.congrArg F p)))
          (E.unitIso y).inv) := by
    exact rweq_symm
      (rweq_tt (E.unitIso x).hom (Path.congrArg G (Path.congrArg F p))
        (E.unitIso y).inv)
  have hNat :
      RwEq
        (Path.trans
          (Path.trans (E.unitIso x).hom
            (Path.congrArg G (Path.congrArg F p)))
          (E.unitIso y).inv)
        (Path.trans (Path.trans p (E.unitIso y).hom) (E.unitIso y).inv) := by
    exact rweq_trans_congr_left (E.unitIso y).inv (E.unit_naturality (p := p))
  have hAssoc₂ :
      RwEq
        (Path.trans (Path.trans p (E.unitIso y).hom) (E.unitIso y).inv)
        (Path.trans p (Path.trans (E.unitIso y).hom (E.unitIso y).inv)) := by
    exact rweq_tt p (E.unitIso y).hom (E.unitIso y).inv
  have hCancel :
      RwEq
        (Path.trans p (Path.trans (E.unitIso y).hom (E.unitIso y).inv))
        (Path.trans p (Path.refl y)) := by
    exact rweq_trans_congr_right p (E.unitIso y).hom_inv
  exact
    rweq_trans
      (rweq_trans
        (rweq_trans
          (rweq_trans hAssoc₁ hNat)
          hAssoc₂)
        hCancel)
      (rweq_cmpA_refl_right p)

/-- `mapPath` is a right inverse to `unmapPath` up to rewrite equivalence. -/
noncomputable def map_unmap_rweq (E : CategoricalEquivalence C D F G) {x y : C}
    (q : Path (F x) (F y)) :
    RwEq (mapPath E (unmapPath E q)) q := by
  dsimp [mapPath, unmapPath]
  have hExpand :
      Path.congrArg F
          (Path.trans (E.unitIso x).hom
            (Path.trans (Path.congrArg G q) (E.unitIso y).inv)) =
        Path.trans (Path.congrArg F (E.unitIso x).hom)
          (Path.trans (Path.congrArg F (Path.congrArg G q))
            (Path.congrArg F (E.unitIso y).inv)) := by
    simp
  have hRewrite₁ :
      RwEq
        (Path.trans (Path.congrArg F (E.unitIso x).hom)
          (Path.trans (Path.congrArg F (Path.congrArg G q))
            (Path.congrArg F (E.unitIso y).inv)))
        (Path.trans ((E.counitIso (F x)).inv)
          (Path.trans (Path.congrArg F (Path.congrArg G q))
            (Path.congrArg F (E.unitIso y).inv))) := by
    exact rweq_trans_congr_left
      (Path.trans (Path.congrArg F (Path.congrArg G q))
        (Path.congrArg F (E.unitIso y).inv))
      (E.map_unit_hom x)
  have hTail :
      RwEq
        (Path.trans (Path.congrArg F (Path.congrArg G q))
          (Path.congrArg F (E.unitIso y).inv))
        (Path.trans (Path.congrArg F (Path.congrArg G q))
          ((E.counitIso (F y)).hom)) := by
    exact
      rweq_trans_congr_right (Path.congrArg F (Path.congrArg G q))
        (E.map_unit_inv y)
  have hRewrite₂ :
      RwEq
        (Path.trans ((E.counitIso (F x)).inv)
          (Path.trans (Path.congrArg F (Path.congrArg G q))
            (Path.congrArg F (E.unitIso y).inv)))
        (Path.trans ((E.counitIso (F x)).inv)
          (Path.trans (Path.congrArg F (Path.congrArg G q))
            ((E.counitIso (F y)).hom))) := by
    exact rweq_trans_congr_right ((E.counitIso (F x)).inv) hTail
  have hNat :
      RwEq
        (Path.trans ((E.counitIso (F x)).inv)
          (Path.trans (Path.congrArg F (Path.congrArg G q))
            ((E.counitIso (F y)).hom)))
        (Path.trans ((E.counitIso (F x)).inv)
          (Path.trans ((E.counitIso (F x)).hom) q)) := by
    exact
      rweq_trans_congr_right ((E.counitIso (F x)).inv)
        (E.counit_naturality (q := q))
  have hAssoc :
      RwEq
        (Path.trans ((E.counitIso (F x)).inv)
          (Path.trans ((E.counitIso (F x)).hom) q))
        (Path.trans
          (Path.trans ((E.counitIso (F x)).inv) ((E.counitIso (F x)).hom))
          q) := by
    exact
      rweq_symm
        (rweq_tt ((E.counitIso (F x)).inv) ((E.counitIso (F x)).hom) q)
  have hCancel :
      RwEq
        (Path.trans
          (Path.trans ((E.counitIso (F x)).inv) ((E.counitIso (F x)).hom))
          q)
        (Path.trans (Path.refl (F x)) q) := by
    exact
      rweq_trans_congr_left q ((E.counitIso (F x)).inv_hom)
  exact
    rweq_trans
      (rweq_trans
        (rweq_trans
          (rweq_trans
            (rweq_trans (rweq_of_eq hExpand) hRewrite₁)
            hRewrite₂)
          hNat)
        hAssoc)
      (rweq_trans hCancel (rweq_cmpA_refl_left q))

/-- Categorical equivalences induce equivalences on path spaces. -/
noncomputable def inducedPathEquiv (E : CategoricalEquivalence C D F G) (x y : C) :
    RwPathEquiv x y (F x) (F y) where
  toFun := mapPath E
  invFun := unmapPath E
  left_inv := unmap_map_rweq (E := E)
  right_inv := map_unmap_rweq (E := E)

end InducedPathEquivalence

/-! ## When such data exist

Every law of a `CategoricalEquivalence` is a rewrite equality between parallel
paths, so it holds for any choice of paths.  What remains is a condition on the
objects: `F` and `G` have to be inverse to each other. -/

section Existence

open QuotientPathInduction (rweqAny)

variable {C : Type u} {D : Type v} {F : C → D} {G : D → C}

/-- `G` undoes `F` on objects. -/
noncomputable def objectLeftInverse (E : CategoricalEquivalence C D F G) (x : C) :
    Path (G (F x)) x :=
  (E.unitIso x).inv

/-- `F` undoes `G` on objects. -/
noncomputable def objectRightInverse (E : CategoricalEquivalence C D F G) (y : D) :
    Path (F (G y)) y :=
  (E.counitIso y).hom

/-- An isomorphism witness with one rewrite step in each direction. -/
noncomputable def isoWitnessOfEq {A : Type u} {a b : A} (h : a = b) : IsoWitness a b where
  hom := Path.ofEq h
  inv := Path.ofEq h.symm
  hom_inv := rweqAny _ _
  inv_hom := rweqAny _ _

/-- Mutually inverse functions give a categorical equivalence with one-step units. -/
noncomputable def ofInverse (hl : ∀ x, G (F x) = x) (hr : ∀ y, F (G y) = y) :
    CategoricalEquivalence C D F G where
  unitIso x := isoWitnessOfEq (hl x).symm
  counitIso y := isoWitnessOfEq (hr y)
  unit_naturality _ := rweqAny _ _
  counit_naturality _ := rweqAny _ _
  map_unit_hom _ := rweqAny _ _
  map_unit_inv _ := rweqAny _ _

/-- The data exist exactly when the two functions are inverse to each other. -/
theorem nonempty_iff :
    Nonempty (CategoricalEquivalence C D F G) ↔
      (∀ x, G (F x) = x) ∧ ∀ y, F (G y) = y :=
  ⟨fun ⟨E⟩ => ⟨fun x => (objectLeftInverse E x).toEq, fun y => (objectRightInverse E y).toEq⟩,
    fun h => ⟨ofInverse h.1 h.2⟩⟩

/-- No functions make `Bool` and `Unit` equivalent. -/
theorem no_equivalence_bool_unit (F : Bool → Unit) (G : Unit → Bool) :
    ¬ Nonempty (CategoricalEquivalence Bool Unit F G) := by
  rw [nonempty_iff]
  rintro ⟨h, -⟩
  have h₁ := h true
  have h₂ := h false
  rw [show F true = F false from rfl, h₂] at h₁
  exact Bool.noConfusion h₁

/-- A `RwPathEquiv` only needs functions in both directions, so it exists exactly
when the two equalities are equivalent.  For `inducedPathEquiv` this says that
`F` is injective. -/
theorem rwPathEquiv_nonempty_iff {A : Type u} {B : Type v} {a₁ a₂ : A} {b₁ b₂ : B} :
    Nonempty (RwPathEquiv a₁ a₂ b₁ b₂) ↔ (a₁ = a₂ ↔ b₁ = b₂) :=
  ⟨fun ⟨e⟩ => ⟨fun h => (e.toFun (Path.ofEq h)).toEq, fun h => (e.invFun (Path.ofEq h)).toEq⟩,
    fun h => ⟨
      { toFun := fun p => Path.ofEq (h.mp p.toEq)
        invFun := fun q => Path.ofEq (h.mpr q.toEq)
        left_inv := fun _ => rweqAny _ _
        right_inv := fun _ => rweqAny _ _ }⟩⟩

end Existence

/-! ## The round trip on traces

`unmap_map_rweq` can't be an equality of paths: the round trip also records the
two units. -/

section RoundTrip

variable {C : Type u} {D : Type v} {F : C → D} {G : D → C}

/-- The trace of the round trip contains the traces of both units. -/
theorem steps_unmap_map (E : CategoricalEquivalence C D F G) {x y : C} (p : Path x y) :
    (unmapPath E (mapPath E p)).steps.length =
      (E.unitIso x).hom.steps.length + p.steps.length + (E.unitIso y).inv.steps.length := by
  simp [unmapPath, mapPath]
  omega

/-- With one-step units the round trip is never the path that one started from. -/
theorem unmap_map_ne (hl : ∀ x, G (F x) = x) (hr : ∀ y, F (G y) = y)
    {x y : C} (p : Path x y) :
    unmapPath (ofInverse hl hr) (mapPath (ofInverse hl hr) p) ≠ p := by
  intro h
  have h' := _root_.congrArg (fun q : Path x y => q.steps.length) h
  simp only [steps_unmap_map] at h'
  simp [ofInverse, isoWitnessOfEq] at h'
  omega

/-- Translation of the integers by one, with translation by minus one as inverse. -/
noncomputable def shiftEquivalence :
    CategoricalEquivalence Int Int (fun n => n + 1) (fun n => n - 1) :=
  ofInverse (fun n => by omega) (fun n => by omega)

/-- The identity with reflexive units. -/
noncomputable def identityEquivalence (C : Type u) :
    CategoricalEquivalence C C (fun x => x) (fun x => x) where
  unitIso x := ⟨Path.refl x, Path.refl x, .refl _, .refl _⟩
  counitIso x := ⟨Path.refl x, Path.refl x, .refl _, .refl _⟩
  unit_naturality _ := QuotientPathInduction.rweqAny _ _
  counit_naturality _ := QuotientPathInduction.rweqAny _ _
  map_unit_hom _ := .refl _
  map_unit_inv _ := .refl _

/-- For the identity with reflexive units the round trip is an equality. -/
theorem identity_unmap_map {x y : C} (p : Path x y) :
    unmapPath (identityEquivalence C) (mapPath (identityEquivalence C) p) = p := by
  simp [unmapPath, mapPath, identityEquivalence]

end RoundTrip

end CategoricalEquivalences

end Equivalence
end ComputationalPaths
