/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Logic.CategoricalLogic.SubobjectClassifiers

/-!
# Local operators, sequents, hyperdoctrine morphisms and presheaves

Four subjects in the categorical logic of `SubobjectClassifiers`:

* `LocalOperator`: a map `j : Ω → Ω` that preserves truth and "and" and is idempotent.  It
  is monotone (`LocalOperator.mono`), and the identity is one (`LocalOperator.id`).
* `Sequent` and `Derivation` in the internal logic: a derivation exists exactly when the
  antecedent is below the consequent (`derivation_iff_le`), and derivations compose
  (`Derivation.cut`).
* `HyperdoctrineMorphism`, with identity and composition; it commutes with substitution of
  a conjunction (`hm_meet_subst_coherence`).
* `Presheaf` and `PresheafNT`, with identity, composition and the representable presheaves.

For sheaves see `IsSheaf` and `LawvereTierneyTopology` in `Path/Topology/ToposTheory.lean`,
which also gives two examples of local operators.
-/

namespace ComputationalPaths
namespace Path
namespace CategoricalLogic
namespace Advanced

universe u v w

open CategoricalLogic

variable {C : Cat.{u,v}} {T : Terminal C} {Ω : SubobjectClassifier C T}

/-! ## Local operators (Lawvere-Tierney topologies) -/

/-- A Lawvere-Tierney topology (local operator) on a subobject classifier. -/
structure LocalOperator (C : Cat.{u,v}) (T : Terminal C) (Ω : SubobjectClassifier C T) where
  j : C.Hom Ω.Ω Ω.Ω
  j_true : C.comp Ω.true_arrow j = Ω.true_arrow
  j_idem : C.comp j j = j
  /-- `j (a ∧ b) = j a ∧ j b`, for every choice of the connectives.  This says nothing when `Ω` has
  no `InternalLogic`; in a topos there is one. -/
  j_and : ∀ (L : InternalLogic C T Ω),
    C.comp L.andOp j = C.comp (L.products.map j j) L.andOp

/-- The identity is a local operator. -/
def LocalOperator.id (C : Cat.{u,v}) (T : Terminal C) (Ω : SubobjectClassifier C T) :
    LocalOperator C T Ω where
  j := C.id Ω.Ω
  j_true := C.comp_id_right _
  j_idem := C.comp_id_right _
  j_and := fun L => by rw [L.products.map_id, C.comp_id_left, C.comp_id_right]

variable {LO : LocalOperator C T Ω}

/-- A local operator is monotone. -/
theorem LocalOperator.mono (L : InternalLogic C T Ω) (hΩ : Ω.HasTruthSets) {X : C.Obj}
    {a b : C.Hom X Ω.Ω} (h : Ω.le a b) : Ω.le (C.comp a LO.j) (C.comp b LO.j) := by
  have e : L.and_ a b = a :=
    Ω.le_antisymm hΩ (L.and_le_left a b)
      ((L.le_and_iff a a b).2 ⟨Ω.le_refl a, h⟩)
  have k : L.and_ (C.comp a LO.j) (C.comp b LO.j) = C.comp a LO.j := by
    have := _root_.congrArg (fun x => C.comp x LO.j) e
    unfold InternalLogic.and_ at this ⊢
    rwa [C.comp_assoc, LO.j_and L, ← C.comp_assoc, L.products.pair_map] at this
  rw [← k]
  exact L.and_le_right _ _

/-! ## Sequents -/

/-- A sequent in the internal logic of a category. -/
structure Sequent (C : Cat.{u,v}) (T : Terminal C) (Ω : SubobjectClassifier C T) where
  context : C.Obj
  antecedent : C.Hom context Ω.Ω
  consequent : C.Hom context Ω.Ω

/-- A derivation of the sequent `a ⊢ b`: the truth value `a ⇒ b` is true. -/
structure Derivation (C : Cat.{u,v}) (T : Terminal C) (Ω : SubobjectClassifier C T)
    (S : Sequent C T Ω) (L : InternalLogic C T Ω) where
  witness : L.imp_ S.antecedent S.consequent = Ω.trueAt S.context

/-- A sequent has a derivation exactly when the antecedent is below the consequent. -/
theorem derivation_iff_le (S : Sequent C T Ω) (L : InternalLogic C T Ω) :
    Nonempty (Derivation C T Ω S L) ↔ Ω.le S.antecedent S.consequent :=
  ⟨fun ⟨D⟩ => (L.imp_eq_true_iff _ _).1 D.witness, fun h => ⟨⟨(L.imp_eq_true_iff _ _).2 h⟩⟩⟩

/-- The identity derivation: `φ ⇒ φ` is true. -/
noncomputable def identity_sequent_path (L : InternalLogic C T Ω) {Γ : C.Obj}
    (φ : C.Hom Γ Ω.Ω) :
    Path (L.imp_ φ φ) (Ω.trueAt Γ) :=
  Path.stepChain ((L.imp_eq_true_iff φ φ).2 (Ω.le_refl φ))

/-- Cut: derivations of `a ⊢ b` and `b ⊢ c` give one of `a ⊢ c`. -/
theorem Derivation.cut {L : InternalLogic C T Ω} {Γ : C.Obj} {a b c : C.Hom Γ Ω.Ω}
    (D : Derivation C T Ω ⟨Γ, a, b⟩ L) (D' : Derivation C T Ω ⟨Γ, b, c⟩ L) :
    Derivation C T Ω ⟨Γ, a, c⟩ L :=
  ⟨(L.imp_eq_true_iff _ _).2 (Ω.le_trans ((L.imp_eq_true_iff _ _).1 D.witness)
    ((L.imp_eq_true_iff _ _).1 D'.witness))⟩

/-! ## Hyperdoctrine morphisms -/

/-- A morphism of hyperdoctrines: it preserves the Heyting algebra operations and substitution. -/
structure HyperdoctrineMorphism
    (C : Cat.{u,v}) (H₁ H₂ : Hyperdoctrine C) where
  mapPred : {A : C.Obj} → H₁.Pred A → H₂.Pred A
  preserves_meet : ∀ {A : C.Obj} (φ ψ : H₁.Pred A),
    mapPred (H₁.meet φ ψ) = H₂.meet (mapPred φ) (mapPred ψ)
  preserves_join : ∀ {A : C.Obj} (φ ψ : H₁.Pred A),
    mapPred (H₁.join φ ψ) = H₂.join (mapPred φ) (mapPred ψ)
  preserves_imp : ∀ {A : C.Obj} (φ ψ : H₁.Pred A),
    mapPred (H₁.imp φ ψ) = H₂.imp (mapPred φ) (mapPred ψ)
  preserves_top : ∀ {A : C.Obj},
    mapPred (H₁.top A) = H₂.top A
  preserves_bot : ∀ {A : C.Obj},
    mapPred (H₁.bot A) = H₂.bot A
  preserves_subst : ∀ {A B : C.Obj} (f : C.Hom A B) (φ : H₁.Pred B),
    mapPred (H₁.subst f φ) = H₂.subst f (mapPred φ)

/-- The identity morphism of a hyperdoctrine. -/
def HyperdoctrineMorphism.id (H : Hyperdoctrine C) : HyperdoctrineMorphism C H H where
  mapPred φ := φ
  preserves_meet _ _ := rfl
  preserves_join _ _ := rfl
  preserves_imp _ _ := rfl
  preserves_top := rfl
  preserves_bot := rfl
  preserves_subst _ _ := rfl

/-- Composition of morphisms of hyperdoctrines. -/
def HyperdoctrineMorphism.comp {H₁ H₂ H₃ : Hyperdoctrine C}
    (F : HyperdoctrineMorphism C H₁ H₂) (G : HyperdoctrineMorphism C H₂ H₃) :
    HyperdoctrineMorphism C H₁ H₃ where
  mapPred φ := G.mapPred (F.mapPred φ)
  preserves_meet φ ψ := by rw [F.preserves_meet, G.preserves_meet]
  preserves_join φ ψ := by rw [F.preserves_join, G.preserves_join]
  preserves_imp φ ψ := by rw [F.preserves_imp, G.preserves_imp]
  preserves_top := by intro A; rw [F.preserves_top, G.preserves_top]
  preserves_bot := by intro A; rw [F.preserves_bot, G.preserves_bot]
  preserves_subst f φ := by rw [F.preserves_subst, G.preserves_subst]

/-- A morphism commutes with substitution into a conjunction, computed through the two
substitution laws. -/
noncomputable def hm_meet_subst_coherence {H₁ H₂ : Hyperdoctrine C}
    (HM : HyperdoctrineMorphism C H₁ H₂) {A B : C.Obj}
    (f : C.Hom A B) (φ ψ : H₁.Pred B) :
    Path (HM.mapPred (H₁.subst f (H₁.meet φ ψ)))
         (H₂.meet (H₂.subst f (HM.mapPred φ)) (H₂.subst f (HM.mapPred ψ))) :=
  Path.trans
    (Path.stepChain (HM.preserves_subst f (H₁.meet φ ψ)))
    (Path.trans
      (Path.congrArg (fun x => H₂.subst f x) (Path.stepChain (HM.preserves_meet φ ψ)))
      (subst_meet_path (H := H₂) f (HM.mapPred φ) (HM.mapPred ψ)))

/-! ## Presheaves -/

/-- A presheaf on C, as a contravariant functor to Type. -/
structure Presheaf (C : Cat.{u,v}) where
  obj : C.Obj → Type w
  map : {A B : C.Obj} → C.Hom A B → obj B → obj A
  map_id : ∀ {A : C.Obj} (x : obj A), map (C.id A) x = x
  map_comp : ∀ {A B D : C.Obj} (f : C.Hom A B) (g : C.Hom B D) (x : obj D),
    map (C.comp f g) x = map f (map g x)

/-- The representable presheaf `C.Hom - X`. -/
def Presheaf.representable (C : Cat.{u,v}) (X : C.Obj) : Presheaf C where
  obj A := C.Hom A X
  map f g := C.comp f g
  map_id g := C.comp_id_left g
  map_comp f g h := C.comp_assoc f g h

/-- A natural transformation between presheaves. -/
structure PresheafNT (C : Cat.{u,v}) (F G : Presheaf C) where
  component : (A : C.Obj) → F.obj A → G.obj A
  naturality : ∀ {A B : C.Obj} (f : C.Hom A B) (x : F.obj B),
    component A (F.map f x) = G.map f (component B x)

/-- The identity natural transformation. -/
def PresheafNT.id (F : Presheaf C) : PresheafNT C F F where
  component _ x := x
  naturality _ _ := rfl

/-- Composition of natural transformations. -/
def PresheafNT.comp {F G H : Presheaf C} (η : PresheafNT C F G) (θ : PresheafNT C G H) :
    PresheafNT C F H where
  component A x := θ.component A (η.component A x)
  naturality f x := by rw [η.naturality, θ.naturality]

end Advanced
end CategoricalLogic
end Path
end ComputationalPaths
