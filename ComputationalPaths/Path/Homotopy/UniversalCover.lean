/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.CoveringSpace
import ComputationalPaths.Path.Homotopy.FundamentalGroupoid
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Rewrite.TraceCollapse

/-!
# Universal Covering Space

This module formalizes the universal covering space construction using
computational paths.  The universal cover of a type `A` at a basepoint `a₀`
has fiber `PathRwQuot A a₀ b` (path-equivalence classes from `a₀` to `b`).
We define the total space and its deck transformations.

Lean's equality is proof irrelevant, so `PathRwQuot A a₀ b` has at most one element, and it has one
exactly if `a₀ = b`. The total space is therefore a single point for every `A`, its deck group is
trivial, and the projection covers only the basepoint. The construction can't show a nontrivial
`π₁`; the synthetic quotients of loop expressions in `CompPath` are for that.

## Key Results

- `UnivCoverFiber`: the fiber family of the universal cover
- `UnivTotal`, `univBase`: the total space and its basepoint
- `univCoverFiber_nonempty_iff`: the fiber over `b` is inhabited exactly if `a₀ = b`
- `univTotal_subsingleton`: the total space is a point
- `univProj_surjective_iff`: the projection is onto exactly if `A` is a point
- `deck_unique`: the only deck transformation is the identity
- `deckId`, `deckComp_assoc`: deck transformation group structure
- `loopOfDeck`: the fiber element of a deck transformation

## References

- HoTT Book, Chapter 8.4 (universal cover of the circle)
- Brown, "Topology and Groupoids"
-/

namespace ComputationalPaths
namespace Path
namespace UniversalCover

open CoveringSpace

universe u

variable {A : Type u}

/-! ## The universal cover family -/

/-- The fiber of the universal cover at `a₀` over `b` is the set of
path-equivalence classes from `a₀` to `b` in the fundamental groupoid. -/
noncomputable def UnivCoverFiber (a₀ : A) (b : A) : Type u :=
  FundamentalGroupoid.Hom A a₀ b

/-! ## Total space -/

/-- The total space of the universal cover. -/
noncomputable def UnivTotal (a₀ : A) : Type u :=
  (b : A) × UnivCoverFiber a₀ b

/-- The projection from universal cover total space to base. -/
noncomputable def univProj (a₀ : A) : UnivTotal a₀ → A := Sigma.fst

/-- The canonical basepoint in the total space: `(a₀, refl)`. -/
noncomputable def univBase (a₀ : A) : UnivTotal a₀ :=
  ⟨a₀, FundamentalGroupoid.id' A a₀⟩

/-! ## Projection properties -/

/-- The projection of the basepoint is `a₀`. -/
@[simp] theorem univProj_base (a₀ : A) :
    univProj a₀ (univBase a₀) = a₀ := rfl

/-- The fiber element at the basepoint is the identity morphism. -/
@[simp] theorem univBase_fiber (a₀ : A) :
    (univBase a₀).2 = FundamentalGroupoid.id' A a₀ := rfl

/-! ## The total space is a point -/

/-- The fiber over `b` is inhabited exactly if `b` is the basepoint. -/
theorem univCoverFiber_nonempty_iff (a₀ b : A) :
    Nonempty (UnivCoverFiber a₀ b) ↔ a₀ = b :=
  ⟨fun ⟨x⟩ => PathRwQuot.toEq (A := A) x, fun h => ⟨h ▸ FundamentalGroupoid.id' A a₀⟩⟩

/-- A fiber has at most one element. -/
theorem univCoverFiber_subsingleton (a₀ b : A) : Subsingleton (UnivCoverFiber a₀ b) := by
  refine ⟨fun x y => ?_⟩
  refine Quot.inductionOn x fun p => ?_
  refine Quot.inductionOn y fun q => ?_
  exact Quot.sound (QuotientPathInduction.rweq_total p q)

/-- The total space has one element. -/
theorem univTotal_subsingleton (a₀ : A) : Subsingleton (UnivTotal a₀) := by
  refine ⟨?_⟩
  rintro ⟨b, x⟩ ⟨c, y⟩
  have hb : a₀ = b := (univCoverFiber_nonempty_iff a₀ b).1 ⟨x⟩
  have hc : a₀ = c := (univCoverFiber_nonempty_iff a₀ c).1 ⟨y⟩
  subst hb
  subst hc
  haveI := univCoverFiber_subsingleton a₀ a₀
  rw [Subsingleton.elim x y]

/-- Every point of the total space is joined to the basepoint. -/
noncomputable def univTotalPath (a₀ : A) (x : UnivTotal a₀) : Path (univBase a₀) x :=
  Path.stepChain ((univTotal_subsingleton a₀).elim _ _)

/-- The projection is onto exactly if the basepoint is the only point. -/
theorem univProj_surjective_iff (a₀ : A) :
    Function.Surjective (univProj a₀) ↔ ∀ b, a₀ = b := by
  constructor
  · intro h b
    obtain ⟨⟨_, x⟩, rfl⟩ := h b
    exact (univCoverFiber_nonempty_iff a₀ _).1 ⟨x⟩
  · intro h b
    obtain ⟨x⟩ := (univCoverFiber_nonempty_iff a₀ b).2 (h b)
    exact ⟨⟨b, x⟩, rfl⟩

/-- Over `Bool` the projection misses a point. -/
theorem univProj_bool_not_surjective : ¬ Function.Surjective (univProj true) := fun h =>
  Bool.noConfusion ((univProj_surjective_iff true).1 h false)

/-! ## Deck transformations -/

/-- The identity deck transformation on the universal cover. -/
noncomputable def deckId (a₀ : A) :
    CoveringSpace.DeckTransformation (UnivCoverFiber a₀) :=
  CoveringSpace.DeckTransformation.id

/-- Deck composition is associative. -/
theorem deckComp_assoc (a₀ : A)
    (d₁ d₂ d₃ : CoveringSpace.DeckTransformation (UnivCoverFiber a₀)) :
    CoveringSpace.DeckTransformation.comp
      (CoveringSpace.DeckTransformation.comp d₁ d₂) d₃ =
    CoveringSpace.DeckTransformation.comp d₁
      (CoveringSpace.DeckTransformation.comp d₂ d₃) :=
  CoveringSpace.DeckTransformation.comp_assoc d₁ d₂ d₃

/-- The identity deck transformation is a left identity for composition. -/
@[simp] theorem deckId_comp (a₀ : A)
    (d : CoveringSpace.DeckTransformation (UnivCoverFiber a₀)) :
    CoveringSpace.DeckTransformation.comp (deckId a₀) d = d :=
  CoveringSpace.DeckTransformation.id_comp d

/-- The identity deck transformation is a right identity for composition. -/
@[simp] theorem deckComp_id (a₀ : A)
    (d : CoveringSpace.DeckTransformation (UnivCoverFiber a₀)) :
    CoveringSpace.DeckTransformation.comp d (deckId a₀) = d :=
  CoveringSpace.DeckTransformation.comp_id d

/-! ## The fiber element of a deck transformation -/

/-- A deck transformation on the universal cover evaluates at the
basepoint to give a fiber element, which is an element of π₁. -/
noncomputable def loopOfDeck (a₀ : A)
    (d : CoveringSpace.DeckTransformation (UnivCoverFiber a₀)) :
    UnivCoverFiber a₀ (univProj a₀ (d.toFun (univBase a₀))) :=
  (d.toFun (univBase a₀)).2

/-- The fiber element of the identity deck transformation is the
identity morphism in the fundamental groupoid. -/
theorem loopOfDeck_id_eq (a₀ : A) :
    loopOfDeck a₀ (deckId a₀) = FundamentalGroupoid.id' A a₀ := rfl

/-- The identity is the only deck transformation, for every `A`. -/
theorem deck_unique (a₀ : A) (d : CoveringSpace.DeckTransformation (UnivCoverFiber a₀)) :
    d = deckId a₀ := by
  haveI : Subsingleton (TotalSpace (UnivCoverFiber a₀)) := univTotal_subsingleton a₀
  have h₁ : d.toFun = (deckId a₀).toFun := funext fun _ => Subsingleton.elim _ _
  have h₂ : d.inv = (deckId a₀).inv := funext fun _ => Subsingleton.elim _ _
  cases d
  cases h₁
  cases h₂
  rfl

end UniversalCover

end Path
end ComputationalPaths
