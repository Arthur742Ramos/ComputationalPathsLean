/-
# Exact Sequence of a Fibration at the π₁ Level

This module extends `Fibration.lean` with properties of the sequence
π₁(F) → π₁(E) → π₁(B) → F of a type family P over B, with F = P b.

## Key Results

- `connectingMap_trans`: ∂ is compatible with the action of loops on the fiber.
  It lands in the fiber, which is a set with an action of π₁(B) and not a group, so it
  is not a homomorphism.
- `exact_at_totalSpace_iff`, `exact_at_base_iff`: exactness (image = kernel) at π₁(E)
  and π₁(B).  `exact_at_totalSpace` and `exact_at_base` are the halves im ⊆ ker.
- `connectingMap_natural`: ∂ is natural for maps of fibrations.

`π₁(A, a)` has one element for every type (`PiOne.eq_id`), so the two exactness
statements hold for every fibration for a cheap reason as well.  The sequence above π₁
is not here.

## References

- HoTT Book, Chapter 8.4
- May, "A Concise Course in Algebraic Topology", Chapter 9
-/

import ComputationalPaths.Path.Homotopy.Fibration
import Batteries.Tactic.Alias

namespace ComputationalPaths.Path
namespace LongExactSequence

open Fibration HigherHomotopy

universe u

variable {A : Type u} {B : Type u} {E : Type u}

/-! ## Properties of the connecting map -/

/-- The connecting map sends the identity loop to the basepoint. -/
theorem connectingMap_refl {P : B → Type u} (b : B) (x₀ : P b) :
    connectingMap₁ b x₀ (Path.refl b) = x₀ :=
  connectingMap₁_refl b x₀

/-- The connecting map turns composition of loops into the action on the fiber:
`∂(l₁ · l₂)` is `∂(l₁)` moved along `l₂`.  This is not a homomorphism property, because
the fiber is not a group. -/
theorem connectingMap_trans {P : B → Type u} (b : B) (x₀ : P b)
    (l₁ l₂ : LoopSpace B b) :
    connectingMap₁ b x₀ (Path.trans l₁ l₂) =
    connectingMap₁ b (connectingMap₁ b x₀ l₁) l₂ :=
  connectingMap₁_trans b x₀ l₁ l₂

/-- The connecting map on π₁ sends the identity class to x₀, so it is a map of pointed
sets. -/
theorem connectingMapPi1_refl {P : B → Type u} (b : B) (x₀ : P b) :
    connectingMapPi1 b x₀ (Quot.mk _ (Path.refl b)) = x₀ :=
  connectingMap_refl b x₀

/-! ## Exactness Properties -/

/-- Half of exactness at π₁(E): the composite proj_* ∘ incl_* is trivial, so
im(incl_*) ⊆ ker(proj_*).  See `exact_at_totalSpace_iff` for both halves. -/
theorem exact_at_totalSpace {P : B → Type u} (b : B) (x₀ : P b) :
    ∀ α : π₁(P b, x₀),
      inducedPi1Map Total.proj ⟨b, x₀⟩
        (inducedPi1Map (fun x => (⟨b, x⟩ : Total P)) x₀ α) =
      Quot.mk _ (Path.refl b) := by
  intro α
  induction α using Quot.ind with
  | _ l =>
    simp only [inducedPi1Map, inducedLoopMap]
    apply Quot.sound
    -- congrArg (Total.proj ∘ (⟨b, ·⟩)) l ≈ refl b
    -- since Total.proj ∘ (fun x => ⟨b, x⟩) = fun _ => b
    apply rweqProp_of_rweq
    apply rweq_trans (rweq_symm (rweq_of_eq (Path.congrArg_comp Total.proj (fun x => ⟨b, x⟩) l)))
    exact rweq_congrArg_const b l

/-- Half of exactness at π₁(B): the composite ∂ ∘ proj_* is trivial, so
im(proj_*) ⊆ ker(∂).  See `exact_at_base_iff` for both halves. -/
theorem exact_at_base {P : B → Type u} (b : B) (x₀ : P b) :
    ∀ β : π₁(Total P, ⟨b, x₀⟩),
      connectingMapPi1 b x₀ (inducedPi1Map Total.proj ⟨b, x₀⟩ β) = x₀ := by
  intro β
  induction β using Quot.ind with
  | _ l =>
    simp only [connectingMapPi1, inducedPi1Map, inducedLoopMap, connectingMap₁]
    exact (sigmaSnd l).toEq

/-- **Exactness at π₁(E)**: im(incl_*) = ker(proj_*). -/
theorem exact_at_totalSpace_iff {P : B → Type u} (b : B) (x₀ : P b)
    (β : π₁(Total P, ⟨b, x₀⟩)) :
    inducedPi1Map Total.proj ⟨b, x₀⟩ β = Quot.mk _ (Path.refl b) ↔
      ∃ α, inducedPi1Map (fun x => (⟨b, x⟩ : Total P)) x₀ α = β := by
  constructor
  · exact (longExactSequence b x₀).ker_sub_im_E β
  · rintro ⟨α, rfl⟩
    exact exact_at_totalSpace b x₀ α

/-- **Exactness at π₁(B)**: im(proj_*) = ker(∂).  A loop in the base lifts to a loop at
`(b, x₀)` exactly when it fixes `x₀`. -/
theorem exact_at_base_iff {P : B → Type u} (b : B) (x₀ : P b) (γ : π₁(B, b)) :
    connectingMapPi1 b x₀ γ = x₀ ↔ ∃ β, inducedPi1Map Total.proj ⟨b, x₀⟩ β = γ := by
  constructor
  · exact (longExactSequence b x₀).ker_sub_im_B γ
  · rintro ⟨β, rfl⟩
    exact exact_at_base b x₀ β

/-! ## Naturality -/

/-- **Naturality of ∂.**  Let `f : A → B`, and let `φ` map the fiber of `P` over `a` to
the fiber of `Q` over `f a`.  Then `φ` carries the connecting map of `P` to that of `Q`. -/
theorem connectingMap_natural {P : A → Type u} {Q : B → Type u} (f : A → B)
    (φ : ∀ a, P a → Q (f a)) (a : A) (x₀ : P a) (l : LoopSpace A a) :
    φ a (connectingMap₁ a x₀ l) =
      connectingMap₁ (P := Q) (f a) (φ a x₀) (Path.congrArg f l) := by
  suffices h : ∀ (c : A) (p : Path a c),
      φ c (Path.transport p x₀) = Path.transport (D := Q) (Path.congrArg f p) (φ a x₀) from
    h a l
  intro c p
  obtain ⟨s, h⟩ := p
  cases h
  rfl

/-- Naturality of ∂ on π₁. -/
theorem connectingMapPi1_natural {P : A → Type u} {Q : B → Type u} (f : A → B)
    (φ : ∀ a, P a → Q (f a)) (a : A) (x₀ : P a) (α : π₁(A, a)) :
    φ a (connectingMapPi1 a x₀ α) =
      connectingMapPi1 (P := Q) (f a) (φ a x₀) (inducedPi1Map f a α) := by
  induction α using Quot.ind with
  | _ l => exact connectingMap_natural f φ a x₀ l

/-- The induced map on π₁ is functorial (id). -/
theorem inducedPi1_id (a : A) :
    inducedPi1Map (id : A → A) a = id :=
  inducedPi1Map_id a

/-- The induced map on π₁ is functorial (composition). -/
theorem inducedPi1_comp (f : A → B) (g : B → E) (a : A) :
    inducedPi1Map (g ∘ f) a = inducedPi1Map g (f a) ∘ inducedPi1Map f a :=
  inducedPi1Map_comp f g a

/-! ## Fiber Sequence Exactness -/

/-- The canonical fiber sequence is exact (re-export from Fibration). -/
noncomputable def canonicalSeq_exact {P : B → Type u} (b : B) (x₀ : P b) :
    IsExactAt (canonicalFiberSeq b x₀) :=
  canonicalFiberSeq_exact b x₀

/-- The inclusion maps fiber elements to the total space over the basepoint. -/
noncomputable def fiber_incl_proj {P : B → Type u} (b : B) (x₀ : P b) (f : P b) :
    Path ( (canonicalFiberSeq b x₀).proj ((canonicalFiberSeq b x₀).incl f)) b :=
  (canonicalFiberSeq b x₀).proj_incl f

/-! ## Exactness at the Fiber Level -/

/-- The image of the connecting map consists of the elements reachable from `x₀` by
    transport along loops in the base.  This unfolds the definition of
    `connectingMap₁`. -/
theorem connectingMap_characterization {P : B → Type u} (b : B) (x₀ : P b)
    (y : P b) :
    (∃ l : LoopSpace B b, connectingMap₁ b x₀ l = y) ↔
    (∃ l : LoopSpace B b, Path.transport l x₀ = y) := by
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨l, hl⟩
  · rintro ⟨l, hl⟩
    exact ⟨l, hl⟩

/-- For simply connected base, the connecting map is trivial. -/
noncomputable def connectingMap_trivial_of_simply_connected {P : B → Type u} (b : B) (x₀ : P b)
    (hsc : ∀ l : LoopSpace B b, RwEq l (Path.refl b)) :
    ∀ l : LoopSpace B b, connectingMap₁ b x₀ l = x₀ := by
  intro l
  have h := connectingMap₁_respects_rweq b x₀ (hsc l)
  rw [h]
  exact connectingMap_refl b x₀

/-! ## Summary

The exact sequence for a fibration P : B → Type at basepoint b with x₀ : P b:

  π₁(P b, x₀) →[incl_*] π₁(Σ P, ⟨b, x₀⟩) →[proj_*] π₁(B, b) →[∂] P b

satisfies:
1. **Exactness at π₁(Σ P)**: im(incl_*) = ker(proj_*)
2. **Exactness at π₁(B)**: im(proj_*) = ker(∂)
3. **Action on the fiber**: ∂(l₁ · l₂) = transport_{l₂}(∂(l₁))
4. **Naturality**: ∂ commutes with maps of fibrations
-/

/-! ## Former names

`connectingHomomorphism` repeated the definition of `Fibration.connectingMapPi1`.  Its
values lie in the fiber, which is not a group. -/

@[deprecated Fibration.connectingMapPi1 (since := "2026-12-23"), reducible]
alias connectingHomomorphism := Fibration.connectingMapPi1
@[deprecated connectingMapPi1_refl (since := "2026-12-23")]
alias connectingHomomorphism_id := connectingMapPi1_refl

end LongExactSequence
end Path
end ComputationalPaths
