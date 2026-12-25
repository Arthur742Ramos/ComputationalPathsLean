/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Fin.Basic

/-!
# Model Categories: Lifting, Factorization and Reedy Categories

This module formalizes two parts of the theory of model categories where the
axioms can be tested. The first is a weak factorization system: injections and
surjections of types, with lifts and factorizations as computational paths. The
second is the Reedy structure of the simplex category: a monotone map is, in one
way, a surjection followed by an injection. Model structures on paths are in
`ComputationalPaths.Path.ModelCategory`.

## Key Results

- `Lift`, `HasLift`: the lifting property of two functions
- `injective_lifts`: injections lift against surjections
- `injective_iff_lifts`, `surjective_iff_lifts`: each class consists of the
  functions with the lifting property for the other
- `factorization`: every function is an injection followed by a surjection
- `injectiveSurjective`: the two classes form a `WeakFactorizationSystem`
- `retract_injective`: injections are closed under retracts
- `no_lift`: a square without a lift
- `quillenAdj_bool_unit`: no Quillen adjunction relates types with one and two points
- `reedy_factorization`, `reedy_unique`: the Reedy factorization
- `direct_raises`: a strictly monotone map that is not the identity raises the degree
- `inverse_lowers`: a monotone surjection that is not the identity lowers it
- `exchange_not_direct`: an injection that is not monotone can keep the degree

## References

- Quillen, *Homotopical Algebra*
- Hovey, *Model Categories*
- Hirschhorn, *Model Categories and Their Localizations*
-/

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace ModelCategories

universe u

/-! ## Lifting -/

section Lifting

variable {A B X Y : Type u}

/-- A lift in the square of `i : A → B`, `p : X → Y`, `f : A → X` and `g : B → Y`. -/
structure Lift (i : A → B) (p : X → Y) (f : A → X) (g : B → Y) where
  /-- The diagonal. -/
  lift : B → X
  /-- The upper triangle commutes. -/
  upper : ∀ a, Path (lift (i a)) (f a)
  /-- The lower triangle commutes. -/
  lower : ∀ b, Path (p (lift b)) (g b)

/-- Every commutative square of `i` and `p` has a lift. -/
def HasLift (i : A → B) (p : X → Y) : Prop :=
  ∀ (f : A → X) (g : B → Y), (∀ a, p (f a) = g (i a)) → Nonempty (Lift i p f g)

/-- Injections have the left lifting property for surjections. -/
theorem injective_lifts {i : A → B} {p : X → Y} (hi : Function.Injective i)
    (hp : Function.Surjective p) : HasLift i p := by
  intro f g h
  have key : ∀ b, ∃ x, p x = g b ∧ ∀ a, i a = b → x = f a := by
    intro b
    by_cases hb : ∃ a, i a = b
    · obtain ⟨a, rfl⟩ := hb
      exact ⟨f a, h a, fun a' e => by rw [hi e]⟩
    · obtain ⟨x, hx⟩ := hp (g b)
      exact ⟨x, hx, fun a e => absurd ⟨a, e⟩ hb⟩
  exact ⟨⟨fun b => (key b).choose, fun a => Path.stepChain ((key (i a)).choose_spec.2 a rfl),
    fun b => Path.stepChain (key b).choose_spec.1⟩⟩

/-- A function that has the left lifting property for all surjections is injective. -/
theorem injective_iff_lifts (i : A → B) :
    Function.Injective i ↔
      ∀ (X Y : Type u) (p : X → Y), Function.Surjective p → HasLift i p := by
  refine ⟨fun hi _ _ _ hp => injective_lifts hi hp, fun h a a' e => ?_⟩
  have hp : Function.Surjective (fun _ : A => PUnit.unit.{u + 1}) := fun _ => ⟨a, rfl⟩
  obtain ⟨l⟩ := h A PUnit _ hp _root_.id (fun _ => PUnit.unit) (fun _ => rfl)
  exact (l.upper a).toEq.symm.trans ((_root_.congrArg l.lift e).trans (l.upper a').toEq)

/-- A function that has the right lifting property for all injections is surjective. -/
theorem surjective_iff_lifts (p : X → Y) :
    Function.Surjective p ↔
      ∀ (A B : Type u) (i : A → B), Function.Injective i → HasLift i p := by
  refine ⟨fun hp _ _ _ hi => injective_lifts hi hp, fun h y => ?_⟩
  obtain ⟨l⟩ := h PEmpty PUnit (fun a => a.elim) (fun a => a.elim) (fun a => a.elim)
    (fun _ => y) (fun a => a.elim)
  exact ⟨l.lift PUnit.unit, (l.lower PUnit.unit).toEq⟩

/-- Every function is an injection followed by a surjection. -/
theorem factorization (f : A → B) :
    ∃ (i : A → A ⊕ B) (p : A ⊕ B → B), Function.Injective i ∧ Function.Surjective p ∧
      Nonempty (∀ a, Path (p (i a)) (f a)) :=
  ⟨Sum.inl, Sum.elim f _root_.id, Sum.inl_injective, fun b => ⟨Sum.inr b, rfl⟩,
    ⟨fun _ => Path.refl _⟩⟩

/-- A weak factorization system on types: two classes of functions, each the class of the
functions with the lifting property for the other, such that every function factors. -/
structure WeakFactorizationSystem where
  /-- The left class. -/
  left : {A B : Type u} → (A → B) → Prop
  /-- The right class. -/
  right : {A B : Type u} → (A → B) → Prop
  /-- The left class consists of the functions that lift against the right class. -/
  left_iff : ∀ {A B : Type u} (i : A → B),
    left i ↔ ∀ (X Y : Type u) (p : X → Y), right p → HasLift i p
  /-- The right class consists of the functions that the left class lifts against. -/
  right_iff : ∀ {X Y : Type u} (p : X → Y),
    right p ↔ ∀ (A B : Type u) (i : A → B), left i → HasLift i p
  /-- Every function is one of the left class followed by one of the right class. -/
  factor : ∀ {A B : Type u} (f : A → B), ∃ (M : Type u) (i : A → M) (p : M → B),
    left i ∧ right p ∧ Nonempty (∀ a, Path (p (i a)) (f a))

/-- Injections and surjections form a weak factorization system on types. -/
def injectiveSurjective : WeakFactorizationSystem.{u} where
  left := Function.Injective
  right := Function.Surjective
  left_iff := fun i => injective_iff_lifts i
  right_iff := fun p => surjective_iff_lifts p
  factor := fun {A B} f => ⟨A ⊕ B, factorization f⟩

/-- A retract of an injection is an injection. -/
theorem retract_injective {i : A → B} {j : X → Y} (hj : Function.Injective j) (s : A → X)
    (r : X → A) (s' : B → Y) (hr : ∀ a, r (s a) = a) (hs : ∀ a, j (s a) = s' (i a)) :
    Function.Injective i := by
  intro a a' e
  have h : s a = s a' := hj (by rw [hs, hs, e])
  rw [← hr a, h, hr]

/-- The function from two points to one has no lift against itself. -/
theorem no_lift : ¬ HasLift (fun _ : Bool => ()) (fun _ : Bool => ()) := by
  intro h
  obtain ⟨l⟩ := h _root_.id (fun _ => ()) (fun _ => rfl)
  exact Bool.noConfusion ((l.upper true).toEq.symm.trans (l.upper false).toEq)

end Lifting

/-! ## Quillen adjunctions between types -/

/-- The data of a Quillen adjunction between two types with their paths as maps, for the
trivial model structures of `ComputationalPaths.Path.ModelCategory`.  There every path
belongs to every class, so no condition on the classes is needed.  The unit and the counit
are paths, so `L` and `R` are inverse to each other on points. -/
structure QuillenAdjData (A B : Type u) where
  /-- The left adjoint. -/
  L : A → B
  /-- The right adjoint. -/
  R : B → A
  /-- The unit. -/
  unit : (a : A) → Path a (R (L a))
  /-- The counit. -/
  counit : (b : B) → Path (L (R b)) b

/-- There is no such adjunction between types with different numbers of points. -/
theorem quillenAdj_bool_unit : IsEmpty (QuillenAdjData Bool Unit) :=
  ⟨fun Q => absurd ((Q.unit true).toEq.trans (Q.unit false).toEq.symm) (by decide)⟩

/-! ## The simplex category as a Reedy category -/

section Reedy

variable {m n : Nat}

/-- Every monotone map between finite ordinals is a monotone surjection followed by a strictly
monotone injection. -/
theorem reedy_factorization (f : Fin m → Fin n) (hf : Monotone f) :
    ∃ (k : Nat) (p : Fin m → Fin k) (i : Fin k → Fin n), Monotone p ∧ Function.Surjective p ∧
      StrictMono i ∧ Nonempty (∀ a, Path (i (p a)) (f a)) := by
  let s := Finset.univ.image f
  let e := s.orderIsoOfFin rfl
  have hs : ∀ a, f a ∈ s := fun a => Finset.mem_image_of_mem f (Finset.mem_univ a)
  refine ⟨s.card, fun a => e.symm ⟨f a, hs a⟩, fun c => (e c).1, ?_, ?_, ?_, ⟨fun a => ?_⟩⟩
  · intro a b h
    exact e.symm.monotone (hf h)
  · intro c
    obtain ⟨a, _, ha⟩ := Finset.mem_image.1 (e c).2
    exact ⟨a, by
      show e.symm ⟨f a, hs a⟩ = c
      rw [OrderIso.symm_apply_eq]
      exact Subtype.ext ha⟩
  · intro c d h
    exact e.strictMono h
  · exact Path.stepChain (_root_.congrArg Subtype.val (e.apply_symm_apply ⟨f a, hs a⟩))

/-- The number of elements in the middle is the number of values. -/
theorem reedy_card {k : Nat} (f : Fin m → Fin n) (p : Fin m → Fin k) (i : Fin k → Fin n)
    (hp : Function.Surjective p) (hi : StrictMono i) (h : ∀ a, i (p a) = f a) :
    Finset.univ.image i = Finset.univ.image f ∧ (Finset.univ.image f).card = k := by
  have h1 : Finset.univ.image i = Finset.univ.image f := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, rfl⟩
      obtain ⟨a, rfl⟩ := hp c
      exact ⟨a, (h a).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨p a, h a⟩
  refine ⟨h1, ?_⟩
  rw [← h1, Finset.card_image_of_injective _ hi.injective, Finset.card_univ, Fintype.card_fin]

/-- The factorization is unique. -/
theorem reedy_unique {k k' : Nat} (f : Fin m → Fin n) (p : Fin m → Fin k) (i : Fin k → Fin n)
    (p' : Fin m → Fin k') (i' : Fin k' → Fin n) (hp : Function.Surjective p) (hi : StrictMono i)
    (hp' : Function.Surjective p') (hi' : StrictMono i') (h : ∀ a, i (p a) = f a)
    (h' : ∀ a, i' (p' a) = f a) :
    ∃ e : k = k', (∀ a, Fin.cast e (p a) = p' a) ∧ ∀ c, i' (Fin.cast e c) = i c := by
  obtain ⟨h1, h2⟩ := reedy_card f p i hp hi h
  obtain ⟨h1', h2'⟩ := reedy_card f p' i' hp' hi' h'
  obtain rfl : k = k' := h2.symm.trans h2'
  have e : i = i' := by
    rw [Finset.orderEmbOfFin_unique h2 (f := i)
        (fun c => h1 ▸ Finset.mem_image_of_mem i (Finset.mem_univ c)) hi,
      Finset.orderEmbOfFin_unique h2 (f := i')
        (fun c => h1' ▸ Finset.mem_image_of_mem i' (Finset.mem_univ c)) hi']
  subst e
  exact ⟨rfl, fun a => hi.injective ((h a).trans (h' a).symm), fun _ => rfl⟩

/-- A strictly monotone map raises the degree, unless the degrees are equal and it is the
identity. -/
theorem direct_raises (i : Fin m → Fin n) (hi : StrictMono i) :
    m < n ∨ ∃ e : m = n, ∀ a, i a = Fin.cast e a := by
  have h : m ≤ n := by
    simpa using Fintype.card_le_of_injective i hi.injective
  rcases Nat.lt_or_eq_of_le h with h1 | rfl
  · exact Or.inl h1
  · have hs : Function.Surjective i := Finite.surjective_of_injective hi.injective
    obtain ⟨_, _, h2⟩ := reedy_unique i _root_.id i i _root_.id Function.surjective_id hi hs
      strictMono_id (fun _ => rfl) (fun _ => rfl)
    exact Or.inr ⟨rfl, fun a => (h2 a).symm⟩

/-- A monotone surjection lowers it, unless it is the identity. -/
theorem inverse_lowers (p : Fin m → Fin n) (hm : Monotone p) (hp : Function.Surjective p) :
    n < m ∨ ∃ e : m = n, ∀ a, p a = Fin.cast e a := by
  have h : n ≤ m := by
    simpa using Fintype.card_le_of_surjective p hp
  rcases Nat.lt_or_eq_of_le h with h1 | rfl
  · exact Or.inl h1
  · have hs : Function.Injective p := Finite.injective_iff_surjective.2 hp
    rcases direct_raises p (hm.strictMono_of_injective hs) with h1 | h1
    · omega
    · exact Or.inr h1

/-- Monotonicity is needed: the exchange of two points is an injection that keeps the degree and
is not the identity. -/
theorem exchange_not_direct :
    ∃ i : Fin 2 → Fin 2, Function.Injective i ∧ ¬ StrictMono i ∧ i ≠ _root_.id := by
  refine ⟨Fin.rev, Fin.rev_injective, fun h => ?_, fun h => ?_⟩
  · exact absurd (h (show (0 : Fin 2) < 1 by decide)) (by decide)
  · exact absurd (congrFun h 0) (by decide)

end Reedy

end ModelCategories
end Algebra
end Path
end ComputationalPaths
