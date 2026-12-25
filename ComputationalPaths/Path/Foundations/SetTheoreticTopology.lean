/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Data.Countable.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Equiv.List

/-!
# Set-Theoretic Topology

The combinatorics of forcing: conditions, antichains, dense sets and generic
filters. The main result is the lemma of Rasiowa and Sikorski: some filter meets
countably many given dense sets. For Cohen's conditions, the finite binary
sequences, such a filter gives a binary sequence that differs from countably many
given ones. Forcing extensions, forcing axioms and independence results are not
formalized.

## Key Results

- `ForcingNotion`, `Compatible`, `IsAntichain`, `Dense`, `GenericFilter`
- `rasiowa_sikorski`: a filter that meets countably many dense sets
- `CohenForcing`: finite binary sequences
- `cohen_compatible_iff`: two of them are compatible if one extends the other
- `cohen_ccc`, `fan_not_ccc`: every antichain is countable; an example where not
- `genericReal`, `generic_real_new`: the generic sequence, which is not in a given list
- `not_dense_short`: a set that is not dense

## References

- Kunen, "Set Theory: An Introduction to Independence Proofs"
- Jech, "Set Theory"
-/

namespace ComputationalPaths
namespace Path
namespace Foundations
namespace SetTheoreticTopology

universe u

/-! ## Forcing notions -/

/-- A forcing notion: a preorder with a greatest element.  Smaller conditions say more. -/
structure ForcingNotion where
  /-- The conditions. -/
  carrier : Type u
  /-- The order. -/
  le : carrier → carrier → Prop
  /-- The greatest element. -/
  one : carrier
  /-- The order is reflexive. -/
  refl : ∀ p, le p p
  /-- The order is transitive. -/
  trans : ∀ {p q r}, le p q → le q r → le p r
  /-- The greatest element is above every condition. -/
  le_one : ∀ p, le p one

/-- Two conditions are compatible if some condition is below both. -/
def Compatible (P : ForcingNotion.{u}) (p q : P.carrier) : Prop :=
  ∃ r, P.le r p ∧ P.le r q

/-- An antichain: a set in which different conditions are incompatible. -/
def IsAntichain (P : ForcingNotion.{u}) (A : Set P.carrier) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ Compatible P p q

/-- The countable chain condition: every antichain is countable. -/
def CCC (P : ForcingNotion.{u}) : Prop := ∀ A, IsAntichain P A → A.Countable

/-- A dense set: every condition has a condition of the set below it. -/
def Dense (P : ForcingNotion.{u}) (D : Set P.carrier) : Prop :=
  ∀ p, ∃ q ∈ D, P.le q p

/-- A filter that meets the dense sets of a family. -/
structure GenericFilter (P : ForcingNotion.{u}) (D : Nat → Set P.carrier) where
  /-- The conditions of the filter. -/
  filter : Set P.carrier
  /-- It has the greatest element. -/
  one_mem : P.one ∈ filter
  /-- Two conditions have a condition of the filter below them. -/
  directed : ∀ p q, p ∈ filter → q ∈ filter → ∃ r ∈ filter, P.le r p ∧ P.le r q
  /-- It is closed upwards. -/
  upward : ∀ p q, p ∈ filter → P.le p q → q ∈ filter
  /-- It meets every set of the family. -/
  meets : ∀ n, ∃ p ∈ filter, p ∈ D n

/-- The lemma of Rasiowa and Sikorski: for countably many dense sets there is a filter that
meets all of them, and it can be chosen to have a given condition. -/
theorem rasiowa_sikorski (P : ForcingNotion.{u}) (D : Nat → Set P.carrier)
    (hD : ∀ n, Dense P (D n)) (p₀ : P.carrier) :
    ∃ G : GenericFilter P D, p₀ ∈ G.filter := by
  choose next hn hle using hD
  let c : Nat → P.carrier := fun n => Nat.rec p₀ (fun n p => next n p) n
  have step : ∀ n, P.le (c (n + 1)) (c n) := fun n => hle n (c n)
  have mono : ∀ m n, P.le (c (m + n)) (c m) := by
    intro m n
    induction n with
    | zero => exact P.refl _
    | succ n ih => exact P.trans (step (m + n)) ih
  refine ⟨⟨{ p | ∃ n, P.le (c n) p }, ⟨0, P.le_one _⟩, ?_, ?_, ?_⟩, ⟨0, P.refl _⟩⟩
  · rintro p q ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨c (m + n), ⟨m + n, P.refl _⟩, P.trans (mono m n) hm, ?_⟩
    rw [Nat.add_comm m n]
    exact P.trans (mono n m) hn
  · rintro p q ⟨n, hn⟩ h
    exact ⟨n, P.trans hn h⟩
  · intro n
    exact ⟨c (n + 1), ⟨n + 1, P.refl _⟩, hn n (c n)⟩

/-! ## Cohen's conditions -/

/-- Cohen's forcing notion: the finite binary sequences, where a longer sequence is smaller. -/
def CohenForcing : ForcingNotion.{0} where
  carrier := List Bool
  le := fun p q => q <+: p
  one := []
  refl := fun p => List.prefix_refl p
  trans := fun h h' => h'.trans h
  le_one := fun _ => List.nil_prefix

/-- Two sequences are compatible exactly if one extends the other. -/
theorem cohen_compatible_iff (p q : List Bool) :
    Compatible CohenForcing p q ↔ p <+: q ∨ q <+: p :=
  ⟨fun ⟨_, h, h'⟩ => List.prefix_or_prefix_of_prefix h h',
    fun h => h.elim (fun h => ⟨q, h, List.prefix_refl q⟩) (fun h => ⟨p, List.prefix_refl p, h⟩)⟩

/-- The sequences of length two are an antichain, and those of length at most one aren't. -/
theorem cohen_antichain_examples :
    IsAntichain CohenForcing { p : List Bool | p.length = 2 } ∧
      ¬ IsAntichain CohenForcing { p : List Bool | p.length ≤ 1 } := by
  refine ⟨fun p hp q hq hne h => ?_, fun h => ?_⟩
  · have hp' : p.length = 2 := hp
    have hq' : q.length = 2 := hq
    rcases (cohen_compatible_iff p q).1 h with h | h
    · exact hne (h.eq_of_length (hp'.trans hq'.symm))
    · exact hne (h.eq_of_length (hq'.trans hp'.symm)).symm
  · exact h [] (show 0 ≤ 1 by decide) [true] (show 1 ≤ 1 by decide) (fun e => by simp at e)
      ((cohen_compatible_iff _ _).2 (Or.inl List.nil_prefix))

/-- Cohen's forcing notion has the countable chain condition. -/
theorem cohen_ccc : CCC CohenForcing := fun A _ => by
  have h : Countable (List Bool) := inferInstance
  exact @Set.to_countable (List Bool) A (Subtype.countable)

/-- The forcing notion of all infinite binary sequences below one greatest element. -/
def fan : ForcingNotion.{0} where
  carrier := Option (Nat → Bool)
  le := fun p q => q = none ∨ p = q
  one := none
  refl := fun _ => Or.inr rfl
  trans := by
    rintro p q r h (h' | rfl)
    · exact Or.inl h'
    · exact h
  le_one := fun _ => Or.inl rfl

/-- It doesn't have the countable chain condition. -/
theorem fan_not_ccc : ¬ CCC fan := by
  intro h
  have h1 := h (Set.range some) (by
    rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩ hne ⟨r, h1, h2⟩
    have h1' : r = some f := h1.resolve_left (fun e => absurd e (by simp))
    have h2' : r = some g := h2.resolve_left (fun e => absurd e (by simp))
    exact hne (h1'.symm.trans h2'))
  have h2 : Countable (Nat → Bool) := by
    have h3 : (some ⁻¹' Set.range (some : (Nat → Bool) → Option (Nat → Bool))).Countable :=
      Set.Countable.preimage_of_injOn h1 (Option.some_injective (Nat → Bool)).injOn
    rw [Set.preimage_range] at h3
    exact Set.countable_univ_iff.1 h3
  obtain ⟨e, he⟩ := exists_surjective_nat (Nat → Bool)
  obtain ⟨n, hn⟩ := he (fun n => !(e n n))
  have h4 := congrFun hn n
  cases h5 : e n n <;> simp [h5] at h4

/-! ## The generic sequence -/

/-- The conditions with at least `n` entries are dense. -/
theorem dense_long (n : Nat) : Dense CohenForcing { p : List Bool | n ≤ p.length } :=
    fun (p : List Bool) =>
  ⟨p ++ List.replicate n false,
    show n ≤ (p ++ List.replicate n false).length by simp, List.prefix_append p _⟩

/-- The conditions with at most one entry aren't. -/
theorem not_dense_short : ¬ Dense CohenForcing { p : List Bool | p.length ≤ 1 } := by
  intro h
  obtain ⟨q, h1, h2⟩ := h [true, true]
  have h1' : q.length ≤ 1 := h1
  have h3 : 2 ≤ q.length := h2.length_le
  omega

/-- The conditions that disagree with a given sequence are dense. -/
theorem dense_differ (g : Nat → Bool) :
    Dense CohenForcing { p : List Bool | ∃ n, p[n]? = some (!(g n)) } := fun (p : List Bool) =>
  ⟨p ++ [!(g p.length)], ⟨p.length, by simp⟩, List.prefix_append p _⟩

section Generic

variable {D : Nat → Set (List Bool)} (G : GenericFilter CohenForcing D)

/-- Two conditions of a filter have the same entry wherever both have one. -/
noncomputable def filter_agree {p q : List Bool} (hp : p ∈ G.filter) (hq : q ∈ G.filter) {n : Nat}
    {a b : Bool} (ha : p[n]? = some a) (hb : q[n]? = some b) : Path a b :=
  Path.stepChain (by
    obtain ⟨(r : List Bool), _, (h1 : p <+: r), (h2 : q <+: r)⟩ := G.directed p q hp hq
    have e1 : r[n]? = some a := by
      obtain ⟨t, rfl⟩ := h1
      exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1).trans ha
    have e2 : r[n]? = some b := by
      obtain ⟨t, rfl⟩ := h2
      exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hb).1).trans hb
    exact Option.some_injective _ (e1.symm.trans e2))

/-- The sequence of a filter that has arbitrarily long conditions. -/
noncomputable def genericReal (h : ∀ n, ∃ p : List Bool,
    p ∈ G.filter ∧ n < p.length) (n : Nat) : Bool :=
  ((h n).choose)[n]'((h n).choose_spec.2)

/-- It extends every condition of the filter. -/
theorem genericReal_spec (h : ∀ n, ∃ p : List Bool, p ∈ G.filter ∧ n < p.length) {p : List Bool}
    (hp : p ∈ G.filter) {n : Nat} {a : Bool} (ha : p[n]? = some a) : genericReal G h n = a :=
  (filter_agree G (h n).choose_spec.1 hp (List.getElem?_eq_getElem (h n).choose_spec.2) ha).toEq

end Generic

/-- For every list of binary sequences there is a generic filter whose sequence is not in the
list. -/
theorem generic_real_new (g : Nat → Nat → Bool) :
    ∃ (D : Nat → Set (List Bool)) (G : GenericFilter CohenForcing D)
      (h : ∀ n, ∃ p : List Bool, p ∈ G.filter ∧ n < p.length), ∀ m, genericReal G h ≠ g m := by
  let D : Nat → Set (List Bool) := fun n =>
    if n % 2 = 0 then { p | n / 2 + 1 ≤ p.length }
    else { p | ∃ k, p[k]? = some (!(g (n / 2) k)) }
  have hD : ∀ n, Dense CohenForcing (D n) := by
    intro n
    by_cases hn : n % 2 = 0
    · simp only [D, if_pos hn]
      exact dense_long _
    · simp only [D, if_neg hn]
      exact dense_differ _
  obtain ⟨G, _⟩ := rasiowa_sikorski CohenForcing D hD []
  have h : ∀ n, ∃ p : List Bool, p ∈ G.filter ∧ n < p.length := by
    intro n
    obtain ⟨p, hp, h1⟩ := G.meets (2 * n)
    have e : 2 * n / 2 = n := by omega
    simp only [D, if_pos (show 2 * n % 2 = 0 by omega), e] at h1
    exact ⟨p, hp, h1⟩
  refine ⟨D, G, h, fun m hm => ?_⟩
  obtain ⟨p, hp, h1⟩ := G.meets (2 * m + 1)
  have e : (2 * m + 1) / 2 = m := by omega
  simp only [D, if_neg (show ¬ (2 * m + 1) % 2 = 0 by omega), e] at h1
  obtain ⟨k, hk⟩ := h1
  have h2 := genericReal_spec G h hp hk
  rw [hm] at h2
  cases h3 : g m k <;> simp [h3] at h2

end SetTheoreticTopology
end Foundations
end Path
end ComputationalPaths
