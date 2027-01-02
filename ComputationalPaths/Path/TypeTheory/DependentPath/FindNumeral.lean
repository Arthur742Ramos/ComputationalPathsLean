/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.CanonicalNumbers
import ComputationalPaths.Path.TypeTheory.DependentPath.NumeralsWithoutUniverse
import ComputationalPaths.Path.TypeTheory.DependentPath.RawTrees
import ComputationalPaths.Path.TypeTheory.DependentPath.TypeChecking

/-!
# A function that finds the numeral of a closed number

`Families.Coherent.findNumeral` takes a closed number `a` of a coherent calculus and returns a
natural number `k` together with a path from `a` to the numeral of `k`.  The calculus may have a
universe with univalence.  The generators must be listed (`Families.Listed`), and the options and
relations decidable (`Families.Decided`).

The function goes through all raw terms (`RawTrees.lean`) and stops at the first one that the
type checker (`TypeChecking.lean`) accepts as a path from `a` to a numeral.  The search ends because
there is such a path (`Families.Coherent.hasNumerals`).  Neither the function nor the proof that it
ends uses choice.

This is not a practical way to compute: the number of terms up to a given size is enormous.  A
function that follows the structure of `a`, as evaluation does, is not given here.

`Families.Coherent.value` is the natural number alone.  Two closed numbers are connected exactly
when their values are equal (`Families.Coherent.connected_iff_value_eq`), so this is decidable.
That needs `0` and `1` to be different, which is proved with the groupoid model and uses choice.
-/

-- Lean 4.37's sparse matcher depends on choice through core bitwise arithmetic.
-- Use ordinary constructor splitting to retain constructive axiom dependencies.
set_option backward.match.sparseCases false

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G}

/-! ## Numerals and paths to them -/

/-- The number of a raw term that is a numeral. -/
def Tm.numeral? : {k : Kind} → Exp S k → Option Nat
  | _, .zero => some 0
  | _, .succ n => (numeral? n).map Nat.succ
  | _, _ => none

theorem Tm.numeral?_numeral : ∀ k : Nat, Tm.numeral? (numeral S k) = some k
  | 0 => rfl
  | k + 1 => by rw [numeral, Tm.numeral?, numeral?_numeral k]; rfl

theorem Tm.eq_numeral {t : Tm S} : ∀ {k : Nat}, Tm.numeral? t = some k → t = numeral S k := by
  suffices h : ∀ {i : Kind} (t : Exp S i) {k : Nat}, Tm.numeral? t = some k →
      t ≍ numeral S k from fun {_} e => eq_of_heq (h t e)
  intro i t
  induction t with
  | zero => intro k e; cases e; rfl
  | succ n ih =>
      intro k e
      rw [Tm.numeral?] at e
      cases h : Tm.numeral? n with
      | none => rw [h] at e; cases e
      | some m => rw [h] at e; cases e; cases ih h; rfl
  | _ => intro k e; cases e

section Search

variable [S.Listed] [S.Decided] (R : Relations G) [∀ v w p q, Decidable (R v w p q)]

/-- If `p` is a closed path from `a` to a numeral, the number of this numeral. -/
def endNumeral (a p : Tm S) : Option Nat :=
  match p.infer (fun v w p q => decide (R v w p q)) [] with
  | some (.id .nat a' b) => if a' = a then Tm.numeral? b else none
  | _ => none

variable {R}

theorem endNumeral_iff {a p : Tm S} {k : Nat} :
    endNumeral R a p = some k ↔ Derivable R (tm [] p (.id .nat a (numeral S k))) := by
  rw [← Exp.infer_iff_tm (r := fun v w p q => decide (R v w p q))
    (fun _ _ _ _ => decide_eq_true_iff) .nil, endNumeral]
  constructor
  · intro h
    split at h
    · next e =>
        split at h
        · next e' => rw [e, e', Tm.eq_numeral h]
        · cases h
    · cases h
  · intro h
    simp only [h, if_true, Tm.numeral?_numeral]

/-- The answer of the search at the raw term with the number `n`. -/
def answerAt (R : Relations G) [∀ v w p q, Decidable (R v w p q)] (a : Tm S) (n : Nat) :
    Option (Nat × Tm S) :=
  (Encodable.decode (α := Tm S) n).bind fun p => (endNumeral R a p).map fun k => (k, p)

theorem of_answerAt {a : Tm S} {n : Nat} {x : Nat × Tm S} (h : answerAt R a n = some x) :
    Derivable R (tm [] x.2 (.id .nat a (numeral S x.1))) := by
  unfold answerAt at h
  cases e : Encodable.decode (α := Tm S) n with
  | none => rw [e] at h; cases h
  | some p =>
      rw [e, Option.bind_some] at h
      cases e' : endNumeral R a p with
      | none => rw [e'] at h; cases h
      | some k => rw [e'] at h; cases h; exact endNumeral_iff.1 e'

theorem exists_answerAt {a : Tm S} {k : Nat} (h : Connected R [] .nat a (numeral S k)) :
    ∃ n, (answerAt R a n).isSome := by
  obtain ⟨p, hp⟩ := h
  refine ⟨Encodable.encode p, ?_⟩
  rw [answerAt, Encodable.encodek, Option.bind_some, endNumeral_iff.2 hp]
  rfl

/-- **Search for the numeral.**  If a closed number `a` has a path to a numeral, this function finds
a natural number `k` and a path from `a` to the numeral of `k`. -/
def searchNumeral {a : Tm S} (h : ∃ k, Connected R [] .nat a (numeral S k)) :
    {x : Nat × Tm S // Derivable R (tm [] x.2 (.id .nat a (numeral S x.1)))} :=
  have h' : ∃ n, (answerAt R a n).isSome := let ⟨_, h⟩ := h; exists_answerAt h
  ⟨(answerAt R a (Nat.find h')).get (Nat.find_spec h'), of_answerAt (Option.some_get _).symm⟩

/-! ## Coherent calculi -/

/-- **The numeral of a closed number.**  In a calculus with the triangle rule for pairs and, if it
has functions, a value rule for extensionality, this function finds for each closed number `a` a
natural number `k` and a path from `a` to the numeral of `k`.  The calculus may have a univalent
universe. -/
def Families.Coherent.findNumeral (hS : S.Coherent) {a : Tm S} (ha : Derivable R (tm [] a .nat)) :
    {x : Nat × Tm S // Derivable R (tm [] x.2 (.id .nat a (numeral S x.1)))} :=
  searchNumeral (hS.hasNumerals R a ha)

/-- The same function for a calculus without a universe, which needs neither of the two rules. -/
def findNumeral_of_not_universe (hU : ¬ S.Universe) {a : Tm S}
    (ha : Derivable R (tm [] a .nat)) :
    {x : Nat × Tm S // Derivable R (tm [] x.2 (.id .nat a (numeral S x.1)))} :=
  searchNumeral (hasNumerals_of_not_universe hU R a ha)

/-- The natural number that a closed number computes to. -/
def Families.Coherent.value (hS : S.Coherent) {a : Tm S} (ha : Derivable R (tm [] a .nat)) : Nat :=
  (hS.findNumeral ha).1.1

variable (hS : S.Coherent) {a b : Tm S} (ha : Derivable R (tm [] a .nat))
  (hb : Derivable R (tm [] b .nat))

theorem Families.Coherent.connected_value : Connected R [] .nat a (numeral S (hS.value ha)) :=
  ⟨_, (hS.findNumeral ha).2⟩

/-- A closed number has a path to the numeral of `k` exactly when its value is `k`. -/
theorem Families.Coherent.value_eq_iff {k : Nat} :
    hS.value ha = k ↔ Connected R [] .nat a (numeral S k) :=
  ⟨fun e => e ▸ hS.connected_value ha, (hS.existsUnique_numeral ha).unique (hS.connected_value ha)⟩

/-- **Two closed numbers are connected exactly when their values are equal.** -/
theorem Families.Coherent.connected_iff_value_eq :
    Connected R [] .nat a b ↔ hS.value ha = hS.value hb := by
  let Δ := (LiveWorld.closed S R).toWorld
  have e := hS.connected_value hb
  rw [hS.value_eq_iff ha]
  exact ⟨fun h => Connected.then (Δ := Δ) h e,
    fun h => Connected.then (Δ := Δ) h (Connected.flip (Δ := Δ) e)⟩

/-- It is decidable whether two closed numbers are connected. -/
def Families.Coherent.decidableConnected : Decidable (Connected R [] .nat a b) :=
  decidable_of_iff _ (hS.connected_iff_value_eq ha hb).symm

end Search

end ComputationalPaths.DependentPath
