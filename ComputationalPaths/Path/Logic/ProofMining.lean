/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# The Dialectica interpretation and metastability

A Dialectica formula stands for `∃ w, ∀ c, K w c`: a type of witnesses, a type of
challenges and a relation between them. This file gives the clauses for
conjunction and implication, extracts witnesses from proofs built with modus
ponens, identity and composition, and applies the interpretation to one theorem
of analysis: a monotone bounded sequence of rationals is Cauchy.

An index from which such a sequence varies by at most `ε` cannot in general be
computed from `ε`, even when the sequence itself is computable (Specker; not
proved here). The interpretation of the double negation asks for less: for every
`F` an `N` such that the sequence varies by at most `ε` on `[N, N + F N]`. This is
called metastability, after Tao. Below, `N` is found by a search; the largest
number of jumps it can make depends on `ε` and the bound of the sequence only.

## Main results

| Name                              | Statement                                              |
|-----------------------------------|--------------------------------------------------------|
| `dialectica_conj_holds_iff`       | The conjunction clause says "and"                      |
| `dialectica_impl_holds_iff`       | The implication clause says "implies" (classically)    |
| `dialectica_mp`, `_id`, `_comp`   | Witnesses for modus ponens, identity and composition   |
| `counterexampleFormula_holds_iff` | The no-counterexample form is classically equivalent   |
| `metastable_iff_cauchy`           | Metastable for all `ε` and `F` is the same as Cauchy   |
| `stableIndex_stable`              | On a nondecreasing bounded sequence the search works   |
| `stableIndex_le`                  | The interval it finds starts within a bound            |
| `monotoneMetastability`           | The witness it gives for a monotone bounded sequence   |
| `alternating_not_metastable`      | The sequence 0, 1, 0, 1, … is not metastable           |

## References

- Kohlenbach, "Applied Proof Theory"
- Avigad & Feferman, "Gödel's Functional (Dialectica) Interpretation"
- Tao, "Soft analysis, hard analysis, and the finite convergence principle"
-/

namespace ComputationalPaths
namespace Path
namespace Logic
namespace ProofMining

open ComputationalPaths.Path

/-! ## Dialectica formulas -/

/-- Dialectica-interpreted formula: ∃x.∀y.A_D(x,y). In Gödel's interpretation the
kernel is quantifier-free, hence decidable; here any relation is allowed. -/
structure DialecticaFormula where
  witnessType : Type
  challengeType : Type
  kernel : witnessType → challengeType → Prop

/-- Dialectica for conjunction. A challenge picks one side and challenges it.
Gödel's clause takes a challenge to each side and asks for both kernels;
`dialectica_conj_pairs_iff` compares the two. -/
noncomputable def dialectica_conj (A B : DialecticaFormula) : DialecticaFormula where
  witnessType := A.witnessType × B.witnessType
  challengeType := A.challengeType ⊕ B.challengeType
  kernel := fun ⟨wa, wb⟩ c =>
    match c with
    | Sum.inl ca => A.kernel wa ca
    | Sum.inr cb => B.kernel wb cb

/-- Dialectica for implication. A witness turns witnesses of `A` into witnesses
of `B`, and challenges to the result into challenges to the given witness. -/
noncomputable def dialectica_impl (A B : DialecticaFormula) : DialecticaFormula where
  witnessType := (A.witnessType → B.witnessType) ×
                 (A.witnessType → B.challengeType → A.challengeType)
  challengeType := A.witnessType × B.challengeType
  kernel := fun ⟨f, g⟩ ⟨wa, cb⟩ =>
    A.kernel wa (g wa cb) → B.kernel (f wa) cb

/-- A Dialectica witness. -/
structure DialecticaWitness (D : DialecticaFormula) where
  witness : D.witnessType
  correct : (c : D.challengeType) → Path (D.kernel witness c : Prop) True

/-- A witness from a proof that it meets every challenge. -/
noncomputable def DialecticaWitness.ofForall {D : DialecticaFormula}
    (w : D.witnessType) (h : ∀ c, D.kernel w c) : DialecticaWitness D where
  witness := w
  correct := fun c => Path.ofEq (eq_true (h c))

/-- A witness meets every challenge. -/
theorem DialecticaWitness.holds {D : DialecticaFormula} (w : DialecticaWitness D)
    (c : D.challengeType) : D.kernel w.witness c :=
  of_eq_true (w.correct c).toEq

/-- The statement `∃ w, ∀ c, K w c` that a Dialectica formula stands for. -/
def DialecticaFormula.Holds (D : DialecticaFormula) : Prop :=
  ∃ w, ∀ c, D.kernel w c

/-- A formula holds exactly when it has a witness. -/
theorem DialecticaFormula.holds_iff (D : DialecticaFormula) :
    D.Holds ↔ Nonempty (DialecticaWitness D) :=
  ⟨fun ⟨w, h⟩ => ⟨.ofForall w h⟩, fun ⟨w⟩ => ⟨w.witness, w.holds⟩⟩

/-! ## Conjunction -/

/-- Soundness: conjunction witness from component witnesses. -/
noncomputable def dialectica_conj_sound (A B : DialecticaFormula)
    (wA : DialecticaWitness A) (wB : DialecticaWitness B) :
    DialecticaWitness (dialectica_conj A B) where
  witness := (wA.witness, wB.witness)
  correct := fun c =>
    match c with
    | Sum.inl ca => wA.correct ca
    | Sum.inr cb => wB.correct cb

/-- The evidence for a conjunction at a challenge is the evidence for the side
that is challenged. This holds by definition. -/
noncomputable def dialectica_soundness_path {A B : DialecticaFormula}
    (wA : DialecticaWitness A) (wB : DialecticaWitness B)
    (c : (dialectica_conj A B).challengeType) :
    Path ((dialectica_conj_sound A B wA wB).correct c)
         (match c with
          | Sum.inl ca => wA.correct ca
          | Sum.inr cb => wB.correct cb) := by
  cases c with
  | inl _ => exact Path.refl _
  | inr _ => exact Path.refl _

/-- Reflexivity of `RwEq` at the evidence for a conjunction. It says nothing
about soundness, which is `dialectica_conj_sound`. -/
noncomputable def dialectica_sound_rweq {A B : DialecticaFormula}
    (wA : DialecticaWitness A) (wB : DialecticaWitness B)
    (c : (dialectica_conj A B).challengeType) :
    RwEq ((dialectica_conj_sound A B wA wB).correct c)
         ((dialectica_conj_sound A B wA wB).correct c) :=
  RwEq.refl _

/-- A conjunction holds exactly when both sides hold. -/
theorem dialectica_conj_holds_iff (A B : DialecticaFormula) :
    (dialectica_conj A B).Holds ↔ A.Holds ∧ B.Holds := by
  constructor
  · rintro ⟨⟨wa, wb⟩, h⟩
    exact ⟨⟨wa, fun c => h (.inl c)⟩, ⟨wb, fun c => h (.inr c)⟩⟩
  · rintro ⟨⟨wa, ha⟩, ⟨wb, hb⟩⟩
    refine ⟨(wa, wb), fun c => ?_⟩
    cases c with
    | inl c => exact ha c
    | inr c => exact hb c

/-- A pair meets every challenge to the conjunction exactly when it meets every
pair of challenges, as in Gödel's clause, provided both sides have a challenge. -/
theorem dialectica_conj_pairs_iff (A B : DialecticaFormula)
    [Nonempty A.challengeType] [Nonempty B.challengeType]
    (wa : A.witnessType) (wb : B.witnessType) :
    (∀ c, (dialectica_conj A B).kernel (wa, wb) c) ↔
      ∀ ca cb, A.kernel wa ca ∧ B.kernel wb cb := by
  constructor
  · exact fun h ca cb => ⟨h (.inl ca), h (.inr cb)⟩
  · intro h c
    cases c with
    | inl ca => exact (h ca Classical.ofNonempty).1
    | inr cb => exact (h Classical.ofNonempty cb).2

/-- `A ∧ B → A`: a challenge to `A` is passed on to the left side. -/
noncomputable def dialectica_conj_left (A B : DialecticaFormula) :
    DialecticaWitness (dialectica_impl (dialectica_conj A B) A) :=
  .ofForall (Prod.fst, fun _ c => .inl c) (fun _ h => h)

/-- `A ∧ B → B`: a challenge to `B` is passed on to the right side. -/
noncomputable def dialectica_conj_right (A B : DialecticaFormula) :
    DialecticaWitness (dialectica_impl (dialectica_conj A B) B) :=
  .ofForall (Prod.snd, fun _ c => .inr c) (fun _ h => h)

/-! ## Implication -/

/-- Modus ponens: apply the first component of the implication's witness. -/
noncomputable def dialectica_mp {A B : DialecticaFormula}
    (wAB : DialecticaWitness (dialectica_impl A B)) (wA : DialecticaWitness A) :
    DialecticaWitness B :=
  .ofForall (wAB.witness.1 wA.witness)
    (fun c => wAB.holds (wA.witness, c) (wA.holds _))

/-- `A → A`: witnesses and challenges are passed on unchanged. -/
noncomputable def dialectica_id (A : DialecticaFormula) :
    DialecticaWitness (dialectica_impl A A) :=
  .ofForall (id, fun _ c => c) (fun _ h => h)

/-- `A → B` and `B → C` give `A → C`. Witnesses are mapped forwards, challenges
backwards. -/
noncomputable def dialectica_comp {A B C : DialecticaFormula}
    (wAB : DialecticaWitness (dialectica_impl A B))
    (wBC : DialecticaWitness (dialectica_impl B C)) :
    DialecticaWitness (dialectica_impl A C) :=
  .ofForall
    (fun wa => wBC.witness.1 (wAB.witness.1 wa),
      fun wa cc => wAB.witness.2 wa (wBC.witness.2 (wAB.witness.1 wa) cc))
    (fun ⟨wa, cc⟩ h => wBC.holds (wAB.witness.1 wa, cc) (wAB.holds (wa, _) h))

/-- With classical logic, an implication holds exactly when `B` holds if `A` does.
The two types are asked to be inhabited because a witness of the implication
gives a witness of `B` even where `A` fails, and a challenge to `A` even where `B`
holds. -/
theorem dialectica_impl_holds_iff (A B : DialecticaFormula)
    [Nonempty B.witnessType] [Nonempty A.challengeType] :
    (dialectica_impl A B).Holds ↔ (A.Holds → B.Holds) := by
  constructor
  · rintro ⟨⟨f, g⟩, h⟩ ⟨wa, ha⟩
    exact ⟨f wa, fun cb => h (wa, cb) (ha _)⟩
  · intro h
    have key : ∀ wa, ∃ p : B.witnessType × (B.challengeType → A.challengeType),
        ∀ cb, A.kernel wa (p.2 cb) → B.kernel p.1 cb := by
      intro wa
      by_cases ha : ∀ ca, A.kernel wa ca
      · obtain ⟨wb, hb⟩ := h ⟨wa, ha⟩
        exact ⟨(wb, fun _ => Classical.ofNonempty), fun cb _ => hb cb⟩
      · obtain ⟨ca, hca⟩ := Classical.not_forall.1 ha
        exact ⟨(Classical.ofNonempty, fun _ => ca), fun _ hk => absurd hk hca⟩
    refine ⟨(fun wa => (Classical.choose (key wa)).1,
      fun wa => (Classical.choose (key wa)).2), ?_⟩
    rintro ⟨wa, cb⟩
    exact Classical.choose_spec (key wa) cb

/-! ### An example: using a hypothesis twice -/

/-- "For every `n` there is a number at least `n + k`", with the function that
finds it as witness. -/
def aboveFormula (k : Nat) : DialecticaFormula where
  witnessType := Nat → Nat
  challengeType := Nat
  kernel := fun f n => n + k ≤ f n

/-- From "above by 1" to "above by 2" by applying the given function twice. This
witness needs the hypothesis at `n` and at `f n`; the challenge map decides which
of the two instances to ask for. -/
noncomputable def aboveTwice :
    DialecticaWitness (dialectica_impl (aboveFormula 1) (aboveFormula 2)) :=
  .ofForall (D := dialectica_impl (aboveFormula 1) (aboveFormula 2))
    (fun (f : Nat → Nat) (n : Nat) => f (f n),
      fun (f : Nat → Nat) (n : Nat) => if n + 1 ≤ f n then f n else n) (by
    rintro ⟨(f : Nat → Nat), (n : Nat)⟩ h
    change (if n + 1 ≤ f n then f n else n) + 1 ≤
      f (if n + 1 ≤ f n then f n else n) at h
    change n + 2 ≤ f (f n)
    split at h <;> omega)

/-- With `n ↦ f (f n)` as the function, asking only for the instance at `n` is not
enough, and neither is asking only for the instance at `f n`. -/
theorem aboveTwice_needs_both_instances :
    (¬ ∀ c, (dialectica_impl (aboveFormula 1) (aboveFormula 2)).kernel
      (fun f n => f (f n), fun _ n => n) c) ∧
    ¬ ∀ c, (dialectica_impl (aboveFormula 1) (aboveFormula 2)).kernel
      (fun f n => f (f n), fun f n => f n) c := by
  constructor
  · intro h
    have h₀ : (0 : Nat) + 2 ≤ 0 :=
      h (fun n : Nat => if n = 0 then 1 else 0, (0 : Nat)) (Nat.le_refl 1)
    omega
  · intro h
    have h₁ : (1 : Nat) + 2 ≤ 1 :=
      h (fun n : Nat => if n = 0 then 1 else 0, (1 : Nat)) (Nat.le_refl 1)
    omega

/-- Modus ponens on the successor function gives the function `n ↦ n + 2`. -/
noncomputable def aboveTwice_succ_path (n : Nat) :
    Path ((dialectica_mp aboveTwice
      (.ofForall (D := aboveFormula 1) Nat.succ (fun _ => Nat.le_refl _))).witness n)
      (n + 2) :=
  Path.refl _

/-! ## The no-counterexample form -/

/-- The no-counterexample form of `∃ w, ∀ c, K w c`: a function `Φ` that, for
every attempt `F` to answer each `w` with a counterexample `F w`, finds a `w`
where the attempt fails. -/
def counterexampleFormula (D : DialecticaFormula) : DialecticaFormula where
  witnessType := (D.witnessType → D.challengeType) → D.witnessType
  challengeType := D.witnessType → D.challengeType
  kernel := fun Φ F => D.kernel (Φ F) (F (Φ F))

/-- The formula "false". -/
def falseFormula : DialecticaFormula where
  witnessType := Unit
  challengeType := Unit
  kernel := fun _ _ => False

/-- The form comes from the interpretation: its witnesses give witnesses of the
double negation, with negation read as implication of "false". -/
noncomputable def counterexample_to_doubleNegation {D : DialecticaFormula}
    (w : DialecticaWitness (counterexampleFormula D)) :
    DialecticaWitness
      (dialectica_impl (dialectica_impl D falseFormula) falseFormula) :=
  .ofForall
    (fun _ => (), fun n _ => (w.witness (fun x => n.2 x ()), ()))
    (fun ⟨n, _⟩ h => h (w.holds (fun x => n.2 x ())))

/-- With classical logic, a formula holds exactly when its no-counterexample form
does. -/
theorem counterexampleFormula_holds_iff (D : DialecticaFormula) :
    (counterexampleFormula D).Holds ↔ D.Holds := by
  constructor
  · rintro ⟨Φ, h⟩
    refine Classical.byContradiction fun hD => ?_
    have hF : ∀ w, ∃ c, ¬ D.kernel w c := fun w =>
      Classical.not_forall.1 fun hw => hD ⟨w, hw⟩
    exact Classical.choose_spec (hF _) (h fun w => Classical.choose (hF w))
  · rintro ⟨w, h⟩
    exact ⟨fun _ => w, fun F => h (F w)⟩

/-! ## Metastability -/

/-- The sequence varies by at most `ε` on the interval `[N, N + M]`. -/
def StableOn (a : Nat → Rat) (ε : Rat) (N M : Nat) : Prop :=
  ∀ m n, N ≤ m → m ≤ N + M → N ≤ n → n ≤ N + M → a m - a n ≤ ε

/-- "From some `N` on, the sequence varies by at most `ε`": the witness is `N`,
and a challenge is the length of an interval that starts there. -/
def cauchyFormula (a : Nat → Rat) (ε : Rat) : DialecticaFormula where
  witnessType := Nat
  challengeType := Nat
  kernel := StableOn a ε

/-- Metastability at `ε`: the no-counterexample form of `cauchyFormula`. -/
def metastabilityFormula (a : Nat → Rat) (ε : Rat) : DialecticaFormula :=
  counterexampleFormula (cauchyFormula a ε)

/-- A sequence is metastable when for every `ε > 0` and every `F` it varies by at
most `ε` on some interval `[N, N + F N]`. -/
def Metastable (a : Nat → Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∀ F : Nat → Nat, ∃ N, StableOn a ε N (F N)

/-- A Cauchy sequence of rationals. -/
def IsCauchy (a : Nat → Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N, ∀ m n, N ≤ m → N ≤ n → a m - a n ≤ ε

theorem cauchyFormula_holds_iff (a : Nat → Rat) (ε : Rat) :
    (cauchyFormula a ε).Holds ↔ ∃ N, ∀ m n, N ≤ m → N ≤ n → a m - a n ≤ ε := by
  constructor
  · rintro ⟨N, h⟩
    exact ⟨N, fun m n hm hn => h (m + n) m n hm
      (Nat.le_trans (Nat.le_add_right m n) (Nat.le_add_left (m + n) N)) hn
      (Nat.le_trans (Nat.le_add_left n m) (Nat.le_add_left (m + n) N))⟩
  · rintro ⟨N, h⟩
    exact ⟨N, fun M m n hm _ hn _ => h m n hm hn⟩

theorem metastabilityFormula_holds_iff (a : Nat → Rat) (ε : Rat) :
    (metastabilityFormula a ε).Holds ↔ ∀ F : Nat → Nat, ∃ N, StableOn a ε N (F N) := by
  constructor
  · rintro ⟨Φ, h⟩ F
    exact ⟨Φ F, h F⟩
  · intro h
    exact ⟨fun F => Classical.choose (h F), fun F => Classical.choose_spec (h F)⟩

/-- With classical logic, metastable is the same as Cauchy. The proof gives no
way to compute the Cauchy index from the metastable ones. -/
theorem metastable_iff_cauchy (a : Nat → Rat) : Metastable a ↔ IsCauchy a := by
  have h : ∀ ε, (∀ F : Nat → Nat, ∃ N, StableOn a ε N (F N)) ↔
      ∃ N, ∀ m n, N ≤ m → N ≤ n → a m - a n ≤ ε := by
    intro ε
    rw [← metastabilityFormula_holds_iff, ← cauchyFormula_holds_iff]
    exact counterexampleFormula_holds_iff _
  constructor
  · exact fun hm ε hε => (h ε).1 (hm ε hε)
  · exact fun hc ε hε => (h ε).2 (hc ε hε)

/-! ## The bound for monotone bounded sequences -/

/-- Look for a stable interval of a nondecreasing sequence: take `N` if the
sequence grows by at most `ε` from `N` to `N + F N`, and otherwise go on from
`N + F N`, at most `k` times. -/
def stableIndex (a : Nat → Rat) (ε : Rat) (F : Nat → Nat) : Nat → Nat → Nat
  | 0, N => N
  | k + 1, N =>
      if a (N + F N) ≤ a N + ε then N else stableIndex a ε F k (N + F N)

/-- `k` jumps `N ↦ N + F N`. -/
def iterateJump (F : Nat → Nat) : Nat → Nat → Nat
  | 0, N => N
  | k + 1, N => iterateJump F k (N + F N)

theorem le_iterateJump (F : Nat → Nat) : ∀ k N, N ≤ iterateJump F k N
  | 0, _ => Nat.le_refl _
  | k + 1, N => Nat.le_trans (Nat.le_add_right N (F N)) (le_iterateJump F k _)

/-- The search ends within `k` jumps, whatever the sequence. -/
theorem stableIndex_le (a : Nat → Rat) (ε : Rat) (F : Nat → Nat) :
    ∀ k N, stableIndex a ε F k N ≤ iterateJump F k N
  | 0, _ => Nat.le_refl _
  | k + 1, N => by
      simp only [stableIndex, iterateJump]
      split
      · exact le_iterateJump F (k + 1) N
      · exact stableIndex_le a ε F k _

private theorem stableIndex_grows_little (a : Nat → Rat) (ε : Rat) (F : Nat → Nat) :
    ∀ (k N : Nat), (∀ n, a n ≤ a N + ((k : Rat) + 1) * ε) →
      a (stableIndex a ε F k N + F (stableIndex a ε F k N)) ≤
        a (stableIndex a ε F k N) + ε
  | 0, N, h => by
      have := h (N + F N)
      simp only [stableIndex]
      grind
  | k + 1, N, h => by
      simp only [stableIndex]
      split
      · assumption
      · rename_i hN
        refine stableIndex_grows_little a ε F k _ fun n => ?_
        have hn := h n
        have hN := Rat.not_le.1 hN
        have hk : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp
        rw [hk] at hn
        grind

/-- A nondecreasing sequence that stays below `a 0 + (k + 1) * ε` varies by at
most `ε` on the interval that the search finds within `k` jumps. -/
theorem stableIndex_stable {a : Nat → Rat} (ha : ∀ m n, m ≤ n → a m ≤ a n)
    {ε : Rat} {k : Nat} (hk : ∀ n, a n ≤ a 0 + ((k : Rat) + 1) * ε)
    (F : Nat → Nat) :
    StableOn a ε (stableIndex a ε F k 0) (F (stableIndex a ε F k 0)) := by
  intro m n _ hm hn _
  have h := stableIndex_grows_little a ε F k 0 hk
  have h₁ := ha _ _ hm
  have h₂ := ha _ _ hn
  grind

/-- The number of jumps used for a sequence between `a 0` and `a 0 + C`: one less
than `C / ε` rounded up. -/
def jumpCount (C ε : Rat) : Nat := (C / ε).ceil.toNat - 1

theorem le_jumpCount {C ε : Rat} (hε : 0 < ε) :
    C ≤ (((jumpCount C ε : Nat) : Rat) + 1) * ε := by
  have h₁ : C / ε ≤ ((C / ε).ceil : Rat) := Rat.le_ceil
  have h₂ : (C / ε).ceil ≤ ((jumpCount C ε + 1 : Nat) : Int) := by
    unfold jumpCount
    omega
  have h₃ : ((C / ε).ceil : Rat) ≤ ((jumpCount C ε : Nat) : Rat) + 1 := by
    have := Rat.intCast_le_intCast.2 h₂
    rwa [show (((jumpCount C ε + 1 : Nat) : Int) : Rat) =
      ((jumpCount C ε : Nat) : Rat) + 1 by simp [Rat.intCast_natCast]] at this
  have h₄ := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans h₁ h₃) (Rat.le_of_lt hε)
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt hε)] at h₄

/-- The metastability witness of a nondecreasing sequence with values up to
`a 0 + C`. -/
noncomputable def monotoneMetastability {a : Nat → Rat}
    (ha : ∀ m n, m ≤ n → a m ≤ a n) {C : Rat} (hC : ∀ n, a n ≤ a 0 + C)
    {ε : Rat} (hε : 0 < ε) :
    DialecticaWitness (metastabilityFormula a ε) :=
  .ofForall (fun F => stableIndex a ε F (jumpCount C ε) 0) fun F =>
    stableIndex_stable ha (fun n => by
      have h₁ := hC n
      have h₂ := le_jumpCount (C := C) hε
      grind) F

/-- Finite convergence principle: the stable interval starts within a bound that
depends on `C`, `ε` and `F` and not on the sequence. -/
theorem monotone_metastable_bound {a : Nat → Rat}
    (ha : ∀ m n, m ≤ n → a m ≤ a n) {C : Rat} (hC : ∀ n, a n ≤ a 0 + C)
    {ε : Rat} (hε : 0 < ε) (F : Nat → Nat) :
    ∃ N, N ≤ iterateJump F (jumpCount C ε) 0 ∧ StableOn a ε N (F N) :=
  ⟨_, stableIndex_le a ε F _ 0, (monotoneMetastability ha hC hε).holds F⟩

/-- Monotone bounded sequences of rationals are metastable. -/
theorem monotone_bounded_metastable {a : Nat → Rat}
    (ha : ∀ m n, m ≤ n → a m ≤ a n) {C : Rat} (hC : ∀ n, a n ≤ a 0 + C) :
    Metastable a := fun _ hε F =>
  let ⟨N, _, h⟩ := monotone_metastable_bound ha hC hε F
  ⟨N, h⟩

/-! ## Examples -/

/-- The sequence 0, 1, 0, 1, …. -/
def alternating (n : Nat) : Rat := if n % 2 = 0 then 0 else 1

/-- The alternating sequence is bounded, but it is not metastable: it changes by
1 on every interval `[N, N + 1]`. -/
theorem alternating_not_metastable : ¬ Metastable alternating := by
  intro h
  obtain ⟨N, hN⟩ := h (1 / 2) (by decide +kernel) (fun _ => 1)
  have h₁ := hN N (N + 1) (by omega) (by omega) (by omega) (by omega)
  have h₂ := hN (N + 1) N (by omega) (by omega) (by omega) (by omega)
  unfold alternating at h₁ h₂
  rcases Nat.mod_two_eq_zero_or_one N with h0 | h0
  · have h1 : (N + 1) % 2 = 1 := by omega
    rw [if_pos h0, if_neg (by omega)] at h₂
    exact absurd h₂ (by decide +kernel)
  · rw [if_neg (by omega), if_pos (by omega)] at h₁
    exact absurd h₁ (by decide +kernel)

/-- The sequence that is 0 before `10` and 1 from there on. -/
def jumpAtTen (n : Nat) : Rat := if n < 10 then 0 else 1

/-- With `ε = 1/2` and `F N = N + 6`, the interval `[0, 6]` is already stable. -/
noncomputable def jumpAtTen_index_zero :
    Path (stableIndex jumpAtTen (1 / 2) (fun N => N + 6) (jumpCount 1 (1 / 2)) 0) 0 :=
  Path.ofEq (by decide +kernel)

/-- With `F N = N + 12`, the interval `[0, 12]` contains the jump, and the search
goes on to `12`, the largest index that the bound allows. -/
noncomputable def jumpAtTen_index_twelve :
    Path (stableIndex jumpAtTen (1 / 2) (fun N => N + 12) (jumpCount 1 (1 / 2)) 0)
      (iterateJump (fun N => N + 12) (jumpCount 1 (1 / 2)) 0) :=
  Path.ofEq (by decide +kernel)

end ProofMining
end Logic
end Path
end ComputationalPaths
