/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.GroupoidTRS
import ComputationalPaths.Path.Rewrite.NewmanLemma
import ComputationalPaths.Path.Rewrite.PathExpr
import ComputationalPaths.Path.Rewrite.SimpleEquiv

/-!
# Confluence of the Completed Groupoid TRS

## Overview

This module proves that the **completed groupoid TRS** (`CStep`) is confluent.
The proof is entirely self-contained and uses *no* `Step.canon`, `toEq`, or UIP.

## Strategy: Semantic Interpretation into the Free Group

The key idea is to interpret `Expr` (the abstract syntax of paths) into the
**free group** on atom generators. We represent free group elements as
**reduced words** — lists of generators with no adjacent inverse pairs.

1. **Interpretation** (`toRW`): Each `Expr` maps to a reduced word.
   - `atom n ↦ [pos n]` — a single positive generator
   - `refl ↦ []` — the empty word (identity)
   - `symm e ↦ rwInv (toRW e)` — word inversion
   - `trans e₁ e₂ ↦ rwAppend (toRW e₁) (toRW e₂)` — word concatenation

2. **Invariance** (`toRW_invariant`): Every `CStep` preserves `toRW`.
   This is the core mathematical content — each rewrite rule corresponds
   to an identity in the free group (associativity, inverse laws, etc.).

3. **Reachability** (`reach_canon`): Every `Expr` reduces (via `CStep*`)
   to a canonical form `rwToExpr (toRW e)` determined by its reduced word.

4. **Confluence** (`confluence`): If `a →* b` and `a →* c`, then
   `toRW b = toRW a = toRW c`, so `b` and `c` share the same canonical
   form and both reduce to it.

## The CStep Relation

`CStep` extends the 8 base groupoid rules with two additional cancellation
rules (`trans_cancel_left`, `trans_cancel_right`) that handle the critical
pairs between `trans_assoc` and `trans_symm`/`symm_trans`. These are the
rules that close the system — without them, the 8-rule system is not
locally confluent (`GroupoidTRS.step_not_locally_confluent` in
`NewmanLemma.lean`).

## References

- de Queiroz et al., "Propositional equality, identity types, and direct
  computational paths"
- Magnus, Karrass & Solitar, "Combinatorial Group Theory" (free group theory)
-/

namespace ComputationalPaths.Path.Rewrite.GroupoidConfluence

open GroupoidTRS

universe u

/-! ## CStep: The Completed Groupoid TRS

The 8 base groupoid rules (Rules 1–8 of the LNDEQ system) plus two
cancellation rules that close all critical pairs. The cancellation rules
are derivable from `trans_assoc + trans_symm/symm_trans + trans_refl_left`
in the equivalence closure, but as *rewrite* rules they are necessary
for local confluence (see `NewmanLemma.critical_pair_witness`).

Rules 1–8: `symm_refl`, `symm_symm`, `trans_refl_left`, `trans_refl_right`,
            `trans_symm`, `symm_trans`, `symm_trans_congr`, `trans_assoc`
Rules 9–10: `trans_cancel_left`, `trans_cancel_right`
Rules 11–13: congruence closure (`symm_congr`, `trans_congr_left/right`) -/

/-- One step of the completed system: the eight groupoid rules, two cancellation rules, and closure
under `symm` and `trans`. -/
inductive CStep : Expr → Expr → Type where
  | symm_refl : CStep (.symm .refl) .refl
  | symm_symm (p : Expr) : CStep (.symm (.symm p)) p
  | trans_refl_left (p : Expr) : CStep (.trans .refl p) p
  | trans_refl_right (p : Expr) : CStep (.trans p .refl) p
  | trans_symm (p : Expr) : CStep (.trans p (.symm p)) .refl
  | symm_trans (p : Expr) : CStep (.trans (.symm p) p) .refl
  | symm_trans_congr (p q : Expr) :
      CStep (.symm (.trans p q)) (.trans (.symm q) (.symm p))
  | trans_assoc (p q r : Expr) :
      CStep (.trans (.trans p q) r) (.trans p (.trans q r))
  | trans_cancel_left (p q : Expr) :
      CStep (.trans p (.trans (.symm p) q)) q
  | trans_cancel_right (p q : Expr) :
      CStep (.trans (.symm p) (.trans p q)) q
  | symm_congr {p q : Expr} : CStep p q → CStep (.symm p) (.symm q)
  | trans_congr_left {p q : Expr} (r : Expr) :
      CStep p q → CStep (.trans p r) (.trans q r)
  | trans_congr_right (p : Expr) {q r : Expr} :
      CStep q r → CStep (.trans p q) (.trans p r)

/-! ## CRTC: Reflexive-Transitive Closure of CStep -/

/-- Prop-valued wrapper for `CStep` (needed for `RTC`/`WellFounded`). -/
abbrev CStepProp (a b : Expr) : Prop :=
  Nonempty (CStep a b)

/-- Reflexive-transitive closure of the completed system. -/
abbrev CRTC := GroupoidTRS.RTC CStepProp

namespace CRTC
theorem single {a b : Expr} (h : CStep a b) : CRTC a b :=
  RTC.single ⟨h⟩

theorem symm_congr {p q : Expr} (h : CRTC p q) : CRTC (.symm p) (.symm q) := by
  induction h with
  | refl => exact .refl _
  | head s _ ih =>
      rcases s with ⟨s⟩
      exact .head ⟨CStep.symm_congr s⟩ ih

theorem trans_congr_left (r : Expr) {p q : Expr} (h : CRTC p q) :
    CRTC (.trans p r) (.trans q r) := by
  induction h with
  | refl => exact .refl _
  | head s _ ih =>
      rcases s with ⟨s⟩
      exact .head ⟨CStep.trans_congr_left r s⟩ ih

theorem trans_congr_right (p : Expr) {q r : Expr} (h : CRTC q r) :
    CRTC (.trans p q) (.trans p r) := by
  induction h with
  | refl => exact .refl _
  | head s _ ih =>
      rcases s with ⟨s⟩
      exact .head ⟨CStep.trans_congr_right p s⟩ ih

theorem trans_congr {p p' q q' : Expr} (h₁ : CRTC p p') (h₂ : CRTC q q') :
    CRTC (.trans p q) (.trans p' q') :=
  (trans_congr_left q h₁).trans (trans_congr_right p' h₂)
end CRTC

/-! ## CRTCN: Reflexive-Transitive Closure with Step Counts -/

/-- `CRTCN n a b`: the expression `a` rewrites to `b` in exactly `n` steps. -/
inductive CRTCN : Nat → Expr → Expr → Prop where
  | refl (a : Expr) : CRTCN 0 a a
  | head {n : Nat} {a b c : Expr} :
      CStep a b → CRTCN n b c → CRTCN (n + 1) a c

namespace CRTCN

theorem single {a b : Expr} (h : CStep a b) : CRTCN 1 a b := by
  simpa [Nat.zero_add] using (CRTCN.head h (CRTCN.refl b))

theorem toCRTC {n : Nat} {a b : Expr} (h : CRTCN n a b) : CRTC a b := by
  induction h with
  | refl a => exact .refl a
  | head s _ ih => exact .head ⟨s⟩ ih

theorem trans {m n : Nat} {a b c : Expr}
    (h₁ : CRTCN m a b) (h₂ : CRTCN n b c) : CRTCN (m + n) a c := by
  induction h₁ generalizing n c with
  | refl a =>
      simpa using h₂
  | @head m a b d s h ih =>
      have ih' : CRTCN (m + n) b c := ih h₂
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (CRTCN.head s ih')

theorem ofCRTC {a b : Expr} (h : CRTC a b) : ∃ n, CRTCN n a b := by
  induction h with
  | refl a => exact ⟨0, .refl a⟩
  | head s _ ih =>
      rcases s with ⟨s⟩
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, .head s hn⟩

end CRTCN

/-! ## Termination of CStep

CStep terminates under the same lexicographic measure `(weight, leftWeight)`
used for the base `Step` relation. The two cancellation rules strictly
decrease `weight` (they remove a full `symm` subterm). -/

theorem cstep_weight_eq_imp_size_eq {p q : Expr} (h : CStep p q)
    (hw : q.weight = p.weight) : q.size = p.size := by
  induction h with
  | symm_refl => simp [Expr.weight] at hw
  | trans_refl_left _ => simp [Expr.weight] at hw; omega
  | trans_refl_right _ => simp [Expr.weight] at hw; omega
  | symm_symm p => simp [Expr.weight] at hw; have := Expr.weight_ge_four p; omega
  | trans_symm p => simp [Expr.weight] at hw; have := Expr.weight_ge_four p; omega
  | symm_trans p => simp [Expr.weight] at hw; have := Expr.weight_ge_four p; omega
  | symm_trans_congr _ _ => simp [Expr.weight] at hw; omega
  | trans_assoc _ _ _ => simp [Expr.size]; omega
  | trans_cancel_left p _ => simp [Expr.weight] at hw; have := Expr.weight_ge_four p; omega
  | trans_cancel_right p _ => simp [Expr.weight] at hw; have := Expr.weight_ge_four p; omega
  | symm_congr _ ih => simp [Expr.size, Expr.weight] at hw ⊢; exact ih (by omega)
  | trans_congr_left _ _ ih => simp [Expr.size, Expr.weight] at hw ⊢; exact ih (by omega)
  | trans_congr_right _ _ ih => simp [Expr.size, Expr.weight] at hw ⊢; exact ih (by omega)

theorem cstep_lex_decrease {p q : Expr} (h : CStep p q) :
    q.weight < p.weight ∨ (q.weight = p.weight ∧ q.leftWeight < p.leftWeight) := by
  induction h with
  | symm_refl => left; simp [Expr.weight]
  | symm_symm p => left; simp [Expr.weight]; have := Expr.weight_ge_four p; omega
  | trans_refl_left _ => left; simp [Expr.weight]; omega
  | trans_refl_right _ => left; simp [Expr.weight]; omega
  | trans_symm p => left; simp [Expr.weight]; have := Expr.weight_ge_four p; omega
  | symm_trans p => left; simp [Expr.weight]; have := Expr.weight_ge_four p; omega
  | symm_trans_congr _ _ => left; simp [Expr.weight]; omega
  | trans_assoc p _ _ =>
    right; exact ⟨by simp [Expr.weight]; omega,
      by simp [Expr.leftWeight]; have := Expr.size_pos p; omega⟩
  | trans_cancel_left p _ =>
    left; simp [Expr.weight]; have := Expr.weight_ge_four p; omega
  | trans_cancel_right p _ =>
    left; simp [Expr.weight]; have := Expr.weight_ge_four p; omega
  | symm_congr _ ih =>
    rcases ih with hw | ⟨hw, hl⟩
    · left; simp [Expr.weight]; omega
    · right; exact ⟨by simp [Expr.weight]; omega, by simp [Expr.leftWeight]; omega⟩
  | trans_congr_left r h ih =>
    rcases ih with hw | ⟨hw, hl⟩
    · left; simp [Expr.weight]; omega
    · right; exact ⟨by simp [Expr.weight]; omega,
        by simp [Expr.leftWeight]; have := cstep_weight_eq_imp_size_eq h hw; omega⟩
  | trans_congr_right p _ ih =>
    rcases ih with hw | ⟨hw, hl⟩
    · left; simp [Expr.weight]; omega
    · right; exact ⟨by simp [Expr.weight]; omega, by simp [Expr.leftWeight]; omega⟩

private theorem natLex_wf : WellFounded (fun (a b : Nat × Nat) =>
    a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)) := by
  constructor; intro ⟨w, l⟩; revert l
  induction w using Nat.strongRecOn with
  | _ w ihw => intro l; induction l using Nat.strongRecOn with
    | _ l ihl => exact ⟨_, fun ⟨w', l'⟩ h => by
        rcases h with hw | ⟨heq, hl⟩
        · exact ihw w' hw l'
        · cases heq; exact ihl l' hl⟩

/-- The completed system terminates. The measure is the pair of `weight` and `leftWeight`, in
lexicographic order. -/
theorem cstep_termination : WellFounded (fun q p : Expr => CStepProp p q) :=
  Subrelation.wf (fun h => by rcases h with ⟨h⟩; exact cstep_lex_decrease h)
    (InvImage.wf (fun (e : Expr) => (e.weight, e.leftWeight)) natLex_wf)

/-! ## Free Group Word Algebra

We model the free group on `Nat`-indexed generators as lists of signed
generators (`Gen`), subject to the invariant that no adjacent pair is
an inverse pair (`Reduced`). The operations `rwAppend` and `rwInv`
compute in the free group while maintaining reducedness.

This is the semantic domain for the interpretation `toRW : Expr → List Gen`. -/

/-- Signed generators: `pos n` for the atom `n`, `neg n` for its inverse. -/
inductive Gen where
  | pos : Nat → Gen
  | neg : Nat → Gen
  deriving DecidableEq

namespace Gen
/-- The inverse of a signed generator. -/
def inv : Gen → Gen | .pos n => .neg n | .neg n => .pos n
@[simp] theorem inv_inv (g : Gen) : g.inv.inv = g := by cases g <;> rfl
theorem inv_ne (g : Gen) : g.inv ≠ g := by cases g <;> simp [inv]
/-- The expression for a signed generator: an atom or the `symm` of an atom. -/
def toExpr : Gen → Expr | .pos n => .atom n | .neg n => .symm (.atom n)
end Gen

/-- No adjacent inverse pair. -/
def Reduced : List Gen → Prop
  | [] => 0 ≤ 1
  | [_] => 1 ≤ 1
  | g :: h :: rest => g.inv ≠ h ∧ Reduced (h :: rest)

@[simp] theorem reduced_nil : Reduced ([] : List Gen) := by
  show 0 ≤ 1
  exact Nat.zero_le 1

@[simp] theorem reduced_singleton (g : Gen) : Reduced [g] := by
  show 1 ≤ 1
  exact Nat.le_refl 1

theorem reduced_tail {g : Gen} {w : List Gen} (h : Reduced (g :: w)) :
    Reduced w := by
  cases w with
  | nil => exact reduced_nil
  | cons _ _ => exact h.2

/-- Prepend with cancellation. -/
def prepend (g : Gen) : List Gen → List Gen
  | [] => [g]
  | h :: rest => if g.inv = h then rest else g :: h :: rest

theorem prepend_cancel (g : Gen) (rest : List Gen) :
    prepend g (g.inv :: rest) = rest := by simp [prepend]

theorem prepend_no_cancel (g h : Gen) (rest : List Gen) (hne : g.inv ≠ h) :
    prepend g (h :: rest) = g :: h :: rest := by simp [prepend, hne]

theorem prepend_reduced (g : Gen) (w : List Gen) (hw : Reduced w) :
    Reduced (prepend g w) := by
  cases w with
  | nil => exact reduced_singleton g
  | cons h rest =>
    simp only [prepend]
    split
    · exact reduced_tail hw
    · exact ⟨by assumption, hw⟩

theorem prepend_inv_cancel (g : Gen) (w : List Gen) (hw : Reduced w) :
    prepend g (prepend g.inv w) = w := by
  cases w with
  | nil =>
    simp [prepend]
  | cons k rest =>
    by_cases hk : g.inv.inv = k
    · -- g.inv.inv = k, i.e., g = k
      have hgk : g = k := by rw [← Gen.inv_inv g]; exact hk
      subst hgk
      -- prepend g.inv (g :: rest): need to check g.inv.inv = g
      -- Since g.inv.inv = g, the check succeeds → result is rest
      have h1 : prepend g.inv (g :: rest) = rest := by
        simp [prepend, Gen.inv_inv]
      rw [h1]
      -- Now need: prepend g rest = g :: rest
      cases rest with
      | nil => simp [prepend]
      | cons h' rest' =>
        exact prepend_no_cancel g h' rest' hw.1
    · -- g.inv.inv ≠ k, i.e., g ≠ k
      -- prepend is: prepend g' (h :: rest) checks g'.inv = h
      -- Here g' = g.inv, so checks g.inv.inv = k. Since hk says it's not equal, no cancel.
      have h1' : prepend g.inv (k :: rest) = g.inv :: k :: rest :=
        prepend_no_cancel g.inv k rest hk
      rw [h1', prepend_cancel g (k :: rest)]

/-- Concatenation with cancellation at junction. -/
def rwAppend : List Gen → List Gen → List Gen
  | [], w₂ => w₂
  | g :: rest, w₂ => prepend g (rwAppend rest w₂)

@[simp] theorem rwAppend_nil_l (w : List Gen) : rwAppend [] w = w := rfl
theorem rwAppend_nil_r (w : List Gen) (hw : Reduced w) : rwAppend w [] = w := by
  induction w with
  | nil => rfl
  | cons g rest ih =>
    simp only [rwAppend, ih (reduced_tail hw)]
    cases rest with
    | nil => simp [prepend]
    | cons h rest' =>
      exact prepend_no_cancel g h rest' hw.1

theorem rwAppend_cons (g : Gen) (rest w₂ : List Gen) :
    rwAppend (g :: rest) w₂ = prepend g (rwAppend rest w₂) := rfl

theorem rwAppend_reduced (w₁ w₂ : List Gen)
    (h₁ : Reduced w₁) (h₂ : Reduced w₂) :
    Reduced (rwAppend w₁ w₂) := by
  induction w₁ with
  | nil => exact h₂
  | cons g rest ih => exact prepend_reduced _ _ (ih (reduced_tail h₁))

theorem rwAppend_prepend (g : Gen) (w c : List Gen)
    (hw : Reduced w) (_hc : Reduced c) :
    rwAppend (prepend g w) c = prepend g (rwAppend w c) := by
  cases w with
  | nil => simp [prepend, rwAppend]
  | cons h rest =>
    by_cases heq : g.inv = h
    · subst heq
      rw [prepend_cancel]
      rw [rwAppend_cons]
      exact (prepend_inv_cancel g _ (rwAppend_reduced _ _ (reduced_tail hw) _hc)).symm
    · rw [prepend_no_cancel _ _ _ heq]
      rfl

theorem rwAppend_assoc (a b c : List Gen)
    (ha : Reduced a) (hb : Reduced b) (hc : Reduced c) :
    rwAppend (rwAppend a b) c = rwAppend a (rwAppend b c) := by
  induction a with
  | nil => rfl
  | cons g rest ih =>
    simp only [rwAppend]
    rw [rwAppend_prepend g _ c (rwAppend_reduced _ _ (reduced_tail ha) hb) hc,
        ih (reduced_tail ha)]

theorem rwAppend_single (g : Gen) (w : List Gen) :
    rwAppend [g] w = prepend g w := rfl

/-- Inversion. -/
def rwInv : List Gen → List Gen
  | [] => []
  | g :: rest => rwAppend (rwInv rest) [g.inv]

@[simp] theorem rwInv_nil : rwInv [] = [] := rfl
theorem rwInv_single (g : Gen) : rwInv [g] = [g.inv] := rfl

theorem rwInv_reduced (w : List Gen) (hw : Reduced w) :
    Reduced (rwInv w) := by
  induction w with
  | nil => exact reduced_nil
  | cons g rest ih =>
      exact rwAppend_reduced _ _ (ih (reduced_tail hw)) (reduced_singleton g.inv)

theorem rwInv_prepend (g : Gen) (w : List Gen) (hw : Reduced w) :
    rwInv (prepend g w) = rwAppend (rwInv w) [g.inv] := by
  cases w with
  | nil => simp [prepend, rwInv]
  | cons h rest =>
    by_cases heq : g.inv = h
    · subst heq
      rw [prepend_cancel]
      simp only [rwInv, Gen.inv_inv]
      rw [rwAppend_assoc (rwInv rest) [g] [g.inv]
            (rwInv_reduced _ (reduced_tail hw)) (reduced_singleton g) (reduced_singleton g.inv)]
      have hc : rwAppend [g] [g.inv] = [] := by simp [rwAppend, prepend]
      rw [hc, rwAppend_nil_r _ (rwInv_reduced _ (reduced_tail hw))]
    · rw [prepend_no_cancel _ _ _ heq]
      rfl

theorem rwAppend_rwInv (w : List Gen) (hw : Reduced w) :
    rwAppend w (rwInv w) = [] := by
  induction w with
  | nil => rfl
  | cons g rest ih =>
    simp only [rwAppend, rwInv]
    rw [← rwAppend_assoc rest (rwInv rest) [g.inv]
          (reduced_tail hw) (rwInv_reduced _ (reduced_tail hw)) (reduced_singleton g.inv)]
    rw [ih (reduced_tail hw)]
    -- Goal: prepend g [g.inv] = []
    simp [prepend]

theorem rwInv_rwAppend_self (w : List Gen) (hw : Reduced w) :
    rwAppend (rwInv w) w = [] := by
  induction w with
  | nil => rfl
  | cons g rest ih =>
    simp only [rwInv]
    rw [rwAppend_assoc (rwInv rest) [g.inv] (g :: rest)
          (rwInv_reduced _ (reduced_tail hw)) (reduced_singleton g.inv) hw]
    simp only [rwAppend_single]
    -- Goal: rwAppend (rwInv rest) (prepend g.inv (g :: rest)) = []
    -- prepend g.inv (g :: rest) = rest since g.inv.inv = g
    have h1 : prepend g.inv (g :: rest) = rest := by simp [prepend, Gen.inv_inv]
    rw [h1]
    exact ih (reduced_tail hw)

theorem rwInv_dist (w₁ w₂ : List Gen)
    (h₁ : Reduced w₁) (h₂ : Reduced w₂) :
    rwInv (rwAppend w₁ w₂) = rwAppend (rwInv w₂) (rwInv w₁) := by
  induction w₁ with
  | nil => simp [rwAppend, rwInv]; exact (rwAppend_nil_r _ (rwInv_reduced _ h₂)).symm
  | cons g rest ih =>
    simp only [rwAppend]
    rw [rwInv_prepend g _ (rwAppend_reduced _ _ (reduced_tail h₁) h₂)]
    rw [ih (reduced_tail h₁)]
    rw [rwAppend_assoc (rwInv w₂) (rwInv rest) [g.inv]
          (rwInv_reduced _ h₂) (rwInv_reduced _ (reduced_tail h₁)) (reduced_singleton g.inv)]
    rfl

theorem rwInv_rwInv (w : List Gen) (hw : Reduced w) :
    rwInv (rwInv w) = w := by
  induction w with
  | nil => rfl
  | cons g rest ih =>
    simp only [rwInv]
    rw [rwInv_dist (rwInv rest) [g.inv]
          (rwInv_reduced _ (reduced_tail hw)) (reduced_singleton g.inv)]
    simp [rwInv, Gen.inv_inv, rwAppend]
    rw [ih (reduced_tail hw)]
    cases rest with
    | nil => simp [prepend]
    | cons h rest' =>
      have hne : g.inv ≠ h := hw.1
      simp [prepend, hne]

/-! ### Derived cancellation properties -/

theorem rwAppend_cancel_left (w₁ w₂ : List Gen)
    (h₁ : Reduced w₁) (h₂ : Reduced w₂) :
    rwAppend w₁ (rwAppend (rwInv w₁) w₂) = w₂ := by
  rw [← rwAppend_assoc w₁ (rwInv w₁) w₂ h₁ (rwInv_reduced _ h₁) h₂]
  rw [rwAppend_rwInv w₁ h₁]; rfl

theorem rwAppend_cancel_right (w₁ w₂ : List Gen)
    (h₁ : Reduced w₁) (h₂ : Reduced w₂) :
    rwAppend (rwInv w₁) (rwAppend w₁ w₂) = w₂ := by
  rw [← rwAppend_assoc (rwInv w₁) w₁ w₂ (rwInv_reduced _ h₁) h₁ h₂]
  rw [rwInv_rwAppend_self w₁ h₁]; rfl

/-! ## Semantic Interpretation: Expr → Free Group

The interpretation `toRW` maps each `Expr` to a reduced word in the free
group. This is the homomorphism from the term algebra to the free group
that makes the groupoid TRS sound. -/

/-- Semantic interpretation of an expression as a reduced word. -/
def toRW : Expr → List Gen
  | .atom n => [.pos n]
  | .refl => []
  | .symm e => rwInv (toRW e)
  | .trans e₁ e₂ => rwAppend (toRW e₁) (toRW e₂)

/-- Equality on expressions is decidable (inherited from `GroupoidTRS.Expr`). -/
noncomputable def expr_eq_decidable (e₁ e₂ : Expr) : Decidable (e₁ = e₂) :=
  inferInstance

/-- Equality of interpreted free-group words is decidable. -/
def toRW_eq_decidable (e₁ e₂ : Expr) : Decidable (toRW e₁ = toRW e₂) :=
  inferInstance

theorem toRW_reduced : ∀ (e : Expr), Reduced (toRW e)
  | .atom n => reduced_singleton (.pos n)
  | .refl => reduced_nil
  | .symm e => rwInv_reduced _ (toRW_reduced e)
  | .trans e₁ e₂ => rwAppend_reduced _ _ (toRW_reduced e₁) (toRW_reduced e₂)

/-! ### Invariance: CStep Preserves the Semantic Interpretation

This is the key theorem: every CStep rule corresponds to an identity in
the free group. The proof goes by case analysis on CStep, using the free
group algebra lemmas (`rwAppend_assoc`, `rwAppend_rwInv`, etc.). -/

/-- **Invariance theorem**: CStep preserves the free group interpretation.
Every rewrite step maps to the same reduced word. -/

theorem toRW_invariant {e₁ e₂ : Expr} (h : CStep e₁ e₂) :
    toRW e₁ = toRW e₂ := by
  induction h with
  | symm_refl => rfl
  | symm_symm p => simp [toRW]; exact rwInv_rwInv _ (toRW_reduced p)
  | trans_refl_left p => simp [toRW]
  | trans_refl_right p => simp [toRW]; exact rwAppend_nil_r _ (toRW_reduced p)
  | trans_symm p => simp [toRW]; exact rwAppend_rwInv _ (toRW_reduced p)
  | symm_trans p => simp [toRW]; exact rwInv_rwAppend_self _ (toRW_reduced p)
  | symm_trans_congr p q =>
    simp [toRW]
    exact rwInv_dist (toRW p) (toRW q) (toRW_reduced p) (toRW_reduced q)
  | trans_assoc p q r =>
    simp [toRW]
    exact rwAppend_assoc _ _ _ (toRW_reduced p) (toRW_reduced q) (toRW_reduced r)
  | trans_cancel_left p q =>
    simp [toRW]
    exact rwAppend_cancel_left _ _ (toRW_reduced p) (toRW_reduced q)
  | trans_cancel_right p q =>
    simp [toRW]
    exact rwAppend_cancel_right _ _ (toRW_reduced p) (toRW_reduced q)
  | symm_congr _ ih => simp [toRW, ih]
  | trans_congr_left _ _ ih => simp [toRW, ih]
  | trans_congr_right _ _ ih => simp [toRW, ih]

theorem toRW_invariant_rtc {e₁ e₂ : Expr} (h : CRTC e₁ e₂) :
    toRW e₁ = toRW e₂ := by
  induction h with
  | refl => rfl
  | head s _ ih =>
      rcases s with ⟨s⟩
      rw [toRW_invariant s, ih]

/-! ## Reachability: Every Expr Reduces to its Canonical Form

The canonical form `canon e = rwToExpr (toRW e)` is determined by the
free group element. We show every `Expr` CStep-reduces to its canonical
form by structural induction, using `reach_prepend`, `reach_append`,
and `reach_symm` as building blocks. -/

/-- Convert a reduced word back to an Expr.
    `[] ↦ refl`, `[g] ↦ g.toExpr`, `g :: rest ↦ trans g.toExpr (rwToExpr rest)` -/
def rwToExpr : List Gen → Expr
  | [] => .refl
  | [g] => g.toExpr
  | g :: h :: rest => .trans g.toExpr (rwToExpr (h :: rest))

/-- The canonical form. -/
def canon (e : Expr) : Expr := rwToExpr (toRW e)

@[simp] theorem toRW_gen_toExpr (g : Gen) : toRW g.toExpr = [g] := by
  cases g <;> rfl

theorem toRW_rwToExpr_of_reduced :
    ∀ {w : List Gen}, Reduced w → toRW (rwToExpr w) = w := by
  intro w hw
  induction w with
  | nil =>
      rfl
  | cons g rest ih =>
      cases rest with
      | nil =>
          simp [rwToExpr, toRW_gen_toExpr]
      | cons h rest' =>
          have htail : Reduced (h :: rest') := hw.2
          have hne : g.inv ≠ h := hw.1
          calc
            toRW (rwToExpr (g :: h :: rest')) =
                rwAppend (toRW g.toExpr) (toRW (rwToExpr (h :: rest'))) := by
                  simp [rwToExpr, toRW]
            _ = rwAppend [g] (h :: rest') := by
                  simp [toRW_gen_toExpr, ih htail]
            _ = prepend g (h :: rest') := by
                  simp [rwAppend]
            _ = g :: h :: rest' := prepend_no_cancel g h rest' hne

theorem canon_idempotent (e : Expr) : canon (canon e) = canon e := by
  unfold canon
  rw [toRW_rwToExpr_of_reduced (w := toRW e) (toRW_reduced e)]

theorem rwToExpr_injective_of_reduced {w₁ w₂ : List Gen}
    (h₁ : Reduced w₁) (h₂ : Reduced w₂)
    (h : rwToExpr w₁ = rwToExpr w₂) : w₁ = w₂ := by
  have hToRW : toRW (rwToExpr w₁) = toRW (rwToExpr w₂) := by
    simp [h]
  rw [toRW_rwToExpr_of_reduced (w := w₁) h₁,
    toRW_rwToExpr_of_reduced (w := w₂) h₂] at hToRW
  exact hToRW

theorem rwToExpr_eq_iff_of_reduced {w₁ w₂ : List Gen}
    (h₁ : Reduced w₁) (h₂ : Reduced w₂) :
    rwToExpr w₁ = rwToExpr w₂ ↔ w₁ = w₂ := by
  constructor
  · exact rwToExpr_injective_of_reduced h₁ h₂
  · intro hEq
    simp [hEq]

/-- Cancel g with g.inv at the head. -/
theorem reach_cancel (g : Gen) (rest : List Gen) (_hr : Reduced rest) :
    CRTC (.trans g.toExpr (rwToExpr (g.inv :: rest))) (rwToExpr rest) := by
  cases rest with
  | nil =>
    -- trans g.toExpr (g.inv.toExpr) → refl
    cases g with
    | pos n => exact RTC.single ⟨CStep.trans_symm (.atom n)⟩
    | neg n => exact RTC.single ⟨CStep.symm_trans (.atom n)⟩
  | cons h rest' =>
    -- trans g.toExpr (trans g.inv.toExpr (rwToExpr ...))
    cases g with
    | pos n => exact RTC.single ⟨CStep.trans_cancel_left (.atom n) _⟩
    | neg n => exact RTC.single ⟨CStep.trans_cancel_right (.atom n) _⟩

/-- Prepend a generator to a canonical form. -/
theorem reach_prepend (g : Gen) (w : List Gen) (hw : Reduced w) :
    CRTC (.trans g.toExpr (rwToExpr w)) (rwToExpr (prepend g w)) := by
  cases w with
  | nil =>
    -- trans g.toExpr refl → g.toExpr = rwToExpr [g]
    exact RTC.single ⟨CStep.trans_refl_right _⟩
  | cons h rest =>
    by_cases heq : g.inv = h
    · subst heq
      -- prepend g (g.inv :: rest) = rest
      rw [prepend_cancel]
      exact reach_cancel g rest (reduced_tail hw)
    · rw [prepend_no_cancel _ _ _ heq]
      -- trans g.toExpr (rwToExpr (h :: rest)) = rwToExpr (g :: h :: rest)
      exact .refl _

/-- trans of two canonical forms reduces to the canonical form of the concatenation. -/
theorem reach_append (w₁ w₂ : List Gen) (hw₁ : Reduced w₁) (hw₂ : Reduced w₂) :
    CRTC (.trans (rwToExpr w₁) (rwToExpr w₂)) (rwToExpr (rwAppend w₁ w₂)) := by
  induction w₁ with
  | nil => exact RTC.single ⟨CStep.trans_refl_left _⟩
  | cons g rest ih =>
    cases rest with
    | nil =>
      -- w₁ = [g], so trans g.toExpr (rwToExpr w₂)
      exact reach_prepend g w₂ hw₂
    | cons h rest' =>
      -- w₁ = g :: h :: rest'
      -- trans (trans g.toExpr (rwToExpr (h :: rest'))) (rwToExpr w₂)
      -- → trans g.toExpr (trans (rwToExpr (h :: rest')) (rwToExpr w₂))  [trans_assoc]
      -- →* trans g.toExpr (rwToExpr (rwAppend (h :: rest') w₂))  [IH]
      -- →* rwToExpr (prepend g (rwAppend (h :: rest') w₂))  [reach_prepend]
      -- = rwToExpr (rwAppend (g :: h :: rest') w₂)  [by def]
      have hw₁' : Reduced (h :: rest') := reduced_tail hw₁
      have s1 : CStep (.trans (.trans g.toExpr (rwToExpr (h :: rest'))) (rwToExpr w₂))
                       (.trans g.toExpr (.trans (rwToExpr (h :: rest')) (rwToExpr w₂))) :=
        .trans_assoc _ _ _
      have s2 := CRTC.trans_congr_right g.toExpr (ih hw₁')
      have s3 := reach_prepend g (rwAppend (h :: rest') w₂)
                   (rwAppend_reduced _ _ hw₁' hw₂)
      exact (RTC.single ⟨s1⟩).trans (s2.trans s3)

/-- symm of a canonical form reduces to the canonical form of the inverse. -/
theorem reach_symm (w : List Gen) (hw : Reduced w) :
    CRTC (.symm (rwToExpr w)) (rwToExpr (rwInv w)) := by
  induction w with
  | nil => exact RTC.single ⟨CStep.symm_refl⟩
  | cons g rest ih =>
    cases rest with
    | nil =>
      -- symm g.toExpr: need to reach rwToExpr [g.inv]
      cases g with
      | pos _ => exact .refl _  -- symm (atom n) is already the expr for neg n
      | neg n => exact RTC.single ⟨CStep.symm_symm (.atom n)⟩  -- symm (symm (atom n)) → atom n
    | cons h rest' =>
      -- w = g :: h :: rest', so rwToExpr w = trans g.toExpr (rwToExpr (h :: rest'))
      -- rwInv w = rwAppend (rwInv (h :: rest')) [g.inv]
      -- symm (trans g.toExpr (rwToExpr (h :: rest')))
      -- → trans (symm (rwToExpr (h :: rest'))) (symm g.toExpr)  [symm_trans_congr]
      -- →* trans (rwToExpr (rwInv (h :: rest'))) (symm g.toExpr)  [IH on rest]
      -- → trans (rwToExpr (rwInv (h :: rest'))) (rwToExpr [g.inv])  [single symm step]
      -- →* rwToExpr (rwAppend (rwInv (h :: rest')) [g.inv])  [reach_append]
      -- = rwToExpr (rwInv w)  [by def]
      have hw' : Reduced (h :: rest') := reduced_tail hw
      have s1 : CStep (.symm (.trans g.toExpr (rwToExpr (h :: rest'))))
                       (.trans (.symm (rwToExpr (h :: rest'))) (.symm g.toExpr)) :=
        .symm_trans_congr _ _
      have ih_rest := ih hw'
      have ih_g : CRTC (.symm g.toExpr) (rwToExpr [g.inv]) := by
        cases g with
        | pos _ => exact .refl _
        | neg n => exact RTC.single ⟨CStep.symm_symm (.atom n)⟩
      have s2 := CRTC.trans_congr ih_rest ih_g
      have s3 := reach_append (rwInv (h :: rest')) [g.inv]
                   (rwInv_reduced _ hw') (reduced_singleton g.inv)
      exact (RTC.single ⟨s1⟩).trans (s2.trans s3)

/-- Every expression CStep-reduces to its canonical form. -/
theorem reach_canon (e : Expr) : CRTC e (canon e) := by
  induction e with
  | atom _ => exact .refl _
  | refl => exact .refl _
  | symm e ih =>
    exact (CRTC.symm_congr ih).trans (reach_symm (toRW e) (toRW_reduced e))
  | trans e₁ e₂ ih₁ ih₂ =>
    exact (CRTC.trans_congr ih₁ ih₂).trans
      (reach_append (toRW e₁) (toRW e₂) (toRW_reduced e₁) (toRW_reduced e₂))

/-! ## Step-Count Bounds to Canonical Forms -/

theorem reach_canon_steps_exists (e : Expr) : ∃ n, CRTCN n e (canon e) := by
  exact CRTCN.ofCRTC (reach_canon e)

/-- The length of a chosen reduction from `e` to its canonical form. -/
noncomputable def normalFormSteps (e : Expr) : Nat :=
  Classical.choose (reach_canon_steps_exists e)

theorem normalFormSteps_spec (e : Expr) :
    CRTCN (normalFormSteps e) e (canon e) :=
  Classical.choose_spec (reach_canon_steps_exists e)

theorem reach_canon_steps_bounded (e : Expr) :
    ∃ n, n ≤ normalFormSteps e ∧ CRTCN n e (canon e) := by
  exact ⟨normalFormSteps e, Nat.le_refl _, normalFormSteps_spec e⟩

/-! ## Main Confluence Theorem

The central result: the completed groupoid TRS (`CStep`) is confluent.

**Proof method**: Direct, via the semantic interpretation into the free group.
No Newman's lemma, no `Step.canon`, no proof irrelevance.

1. `toRW` is invariant under `CStep` (and hence under `CRTC`)
2. Every expression CStep-reduces to `rwToExpr (toRW e)`
3. If `a →* b` and `a →* c`, then `toRW b = toRW c`, so `b` and `c`
   share the canonical form `rwToExpr (toRW b) = rwToExpr (toRW c)`. -/

/-- **Confluence of the completed groupoid TRS.**

For any expression `a` and CStep-reductions `a →* b` and `a →* c`,
there exists `d` with `b →* d` and `c →* d`.

Proof: `toRW` is invariant under CStep, so `toRW b = toRW a = toRW c`.
Both `b` and `c` reduce to `canon b = rwToExpr (toRW b) = rwToExpr (toRW c) = canon c`. -/
theorem confluence (a b c : Expr)
    (hab : CRTC a b) (hac : CRTC a c) :
    ∃ d, CRTC b d ∧ CRTC c d := by
  have hb : toRW a = toRW b := toRW_invariant_rtc hab
  have hc : toRW a = toRW c := toRW_invariant_rtc hac
  have heq : toRW b = toRW c := by rw [← hb, hc]
  have : canon b = canon c := by unfold canon; rw [heq]
  exact ⟨canon b, reach_canon b, this ▸ reach_canon c⟩

theorem confluence_with_step_counts (a b c : Expr)
    (hab : CRTC a b) (hac : CRTC a c) :
    ∃ d n₁ n₂, CRTCN n₁ b d ∧ CRTCN n₂ c d := by
  have hb : toRW a = toRW b := toRW_invariant_rtc hab
  have hc : toRW a = toRW c := toRW_invariant_rtc hac
  have hcanon : canon b = canon c := by
    unfold canon
    rw [← hb, hc]
  exact ⟨canon b, normalFormSteps b, normalFormSteps c,
    normalFormSteps_spec b, hcanon.symm ▸ normalFormSteps_spec c⟩

theorem confluence_with_step_bounds (a b c : Expr)
    (hab : CRTC a b) (hac : CRTC a c) :
    ∃ d n₁ n₂, n₁ ≤ normalFormSteps b ∧ n₂ ≤ normalFormSteps c ∧
      CRTCN n₁ b d ∧ CRTCN n₂ c d := by
  have hb : toRW a = toRW b := toRW_invariant_rtc hab
  have hc : toRW a = toRW c := toRW_invariant_rtc hac
  have hcanon : canon b = canon c := by
    unfold canon
    rw [← hb, hc]
  refine ⟨canon b, normalFormSteps b, normalFormSteps c, Nat.le_refl _, Nat.le_refl _, ?_, ?_⟩
  · exact normalFormSteps_spec b
  · exact hcanon.symm ▸ normalFormSteps_spec c

/-- Local confluence as a corollary. -/
theorem local_confluence (a b c : Expr)
    (hab : CStepProp a b) (hac : CStepProp a c) :
    ∃ d, CRTC b d ∧ CRTC c d :=
  confluence a b c (RTC.single hab) (RTC.single hac)

/-! ## Unique Normal Forms

The confluence theorem gives unique normal forms: if `e` is in normal form
(no CStep applies) and `e →* nf`, then `nf = canon e`. More precisely,
any two normal forms reachable from the same source must be identical. -/

/-- If a normal form is reachable from `e`, it equals `canon e`. -/
theorem normal_form_unique (e₁ e₂ : Expr)
    (h : CRTC e₁ e₂)
    (hnf : ∀ e', ¬ CStepProp e₂ e') :
    ∀ e₃, CRTC e₁ e₃ → (∀ e', ¬ CStepProp e₃ e') → e₂ = e₃ := by
  intro e₃ h₃ hnf₃
  obtain ⟨d, hd₂, hd₃⟩ := confluence e₁ e₂ e₃ h h₃
  -- e₂ →* d and e₃ →* d, but e₂ and e₃ are normal forms
  cases hd₂ with
  | refl => cases hd₃ with
    | refl => rfl
    | head s _ => exact absurd s (hnf₃ _)
  | head s _ => exact absurd s (hnf _)

/-! ## Church-Rosser Property

The Church-Rosser property (equivalence implies joinability) follows from
confluence. Two expressions are equivalent under `CStep` iff they have
the same free group interpretation (`toRW`). -/

/-- Church-Rosser: if `toRW e₁ = toRW e₂`, then `e₁` and `e₂` are joinable. -/
theorem church_rosser (e₁ e₂ : Expr)
    (h : toRW e₁ = toRW e₂) :
    ∃ d, CRTC e₁ d ∧ CRTC e₂ d := by
  have : canon e₁ = canon e₂ := by unfold canon; rw [h]
  exact ⟨canon e₁, reach_canon e₁, this ▸ reach_canon e₂⟩

theorem church_rosser_explicit (e₁ e₂ : Expr)
    (h : toRW e₁ = toRW e₂) :
    ∃ d n₁ n₂, CRTCN n₁ e₁ d ∧ CRTCN n₂ e₂ d := by
  have hcanon : canon e₁ = canon e₂ := by
    unfold canon
    rw [h]
  exact ⟨canon e₁, normalFormSteps e₁, normalFormSteps e₂,
    normalFormSteps_spec e₁, hcanon.symm ▸ normalFormSteps_spec e₂⟩

theorem church_rosser_explicit_bounded (e₁ e₂ : Expr)
    (h : toRW e₁ = toRW e₂) :
    ∃ d n₁ n₂, n₁ ≤ normalFormSteps e₁ ∧ n₂ ≤ normalFormSteps e₂ ∧
      CRTCN n₁ e₁ d ∧ CRTCN n₂ e₂ d := by
  have hcanon : canon e₁ = canon e₂ := by
    unfold canon
    rw [h]
  refine ⟨canon e₁, normalFormSteps e₁, normalFormSteps e₂, Nat.le_refl _, Nat.le_refl _, ?_, ?_⟩
  · exact normalFormSteps_spec e₁
  · exact hcanon.symm ▸ normalFormSteps_spec e₂

/-- The free group interpretation completely characterizes the equivalence:
    `toRW e₁ = toRW e₂` if and only if `e₁` and `e₂` are joinable under CStep. -/
theorem toRW_characterizes_joinability (e₁ e₂ : Expr) :
    toRW e₁ = toRW e₂ ↔ ∃ d, CRTC e₁ d ∧ CRTC e₂ d := by
  constructor
  · exact church_rosser e₁ e₂
  · rintro ⟨d, h₁, h₂⟩
    rw [toRW_invariant_rtc h₁, toRW_invariant_rtc h₂]

/-! ## Expr-Level Rewrite Equivalence (`ExprRwEq`) -/

/-- Symmetric reflexive-transitive closure of `CStep` on `Expr`. -/
inductive ExprRwEq : Expr → Expr → Prop where
  | refl (e : Expr) : ExprRwEq e e
  | step {e₁ e₂ : Expr} : CStep e₁ e₂ → ExprRwEq e₁ e₂
  | symm {e₁ e₂ : Expr} : ExprRwEq e₁ e₂ → ExprRwEq e₂ e₁
  | trans {e₁ e₂ e₃ : Expr} : ExprRwEq e₁ e₂ → ExprRwEq e₂ e₃ → ExprRwEq e₁ e₃

theorem toRW_eq_of_exprRwEq {e₁ e₂ : Expr} (h : ExprRwEq e₁ e₂) :
    toRW e₁ = toRW e₂ := by
  induction h with
  | refl _ => rfl
  | step hstep => exact toRW_invariant hstep
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem exprRwEq_of_crtc {e₁ e₂ : Expr} (h : CRTC e₁ e₂) :
    ExprRwEq e₁ e₂ := by
  induction h with
  | refl => exact ExprRwEq.refl _
  | head s _ ih =>
      rcases s with ⟨s⟩
      exact ExprRwEq.trans (ExprRwEq.step s) ih

theorem toRW_eq_iff_exprRwEq (e₁ e₂ : Expr) :
    toRW e₁ = toRW e₂ ↔ ExprRwEq e₁ e₂ := by
  constructor
  · intro h
    rcases (toRW_characterizes_joinability e₁ e₂).1 h with ⟨d, h₁, h₂⟩
    exact ExprRwEq.trans (exprRwEq_of_crtc h₁) (ExprRwEq.symm (exprRwEq_of_crtc h₂))
  · intro h
    exact toRW_eq_of_exprRwEq h

theorem canon_eq_iff_toRW_eq (e₁ e₂ : Expr) :
    canon e₁ = canon e₂ ↔ toRW e₁ = toRW e₂ := by
  constructor
  · intro h
    have hTo : toRW (canon e₁) = toRW (canon e₂) := by
      simp [h]
    simpa [canon, toRW_rwToExpr_of_reduced (w := toRW e₁) (toRW_reduced e₁),
      toRW_rwToExpr_of_reduced (w := toRW e₂) (toRW_reduced e₂)] using hTo
  · intro h
    unfold canon
    simp [h]

theorem exprRwEq_iff_canon_eq (e₁ e₂ : Expr) :
    ExprRwEq e₁ e₂ ↔ canon e₁ = canon e₂ := by
  constructor
  · intro h
    exact (canon_eq_iff_toRW_eq e₁ e₂).2 (toRW_eq_of_exprRwEq h)
  · intro h
    exact (toRW_eq_iff_exprRwEq e₁ e₂).1 ((canon_eq_iff_toRW_eq e₁ e₂).1 h)

noncomputable instance exprRwEqDecidable (e₁ e₂ : Expr) : Decidable (ExprRwEq e₁ e₂) := by
  refine
    match (inferInstance : Decidable (canon e₁ = canon e₂)) with
    | isTrue h => isTrue ((exprRwEq_iff_canon_eq e₁ e₂).2 h)
    | isFalse h => isFalse (fun hEq => h ((exprRwEq_iff_canon_eq e₁ e₂).1 hEq))

/-- Quotient of expressions by `ExprRwEq`. -/
abbrev ExprRwQuot := Quot ExprRwEq

/-- Reduced free-group words. -/
abbrev ReducedWord := {w : List Gen // Reduced w}

/-- Send the class of an expression to its reduced word. -/
noncomputable def exprRwQuotToReduced : ExprRwQuot → ReducedWord :=
  Quot.lift
    (fun e => ⟨toRW e, toRW_reduced e⟩)
    (fun _ _ h => Subtype.ext (toRW_eq_of_exprRwEq h))

/-- Send a reduced word to the class of the expression that spells it. -/
noncomputable def reducedToExprRwQuot : ReducedWord → ExprRwQuot :=
  fun w => Quot.mk _ (rwToExpr w.1)

@[simp] theorem exprRwQuotToReduced_mk (e : Expr) :
    exprRwQuotToReduced (Quot.mk _ e) = ⟨toRW e, toRW_reduced e⟩ := rfl

@[simp] theorem exprRwQuotToReduced_reducedToExprRwQuot (w : ReducedWord) :
    exprRwQuotToReduced (reducedToExprRwQuot w) = w := by
  rcases w with ⟨w, hw⟩
  apply Subtype.ext
  simp [reducedToExprRwQuot, exprRwQuotToReduced, toRW_rwToExpr_of_reduced, hw]

@[simp] theorem reducedToExprRwQuot_exprRwQuotToReduced (q : ExprRwQuot) :
    reducedToExprRwQuot (exprRwQuotToReduced q) = q := by
  refine Quot.inductionOn q ?_
  intro e
  change Quot.mk _ (rwToExpr (toRW e)) = Quot.mk _ e
  exact Quot.sound (ExprRwEq.symm (exprRwEq_of_crtc (reach_canon e)))

/-- `Expr/ExprRwEq` is isomorphic to reduced free-group words. -/
noncomputable def exprRwQuotEquivReducedWord : SimpleEquiv ExprRwQuot ReducedWord where
  toFun := exprRwQuotToReduced
  invFun := reducedToExprRwQuot
  left_inv := reducedToExprRwQuot_exprRwQuotToReduced
  right_inv := exprRwQuotToReduced_reducedToExprRwQuot

theorem separation_of_toRW_ne {e₁ e₂ : Expr} (h : toRW e₁ ≠ toRW e₂) :
    ¬ ExprRwEq e₁ e₂ := by
  intro hEq
  exact h (toRW_eq_of_exprRwEq hEq)

/-! ## Local confluence and the diamond property

`R` is *locally confluent* if any two one-step reducts of a term have a common
many-step reduct.  It has the *diamond property* if they have a common one-step
reduct (Baader and Nipkow, "Term Rewriting and All That", Chapter 2).  The diamond
property is the stronger one, and gives confluence without termination
(`confluence_of_diamond`).  A terminating relation has it only if it has no steps
(`no_step_of_diamond_of_termination`).  `CStep` is locally confluent and does not have
the diamond property. -/

/-- Local confluence: the two ends of every one-step peak have a common many-step
reduct. -/
def LocallyConfluent {α : Type _} (R : α → α → Prop) : Prop :=
  ∀ a b c, R a b → R a c → ∃ d, RTC R b d ∧ RTC R c d

/-- The diamond property: the two ends of every one-step peak have a common one-step
reduct. -/
noncomputable def Diamond {α : Type _} (R : α → α → Prop) : Prop :=
  ∀ a b c, R a b → R a c → ∃ d, R b d ∧ R c d

/-- The diamond property implies local confluence.  The converse fails for `CStep`:
see `cstep_locallyConfluent` and `cstep_not_diamond`. -/
theorem diamond_implies_local_confluence {α : Type _} {R : α → α → Prop}
    (hdiamond : Diamond R) :
    ∀ a b c, R a b → R a c → ∃ d, RTC R b d ∧ RTC R c d := by
  intro a b c hab hac
  obtain ⟨d, hbd, hcd⟩ := hdiamond a b c hab hac
  exact ⟨d, RTC.single hbd, RTC.single hcd⟩

/-- Newman's lemma: a terminating, locally confluent relation is confluent. -/
theorem confluence_of_locallyConfluent_of_termination {α : Type _} {R : α → α → Prop}
    (wf : WellFounded (fun y x => R x y))
    (hlocal : LocallyConfluent R) :
    ∀ a b c, RTC R a b → RTC R a c → ∃ d, RTC R b d ∧ RTC R c d :=
  GroupoidTRS.newman_lemma wf hlocal

/-- A relation with the diamond property is confluent.  Termination is not needed. -/
theorem confluence_of_diamond {α : Type _} {R : α → α → Prop} (hdiamond : Diamond R) :
    ∀ a b c, RTC R a b → RTC R a c → ∃ d, RTC R b d ∧ RTC R c d := by
  have strip : ∀ a c, RTC R a c → ∀ b, R a b → ∃ d, RTC R b d ∧ R c d := by
    intro a c hac
    induction hac with
    | refl a => exact fun b hab => ⟨b, .refl b, hab⟩
    | head h _ ih =>
        intro b hab
        obtain ⟨e, hbe, he⟩ := hdiamond _ _ _ hab h
        obtain ⟨d, hed, hcd⟩ := ih e he
        exact ⟨d, .head hbe hed, hcd⟩
  intro a b c hab
  induction hab generalizing c with
  | refl a => exact fun hac => ⟨c, hac, .refl c⟩
  | head h _ ih =>
      intro hac
      obtain ⟨d, hd, hcd⟩ := strip _ _ hac _ h
      obtain ⟨e, hbe, hde⟩ := ih d hd
      exact ⟨e, hbe, .head hcd hde⟩

/-- A terminating relation with the diamond property has no steps: a step `a → b` gives
a step from `b`, and so on without end. -/
theorem no_step_of_diamond_of_termination {α : Type _} {R : α → α → Prop}
    (wf : WellFounded (fun y x => R x y)) (hdiamond : Diamond R) :
    ∀ a b, ¬ R a b := by
  intro a
  induction a using wf.induction with
  | _ a ih =>
      intro b hab
      obtain ⟨d, hbd, -⟩ := hdiamond a b b hab hab
      exact ih b hab d hbd

/-- A terminating relation with the diamond property is confluent.  The two hypotheses
together leave only relations without steps (`no_step_of_diamond_of_termination`), so
use `confluence_of_diamond`, which needs no termination, or
`confluence_of_locallyConfluent_of_termination`, which needs only local confluence. -/
theorem diamond_implies_confluence_of_termination {α : Type _} {R : α → α → Prop}
    (wf : WellFounded (fun y x => R x y))
    (hdiamond : Diamond R) :
    ∀ a b c, RTC R a b → RTC R a c → ∃ d, RTC R b d ∧ RTC R c d :=
  confluence_of_locallyConfluent_of_termination wf
    (diamond_implies_local_confluence hdiamond)

/-- `CStep` is locally confluent. -/
theorem cstep_locallyConfluent : LocallyConfluent CStepProp :=
  local_confluence

/-- The associativity peak on `((p · q) · r) · s`, for four atoms, has no common
reduct in at most one step on each side.  Its ends are `(p · q) · (r · s)` and
`(p · (q · r)) · s`; each has one reduct, and the two reducts differ. -/
theorem cstep_assoc_peak_not_one_step_joinable :
    let p := Expr.atom 0; let q := Expr.atom 1; let r := Expr.atom 2; let s := Expr.atom 3
    CStepProp (.trans (.trans (.trans p q) r) s) (.trans (.trans p q) (.trans r s)) ∧
    CStepProp (.trans (.trans (.trans p q) r) s) (.trans (.trans p (.trans q r)) s) ∧
    ¬ ∃ d, (Expr.trans (.trans p q) (.trans r s) = d ∨
          CStepProp (.trans (.trans p q) (.trans r s)) d) ∧
        (Expr.trans (.trans p (.trans q r)) s = d ∨
          CStepProp (.trans (.trans p (.trans q r)) s) d) := by
  refine ⟨⟨.trans_assoc _ _ _⟩, ⟨.trans_congr_left _ (.trans_assoc _ _ _)⟩, ?_⟩
  have left : ∀ d, CStep (.trans (.trans (.atom 0) (.atom 1)) (.trans (.atom 2) (.atom 3))) d →
      d = .trans (.atom 0) (.trans (.atom 1) (.trans (.atom 2) (.atom 3))) := by
    intro d h
    cases h with
    | trans_assoc => rfl
    | trans_congr_left _ h => cases h with
      | trans_congr_left _ h => cases h
      | trans_congr_right _ h => cases h
    | trans_congr_right _ h => cases h with
      | trans_congr_left _ h => cases h
      | trans_congr_right _ h => cases h
  have right : ∀ d, CStep (.trans (.trans (.atom 0) (.trans (.atom 1) (.atom 2))) (.atom 3)) d →
      d = .trans (.atom 0) (.trans (.trans (.atom 1) (.atom 2)) (.atom 3)) := by
    intro d h
    cases h with
    | trans_assoc => rfl
    | trans_congr_left _ h => cases h with
      | trans_congr_left _ h => cases h
      | trans_congr_right _ h => cases h with
        | trans_congr_left _ h => cases h
        | trans_congr_right _ h => cases h
    | trans_congr_right _ h => cases h
  rintro ⟨d, h₁ | ⟨⟨h₁⟩⟩, h₂ | ⟨⟨h₂⟩⟩⟩
  · subst h₁; cases h₂
  · subst h₁; cases right _ h₂
  · subst h₂; cases left _ h₁
  · cases (left _ h₁).symm.trans (right _ h₂)

/-- `CStep` does not have the diamond property.  No terminating relation with a step
has it; `cstep_assoc_peak_not_one_step_joinable` says more, since it also excludes joins
where one side takes no step. -/
theorem cstep_not_diamond : ¬ Diamond CStepProp := by
  intro h
  obtain ⟨h₁, h₂, h₃⟩ := cstep_assoc_peak_not_one_step_joinable
  obtain ⟨d, hb, hc⟩ := h _ _ _ h₁ h₂
  exact h₃ ⟨d, .inr hb, .inr hc⟩

/-- Local confluence of `CStep` gives confluence, by termination and Newman's lemma.
The hypothesis is not the diamond property, which `CStep` does not have
(`cstep_not_diamond`). -/
theorem cstep_confluence_of_locallyConfluent (hlocal : LocallyConfluent CStepProp) :
    ∀ a b c : Expr, CRTC a b → CRTC a c → ∃ d, CRTC b d ∧ CRTC c d :=
  confluence_of_locallyConfluent_of_termination cstep_termination hlocal

/-- Confluence of `CStep`, deduced from local confluence and termination by Newman's
lemma.  `local_confluence` is itself a corollary of `confluence`, so this is not an
independent proof. -/
theorem cstep_confluence_via_local_confluence :
    ∀ a b c : Expr, CRTC a b → CRTC a c → ∃ d, CRTC b d ∧ CRTC c d :=
  cstep_confluence_of_locallyConfluent cstep_locallyConfluent

/-! ## Bridge to Path-Level Rewriting

The `CStep` confluence result lives on the abstract `Expr` type (untyped
syntax trees).  We now relate it to typed syntax trees over the `Path` type.  There
is no map from raw paths to `Expr`: a raw path does not record how it was built.

### Design note

`Path a b` is a structure: a list of steps with a proof of `a = b`.  Its operations
compute, so the unit laws, associativity, `symm_symm` and `symm_trans_congr` are
equations between raw paths, and the corresponding `Path.Step`s relate a path to
itself.  The inverse laws are not equations: `trans p (symm p)` has twice as many
steps as `p`.  On `Expr` all sides are different terms, and confluence says
something about the rules.

### Typed syntax trees

`PathExpr` is a syntax of typed path expressions whose atoms are arbitrary paths.
Its own relation `PathExpr.Step` is empty, so we define the completed groupoid
rules on it here (`PStep`).  A labelling of paths by numbers turns a typed tree into
an `Expr` (`eraseWith`).  Rewrite steps are mapped to `CStep`s, for every labelling
(`eraseWith_step`), and to rewrites between the evaluated paths (`PStep.eval_rw`).

What the erasure can tell apart depends on the labelling.  If two paths have
different labels, `p · symm q` does not become `refl` (`eraseWith_separates`).  The
map `eraseTypes` gives every atom the same label, so it loses this. -/

/-- One step of the completed groupoid rules on typed syntax trees: the rules of
`CStep`, with endpoints. -/
inductive PStep {A : Type u} : {a b : A} →
    Rewrite.PathExpr A a b → Rewrite.PathExpr A a b → Prop where
  | symm_refl (a : A) : PStep (.symm (.refl a)) (.refl a)
  | symm_symm {a b : A} (p : Rewrite.PathExpr A a b) : PStep (.symm (.symm p)) p
  | trans_refl_left {a b : A} (p : Rewrite.PathExpr A a b) :
      PStep (.trans (.refl a) p) p
  | trans_refl_right {a b : A} (p : Rewrite.PathExpr A a b) :
      PStep (.trans p (.refl b)) p
  | trans_symm {a b : A} (p : Rewrite.PathExpr A a b) :
      PStep (.trans p (.symm p)) (.refl a)
  | symm_trans {a b : A} (p : Rewrite.PathExpr A a b) :
      PStep (.trans (.symm p) p) (.refl b)
  | symm_trans_congr {a b c : A} (p : Rewrite.PathExpr A a b)
      (q : Rewrite.PathExpr A b c) :
      PStep (.symm (.trans p q)) (.trans (.symm q) (.symm p))
  | trans_assoc {a b c d : A} (p : Rewrite.PathExpr A a b)
      (q : Rewrite.PathExpr A b c) (r : Rewrite.PathExpr A c d) :
      PStep (.trans (.trans p q) r) (.trans p (.trans q r))
  | trans_cancel_left {a b c : A} (p : Rewrite.PathExpr A a b)
      (q : Rewrite.PathExpr A a c) :
      PStep (.trans p (.trans (.symm p) q)) q
  | trans_cancel_right {a b c : A} (p : Rewrite.PathExpr A a b)
      (q : Rewrite.PathExpr A b c) :
      PStep (.trans (.symm p) (.trans p q)) q
  | symm_congr {a b : A} {p q : Rewrite.PathExpr A a b} :
      PStep p q → PStep (.symm p) (.symm q)
  | trans_congr_left {a b c : A} {p q : Rewrite.PathExpr A a b}
      (r : Rewrite.PathExpr A b c) :
      PStep p q → PStep (.trans p r) (.trans q r)
  | trans_congr_right {a b c : A} (p : Rewrite.PathExpr A a b)
      {q r : Rewrite.PathExpr A b c} :
      PStep q r → PStep (.trans p q) (.trans p r)

/-- The equivalence relation generated by `PStep`. -/
inductive PRwEq {A : Type u} {a b : A} :
    Rewrite.PathExpr A a b → Rewrite.PathExpr A a b → Prop where
  | refl (e : Rewrite.PathExpr A a b) : PRwEq e e
  | step {e₁ e₂ : Rewrite.PathExpr A a b} : PStep e₁ e₂ → PRwEq e₁ e₂
  | symm {e₁ e₂ : Rewrite.PathExpr A a b} : PRwEq e₁ e₂ → PRwEq e₂ e₁
  | trans {e₁ e₂ e₃ : Rewrite.PathExpr A a b} :
      PRwEq e₁ e₂ → PRwEq e₂ e₃ → PRwEq e₁ e₃

/-- A step between syntax trees gives a rewrite between the paths they denote. -/
theorem PStep.eval_rw {A : Type u} {a b : A} {e e' : Rewrite.PathExpr A a b}
    (h : PStep e e') : Path.Rw e.eval e'.eval := by
  induction h with
  | symm_refl a => exact Path.rw_of_step (Path.Step.symm_refl a)
  | symm_symm p => exact Path.rw_of_step (Path.Step.symm_symm p.eval)
  | trans_refl_left p => exact Path.rw_of_step (Path.Step.trans_refl_left p.eval)
  | trans_refl_right p => exact Path.rw_of_step (Path.Step.trans_refl_right p.eval)
  | trans_symm p => exact Path.rw_of_step (Path.Step.trans_symm p.eval)
  | symm_trans p => exact Path.rw_of_step (Path.Step.symm_trans p.eval)
  | symm_trans_congr p q =>
      exact Path.rw_of_step (Path.Step.symm_trans_congr p.eval q.eval)
  | trans_assoc p q r =>
      exact Path.rw_of_step (Path.Step.trans_assoc p.eval q.eval r.eval)
  | trans_cancel_left p q =>
      exact Path.rw_of_step (Path.Step.trans_cancel_left p.eval q.eval)
  | trans_cancel_right p q =>
      exact Path.rw_of_step (Path.Step.trans_cancel_right p.eval q.eval)
  | symm_congr _ ih => exact Path.rw_symm_congr ih
  | trans_congr_left r _ ih => exact Path.rw_trans_congr_left r.eval ih
  | trans_congr_right p _ ih => exact Path.rw_trans_congr_right p.eval ih

/-- Forget the endpoints of a typed tree and replace each atom by its label. -/
def eraseWith {A : Type u} (label : ∀ {a b : A}, Path a b → Nat) :
    {a b : A} → Rewrite.PathExpr A a b → Expr
  | _, _, .atom p => .atom (label p)
  | _, _, .refl _ => .refl
  | _, _, .symm e => .symm (eraseWith label e)
  | _, _, .trans e₁ e₂ => .trans (eraseWith label e₁) (eraseWith label e₂)

/-- Erasure sends a step to a `CStep`, whatever the labelling. -/
theorem eraseWith_step {A : Type u} (label : ∀ {a b : A}, Path a b → Nat)
    {a b : A} {e e' : Rewrite.PathExpr A a b} (h : PStep e e') :
    CStepProp (eraseWith label e) (eraseWith label e') := by
  induction h with
  | symm_refl _ => exact ⟨.symm_refl⟩
  | symm_symm _ => exact ⟨.symm_symm _⟩
  | trans_refl_left _ => exact ⟨.trans_refl_left _⟩
  | trans_refl_right _ => exact ⟨.trans_refl_right _⟩
  | trans_symm _ => exact ⟨.trans_symm _⟩
  | symm_trans _ => exact ⟨.symm_trans _⟩
  | symm_trans_congr _ _ => exact ⟨.symm_trans_congr _ _⟩
  | trans_assoc _ _ _ => exact ⟨.trans_assoc _ _ _⟩
  | trans_cancel_left _ _ => exact ⟨.trans_cancel_left _ _⟩
  | trans_cancel_right _ _ => exact ⟨.trans_cancel_right _ _⟩
  | symm_congr _ ih => obtain ⟨s⟩ := ih; exact ⟨.symm_congr s⟩
  | trans_congr_left _ _ ih => obtain ⟨s⟩ := ih; exact ⟨.trans_congr_left _ s⟩
  | trans_congr_right _ _ ih => obtain ⟨s⟩ := ih; exact ⟨.trans_congr_right _ s⟩

/-- The steps on typed trees terminate, because their erasures do. -/
theorem pstep_termination {A : Type u} (a b : A) :
    WellFounded (fun e' e : Rewrite.PathExpr A a b => PStep e e') :=
  Subrelation.wf (fun h => eraseWith_step (fun _ => 0) h)
    (InvImage.wf (eraseWith fun _ => 0) cstep_termination)

/-- Two typed trees joined by a zigzag of steps have joinable erasures. -/
theorem eraseWith_joinable {A : Type u} (label : ∀ {a b : A}, Path a b → Nat)
    {a b : A} {e e' : Rewrite.PathExpr A a b} (h : PRwEq e e') :
    ∃ d, CRTC (eraseWith label e) d ∧ CRTC (eraseWith label e') d := by
  refine church_rosser _ _ ?_
  induction h with
  | refl _ => rfl
  | step h => obtain ⟨s⟩ := eraseWith_step label h; exact toRW_invariant s
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- If `p` and `q` have different labels, the erasure of `p · symm q` is not
equivalent to `refl`. -/
theorem eraseWith_separates {A : Type u} (label : ∀ {a b : A}, Path a b → Nat)
    {a b : A} {p q : Path a b} (h : label p ≠ label q) :
    ¬ ExprRwEq (eraseWith label (.trans (.atom p) (.symm (.atom q)))) .refl := by
  apply separation_of_toRW_ne
  simp [eraseWith, toRW, rwInv, rwAppend, prepend, Gen.inv, h]

/-- Distinct parallel paths `p` and `q`, taken as atoms, give trees `p · symm q` and
`refl` that no zigzag of steps joins. -/
theorem pstep_separates_atoms {A : Type u} {a b : A} {p q : Path a b} (h : p ≠ q) :
    ¬ PRwEq
      (.trans (.atom p) (.symm (.atom q)) : Rewrite.PathExpr A a a) (.refl a) := by
  classical
  intro hz
  let label : ∀ {x y : A}, Path x y → Nat := fun {x y} r =>
    if (⟨x, y, r⟩ : Σ x y : A, Path x y) = ⟨a, b, p⟩ then 1 else 0
  have hne : label p ≠ label q := by
    have hqp : ¬ q = p := fun e => h e.symm
    simp [label, hqp]
  refine eraseWith_separates label hne ((toRW_eq_iff_exprRwEq _ _).1 ?_)
  exact (toRW_characterizes_joinability _ _).2 (eraseWith_joinable label hz)

/-- Forget the endpoints of a typed tree and send every atom to `Expr.atom 0`.

This keeps only the shape of the tree.  Steps are still sent to `CStep`s
(`eraseTypes_eq_eraseWith`, `eraseWith_step`), but the converse fails: `p · symm q`
becomes an expression that reduces to `refl` for any two parallel paths `p` and `q`
(`eraseTypes_collapses`).  Use `eraseWith` with a labelling to keep atoms apart. -/
noncomputable def eraseTypes {A : Type _} {a b : A} :
    Rewrite.PathExpr A a b → Expr
  | .atom _ => .atom 0
  | .refl _ => .refl
  | .symm e => .symm (eraseTypes e)
  | .trans e₁ e₂ => .trans (eraseTypes e₁) (eraseTypes e₂)

/-- `eraseTypes` is erasure along the constant labelling. -/
theorem eraseTypes_eq_eraseWith {A : Type u} {a b : A} (e : Rewrite.PathExpr A a b) :
    eraseTypes e = eraseWith (fun _ => 0) e := by
  induction e with
  | atom _ => rfl
  | refl _ => rfl
  | symm _ ih => simp only [eraseTypes, eraseWith, ih]
  | trans _ _ ih₁ ih₂ => simp only [eraseTypes, eraseWith, ih₁, ih₂]

/-- `eraseTypes` confuses atoms: the erasure of `p · symm q` reduces to `refl` for all
parallel paths `p` and `q`.  Compare `pstep_separates_atoms`. -/
theorem eraseTypes_collapses {A : Type u} {a b : A} (p q : Path a b) :
    CRTC (eraseTypes (.trans (.atom p) (.symm (.atom q)))) .refl :=
  RTC.single ⟨.trans_symm (.atom 0)⟩

/-- The abstract confluence theorem instantiated as an existential on Expr. -/
theorem cstep_confluent : ∀ a b c : Expr,
    CRTC a b → CRTC a c → ∃ d, CRTC b d ∧ CRTC c d :=
  confluence

/-- CStep termination: the completed groupoid TRS is well-founded. -/
theorem cstep_wf : WellFounded (fun q p : Expr => CStepProp p q) :=
  cstep_termination

end ComputationalPaths.Path.Rewrite.GroupoidConfluence
