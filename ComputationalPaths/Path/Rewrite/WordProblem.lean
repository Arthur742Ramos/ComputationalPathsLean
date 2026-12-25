/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Rewrite.GroupoidConfluence

/-!
# The word problem for the groupoid rules

`normalForm` sends an expression to a reduced word in signed letters: first the word of all
letters, then cancellation.  `groupoidRwEq_iff_normalForm` shows that two expressions have
the same normal form if and only if they are related by the equivalence closure of the
completed groupoid rules (`GroupoidRwEq`), so comparing normal forms decides that relation
(`decideGroupoidRwEq_spec`).
-/

namespace ComputationalPaths.Path.Confluence

open ComputationalPaths
open ComputationalPaths.Path

universe u

/-- Groupoid-fragment paths built from generators, identity, inverse, and composition. -/
inductive Expr : Type
  | atom : Nat → Expr
  | refl : Expr
  | symm : Expr → Expr
  | trans : Expr → Expr → Expr
  deriving DecidableEq, Repr

/-- Signed generators used in normal forms. -/
inductive Letter : Type
  | pos : Nat → Letter
  | neg : Nat → Letter
  deriving DecidableEq, Repr

namespace Letter

/-- The inverse letter. -/
noncomputable def inv : Letter → Letter
  | .pos n => .neg n
  | .neg n => .pos n

theorem inv_inv (g : Letter) : inv (inv g) = g := by
  cases g <;> rfl

end Letter

/-- Reduced words: no adjacent inverse pair. -/
noncomputable def Normal : List Letter → Prop
  | [] => True
  | [_] => True
  | g :: h :: t => Letter.inv g ≠ h ∧ Normal (h :: t)

/-- Prepend one letter, canceling when an inverse pair appears at the boundary. -/
noncomputable def push (g : Letter) : List Letter → List Letter
  | [] => [g]
  | h :: t => if Letter.inv g = h then t else g :: h :: t

theorem push_length_le (g : Letter) (w : List Letter) :
    (push g w).length ≤ w.length + 1 := by
  cases w with
  | nil =>
      simp [push]
  | cons h t =>
      by_cases hc : Letter.inv g = h
      · simp [push, hc]; omega
      · simp [push, hc]

theorem push_preserves_normal (g : Letter) :
    ∀ {w : List Letter}, Normal w → Normal (push g w)
  | [], _ => by
      simp [push, Normal]
  | [h], _ => by
      by_cases hc : Letter.inv g = h
      · simp [push, hc, Normal]
      · simp [push, hc, Normal]
  | h :: h₂ :: t, hw => by
      rcases hw with ⟨hstep, htail⟩
      by_cases hc : Letter.inv g = h
      · simpa [push, hc] using htail
      · have hnormal : Normal (h :: h₂ :: t) := by
          exact ⟨hstep, htail⟩
        simpa [push, hc, Normal] using And.intro hc hnormal

/-- Innermost normalization on words (right-associated recursive reduction). -/
noncomputable def reduceWord : List Letter → List Letter
  | [] => []
  | g :: w => push g (reduceWord w)

theorem reduceWord_normal : ∀ w : List Letter, Normal (reduceWord w)
  | [] => by
      simp [reduceWord, Normal]
  | g :: w => by
      exact push_preserves_normal g (reduceWord_normal w)

theorem reduceWord_length_le : ∀ w : List Letter, (reduceWord w).length ≤ w.length
  | [] => by
      simp [reduceWord]
  | g :: w => by
      calc
        (reduceWord (g :: w)).length
            = (push g (reduceWord w)).length := by
                simp [reduceWord]
        _ ≤ (reduceWord w).length + 1 := push_length_le g (reduceWord w)
        _ ≤ w.length + 1 := Nat.succ_le_succ (reduceWord_length_le w)
        _ = (g :: w).length := by
              simp

theorem reduceWord_measure_drop (g : Letter) (w : List Letter) :
    (reduceWord w).length < (g :: w).length := by
  exact Nat.lt_succ_of_le (reduceWord_length_le w)

/-- Syntax-level words before cancellation. -/
noncomputable def rawWord : Expr → List Letter
  | .atom n => [.pos n]
  | .refl => []
  | .symm p => (rawWord p).reverse.map Letter.inv
  | .trans p q => rawWord p ++ rawWord q

/-- Innermost strategy: normalize subterms before reducing the parent term. -/
noncomputable def normalizeInnermost : Expr → List Letter
  | .atom n => [.pos n]
  | .refl => []
  | .symm p => reduceWord ((normalizeInnermost p).reverse.map Letter.inv)
  | .trans p q => reduceWord (normalizeInnermost p ++ normalizeInnermost q)

/-- Outermost strategy: flatten first, then normalize once. -/
noncomputable def normalizeOutermost (p : Expr) : List Letter :=
  reduceWord (rawWord p)

/-- The two strategies for normalizing an expression. -/
inductive ReductionStrategy
  | innermost
  | outermost
  deriving DecidableEq, Repr

/-- Normalize an expression to a word with the given strategy. -/
noncomputable def normalizeWith : ReductionStrategy → Expr → List Letter
  | .innermost => normalizeInnermost
  | .outermost => normalizeOutermost

/-- Canonical normal form used to solve the word problem. -/
noncomputable def normalForm (p : Expr) : List Letter :=
  normalizeWith .outermost p

theorem normalizeInnermost_normal (p : Expr) : Normal (normalizeInnermost p) := by
  induction p with
  | atom n =>
      simp [normalizeInnermost, Normal]
  | refl =>
      simp [normalizeInnermost, Normal]
  | symm p ih =>
      simpa [normalizeInnermost] using
        (reduceWord_normal ((normalizeInnermost p).reverse.map Letter.inv))
  | trans p q ihp ihq =>
      simpa [normalizeInnermost] using
        (reduceWord_normal (normalizeInnermost p ++ normalizeInnermost q))

theorem normalizeOutermost_normal (p : Expr) : Normal (normalizeOutermost p) := by
  simpa [normalizeOutermost] using reduceWord_normal (rawWord p)

theorem normalizeWith_normal (s : ReductionStrategy) (p : Expr) :
    Normal (normalizeWith s p) := by
  cases s with
  | innermost => simpa [normalizeWith] using normalizeInnermost_normal p
  | outermost => simpa [normalizeWith] using normalizeOutermost_normal p

/-! ## Rewrite equality -/

/-- The same expression in the syntax of `GroupoidTRS.lean`, on which the rules are
defined. -/
def Expr.toTRS : Expr → Rewrite.GroupoidTRS.Expr
  | .atom n => .atom n
  | .refl => .refl
  | .symm p => .symm p.toTRS
  | .trans p q => .trans p.toTRS q.toTRS

/-- Rewrite equality: the equivalence closure of the completed groupoid rules `CStep`,
which apply anywhere in an expression. -/
def GroupoidRwEq (p q : Expr) : Prop :=
  Rewrite.GroupoidConfluence.ExprRwEq p.toTRS q.toTRS

section NormalForm

open Rewrite.GroupoidConfluence

/-- A letter as a signed generator. -/
def Letter.toGen : Letter → Gen
  | .pos n => .pos n
  | .neg n => .neg n

theorem Letter.toGen_injective {g h : Letter} (e : g.toGen = h.toGen) : g = h := by
  cases g <;> cases h <;> cases e <;> rfl

theorem Letter.toGen_inv (g : Letter) : g.inv.toGen = g.toGen.inv := by cases g <;> rfl

theorem map_push (g : Letter) (w : List Letter) :
    (push g w).map Letter.toGen = prepend g.toGen (w.map Letter.toGen) := by
  cases w with
  | nil => rfl
  | cons h t =>
      by_cases e : g.inv = h
      · subst e
        simp [push, prepend, Letter.toGen_inv]
      · have e' : ¬ g.toGen.inv = h.toGen := fun k =>
          e (Letter.toGen_injective ((Letter.toGen_inv g).trans k))
        simp [push, prepend, e, e']

/-- Cancellation in a list of signed generators. -/
def reduceGen : List Gen → List Gen
  | [] => []
  | g :: w => prepend g (reduceGen w)

theorem map_reduceWord (w : List Letter) :
    (reduceWord w).map Letter.toGen = reduceGen (w.map Letter.toGen) := by
  induction w with
  | nil => rfl
  | cons g w ih => rw [reduceWord, map_push, ih]; rfl

theorem reduceGen_reduced : ∀ w : List Gen, Reduced (reduceGen w)
  | [] => reduced_nil
  | g :: w => prepend_reduced g _ (reduceGen_reduced w)

theorem reduceGen_append (w₁ w₂ : List Gen) :
    reduceGen (w₁ ++ w₂) = rwAppend (reduceGen w₁) (reduceGen w₂) := by
  induction w₁ with
  | nil => rfl
  | cons g w ih =>
      show prepend g (reduceGen (w ++ w₂)) = _
      rw [ih, ← rwAppend_prepend g _ _ (reduceGen_reduced w) (reduceGen_reduced w₂)]
      rfl

theorem reduceGen_inv (w : List Gen) :
    reduceGen (w.reverse.map Gen.inv) = rwInv (reduceGen w) := by
  induction w with
  | nil => rfl
  | cons g w ih =>
      rw [List.reverse_cons, List.map_append, reduceGen_append, ih, reduceGen,
        rwInv_prepend g _ (reduceGen_reduced w)]
      rfl

theorem map_rawWord : ∀ p : Expr, reduceGen ((rawWord p).map Letter.toGen) = toRW p.toTRS
  | .atom _ => rfl
  | .refl => rfl
  | .symm p => by
      have e : ((rawWord p).reverse.map Letter.inv).map Letter.toGen =
          ((rawWord p).map Letter.toGen).reverse.map Gen.inv := by
        simp [List.map_reverse, List.map_map, Function.comp_def, Letter.toGen_inv]
      show reduceGen (((rawWord p).reverse.map Letter.inv).map Letter.toGen) = _
      rw [e, reduceGen_inv, map_rawWord p]
      rfl
  | .trans p q => by
      show reduceGen ((rawWord p ++ rawWord q).map Letter.toGen) = _
      rw [List.map_append, reduceGen_append, map_rawWord p, map_rawWord q]
      rfl

/-- The normal form is the reduced word that `GroupoidConfluence.toRW` computes. -/
theorem map_normalForm (p : Expr) : (normalForm p).map Letter.toGen = toRW p.toTRS := by
  show (reduceWord (rawWord p)).map Letter.toGen = _
  rw [map_reduceWord, map_rawWord]

theorem map_toGen_injective : ∀ {w₁ w₂ : List Letter},
    w₁.map Letter.toGen = w₂.map Letter.toGen → w₁ = w₂
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | g :: w₁, h :: w₂, e => by
      have e := List.cons.inj e
      rw [Letter.toGen_injective e.1, map_toGen_injective e.2]

/-- **Two expressions are rewrite-equal if and only if they have the same normal form.** -/
theorem groupoidRwEq_iff_normalForm (p q : Expr) :
    GroupoidRwEq p q ↔ normalForm p = normalForm q := by
  rw [GroupoidRwEq, ← toRW_eq_iff_exprRwEq, ← map_normalForm, ← map_normalForm]
  exact ⟨map_toGen_injective, fun h => h ▸ rfl⟩

end NormalForm

/-- Rewrite equality is decidable, by comparing normal forms. -/
noncomputable instance groupoidRwEq_decidable (p q : Expr) : Decidable (GroupoidRwEq p q) :=
  decidable_of_iff _ (groupoidRwEq_iff_normalForm p q).symm

/-- Compare the normal forms of two expressions. -/
noncomputable def decideGroupoidRwEq (p q : Expr) : Bool :=
  decide (normalForm p = normalForm q)

/-- Comparing normal forms decides rewrite equality. -/
theorem decideGroupoidRwEq_spec (p q : Expr) :
    decideGroupoidRwEq p q = true ↔ GroupoidRwEq p q := by
  rw [groupoidRwEq_iff_normalForm, decideGroupoidRwEq, decide_eq_true_iff]

/-- Complexity measure used for explicit termination arguments on expressions. -/
noncomputable def exprComplexity : Expr → Nat
  | .atom _ => 1
  | .refl => 1
  | .symm p => exprComplexity p + 1
  | .trans p q => exprComplexity p + exprComplexity q + 1

theorem exprComplexity_symm_lt (p : Expr) :
    exprComplexity p < exprComplexity (.symm p) := by
  simp [exprComplexity]

theorem exprComplexity_trans_left_lt (p q : Expr) :
    exprComplexity p < exprComplexity (.trans p q) := by
  simp [exprComplexity]; omega

theorem exprComplexity_trans_right_lt (p q : Expr) :
    exprComplexity q < exprComplexity (.trans p q) := by
  simp [exprComplexity]; omega

theorem normalization_word_wf :
    WellFounded (fun w₁ w₂ : List Letter => w₁.length < w₂.length) :=
  InvImage.wf List.length Nat.lt_wfRel.wf

theorem normalization_expr_wf :
    WellFounded (fun p q : Expr => exprComplexity p < exprComplexity q) :=
  InvImage.wf exprComplexity Nat.lt_wfRel.wf

/-- Interpret a reduced-word letter as a loop path. -/
noncomputable def letterPath {A : Type u} {a : A} (ρ : Nat → Path a a) : Letter → Path a a
  | .pos n => ρ n
  | .neg n => Path.symm (ρ n)

/-- Interpret a word as an iterated composition of loop paths. -/
noncomputable def evalWord {A : Type u} {a : A} (ρ : Nat → Path a a) : List Letter → Path a a
  | [] => Path.refl a
  | g :: w => Path.trans (letterPath ρ g) (evalWord ρ w)

/-- A letter followed by its inverse cancels, up to rewrite equivalence. -/
noncomputable def evalWord_cancel_pos_neg {A : Type u} {a : A}
    (ρ : Nat → Path a a) (n : Nat) (w : List Letter) :
    RwEq (evalWord ρ (.pos n :: .neg n :: w)) (evalWord ρ w) := by
  have hAssoc :
      RwEq
        (Path.trans (ρ n) (Path.trans (Path.symm (ρ n)) (evalWord ρ w)))
        (Path.trans (Path.trans (ρ n) (Path.symm (ρ n))) (evalWord ρ w)) := by
    exact rweq_symm (rweq_tt (ρ n) (Path.symm (ρ n)) (evalWord ρ w))
  have hCancel :
      RwEq
        (Path.trans (Path.trans (ρ n) (Path.symm (ρ n))) (evalWord ρ w))
        (Path.trans (Path.refl a) (evalWord ρ w)) :=
    rweq_trans_congr_left (evalWord ρ w) (rweq_cmpA_inv_right (ρ n))
  have hUnit :
      RwEq (Path.trans (Path.refl a) (evalWord ρ w)) (evalWord ρ w) :=
    rweq_cmpA_refl_left (evalWord ρ w)
  simpa [evalWord, letterPath] using rweq_trans hAssoc (rweq_trans hCancel hUnit)

/-- An inverse letter followed by the letter cancels, up to rewrite equivalence. -/
noncomputable def evalWord_cancel_neg_pos {A : Type u} {a : A}
    (ρ : Nat → Path a a) (n : Nat) (w : List Letter) :
    RwEq (evalWord ρ (.neg n :: .pos n :: w)) (evalWord ρ w) := by
  have hAssoc :
      RwEq
        (Path.trans (Path.symm (ρ n)) (Path.trans (ρ n) (evalWord ρ w)))
        (Path.trans (Path.trans (Path.symm (ρ n)) (ρ n)) (evalWord ρ w)) := by
    exact rweq_symm (rweq_tt (Path.symm (ρ n)) (ρ n) (evalWord ρ w))
  have hCancel :
      RwEq
        (Path.trans (Path.trans (Path.symm (ρ n)) (ρ n)) (evalWord ρ w))
        (Path.trans (Path.refl a) (evalWord ρ w)) :=
    rweq_trans_congr_left (evalWord ρ w) (rweq_cmpA_inv_left (ρ n))
  have hUnit :
      RwEq (Path.trans (Path.refl a) (evalWord ρ w)) (evalWord ρ w) :=
    rweq_cmpA_refl_left (evalWord ρ w)
  simpa [evalWord, letterPath] using rweq_trans hAssoc (rweq_trans hCancel hUnit)

end ComputationalPaths.Path.Confluence
