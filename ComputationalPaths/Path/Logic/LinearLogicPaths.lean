/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core

/-!
# Linear Logic

Formulas of linear logic with their involutive negation, two models, and a size.

* `LProp.neg_neg`: negation is an involution; `neg_neg_path` and
  `quad_neg_path` record the eliminations as computational paths.
* `LProp.size_neg`: negation keeps the size of a formula.
* Phase spaces: the orthogonality closure, and an interpretation of every
  formula as a fact (`PhaseSpace.interp_isFact`) in which the negation of a
  formula denotes the orthogonal of its denotation (`PhaseSpace.interp_neg`).
* Coherence spaces: cliques, the dual space, `dual.dual` has the original
  coherence relation, and a clique meets a clique of the dual in at most one
  token.

There is no sequent calculus here.

## References

- Girard, "Linear Logic"
- Troelstra, "Lectures on Linear Logic"
-/

namespace ComputationalPaths
namespace Path
namespace Logic
namespace LinearLogicPaths

universe u

open ComputationalPaths.Path

/-! ## Linear Logic Propositions -/

/-- Linear logic propositions. -/
inductive LProp (n : Nat) where
  | var : Fin n → LProp n
  | negVar : Fin n → LProp n
  | tensor : LProp n → LProp n → LProp n
  | par : LProp n → LProp n → LProp n
  | with_ : LProp n → LProp n → LProp n
  | plus : LProp n → LProp n → LProp n
  | one : LProp n
  | bot : LProp n
  | top : LProp n
  | zero : LProp n
  | ofCourse : LProp n → LProp n
  | whyNot : LProp n → LProp n
deriving DecidableEq

/-- Linear negation (De Morgan dual). -/
noncomputable def LProp.neg {n : Nat} : LProp n → LProp n
  | var i => negVar i
  | negVar i => var i
  | tensor A B => par (neg A) (neg B)
  | par A B => tensor (neg A) (neg B)
  | with_ A B => plus (neg A) (neg B)
  | plus A B => with_ (neg A) (neg B)
  | one => bot
  | bot => one
  | top => zero
  | zero => top
  | ofCourse A => whyNot (neg A)
  | whyNot A => ofCourse (neg A)

/-- Double negation is identity for linear logic. -/
theorem LProp.neg_neg {n : Nat} (A : LProp n) : A.neg.neg = A := by
  induction A with
  | var _ => rfl
  | negVar _ => rfl
  | tensor A B ihA ihB => simp [neg, ihA, ihB]
  | par A B ihA ihB => simp [neg, ihA, ihB]
  | with_ A B ihA ihB => simp [neg, ihA, ihB]
  | plus A B ihA ihB => simp [neg, ihA, ihB]
  | one => rfl
  | bot => rfl
  | top => rfl
  | zero => rfl
  | ofCourse A ih => simp [neg, ih]
  | whyNot A ih => simp [neg, ih]

/-! ## Negation paths -/

/-- The rewrite step eliminating a double negation. -/
inductive LNegStep (n : Nat) : LProp n → LProp n → Type where
  | neg_neg (A : LProp n) : LNegStep n A.neg.neg A

/-- Convert a negation rewrite step to a Path. -/
noncomputable def LNegStep.toPath {n : Nat} {a b : LProp n} :
    LNegStep n a b → Path a b
  | .neg_neg A => Path.stepChain (LProp.neg_neg A)

/-- Double negation elimination as a path. -/
noncomputable def neg_neg_path {n : Nat} (A : LProp n) : Path A.neg.neg A :=
  (LNegStep.neg_neg A).toPath

/-- Quadruple negation elimination, in two steps. -/
noncomputable def quad_neg_path {n : Nat} (A : LProp n) :
    Path A.neg.neg.neg.neg A :=
  Path.trans
    (Path.congrArg LProp.neg (Path.congrArg LProp.neg (neg_neg_path A)))
    (neg_neg_path A)

/-! ## Size -/

/-- Number of connectives, constants and literals in a formula. -/
noncomputable def LProp.size {n : Nat} : LProp n → Nat
  | var _ => 1
  | negVar _ => 1
  | tensor A B => 1 + size A + size B
  | par A B => 1 + size A + size B
  | with_ A B => 1 + size A + size B
  | plus A B => 1 + size A + size B
  | one => 1
  | bot => 1
  | top => 1
  | zero => 1
  | ofCourse A => 1 + size A
  | whyNot A => 1 + size A

/-- Negation preserves the size of a formula. -/
theorem LProp.size_neg {n : Nat} (A : LProp n) : A.neg.size = A.size := by
  induction A with
  | var _ => rfl
  | negVar _ => rfl
  | tensor A B ihA ihB => simp only [neg, size, ihA, ihB]
  | par A B ihA ihB => simp only [neg, size, ihA, ihB]
  | with_ A B ihA ihB => simp only [neg, size, ihA, ihB]
  | plus A B ihA ihB => simp only [neg, size, ihA, ihB]
  | one => rfl
  | bot => rfl
  | top => rfl
  | zero => rfl
  | ofCourse A ih => simp only [neg, size, ih]
  | whyNot A ih => simp only [neg, size, ih]

/-! ## Phase Semantics -/

/-- A phase space: a commutative monoid with a distinguished set (pole). -/
structure PhaseSpace where
  carrier : Type u
  mul : carrier → carrier → carrier
  e : carrier
  pole : carrier → Prop
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_e : ∀ a, mul a e = a

/-- Orthogonal of a set in a phase space. -/
noncomputable def PhaseSpace.orth (P : PhaseSpace) (S : P.carrier → Prop) : P.carrier → Prop :=
  fun a => ∀ b, S b → P.pole (P.mul a b)

/-- Double orthogonal closure. -/
noncomputable def PhaseSpace.biorth (P : PhaseSpace) (S : P.carrier → Prop) : P.carrier → Prop :=
  P.orth (P.orth S)

/-- Orthogonal is antitone. -/
theorem PhaseSpace.orth_antitone (P : PhaseSpace) (S T : P.carrier → Prop)
    (h : ∀ a, S a → T a) : ∀ a, P.orth T a → P.orth S a := by
  intro a hT b hSb
  exact hT b (h b hSb)

/-- S ⊆ S⊥⊥. -/
theorem PhaseSpace.le_biorth (P : PhaseSpace) (S : P.carrier → Prop) :
    ∀ a, S a → P.biorth S a := by
  intro a ha b hb
  rw [P.mul_comm]
  exact hb a ha

/-- S⊥⊥⊥ = S⊥. -/
theorem PhaseSpace.orth_biorth (P : PhaseSpace) (S : P.carrier → Prop) :
    ∀ a, P.orth (P.biorth S) a ↔ P.orth S a := by
  intro a
  constructor
  · intro h b hSb
    exact h b (P.le_biorth S b hSb)
  · exact P.le_biorth (P.orth S) a

/-- A fact is a set containing its double orthogonal. -/
def PhaseSpace.IsFact (P : PhaseSpace) (S : P.carrier → Prop) : Prop :=
  ∀ a, P.biorth S a → S a

/-- Every orthogonal is a fact. -/
theorem PhaseSpace.orth_isFact (P : PhaseSpace) (S : P.carrier → Prop) :
    P.IsFact (P.orth S) :=
  fun a h => (P.orth_biorth S a).1 h

/-- A fact equals its double orthogonal. -/
noncomputable def PhaseSpace.biorthFactPath (P : PhaseSpace) {S : P.carrier → Prop}
    (h : P.IsFact S) : Path (P.biorth S) S :=
  Path.stepChain (funext fun a => propext ⟨h a, P.le_biorth S a⟩)

/-- The orthogonal of the double orthogonal is the orthogonal, as sets. -/
noncomputable def PhaseSpace.orthBiorthPath (P : PhaseSpace) (S : P.carrier → Prop) :
    Path (P.orth (P.biorth S)) (P.orth S) :=
  Path.stepChain (funext fun a => propext (P.orth_biorth S a))

/-- The orthogonal of a union is the intersection of the orthogonals. -/
noncomputable def PhaseSpace.orthUnionPath (P : PhaseSpace) (S T : P.carrier → Prop) :
    Path (P.orth (fun a => S a ∨ T a)) (fun a => P.orth S a ∧ P.orth T a) :=
  Path.stepChain (funext fun _ => propext
    ⟨fun h => ⟨fun b hb => h b (Or.inl hb), fun b hb => h b (Or.inr hb)⟩,
      fun h b hb => hb.elim (h.1 b) (h.2 b)⟩)

/-- The pole is a fact: it is the orthogonal of the unit. -/
theorem PhaseSpace.pole_isFact (P : PhaseSpace) : P.IsFact P.pole := by
  have h : P.orth (fun a => a = P.e) = P.pole := by
    funext a
    apply propext
    constructor
    · intro ha
      have := ha P.e rfl
      rwa [P.mul_e] at this
    · intro ha b hb
      rw [hb, P.mul_e]
      exact ha
  exact h ▸ P.orth_isFact _

/-- The elementwise products of two sets. -/
def PhaseSpace.prod (P : PhaseSpace) (S T : P.carrier → Prop) : P.carrier → Prop :=
  fun z => ∃ x y, S x ∧ T y ∧ z = P.mul x y

/-- The idempotents belonging to `1`, used to interpret the exponentials. -/
def PhaseSpace.Idem (P : PhaseSpace) (a : P.carrier) : Prop :=
  P.mul a a = a ∧ P.orth P.pole a

/-- A valuation sends each variable to a fact. -/
structure PhaseSpace.Valuation (P : PhaseSpace.{u}) (n : Nat) where
  val : Fin n → P.carrier → Prop
  isFact : ∀ i, P.IsFact (val i)

/-- The interpretation of a formula in a phase space. -/
noncomputable def PhaseSpace.interp (P : PhaseSpace.{u}) {n : Nat} (V : P.Valuation n) :
    LProp n → P.carrier → Prop
  | .var i => V.val i
  | .negVar i => P.orth (V.val i)
  | .tensor A B => P.biorth (P.prod (P.interp V A) (P.interp V B))
  | .par A B => P.orth (P.prod (P.orth (P.interp V A)) (P.orth (P.interp V B)))
  | .with_ A B => fun a => P.interp V A a ∧ P.interp V B a
  | .plus A B => P.biorth (fun a => P.interp V A a ∨ P.interp V B a)
  | .one => P.orth P.pole
  | .bot => P.pole
  | .top => fun _ => True
  | .zero => P.orth (fun _ => True)
  | .ofCourse A => P.biorth (fun a => P.interp V A a ∧ P.Idem a)
  | .whyNot A => P.orth (fun a => P.orth (P.interp V A) a ∧ P.Idem a)

/-- Every formula denotes a fact. -/
theorem PhaseSpace.interp_isFact (P : PhaseSpace.{u}) {n : Nat} (V : P.Valuation n)
    (A : LProp n) : P.IsFact (P.interp V A) := by
  induction A with
  | var i => exact V.isFact i
  | negVar i => exact P.orth_isFact _
  | tensor A B _ _ => exact P.orth_isFact _
  | par A B _ _ => exact P.orth_isFact _
  | with_ A B ihA ihB =>
      intro a h
      exact ⟨ihA a (P.orth_antitone _ _ (P.orth_antitone _ _ fun _ hx => hx.1) a h),
        ihB a (P.orth_antitone _ _ (P.orth_antitone _ _ fun _ hx => hx.2) a h)⟩
  | plus A B _ _ => exact P.orth_isFact _
  | one => exact P.orth_isFact _
  | bot => exact P.pole_isFact
  | top => exact fun _ _ => trivial
  | zero => exact P.orth_isFact _
  | ofCourse A _ => exact P.orth_isFact _
  | whyNot A _ => exact P.orth_isFact _

/-- The negation of a formula denotes the orthogonal of its denotation. -/
noncomputable def PhaseSpace.interp_neg (P : PhaseSpace.{u}) {n : Nat} (V : P.Valuation n)
    (A : LProp n) : Path (P.interp V A.neg) (P.orth (P.interp V A)) := by
  refine Path.stepChain ?_
  have fact : ∀ B : LProp n, P.biorth (P.interp V B) = P.interp V B :=
    fun B => (P.biorthFactPath (P.interp_isFact V B)).proof
  have ob : ∀ S, P.orth (P.biorth S) = P.orth S := fun S => (P.orthBiorthPath S).proof
  have ou : ∀ S T : P.carrier → Prop,
      P.orth (fun a => S a ∨ T a) = fun a => P.orth S a ∧ P.orth T a :=
    fun S T => (P.orthUnionPath S T).proof
  induction A with
  | var i => rfl
  | negVar i => exact (P.biorthFactPath (V.isFact i)).proof.symm
  | tensor A B ihA ihB =>
      simp only [LProp.neg, PhaseSpace.interp, ihA, ihB, ob]
      change P.orth (P.prod (P.biorth _) (P.biorth _)) = _
      rw [fact A, fact B]
  | par A B ihA ihB =>
      simp only [LProp.neg, PhaseSpace.interp, ihA, ihB]
      rfl
  | with_ A B ihA ihB =>
      simp only [LProp.neg, PhaseSpace.interp, ihA, ihB]
      change P.orth (P.orth (fun a => _ ∨ _)) = P.orth _
      rw [ou]
      change P.orth (fun a => P.biorth _ a ∧ P.biorth _ a) = _
      rw [fact A, fact B]
  | plus A B ihA ihB =>
      simp only [LProp.neg, PhaseSpace.interp, ihA, ihB, ob, ou]
  | one => exact (P.biorthFactPath P.pole_isFact).proof.symm
  | bot => rfl
  | top => rfl
  | zero =>
      exact funext fun a => propext
        ⟨fun _ => P.le_biorth _ a trivial, fun _ => trivial⟩
  | ofCourse A ih =>
      simp only [LProp.neg, PhaseSpace.interp, ih, ob]
      change P.orth (fun a => P.biorth _ a ∧ _) = _
      rw [fact A]
  | whyNot A ih =>
      simp only [LProp.neg, PhaseSpace.interp, ih]
      rfl

/-! ## Coherence Spaces -/

/-- A coherence space: tokens with a reflexive, symmetric coherence relation. -/
structure CoherenceSpace where
  token : Type u
  coh : token → token → Prop
  coh_refl : ∀ a, coh a a
  coh_symm : ∀ a b, coh a b → coh b a

/-- A finite clique in a coherence space. -/
structure Clique (C : CoherenceSpace.{u}) where
  elements : List C.token
  pairwise_coh : ∀ a b, a ∈ elements → b ∈ elements → C.coh a b

/-- The empty clique. -/
noncomputable def empty_clique (C : CoherenceSpace.{u}) : Clique C :=
  ⟨[], fun _ _ h => nomatch h⟩

/-- The clique with one token. -/
noncomputable def singleton_clique (C : CoherenceSpace.{u}) (a : C.token) : Clique C :=
  ⟨[a], fun x y hx hy => by
    simp at hx hy
    rw [hx, hy]; exact C.coh_refl a⟩

/-- The dual coherence space: distinct tokens are coherent when they were not. -/
noncomputable def CoherenceSpace.dual (C : CoherenceSpace.{u}) : CoherenceSpace.{u} where
  token := C.token
  coh := fun a b => a = b ∨ ¬ C.coh a b
  coh_refl := fun _ => Or.inl rfl
  coh_symm := fun a b h => h.elim (fun e => Or.inl e.symm)
    (fun h => Or.inr (fun hc => h (C.coh_symm b a hc)))

/-- The double dual has the original coherence relation. -/
theorem CoherenceSpace.dual_dual_coh (C : CoherenceSpace.{u}) (a b : C.token) :
    C.dual.dual.coh a b ↔ C.coh a b := by
  classical
  change (a = b ∨ ¬ (a = b ∨ ¬ C.coh a b)) ↔ C.coh a b
  constructor
  · rintro (rfl | h)
    · exact C.coh_refl a
    · exact Classical.byContradiction fun hc => h (Or.inr hc)
  · intro h
    by_cases hab : a = b
    · exact Or.inl hab
    · exact Or.inr fun h' => h'.elim hab fun hc => hc h

/-- A clique and a clique of the dual share at most one token. -/
noncomputable def clique_dual_clique_path {C : CoherenceSpace.{u}}
    (K : Clique C) (L : Clique C.dual) {a b : C.token}
    (haK : a ∈ K.elements) (haL : a ∈ L.elements)
    (hbK : b ∈ K.elements) (hbL : b ∈ L.elements) : Path a b :=
  Path.stepChain
    ((L.pairwise_coh a b haL hbL).elim id
      (fun h => absurd (K.pairwise_coh a b haK hbK) h))

end LinearLogicPaths
end Logic
end Path
end ComputationalPaths
