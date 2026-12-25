/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core

/-!
# Algebraic theories

Terms over a one-sorted signature, their algebras, and the equations derivable from a set of
axioms.

* `Term.subst_assoc`, `Algebra.eval_unique`: substitution laws and the universal property of
  the term algebra; `algebraEquiv`: algebras of a signature are algebras of its term monad.
* `Derives.sound`: derivable equations hold in all models (soundness only).
* `monoid_not_comm`, `comm_monoid_comm`, `Derives.toGroup`: facts on the theories of
  monoids, commutative monoids and groups.
* `FPMor` is a syntax of finite-product morphisms; its laws are stated for the action
  `FPMor.eval` on elements.
-/

namespace CompPaths.AlgebraicTheories

open ComputationalPaths (Path)

-- ============================================================
-- §1  Finite products
-- ============================================================

/-- Objects of the finite-product category. -/
inductive FPObj where
  | fin  : Nat → FPObj
  | prod : FPObj → FPObj → FPObj
  | term : FPObj
deriving DecidableEq, Repr

/-- Expressions for morphisms of the finite-product category. -/
inductive FPMor : FPObj → FPObj → Type where
  | id    : (a : FPObj) → FPMor a a
  | comp  : FPMor a b → FPMor b c → FPMor a c
  | proj1 : (a b : FPObj) → FPMor (.prod a b) a
  | proj2 : (a b : FPObj) → FPMor (.prod a b) b
  | pair  : FPMor c a → FPMor c b → FPMor c (.prod a b)
  | bang  : (a : FPObj) → FPMor a .term

/-- The elements of an object. -/
def FPObj.El : FPObj → Type
  | .fin n => Fin n
  | .prod a b => a.El × b.El
  | .term => Unit

/-- The action of a morphism on elements. -/
def FPMor.eval : FPMor a b → a.El → b.El
  | .id _, x => x
  | .comp f g, x => g.eval (f.eval x)
  | .proj1 _ _, x => x.1
  | .proj2 _ _, x => x.2
  | .pair f g, x => (f.eval x, g.eval x)
  | .bang _, _ => ()

/-- Swap the factors of a product. -/
def FPMor.swap (a b : FPObj) : FPMor (.prod a b) (.prod b a) :=
  .pair (.proj2 a b) (.proj1 a b)

/-- Reassociate a product. -/
def FPMor.assoc (a b c : FPObj) : FPMor (.prod (.prod a b) c) (.prod a (.prod b c)) :=
  .pair (.comp (.proj1 _ _) (.proj1 _ _))
    (.pair (.comp (.proj1 _ _) (.proj2 _ _)) (.proj2 _ _))

/-- The inverse of `FPMor.assoc`. -/
def FPMor.assocInv (a b c : FPObj) : FPMor (.prod a (.prod b c)) (.prod (.prod a b) c) :=
  .pair (.pair (.proj1 _ _) (.comp (.proj2 _ _) (.proj1 _ _)))
    (.comp (.proj2 _ _) (.proj2 _ _))

/-- Swapping twice does nothing. -/
theorem FPMor.swap_swap (a b : FPObj) (x : (FPObj.prod a b).El) :
    (FPMor.comp (.swap a b) (.swap b a)).eval x = x := rfl

/-- `assocInv` undoes `assoc`. -/
theorem FPMor.assoc_assocInv (a b c : FPObj) (x : (FPObj.prod (.prod a b) c).El) :
    (FPMor.comp (.assoc a b c) (.assocInv a b c)).eval x = x := rfl

/-- `assoc` undoes `assocInv`. -/
theorem FPMor.assocInv_assoc (a b c : FPObj) (x : (FPObj.prod a (.prod b c)).El) :
    (FPMor.comp (.assocInv a b c) (.assoc a b c)).eval x = x := rfl

/-- Any two morphisms to the terminal object act in the same way. -/
theorem FPMor.bang_unique (f g : FPMor a .term) (x : a.El) : f.eval x = g.eval x := rfl

/-- A morphism to a product is determined by its two components. -/
theorem FPMor.pair_unique (f : FPMor c (.prod a b)) (x : c.El) :
    f.eval x = (FPMor.pair (.comp f (.proj1 a b)) (.comp f (.proj2 a b))).eval x := rfl

/-- The two projections of `2 × 2` are different. -/
theorem FPMor.proj1_ne_proj2 :
    (FPMor.proj1 (.fin 2) (.fin 2)).eval ≠ (FPMor.proj2 (.fin 2) (.fin 2)).eval := by
  intro h
  have h' : (0 : Fin 2) = 1 := congrFun h ((0 : Fin 2), (1 : Fin 2))
  exact absurd h' (by decide)

/-- The swap of `2 × 2` is not the identity. -/
theorem FPMor.swap_ne_id :
    (FPMor.swap (.fin 2) (.fin 2)).eval ≠ (FPMor.id (.prod (.fin 2) (.fin 2))).eval := by
  intro h
  have h' : ((1 : Fin 2), (0 : Fin 2)) = (0, 1) := congrFun h ((0 : Fin 2), (1 : Fin 2))
  exact absurd h' (by decide)

/-- There is no morphism from the terminal object to the empty set. -/
theorem FPMor.no_point_of_empty : FPMor .term (.fin 0) → False :=
  fun f => (f.eval ()).elim0

-- ============================================================
-- §2  Signatures and terms
-- ============================================================

/-- A one-sorted signature. -/
structure Sig where
  Op : Type
  arity : Op → Nat

/-- Terms with variables in `V`. -/
inductive Term (S : Sig) (V : Type) : Type where
  | var : V → Term S V
  | app : (o : S.Op) → (Fin (S.arity o) → Term S V) → Term S V

variable {S : Sig} {V W U : Type}

namespace Term

/-- Replace every variable by a term. -/
def subst (σ : V → Term S W) : Term S V → Term S W
  | .var x => σ x
  | .app o ts => .app o fun i => (ts i).subst σ

/-- Rename the variables. -/
def map (f : V → W) (t : Term S V) : Term S W := t.subst fun x => .var (f x)

/-- Flatten a term whose variables are terms. -/
def join (t : Term S (Term S V)) : Term S V := t.subst fun s => s

/-- Left unit law: substitution in a variable. -/
theorem var_subst (σ : V → Term S W) (x : V) : (Term.var x).subst σ = σ x := rfl

/-- Right unit law: replacing every variable by itself does nothing. -/
theorem subst_var (t : Term S V) : t.subst .var = t := by
  induction t with
  | var _ => rfl
  | app o ts ih => simp only [subst, ih]

/-- Associativity of substitution. -/
theorem subst_assoc (σ : V → Term S W) (τ : W → Term S U) (t : Term S V) :
    (t.subst σ).subst τ = t.subst fun x => (σ x).subst τ := by
  induction t with
  | var _ => rfl
  | app o ts ih => simp only [subst, ih]

/-- Associativity of substitution as a computational path. -/
noncomputable def subst_assoc_path (σ : V → Term S W) (τ : W → Term S U) (t : Term S V) :
    Path ((t.subst σ).subst τ) (t.subst fun x => (σ x).subst τ) :=
  Path.stepChain (subst_assoc σ τ t)

/-- The number of operations in a term. -/
def ops : Term S V → Nat
  | .var _ => 0
  | .app o ts => 1 + ((List.finRange (S.arity o)).map fun i => (ts i).ops).sum

/-- A variable is never an application. -/
theorem var_ne_app (x : V) (o : S.Op) (ts : Fin (S.arity o) → Term S V) :
    Term.var x ≠ .app o ts := by
  intro h
  cases h

end Term

-- ============================================================
-- §3  Algebras and the free algebra
-- ============================================================

/-- An algebra of a signature on `X`. -/
structure Algebra (S : Sig) (X : Type) where
  op : (o : S.Op) → (Fin (S.arity o) → X) → X

variable {X Y : Type}

/-- The value of a term, given the values of the variables. -/
def Algebra.eval (A : Algebra S X) (ρ : V → X) : Term S V → X
  | .var x => ρ x
  | .app o ts => A.op o fun i => A.eval ρ (ts i)

/-- Evaluation turns substitution into composition. -/
theorem Algebra.eval_subst (A : Algebra S X) (ρ : W → X) (σ : V → Term S W) (t : Term S V) :
    A.eval ρ (t.subst σ) = A.eval (fun x => A.eval ρ (σ x)) t := by
  induction t with
  | var _ => rfl
  | app o ts ih => simp only [Term.subst, Algebra.eval, ih]

/-- A map that preserves the operations. -/
def IsHom (A : Algebra S X) (B : Algebra S Y) (f : X → Y) : Prop :=
  ∀ o xs, f (A.op o xs) = B.op o fun i => f (xs i)

/-- Homomorphisms compose. -/
theorem IsHom.comp {Z : Type} {A : Algebra S X} {B : Algebra S Y} {C : Algebra S Z}
    {f : X → Y} {g : Y → Z} (hf : IsHom A B f) (hg : IsHom B C g) :
    IsHom A C fun x => g (f x) := by
  intro o xs
  show g (f (A.op o xs)) = _
  rw [hf, hg]

/-- Homomorphisms commute with the evaluation of terms. -/
theorem IsHom.eval {A : Algebra S X} {B : Algebra S Y} {f : X → Y} (hf : IsHom A B f)
    (ρ : V → X) (t : Term S V) : f (A.eval ρ t) = B.eval (fun x => f (ρ x)) t := by
  induction t with
  | var _ => rfl
  | app o ts ih => simp only [Algebra.eval, hf o, ih]

/-- The free algebra: terms with application as operation. -/
def freeAlgebra (S : Sig) (V : Type) : Algebra S (Term S V) where
  op := .app

/-- Evaluation is a homomorphism from the free algebra. -/
theorem Algebra.eval_isHom (A : Algebra S X) (ρ : V → X) :
    IsHom (freeAlgebra S V) A (A.eval ρ) := fun _ _ => rfl

/-- The universal property of the free algebra: a homomorphism from it is determined by
its values on the variables. -/
theorem Algebra.eval_unique (A : Algebra S X) (ρ : V → X) (f : Term S V → X)
    (hf : IsHom (freeAlgebra S V) A f) (hρ : ∀ x, f (.var x) = ρ x) (t : Term S V) :
    f t = A.eval ρ t := by
  induction t with
  | var x => exact hρ x
  | app o ts ih =>
    refine (hf o ts).trans ?_
    simp only [Algebra.eval, ih]

-- ============================================================
-- §4  Algebras of the term monad
-- ============================================================

/-- An algebra of the term monad. -/
structure MonadAlgebra (S : Sig) (X : Type) where
  act : Term S X → X
  act_var : ∀ x, act (.var x) = x
  act_join : ∀ t : Term S (Term S X), act (t.map act) = act t.join

/-- An algebra of the signature gives an algebra of the monad. -/
def Algebra.toMonad (A : Algebra S X) : MonadAlgebra S X where
  act := A.eval fun x => x
  act_var _ := rfl
  act_join t := by
    simp only [Term.map, Term.join, Algebra.eval_subst]
    rfl

/-- An algebra of the monad gives an algebra of the signature. -/
def MonadAlgebra.toAlgebra (M : MonadAlgebra S X) : Algebra S X where
  op o xs := M.act (.app o fun i => .var (xs i))

/-- The action of a monad algebra is evaluation in its algebra. -/
theorem MonadAlgebra.eval_toAlgebra (M : MonadAlgebra S X) (t : Term S X) :
    M.toAlgebra.eval (fun x => x) t = M.act t := by
  induction t with
  | var x => exact (M.act_var x).symm
  | app o ts ih =>
    simp only [Algebra.eval, ih]
    exact M.act_join (.app o fun i => .var (ts i))

/-- From algebras of the signature to monad algebras and back. -/
theorem Algebra.toMonad_toAlgebra (A : Algebra S X) : A.toMonad.toAlgebra = A := rfl

/-- From monad algebras to algebras of the signature and back. -/
theorem MonadAlgebra.toAlgebra_toMonad (M : MonadAlgebra S X) :
    M.toAlgebra.toMonad = M := by
  have h : M.toAlgebra.toMonad.act = M.act := funext M.eval_toAlgebra
  revert h
  cases M.toAlgebra.toMonad
  cases M
  rintro rfl
  rfl

/-- Algebras of a signature are the algebras of its term monad.  The two maps are inverse
to each other. -/
theorem algebraEquiv (S : Sig) (X : Type) :
    (∀ A : Algebra S X, A.toMonad.toAlgebra = A) ∧
      ∀ M : MonadAlgebra S X, M.toAlgebra.toMonad = M :=
  ⟨Algebra.toMonad_toAlgebra, MonadAlgebra.toAlgebra_toMonad⟩

-- ============================================================
-- §5  Theories and derivations
-- ============================================================

/-- A set of equations between terms with variables in `Nat`. -/
abbrev Axioms (S : Sig) := Term S Nat → Term S Nat → Prop

/-- Equations that follow from the axioms. -/
inductive Derives (Ax : Axioms S) : Term S V → Term S V → Prop where
  | ax (h : Ax l r) (σ : Nat → Term S V) : Derives Ax (l.subst σ) (r.subst σ)
  | refl (t : Term S V) : Derives Ax t t
  | symm : Derives Ax s t → Derives Ax t s
  | trans : Derives Ax s t → Derives Ax t u → Derives Ax s u
  | congr (o : S.Op) {ss ts : Fin (S.arity o) → Term S V} :
      (∀ i, Derives Ax (ss i) (ts i)) → Derives Ax (.app o ss) (.app o ts)

/-- An algebra is a model if every axiom holds for all values of the variables. -/
def Algebra.IsModel (A : Algebra S X) (Ax : Axioms S) : Prop :=
  ∀ l r, Ax l r → ∀ ρ : Nat → X, A.eval ρ l = A.eval ρ r

/-- A derivable equation holds in every model. -/
theorem Derives.sound {Ax : Axioms S} {A : Algebra S X} (hA : A.IsModel Ax)
    {s t : Term S V} (d : Derives Ax s t) (ρ : V → X) : A.eval ρ s = A.eval ρ t := by
  induction d with
  | ax h σ => rw [A.eval_subst, A.eval_subst, hA _ _ h]
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congr o _ ih => exact congrArg (A.op o) (funext ih)

/-- The computational path between the values of the two sides of a derivable equation. -/
noncomputable def Derives.evalPath {Ax : Axioms S} {A : Algebra S X} (hA : A.IsModel Ax)
    {s t : Term S V} (d : Derives Ax s t) (ρ : V → X) : Path (A.eval ρ s) (A.eval ρ t) :=
  Path.stepChain (d.sound hA ρ)

/-- Derivable equations stay derivable after a substitution. -/
theorem Derives.subst {Ax : Axioms S} {s t : Term S V} (d : Derives Ax s t)
    (σ : V → Term S W) : Derives Ax (s.subst σ) (t.subst σ) := by
  induction d with
  | ax h τ =>
    rw [Term.subst_assoc, Term.subst_assoc]
    exact .ax h _
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | congr o _ ih => exact .congr o ih

/-- More axioms derive more equations. -/
theorem Derives.mono {Ax Bx : Axioms S} (h : ∀ l r, Ax l r → Bx l r) {s t : Term S V}
    (d : Derives Ax s t) : Derives Bx s t := by
  induction d with
  | ax h' σ => exact .ax (h _ _ h') σ
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | congr o _ ih => exact .congr o ih

/-- If a theory has a model with two different elements, it derives `x = y` only when `x`
and `y` are the same variable. -/
theorem Derives.var_iff [DecidableEq V] {Ax : Axioms S} {A : Algebra S X} (hA : A.IsModel Ax)
    {a b : X} (hab : a ≠ b) (x y : V) :
    Derives Ax (.var x : Term S V) (.var y) ↔ x = y := by
  constructor
  · intro d
    have h : (if x = x then a else b) = if y = x then a else b :=
      d.sound hA fun z => if z = x then a else b
    by_cases hyx : y = x
    · exact hyx.symm
    · rw [if_pos rfl, if_neg hyx] at h
      exact absurd h hab
  · rintro rfl
    exact .refl _

-- ============================================================
-- §6  Monoids, commutative monoids and groups
-- ============================================================

/-- The operations of a group.  The theory of monoids uses the first two. -/
inductive GroupOp where
  | one | mul | inv
deriving DecidableEq, Repr

/-- The operations of a monoid. -/
inductive MonoidOp where
  | one | mul
deriving DecidableEq, Repr

/-- The signature of monoids. -/
def monoidSig : Sig where
  Op := MonoidOp
  arity
    | .one => 0
    | .mul => 2

/-- The signature of groups. -/
def groupSig : Sig where
  Op := GroupOp
  arity
    | .one => 0
    | .mul => 2
    | .inv => 1

/-- The unit of a monoid, as a term. -/
def mOne : Term monoidSig V := .app .one Fin.elim0

/-- A product in a monoid, as a term. -/
def mMul (s t : Term monoidSig V) : Term monoidSig V :=
  .app .mul fun i : Fin 2 => if i = 0 then s else t

/-- The unit of a group, as a term. -/
def gOne : Term groupSig V := .app .one Fin.elim0

/-- A product in a group, as a term. -/
def gMul (s t : Term groupSig V) : Term groupSig V :=
  .app .mul fun i : Fin 2 => if i = 0 then s else t

/-- An inverse in a group, as a term. -/
def gInv (t : Term groupSig V) : Term groupSig V := .app .inv fun _ : Fin 1 => t

/-- The axioms of monoids. -/
inductive MonoidAx : Axioms monoidSig
  | one_mul : MonoidAx (mMul mOne (.var 0)) (.var 0)
  | mul_one : MonoidAx (mMul (.var 0) mOne) (.var 0)
  | assoc : MonoidAx (mMul (mMul (.var 0) (.var 1)) (.var 2))
      (mMul (.var 0) (mMul (.var 1) (.var 2)))

/-- The axioms of commutative monoids. -/
inductive CommMonoidAx : Axioms monoidSig
  | monoid : MonoidAx l r → CommMonoidAx l r
  | comm : CommMonoidAx (mMul (.var 0) (.var 1)) (mMul (.var 1) (.var 0))

/-- The axioms of groups. -/
inductive GroupAx : Axioms groupSig
  | one_mul : GroupAx (gMul gOne (.var 0)) (.var 0)
  | mul_one : GroupAx (gMul (.var 0) gOne) (.var 0)
  | assoc : GroupAx (gMul (gMul (.var 0) (.var 1)) (.var 2))
      (gMul (.var 0) (gMul (.var 1) (.var 2)))
  | inv_mul : GroupAx (gMul (gInv (.var 0)) (.var 0)) gOne

/-- Lists with concatenation. -/
def listAlgebra (X : Type) : Algebra monoidSig (List X) where
  op
    | .one, _ => []
    | .mul, xs => xs (0 : Fin 2) ++ xs (1 : Fin 2)

/-- Lists form a monoid. -/
theorem listAlgebra_isModel (X : Type) : (listAlgebra X).IsModel MonoidAx := by
  intro l r h ρ
  cases h with
  | one_mul => rfl
  | mul_one => exact List.append_nil _
  | assoc => exact List.append_assoc _ _ _

/-- Natural numbers with addition. -/
def natAlgebra : Algebra monoidSig Nat where
  op
    | .one, _ => 0
    | .mul, xs => xs (0 : Fin 2) + xs (1 : Fin 2)

/-- Natural numbers form a commutative monoid. -/
theorem natAlgebra_isModel : natAlgebra.IsModel CommMonoidAx := by
  intro l r h ρ
  cases h with
  | monoid h =>
    cases h with
    | one_mul => exact Nat.zero_add _
    | mul_one => rfl
    | assoc => exact Nat.add_assoc _ _ _
  | comm => exact Nat.add_comm _ _

/-- Integers with addition. -/
def intAlgebra : Algebra groupSig Int where
  op
    | .one, _ => 0
    | .mul, xs => xs (0 : Fin 2) + xs (1 : Fin 2)
    | .inv, xs => -xs (0 : Fin 1)

/-- Integers form a group. -/
theorem intAlgebra_isModel : intAlgebra.IsModel GroupAx := by
  intro l r h ρ
  cases h with
  | one_mul => exact Int.zero_add _
  | mul_one => exact Int.add_zero _
  | assoc => exact Int.add_assoc _ _ _
  | inv_mul => exact Int.add_left_neg _

/-- Commutativity is an axiom of commutative monoids. -/
theorem comm_monoid_comm :
    Derives CommMonoidAx (mMul (.var 0) (.var 1) : Term monoidSig Nat)
      (mMul (.var 1) (.var 0)) := by
  have h := Derives.ax (V := Nat) CommMonoidAx.comm .var
  rwa [Term.subst_var, Term.subst_var] at h

/-- Commutativity doesn't follow from the axioms of monoids: it fails for lists. -/
theorem monoid_not_comm :
    ¬ Derives MonoidAx (mMul (.var 0) (.var 1) : Term monoidSig Nat)
      (mMul (.var 1) (.var 0)) := by
  intro d
  have h : ([0] ++ [1] : List Nat) = [1] ++ [0] :=
    d.sound (listAlgebra_isModel Nat) fun n => [n]
  exact absurd h (by decide)

/-- Every law of monoids is a law of commutative monoids. -/
theorem monoid_to_comm {s t : Term monoidSig V} (d : Derives MonoidAx s t) :
    Derives CommMonoidAx s t :=
  d.mono fun _ _ => .monoid

/-- The theory of commutative monoids doesn't identify different variables. -/
theorem comm_monoid_var_iff (m n : Nat) :
    Derives CommMonoidAx (.var m : Term monoidSig Nat) (.var n) ↔ m = n :=
  Derives.var_iff natAlgebra_isModel (a := 0) (b := 1) (by decide) m n

/-- The theory of groups doesn't identify different variables. -/
theorem group_var_iff (m n : Nat) :
    Derives GroupAx (.var m : Term groupSig Nat) (.var n) ↔ m = n :=
  Derives.var_iff intAlgebra_isModel (a := 0) (b := 1) (by decide) m n

/-- Read a term for monoids as a term for groups. -/
def Term.toGroup : Term monoidSig V → Term groupSig V
  | .var x => .var x
  | .app .one _ => gOne
  | .app .mul ts => gMul (ts (0 : Fin 2)).toGroup (ts (1 : Fin 2)).toGroup

/-- Terms with equal arguments are equal products. -/
theorem gMul_derives {Ax : Axioms groupSig} {s s' t t' : Term groupSig V}
    (h₁ : Derives Ax s s') (h₂ : Derives Ax t t') : Derives Ax (gMul s t) (gMul s' t') := by
  have key : ∀ i : Fin 2, Derives Ax (if i = 0 then s else t) (if i = 0 then s' else t') := by
    intro i
    split
    · exact h₁
    · exact h₂
  exact Derives.congr (S := groupSig) GroupOp.mul key

/-- Every law of monoids is a law of groups. -/
theorem Derives.toGroup {s t : Term monoidSig V} (d : Derives MonoidAx s t) :
    Derives GroupAx s.toGroup t.toGroup := by
  have sub : ∀ {l r : Term groupSig Nat}, GroupAx l r → ∀ σ : Nat → Term groupSig V,
      Derives GroupAx (l.subst σ) (r.subst σ) := fun h σ => .ax h σ
  have mul : ∀ (a b : Term groupSig Nat) (σ : Nat → Term groupSig V),
      (gMul a b).subst σ = gMul (a.subst σ) (b.subst σ) := by
    intro a b σ
    simp only [gMul, Term.subst]
    congr 1
    funext i
    split <;> rfl
  have one : ∀ σ : Nat → Term groupSig V, (gOne : Term groupSig Nat).subst σ = gOne := by
    intro σ
    simp only [gOne, Term.subst]
    congr 1
    funext i
    exact i.elim0
  induction d with
  | ax h σ =>
    cases h with
    | one_mul =>
      have h := sub .one_mul fun n => (σ n).toGroup
      rw [mul, one] at h
      exact h
    | mul_one =>
      have h := sub .mul_one fun n => (σ n).toGroup
      rw [mul, one] at h
      exact h
    | assoc =>
      have h := sub .assoc fun n => (σ n).toGroup
      simp only [mul] at h
      exact h
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | congr o _ ih =>
    cases o with
    | one => exact .refl _
    | mul => exact gMul_derives (ih (0 : Fin 2)) (ih (1 : Fin 2))

end CompPaths.AlgebraicTheories
