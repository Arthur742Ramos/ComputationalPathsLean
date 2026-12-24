/-
# Equational Logic for Many-Operation Signatures

Single-sorted universal algebra over an arbitrary signature.

- terms, substitutions, algebras, evaluation and satisfaction of equations
- homomorphisms: evaluation commutes with them, and surjective images keep equations
- subalgebras and products keep equations, so the models of a theory form a variety
  in the sense of `Variety` (`theory_variety`)
- congruences, the quotient algebra, the kernel of a homomorphism, and the universal
  property of the product (`SigHom.existsUnique_pair`)
- the term algebra, where evaluation is substitution
- equational deduction `Derives`, sound and complete for semantic consequence
  (`derives_iff_eqConsequence`)

Several semantic equalities are also recorded as computational paths between the two
evaluated sides.

Only one direction of Birkhoff's variety theorem is here: the models of a theory are
closed under images, subalgebras and products. The converse is not proved.
-/

import ComputationalPaths.Path.Basic

namespace ComputationalPaths.Path.Algebra.EquationalLogicDeep

open ComputationalPaths.Path

/-! ## Signatures and Terms -/

/-- A (single-sorted) algebraic signature: a type of operation symbols
    each equipped with an arity. -/
structure Signature where
  OpSym  : Type
  arity  : OpSym → Nat

/-- Terms over a signature `Sig` with variables drawn from `Var`. -/
inductive Term (Sig : Signature) (Var : Type) where
  | var  : Var → Term Sig Var
  | app  : (op : Sig.OpSym) → (Fin (Sig.arity op) → Term Sig Var) → Term Sig Var

/-- A substitution is just a map from variables to terms. -/
noncomputable def Subst (Sig : Signature) (Var : Type) :=
  Var → Term Sig Var

/-- Apply a substitution to a term. -/
noncomputable def applySubst {Sig : Signature} {Var : Type}
    (sigma : Subst Sig Var) : Term Sig Var → Term Sig Var
  | Term.var x     => sigma x
  | Term.app op ts => Term.app op (fun i => applySubst sigma (ts i))

/-- The identity substitution. -/
noncomputable def idSubst {Sig : Signature} {Var : Type} : Subst Sig Var :=
  fun x => Term.var x

/-- Composition of substitutions. -/
noncomputable def compSubst {Sig : Signature} {Var : Type}
    (sigma tau : Subst Sig Var) : Subst Sig Var :=
  fun x => applySubst sigma (tau x)

/-! ## Identity substitution is neutral -/

/-- Applying the identity substitution is the identity on terms. -/
theorem applySubst_id {Sig : Signature} {Var : Type}
    (t : Term Sig Var) : applySubst idSubst t = t := by
  induction t with
  | var x => rfl
  | app op ts ih =>
    simp [applySubst]
    funext i
    exact ih i

/-- Path witnessing that id-substitution is neutral. -/
noncomputable def applySubst_id_path {Sig : Signature} {Var : Type}
    (t : Term Sig Var) : Path (applySubst idSubst t) t :=
  Path.mk [Step.mk _ _ (applySubst_id t)] (applySubst_id t)

/-! ## Equational Axioms and Theories -/

/-- An equation over a signature is a pair of terms. -/
structure Equation (Sig : Signature) (Var : Type) where
  lhs : Term Sig Var
  rhs : Term Sig Var

/-- An equational theory is a predicate on equations. -/
noncomputable def EqTheory (Sig : Signature) (Var : Type) :=
  Equation Sig Var → Prop

/-! ## Algebras for a Signature -/

/-- An algebra for signature `Sig` with carrier `Car`. -/
structure SigAlgebra (Sig : Signature) where
  Car     : Type
  interp  : (op : Sig.OpSym) → (Fin (Sig.arity op) → Car) → Car

/-- An environment / variable assignment maps variables to carrier elements. -/
noncomputable def Env (Sig : Signature) (Alg : SigAlgebra Sig) (Var : Type) :=
  Var → Alg.Car

/-- Evaluate a term in an algebra under an environment. -/
noncomputable def eval {Sig : Signature} {Var : Type}
    (Alg : SigAlgebra Sig) (env : Env Sig Alg Var)
    : Term Sig Var → Alg.Car
  | Term.var x     => env x
  | Term.app op ts => Alg.interp op (fun i => eval Alg env (ts i))

/-- An algebra satisfies an equation when both sides evaluate equally
    under every variable assignment. -/
noncomputable def satisfies {Sig : Signature} {Var : Type}
    (Alg : SigAlgebra Sig) (eq : Equation Sig Var) : Prop :=
  ∀ env : Env Sig Alg Var, eval Alg env eq.lhs = eval Alg env eq.rhs

/-- An algebra is a model of an equational theory. -/
noncomputable def isModel {Sig : Signature} {Var : Type}
    (Alg : SigAlgebra Sig) (Thy : EqTheory Sig Var) : Prop :=
  ∀ eq : Equation Sig Var, Thy eq → satisfies Alg eq

/-! ## Derivation Steps as Paths -/

/-- A derivation step: given an equation in the theory, and
    an environment that witnesses it, we get a `Path` between the evaluations. -/
noncomputable def axiomPath {Sig : Signature} {Var : Type}
    (Alg : SigAlgebra Sig) (eq : Equation Sig Var)
    (hsat : satisfies Alg eq) (env : Env Sig Alg Var)
    : Path (eval Alg env eq.lhs) (eval Alg env eq.rhs) :=
  let h := hsat env
  Path.mk [Step.mk _ _ h] h

/-- Symmetry of an axiom path: if `s ≈ t` then `t ≈ s`. -/
theorem axiomPath_symm {Sig : Signature} {Var : Type}
    (Alg : SigAlgebra Sig) (eq : Equation Sig Var)
    (hsat : satisfies Alg eq) (env : Env Sig Alg Var)
    : Path.symm (axiomPath Alg eq hsat env) =
      axiomPath Alg ⟨eq.rhs, eq.lhs⟩
        (fun env' => (hsat env').symm) env := by
  simp [axiomPath, Path.symm]

/-- The semantic equality extracted from an axiom path matches the axiom. -/
theorem axiomPath_toEq {Sig : Signature} {Var : Type}
    (Alg : SigAlgebra Sig) (eq : Equation Sig Var)
    (hsat : satisfies Alg eq) (env : Env Sig Alg Var)
    : Path.toEq (axiomPath Alg eq hsat env) = hsat env := by
  rfl

/-! ## Equational Consequence -/

/-- Semantic consequence: an equation follows from a theory when every
    model of the theory satisfies the equation. -/
noncomputable def eqConsequence {Sig : Signature} {Var : Type}
    (Thy : EqTheory Sig Var) (eq : Equation Sig Var) : Prop :=
  ∀ (Alg : SigAlgebra Sig), isModel Alg Thy → satisfies Alg eq

/-- Every axiom is a consequence of its own theory. -/
theorem axiom_is_consequence {Sig : Signature} {Var : Type}
    (Thy : EqTheory Sig Var) (eq : Equation Sig Var) (hmem : Thy eq) :
    eqConsequence Thy eq :=
  fun _Alg hmodel => hmodel eq hmem

/-- The reflexive equation `t ≈ t` is a consequence of any theory. -/
theorem refl_is_consequence {Sig : Signature} {Var : Type}
    (Thy : EqTheory Sig Var) (t : Term Sig Var) :
    eqConsequence Thy ⟨t, t⟩ :=
  fun _Alg _hmodel _env => rfl

/-! ## Homomorphisms -/

/-- A homomorphism between two algebras for the same signature. -/
structure SigHom {Sig : Signature}
    (A1 : SigAlgebra Sig) (A2 : SigAlgebra Sig) where
  func : A1.Car → A2.Car
  resp : ∀ (op : Sig.OpSym) (args : Fin (Sig.arity op) → A1.Car),
    func (A1.interp op args) = A2.interp op (fun i => func (args i))

/-- A homomorphism maps evaluations compatibly. -/
theorem hom_eval {Sig : Signature} {Var : Type}
    {A1 A2 : SigAlgebra Sig} (h : SigHom A1 A2)
    (env : Env Sig A1 Var) (t : Term Sig Var) :
    h.func (eval A1 env t) = eval A2 (fun x => h.func (env x)) t := by
  induction t with
  | var x => rfl
  | app op ts ih =>
    simp [eval]
    rw [h.resp]
    congr 1
    funext i
    exact ih i

/-- Path witnessing homomorphism-evaluation compatibility. -/
noncomputable def hom_eval_path {Sig : Signature} {Var : Type}
    {A1 A2 : SigAlgebra Sig} (h : SigHom A1 A2)
    (env : Env Sig A1 Var) (t : Term Sig Var) :
    Path (h.func (eval A1 env t)) (eval A2 (fun x => h.func (env x)) t) :=
  Path.mk [Step.mk _ _ (hom_eval h env t)] (hom_eval h env t)

/-- Homomorphic images preserve satisfaction. -/
theorem hom_preserves_satisfaction {Sig : Signature} {Var : Type}
    {A1 A2 : SigAlgebra Sig} (h : SigHom A1 A2)
    (hsurj : Function.Surjective h.func)
    (eq : Equation Sig Var) (hsat : satisfies A1 eq) :
    satisfies A2 eq := by
  intro env2
  have henv : ∀ x, ∃ y, h.func y = env2 x := fun x => hsurj (env2 x)
  let env1 : Env Sig A1 Var := fun x => (henv x).choose
  have henv_spec : ∀ x, h.func (env1 x) = env2 x :=
    fun x => (henv x).choose_spec
  have hlhs : h.func (eval A1 env1 eq.lhs) = eval A2 env2 eq.lhs := by
    rw [hom_eval h env1 eq.lhs]
    congr 1; funext x; exact henv_spec x
  have hrhs : h.func (eval A1 env1 eq.rhs) = eval A2 env2 eq.rhs := by
    rw [hom_eval h env1 eq.rhs]
    congr 1; funext x; exact henv_spec x
  calc eval A2 env2 eq.lhs
      = h.func (eval A1 env1 eq.lhs) := hlhs.symm
    _ = h.func (eval A1 env1 eq.rhs) := _root_.congrArg h.func (hsat env1)
    _ = eval A2 env2 eq.rhs := hrhs

/-! ## Subalgebras -/

/-- A subalgebra is specified by a predicate closed under operations. -/
structure SubAlg {Sig : Signature} (Alg : SigAlgebra Sig) where
  carrier : Alg.Car → Prop
  closed  : ∀ (op : Sig.OpSym) (args : Fin (Sig.arity op) → Alg.Car),
    (∀ i, carrier (args i)) → carrier (Alg.interp op args)

/-- The algebra carried by a subalgebra. -/
noncomputable def SubAlg.toAlgebra {Sig : Signature} {Alg : SigAlgebra Sig}
    (sub : SubAlg Alg) : SigAlgebra Sig where
  Car := { a : Alg.Car // sub.carrier a }
  interp := fun op args =>
    ⟨Alg.interp op (fun i => (args i).val), sub.closed op _ (fun i => (args i).property)⟩

/-- The inclusion of a subalgebra is a homomorphism. -/
noncomputable def SubAlg.incl {Sig : Signature} {Alg : SigAlgebra Sig}
    (sub : SubAlg Alg) : SigHom sub.toAlgebra Alg where
  func := Subtype.val
  resp := fun _ _ => rfl

/-- Evaluation in a subalgebra is evaluation in the whole algebra. -/
theorem SubAlg.eval_val {Sig : Signature} {Var : Type} {Alg : SigAlgebra Sig}
    (sub : SubAlg Alg) (env : Env Sig sub.toAlgebra Var) (t : Term Sig Var) :
    (eval sub.toAlgebra env t).val = eval Alg (fun x => (env x).val) t :=
  hom_eval sub.incl env t

/-- A subalgebra satisfies every equation of the whole algebra. -/
theorem subalgebra_preserves_satisfaction {Sig : Signature} {Var : Type}
    (Alg : SigAlgebra Sig) (eq : Equation Sig Var)
    (hsat : satisfies Alg eq) (sub : SubAlg Alg) : satisfies sub.toAlgebra eq := by
  intro env
  apply Subtype.ext
  rw [sub.eval_val, sub.eval_val]
  exact hsat (fun x => (env x).val)

/-! ## Direct Products -/

/-- Direct product of a family of algebras. -/
noncomputable def productAlgebra {Sig : Signature} {I : Type}
    (Algs : I → SigAlgebra Sig) : SigAlgebra Sig where
  Car := ∀ i : I, (Algs i).Car
  interp := fun op args => fun i => (Algs i).interp op (fun j => args j i)

/-- Evaluation in a product algebra computes component-wise. -/
theorem eval_product_component {Sig : Signature} {Var : Type}
    {I : Type} (Algs : I → SigAlgebra Sig)
    (env : Env Sig (productAlgebra Algs) Var)
    (t : Term Sig Var) (i : I) :
    eval (productAlgebra Algs) env t i = eval (Algs i) (fun x => env x i) t := by
  induction t with
  | var x => rfl
  | app op ts ih =>
    simp [eval, productAlgebra]
    congr 1; funext j; exact ih j

/-- Products preserve satisfaction. -/
theorem product_preserves_satisfaction {Sig : Signature} {Var : Type}
    {I : Type} (Algs : I → SigAlgebra Sig)
    (eq : Equation Sig Var)
    (hsat : ∀ i, satisfies (Algs i) eq) :
    satisfies (productAlgebra Algs) eq := by
  intro env
  funext i
  rw [eval_product_component, eval_product_component]
  exact hsat i (fun x => env x i)

/-- Path witnessing product satisfaction. -/
noncomputable def product_satisfaction_path {Sig : Signature} {Var : Type}
    {I : Type} (Algs : I → SigAlgebra Sig)
    (eq : Equation Sig Var)
    (hsat : ∀ i, satisfies (Algs i) eq)
    (env : Env Sig (productAlgebra Algs) Var) :
    Path (eval (productAlgebra Algs) env eq.lhs)
         (eval (productAlgebra Algs) env eq.rhs) :=
  let h := product_preserves_satisfaction Algs eq hsat env
  Path.mk [Step.mk _ _ h] h

/-! ## Varieties -/

/-- A variety is a class of algebras closed under H, S, P. -/
structure Variety (Sig : Signature) where
  member : SigAlgebra Sig → Prop
  closed_hom : ∀ {A1 A2 : SigAlgebra Sig},
    member A1 → (h : SigHom A1 A2) → Function.Surjective h.func →
    member A2
  closed_sub : ∀ {Alg : SigAlgebra Sig},
    member Alg → (sub : SubAlg Alg) → member sub.toAlgebra
  closed_prod : ∀ {I : Type} {Algs : I → SigAlgebra Sig},
    (∀ i, member (Algs i)) → member (productAlgebra Algs)

/-- The variety of all models of an equational theory. -/
noncomputable def theory_variety {Sig : Signature} {Var : Type}
    (Thy : EqTheory Sig Var) : Variety Sig where
  member := fun Alg => isModel Alg Thy
  closed_hom := by
    intro A1 A2 hmod1 hom hsurj
    intro eq heq
    exact hom_preserves_satisfaction hom hsurj eq (hmod1 eq heq)
  closed_sub := by
    intro Alg hmod sub eq heq
    exact subalgebra_preserves_satisfaction Alg eq (hmod eq heq) sub
  closed_prod := by
    intro I Algs hallmod
    intro eq heq
    exact product_preserves_satisfaction Algs eq (fun i => hallmod i eq heq)

/-! ## Equational Theory of a Class -/

/-- The equational theory of a class of algebras. -/
noncomputable def theoryOf {Sig : Signature} {Var : Type}
    (K : SigAlgebra Sig → Prop) : EqTheory Sig Var :=
  fun eq => ∀ Alg, K Alg → satisfies Alg eq

/-- Any algebra in a class satisfies the theory of that class. -/
theorem model_of_theoryOf {Sig : Signature} {Var : Type}
    (K : SigAlgebra Sig → Prop) (Alg : SigAlgebra Sig)
    (hmem : K Alg) : isModel Alg (theoryOf (Var := Var) K) :=
  fun _eq heq => heq Alg hmem

/-- Galois connection: if `K₁ ⊆ K₂` then `theoryOf K₂ ⊆ theoryOf K₁`. -/
theorem theoryOf_antitone {Sig : Signature} {Var : Type}
    (K1 K2 : SigAlgebra Sig → Prop) (hsub : ∀ Alg, K1 Alg → K2 Alg) :
    ∀ eq, theoryOf (Var := Var) K2 eq → theoryOf (Var := Var) K1 eq :=
  fun _eq heq Alg hk1 => heq Alg (hsub Alg hk1)

/-! ## Congruences -/

/-- A congruence on an algebra is an equivalence relation respected
    by all operations. -/
structure Congruence {Sig : Signature} (Alg : SigAlgebra Sig) where
  rel : Alg.Car → Alg.Car → Prop
  isRefl  : ∀ a, rel a a
  isSymm  : ∀ {a b}, rel a b → rel b a
  isTrans : ∀ {a b c}, rel a b → rel b c → rel a c
  isCong  : ∀ (op : Sig.OpSym) (args1 args2 : Fin (Sig.arity op) → Alg.Car),
    (∀ i, rel (args1 i) (args2 i)) →
    rel (Alg.interp op args1) (Alg.interp op args2)

/-- The setoid underlying a congruence. -/
def Congruence.toSetoid {Sig : Signature} {Alg : SigAlgebra Sig}
    (C : Congruence Alg) : Setoid Alg.Car :=
  ⟨C.rel, ⟨C.isRefl, C.isSymm, C.isTrans⟩⟩

/-- The class of an element modulo a congruence. -/
def Congruence.cls {Sig : Signature} {Alg : SigAlgebra Sig}
    (C : Congruence Alg) (a : Alg.Car) : Quotient C.toSetoid :=
  Quotient.mk C.toSetoid a

/-- A chosen representative of a class. -/
noncomputable def Congruence.repr {Sig : Signature} {Alg : SigAlgebra Sig}
    (C : Congruence Alg) (q : Quotient C.toSetoid) : Alg.Car :=
  Classical.choose (Quotient.exists_rep q)

theorem Congruence.cls_repr {Sig : Signature} {Alg : SigAlgebra Sig}
    (C : Congruence Alg) (q : Quotient C.toSetoid) : C.cls (C.repr q) = q :=
  Classical.choose_spec (Quotient.exists_rep q)

/-- The quotient algebra: operations act on chosen representatives. -/
noncomputable def quotientAlgebra {Sig : Signature} {Alg : SigAlgebra Sig}
    (C : Congruence Alg) : SigAlgebra Sig where
  Car := Quotient C.toSetoid
  interp := fun op args => C.cls (Alg.interp op (fun i => C.repr (args i)))

/-- Taking classes is a homomorphism onto the quotient: the result does not depend on
    the representatives chosen. -/
noncomputable def Congruence.mkHom {Sig : Signature} {Alg : SigAlgebra Sig}
    (C : Congruence Alg) : SigHom Alg (quotientAlgebra C) where
  func := C.cls
  resp := fun op args =>
    Quotient.sound (s := C.toSetoid) (C.isCong op _ _ (fun i =>
      C.isSymm (Quotient.exact (s := C.toSetoid) (C.cls_repr (C.cls (args i))))))

/-- The kernel of a homomorphism is a congruence. -/
def SigHom.ker {Sig : Signature} {A1 A2 : SigAlgebra Sig}
    (h : SigHom A1 A2) : Congruence A1 where
  rel a b := h.func a = h.func b
  isRefl _ := rfl
  isSymm hab := hab.symm
  isTrans hab hbc := hab.trans hbc
  isCong op args1 args2 hargs := by
    rw [h.resp, h.resp]
    exact _root_.congrArg (A2.interp op) (funext hargs)

/-- A homomorphism into each factor gives a homomorphism into the product. -/
noncomputable def SigHom.pair {Sig : Signature} {I : Type} {C : SigAlgebra Sig}
    {Algs : I → SigAlgebra Sig} (f : ∀ i, SigHom C (Algs i)) :
    SigHom C (productAlgebra Algs) where
  func c i := (f i).func c
  resp op args := funext fun i => (f i).resp op args

/-- The universal property of the product: there is exactly one homomorphism into it
    with the given components. -/
theorem SigHom.existsUnique_pair {Sig : Signature} {I : Type} {C : SigAlgebra Sig}
    {Algs : I → SigAlgebra Sig} (f : ∀ i, SigHom C (Algs i)) :
    ∃ h : SigHom C (productAlgebra Algs),
      (∀ i c, h.func c i = (f i).func c) ∧
      ∀ g : SigHom C (productAlgebra Algs), (∀ i c, g.func c i = (f i).func c) → g = h := by
  refine ⟨SigHom.pair f, fun _ _ => rfl, fun g hg => ?_⟩
  have hfunc : g.func = (SigHom.pair f).func := funext fun c => funext fun i => hg i c
  cases g
  cases hfunc
  rfl

/-! ## Term Algebra -/

/-- The term algebra: carrier is terms, operations are term constructors. -/
noncomputable def termAlgebra (Sig : Signature) (Var : Type) :
    SigAlgebra Sig where
  Car := Term Sig Var
  interp := fun op args => Term.app op args

/-- Evaluation in the term algebra under `var` is the identity. -/
theorem eval_termAlgebra_var {Sig : Signature} {Var : Type}
    (t : Term Sig Var) :
    eval (termAlgebra Sig Var) Term.var t = t := by
  induction t with
  | var x => rfl
  | app op ts ih =>
    simp [eval, termAlgebra]
    funext i
    exact ih i

/-- Path from eval-in-term-algebra to identity. -/
noncomputable def eval_termAlgebra_var_path {Sig : Signature} {Var : Type}
    (t : Term Sig Var) :
    Path (eval (termAlgebra Sig Var) Term.var t) t :=
  Path.mk [Step.mk _ _ (eval_termAlgebra_var t)] (eval_termAlgebra_var t)

/-- Evaluation in the term algebra with a general environment equals
    substitution application. -/
theorem eval_termAlgebra_eq_applySubst {Sig : Signature} {Var : Type}
    (sigma : Subst Sig Var) (t : Term Sig Var) :
    eval (termAlgebra Sig Var) sigma t = applySubst sigma t := by
  induction t with
  | var x => rfl
  | app op ts ih =>
    simp [eval, termAlgebra, applySubst]
    funext i
    exact ih i

/-- Path witnessing the eval/applySubst correspondence. -/
noncomputable def eval_subst_path {Sig : Signature} {Var : Type}
    (sigma : Subst Sig Var) (t : Term Sig Var) :
    Path (eval (termAlgebra Sig Var) sigma t) (applySubst sigma t) :=
  let h := eval_termAlgebra_eq_applySubst sigma t
  Path.mk [Step.mk _ _ h] h

/-! ## Substitution Compositionality -/

/-- Applying composed substitutions equals composing applications. -/
theorem applySubst_comp {Sig : Signature} {Var : Type}
    (sigma tau : Subst Sig Var) (t : Term Sig Var) :
    applySubst sigma (applySubst tau t) = applySubst (compSubst sigma tau) t := by
  induction t with
  | var x => rfl
  | app op ts ih =>
    simp [applySubst]
    funext i
    exact ih i

/-- Path for substitution compositionality. -/
noncomputable def subst_comp_path {Sig : Signature} {Var : Type}
    (sigma tau : Subst Sig Var) (t : Term Sig Var) :
    Path (applySubst sigma (applySubst tau t))
         (applySubst (compSubst sigma tau) t) :=
  let h := applySubst_comp sigma tau t
  Path.mk [Step.mk _ _ h] h

/-! ## Unifiers -/

/-- A unifier for two terms is a substitution making them equal. -/
noncomputable def IsUnifier {Sig : Signature} {Var : Type}
    (sigma : Subst Sig Var) (s t : Term Sig Var) : Prop :=
  applySubst sigma s = applySubst sigma t

/-- `sigma` is more general than `tau`: `tau` factors through `sigma`. -/
noncomputable def IsMoreGeneral {Sig : Signature} {Var : Type}
    (sigma tau : Subst Sig Var) : Prop :=
  ∃ rho : Subst Sig Var, ∀ x, applySubst rho (sigma x) = tau x

/-- A substitution less general than a unifier is a unifier. -/
theorem IsUnifier.of_isMoreGeneral {Sig : Signature} {Var : Type}
    {sigma tau : Subst Sig Var} {s t : Term Sig Var}
    (hunif : IsUnifier sigma s t) (hmg : IsMoreGeneral sigma tau) :
    IsUnifier tau s t := by
  obtain ⟨rho, hrho⟩ := hmg
  have htau : tau = compSubst rho sigma := funext fun x => (hrho x).symm
  unfold IsUnifier at hunif ⊢
  rw [htau, ← applySubst_comp, ← applySubst_comp, hunif]

/-! ## Equational Closure Properties -/

/-- An equational theory is closed under substitution instances. -/
noncomputable def substClosed {Sig : Signature} {Var : Type}
    (Thy : EqTheory Sig Var) : Prop :=
  ∀ eq : Equation Sig Var, Thy eq → ∀ sigma : Subst Sig Var,
    Thy ⟨applySubst sigma eq.lhs, applySubst sigma eq.rhs⟩

/-- Helper: evaluation of a substituted term. -/
theorem eval_applySubst {Sig : Signature} {Var : Type}
    (Alg : SigAlgebra Sig) (env : Env Sig Alg Var)
    (sigma : Subst Sig Var) (t : Term Sig Var) :
    eval Alg env (applySubst sigma t) =
      eval Alg (fun x => eval Alg env (sigma x)) t := by
  induction t with
  | var x => rfl
  | app op ts ih =>
    simp [eval, applySubst]
    congr 1; funext i; exact ih i

/-- The theory of any class of algebras is substitution-closed. -/
theorem theoryOf_substClosed {Sig : Signature} {Var : Type}
    (K : SigAlgebra Sig → Prop) : substClosed (theoryOf (Var := Var) K) := by
  intro eq heq sigma Alg hK env
  rw [eval_applySubst, eval_applySubst]
  exact heq Alg hK (fun x => eval Alg env (sigma x))

/-! ## Equational Deduction: Soundness and Completeness -/

/-- Equational deduction from a theory: an equivalence relation on terms, closed under
    the operations and containing every substitution instance of an axiom. -/
inductive Derives {Sig : Signature} {Var : Type} (Thy : EqTheory Sig Var) :
    Term Sig Var → Term Sig Var → Prop where
  | refl (t : Term Sig Var) : Derives Thy t t
  | symm {s t : Term Sig Var} : Derives Thy s t → Derives Thy t s
  | trans {s t u : Term Sig Var} : Derives Thy s t → Derives Thy t u → Derives Thy s u
  | congr (op : Sig.OpSym) {args1 args2 : Fin (Sig.arity op) → Term Sig Var} :
      (∀ i, Derives Thy (args1 i) (args2 i)) →
      Derives Thy (Term.app op args1) (Term.app op args2)
  | inst (eq : Equation Sig Var) (hmem : Thy eq) (sigma : Subst Sig Var) :
      Derives Thy (applySubst sigma eq.lhs) (applySubst sigma eq.rhs)

/-- Soundness: a derived equation holds in every model. -/
theorem Derives.sound {Sig : Signature} {Var : Type} {Thy : EqTheory Sig Var}
    {s t : Term Sig Var} (h : Derives Thy s t) : eqConsequence Thy ⟨s, t⟩ := by
  intro Alg hmodel env
  change eval Alg env s = eval Alg env t
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congr op _ ih => exact _root_.congrArg (Alg.interp op) (funext ih)
  | inst eq hmem sigma =>
    rw [eval_applySubst, eval_applySubst]
    exact hmodel eq hmem (fun x => eval Alg env (sigma x))

/-- Derivability is a congruence on the term algebra. -/
def derivesCongruence {Sig : Signature} {Var : Type} (Thy : EqTheory Sig Var) :
    Congruence (termAlgebra Sig Var) where
  rel := Derives Thy
  isRefl := Derives.refl
  isSymm := Derives.symm
  isTrans := Derives.trans
  isCong := fun op _ _ h => Derives.congr op h

/-- The term algebra modulo derivability is a model of the theory. -/
theorem quotient_isModel {Sig : Signature} {Var : Type} (Thy : EqTheory Sig Var) :
    isModel (quotientAlgebra (derivesCongruence Thy)) Thy := by
  intro eq hmem env
  let C := derivesCongruence Thy
  let sigma : Subst Sig Var := fun x => C.repr (env x)
  have henv : (fun x => C.mkHom.func (sigma x)) = env := funext fun x => C.cls_repr (env x)
  have heval : ∀ t : Term Sig Var,
      eval (quotientAlgebra C) env t = C.cls (applySubst sigma t) := by
    intro t
    rw [← henv, ← eval_termAlgebra_eq_applySubst]
    exact (hom_eval C.mkHom sigma t).symm
  rw [heval, heval]
  exact Quotient.sound (s := C.toSetoid) (Derives.inst eq hmem sigma)

/-- Completeness: an equation that holds in every model is derivable. -/
theorem Derives.complete {Sig : Signature} {Var : Type} {Thy : EqTheory Sig Var}
    {s t : Term Sig Var} (h : eqConsequence Thy ⟨s, t⟩) : Derives Thy s t := by
  let C := derivesCongruence Thy
  have heval : ∀ u : Term Sig Var,
      eval (quotientAlgebra C) (fun x => C.mkHom.func (Term.var x)) u = C.cls u := by
    intro u
    exact (hom_eval C.mkHom Term.var u).symm.trans
      (_root_.congrArg C.cls (eval_termAlgebra_var u))
  have hq := h (quotientAlgebra C) (quotient_isModel Thy) (fun x => C.mkHom.func (Term.var x))
  exact Quotient.exact (s := C.toSetoid) ((heval s).symm.trans (hq.trans (heval t)))

/-- Equational deduction proves exactly the semantic consequences of a theory. -/
theorem derives_iff_eqConsequence {Sig : Signature} {Var : Type}
    (Thy : EqTheory Sig Var) (s t : Term Sig Var) :
    Derives Thy s t ↔ eqConsequence Thy ⟨s, t⟩ :=
  ⟨Derives.sound, Derives.complete⟩

end ComputationalPaths.Path.Algebra.EquationalLogicDeep
