/-
# Type-Theoretic Paths via Computational Paths (Deep)

Type-theoretic identity-type concepts encoded through computational
paths on concrete types (Bool, Nat).  We develop:

* J eliminator via transport
* Based path induction
* ap (action on paths via congrArg)
* Function extensionality (Lean's `funext`)
* Quasi-equivalences
* 2-paths, which are equalities in `Prop`.  Any two of them with the same ends are equal
  by proof irrelevance, so the Eckmann–Hilton statement holds without its argument.

Every theorem uses zero sorry, zero Path.ofEq, zero local Step
redefinition.  All steps are constructed via Step.mk with concrete
decidable-equality witnesses.
-/

import ComputationalPaths.Path.Basic.Core
import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace TypeTheoreticPathsDeep

open ComputationalPaths.Path

universe u v

/-! ## Section 1 — J eliminator via transport -/

/-- The J eliminator: given a family D over pairs (b, proof a = b),
    a base case for refl, and a path p, produce D b p.proof.
    We implement via Eq.recOn on the proof field. -/
noncomputable def J {A : Type u} (a : A)
    (D : (b : A) → a = b → Sort v)
    (d : D a rfl)
    {b : A} (p : Path a b) : D b p.proof :=
  Eq.recOn p.proof d

/-- J on refl computes to the base case. -/
theorem J_refl {A : Type u} (a : A)
    (D : (b : A) → a = b → Sort v)
    (d : D a rfl) :
    J a D d (Path.refl a) = d := rfl

/-- J on Bool with a concrete family. -/
theorem J_bool_concrete :
    J true (fun b _ => b = true) rfl (Path.refl true) = rfl := rfl

/-- J on Nat with a concrete family. -/
theorem J_nat_concrete :
    J 0 (fun b _ => b = 0) rfl (Path.refl (0 : Nat)) = rfl := rfl

/-- J is derivable from transport: for a non-dependent family. -/
theorem J_from_transport {A : Type u} {a b : A}
    (D : A → Sort v) (d : D a) (p : Path a b) :
    J a (fun b _ => D b) d p = Path.transport p d := by
  cases p with | mk steps proof => cases proof; rfl

/-! ## Section 2 — Based path induction -/

/-- Based path induction via J. -/
noncomputable def basedPathInd {A : Type u} (a : A)
    (C : (b : A) → a = b → Sort v)
    (c : C a rfl)
    (b : A) (p : Path a b) : C b p.proof :=
  J a C c p

/-- Based path induction computes on refl. -/
theorem basedPathInd_refl {A : Type u} (a : A)
    (C : (b : A) → a = b → Sort v)
    (c : C a rfl) :
    basedPathInd a C c a (Path.refl a) = c := rfl

/-- Unbased path induction. -/
noncomputable def unbasedPathInd {A : Type u}
    (C : (a b : A) → a = b → Sort v)
    (c : ∀ a, C a a rfl)
    (a b : A) (p : Path a b) : C a b p.proof :=
  basedPathInd a (C a) (c a) b p

/-- Unbased computes on refl. -/
theorem unbasedPathInd_refl {A : Type u}
    (C : (a b : A) → a = b → Sort v)
    (c : ∀ a, C a a rfl)
    (a : A) :
    unbasedPathInd C c a a (Path.refl a) = c a := rfl

/-- Based = unbased induction agree on refl. -/
theorem based_eq_unbased {A : Type u} (a : A)
    (C : (b : A) → a = b → Sort v)
    (c : C a rfl) :
    basedPathInd a C c a (Path.refl a) =
    c := rfl

/-! ## Section 3 — ap (action on paths) -/

/-- ap: the action of a function on paths, defined via congrArg. -/
noncomputable def ap {A : Type u} {B : Type v} (f : A → B) {a b : A}
    (p : Path a b) : Path (f a) (f b) :=
  Path.congrArg f p

/-- ap on refl. -/
theorem ap_refl {A : Type u} {B : Type v} (f : A → B) (a : A) :
    ap f (Path.refl a) = Path.refl (f a) := by
  simp [ap]

/-- ap distributes over trans. -/
theorem ap_trans {A : Type u} {B : Type v} (f : A → B) {a b c : A}
    (p : Path a b) (q : Path b c) :
    ap f (Path.trans p q) = Path.trans (ap f p) (ap f q) := by
  simp [ap]

/-- ap distributes over symm. -/
theorem ap_symm {A : Type u} {B : Type v} (f : A → B) {a b : A}
    (p : Path a b) :
    ap f (Path.symm p) = Path.symm (ap f p) := by
  simp [ap]

/-- ap of composition = composition of ap. -/
theorem ap_comp {A B C : Type u} (f : B → C) (g : A → B) {a b : A}
    (p : Path a b) :
    ap (f ∘ g) p = ap f (ap g p) := by
  simp [ap, Function.comp]

/-- ap of identity proof. -/
theorem ap_id {A : Type u} {a b : A} (p : Path a b) :
    (ap id p).proof = p.proof := by
  simp

/-- ap not on Bool refl. -/
theorem ap_not_bool_refl :
    ap not (Path.refl true) = Path.refl false := by
  simp [ap]

/-- ap Nat.succ on Nat refl. -/
theorem ap_succ_nat_refl :
    ap Nat.succ (Path.refl 0) = Path.refl 1 := by
  simp [ap]

/-- ap preserves trans for Bool. -/
theorem ap_not_trans :
    ap not (Path.trans (Path.refl true) (Path.refl true)) =
    Path.trans (ap not (Path.refl true)) (ap not (Path.refl true)) :=
  ap_trans not (Path.refl true) (Path.refl true)

/-- ap preserves symm for Bool. -/
theorem ap_not_symm :
    ap not (Path.symm (Path.refl true)) =
    Path.symm (ap not (Path.refl true)) :=
  ap_symm not (Path.refl true)

/-! ### Wave-two anchor evidence for `ap` -/

/-- Function action on paths with the concrete source trace and unit rewrite evidence. -/
structure ApActionWitness {A : Type u} {B : Type v} (f : A → B) {a b : A} where
  source : Path a b
  image : Path (f a) (f b)
  image_eq : image = ap f source
  leftUnitRw : RwEq (Path.trans (Path.refl (f a)) image) image

/-- Bool `not` action anchored by a one-step source trace. -/
noncomputable def apNotBoolWitness :
    ApActionWitness (A := Bool) (B := Bool) not (a := true) (b := true) where
  source := Path.mk [ComputationalPaths.Step.mk true true rfl] rfl
  image := ap not (Path.mk [ComputationalPaths.Step.mk true true rfl] rfl)
  image_eq := rfl
  leftUnitRw := rweq_cmpA_refl_left (ap not (Path.mk [ComputationalPaths.Step.mk true true rfl] rfl))

/-- Nat successor action anchored by a one-step source trace. -/
noncomputable def apSuccNatWitness :
    ApActionWitness (A := Nat) (B := Nat) Nat.succ (a := 0) (b := 0) where
  source := Path.mk [ComputationalPaths.Step.mk 0 0 rfl] rfl
  image := ap Nat.succ (Path.mk [ComputationalPaths.Step.mk 0 0 rfl] rfl)
  image_eq := rfl
  leftUnitRw := rweq_cmpA_refl_left (ap Nat.succ (Path.mk [ComputationalPaths.Step.mk 0 0 rfl] rfl))

/-! ## Section 4 — Function extensionality -/

/-- Function extensionality: Lean's `funext`. -/
theorem funext_path {A : Type u} {B : Type v} {f g : A → B}
    (h : ∀ x, f x = g x) : f = g :=
  funext h

/-- Pointwise paths give function equality. -/
theorem pointwise_to_funEq {A : Type u} {B : Type v} {f g : A → B}
    (h : ∀ x, Path (f x) (g x)) : f = g :=
  funext (fun x => (h x).proof)

/-- Function path from pointwise refl. -/
theorem funext_refl {A : Type u} {B : Type v} (f : A → B) :
    pointwise_to_funEq (fun x => Path.refl (f x)) = rfl := by
  rfl

/-- Dependent function extensionality. -/
theorem dfunext_path {A : Type u} {B : A → Type v} {f g : ∀ x, B x}
    (h : ∀ x, f x = g x) : f = g :=
  funext h

/-- Dependent pointwise paths give function equality. -/
theorem dpointwise_to_funEq {A : Type u} {B : A → Type v} {f g : ∀ x, B x}
    (h : ∀ x, Path (f x) (g x)) : f = g :=
  funext (fun x => (h x).proof)

/-! ## Section 5 — Quasi-equivalences -/

/-- A quasi-inverse for f is a g with section and retraction paths. -/
structure QuasiInverse {A : Type u} {B : Type v} (f : A → B) where
  inv : B → A
  sect : ∀ a, Path (inv (f a)) a
  retr : ∀ b, Path (f (inv b)) b

/-- A quasi-equivalence. -/
structure QEquiv (A : Type u) (B : Type v) where
  toFun : A → B
  qinv : QuasiInverse toFun

/-- Identity is a quasi-equivalence. -/
noncomputable def QEquiv.refl (A : Type u) : QEquiv A A :=
  QEquiv.mk id (QuasiInverse.mk id (fun _ => Path.refl _) (fun _ => Path.refl _))

/-- Inverse quasi-equivalence. -/
noncomputable def QEquiv.symm {A B : Type u} (e : QEquiv A B) : QEquiv B A where
  toFun := e.qinv.inv
  qinv := {
    inv := e.toFun
    sect := e.qinv.retr
    retr := e.qinv.sect
  }

/-- Composition of quasi-equivalences. -/
noncomputable def QEquiv.trans {A B C : Type u} (e₁ : QEquiv A B) (e₂ : QEquiv B C) :
    QEquiv A C where
  toFun := e₂.toFun ∘ e₁.toFun
  qinv := {
    inv := e₁.qinv.inv ∘ e₂.qinv.inv
    sect := fun a => by
      have h₁ := e₂.qinv.sect (e₁.toFun a)
      have h₂ := e₁.qinv.sect a
      exact Path.mk (h₂.steps) (by
        simp [Function.comp]
        calc e₁.qinv.inv (e₂.qinv.inv (e₂.toFun (e₁.toFun a)))
            = e₁.qinv.inv (e₁.toFun a) := _root_.congrArg e₁.qinv.inv h₁.proof
          _ = a := h₂.proof)
    retr := fun c => by
      have h₁ := e₂.qinv.retr c
      have h₂ := e₁.qinv.retr (e₂.qinv.inv c)
      exact Path.mk (h₁.steps) (by
        simp [Function.comp]
        calc e₂.toFun (e₁.toFun (e₁.qinv.inv (e₂.qinv.inv c)))
            = e₂.toFun (e₂.qinv.inv c) := _root_.congrArg e₂.toFun h₂.proof
          _ = c := h₁.proof)
  }

/-- Bool ≃ Bool via not. -/
noncomputable def qequivBoolNot : QEquiv Bool Bool where
  toFun := not
  qinv := {
    inv := not
    sect := fun a => by
      cases a
      · exact Path.mk [ComputationalPaths.Step.mk true true rfl] rfl
      · exact Path.mk [ComputationalPaths.Step.mk false false rfl] rfl
    retr := fun b => by
      cases b
      · exact Path.mk [ComputationalPaths.Step.mk true true rfl] rfl
      · exact Path.mk [ComputationalPaths.Step.mk false false rfl] rfl
  }

/-- A quasi-equivalence sample with concrete section/retraction paths and rewrites. -/
structure QEquivAnchor (A : Type u) (B : Type v) where
  equiv : QEquiv A B
  sample : A
  sectionPath : Path (equiv.qinv.inv (equiv.toFun sample)) sample
  retractionPath : Path (equiv.toFun (equiv.qinv.inv (equiv.toFun sample))) (equiv.toFun sample)
  sectionUnitRw :
    RwEq (Path.trans (Path.refl (equiv.qinv.inv (equiv.toFun sample))) sectionPath) sectionPath
  retractionCancelRw :
    RwEq (Path.trans retractionPath (Path.symm retractionPath))
      (Path.refl (equiv.toFun (equiv.qinv.inv (equiv.toFun sample))))

/-- Bool negation quasi-equivalence anchored at `true`. -/
noncomputable def qequivBoolNotAnchor : QEquivAnchor Bool Bool where
  equiv := qequivBoolNot
  sample := true
  sectionPath := qequivBoolNot.qinv.sect true
  retractionPath := qequivBoolNot.qinv.retr (qequivBoolNot.toFun true)
  sectionUnitRw := rweq_cmpA_refl_left (qequivBoolNot.qinv.sect true)
  retractionCancelRw := rweq_cmpA_inv_right (qequivBoolNot.qinv.retr (qequivBoolNot.toFun true))

/-- Quasi-inverse is unique up to path (propositional equality on inv). -/
theorem qinv_unique {A B : Type u} (f : A → B)
    (qi₁ qi₂ : QuasiInverse f) :
    qi₁.inv = qi₂.inv := by
  funext b
  have h₁ := qi₁.retr b
  have h₂ := qi₂.sect (qi₁.inv b)
  calc qi₁.inv b
      = qi₂.inv (f (qi₁.inv b)) := h₂.proof.symm
    _ = qi₂.inv b := _root_.congrArg qi₂.inv h₁.proof

/-- QEquiv.refl is neutral for trans (left). -/
theorem qequiv_trans_refl_left {A B : Type u} (e : QEquiv A B) :
    (QEquiv.trans (QEquiv.refl A) e).toFun = e.toFun := rfl

/-- QEquiv.refl is neutral for trans (right). -/
theorem qequiv_trans_refl_right {A B : Type u} (e : QEquiv A B) :
    (QEquiv.trans e (QEquiv.refl B)).toFun = e.toFun := rfl

/-- Double symm returns to original function. -/
theorem qequiv_symm_symm {A B : Type u} (e : QEquiv A B) :
    (QEquiv.symm (QEquiv.symm e)).toFun = e.toFun := rfl

/-! ## Section 6 — 2-paths and proof irrelevance -/

/-- 2-paths: equalities between paths (Prop level). -/
noncomputable def TwoPath {A : Type u} {a b : A} (p q : Path a b) := p = q

/-- Vertical composition of 2-paths. -/
noncomputable def vcomp {A : Type u} {a b : A} {p q r : Path a b}
    (α : TwoPath p q) (β : TwoPath q r) : TwoPath p r :=
  α.trans β

/-- The conclusion of Eckmann–Hilton: 2-paths at `refl` commute.  Here it is proof
irrelevance: any two proofs of the same equality are equal, at any path. -/
theorem eckmann_hilton {A : Type u} {a : A}
    (α β : TwoPath (Path.refl a) (Path.refl a)) :
    vcomp α β = vcomp β α := by
  apply Subsingleton.elim

/-- Vertical composition is associative. -/
theorem vcomp_assoc {A : Type u} {a b : A} {p q r s : Path a b}
    (α : TwoPath p q) (β : TwoPath q r) (γ : TwoPath r s) :
    vcomp (vcomp α β) γ = vcomp α (vcomp β γ) := by
  apply Subsingleton.elim

/-- Vertical composition with refl (left). -/
theorem vcomp_refl_left {A : Type u} {a b : A} {p q : Path a b}
    (α : TwoPath p q) :
    vcomp (Eq.refl p) α = α := by
  apply Subsingleton.elim

/-- Vertical composition with refl (right). -/
theorem vcomp_refl_right {A : Type u} {a b : A} {p q : Path a b}
    (α : TwoPath p q) :
    vcomp α (Eq.refl q) = α := by
  apply Subsingleton.elim

/-- Concrete Eckmann–Hilton on Bool loops. -/
theorem eckmann_hilton_bool
    (α β : @TwoPath Bool true true (Path.refl true) (Path.refl true)) :
    vcomp α β = vcomp β α :=
  eckmann_hilton α β

/-- Concrete Eckmann–Hilton on Nat loops. -/
theorem eckmann_hilton_nat
    (α β : @TwoPath Nat 0 0 (Path.refl 0) (Path.refl 0)) :
    vcomp α β = vcomp β α :=
  eckmann_hilton α β

/-- The same statement as `eckmann_hilton`.  No horizontal composition or interchange law
is used; `whisker_nat` is the interchange of the two whiskerings. -/
theorem eckmann_hilton_interchange {A : Type u} {a : A}
    (α β : TwoPath (Path.refl a) (Path.refl a)) :
    vcomp α β = vcomp β α :=
  eckmann_hilton α β

/-- A loop with two 2-paths on it, a rewrite for the right unit, and their commuting,
which always holds by proof irrelevance. -/
structure EckmannHiltonAnchor {A : Type u} (a : A) where
  loop : Path a a
  alpha : TwoPath loop loop
  beta : TwoPath loop loop
  rightUnitRw : RwEq (Path.trans loop (Path.refl a)) loop
  commute : vcomp alpha beta = vcomp beta alpha

/-! ## Section 7 — ap interaction with J -/

/-- ap after J computes correctly. -/
theorem ap_J {A : Type u} {B : Type v} (f : A → B) (a : A) :
    ap f (Path.refl a) = Path.refl (f a) :=
  ap_refl f a

/-- J produces the same result as transport for function application families. -/
theorem J_eq_transport {A : Type u} {D : A → Sort v} {a b : A}
    (p : Path a b) (d : D a) :
    J a (fun b _ => D b) d p = Path.transport p d := by
  cases p with | mk steps proof => cases proof; rfl

/-- ap of const function has correct proof. -/
theorem ap_const_proof {A : Type u} {B : Type v} (b : B) {a₁ a₂ : A}
    (p : Path a₁ a₂) :
    (ap (fun _ => b) p).proof = rfl := by
  cases p with | mk _ proof => cases proof; rfl

/-! ## Section 8 — Transport via J -/

/-- Transport is a special case of J. -/
theorem transport_via_J {A : Type u} {D : A → Sort v}
    {a b : A} (p : Path a b) (d : D a) :
    Path.transport p d = J a (fun b _ => D b) d p := by
  cases p with | mk _ proof => cases proof; rfl

/-- Transport of a path proof level. -/
theorem transport_path_proof {A : Type u} {a b c : A}
    (p : Path a b) (q : Path a c) :
    (Path.transport (D := fun x => Path x c) p q).proof =
    (Path.trans (Path.symm p) q).proof := by
  apply Subsingleton.elim

/-! ## Section 9 — Singleton contractibility -/

/-- The based path space is contractible (proof level). -/
theorem based_path_space_contr {A : Type u} (a : A) (b : A) (p : Path a b) :
    (⟨b, p.proof⟩ : Σ' (b : A), a = b) = ⟨a, rfl⟩ := by
  cases p with | mk _ proof => cases proof; rfl

/-- Singleton type is contractible (Bool). -/
theorem singleton_contr_bool (p : Path true true) :
    (⟨true, p.proof⟩ : Σ' (b : Bool), true = b) = ⟨true, rfl⟩ :=
  based_path_space_contr true true p

/-- Singleton type is contractible (Nat). -/
theorem singleton_contr_nat (p : Path (0:Nat) 0) :
    (⟨0, p.proof⟩ : Σ' (b : Nat), 0 = b) = ⟨0, rfl⟩ :=
  based_path_space_contr 0 0 p

/-! ## Section 10 — Fiber and equivalence -/

/-- Fiber of a function over a point. -/
structure Fiber {A : Type u} {B : Type v} (f : A → B) (b : B) where
  point : A
  path : Path (f point) b

/-- Fiber of id over any point. -/
noncomputable def Fiber.idFiber {A : Type u} (a : A) : Fiber id a :=
  Fiber.mk a (Path.refl a)

/-- Fiber of not over false. -/
noncomputable def Fiber.notFalse : Fiber not false :=
  Fiber.mk true (Path.mk [ComputationalPaths.Step.mk false false rfl] rfl)

/-- Fiber of not over true. -/
noncomputable def Fiber.notTrue : Fiber not true :=
  Fiber.mk false (Path.mk [ComputationalPaths.Step.mk true true rfl] rfl)

/-- Fiber of Nat.succ over 1. -/
noncomputable def Fiber.succ1 : Fiber Nat.succ 1 :=
  Fiber.mk 0 (Path.mk [ComputationalPaths.Step.mk 1 1 rfl] rfl)

/-! ## Section 11 — Path algebra via ap -/

/-- ap preserves refl (concrete Bool). -/
theorem ap_id_bool :
    (ap id (Path.refl true)).proof = (Path.refl true).proof := by
  rfl

/-- ap preserves refl (concrete Nat). -/
theorem ap_id_nat :
    (ap id (Path.refl (0:Nat))).proof = (Path.refl 0).proof := by
  rfl

/-- ap distributes over fourfold trans. -/
theorem ap_trans4 {A B : Type u} (f : A → B) {a b c d e : A}
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    ap f (Path.trans (Path.trans (Path.trans p q) r) s) =
    Path.trans (Path.trans (Path.trans (ap f p) (ap f q)) (ap f r)) (ap f s) := by
  simp [ap]

/-! ## Section 12 — Pair paths -/

/-- Path in a sigma type from component equalities. -/
theorem sigma_path {A : Type u} {B : A → Type v}
    {x y : (a : A) × B a}
    (p : x.1 = y.1) (q : (p ▸ x.2) = y.2) :
    x = y := by
  cases x; cases y; simp at p; subst p; simp at q; subst q; rfl

/-- Sigma path applied to rfl yields rfl on a concrete example. -/
theorem sigma_path_rfl_nat :
    sigma_path (B := fun _ => Nat) (x := ⟨true, 0⟩) (y := ⟨true, 0⟩) rfl rfl = rfl := by
  rfl

/-! ## Section 13 — Path groupoid laws via J -/

/-- Left inverse law via J. -/
theorem left_inv_proof {A : Type u} {a b : A} (p : Path a b) :
    (Path.trans (Path.symm p) p).proof = rfl := by
  cases p with | mk _ h => cases h; rfl

/-- Right inverse law via J. -/
theorem right_inv_proof {A : Type u} {a b : A} (p : Path a b) :
    (Path.trans p (Path.symm p)).proof = rfl := by
  cases p with | mk _ h => cases h; rfl

/-- Associativity via direct proof. -/
theorem assoc_proof {A : Type u} {a b c d : A}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    (Path.trans (Path.trans p q) r).proof =
    (Path.trans p (Path.trans q r)).proof := by
  apply Subsingleton.elim

/-! ## Section 14 — Naturality of ap -/

/-- Naturality: ap f (trans p q) = trans (ap f p) (ap f q). -/
theorem ap_naturality {A B : Type u} (f : A → B) {a b c : A}
    (p : Path a b) (q : Path b c) :
    ap f (Path.trans p q) = Path.trans (ap f p) (ap f q) :=
  ap_trans f p q

/-- ap preserves proof equality. -/
theorem ap_proof {A B : Type u} (f : A → B) {a b : A} (p : Path a b) :
    (ap f p).proof = _root_.congrArg f p.proof := rfl

/-! ## Section 15 — Higher path operations -/

/-- ap2: action on 2-paths (proof-level). -/
theorem ap2_proof {A B : Type u} (f : A → B) {a b : A} {p q : Path a b}
    (α : p = q) : ap f p = ap f q := by
  subst α; rfl

/-- ap2 on refl. -/
theorem ap2_refl {A B : Type u} (f : A → B) {a b : A} (p : Path a b) :
    ap2_proof f (Eq.refl p) = rfl := rfl

/-! ## Section 16 — Concrete step constructions -/

/-- Construct a Bool path via explicit step. -/
noncomputable def boolPath (b : Bool) : Path b b :=
  Path.mk [ComputationalPaths.Step.mk b b rfl] rfl

/-- Construct a Nat path via explicit step. -/
noncomputable def natPath (n : Nat) : Path n n :=
  Path.mk [ComputationalPaths.Step.mk n n rfl] rfl

/-- trans of Bool paths. -/
def boolPath_trans (b : Bool) :
    Path.trans (boolPath b) (boolPath b) =
    Path.mk [ComputationalPaths.Step.mk b b rfl, ComputationalPaths.Step.mk b b rfl] rfl := by
  simp [boolPath, Path.trans]

/-- symm of Bool path. -/
def boolPath_symm (b : Bool) :
    Path.symm (boolPath b) =
    Path.mk [ComputationalPaths.Step.symm (ComputationalPaths.Step.mk b b rfl)] rfl := by
  simp [boolPath, Path.symm]

/-- trans of Nat paths. -/
def natPath_trans (n : Nat) :
    Path.trans (natPath n) (natPath n) =
    Path.mk [ComputationalPaths.Step.mk n n rfl, ComputationalPaths.Step.mk n n rfl] rfl := by
  simp [natPath, Path.trans]

/-- symm of Nat path. -/
def natPath_symm (n : Nat) :
    Path.symm (natPath n) =
    Path.mk [ComputationalPaths.Step.symm (ComputationalPaths.Step.mk n n rfl)] rfl := by
  simp [natPath, Path.symm]

/-- Bool Eckmann-Hilton anchor using the non-empty `boolPath true` loop. -/
noncomputable def eckmannHiltonBoolAnchor : EckmannHiltonAnchor true where
  loop := boolPath true
  alpha := rfl
  beta := rfl
  rightUnitRw := rweq_cmpA_refl_right (boolPath true)
  commute := rfl

/-- Nat Eckmann-Hilton anchor using the non-empty `natPath 0` loop. -/
noncomputable def eckmannHiltonNatAnchor : EckmannHiltonAnchor (0 : Nat) where
  loop := natPath 0
  alpha := rfl
  beta := rfl
  rightUnitRw := rweq_cmpA_refl_right (natPath 0)
  commute := rfl

/-! ## Section 17 — Transport and ap interaction -/

/-- Transport in a constant family is the identity (via ap). -/
theorem transport_const_ap {A : Type u} {B : Type v}
    {a b : A} (p : Path a b) (x : B) :
    Path.transport (D := fun _ => B) p x = x := by
  cases p with | mk _ proof => cases proof; rfl

/-- Transport along congrArg = transport in composite family. -/
theorem transport_ap_eq {A B : Type u} {P : B → Type u}
    (f : A → B) {a b : A} (p : Path a b) (x : P (f a)) :
    Path.transport (D := P) (ap f p) x =
    Path.transport (D := P ∘ f) p x := by
  cases p with | mk _ proof => cases proof; rfl

/-! ## Section 18 — Equivalence characterization -/

/-- Half-adjoint equivalence data.  `adj` compares two proofs of one equation, so it holds
automatically here. -/
structure HalfAdjEquiv (A : Type u) (B : Type v) where
  toFun : A → B
  invFun : B → A
  sect : ∀ a, Path (invFun (toFun a)) a
  retr : ∀ b, Path (toFun (invFun b)) b
  adj : ∀ a, (ap toFun (sect a)).proof = (retr (toFun a)).proof

/-- Identity as half-adjoint equivalence. -/
noncomputable def HalfAdjEquiv.refl (A : Type u) : HalfAdjEquiv A A where
  toFun := id
  invFun := id
  sect := fun a => Path.refl a
  retr := fun a => Path.refl a
  adj := fun _ => rfl

/-- Half-adjoint equivalence evidence anchored at one sample point. -/
structure HalfAdjointAnchor (A : Type u) (B : Type v) where
  equiv : HalfAdjEquiv A B
  sample : A
  sectionUnitRw :
    RwEq (Path.trans (Path.refl (equiv.invFun (equiv.toFun sample))) (equiv.sect sample))
      (equiv.sect sample)
  adjPath : Path (ap equiv.toFun (equiv.sect sample)) (equiv.retr (equiv.toFun sample))

/-- Identity half-adjoint equivalence anchored on Bool with explicit path evidence. -/
noncomputable def halfAdjBoolAnchor : HalfAdjointAnchor Bool Bool where
  equiv := HalfAdjEquiv.refl Bool
  sample := true
  sectionUnitRw := rweq_cmpA_refl_left ((HalfAdjEquiv.refl Bool).sect true)
  adjPath := Path.refl (ap id (Path.refl true))

/-- Half-adjoint equiv gives quasi-equivalence. -/
noncomputable def HalfAdjEquiv.toQEquiv {A B : Type u} (e : HalfAdjEquiv A B) : QEquiv A B where
  toFun := e.toFun
  qinv := {
    inv := e.invFun
    sect := e.sect
    retr := e.retr
  }

/-- Half-adjoint refl gives QEquiv.refl. -/
theorem halfAdj_refl_eq {A : Type u} :
    (HalfAdjEquiv.refl A).toQEquiv.toFun = (QEquiv.refl A).toFun := rfl

/-! ## Section 19 — Additional coherence -/

/-- Two reassociations agree (proof level). -/
theorem reassoc_agree {A : Type u} {a b c d e : A}
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    Path.trans_assoc_fourfold p q r s =
    Path.trans_assoc_fourfold_alt p q r s := by
  apply Subsingleton.elim

/-- All 2-paths between paths are equal (UIP consequence). -/
theorem two_path_unique {A : Type u} {a b : A} {p q : Path a b}
    (α β : p = q) : α = β :=
  Subsingleton.elim α β

/-! ## Section 20 — Whiskering operations -/

/-- Left whiskering a 2-path. -/
noncomputable def whiskerL {A : Type u} {a b c : A} (r : Path a b)
    {p q : Path b c} (α : p = q) :
    Path.trans r p = Path.trans r q :=
  _root_.congrArg (Path.trans r) α

/-- Right whiskering a 2-path. -/
noncomputable def whiskerR {A : Type u} {a b c : A}
    {p q : Path a b} (α : p = q) (r : Path b c) :
    Path.trans p r = Path.trans q r :=
  _root_.congrArg (fun t => Path.trans t r) α

/-- Whiskering refl is refl. -/
theorem whiskerL_refl {A : Type u} {a b c : A}
    (r : Path a b) (p : Path b c) :
    whiskerL r (Eq.refl p) = rfl := rfl

/-- Whiskering refl is refl. -/
theorem whiskerR_refl {A : Type u} {a b c : A}
    (p : Path a b) (r : Path b c) :
    whiskerR (Eq.refl p) r = rfl := rfl

/-- Whisker naturality. -/
theorem whisker_nat {A : Type u} {a b c : A}
    {p p' : Path a b} {q q' : Path b c}
    (α : p = p') (β : q = q') :
    (whiskerR α q).trans (whiskerL p' β) =
    (whiskerL p β).trans (whiskerR α q') := by
  cases α; cases β; rfl

/-! ## Section 21 — Concrete transport examples -/

/-- Transport in constant Bool family. -/
theorem transport_bool_family :
    Path.transport (D := fun _ => Nat) (Path.refl true) (42 : Nat) = 42 := rfl

/-- Transport Nat → Bool. -/
theorem transport_nat_family :
    Path.transport (D := fun _ => Bool) (Path.refl (0 : Nat)) true = true := rfl

/-- congrArg on Bool × Nat. -/
theorem congrArg_pair_bool :
    (Path.congrArg (fun b => (b, 0)) (Path.refl true)).proof = rfl := rfl

/-- congrArg on Nat × Bool. -/
theorem congrArg_pair_nat :
    (Path.congrArg (fun n => (n, true)) (Path.refl (0 : Nat))).proof = rfl := rfl

end TypeTheoreticPathsDeep
end Algebra
end Path
end ComputationalPaths
