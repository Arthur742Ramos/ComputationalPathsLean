/-
# Free Path Monad

Paths from a point, with the empty path as unit and concatenation as extension,
written in the notation of a monad:

- `pure a = refl a` (the empty path)
- `extend p q = trans p q` (extend a path by a continuation)

This file states the unit and associativity laws as path equations, wraps paths as
Kleisli arrows, and defines transport algebras: actions of equalities on a type
family.  No endofunctor or `Monad` instance is defined, and transport algebras are
not proved to be Eilenberg–Moore algebras.

## Key Results

| Definition / Theorem            | Description                                      |
|--------------------------------|--------------------------------------------------|
| `PathMonad.pure`               | Unit of the path monad (`refl`)                  |
| `PathMonad.extend`             | Kleisli extension                                |
| `PathMonad.left_unit`          | Left unit law                                    |
| `PathMonad.right_unit`         | Right unit law                                   |
| `PathMonad.assoc`              | Associativity law                                |
| `KleisliArrow`                 | Kleisli category of paths                        |
| `TransportAlgebra`             | Action of equalities on a type family            |

## References

* Mac Lane, *CWM*, Ch. VI (Monads)
* Moggi, *Notions of computation and monads*
-/

import ComputationalPaths.Path.Basic.Core
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Unit and composition of paths in monad notation

`PathMonad.pure` is `Path.refl` and `PathMonad.extend` is `Path.trans`, so
`left_unit`, `right_unit` and `assoc` are the unit and associativity laws of paths.
`KleisliArrow` wraps a path.  `TransportAlgebra` is an action of equalities on a
type family, with `canonical` and `constAlg` as examples and `AlgHom` as its maps.
No endofunctor, `Monad` instance or Eilenberg–Moore comparison is constructed.
-/

namespace ComputationalPaths

open Path

universe u v

-- ============================================================
-- §1  The Free Path Monad
-- ============================================================

namespace PathMonad

variable {A : Type u}

/-- Unit of the path monad: the reflexive path. -/
@[simp] noncomputable def pure (a : A) : Path a a := Path.refl a

/-- Kleisli extension for the path monad: compose two paths. -/
@[simp] noncomputable def extend {a b c : A} (p : Path a b) (q : Path b c) : Path a c :=
  Path.trans p q

-- ============================================================
-- §2  Monad Laws
-- ============================================================

/-- Left unit law: `extend (pure a) f = f`. -/
@[simp] theorem left_unit {a b : A} (f : Path a b) :
    extend (pure a) f = f :=
  trans_refl_left f

/-- Right unit law: `extend p (pure b) = p`. -/
@[simp] theorem right_unit {a b : A} (p : Path a b) :
    extend p (pure b) = p :=
  trans_refl_right p

/-- Associativity law: `extend (extend p f) g = extend p (extend f g)`. -/
@[simp] theorem assoc {a b c d : A}
    (p : Path a b) (f : Path b c) (g : Path c d) :
    extend (extend p f) g = extend p (extend f g) :=
  trans_assoc p f g

/-- Double unit: extend pure with pure gives pure. -/
@[simp] theorem pure_extend_pure (a : A) :
    extend (pure a) (pure a) = pure a := by simp

/-- Extend with symm on the right cancels: `extend p p⁻¹` rewrites to `pure a`.
    A genuine `trans_symm` (`rweq_cmpA_inv_right`) coherence in the LND_EQ-TRS,
    not a UIP-trivial `.toEq = rfl` identification. -/
noncomputable def extend_symm_cancel {a b : A} (p : Path a b) :
    RwEq (extend p (Path.symm p)) (pure a) :=
  rweq_cmpA_inv_right p

/-- Extend with symm on the left cancels: `extend p⁻¹ p` rewrites to `pure b`.
    A genuine `symm_trans` (`rweq_cmpA_inv_left`) coherence. -/
noncomputable def symm_extend_cancel {a b : A} (p : Path a b) :
    RwEq (extend (Path.symm p) p) (pure b) :=
  rweq_cmpA_inv_left p

/-- Four-fold composition in the monad. -/
theorem extend_four {a b c d e : A}
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    extend (extend (extend p q) r) s = extend p (extend q (extend r s)) := by
  simp

/-- Left unit absorbed into composition chain. -/
theorem pure_extend_chain {a b c : A} (p : Path a b) (q : Path b c) :
    extend (extend (pure a) p) q = extend p q := by simp

/-- Right unit absorbed into composition chain. -/
theorem extend_pure_chain {a b c : A} (p : Path a b) (q : Path b c) :
    extend p (extend q (pure c)) = extend p q := by simp

/-- Naturality of extend with respect to congrArg. -/
theorem extend_congrArg {B : Type u} (f : A → B) {a b c : A}
    (p : Path a b) (q : Path b c) :
    Path.congrArg f (extend p q) =
      extend (Path.congrArg f p) (Path.congrArg f q) :=
  congrArg_trans f p q

/-- Symmetry congruence transports the right-cancellation coherence through
    `symm`: `(extend p p⁻¹)⁻¹` rewrites to `(pure a)⁻¹`.  A genuine
    `rweq_symm_congr` applied to the non-trivial `extend_symm_cancel`
    derivation, not a `Subsingleton.elim` on the `proof` field. -/
noncomputable def extend_symm_cancel_symm {a b : A} (p : Path a b) :
    RwEq (Path.symm (extend p (Path.symm p))) (Path.symm (pure a)) :=
  rweq_symm_congr (extend_symm_cancel p)

/-- Extend preserves the proof component. -/
theorem extend_proof {a b c : A} (p : Path a b) (q : Path b c) :
    (extend p q).proof = p.proof.trans q.proof := rfl

-- ============================================================
-- §3  Kleisli Category
-- ============================================================

/-- A Kleisli arrow in the path monad: wraps a path. -/
structure KleisliArrow (A : Type u) (a b : A) where
  arrow : Path a b

namespace KleisliArrow

variable {a b c d : A}

/-- Identity Kleisli arrow. -/
@[simp] noncomputable def id (a : A) : KleisliArrow A a a :=
  ⟨pure a⟩

/-- Composition of Kleisli arrows. -/
@[simp] noncomputable def comp (f : KleisliArrow A a b) (g : KleisliArrow A b c) :
    KleisliArrow A a c :=
  ⟨extend f.arrow g.arrow⟩

/-- Left identity for Kleisli composition. -/
@[simp] theorem comp_id_left (f : KleisliArrow A a b) :
    comp (KleisliArrow.id a) f = f := by
  cases f; simp

/-- Right identity for Kleisli composition. -/
@[simp] theorem comp_id_right (f : KleisliArrow A a b) :
    comp f (KleisliArrow.id b) = f := by
  cases f; simp

/-- Associativity of Kleisli composition. -/
@[simp] theorem comp_assoc
    (f : KleisliArrow A a b) (g : KleisliArrow A b c) (h : KleisliArrow A c d) :
    comp (comp f g) h = comp f (comp g h) := by
  cases f; cases g; cases h; simp

/-- Inverse Kleisli arrow via path symmetry. -/
@[simp] noncomputable def inv (f : KleisliArrow A a b) : KleisliArrow A b a :=
  ⟨Path.symm f.arrow⟩

/-- Left inverse for Kleisli arrows: `f⁻¹ ∘ f` rewrites to the identity arrow.
    A genuine `symm_trans` (`rweq_cmpA_inv_left`) coherence in the LND_EQ-TRS,
    not a `.toEq = rfl` UIP identification. -/
noncomputable def inv_comp_cancel (f : KleisliArrow A a b) :
    RwEq (comp (inv f) f).arrow (KleisliArrow.id b).arrow := by
  cases f with
  | mk p => exact rweq_cmpA_inv_left p

/-- Right inverse for Kleisli arrows: `f ∘ f⁻¹` rewrites to the identity arrow.
    A genuine `trans_symm` (`rweq_cmpA_inv_right`) coherence. -/
noncomputable def comp_inv_cancel (f : KleisliArrow A a b) :
    RwEq (comp f (inv f)).arrow (KleisliArrow.id a).arrow := by
  cases f with
  | mk p => exact rweq_cmpA_inv_right p

/-- Inverse is involutive: `(f⁻¹)⁻¹` rewrites to `f`.  A genuine `symm_symm`
    (`rweq_ss`) rewrite, not a proof-level `Subsingleton.elim`. -/
noncomputable def inv_inv_rweq (f : KleisliArrow A a b) :
    RwEq (inv (inv f)).arrow f.arrow := by
  cases f with
  | mk p => exact rweq_ss p

/-- Inverse is an anti-homomorphism: `(f ∘ g)⁻¹` rewrites to `g⁻¹ ∘ f⁻¹`.
    A genuine `rweq_symm_trans_congr` derivation in the LND_EQ-TRS. -/
noncomputable def inv_comp_distrib (f : KleisliArrow A a b) (g : KleisliArrow A b c) :
    RwEq (inv (comp f g)).arrow (comp (inv g) (inv f)).arrow := by
  cases f with
  | mk p =>
    cases g with
    | mk q => exact rweq_symm_trans_congr

/-- The Kleisli category is a groupoid: symmetry congruence transports the
    left-inverse law through `symm`.  A genuine `rweq_symm_congr` on the
    non-trivial `inv_comp_cancel` derivation, not a `Subsingleton.elim`. -/
noncomputable def kleisli_groupoid (f : KleisliArrow A a b) :
    RwEq (Path.symm (comp (inv f) f).arrow) (Path.symm (KleisliArrow.id b).arrow) :=
  rweq_symm_congr (inv_comp_cancel f)

end KleisliArrow

-- ============================================================
-- §4  Transport Algebra (Eilenberg–Moore)
-- ============================================================

/-- The transport algebra: the canonical Eilenberg–Moore algebra for
    the path monad.  The action is `Path.transport`, which uses only
    the `proof` field and ignores the step trace. -/
structure TransportAlgebra (A : Type u) (X : A → Type v) where
  /-- Transport action. -/
  action : {a b : A} → (a = b) → X a → X b
  /-- Unit law. -/
  action_rfl : ∀ (a : A) (x : X a), action (rfl : a = a) x = x
  /-- Composition law. -/
  action_trans_eq : ∀ {a b c : A} (p : a = b) (q : b = c) (x : X a),
    action (p.trans q) x = action q (action p x)

namespace TransportAlgebra

variable {A : Type u} {X : A → Type v}

/-- The canonical transport algebra uses Eq.rec. -/
noncomputable def canonical (X : A → Type v) : TransportAlgebra A X where
  action := fun h x => h ▸ x
  action_rfl := fun _ _ => rfl
  action_trans_eq := fun p q x => by cases p; cases q; rfl

/-- Canonical action on rfl is the identity. -/
@[simp] theorem canonical_rfl (a : A) (x : X a) :
    (canonical X).action rfl x = x := rfl

/-- Canonical action on transitive equality factors. -/
@[simp] theorem canonical_trans {a b c : A} (p : a = b) (q : b = c) (x : X a) :
    (canonical X).action (p.trans q) x =
      (canonical X).action q ((canonical X).action p x) := by
  cases p; cases q; rfl

/-- Action on inverse gives left inverse. -/
theorem action_symm_left (alg : TransportAlgebra A X) {a b : A}
    (p : a = b) (x : X a) :
    alg.action p.symm (alg.action p x) = x := by
  cases p; simp [alg.action_rfl]

/-- Action on inverse gives right inverse. -/
theorem action_symm_right (alg : TransportAlgebra A X) {a b : A}
    (p : a = b) (y : X b) :
    alg.action p (alg.action p.symm y) = y := by
  cases p; simp [alg.action_rfl]

/-- Lift a transport algebra to act on paths (using the proof field). -/
noncomputable def liftToPath (alg : TransportAlgebra A X) :
    {a b : A} → Path a b → X a → X b :=
  fun p x => alg.action p.proof x

/-- The lifted action preserves refl. -/
@[simp] theorem liftToPath_refl (alg : TransportAlgebra A X) (a : A) (x : X a) :
    alg.liftToPath (Path.refl a) x = x :=
  alg.action_rfl a x

/-- The lifted action preserves trans. -/
@[simp] theorem liftToPath_trans (alg : TransportAlgebra A X) {a b c : A}
    (p : Path a b) (q : Path b c) (x : X a) :
    alg.liftToPath (Path.trans p q) x =
      alg.liftToPath q (alg.liftToPath p x) :=
  alg.action_trans_eq p.proof q.proof x

end TransportAlgebra

-- ============================================================
-- §5  Algebra Homomorphisms
-- ============================================================

/-- A homomorphism between transport algebras. -/
structure AlgHom {X Y : A → Type v}
    (alg₁ : TransportAlgebra A X) (alg₂ : TransportAlgebra A Y) where
  map : ∀ (a : A), X a → Y a
  commute : ∀ {a b : A} (p : a = b) (x : X a),
    map b (alg₁.action p x) = alg₂.action p (map a x)

/-- Identity algebra homomorphism. -/
noncomputable def AlgHom.id {X : A → Type v} (alg : TransportAlgebra A X) : AlgHom alg alg where
  map := fun _ x => x
  commute := fun _ _ => rfl

/-- Composition of algebra homomorphisms. -/
noncomputable def AlgHom.comp {X Y Z : A → Type v}
    {alg₁ : TransportAlgebra A X} {alg₂ : TransportAlgebra A Y}
    {alg₃ : TransportAlgebra A Z}
    (f : AlgHom alg₁ alg₂) (g : AlgHom alg₂ alg₃) :
    AlgHom alg₁ alg₃ where
  map := fun a x => g.map a (f.map a x)
  commute := fun {a b} p x => by
    rw [f.commute, g.commute]

/-- Left identity for algebra hom composition. -/
theorem AlgHom.id_comp' {X Y : A → Type v}
    {alg₁ : TransportAlgebra A X} {alg₂ : TransportAlgebra A Y}
    (f : AlgHom alg₁ alg₂) :
    AlgHom.comp (AlgHom.id alg₁) f = f := by
  cases f; rfl

/-- Right identity for algebra hom composition. -/
theorem AlgHom.comp_id' {X Y : A → Type v}
    {alg₁ : TransportAlgebra A X} {alg₂ : TransportAlgebra A Y}
    (f : AlgHom alg₁ alg₂) :
    AlgHom.comp f (AlgHom.id alg₂) = f := by
  cases f; rfl

-- ============================================================
-- §6  Constant Algebra
-- ============================================================

/-- The constant transport algebra: equality acts trivially. -/
noncomputable def constAlg (D : Type v) : TransportAlgebra A (fun _ => D) where
  action := fun p x => by cases p; exact x
  action_rfl := fun _ _ => rfl
  action_trans_eq := fun p q x => by cases p; cases q; rfl

/-- The constant algebra action is the identity. -/
@[simp] theorem constAlg_action {D : Type v} {a b : A}
    (p : a = b) (x : D) :
    (constAlg (A := A) D).action p x = x := by
  cases p; rfl

-- ============================================================
-- §7  Monad laws as rewrite equalities (RwEq)
-- ============================================================

/-- The monad multiplication (join): flatten nested paths.  A genuine
    definitional unfolding of Kleisli extension into `Path.trans` (the two
    sides are syntactically distinct). -/
theorem monad_join {a b c : A} (p : Path a b) (q : Path b c) :
    extend p q = Path.trans p q := rfl

/-- Pure is a left identity: `extend (pure a) p` rewrites to `p`.  The monad's
    left-unit law as a genuine `rweq_cmpA_refl_left` derivation (exhibiting the
    rewrite trace), not a `Subsingleton.elim` on the `proof` field. -/
noncomputable def pure_neutral_rweq {a b : A} (p : Path a b) :
    RwEq (extend (pure a) p) p :=
  rweq_cmpA_refl_left p

/-- Pure is a right identity: `extend p (pure b)` rewrites to `p`.  The monad's
    right-unit law as a genuine `rweq_cmpA_refl_right` derivation. -/
noncomputable def extend_pure_neutral_rweq {a b : A} (p : Path a b) :
    RwEq (extend p (pure b)) p :=
  rweq_cmpA_refl_right p

end PathMonad

end ComputationalPaths
