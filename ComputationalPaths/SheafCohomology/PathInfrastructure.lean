/-
# Presheaves, exact cohomology sequences and δ-functors

Presheaves of abelian groups on an ordered set of opens, and the sequences that cohomology
satisfies: the long exact sequence, the sequence of Mayer and Vietoris, and δ-functors in the
sense of Grothendieck. The laws are given as computational paths.

## Key Results

- `PresheafData`: restriction along inclusions; `functionPresheaf` is an example, and
  `functionPresheaf_restrict_empty` says that restriction to the empty set forgets everything
- `LESData`: a long exact sequence, with image equal to kernel at each place
- `MayerVietorisData`: the Mayer-Vietoris sequence; `circleMayerVietoris` is that of the circle
- `DerivedFunctorData`: cohomological δ-functors, with a long exact sequence for each short exact
  one (`DerivedFunctorData.les`)
- `torsionFunctor`: kernel and cokernel of the multiplication by `m` are a δ-functor; its
  connecting homomorphism is that of the snake lemma and isn't zero
  (`torsionFunctor_connecting_ne_zero`)

Sheaf cohomology itself isn't constructed here, and `CechData` is only a homomorphism with square
zero. `SheafCohomology/CechPaths.lean` is about Čech cochains.

## References

- Hartshorne, "Algebraic Geometry", Chapter III
- Grothendieck, "Sur quelques points d'algèbre homologique"
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Homological.PathInfrastructure
import Mathlib.Data.Set.Basic

set_option linter.unusedVariables false

namespace ComputationalPaths
namespace Path
namespace SheafCohomology

open Path

universe u v w

/-! ## Sheaf Cohomology Rewrite Steps -/

inductive ShStep {A : Type u} :
    {a b : A} → Path a b → Path a b → Type (u + 1) where
  | right_unit {a b : A} (p : Path a b) :
      ShStep (Path.trans p (Path.refl b)) p
  | left_unit {a b : A} (p : Path a b) :
      ShStep (Path.trans (Path.refl a) p) p
  | inverse_cancel {a b : A} (p : Path a b) :
      ShStep (Path.trans p (Path.symm p)) (Path.refl a)
  | inverse_cancel_left {a b : A} (p : Path a b) :
      ShStep (Path.trans (Path.symm p) p) (Path.refl b)
  | assoc {a b c d : A} (p : Path a b) (q : Path b c) (r : Path c d) :
      ShStep (Path.trans (Path.trans p q) r) (Path.trans p (Path.trans q r))

noncomputable def ShStep.toStep {A : Type u} {a b : A} {p q : Path a b}
    (s : ShStep p q) : Step p q :=
  match s with
  | .right_unit p => Step.trans_refl_right p
  | .left_unit p => Step.trans_refl_left p
  | .inverse_cancel p => Step.trans_symm p
  | .inverse_cancel_left p => Step.symm_trans p
  | .assoc p q r => Step.trans_assoc p q r

noncomputable def rweq_of_sh_step {A : Type u} {a b : A}
    {p q : Path a b} (s : ShStep p q) : RwEq p q :=
  rweq_of_step (ShStep.toStep s)

/-! ## Presheaf Structure -/

/-- A presheaf of abelian groups on an ordered set of opens: a group of sections for each open, and
a restriction homomorphism for each inclusion, compatible with composition. -/
structure PresheafData (O : Type u) [Preorder O] where
  /-- The sections over an open. -/
  sections : O → Type v
  [group : ∀ x, AddCommGroup (sections x)]
  /-- Restriction along an inclusion. -/
  restrict : ∀ {x y : O}, y ≤ x → sections x →+ sections y
  restrictId : ∀ (x : O) (s : sections x), Path (restrict (le_refl x) s) s
  restrictComp : ∀ {x y z : O} (h : y ≤ x) (k : z ≤ y) (s : sections x),
    Path (restrict (le_trans k h) s) (restrict k (restrict h s))

namespace PresheafData

attribute [instance] PresheafData.group

variable {O : Type u} [Preorder O] (F : PresheafData.{u, v} O)

/-! ### Restriction and section paths (theorems 1-12) -/

/-- Theorem 1: restriction identity. -/
noncomputable def restrict_id (x : O) (s : F.sections x) :
    Path (F.restrict (le_refl x) s) s :=
  F.restrictId x s

/-- Theorem 2: restriction composition. -/
noncomputable def restrict_comp {x y z : O} (h : y ≤ x) (k : z ≤ y) (s : F.sections x) :
    Path (F.restrict (le_trans k h) s) (F.restrict k (F.restrict h s)) :=
  F.restrictComp h k s

/-- Theorem 3: restriction of zero. -/
noncomputable def restrict_zero {x y : O} (h : y ≤ x) : Path (F.restrict h 0) 0 :=
  Path.stepChain (map_zero (F.restrict h))

/-- Theorem 4: restrict id right unit. -/
noncomputable def restrict_id_right_unit (x : O) (s : F.sections x) :
    RwEq (Path.trans (F.restrictId x s) (Path.refl _))
         (F.restrictId x s) :=
  rweq_of_sh_step (ShStep.right_unit _)

/-- Theorem 5: restrict id left unit. -/
noncomputable def restrict_id_left_unit (x : O) (s : F.sections x) :
    RwEq (Path.trans (Path.refl _) (F.restrictId x s))
         (F.restrictId x s) :=
  rweq_of_sh_step (ShStep.left_unit _)

/-- Theorem 6: restrict id inverse cancel. -/
noncomputable def restrict_id_inverse_cancel (x : O) (s : F.sections x) :
    RwEq (Path.trans (F.restrictId x s) (Path.symm (F.restrictId x s)))
         (Path.refl _) :=
  rweq_of_sh_step (ShStep.inverse_cancel _)

/-- Theorem 7: restriction of equal sections. -/
noncomputable def restrict_congr_left {x y : O} (h : y ≤ x) {s₁ s₂ : F.sections x}
    (p : Path s₁ s₂) : Path (F.restrict h s₁) (F.restrict h s₂) :=
  Path.congrArg (F.restrict h) p

/-- Theorem 8: restriction to equal opens. -/
noncomputable def restrict_congr_right {x y₁ y₂ : O} (h₁ : y₁ ≤ x) (h₂ : y₂ ≤ x)
    (q : Path y₁ y₂) (s : F.sections x) :
    Path (_root_.cast (_root_.congrArg F.sections q.toEq) (F.restrict h₁ s)) (F.restrict h₂ s) :=
  Path.stepChain (by
    obtain rfl := q.toEq
    rfl)

/-- Theorem 9: restrict congruence both. -/
noncomputable def restrict_congr {x y₁ y₂ : O} (h₁ : y₁ ≤ x) (h₂ : y₂ ≤ x)
    {s₁ s₂ : F.sections x} (p : Path s₁ s₂) (q : Path y₁ y₂) :
    Path (_root_.cast (_root_.congrArg F.sections q.toEq) (F.restrict h₁ s₁)) (F.restrict h₂ s₂) :=
  Path.trans (F.restrict_congr_right h₁ h₂ q s₁) (F.restrict_congr_left h₂ p)

/-- Theorem 10: sections congruence. -/
noncomputable def sections_congr {x₁ x₂ : O} (p : Path x₁ x₂) :
    Path (F.sections x₁) (F.sections x₂) :=
  Path.congrArg F.sections p

/-- Theorem 11: restrict comp right unit. -/
noncomputable def restrict_comp_right_unit {x y z : O} (h : y ≤ x) (k : z ≤ y)
    (s : F.sections x) :
    RwEq (Path.trans (F.restrictComp h k s) (Path.refl _))
         (F.restrictComp h k s) :=
  rweq_of_sh_step (ShStep.right_unit _)

/-- Theorem 12: restrict comp inverse cancel. -/
noncomputable def restrict_comp_inverse_cancel {x y z : O} (h : y ≤ x) (k : z ≤ y)
    (s : F.sections x) :
    RwEq (Path.trans (F.restrictComp h k s) (Path.symm (F.restrictComp h k s)))
         (Path.refl _) :=
  rweq_of_sh_step (ShStep.inverse_cancel _)

end PresheafData

/-- The presheaf of integer functions on the subsets of `X`. -/
noncomputable def functionPresheaf (X : Type u) : PresheafData.{u, u} (Set X) where
  sections := fun U => U → Int
  restrict := fun {_ _} h =>
    { toFun := fun s x => s ⟨x.1, h x.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  restrictId := fun _ _ => Path.refl _
  restrictComp := fun _ _ _ => Path.refl _

/-- On the empty set all functions agree, so a function on `X` isn't determined by its restriction
there. The law `x|z = (x|y)|z` for every `y` would make it so. -/
theorem functionPresheaf_restrict_empty {X : Type u} (x : X) :
    ∃ s t : (functionPresheaf X).sections Set.univ, s ≠ t ∧
      (functionPresheaf X).restrict (Set.empty_subset Set.univ) s =
        (functionPresheaf X).restrict (Set.empty_subset Set.univ) t :=
  ⟨fun _ => 0, fun _ => 1, fun h => absurd (congrFun h ⟨x, trivial⟩) (by decide),
    funext fun y => y.2.elim⟩

/-! ## Čech Complex Paths -/

/-- A homomorphism with square zero on one group, as the coboundary of Čech cochains of all
degrees together. The field `cochain` is a sequence of elements without a condition; no cover and
no presheaf is involved. -/
structure CechData (A : Type u) where
  cochain : Nat → A
  coboundary : A → A
  zero : A
  add : A → A → A
  neg : A → A
  coboundarySquare : ∀ x : A, Path (coboundary (coboundary x)) zero
  coboundaryZero : Path (coboundary zero) zero
  coboundaryAdd : ∀ x y : A,
    Path (coboundary (add x y)) (add (coboundary x) (coboundary y))
  coboundaryNeg : ∀ x : A,
    Path (coboundary (neg x)) (neg (coboundary x))
  addZeroLeft : ∀ x : A, Path (add zero x) x
  addZeroRight : ∀ x : A, Path (add x zero) x
  addAssoc : ∀ x y z : A, Path (add (add x y) z) (add x (add y z))
  negInv : ∀ x : A, Path (add x (neg x)) zero

namespace CechData

variable {A : Type u} (C : CechData A)

/-! ### Coboundary paths (theorems 13-25) -/

/-- Theorem 13: coboundary squared is zero. -/
noncomputable def coboundary_sq (x : A) : Path (C.coboundary (C.coboundary x)) C.zero :=
  C.coboundarySquare x

/-- Theorem 14: coboundary of zero is zero. -/
noncomputable def coboundary_zero : Path (C.coboundary C.zero) C.zero :=
  C.coboundaryZero

/-- Theorem 15: coboundary distributes over addition. -/
noncomputable def coboundary_add (x y : A) :
    Path (C.coboundary (C.add x y)) (C.add (C.coboundary x) (C.coboundary y)) :=
  C.coboundaryAdd x y

/-- Theorem 16: coboundary commutes with negation. -/
noncomputable def coboundary_neg (x : A) :
    Path (C.coboundary (C.neg x)) (C.neg (C.coboundary x)) :=
  C.coboundaryNeg x

/-- Theorem 17: coboundary square right unit. -/
noncomputable def coboundary_sq_right_unit (x : A) :
    RwEq (Path.trans (C.coboundarySquare x) (Path.refl _))
         (C.coboundarySquare x) :=
  rweq_of_sh_step (ShStep.right_unit _)

/-- Theorem 18: coboundary square left unit. -/
noncomputable def coboundary_sq_left_unit (x : A) :
    RwEq (Path.trans (Path.refl _) (C.coboundarySquare x))
         (C.coboundarySquare x) :=
  rweq_of_sh_step (ShStep.left_unit _)

/-- Theorem 19: coboundary square inverse cancel. -/
noncomputable def coboundary_sq_inverse_cancel (x : A) :
    RwEq (Path.trans (C.coboundarySquare x) (Path.symm (C.coboundarySquare x)))
         (Path.refl _) :=
  rweq_of_sh_step (ShStep.inverse_cancel _)

/-- Theorem 20: coboundary congruence. -/
noncomputable def coboundary_congr {x₁ x₂ : A} (p : Path x₁ x₂) :
    Path (C.coboundary x₁) (C.coboundary x₂) :=
  Path.congrArg C.coboundary p

/-- Theorem 21: coboundary double congruence. -/
noncomputable def coboundary_double_congr {x₁ x₂ : A} (p : Path x₁ x₂) :
    Path (C.coboundary (C.coboundary x₁)) (C.coboundary (C.coboundary x₂)) :=
  Path.congrArg (fun t => C.coboundary (C.coboundary t)) p

/-- Theorem 22: coboundary zero right unit. -/
noncomputable def coboundary_zero_right_unit :
    RwEq (Path.trans C.coboundaryZero (Path.refl _))
         C.coboundaryZero :=
  rweq_of_sh_step (ShStep.right_unit _)

/-- Theorem 23: triple coboundary is zero via square. -/
noncomputable def coboundary_triple_zero (x : A) :
    Path (C.coboundary (C.coboundary (C.coboundary x))) C.zero :=
  Path.trans
    (Path.congrArg C.coboundary (C.coboundarySquare x))
    C.coboundaryZero

/-- Theorem 24: coboundary add right unit. -/
noncomputable def coboundary_add_right_unit (x y : A) :
    RwEq (Path.trans (C.coboundaryAdd x y) (Path.refl _))
         (C.coboundaryAdd x y) :=
  rweq_of_sh_step (ShStep.right_unit _)

/-- Theorem 25: neg congruence. -/
noncomputable def neg_congr {x₁ x₂ : A} (p : Path x₁ x₂) :
    Path (C.neg x₁) (C.neg x₂) :=
  Path.congrArg C.neg p

end CechData

/-! ## Long Exact Sequence Paths -/

/-- A long exact cohomology sequence
`0 → A 0 → B 0 → C 0 → A 1 → B 1 → C 1 → A 2 → …` of abelian groups. -/
structure LESData (A B C : Nat → Type u) [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
    [∀ n, AddCommGroup (C n)] where
  f : ∀ n, A n →+ B n
  g : ∀ n, B n →+ C n
  /-- The connecting homomorphism. -/
  delta : ∀ n, C n →+ A (n + 1)
  fgExact : ∀ n x, Path (g n (f n x)) 0
  gdExact : ∀ n x, Path (delta n (g n x)) 0
  dfExact : ∀ n x, Path (f (n + 1) (delta n x)) 0
  /-- The first map is injective. -/
  fInjective : Function.Injective (f 0)
  /-- The kernel of `g` lies in the image of `f`. -/
  exactB : ∀ n y, g n y = 0 → ∃ x, f n x = y
  /-- The kernel of `delta` lies in the image of `g`. -/
  exactC : ∀ n y, delta n y = 0 → ∃ x, g n x = y
  /-- The kernel of `f` lies in the image of `delta`. -/
  exactA : ∀ n y, f (n + 1) y = 0 → ∃ x, delta n x = y

namespace LESData

variable {A B C : Nat → Type u} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
    [∀ n, AddCommGroup (C n)] (E : LESData A B C)

/-! ### Exactness paths (theorems 26-40) -/

/-- Theorem 26: g ∘ f = 0 exactness. -/
noncomputable def gf_exact (n : Nat) (x : A n) : Path (E.g n (E.f n x)) 0 :=
  E.fgExact n x

/-- Theorem 27: δ ∘ g = 0 exactness. -/
noncomputable def dg_exact (n : Nat) (x : B n) : Path (E.delta n (E.g n x)) 0 :=
  E.gdExact n x

/-- Theorem 28: f ∘ δ = 0 exactness. -/
noncomputable def fd_exact (n : Nat) (x : C n) : Path (E.f (n + 1) (E.delta n x)) 0 :=
  E.dfExact n x

/-- If the cohomology of `B` is zero in the degrees `n` and `n + 1`, the connecting homomorphism
of degree `n` is bijective. -/
theorem delta_bijective (n : Nat) (h : ∀ x : B n, x = 0) (h' : ∀ x : B (n + 1), x = 0) :
    Function.Bijective (E.delta n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => E.exactA n x (h' _)⟩
  obtain ⟨y, rfl⟩ := E.exactC n x hx
  rw [h y, map_zero]

/-- Theorem 29: f preserves zero. -/
noncomputable def f_zero (n : Nat) : Path (E.f n 0) 0 :=
  Path.stepChain (map_zero _)

/-- Theorem 30: g preserves zero. -/
noncomputable def g_zero (n : Nat) : Path (E.g n 0) 0 :=
  Path.stepChain (map_zero _)

/-- Theorem 31: delta preserves zero. -/
noncomputable def delta_zero (n : Nat) : Path (E.delta n 0) 0 :=
  Path.stepChain (map_zero _)

/-- Theorem 32: gf exact right unit. -/
noncomputable def gf_exact_right_unit (n : Nat) (x : A n) :
    RwEq (Path.trans (E.fgExact n x) (Path.refl _))
         (E.fgExact n x) :=
  rweq_of_sh_step (ShStep.right_unit _)

/-- Theorem 33: gf exact left unit. -/
noncomputable def gf_exact_left_unit (n : Nat) (x : A n) :
    RwEq (Path.trans (Path.refl _) (E.fgExact n x))
         (E.fgExact n x) :=
  rweq_of_sh_step (ShStep.left_unit _)

/-- Theorem 34: gf exact inverse cancel. -/
noncomputable def gf_exact_inverse_cancel (n : Nat) (x : A n) :
    RwEq (Path.trans (E.fgExact n x) (Path.symm (E.fgExact n x)))
         (Path.refl _) :=
  rweq_of_sh_step (ShStep.inverse_cancel _)

/-- Theorem 35: f congruence. -/
noncomputable def f_congr (n : Nat) {x₁ x₂ : A n} (p : Path x₁ x₂) :
    Path (E.f n x₁) (E.f n x₂) :=
  Path.congrArg (E.f n) p

/-- Theorem 36: g congruence. -/
noncomputable def g_congr (n : Nat) {x₁ x₂ : B n} (p : Path x₁ x₂) :
    Path (E.g n x₁) (E.g n x₂) :=
  Path.congrArg (E.g n) p

/-- Theorem 37: delta congruence. -/
noncomputable def delta_congr (n : Nat) {x₁ x₂ : C n} (p : Path x₁ x₂) :
    Path (E.delta n x₁) (E.delta n x₂) :=
  Path.congrArg (E.delta n) p

/-- Theorem 38: g(f(0)) = 0 composite path. -/
noncomputable def gf_zero_path (n : Nat) : Path (E.g n (E.f n 0)) 0 :=
  E.fgExact n 0

/-- Theorem 39: δ(g(0)) = 0 composite path. -/
noncomputable def dg_zero_path (n : Nat) : Path (E.delta n (E.g n 0)) 0 :=
  E.gdExact n 0

/-- Theorem 40: f(δ(0)) = 0 composite path. -/
noncomputable def fd_zero_path (n : Nat) : Path (E.f (n + 1) (E.delta n 0)) 0 :=
  E.dfExact n 0

end LESData

/-! ## Connecting Homomorphism Paths -/

/-- A connecting homomorphism `B → C → A' → B'` between two maps, exact at `C` and `A'`, as in
the snake lemma. -/
structure ConnectingData (B C A' B' : Type u) [AddCommGroup B] [AddCommGroup C] [AddCommGroup A']
    [AddCommGroup B'] where
  g : B →+ C
  /-- The connecting homomorphism. -/
  connect : C →+ A'
  f : A' →+ B'
  fConnectExact : ∀ x : C, Path (f (connect x)) 0
  connectGExact : ∀ x : B, Path (connect (g x)) 0
  /-- The kernel of the connecting homomorphism lies in the image of `g`. -/
  exactC : ∀ y, connect y = 0 → ∃ x, g x = y
  /-- The kernel of `f` lies in the image of the connecting homomorphism. -/
  exactA : ∀ y, f y = 0 → ∃ x, connect x = y

namespace ConnectingData

variable {B C A' B' : Type u} [AddCommGroup B] [AddCommGroup C] [AddCommGroup A']
    [AddCommGroup B'] (D : ConnectingData B C A' B')

/-! ### Snake and connecting paths (theorems 41-55) -/

/-- Theorem 41: connecting homomorphism preserves zero. -/
noncomputable def connect_zero : Path (D.connect 0) 0 :=
  Path.stepChain (map_zero _)

/-- Theorem 42: connecting distributes over addition. -/
noncomputable def connect_add (x y : C) :
    Path (D.connect (x + y)) (D.connect x + D.connect y) :=
  Path.stepChain (map_add _ x y)

/-- Theorem 43: connecting commutes with negation. -/
noncomputable def connect_neg (x : C) :
    Path (D.connect (-x)) (-D.connect x) :=
  Path.stepChain (map_neg _ x)

/-- Theorem 44: f ∘ connect = 0. -/
noncomputable def f_connect_exact (x : C) : Path (D.f (D.connect x)) 0 :=
  D.fConnectExact x

/-- Theorem 45: connect ∘ g = 0. -/
noncomputable def connect_g_exact (x : B) : Path (D.connect (D.g x)) 0 :=
  D.connectGExact x

/-- The connecting homomorphism is zero exactly when `g` is surjective. -/
theorem connect_eq_zero_iff : (∀ x, D.connect x = 0) ↔ Function.Surjective D.g :=
  ⟨fun h y => D.exactC y (h y), fun h x => by
    obtain ⟨y, rfl⟩ := h x
    exact (D.connectGExact y).toEq⟩

/-- Theorem 46: connect zero right unit. -/
noncomputable def connect_zero_right_unit :
    RwEq (Path.trans D.connect_zero (Path.refl _))
         D.connect_zero :=
  rweq_of_sh_step (ShStep.right_unit _)

/-- Theorem 47: connect zero left unit. -/
noncomputable def connect_zero_left_unit :
    RwEq (Path.trans (Path.refl _) D.connect_zero)
         D.connect_zero :=
  rweq_of_sh_step (ShStep.left_unit _)

/-- Theorem 48: connect zero inverse cancel. -/
noncomputable def connect_zero_inverse_cancel :
    RwEq (Path.trans D.connect_zero (Path.symm D.connect_zero))
         (Path.refl _) :=
  rweq_of_sh_step (ShStep.inverse_cancel _)

/-- Theorem 49: connect congruence. -/
noncomputable def connect_congr {x₁ x₂ : C} (p : Path x₁ x₂) :
    Path (D.connect x₁) (D.connect x₂) :=
  Path.congrArg D.connect p

/-- Theorem 50: f congruence. -/
noncomputable def f_congr {x₁ x₂ : A'} (p : Path x₁ x₂) :
    Path (D.f x₁) (D.f x₂) :=
  Path.congrArg D.f p

/-- Theorem 51: g congruence. -/
noncomputable def g_congr {x₁ x₂ : B} (p : Path x₁ x₂) :
    Path (D.g x₁) (D.g x₂) :=
  Path.congrArg D.g p

/-- Theorem 52: f(connect(0)) = 0 composite. -/
noncomputable def f_connect_zero_path : Path (D.f (D.connect 0)) 0 :=
  D.fConnectExact 0

/-- Theorem 53: connect(g(0)) = 0 composite alternative. -/
noncomputable def connect_g_zero_path : Path (D.connect (D.g 0)) 0 :=
  D.connectGExact 0

/-- Theorem 54: f connect exact assoc with three paths. -/
noncomputable def f_connect_assoc (x : C) (p : Path (0 : B') 0) :
    RwEq (Path.trans (Path.trans (D.fConnectExact x) p) (Path.refl _))
         (Path.trans (D.fConnectExact x) p) :=
  rweq_of_sh_step (ShStep.right_unit _)

/-- Theorem 55: connect neg right unit. -/
noncomputable def connect_neg_right_unit (x : C) :
    RwEq (Path.trans (D.connect_neg x) (Path.refl _))
         (D.connect_neg x) :=
  rweq_of_sh_step (ShStep.right_unit _)

end ConnectingData

/-! ## Mayer–Vietoris Paths -/

/-- The Mayer-Vietoris sequence of a space `X` covered by `U` and `V`, with `W = U ∩ V`:
`0 → X 0 → U 0 × V 0 → W 0 → X 1 → U 1 × V 1 → W 1 → …`. The first map restricts to `U` and to
`V`, the second is the difference of the restrictions to `W`. -/
structure MayerVietorisData (X U V W : Nat → Type u) [∀ n, AddCommGroup (X n)]
    [∀ n, AddCommGroup (U n)] [∀ n, AddCommGroup (V n)] [∀ n, AddCommGroup (W n)] where
  /-- Restriction from `X` to `U`. -/
  iU : ∀ n, X n →+ U n
  /-- Restriction from `X` to `V`. -/
  iV : ∀ n, X n →+ V n
  /-- Restriction from `U` to `W`. -/
  rU : ∀ n, U n →+ W n
  /-- Restriction from `V` to `W`. -/
  rV : ∀ n, V n →+ W n
  /-- The connecting homomorphism. -/
  mv_delta : ∀ n, W n →+ X (n + 1)
  /-- Both ways to restrict from `X` to `W` agree. -/
  mvExact1 : ∀ n x, Path (rU n (iU n x)) (rV n (iV n x))
  /-- Classes that agree on `W` come from `X`. -/
  mvExact2 : ∀ n u v, rU n u = rV n v → ∃ x, iU n x = u ∧ iV n x = v
  /-- The connecting homomorphism is zero on restrictions. -/
  mvDeltaZero : ∀ n u v, mv_delta n (rU n u - rV n v) = 0
  mvDeltaConv : ∀ n w, mv_delta n w = 0 → ∃ u v, rU n u - rV n v = w
  /-- Values of the connecting homomorphism restrict to zero on `U` and on `V`. -/
  mvDeltaExact : ∀ n w, Path ((iU (n + 1) (mv_delta n w), iV (n + 1) (mv_delta n w)) :
    U (n + 1) × V (n + 1)) 0
  mvXConv : ∀ n x, iU (n + 1) x = 0 → iV (n + 1) x = 0 → ∃ w, mv_delta n w = x
  /-- In degree 0 a class that is zero on `U` and `V` is zero. -/
  mvInjective : ∀ x, iU 0 x = 0 → iV 0 x = 0 → x = 0

namespace MayerVietorisData

variable {X U V W : Nat → Type u} [∀ n, AddCommGroup (X n)]
    [∀ n, AddCommGroup (U n)] [∀ n, AddCommGroup (V n)] [∀ n, AddCommGroup (W n)]
    (M : MayerVietorisData X U V W)

/-- The difference of the restrictions to `W`. -/
def rUV (n : Nat) : U n × V n →+ W n := (M.rU n).coprod (-(M.rV n))

theorem rUV_apply (n : Nat) (p : U n × V n) : M.rUV n p = M.rU n p.1 - M.rV n p.2 :=
  (sub_eq_add_neg _ _).symm

/-! ### Mayer–Vietoris paths (theorems 56-68) -/

/-- Theorem 56: restriction to `U` and then to `W` is restriction through `V`. -/
noncomputable def ruv_iu (n : Nat) (x : X n) :
    Path (M.rUV n (M.iU n x, 0)) (M.rV n (M.iV n x)) :=
  Path.trans (Path.stepChain (by rw [rUV_apply, map_zero, sub_zero])) (M.mvExact1 n x)

/-- Theorem 57: the same through `V`, with the sign of the difference. -/
noncomputable def ruv_iv (n : Nat) (x : X n) :
    Path (M.rUV n (0, M.iV n x)) (-M.rU n (M.iU n x)) :=
  Path.stepChain (by rw [rUV_apply, map_zero, zero_sub, (M.mvExact1 n x).toEq])

/-- The composite of the two maps is zero. -/
noncomputable def ruv_restrict (n : Nat) (x : X n) :
    Path (M.rUV n (M.iU n x, M.iV n x)) 0 :=
  Path.stepChain (by rw [rUV_apply, (M.mvExact1 n x).toEq, sub_self])

/-- Theorem 58: MV delta exactness. -/
noncomputable def mv_delta_exact (n : Nat) (w : W n) :
    Path ((M.iU (n + 1) (M.mv_delta n w), M.iV (n + 1) (M.mv_delta n w)) :
      U (n + 1) × V (n + 1)) 0 :=
  M.mvDeltaExact n w

/-- Theorem 59: iU preserves zero. -/
noncomputable def iu_zero (n : Nat) : Path (M.iU n 0) 0 :=
  Path.stepChain (map_zero _)

/-- Theorem 60: iV preserves zero. -/
noncomputable def iv_zero (n : Nat) : Path (M.iV n 0) 0 :=
  Path.stepChain (map_zero _)

/-- Theorem 61: rUV preserves zero. -/
noncomputable def ruv_zero (n : Nat) : Path (M.rUV n 0) 0 :=
  Path.stepChain (map_zero _)

/-- Theorem 62: iU congruence. -/
noncomputable def iu_congr (n : Nat) {x₁ x₂ : X n} (p : Path x₁ x₂) :
    Path (M.iU n x₁) (M.iU n x₂) :=
  Path.congrArg (M.iU n) p

/-- Theorem 63: iV congruence. -/
noncomputable def iv_congr (n : Nat) {x₁ x₂ : X n} (p : Path x₁ x₂) :
    Path (M.iV n x₁) (M.iV n x₂) :=
  Path.congrArg (M.iV n) p

/-- Theorem 64: rUV congruence. -/
noncomputable def ruv_congr (n : Nat) {x₁ x₂ : U n × V n} (p : Path x₁ x₂) :
    Path (M.rUV n x₁) (M.rUV n x₂) :=
  Path.congrArg (M.rUV n) p

/-- Theorem 65: mv_delta congruence. -/
noncomputable def mv_delta_congr (n : Nat) {x₁ x₂ : W n} (p : Path x₁ x₂) :
    Path (M.mv_delta n x₁) (M.mv_delta n x₂) :=
  Path.congrArg (M.mv_delta n) p

/-- Theorem 66: rUV(iU(0), 0) = 0 composite. -/
noncomputable def ruv_iu_zero (n : Nat) : Path (M.rUV n (M.iU n 0, 0)) 0 :=
  Path.trans (M.ruv_iu n 0)
    (Path.trans (Path.congrArg (M.rV n) (M.iv_zero n)) (Path.stepChain (map_zero _)))

/-- Theorem 67: rUV(0, iV(0)) = 0 composite. -/
noncomputable def ruv_iv_zero (n : Nat) : Path (M.rUV n (0, M.iV n 0)) 0 :=
  Path.trans (Path.congrArg (fun v => M.rUV n (0, v)) (M.iv_zero n)) (M.ruv_zero n)

/-- Theorem 68: mv exact right unit. -/
noncomputable def mv_exact1_right_unit (n : Nat) (x : X n) :
    RwEq (Path.trans (M.mvExact1 n x) (Path.refl _))
         (M.mvExact1 n x) :=
  rweq_of_sh_step (ShStep.right_unit _)

end MayerVietorisData

/-! ### The circle -/

/-- The cohomology of the circle: `ℤ` in the degrees 0 and 1. -/
def CircleTerm : Nat → Type
  | 0 => Int
  | 1 => Int
  | _ + 2 => PUnit

/-- The cohomology of an arc: `ℤ` in degree 0. -/
def ArcTerm : Nat → Type
  | 0 => Int
  | _ + 1 => PUnit

/-- The cohomology of two disjoint arcs: `ℤ × ℤ` in degree 0. -/
def TwoArcTerm : Nat → Type
  | 0 => Int × Int
  | _ + 1 => PUnit

noncomputable instance : ∀ n, AddCommGroup (CircleTerm n)
  | 0 => inferInstanceAs (AddCommGroup Int)
  | 1 => inferInstanceAs (AddCommGroup Int)
  | _ + 2 => inferInstanceAs (AddCommGroup PUnit)

noncomputable instance : ∀ n, AddCommGroup (ArcTerm n)
  | 0 => inferInstanceAs (AddCommGroup Int)
  | _ + 1 => inferInstanceAs (AddCommGroup PUnit)

noncomputable instance : ∀ n, AddCommGroup (TwoArcTerm n)
  | 0 => inferInstanceAs (AddCommGroup (Int × Int))
  | _ + 1 => inferInstanceAs (AddCommGroup PUnit)

/-- The Mayer-Vietoris sequence of the circle, covered by two arcs that meet in two arcs:
`0 → ℤ → ℤ × ℤ → ℤ × ℤ → ℤ → 0`. The connecting homomorphism is `(c, d) ↦ c - d`. The groups are
written down here; that they are the cohomology of these spaces isn't proved. -/
noncomputable def circleMayerVietoris :
    MayerVietorisData CircleTerm ArcTerm ArcTerm TwoArcTerm where
  iU := fun n => match n with
    | 0 => AddMonoidHom.id Int
    | _ + 1 => 0
  iV := fun n => match n with
    | 0 => AddMonoidHom.id Int
    | _ + 1 => 0
  rU := fun n => match n with
    | 0 => (AddMonoidHom.id Int).prod (AddMonoidHom.id Int)
    | _ + 1 => 0
  rV := fun n => match n with
    | 0 => (AddMonoidHom.id Int).prod (AddMonoidHom.id Int)
    | _ + 1 => 0
  mv_delta := fun n => match n with
    | 0 => (AddMonoidHom.id Int).coprod (-AddMonoidHom.id Int)
    | _ + 1 => 0
  mvExact1 := fun n x => match n with
    | 0 => Path.refl _
    | _ + 1 => Path.refl _
  mvExact2 := fun n u v h => match n, u, v, h with
    | 0, u, v, h => ⟨u, rfl, _root_.congrArg Prod.fst h⟩
    | 1, _, _, _ => ⟨(0 : Int), rfl, rfl⟩
    | _ + 2, _, _, _ => ⟨PUnit.unit, rfl, rfl⟩
  mvDeltaZero := fun n u v => match n, u, v with
    | 0, (u : Int), (v : Int) => by
      show (u - v) + -(u - v) = 0
      omega
    | _ + 1, _, _ => rfl
  mvDeltaConv := fun n w h => match n, w, h with
    | 0, ((c, d) : Int × Int), h => ⟨c, (0 : Int), by
      have h' : c + -d = 0 := h
      refine Prod.ext ?_ ?_
      · show c - 0 = c
        omega
      · show c - 0 = d
        omega⟩
    | _ + 1, _, _ => ⟨PUnit.unit, PUnit.unit, rfl⟩
  mvDeltaExact := fun _ _ => Path.refl _
  mvXConv := fun n x h h' => match n, x, h, h' with
    | 0, (x : Int), _, _ => ⟨((x, 0) : Int × Int), by
      show x + -0 = x
      omega⟩
    | _ + 1, _, _, _ => ⟨PUnit.unit, rfl⟩
  mvInjective := fun _ h _ => h

/-- The class 1 of degree 1 of the circle is zero on both arcs, and it isn't zero. -/
theorem circle_class : circleMayerVietoris.iU 1 (1 : Int) = 0 ∧
    circleMayerVietoris.iV 1 (1 : Int) = 0 ∧ (1 : Int) ≠ 0 := ⟨rfl, rfl, by decide⟩

/-! ## Derived Functor Paths -/

open ComputationalPaths.Path.Homological (SESData SnakeData)

/-- A cohomological δ-functor on abelian groups in the sense of Grothendieck: additive functors
`obj 0, obj 1, …` and, for each short exact sequence, connecting homomorphisms that make a long exact
sequence and are natural. The right derived functors of a left exact functor are of this kind; that
they are universal isn't required here. -/
structure DerivedFunctorData where
  /-- The value of the functor of degree `n` on a group. -/
  obj : Nat → ∀ (A : Type u) [AddCommGroup A], Type u
  [grp : ∀ n (A : Type u) [AddCommGroup A], AddCommGroup (obj n A)]
  /-- The value on a homomorphism. -/
  derF : ∀ n {A B : Type u} [AddCommGroup A] [AddCommGroup B], (A →+ B) → (obj n A →+ obj n B)
  derFId : ∀ n {A : Type u} [AddCommGroup A] (x : obj n A), derF n (AddMonoidHom.id A) x = x
  derFComp : ∀ n {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) (x : obj n A), derF n (g.comp f) x = derF n g (derF n f x)
  derFAddHom : ∀ n {A B : Type u} [AddCommGroup A] [AddCommGroup B] (f g : A →+ B)
    (x : obj n A), derF n (f + g) x = derF n f x + derF n g x
  /-- The connecting homomorphism of a short exact sequence. -/
  connecting : ∀ n {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C],
    SESData A B C → (obj n C →+ obj (n + 1) A)
  /-- The functor of degree 0 keeps injections of short exact sequences. -/
  derFInjective : ∀ {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (S : SESData A B C), Function.Injective (derF 0 S.f)
  exactB : ∀ n {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (S : SESData A B C) y, derF n S.g y = 0 → ∃ x, derF n S.f x = y
  connectG : ∀ n {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (S : SESData A B C) x, Path (connecting n S (derF n S.g x)) 0
  exactC : ∀ n {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (S : SESData A B C) y, connecting n S y = 0 → ∃ x, derF n S.g x = y
  connectExact : ∀ n {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (S : SESData A B C) x, Path (derF (n + 1) S.f (connecting n S x)) 0
  exactA : ∀ n {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (S : SESData A B C) y, derF (n + 1) S.f y = 0 → ∃ x, connecting n S x = y
  /-- The connecting homomorphisms are natural in the short exact sequence. -/
  connectNatural : ∀ n {A B C A' B' C' : Type u} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
    (T : SnakeData A B C A' B' C') x,
    connecting n T.botSES (derF n T.γ x) = derF (n + 1) T.α (connecting n T.topSES x)

namespace DerivedFunctorData

attribute [instance] DerivedFunctorData.grp

variable (R : DerivedFunctorData.{u}) {A B C : Type u} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C]

/-! ### Derived functor paths (theorems 69-80) -/

/-- Theorem 69: derived functor at zero. -/
noncomputable def derF_zero (n : Nat) (f : A →+ B) : Path (R.derF n f 0) 0 :=
  Path.stepChain (map_zero _)

/-- Theorem 70: derived functor distributes over addition. -/
noncomputable def derF_add (n : Nat) (f : A →+ B) (x y : R.obj n A) :
    Path (R.derF n f (x + y)) (R.derF n f x + R.derF n f y) :=
  Path.stepChain (map_add _ x y)

/-- Theorem 71: derived functor commutes with negation. -/
noncomputable def derF_neg (n : Nat) (f : A →+ B) (x : R.obj n A) :
    Path (R.derF n f (-x)) (-R.derF n f x) :=
  Path.stepChain (map_neg _ x)

/-- The zero homomorphism induces zero. -/
theorem derF_zeroHom (n : Nat) (x : R.obj n A) : R.derF n (0 : A →+ B) x = 0 := by
  have h := R.derFAddHom n (0 : A →+ B) 0 x
  rw [add_zero] at h
  exact left_eq_add.1 h

/-- Theorem 72: connecting morphism exactness. -/
noncomputable def connect_exact (n : Nat) (S : SESData A B C) (x : R.obj n C) :
    Path (R.derF (n + 1) S.f (R.connecting n S x)) 0 :=
  R.connectExact n S x

/-- The long exact sequence of a short exact sequence. -/
noncomputable def les (S : SESData A B C) :
    LESData (fun n => R.obj n A) (fun n => R.obj n B) (fun n => R.obj n C) where
  f := fun n => R.derF n S.f
  g := fun n => R.derF n S.g
  delta := fun n => R.connecting n S
  fgExact := fun n x => Path.stepChain (by
    rw [← R.derFComp, show S.g.comp S.f = 0 from AddMonoidHom.ext fun x => (S.exact x).toEq,
      R.derF_zeroHom])
  gdExact := fun n x => R.connectG n S x
  dfExact := fun n x => R.connectExact n S x
  fInjective := R.derFInjective S
  exactB := fun n => R.exactB n S
  exactC := fun n => R.exactC n S
  exactA := fun n => R.exactA n S

/-- Theorem 73: derived functor congruence. -/
noncomputable def derF_congr (n : Nat) (f : A →+ B) {x₁ x₂ : R.obj n A} (p : Path x₁ x₂) :
    Path (R.derF n f x₁) (R.derF n f x₂) :=
  Path.congrArg (R.derF n f) p

/-- Theorem 74: connecting congruence. -/
noncomputable def connect_congr (n : Nat) (S : SESData A B C) {x₁ x₂ : R.obj n C}
    (p : Path x₁ x₂) : Path (R.connecting n S x₁) (R.connecting n S x₂) :=
  Path.congrArg (R.connecting n S) p

/-- Theorem 75: derF zero right unit. -/
noncomputable def derF_zero_right_unit (n : Nat) (f : A →+ B) :
    RwEq (Path.trans (R.derF_zero n f) (Path.refl _))
         (R.derF_zero n f) :=
  rweq_of_sh_step (ShStep.right_unit _)

/-- Theorem 76: derF zero left unit. -/
noncomputable def derF_zero_left_unit (n : Nat) (f : A →+ B) :
    RwEq (Path.trans (Path.refl _) (R.derF_zero n f))
         (R.derF_zero n f) :=
  rweq_of_sh_step (ShStep.left_unit _)

/-- Theorem 77: derF zero inverse cancel. -/
noncomputable def derF_zero_inverse_cancel (n : Nat) (f : A →+ B) :
    RwEq (Path.trans (R.derF_zero n f) (Path.symm (R.derF_zero n f)))
         (Path.refl _) :=
  rweq_of_sh_step (ShStep.inverse_cancel _)

/-- Theorem 78: connect exact right unit. -/
noncomputable def connect_exact_right_unit (n : Nat) (S : SESData A B C) (x : R.obj n C) :
    RwEq (Path.trans (R.connectExact n S x) (Path.refl _))
         (R.connectExact n S x) :=
  rweq_of_sh_step (ShStep.right_unit _)

/-- Theorem 79: congruence for two homomorphisms in a row. -/
noncomputable def derF_double_congr (n : Nat) (f : A →+ B) (g : B →+ C) {x₁ x₂ : R.obj n A}
    (p : Path x₁ x₂) : Path (R.derF n g (R.derF n f x₁)) (R.derF n g (R.derF n f x₂)) :=
  Path.congrArg (fun t => R.derF n g (R.derF n f t)) p

/-- Theorem 80: connect exact inverse cancel. -/
noncomputable def connect_exact_inverse_cancel (n : Nat) (S : SESData A B C) (x : R.obj n C) :
    RwEq (Path.trans (R.connectExact n S x) (Path.symm (R.connectExact n S x)))
         (Path.refl _) :=
  rweq_of_sh_step (ShStep.inverse_cancel _)

end DerivedFunctorData

/-! ### Torsion and cokernel of multiplication -/

section Torsion

variable (m : Nat)

/-- Multiplication by `m`. -/
def mulBy (A : Type u) [AddCommGroup A] : A →+ A where
  toFun := fun x => m • x
  map_zero' := smul_zero m
  map_add' := smul_add m

/-- The kernel of the multiplication by `m` in degree 0, its cokernel in degree 1, and zero in
higher degrees. -/
def TorsionTerm (n : Nat) (A : Type u) [AddCommGroup A] : Type u :=
  match n with
  | 0 => (mulBy m A).ker
  | 1 => A ⧸ (mulBy m A).range
  | _ + 2 => PUnit

noncomputable instance : ∀ n (A : Type u) [AddCommGroup A], AddCommGroup (TorsionTerm m n A)
  | 0, A, _ => inferInstanceAs (AddCommGroup (mulBy m A).ker)
  | 1, A, _ => inferInstanceAs (AddCommGroup (A ⧸ (mulBy m A).range))
  | _ + 2, _, _ => inferInstanceAs (AddCommGroup PUnit)

/-- Multiplication by `m` on a short exact sequence. -/
noncomputable def mulSnake {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (S : SESData A B C) : SnakeData A B C A B C where
  topSES := S
  botSES := S
  α := mulBy m A
  β := mulBy m B
  γ := mulBy m C
  leftSq := fun x => Path.stepChain (map_nsmul S.f m x).symm
  rightSq := fun x => Path.stepChain (map_nsmul S.g m x).symm

/-- The map on kernels. -/
def kerMap {A B : Type u} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    (mulBy m A).ker →+ (mulBy m B).ker :=
  (f.comp (AddSubgroup.subtype _)).codRestrict _ fun x => by
    show m • f x.1 = 0
    rw [← map_nsmul, show m • x.1 = 0 from x.2, map_zero]

/-- The map on cokernels. -/
def cokerMap {A B : Type u} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    A ⧸ (mulBy m A).range →+ B ⧸ (mulBy m B).range :=
  QuotientAddGroup.map _ _ f (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, (map_nsmul f m x).symm⟩)

/-- Kernel and cokernel of the multiplication by `m`, as a δ-functor. Its connecting homomorphism
is the one of the snake lemma. For `m > 0` the functors are `Extⁿ(ℤ/m, -)`; this isn't proved
here. For `m = 0` they are not: the group in degree 1 is then `A / 0`, a copy of `A`, but
`Ext¹(ℤ, A)` is zero. -/
noncomputable def torsionFunctor : DerivedFunctorData.{u} where
  obj := fun n A _ => TorsionTerm m n A
  derF := fun n _ _ _ _ f => match n with
    | 0 => kerMap m f
    | 1 => cokerMap m f
    | _ + 2 => 0
  derFId := fun n _ _ x => match n, x with
    | 0, _ => rfl
    | 1, x => by
      induction x using QuotientAddGroup.induction_on with
      | H x => rfl
    | _ + 2, _ => rfl
  derFComp := fun n _ _ _ _ _ _ f g x => match n, x with
    | 0, _ => rfl
    | 1, x => by
      induction x using QuotientAddGroup.induction_on with
      | H x => rfl
    | _ + 2, _ => rfl
  derFAddHom := fun n _ _ _ _ f g x => match n, x with
    | 0, _ => rfl
    | 1, x => by
      induction x using QuotientAddGroup.induction_on with
      | H x => rfl
    | _ + 2, _ => rfl
  connecting := fun n _ _ _ _ _ _ S => match n with
    | 0 => (mulSnake m S).snakeConnect
    | _ + 1 => 0
  derFInjective := fun S x y h => Subtype.ext (S.f_injective (_root_.congrArg Subtype.val h))
  exactB := fun n _ _ _ _ _ _ S y h => match n, y, h with
    | 0, y, h => by
      obtain ⟨x, hx⟩ := (S.g_eq_zero_iff y.1).1 (_root_.congrArg Subtype.val h)
      refine ⟨⟨x, S.f_injective ?_⟩, Subtype.ext hx⟩
      show S.f (m • x) = S.f 0
      rw [map_nsmul, hx, map_zero]
      exact y.2
    | 1, y, h => by
      induction y using QuotientAddGroup.induction_on with
      | H y =>
        obtain ⟨c, hc⟩ := (QuotientAddGroup.eq_zero_iff _).1 h
        obtain ⟨b, rfl⟩ := S.g_surjective c
        obtain ⟨x, hx⟩ := (S.g_eq_zero_iff (y - m • b)).1 (by
          rw [map_sub, map_nsmul]
          exact sub_eq_zero.2 hc.symm)
        refine ⟨QuotientAddGroup.mk x, ?_⟩
        refine QuotientAddGroup.eq.2 ⟨b, ?_⟩
        show m • b = -S.f x + y
        rw [hx, neg_sub, sub_add_cancel]
    | _ + 2, _, _ => ⟨PUnit.unit, rfl⟩
  connectG := fun n _ _ _ _ _ _ S x => match n, x with
    | 0, x => Path.stepChain (((mulSnake m S).snake_exact_ker _).2 ⟨x.1, x.2, rfl⟩)
    | _ + 1, _ => Path.refl _
  exactC := fun n _ _ _ _ _ _ S y h => match n, y, h with
    | 0, y, h => by
      obtain ⟨b, hb, hy⟩ := ((mulSnake m S).snake_exact_ker y).1 h
      exact ⟨⟨b, hb⟩, Subtype.ext hy⟩
    | 1, y, _ => by
      induction y using QuotientAddGroup.induction_on with
      | H y =>
        obtain ⟨b, rfl⟩ := S.g_surjective y
        exact ⟨QuotientAddGroup.mk b, rfl⟩
    | _ + 2, _, _ => ⟨PUnit.unit, rfl⟩
  connectExact := fun n _ _ _ _ _ _ S x => match n, x with
    | 0, x => Path.stepChain (by
      obtain ⟨b, a, hb, ha⟩ := (mulSnake m S).exists_connect x.1 x.2
      have h : (mulSnake m S).snakeConnect x = QuotientAddGroup.mk a :=
        (mulSnake m S).snakeConnect_eq x hb ha
      refine (_root_.congrArg (cokerMap m S.f) h).trans ?_
      exact (QuotientAddGroup.eq_zero_iff _).2 ⟨b, ha.symm⟩)
    | _ + 1, _ => Path.refl _
  exactA := fun n _ _ _ _ _ _ S y h => match n, y, h with
    | 0, y, h => by
      induction y using QuotientAddGroup.induction_on with
      | H y => exact ((mulSnake m S).snake_exact_coker y).2 ((QuotientAddGroup.eq_zero_iff _).1 h)
    | _ + 1, _, _ => ⟨0, rfl⟩
  connectNatural := fun n _ _ _ _ _ _ _ _ _ _ _ _ T x => match n, x with
    | 0, x => by
      obtain ⟨b, a, hb, ha⟩ := (mulSnake m T.topSES).exists_connect x.1 x.2
      have h : (mulSnake m T.topSES).snakeConnect x = QuotientAddGroup.mk a :=
        (mulSnake m T.topSES).snakeConnect_eq x hb ha
      refine Eq.trans ?_ (_root_.congrArg (cokerMap m T.α) h).symm
      refine (mulSnake m T.botSES).snakeConnect_eq _ (b := T.β b) (a := T.α a) ?_ ?_
      · show T.botSES.g (T.β b) = T.γ x.1
        rw [← (T.rightSq b).toEq]
        exact _root_.congrArg T.γ hb
      · show T.botSES.f (T.α a) = m • T.β b
        rw [← (T.leftSq a).toEq, ← map_nsmul]
        exact _root_.congrArg T.β ha
    | _ + 1, _ => rfl

/-- The connecting homomorphism of `0 → ℤ → ℤ → ℤ/2 → 0` for the multiplication by 2 isn't
zero. -/
theorem torsionFunctor_connecting_ne_zero :
    ∃ x, (torsionFunctor 2).connecting 0 (SESData.mulInt 2 (by decide)) x ≠ 0 := by
  refine ⟨⟨(1 : ZMod 2), by decide⟩, fun h => ?_⟩
  obtain ⟨b, hb, h1⟩ := ((mulSnake 2 (SESData.mulInt 2 (by decide))).snake_exact_ker _).1 h
  have hb' : (2 : Nat) • (b : Int) = 0 := hb
  have h1' : ((b : Int) : ZMod 2) = 1 := h1
  rw [show b = 0 by simpa using hb'] at h1'
  exact absurd h1' (by decide)

end Torsion

end SheafCohomology
end Path
end ComputationalPaths
